/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sheaf
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Descent

/-!
# The presheaf of isomorphism classes of a moduli problem

Let `𝒫` be a moduli problem over `Ell/B`. Katz and Mazur attach to it the presheaf `𝒫.isoClasses` on
`B`-schemes which sends `T` to the set of isomorphism classes of pairs `(E, α)` of an elliptic curve
`E` over `T` and a `𝒫`-structure `α` on `E` (`TauCeti.AlgebraicGeometry.ModuliProblem.isoClasses`).
Here two pairs over `T` are isomorphic if an isomorphism of elliptic curves over `T` carries one
structure to the other. This file proves two facts about a *rigid* problem.

* `𝒫` is represented by an elliptic curve over `M` exactly when `𝒫.isoClasses` is represented by the
  `B`-scheme `M` (`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.exists_representableBy_iff`,
  Katz–Mazur A.4.1.2). So representing a rigid problem on the category `Ell/B` reduces to
  representing a functor on `B`-schemes.
* If `𝒫` is moreover relatively representable, then `𝒫.isoClasses` is a sheaf for the fpqc topology
  (`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.isSheaf_isoClasses`). Pairs over the members of
  a covering whose classes agree on overlaps are identified there by *unique* isomorphisms, by
  rigidity. So these isomorphisms are a descent datum, along which the elliptic curves descend. In
  general `𝒫.isoClasses` is not even separated: for the trivial problem it sends `T` to the set of
  isomorphism classes of elliptic curves over `T`, and twists become isomorphic on a covering.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.isoClasses`: the presheaf `𝒫.isoClasses`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isoClass`: the class of a `𝒫`-structure.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.isoClass_eq_iff`: two structures on elliptic curves over
  the same `B`-scheme `T` have the same class exactly when an isomorphism over `T` carries one to
  the other.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isoClasses_map_isoClass_eq_iff`: the class of `β` on
  `(E/S)` pulls back along `k : T ⟶ S` to the class of `α` exactly when some arrow of `Ell/B` over
  `k` pulls `β` back to `α`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.isRepresentedBy_isoClass_iff`: a structure is
  universal for a rigid problem exactly when its class is universal for the presheaf of isomorphism
  classes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.exists_representableBy_iff`: a rigid problem is
  representable exactly when its presheaf of isomorphism classes is.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.isSheaf_isoClasses`: for a rigid and relatively
  representable problem, the isomorphism classes form an fpqc sheaf.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.7 and Appendix A.4.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} (P : ModuliProblem B)

/-! ### The presheaf of isomorphism classes -/

/-- Two pairs of an elliptic curve over the `B`-scheme `T` and a `𝒫`-structure on it are isomorphic
if an arrow of `Ell/B` over the identity of `T`, that is, an isomorphism of elliptic curves over
`T`, pulls the second structure back to the first. -/
private def isoClassesSetoid (T : Over B) :
    Setoid (Σ E : EllipticCurveGeom T.left, P.obj (op ⟨T.left, T.hom, E⟩)) where
  r a b := ∃ σ : (⟨T.left, T.hom, a.1⟩ : EllObj B) ⟶ ⟨T.left, T.hom, b.1⟩,
    σ.base = 𝟙 T.left ∧ P.map σ.op b.2 = a.2
  iseqv :=
    { refl a := ⟨𝟙 _, rfl, by simp⟩
      symm := by
        rintro a b ⟨σ, hσ, h⟩
        have : IsIso σ := (EllObj.isIso_iff_isIso_base _ _).2 (by rw [hσ]; exact IsIso.id T.left)
        refine ⟨inv σ, (EllObj.inv_base σ).trans (by simp [hσ]), ?_⟩
        rw [← h, ← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id,
          Functor.map_id_apply]
      trans := by
        rintro a b c ⟨σ, hσ, h⟩ ⟨τ, hτ, h'⟩
        refine ⟨σ ≫ τ, (EllObj.comp_base σ τ).trans (by rw [hσ, hτ]; exact Category.id_comp _), ?_⟩
        rw [op_comp, Functor.map_comp_apply, h', h] }

variable {P} in
/-- The pull-backs of one structure along two arrows of `Ell/B` with the same morphism of bases are
isomorphic. -/
private theorem isoClassesSetoid_map_map {T : Over B} {E E' : EllipticCurveGeom T.left}
    {Z : EllObj B} (f : (⟨T.left, T.hom, E⟩ : EllObj B) ⟶ Z)
    (q : (⟨T.left, T.hom, E'⟩ : EllObj B) ⟶ Z) (h : f.base = q.base) (b : P.obj (op Z)) :
    P.isoClassesSetoid T ⟨E, P.map f.op b⟩ ⟨E', P.map q.op b⟩ := by
  have hq : 𝟙 T.left ≫ q.base = f.base := (Category.id_comp _).trans h.symm
  refine ⟨EllObj.Hom.lift q f (𝟙 T.left) hq, EllObj.Hom.lift_base _ _ _ _, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, EllObj.Hom.lift_comp]

/-- The base change of an elliptic curve over the `B`-scheme `T` along `k : T' ⟶ T`, as an arrow of
`Ell/B`. -/
private noncomputable def toPullback {T T' : Over B} (k : T' ⟶ T) (E : EllipticCurveGeom T.left) :
    (⟨T'.left, T'.hom, E.baseChange k.left⟩ : EllObj B) ⟶ ⟨T.left, T.hom, E⟩ :=
  EllObj.baseChangeHom ⟨T.left, T.hom, E⟩ (T := T') k

private theorem toPullback_base {T T' : Over B} (k : T' ⟶ T) (E : EllipticCurveGeom T.left) :
    (toPullback k E).base = k.left :=
  EllObj.baseChangeHom_base _ _

/-- **The presheaf of isomorphism classes** of a moduli problem `𝒫` over `Ell/B`: it sends a
`B`-scheme `T` to the set of isomorphism classes of pairs `(E, α)` of an elliptic curve `E` over `T`
and a `𝒫`-structure `α` on `E`, and a morphism of `B`-schemes to the pull-back of pairs. -/
noncomputable def isoClasses : (Over B)ᵒᵖ ⥤ Type (u + 1) where
  obj T := Quotient (P.isoClassesSetoid T.unop)
  map {T T'} k := TypeCat.ofHom <| Quotient.map
    (fun a ↦ ⟨a.1.baseChange k.unop.left, P.map (toPullback k.unop a.1).op a.2⟩) <| by
      rintro ⟨E, a⟩ ⟨E', b⟩ ⟨(σ : (⟨T.unop.left, T.unop.hom, E⟩ : EllObj B) ⟶
        ⟨T.unop.left, T.unop.hom, E'⟩), hσ, (rfl : P.map σ.op b = a)⟩
      have h := isoClassesSetoid_map_map (toPullback k.unop E ≫ σ) (toPullback k.unop E')
        (by
          rw [EllObj.comp_base, hσ, toPullback_base]
          exact (Category.comp_id _).trans (toPullback_base _ _).symm) b
      rwa [op_comp, Functor.map_comp_apply] at h
  map_id T := by
    ext a
    obtain ⟨⟨E, a⟩, rfl⟩ := Quotient.exists_rep a
    have h := isoClassesSetoid_map_map (toPullback (𝟙 T.unop) E) (𝟙 _) (toPullback_base _ _) a
    rw [op_id, Functor.map_id_apply] at h
    exact Quotient.sound h
  map_comp {T T' T''} k l := by
    ext a
    obtain ⟨⟨E, a⟩, rfl⟩ := Quotient.exists_rep a
    have h := isoClassesSetoid_map_map (toPullback (k ≫ l).unop E)
      (toPullback l.unop (E.baseChange k.unop.left) ≫ toPullback k.unop E)
      (by rw [EllObj.comp_base, toPullback_base, toPullback_base, toPullback_base, unop_comp,
        Over.comp_left]) a
    rw [op_comp, Functor.map_comp_apply] at h
    exact Quotient.sound h

variable {P} {X Y : EllObj B}

/-- The **isomorphism class** of a `𝒫`-structure on an object `X = (E/S)` of `Ell/B`: the class of
the pair `(E, a)` over the `B`-scheme `S`. -/
def isoClass (a : P.obj (op X)) : P.isoClasses.obj (op ((EllObj.forget B).obj X)) :=
  Quotient.mk _ ⟨X.curve, a⟩

/-- **Equality of isomorphism classes.** Structures `a` on `(E/T)` and `b` on `(E'/T)` have the same
class if and only if some arrow of `Ell/B` over the identity of `T`, that is, an isomorphism of
elliptic curves over `T`, pulls `b` back to `a`. -/
theorem isoClass_eq_iff {T : Over B} {E E' : EllipticCurveGeom T.left}
    (a : P.obj (op ⟨T.left, T.hom, E⟩)) (b : P.obj (op ⟨T.left, T.hom, E'⟩)) :
    isoClass a = isoClass b ↔
      ∃ σ : (⟨T.left, T.hom, E⟩ : EllObj B) ⟶ ⟨T.left, T.hom, E'⟩,
        σ.base = 𝟙 T.left ∧ P.map σ.op b = a :=
  Quotient.eq (r := P.isoClassesSetoid T)

/-- Every element of `𝒫.isoClasses(T)` is the class of a structure on an elliptic curve over `T`. -/
theorem exists_isoClass_eq {T : Over B} (x : P.isoClasses.obj (op T)) :
    ∃ (E : EllipticCurveGeom T.left) (a : P.obj (op ⟨T.left, T.hom, E⟩)), isoClass a = x := by
  obtain ⟨⟨E, a⟩, rfl⟩ := Quotient.exists_rep x
  exact ⟨E, a, rfl⟩

/-- **Induction on isomorphism classes.** Every element of `𝒫.isoClasses(T)` is the class of a
structure on an object of `Ell/B` with base `T`. -/
@[elab_as_elim]
theorem isoClasses_induction {motive : ∀ T : Over B, P.isoClasses.obj (op T) → Prop}
    (isoClass : ∀ (X : EllObj B) (a : P.obj (op X)), motive _ (isoClass a))
    {T : Over B} (x : P.isoClasses.obj (op T)) : motive T x := by
  obtain ⟨E, a, rfl⟩ := exists_isoClass_eq x
  exact isoClass ⟨T.left, T.hom, E⟩ a

/-- **Pull-backs of isomorphism classes.** For structures `a` on `X = (E/S)` and `b` on
`Y = (E'/S')` and a morphism `k : S ⟶ S'` of `B`-schemes, the class of `b` pulls back along `k` to
the class of `a` if and only if some arrow `X ⟶ Y` of `Ell/B` over `k` pulls `b` back to `a`. -/
theorem isoClasses_map_isoClass_eq_iff (a : P.obj (op X)) (b : P.obj (op Y))
    (k : (EllObj.forget B).obj X ⟶ (EllObj.forget B).obj Y) :
    P.isoClasses.map k.op (isoClass b) = isoClass a ↔
      ∃ σ : X ⟶ Y, σ.base = k.left ∧ P.map σ.op b = a := by
  let q : (⟨X.base, X.structureMap, Y.curve.baseChange k.left⟩ : EllObj B) ⟶ Y :=
    toPullback k Y.curve
  have hq : q.base = k.left := toPullback_base _ _
  rw [eq_comm]
  refine (Quotient.eq (r := P.isoClassesSetoid _)).trans ⟨?_, ?_⟩
  · rintro ⟨τ, hτ, h⟩
    -- the base of `X` is `((EllObj.forget B).obj X).left` by definition
    have hτ' : EllObj.Hom.base τ ≫ q.base = k.left := by
      rw [hτ, hq]
      exact Category.id_comp _
    exact ⟨τ ≫ q, hτ', (Functor.map_comp_apply _ _ _ _).trans h⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact isoClassesSetoid_map_map (T := (EllObj.forget B).obj X) σ q (hσ.trans hq.symm) b

/-- The class of the pull-back of a structure along an arrow of `Ell/B` is the pull-back of its
class. -/
-- Not a `simp` lemma: `simp` rewrites `(EllObj.forget B).map f` with `EllObj.forget_map`.
theorem isoClasses_map_isoClass (f : X ⟶ Y) (b : P.obj (op Y)) :
    P.isoClasses.map ((EllObj.forget B).map f).op (isoClass b) = isoClass (P.map f.op b) :=
  (isoClasses_map_isoClass_eq_iff _ _ _).2 ⟨f, rfl, rfl⟩

/-- The pull-back of the class of a structure on `X = (E/S)` along a morphism `T ⟶ S` of `B`-schemes
is the class of the pull-back of the structure to the base change of `E` to `T`. -/
theorem isoClasses_map_isoClass_baseChange {T : Over B} (k : T ⟶ (EllObj.forget B).obj X)
    (a : P.obj (op X)) :
    P.isoClasses.map k.op (isoClass a) =
      isoClass (X := X.baseChange k) (P.map (X.baseChangeHom k).op a) :=
  (isoClasses_map_isoClass_eq_iff (X := X.baseChange k) _ _ k).2
    ⟨X.baseChangeHom k, EllObj.baseChangeHom_base _ _, rfl⟩

section Restrict

variable (P) {B' : Scheme.{u}} (p : B' ⟶ B)

/-- Pairs over a `B'`-scheme `T` are isomorphic for the restriction of `𝒫` to `Ell/B'` if and only
if they are isomorphic for `𝒫`, over `T` regarded as a `B`-scheme. -/
private theorem isoClassesSetoid_restrict_iff (T : Over B')
    (a b : Σ E : EllipticCurveGeom T.left, (P.restrict p).obj (op ⟨T.left, T.hom, E⟩)) :
    (P.restrict p).isoClassesSetoid T a b ↔ P.isoClassesSetoid ((Over.map p).obj T) a b := by
  -- The two sides are compared through identifications which hold by definition:
  -- * `(EllObj.map p).obj ⟨T.left, T.hom, E⟩` is `⟨T.left, T.hom ≫ p, E⟩`, the object of `Ell/B`
  --   given by `E` over `(Over.map p).obj T`, and `(EllObj.map p).map σ` has the same `base` as
  --   `σ`;
  -- * `(P.restrict p).obj (op X)` is `P.obj (op ((EllObj.map p).obj X))`, and
  --   `(P.restrict p).map σ.op` is `P.map ((EllObj.map p).map σ).op`.
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨(EllObj.map p).map σ, hσ, h⟩, fun ⟨σ, hσ, h⟩ ↦ ?_⟩
  -- `σ` as an arrow between objects in the image of `EllObj.map p`, so that `homOfMap` applies
  let σ' : (EllObj.map p).obj ⟨T.left, T.hom, a.1⟩ ⟶ (EllObj.map p).obj ⟨T.left, T.hom, b.1⟩ := σ
  have hσ' : σ'.base = 𝟙 T.left := hσ
  have hb : σ'.base ≫ T.hom = T.hom := by rw [hσ']; exact Category.id_comp T.hom
  have h' : P.map ((EllObj.map p).map (EllObj.homOfMap σ' hb)).op b.2 = a.2 := by
    rw [EllObj.map_map_homOfMap]
    exact h
  exact ⟨EllObj.homOfMap σ' hb, (EllObj.homOfMap_base _ _).trans hσ', h'⟩

/-- The components of `isoClassesRestrictIso`: a pair over `T` for the restriction of `𝒫` is a pair
for `𝒫` over `T`, regarded as a `B`-scheme. -/
private def isoClassesRestrictEquiv (T : Over B') :
    (P.restrict p).isoClasses.obj (op T) ≃ P.isoClasses.obj (op ((Over.map p).obj T)) :=
  Quotient.congr (Equiv.refl _) (P.isoClassesSetoid_restrict_iff p T)

/-- The comparison sends the class of a structure to the class of the same structure over `B`. -/
private theorem isoClassesRestrictEquiv_isoClass {X : EllObj B'}
    (a : (P.restrict p).obj (op X)) :
    P.isoClassesRestrictEquiv p ((EllObj.forget B').obj X) (isoClass a) =
      isoClass (P := P) (X := (EllObj.map p).obj X) a :=
  -- `Quotient.congr` computes on classes, and `isoClass a` is the class of the pair `(X.curve, a)`
  rfl

/-- The comparison is natural. -/
private theorem isoClassesRestrictEquiv_map {T T' : Over B'} (k : T' ⟶ T)
    (x : (P.restrict p).isoClasses.obj (op T)) :
    P.isoClassesRestrictEquiv p T' ((P.restrict p).isoClasses.map k.op x) =
      P.isoClasses.map ((Over.map p).map k).op (P.isoClassesRestrictEquiv p T x) := by
  induction x using isoClasses_induction with | isoClass X a
  rw [isoClassesRestrictEquiv_isoClass]
  -- `T'` is the image under `EllObj.forget B'` of `X.baseChange k` by definition
  refine (congrArg (P.isoClassesRestrictEquiv p T')
    (isoClasses_map_isoClass_baseChange k a)).trans
      ((P.isoClassesRestrictEquiv_isoClass p (X := X.baseChange k) _).trans ?_)
  -- both sides are the pull-back of `a` along `X.baseChangeHom k`, regarded as an arrow of `Ell/B`
  exact ((isoClasses_map_isoClass_eq_iff (P := P) (X := (EllObj.map p).obj (X.baseChange k))
    (Y := (EllObj.map p).obj X) _ a ((Over.map p).map k)).2
      ⟨(EllObj.map p).map (X.baseChangeHom k), EllObj.baseChangeHom_base _ _, rfl⟩).symm

/-- **Isomorphism classes and change of the base scheme.** The isomorphism classes of the
restriction of `𝒫` to `Ell/B'` over a `B'`-scheme `T` are those of `𝒫` over `T`, regarded as a
`B`-scheme. -/
noncomputable def isoClassesRestrictIso :
    (P.restrict p).isoClasses ≅ (Over.map p).op ⋙ P.isoClasses :=
  NatIso.ofComponents (fun T ↦ (P.isoClassesRestrictEquiv p T.unop).toIso) fun k ↦ by
    ext x
    exact P.isoClassesRestrictEquiv_map p k.unop x

/-- The comparison `isoClassesRestrictIso` sends the class of a structure of the restriction to the
class of the same structure over `B`. -/
@[simp]
theorem isoClassesRestrictIso_hom_app_isoClass {X : EllObj B'} (a : (P.restrict p).obj (op X)) :
    (P.isoClassesRestrictIso p).hom.app (op ((EllObj.forget B').obj X)) (isoClass a) =
      isoClass (P := P) (X := (EllObj.map p).obj X) a :=
  P.isoClassesRestrictEquiv_isoClass p a

end Restrict

/-! ### Representability -/

/-- If a structure `s` on `U` is a universal element of a moduli problem, then its class is a
universal element of the presheaf of isomorphism classes. -/
theorem isRepresentedBy_isoClass {U : EllObj B} {s : P.obj (op U)} (h : P.IsRepresentedBy s) :
    P.isoClasses.IsRepresentedBy (isoClass s) := by
  have key {T : Over B} (x : P.isoClasses.obj (op T)) :
      ∃! k : T ⟶ (EllObj.forget B).obj U, P.isoClasses.map k.op (isoClass s) = x := by
    induction x using isoClasses_induction with | isoClass X a
    obtain ⟨f, rfl⟩ := h.map_bijective.2 a
    refine ⟨(EllObj.forget B).map f, isoClasses_map_isoClass f s, fun k hk ↦ ?_⟩
    obtain ⟨σ, hσ, hs⟩ := (isoClasses_map_isoClass_eq_iff _ _ k).1 hk
    obtain rfl := h.map_bijective.1 hs
    exact Over.OverMorphism.ext hσ.symm
  exact ⟨(Function.bijective_iff_existsUnique _).2 key⟩

/-- **Universal structures of a rigid moduli problem** (Katz–Mazur A.4.1.2). A structure `s` on `U`
is a universal element of a rigid moduli problem if and only if its class is a universal element of
the presheaf of isomorphism classes. -/
theorem IsRigid.isRepresentedBy_isoClass_iff (hP : P.IsRigid) {U : EllObj B} {s : P.obj (op U)} :
    P.isoClasses.IsRepresentedBy (isoClass s) ↔ P.IsRepresentedBy s := by
  refine ⟨fun h ↦ ⟨⟨fun f g hfg ↦ ?_, fun a ↦ ?_⟩⟩, isRepresentedBy_isoClass⟩
  · have hb : (EllObj.forget B).map f = (EllObj.forget B).map g := h.map_bijective.1 <| by
      simpa only [isoClasses_map_isoClass] using congrArg isoClass hfg
    exact hP.eq_of_base_eq_of_map_eq f g (congrArg CommaMorphism.left hb) s hfg
  · obtain ⟨k, hk⟩ := h.map_bijective.2 (isoClass a)
    obtain ⟨σ, -, hσ⟩ := (isoClasses_map_isoClass_eq_iff a s k).1 hk
    exact ⟨σ, hσ⟩

/-- A rigid moduli problem whose presheaf of isomorphism classes is represented by a `B`-scheme `M`
is represented by an elliptic curve over `M`. -/
theorem IsRigid.exists_representableBy (hP : P.IsRigid) {M : Over B}
    (e : P.isoClasses.RepresentableBy M) :
    ∃ U : EllObj B, (EllObj.forget B).obj U = M ∧ Nonempty (P.RepresentableBy U) := by
  have h := e.isRepresentedBy
  generalize e.homEquiv (𝟙 M) = x at h
  induction x using isoClasses_induction with | isoClass U s
  exact ⟨U, rfl, ⟨(hP.isRepresentedBy_isoClass_iff.1 h).representableBy⟩⟩

/-- **Representability of a rigid moduli problem** (Katz–Mazur A.4.1.2). A rigid moduli problem `𝒫`
is represented by some elliptic curve over the `B`-scheme `M` if and only if `M` represents its
presheaf of isomorphism classes `𝒫.isoClasses`. -/
theorem IsRigid.exists_representableBy_iff (hP : P.IsRigid) {M : Over B} :
    (∃ U : EllObj B, (EllObj.forget B).obj U = M ∧ Nonempty (P.RepresentableBy U)) ↔
      Nonempty (P.isoClasses.RepresentableBy M) :=
  ⟨fun ⟨_, h, ⟨R⟩⟩ ↦ h ▸ ⟨(isRepresentedBy_isoClass R.isRepresentedBy).representableBy⟩,
    fun ⟨e⟩ ↦ hP.exists_representableBy e⟩

/-! ### The sheaf condition -/

section Sheaf

variable (hP : P.IsRigid) (D : P.RelRepData)

include hP D

/-- Structures `a` on `X` and `b` on `Y` are isomorphic over a morphism `e` of bases if they are so
after pulling back along an fpqc cover `W ⟶ X`: by rigidity, the isomorphism descends. -/
private theorem isoClasses_map_isoClass_eq_of_cover {W : EllObj B} (p : W ⟶ X)
    [IsFpqcCover p.base] {a : P.obj (op X)} {b : P.obj (op Y)} (e : X.base ⟶ Y.base)
    (he : e ≫ Y.structureMap = X.structureMap) (σ : W ⟶ Y)
    (hσ : σ.base = p.base ≫ e) (h : P.map σ.op b = P.map p.op a) :
    P.isoClasses.map (Over.homMk e he : (EllObj.forget B).obj X ⟶ (EllObj.forget B).obj Y).op
      (isoClass b) = isoClass a := by
  have := EllObj.effectiveEpi_of_isFpqcCover_base p
  let τ : X ⟶ Y := EffectiveEpi.desc p σ fun g₁ g₂ hg ↦
    hP.eq_of_base_eq_of_map_eq _ _
      (by
        have hb := congrArg EllObj.Hom.base hg
        rw [EllObj.comp_base, EllObj.comp_base] at hb
        rw [EllObj.comp_base, EllObj.comp_base, hσ, reassoc_of% hb]) b
      (by rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hg])
  have hτ : p ≫ τ = σ := EffectiveEpi.fac _ _ _
  have hτe : τ.base = e := by rw [← cancel_epi p.base, ← EllObj.comp_base, hτ, hσ]
  refine (isoClasses_map_isoClass_eq_iff a b _).2 ⟨τ, hτe, ?_⟩
  refine (D.isSheafFor_singleton p).isSeparatedFor.ext ?_
  rintro _ _ ⟨⟩
  rw [← Functor.map_comp_apply, ← op_comp, hτ, h]

/-- The presheaf of isomorphism classes is separated for a single fpqc cover `c`. The statement is
relative to a morphism `k`, so that the two classes live over different schemes. -/
private theorem isoClasses_map_eq_of_cover {T T₁ T₂ : Over B} (c : T ⟶ T₁) [IsFpqcCover c.left]
    (k : T₁ ⟶ T₂) (x : P.isoClasses.obj (op T₁)) (y : P.isoClasses.obj (op T₂))
    (h : P.isoClasses.map (c ≫ k).op y = P.isoClasses.map c.op x) :
    P.isoClasses.map k.op y = x := by
  induction x using isoClasses_induction with | isoClass X a
  induction y using isoClasses_induction with | isoClass Y b
  let p := X.baseChangeHom c
  have hp : p.base = c.left := EllObj.baseChangeHom_base _ _
  have : IsFpqcCover p.base := hp ▸ ‹_›
  obtain ⟨σ, hσ, hb⟩ := (isoClasses_map_isoClass_eq_iff (P.map p.op a) b (c ≫ k)).1
    (h.trans (isoClasses_map_isoClass_baseChange c a))
  exact isoClasses_map_isoClass_eq_of_cover hP D p k.left (Over.w k) σ
    (hσ.trans (congrArg (· ≫ k.left) hp.symm)) hb

/-- The presheaf of isomorphism classes is separated for a family of morphisms whose coproduct is an
fpqc cover, such as an open cover. -/
private theorem isoClasses_map_eq_of_family {ι : Type u} {T : ι → Over B} {T₁ T₂ : Over B}
    (c : ∀ i, T i ⟶ T₁) [IsFpqcCover (Sigma.desc fun i ↦ (c i).left)]
    (k : T₁ ⟶ T₂) (x : P.isoClasses.obj (op T₁)) (y : P.isoClasses.obj (op T₂))
    (h : ∀ i, P.isoClasses.map (c i ≫ k).op y = P.isoClasses.map (c i).op x) :
    P.isoClasses.map k.op y = x := by
  induction x using isoClasses_induction with | isoClass X a
  induction y using isoClasses_induction with | isoClass Y b
  let p (i : ι) := X.baseChangeHom (c i)
  have hσ (i : ι) := (isoClasses_map_isoClass_eq_iff (P.map (p i).op a) b (c i ≫ k)).1
    ((h i).trans (isoClasses_map_isoClass_baseChange (c i) a))
  choose σ hσ hb using hσ
  have hp : (EllObj.sigmaDesc p).base = Sigma.desc fun i ↦ (c i).left :=
    (EllObj.sigmaDesc_base p).trans
      (congrArg Sigma.desc (funext fun i ↦ EllObj.baseChangeHom_base X (c i)))
  have : IsFpqcCover (EllObj.sigmaDesc p).base := hp ▸ ‹_›
  refine isoClasses_map_isoClass_eq_of_cover hP D (EllObj.sigmaDesc p) k.left (Over.w k)
    (EllObj.sigmaDesc σ) (Sigma.hom_ext _ _ fun i ↦ ?_) (D.sigma_ext fun i ↦ ?_)
  · rw [EllObj.sigmaDesc_base, hp]
    exact ((Sigma.ι_comp_desc (fun i ↦ (σ i).base) i).trans (hσ i)).trans
      (Sigma.ι_comp_desc_assoc (fun i ↦ (c i).left) i k.left).symm
  · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      EllObj.sigmaι_sigmaDesc, EllObj.sigmaι_sigmaDesc, hb]

/-- **Descent of a pair of an elliptic curve and a structure.** Let `c` be an fpqc cover from the
base of `V` to `M` and `s` a structure on `V`. Suppose that any two pull-backs of `V` along
morphisms of bases with the same composite to `M` are isomorphic compatibly with the pull-backs of
`s`. Then `V` and `s` descend to `M`. -/
private theorem exists_map_eq_of_cover {V : EllObj B} (s : P.obj (op V)) {M : Scheme.{u}}
    (c : V.base ⟶ M) [IsFpqcCover c] (m : M ⟶ B) (hm : c ≫ m = V.structureMap)
    (hs : ∀ {X : EllObj B} (f : X ⟶ V) (e : X.base ⟶ V.base), f.base ≫ c = e ≫ c →
      ∃ f' : X ⟶ V, f'.base = e ∧ P.map f'.op s = P.map f.op s) :
    ∃ (E : EllipticCurveGeom M) (q : V ⟶ ⟨M, m, E⟩) (t : P.obj (op ⟨M, m, E⟩)),
      q.base = c ∧ P.map q.op t = s := by
  -- two arrows to `V` are related if they pull `s` back to the same structure and their morphisms
  -- of bases have the same composite with `c`
  obtain ⟨E, q, rfl, hq⟩ := EllObj.exists_hom_base_eq_and_comp_eq
    (r := fun X f f' ↦ P.map f.op s = P.map f'.op s ∧ f.base ≫ c = f'.base ≫ c)
    (fun X f g h hfg hgh ↦ ⟨hfg.1.trans hgh.1, hfg.2.trans hgh.2⟩)
    (fun W X g f f' h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
    (fun X f e ↦ ⟨fun h ↦ (hs f e h).imp fun f' h' ↦ ⟨⟨h'.2.symm, by rw [h, h'.1]⟩, h'.1⟩,
      fun ⟨f', h, hf'⟩ ↦ hf' ▸ h.2⟩)
    (fun X f f' h hb ↦ hP.eq_of_base_eq_of_map_eq f f' hb s h.1) m hm
  obtain ⟨t, ht, -⟩ := Presieve.isSheafFor_singleton.1 (D.isSheafFor_singleton q) s
    fun g₁ g₂ hg ↦ by
      have hb : g₁.base ≫ q.base = g₂.base ≫ q.base := by
        rw [← EllObj.comp_base, hg, EllObj.comp_base]
      obtain ⟨g, hgb, hgs⟩ := hs g₁ g₂.base hb
      rw [← hgs, EllObj.hom_ext_of_comp q ((hq ⟨hgs, by rw [hgb, hb]⟩).trans hg) hgb]
  exact ⟨E, q, t, rfl, ht⟩

/-- **Descent of isomorphism classes.** For a rigid and relatively representable moduli problem, the
presheaf of isomorphism classes satisfies the sheaf condition for a single fpqc cover. -/
theorem IsRigid.isSheafFor_isoClasses_singleton {T M : Over B} (c : T ⟶ M) [IsFpqcCover c.left] :
    Presieve.IsSheafFor P.isoClasses (.singleton c) := by
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  suffices ∃ y, P.isoClasses.map c.op y = x by
    obtain ⟨y, rfl⟩ := this
    refine ⟨y, rfl, fun z hz ↦ ?_⟩
    have := isoClasses_map_eq_of_cover hP D c (𝟙 M) y z (by rwa [Category.comp_id])
    rwa [op_id, Functor.map_id_apply] at this
  induction x using isoClasses_induction with | isoClass V s
  let c₀ : V.base ⟶ M.left := c.left
  have : IsFpqcCover c₀ := ‹IsFpqcCover c.left›
  have hm : c₀ ≫ M.hom = V.structureMap := Over.w c
  obtain ⟨E, q, t, hq, ht⟩ := exists_map_eq_of_cover hP D s c₀ M.hom hm fun {X} f e h ↦ by
    have he : e ≫ V.structureMap = X.structureMap := by
      rw [← f.base_structureMap, ← hm, reassoc_of% h]
    let e' : (EllObj.forget B).obj X ⟶ (EllObj.forget B).obj V := Over.homMk e he
    exact (isoClasses_map_isoClass_eq_iff _ _ e').1
      ((hx e' ((EllObj.forget B).map f) (Over.OverMorphism.ext h.symm)).trans
        (isoClasses_map_isoClass f s))
  exact ⟨isoClass t, (isoClasses_map_isoClass_eq_iff _ _ _).2 ⟨q, hq, ht⟩⟩

omit hP in
/-- A family of isomorphism classes over `B`-schemes `T i` comes from a class over their
coproduct. -/
private theorem exists_isoClasses_map_sigmaι_eq {ι : Type u} {T : ι → Over B}
    (x : ∀ i, P.isoClasses.obj (op (T i))) :
    ∃ z : P.isoClasses.obj (op (Over.mk (Sigma.desc fun i ↦ (T i).hom))), ∀ i,
      P.isoClasses.map (Over.homMk (Sigma.ι (fun i ↦ (T i).left) i) :
        T i ⟶ Over.mk (Sigma.desc fun i ↦ (T i).hom)).op z = x i := by
  choose E a ha using fun i ↦ exists_isoClass_eq (x i)
  let X (i : ι) : EllObj B := ⟨(T i).left, (T i).hom, E i⟩
  obtain ⟨s, hs⟩ := D.exists_map_sigmaι_eq (Y := X) a
  refine ⟨isoClass s, fun i ↦ ?_⟩
  rw [← ha i]
  exact (isoClasses_map_isoClass_eq_iff (X := X i) (a i) s _).2
    ⟨EllObj.sigmaι X i, EllObj.sigmaι_base X i, hs i⟩

/-- Isomorphism classes over `T` are equal if they are so over the members of an open cover. -/
private theorem isoClasses_ext_of_openCover {T : Over B} (𝒰 : Scheme.OpenCover.{u} T.left)
    {x y : P.isoClasses.obj (op T)} (h : ∀ i,
      P.isoClasses.map (Over.homMk (𝒰.f i) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op x =
        P.isoClasses.map (Over.homMk (𝒰.f i) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op y) : x = y := by
  let c (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T := Over.homMk (𝒰.f i)
  have : IsFpqcCover (Sigma.desc fun i ↦ (c i).left) := IsFpqcCover.sigmaDesc 𝒰
  have := isoClasses_map_eq_of_family hP D c (𝟙 T) y x fun i ↦ by rw [Category.comp_id]; exact h i
  rwa [op_id, Functor.map_id_apply] at this

/-- The presheaf of isomorphism classes satisfies the sheaf condition for open covers. -/
private theorem isSheafFor_isoClasses_ofArrows {ι : Type u} {T : ι → Over B} {M : Over B}
    (c : ∀ i, T i ⟶ M) [∀ i, IsOpenImmersion (c i).left]
    (hc : ∀ m : M.left, ∃ i t, (c i).left t = m) :
    Presieve.IsSheafFor P.isoClasses (.ofArrows T c) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  -- the classes come from a class `z` over the coproduct `S` of the `T i`
  obtain ⟨z, hz⟩ := exists_isoClasses_map_sigmaι_eq D x
  let S : Over B := Over.mk (Sigma.desc fun i ↦ (T i).hom)
  let j (i : ι) : T i ⟶ S := Over.homMk (Sigma.ι (fun i ↦ (T i).left) i)
  let d : S ⟶ M := Over.homMk (Sigma.desc fun i ↦ (c i).left)
    (Sigma.hom_ext _ _ fun i ↦ by simp [S])
  have hd (i : ι) : j i ≫ d = c i := by ext1; simp [j, d]
  replace hz (i : ι) : P.isoClasses.map (j i).op z = x i := hz i
  have : IsFpqcCover d.left :=
    IsFpqcCover.sigmaDesc (Scheme.Cover.mkOfCovers ι (fun i ↦ (T i).left) (fun i ↦ (c i).left) hc)
  -- classes over `Z` are equal if they are so over the preimage under `g` of each `T k`
  have ext {Z : Over B} (g : Z ⟶ S) {v w : P.isoClasses.obj (op Z)}
      (h : ∀ (k : ι) (W : Over B) (p : W ⟶ Z) (q : W ⟶ T k), p ≫ g = q ≫ j k →
        P.isoClasses.map p.op v = P.isoClasses.map p.op w) : v = w :=
    isoClasses_ext_of_openCover hP D ((sigmaOpenCover fun i ↦ (T i).left).pullback₁ g.left)
      fun (k : ι) ↦ h k (Over.mk (pullback.fst g.left (j k).left ≫ Z.hom))
        (Over.homMk (pullback.fst _ _)) (Over.homMk (pullback.snd _ _) (by
          rw [← Over.w (j k), ← pullback.condition_assoc, Over.w g]
          exact (Over.mk_hom _).symm))
        (Over.OverMorphism.ext pullback.condition)
  -- the pull-back of `z` along `g` is computed by every `T i` through which `g` factors over `M`
  have key {Z : Over B} (g : Z ⟶ S) (i : ι) (h : Z ⟶ T i) (hg : h ≫ c i = g ≫ d) :
      P.isoClasses.map g.op z = P.isoClasses.map h.op (x i) :=
    ext g fun k W p q hpq ↦ by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hpq, op_comp,
        Functor.map_comp_apply, hz]
      exact hx k i _ q (p ≫ h) (by rw [← hd k, ← reassoc_of% hpq, Category.assoc, hg])
  obtain ⟨y, hy, -⟩ := Presieve.isSheafFor_singleton.1
    (hP.isSheafFor_isoClasses_singleton D d) z fun g₁ g₂ hg ↦ ext g₂ fun k W p q hpq ↦ by
      have hq : q ≫ c k = p ≫ g₂ ≫ d := by rw [← hd k, ← reassoc_of% hpq]
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        key (p ≫ g₁) k q (by rw [hq, Category.assoc, hg]), key (p ≫ g₂) k q (by simp [hq])]
  refine ⟨y, fun i ↦ ?_, fun y' hy' ↦ ?_⟩
  · rw [← hd i, op_comp, Functor.map_comp_apply, hy, hz]
  · have : IsFpqcCover (Sigma.desc fun i ↦ (c i).left) := ‹IsFpqcCover d.left›
    have := isoClasses_map_eq_of_family hP D c (𝟙 M) y y' fun i ↦ by
      rw [Category.comp_id, hy', ← hd i, op_comp, Functor.map_comp_apply, hy, hz]
    rwa [op_id, Functor.map_id_apply] at this

/-- **Isomorphism classes of a rigid moduli problem form an fpqc sheaf.** If `𝒫` is rigid and
relatively representable, the presheaf of isomorphism classes of pairs `(E, α)` is a sheaf on the
category of `B`-schemes for the fpqc topology. -/
theorem IsRigid.isSheaf_isoClasses :
    Presieve.IsSheaf (Scheme.fpqcTopology.over B) P.isoClasses := by
  refine Scheme.isSheaf_fpqcTopology_over_of_isSheafFor_singleton _ ?_ fun M T c _ _ _ _ ↦
    hP.isSheafFor_isoClasses_singleton D c
  rw [Scheme.zariskiTopology, Scheme.grothendieckTopology,
    over_toGrothendieck_eq_toGrothendieck_comap_forget,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{u}]
  intro M 𝒰
  have h𝒰 := 𝒰.mem₀
  rw [Precoverage.mem_comap_iff, PreZeroHypercover.presieve₀, Presieve.map_ofArrows,
    Scheme.ofArrows_mem_precoverage_iff] at h𝒰
  have (i : 𝒰.I₀) : IsOpenImmersion (𝒰.f i).left := h𝒰.2 i
  exact isSheafFor_isoClasses_ofArrows hP D 𝒰.f h𝒰.1

end Sheaf

end TauCeti.AlgebraicGeometry.ModuliProblem

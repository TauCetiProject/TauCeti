/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sheaf
public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed

/-!
# Descent of morphisms and invariants of a moduli problem

Let `(V, s)` be an object of `Ell/B` with a structure `s` of a moduli problem `P` which covers `P`
fppf-locally: every structure on every object of `Ell/B` is, on an fppf covering of its base, the
pull-back of `s` (`ModuliProblem.IsFppfLocallyPullback`). Let `F` be a relatively representable
moduli problem. An `F`-structure `v` on `V` which has the same pull-backs along any two arrows to
`V` along which `s` has the same pull-backs is the image of `s` under a unique morphism `P ⟶ F`
(`ModuliProblem.existsUnique_app_eq_of_isFppfLocallyPullback`), and two morphisms `P ⟶ F` are equal
as soon as they agree on `s` (`ModuliProblem.hom_ext_of_isFppfLocallyPullback`).

The morphisms from the bases of elliptic curves to a fixed scheme `T` form a relatively
representable moduli problem (`ModuliProblem.baseHom`), and a morphism `P ⟶ baseHom B T` is a
natural `T`-valued invariant of `P` (`ModuliProblem.toBaseHom`). So a morphism `u` from the base of
`V` to a scheme which agrees on any two lifts of the same structure descends to an invariant of `P`
(`ModuliProblem.descInvariant`). The invariant is natural (`ModuliProblem.descInvariant_naturality`)
and its value on `(V, s)` is `u` (`ModuliProblem.descInvariant_self`). It is the only one with these
properties, since two natural invariants of `P` are equal as soon as they agree on `(V, s)`
(`ModuliProblem.invariant_ext_of_isFppfLocallyPullback`).

Being fppf-locally a pull-back of `s` can be checked on an fppf covering
(`ModuliProblem.IsFppfLocallyPullback.of_cover`). The main source of covering structures is a
rigidifier: if `Q` is relatively representable, flat, surjective and locally of finite presentation,
and `V` represents the simultaneous problem `(P, Q)`, then the universal `P`-structure on `V` covers
`P` (`ModuliProblem.RelRepData.isFppfLocallyPullback_fst_homEquiv_id`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B T : Scheme.{u}} {P : ModuliProblem B} {V : EllObj B} {s : P.obj (op V)}

variable (s) in
/-- A structure `a` on `X` is **fppf-locally a pull-back of `s`** if there is an fppf cover of the
base of `X` on each member of which the pull-back of `a` is the pull-back of `s` along a morphism
to `V`. -/
def IsFppfLocallyPullback {X : EllObj B} (a : P.obj (op X)) : Prop :=
  ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base, ∀ i,
    ∃ k : X.baseChangeFunctor.obj (Over.mk (𝒰.f i)) ⟶ V,
      P.map k.op s = P.map (X.baseChangeFunctorHom (Over.mk (𝒰.f i))).op a

variable (s) in
/-- The defining property of a structure which is fppf-locally a pull-back of `s`. -/
theorem isFppfLocallyPullback_iff {X : EllObj B} (a : P.obj (op X)) :
    IsFppfLocallyPullback s a ↔
      ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base, ∀ i,
        ∃ k : X.baseChangeFunctor.obj (Over.mk (𝒰.f i)) ⟶ V,
          P.map k.op s = P.map (X.baseChangeFunctorHom (Over.mk (𝒰.f i))).op a :=
  Iff.rfl

/-- A morphism of moduli problems carries structures which are fppf-locally pull-backs of `s` to
structures which are fppf-locally pull-backs of the image of `s`. -/
theorem IsFppfLocallyPullback.map {P' : ModuliProblem B} (η : P ⟶ P') {X : EllObj B}
    {a : P.obj (op X)} (h : IsFppfLocallyPullback s a) :
    IsFppfLocallyPullback (η.app _ s) (η.app _ a) := by
  obtain ⟨𝒰, h𝒰⟩ := h
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := h𝒰 i
  exact ⟨k, by rw [← NatTrans.naturality_apply, hk, NatTrans.naturality_apply]⟩

/-- A structure is fppf-locally a pull-back of `s` if its pull-backs to the members of an fppf cover
of the base are. -/
theorem IsFppfLocallyPullback.of_cover {X : EllObj B} {a : P.obj (op X)}
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base)
    (h : ∀ i, IsFppfLocallyPullback s (P.map (X.baseChangeFunctorHom (Over.mk (𝒰.f i))).op a)) :
    IsFppfLocallyPullback s a := by
  choose 𝒱 h𝒱 using h
  refine ⟨𝒰.bind 𝒱, fun ⟨i, j⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := h𝒱 i j
  rw [← Functor.map_comp_apply, ← op_comp] at hk
  let q := (X.baseChangeFunctor.obj (Over.mk (𝒰.f i))).baseChangeFunctorHom
    (Over.mk ((𝒱 i).f j)) ≫ X.baseChangeFunctorHom (Over.mk (𝒰.f i))
  -- compared as schemes over `X.base`, so that the sources of the two morphisms need not agree
  -- syntactically
  have hq : Over.mk q.base = Over.mk ((𝒰.bind 𝒱).f ⟨i, j⟩) := by
    rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base, EllObj.baseChangeFunctorHom_base]
    -- the component of `𝒰.bind 𝒱` is `(𝒱 i).f j ≫ 𝒰.f i` by definition; the codomain of
    -- `(𝒱 i).f j` is the base of a base change, which is `𝒰.X i` only by unfolding, so the two
    -- sides are compared by definition
    rfl
  rw [← hq]
  refine ⟨(EllObj.isoBaseChange q).inv ≫ k, ?_⟩
  rw [op_comp, Functor.map_comp_apply, hk, ← Functor.map_comp_apply, ← op_comp,
    EllObj.isoBaseChange_inv_comp]

/-- Over an algebraically closed field, a structure which is fppf-locally a pull-back of `s` is a
pull-back of `s`. -/
theorem IsFppfLocallyPullback.exists_map_eq_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    {b : Spec (.of K) ⟶ B} {E : EllipticCurveGeom (Spec (.of K))} {α : P.obj (op ⟨_, b, E⟩)}
    (h : IsFppfLocallyPullback s α) : ∃ r : (⟨_, b, E⟩ : EllObj B) ⟶ V, P.map r.op s = α := by
  let X : EllObj B := ⟨_, b, E⟩
  obtain ⟨𝒰, h𝒰⟩ := h
  obtain ⟨i, x, hx⟩ := Scheme.Cover.exists_comp_eq_id_of_isAlgClosed 𝒰
  obtain ⟨k, hk⟩ := h𝒰 i
  let p := X.baseChangeFunctorHom (Over.mk (𝒰.f i))
  -- the base of `X.baseChangeFunctor.obj T` is `T.left`, by definition of `baseChangeFunctor`
  let a : X ⟶ _ := EllObj.Hom.lift p (𝟙 X) x
    ((congrArg (x ≫ ·) (EllObj.baseChangeFunctorHom_base _)).trans hx)
  have ha : a ≫ p = 𝟙 X := EllObj.Hom.lift_comp _ _ _ _
  refine ⟨a ≫ k, ?_⟩
  rw [op_comp, Functor.map_comp_apply, hk, ← Functor.map_comp_apply, ← op_comp, ha, op_id,
    Functor.map_id_apply]

namespace RelRepData

variable {Q : ModuliProblem B} (D : Q.RelRepData) (R : (P ⊗ Q).RepresentableBy V)

/-- **A rigidifier covers a moduli problem.** Let `Q` be relatively representable, flat, surjective
and locally of finite presentation over `Ell/B`, and let `V` represent the simultaneous problem
`(P, Q)`. Then every `P`-structure is fppf-locally a pull-back of the universal `P`-structure on
`V`: over the scheme of `Q`-structures on `X` it is classified by `RelRepData.rigidification`. -/
theorem isFppfLocallyPullback_fst_homEquiv_id (hf : D.HasProperty @Flat)
    (hl : D.HasProperty @LocallyOfFinitePresentation) (hs : D.HasProperty @Surjective)
    {X : EllObj B} (a : P.obj (op X)) : IsFppfLocallyPullback (R.homEquiv (𝟙 V)).1 a := by
  have := D.hasProperty_iff.mp hf X
  have := D.hasProperty_iff.mp hl X
  have := D.hasProperty_iff.mp hs X
  refine ⟨.singleton _ (D.rep X).hom.singleton_mem_fppfPrecoverage, fun _ ↦
    ⟨D.rigidification R a, ?_⟩⟩
  exact (map_fst_homEquiv_id R _).trans (congrArg Prod.fst (D.homEquiv_rigidification R a))

/-- Let `Q` be relatively representable, flat, surjective and locally of finite presentation over
`Ell/B`, and represented by `U`. Then every structure of a relatively representable moduli problem
`P` is fppf-locally a pull-back of the universal `P`-structure over the scheme `P_U`. -/
theorem isFppfLocallyPullback_universal {U : EllObj B} (RQ : Q.RepresentableBy U)
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (D' : P.RelRepData) {X : EllObj B} (a : P.obj (op X)) :
    IsFppfLocallyPullback (D'.universal U) a := by
  have h := D.isFppfLocallyPullback_fst_homEquiv_id (D'.tensorRepresentableBy RQ) hf hl hs a
  rwa [tensorRepresentableBy_homEquiv, op_id, Functor.map_id_apply] at h

end RelRepData

/-! ### Descent of morphisms of moduli problems -/

section Hom

variable {F : ModuliProblem B} (D : F.RelRepData)

variable (v : F.obj (op V))
  (hv : ∀ {W : EllObj B} (k l : W ⟶ V), P.map k.op s = P.map l.op s → F.map k.op v = F.map l.op v)

include D hv in
private theorem existsUnique_structure_compatible {X : EllObj B} (a : P.obj (op X))
    (cover : IsFppfLocallyPullback s a) :
    ∃! t : F.obj (op X), ∀ {Y : EllObj B} (p : Y ⟶ X) (k : Y ⟶ V),
      P.map k.op s = P.map p.op a → F.map p.op t = F.map k.op v := by
  obtain ⟨𝒰, lifts⟩ := cover
  choose k hk using lifts
  let p (i : 𝒰.I₀) := X.baseChangeFunctorHom (Over.mk (𝒰.f i))
  -- if `g ≫ p = h ≫ q`, then `k` and `l` have the same effect on `v` after `g` and `h`
  have key {Y Z W : EllObj B} (p : Y ⟶ X) (q : Z ⟶ X) (k : Y ⟶ V) (l : Z ⟶ V)
      (hk : P.map k.op s = P.map p.op a) (hl : P.map l.op s = P.map q.op a)
      (g : W ⟶ Y) (h : W ⟶ Z) (H : g ≫ p = h ≫ q) :
      F.map g.op (F.map k.op v) = F.map h.op (F.map l.op v) := by
    simp only [← Functor.map_comp_apply, ← op_comp]
    refine hv _ _ ?_
    simp only [op_comp, Functor.map_comp_apply, hk, hl]
    simp only [← Functor.map_comp_apply, ← op_comp, H]
  obtain ⟨t, ht, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 (D.isSheafFor_cover 𝒰)
    (fun i ↦ F.map (k i).op v) fun i j Z g h H ↦ key (p i) (p j) _ _ (hk i) (hk j) g h H
  refine ⟨t, ?_, fun t' ht' ↦ huniq t' fun i ↦ ht' _ _ (hk i)⟩
  intro A q l hl
  refine (D.isSheafFor_cover (𝒰.pullback₁ q.base)).isSeparatedFor.ext ?_
  rintro _ _ ⟨i⟩
  -- the member of index `i` of the pulled-back cover is the first projection from the fibre product
  -- of `q.base` and `𝒰.f i`, by definition of `pullback₁`
  change 𝒰.I₀ at i
  let r := A.baseChangeFunctorHom (Over.mk (pullback.fst q.base (𝒰.f i)))
  change F.map r.op (F.map q.op t) = F.map r.op (F.map l.op v)
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`, so
  -- the second projection is a morphism between the bases
  let m : A.baseChangeFunctor.obj (Over.mk (pullback.fst q.base (𝒰.f i))) ⟶
      X.baseChangeFunctor.obj (Over.mk (𝒰.f i)) :=
    EllObj.Hom.lift (p i) (r ≫ q) (pullback.snd q.base (𝒰.f i)) (by
      rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base, EllObj.baseChangeFunctorHom_base]
      exact pullback.condition.symm)
  have hm : m ≫ p i = r ≫ q := EllObj.Hom.lift_comp _ _ _ _
  calc F.map r.op (F.map q.op t) = F.map m.op (F.map (p i).op t) := by
        simp only [← Functor.map_comp_apply, ← op_comp, hm]
    _ = F.map m.op (F.map (k i).op v) := congrArg _ (ht i)
    _ = F.map r.op (F.map l.op v) := key _ _ _ _ (hk i) hl _ _ hm

variable (cover : ∀ (X : EllObj B) (a : P.obj (op X)), IsFppfLocallyPullback s a)

include D hv cover in
/-- **Descent of a morphism of moduli problems.** Let `s` be a structure on `V` which covers the
moduli problem `P` fppf-locally, and let `F` be a relatively representable moduli problem. If an
`F`-structure `v` on `V` has the same pull-backs along any two arrows to `V` along which `s` has the
same pull-backs, there is a unique morphism `P ⟶ F` which sends `s` to `v`. -/
theorem existsUnique_app_eq_of_isFppfLocallyPullback : ∃! φ : P ⟶ F, φ.app _ s = v := by
  choose t ht huniq using fun X a ↦ existsUnique_structure_compatible D v hv a (cover X a)
  have hnat {W X : EllObj B} (f : W ⟶ X) (a : P.obj (op X)) :
      F.map f.op (t X a) = t W (P.map f.op a) := huniq _ _ _ fun {Z} p k hk ↦ by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact ht X a (p ≫ f) k (by rw [hk, op_comp, Functor.map_comp_apply])
  refine ⟨{ app := fun X ↦ TypeCat.ofHom (t X.unop), naturality := fun X Y f ↦ ?_ }, ?_, ?_⟩
  · ext a
    simpa using (hnat f.unop a).symm
  · simpa using ht V s (𝟙 V) (𝟙 V) rfl
  · intro φ hφ
    refine NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      huniq _ _ _ fun {Z} p k hk ↦ ?_)
    rw [← NatTrans.naturality_apply, ← hk, NatTrans.naturality_apply, hφ]

include D cover in
/-- Two morphisms from `P` to a relatively representable moduli problem are equal if they agree on a
structure `s` which covers `P` fppf-locally. -/
theorem hom_ext_of_isFppfLocallyPullback {φ ψ : P ⟶ F} (h : φ.app _ s = ψ.app _ s) : φ = ψ :=
  (existsUnique_app_eq_of_isFppfLocallyPullback D (ψ.app _ s)
    (fun k l hkl ↦ by simp only [← NatTrans.naturality_apply, hkl]) cover).unique h rfl

end Hom

/-! ### Scheme-valued invariants -/

section BaseHom

variable (B T) in
/-- The moduli problem of **morphisms to a scheme `T`**: its structures on `(E/S)` are the morphisms
`S ⟶ T` (`baseHomEquiv`). A morphism `P ⟶ baseHom B T` is a natural `T`-valued invariant of `P`
(`toBaseHom`). -/
noncomputable def baseHom : ModuliProblem B :=
  (EllObj.forget B ⋙ Over.forget B).op ⋙ yoneda.obj T ⋙ uliftFunctor.{u + 1}

/-- The structures of `baseHom B T` on `(E/S)` are the morphisms `S ⟶ T`. -/
noncomputable def baseHomEquiv {X : EllObj B} : (baseHom B T).obj (op X) ≃ (X.base ⟶ T) :=
  Equiv.ulift

/-- Pulling a structure of `baseHom B T` back along an arrow of `Ell/B` precomposes the morphism to
`T` with the morphism of bases. -/
@[simp]
theorem baseHomEquiv_map {X Y : EllObj B} (f : X ⟶ Y) (t : (baseHom B T).obj (op Y)) :
    baseHomEquiv ((baseHom B T).map f.op t) = f.base ≫ baseHomEquiv t :=
  (rfl)

variable (B T) in
/-- The moduli problem of morphisms to `T` is relatively representable: over `(E/S)` it is
represented by the product `S × T`. -/
noncomputable def baseHomRelRepData : (baseHom B T).RelRepData where
  rep X := (Over.star X.base).obj T
  representableBy X :=
    { homEquiv := ((Over.forgetAdjStar X.base).homEquiv _ T).symm.trans Equiv.ulift.symm
      -- the structures of `baseHom B T` are morphisms to `T` lifted to a higher universe, by
      -- definition of `baseHom`
      homEquiv_comp f g := congrArg ULift.up
        ((Over.forgetAdjStar X.base).homEquiv_naturality_left_symm f g) }

/-- The scheme representing the morphisms to `T` over `(E/S)` is the product `S × T`. -/
@[simp]
theorem baseHomRelRepData_rep (X : EllObj B) :
    (baseHomRelRepData B T).rep X = (Over.star X.base).obj T :=
  (rfl)

/-- The morphism to `T` classified by a morphism to the representing scheme is its composite with
the projection to `T`, after identifying the representing scheme with the product `S × T` through
`baseHomRelRepData_rep`. -/
@[simp]
theorem baseHomEquiv_baseHomRelRepData_homEquiv (X : EllObj B) {Y : Over X.base}
    (t : Y ⟶ (baseHomRelRepData B T).rep X) :
    baseHomEquiv (((baseHomRelRepData B T).representableBy X).homEquiv t) =
      (t ≫ eqToHom (baseHomRelRepData_rep X)).left ≫ prod.snd := by
  rw [← Over.forgetAdjStar_counit_app]
  -- the bijection of `baseHomRelRepData` is that of the adjunction `Over.forgetAdjStar` by
  -- definition, and `eqToHom` is the identity since `baseHomRelRepData_rep` holds by definition
  exact ((Over.forgetAdjStar X.base).homEquiv_counit (g := t)).trans
    congr(($((Category.comp_id t).symm)).left ≫ (Over.forgetAdjStar X.base).counit.app T)

/-- Two morphisms to `baseHom B T` are equal if they give the same morphisms to `T`. -/
@[ext]
theorem baseHom_hom_ext {φ ψ : P ⟶ baseHom B T}
    (h : ∀ (X : EllObj B) (a : P.obj (op X)),
      baseHomEquiv (φ.app (op X) a) = baseHomEquiv (ψ.app (op X) a)) : φ = ψ := by
  ext X a
  exact baseHomEquiv.injective (h X.unop a)

/-- The morphism of moduli problems `P ⟶ baseHom B T` given by a natural `T`-valued invariant. -/
noncomputable def toBaseHom (t : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)), p.base ≫ t X a = t W (P.map p.op a)) :
    P ⟶ baseHom B T where
  app X := TypeCat.ofHom fun a ↦ baseHomEquiv.symm (t X.unop a)
  naturality _ _ f := by
    ext a
    refine baseHomEquiv.injective ?_
    have h := baseHomEquiv_map f.unop (baseHomEquiv.symm (t _ a))
    rw [Quiver.Hom.op_unop, Equiv.apply_symm_apply] at h
    simpa [h] using (ht f.unop a).symm

/-- The value of `toBaseHom t` at a structure `a` is the invariant `t` of `a`. -/
@[simp]
theorem baseHomEquiv_toBaseHom_app {t : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ T)}
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)), p.base ≫ t X a = t W (P.map p.op a))
    {X : EllObj B} (a : P.obj (op X)) :
    baseHomEquiv ((toBaseHom t ht).app (op X) a) = t X a :=
  (rfl)

end BaseHom

section Descent

variable (u : V.base ⟶ T)
  (hu : ∀ {W : EllObj B} (k l : W ⟶ V), P.map k.op s = P.map l.op s → k.base ≫ u = l.base ≫ u)

variable (cover : ∀ (X : EllObj B) (a : P.obj (op X)), IsFppfLocallyPullback s a)

include hu cover in
private theorem existsUnique_baseHom_app_eq :
    ∃! φ : P ⟶ baseHom B T, φ.app _ s = baseHomEquiv.symm u :=
  existsUnique_app_eq_of_isFppfLocallyPullback (baseHomRelRepData B T) _
    (fun k l h ↦ baseHomEquiv.injective (by simpa using hu k l h)) cover

/-- **Descent of an invariant.** Let `s` be a structure on `V` which covers the moduli problem
fppf-locally, and let `u` be a morphism from the base of `V` which agrees on any two lifts of the
same structure. Then `u` descends to an invariant of every structure. It is characterized by
`base_comp_descInvariant`. -/
noncomputable def descInvariant (X : EllObj B) (a : P.obj (op X)) : X.base ⟶ T :=
  baseHomEquiv ((existsUnique_baseHom_app_eq u hu cover).choose.app _ a)

/-- The descended invariant is natural: the invariant of a pull-back is the pull-back of the
invariant. -/
theorem descInvariant_naturality {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)) :
    p.base ≫ descInvariant u hu cover X a = descInvariant u hu cover W (P.map p.op a) := by
  rw [descInvariant, descInvariant, NatTrans.naturality_apply, baseHomEquiv_map]

/-- The descended invariant of `s` itself is `u`. -/
@[simp]
theorem descInvariant_self : descInvariant u hu cover V s = u := by
  rw [descInvariant, (existsUnique_baseHom_app_eq u hu cover).choose_spec.1,
    Equiv.apply_symm_apply]

/-- The descended invariant is computed by any local lift: if `k : Y ⟶ V` pulls `s` back to the
pull-back of `a` along `p : Y ⟶ X`, then `p.base` followed by the invariant of `a` is `k.base`
followed by `u`. -/
theorem base_comp_descInvariant {X Y : EllObj B} {a : P.obj (op X)} (p : Y ⟶ X) (k : Y ⟶ V)
    (h : P.map k.op s = P.map p.op a) :
    p.base ≫ descInvariant u hu cover X a = k.base ≫ u := by
  rw [descInvariant_naturality, ← h, ← descInvariant_naturality, descInvariant_self]

end Descent

/-- Two scheme-valued natural invariants of a moduli problem are equal if they agree on a structure
`s` on `V` which covers the moduli problem fppf-locally. -/
theorem invariant_ext_of_isFppfLocallyPullback
    (cover : ∀ (X : EllObj B) (a : P.obj (op X)), IsFppfLocallyPullback s a)
    {t u : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ T)}
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)),
      p.base ≫ t X a = t W (P.map p.op a))
    (hu : ∀ {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)),
      p.base ≫ u X a = u W (P.map p.op a))
    (e : t V s = u V s) : t = u := by
  have h : toBaseHom t ht = toBaseHom u hu :=
    hom_ext_of_isFppfLocallyPullback (baseHomRelRepData B T) cover
      (baseHomEquiv.injective (by simpa using e))
  funext X a
  simpa using congr(baseHomEquiv (NatTrans.app $h _ a))

end TauCeti.AlgebraicGeometry.ModuliProblem

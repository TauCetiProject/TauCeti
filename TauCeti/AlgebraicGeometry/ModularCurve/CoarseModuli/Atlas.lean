/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed

/-!
# Coarse moduli schemes from an atlas

Let `𝒫` be a moduli problem on `Ell/B`, let `V` be an elliptic curve with a level structure `s` in
`𝒫(V)`, and let `q : V.base ⟶ M` be a morphism of schemes. This file gives conditions under which
`M` is a coarse moduli scheme for `𝒫` such that `q` classifies `s`
(`TauCeti.AlgebraicGeometry.ModuliProblem.IsCoarseAtlas`). The main ones are that every level
structure is fppf locally a pullback of `s`, that `q` identifies two points of `V.base` when `s` has
the same pullback along both, and that `q` is universal for this, also over the open subschemes of
`M`.

The classifying morphism of a level structure `α` on `X` is obtained by descending the morphisms to
`V.base ⟶ M` which exist fppf locally on the base of `X`
(`TauCeti.AlgebraicGeometry.ModuliProblem.descInvariant`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.IsUniversalOver s q i`: the base change of `q` along
  `i : O ⟶ M` is universal among the morphisms which identify the points along which `s` has the
  same pullback.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsCoarseAtlas s q f`: the morphism `q` presents `M`, with
  structure morphism `f`, as the coarse moduli scheme of `𝒫`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsCoarseAtlas.coarseModuliData`: the coarse moduli data
  attached to an atlas.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.IsCoarseAtlas.isZariskiLocal_coarseModuliData`: these
  data satisfy the universal property over every open subscheme of `M`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.epi_classify`: for any coarse moduli scheme, a level
  structure of which every other is fppf locally a pullback is classified by an epimorphism.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §8.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P : ModuliProblem B} {V : EllObj B} {M : Scheme.{u}}

/-- Let `s` be a level structure on `V`, and let `q : V.base ⟶ M` and `i : O ⟶ M` be morphisms. The
morphism `q` is **universal over `i`** if its base change `V.base ×_M O ⟶ O` is universal among the
morphisms which identify the points along which `s` has the same pullback. For `i = 𝟙 M` this is a
universal property of `M`, which says that `M` is a quotient of `V.base`. -/
def IsUniversalOver (s : P.obj (op V)) (q : V.base ⟶ M) {O : Scheme.{u}} (i : O ⟶ M) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (h : pullback q i ⟶ Z),
    (∀ {W : EllObj B} (k l : W ⟶ V) (c : W.base ⟶ O) (hk : k.base ≫ q = c ≫ i)
      (hl : l.base ≫ q = c ≫ i), P.map k.op s = P.map l.op s →
        pullback.lift k.base c hk ≫ h = pullback.lift l.base c hl ≫ h) →
    ∃! φ : O ⟶ Z, pullback.snd q i ≫ φ = h

/-- The defining condition of `IsUniversalOver`. -/
theorem isUniversalOver_iff {s : P.obj (op V)} {q : V.base ⟶ M} {O : Scheme.{u}} {i : O ⟶ M} :
    IsUniversalOver s q i ↔ ∀ ⦃Z : Scheme.{u}⦄ (h : pullback q i ⟶ Z),
      (∀ {W : EllObj B} (k l : W ⟶ V) (c : W.base ⟶ O) (hk : k.base ≫ q = c ≫ i)
        (hl : l.base ≫ q = c ≫ i), P.map k.op s = P.map l.op s →
          pullback.lift k.base c hk ≫ h = pullback.lift l.base c hl ≫ h) →
      ∃! φ : O ⟶ Z, pullback.snd q i ≫ φ = h :=
  Iff.rfl

/-- A **coarse atlas** for the moduli problem `P` over `Ell/B`: an elliptic curve `V` with a level
structure `s` and a morphism `q` from its base to a `B`-scheme `M`, satisfying conditions which make
`M` a coarse moduli scheme for `P`. -/
structure IsCoarseAtlas (s : P.obj (op V)) (q : V.base ⟶ M) (f : M ⟶ B) : Prop where
  /-- The morphism `q` is a morphism over `B`. -/
  comp_structureMap : q ≫ f = V.structureMap
  /-- Every level structure is fppf locally a pullback of `s`. -/
  isFppfLocallyPullback (X : EllObj B) (α : P.obj (op X)) : IsFppfLocallyPullback s α
  /-- Points of `V.base` along which `s` has the same pullback have the same image in `M`. -/
  base_comp_eq {W : EllObj B} (k l : W ⟶ V) :
    P.map k.op s = P.map l.op s → k.base ≫ q = l.base ≫ q
  /-- Over every open subscheme `O` of `M`, the morphism `q` is universal among the morphisms which
  identify the points along which `s` has the same pullback. -/
  isUniversalOver {O : Scheme.{u}} (i : O ⟶ M) [IsOpenImmersion i] : IsUniversalOver s q i
  /-- Points of `M` over algebraically closed fields lift to `V.base`. -/
  exists_comp_eq {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ M) :
    ∃ x : Spec (.of K) ⟶ V.base, x ≫ q = t
  /-- Points `x` and `y` of `V.base` over an algebraically closed field with the same image in `M`
  lift to a point of some `W` with two arrows to `V` along which `s` has the same pullback. -/
  exists_lifts {K : Type u} [Field K] [IsAlgClosed K] {x y : Spec (.of K) ⟶ V.base} :
    x ≫ q = y ≫ q → ∃ (W : EllObj B) (k l : W ⟶ V) (e : Spec (.of K) ⟶ W.base),
      P.map k.op s = P.map l.op s ∧ e ≫ k.base = x ∧ e ≫ l.base = y

namespace IsCoarseAtlas

variable {s : P.obj (op V)} {q : V.base ⟶ M} {f : M ⟶ B} (h : IsCoarseAtlas s q f)

include h

/-- Over an algebraically closed field, every level structure is a pullback of `s`. -/
theorem exists_map_eq_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    {b : Spec (.of K) ⟶ B} {E : EllipticCurveGeom (Spec (.of K))} (α : P.obj (op ⟨_, b, E⟩)) :
    ∃ r : (⟨_, b, E⟩ : EllObj B) ⟶ V, P.map r.op s = α := by
  let X : EllObj B := ⟨_, b, E⟩
  obtain ⟨𝒰, h𝒰⟩ := (isFppfLocallyPullback_iff s α).mp (h.isFppfLocallyPullback X α)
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

/-- The classifying morphism of a level structure `α` on `X`, descended from the composites with `q`
of the morphisms to `V.base` along which `α` is fppf locally a pullback of `s`. -/
noncomputable def classify (X : EllObj B) (α : P.obj (op X)) : X.base ⟶ M :=
  descInvariant q (fun k l ↦ h.base_comp_eq k l) h.isFppfLocallyPullback X α

/-- The classifying morphisms are compatible with pullback of level structures. -/
@[reassoc, simp]
theorem classify_natural {X Y : EllObj B} (g : X ⟶ Y) (α : P.obj (op Y)) :
    h.classify X (P.map g.op α) = g.base ≫ h.classify Y α :=
  (descInvariant_naturality q _ _ g α).symm

/-- The morphism `q` classifies `s`. -/
@[simp]
theorem classify_self : h.classify V s = q := descInvariant_self q _ _

/-- The classifying morphism of a pullback of `s` along `r` is `r` followed by `q`. -/
theorem classify_map {X : EllObj B} (r : X ⟶ V) : h.classify X (P.map r.op s) = r.base ≫ q := by
  rw [h.classify_natural, h.classify_self]

/-- The classifying morphisms are morphisms over `B`. -/
@[reassoc (attr := simp)]
theorem classify_over (X : EllObj B) (α : P.obj (op X)) : h.classify X α ≫ f = X.structureMap :=
  congrFun (congrFun (invariant_ext_of_isFppfLocallyPullback
    (t := fun X α ↦ h.classify X α ≫ f) (u := fun X _ ↦ X.structureMap)
    h.isFppfLocallyPullback (fun g α ↦ by rw [h.classify_natural, Category.assoc])
    (fun g _ ↦ g.base_structureMap) (by rw [h.classify_self, h.comp_structureMap])) X) α

/-- A morphism out of `M` is determined by its composite with `q`. -/
theorem hom_ext {Z : Scheme.{u}} {φ ψ : M ⟶ Z} (hq : q ≫ φ = q ≫ ψ) : φ = ψ := by
  refine (h.isUniversalOver (𝟙 M) (pullback.fst q (𝟙 M) ≫ q ≫ φ) fun k l c hk hl _ ↦ ?_).unique
    ?_ ?_
  · rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, reassoc_of% hk, reassoc_of% hl]
  · rw [pullback.condition_assoc, Category.id_comp]
  · rw [hq, pullback.condition_assoc, Category.id_comp]

/-- The classifying morphisms have the universal property of a coarse moduli scheme over every open
subscheme of `M`. -/
theorem existsUnique_classify {O Z : Scheme.{u}} (i : O ⟶ M) [IsOpenImmersion i]
    (g : ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O),
      c ≫ i = h.classify X α → (X.base ⟶ Z))
    (hg : ∀ {X Y : EllObj B} (a : X ⟶ Y) (α : P.obj (op Y)) (c : Y.base ⟶ O)
      (hc : c ≫ i = h.classify Y α),
      g X (P.map a.op α) (a.base ≫ c)
        (by rw [Category.assoc, hc, h.classify_natural]) = a.base ≫ g Y α c hc) :
    ∃! φ : O ⟶ Z, ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O)
      (hc : c ≫ i = h.classify X α), c ≫ φ = g X α c hc := by
  -- `p` is the projection to `V` of its restriction to the inverse image of `O`. Here and below,
  -- the base of `V.baseChangeFunctor.obj T` is `T.left`, by definition of `baseChangeFunctor`
  let p := V.baseChangeFunctorHom (Over.mk (pullback.fst q i))
  have hp : p.base = pullback.fst q i := EllObj.baseChangeFunctorHom_base _
  have hcO : pullback.snd q i ≫ i = h.classify _ (P.map p.op s) := by
    rw [h.classify_map, hp]; exact pullback.condition.symm
  have hgc {X : EllObj B} {α α' : P.obj (op X)} {c c' : X.base ⟶ O} (hα : α = α') (hc' : c = c')
      (hc : c ≫ i = h.classify X α) : g X α c hc = g X α' c' (by rw [← hα, ← hc', hc]) := by
    subst hα hc'; rfl
  let m : pullback q i ⟶ Z := g _ (P.map p.op s) (pullback.snd q i) hcO
  have hm {W : EllObj B} (k : W ⟶ V) (c : W.base ⟶ O) (hk : k.base ≫ q = c ≫ i) :
      pullback.lift k.base c hk ≫ m = g W (P.map k.op s) c (by rw [h.classify_map, hk]) := by
    let a := EllObj.Hom.lift p k (pullback.lift k.base c hk)
      (by rw [hp]; exact pullback.lift_fst _ _ _)
    have ha : a ≫ p = k := EllObj.Hom.lift_comp _ _ _ _
    have hab : a.base = pullback.lift k.base c hk := EllObj.Hom.lift_base _ _ _ _
    have hac : a.base ≫ pullback.snd q i = c := by
      rw [hab]; exact pullback.lift_snd _ _ _
    have has : P.map a.op (P.map p.op s) = P.map k.op s := by
      rw [← Functor.map_comp_apply, ← op_comp, ha]
    calc pullback.lift k.base c hk ≫ m = a.base ≫ m := congrArg (· ≫ m) hab.symm
      _ = _ := (hg a (P.map p.op s) (pullback.snd q i) hcO).symm
      _ = _ := hgc has hac _
  obtain ⟨φ, hφ, hφu⟩ := h.isUniversalOver i m fun k l c hk hl hkl ↦ by
    rw [hm, hm]; exact hgc hkl rfl _
  refine ⟨φ, fun X α c hc ↦ ?_, fun ψ hψ ↦ hφu ψ (hψ (V.baseChangeFunctor.obj _) (P.map p.op s)
    (pullback.snd q i) hcO)⟩
  obtain ⟨𝒰, h𝒰⟩ := (isFppfLocallyPullback_iff s α).mp (h.isFppfLocallyPullback X α)
  refine Precoverage.ZeroHypercover.hom_ext 𝒰 fun j ↦ ?_
  obtain ⟨k, hk⟩ := h𝒰 j
  let a := X.baseChangeFunctorHom (Over.mk (𝒰.f j))
  have ha : a.base = 𝒰.f j := EllObj.baseChangeFunctorHom_base _
  have hkc : k.base ≫ q = (a.base ≫ c) ≫ i := by
    rw [← h.classify_map, hk, h.classify_natural, Category.assoc, hc]
  rw [← ha]
  calc a.base ≫ c ≫ φ = pullback.lift k.base (a.base ≫ c) hkc ≫ pullback.snd q i ≫ φ := by
        rw [pullback.lift_snd_assoc]; exact (Category.assoc _ _ _).symm
    _ = g _ (P.map k.op s) (a.base ≫ c) _ := by rw [hφ, hm]
    _ = g _ (P.map a.op α) (a.base ≫ c) _ := hgc hk rfl _
    _ = a.base ≫ g X α c hc := hg a α c hc

/-- Two level structures over an algebraically closed field with the same classifying morphism are
isomorphic. -/
theorem exists_iso_of_classify_eq {K : Type u} [Field K] [IsAlgClosed K] {b : Spec (.of K) ⟶ B}
    {E E' : EllipticCurveGeom (Spec (.of K))} {α : P.obj (op ⟨_, b, E⟩)}
    {α' : P.obj (op ⟨_, b, E'⟩)} (hα : h.classify ⟨_, b, E⟩ α = h.classify ⟨_, b, E'⟩ α') :
    ∃ σ : (⟨_, b, E⟩ : EllObj B) ≅ ⟨_, b, E'⟩, σ.hom.base = 𝟙 _ ∧ P.map σ.hom.op α' = α := by
  obtain ⟨r, rfl⟩ := h.exists_map_eq_of_isAlgClosed α
  obtain ⟨r', rfl⟩ := h.exists_map_eq_of_isAlgClosed α'
  obtain ⟨W, k, l, e, hkl, hk, hl⟩ := h.exists_lifts (x := r.base) (y := r'.base)
    (by rw [← h.classify_map, ← h.classify_map, hα])
  let p := W.baseChangeFunctorHom (Over.mk e)
  have hpk (m : W ⟶ V) : (p ≫ m).base = e ≫ m.base := by
    rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base]
    -- the base of `W.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
    rfl
  -- likewise, the base of `⟨_, b, E⟩` is `Spec K`
  let a : (⟨_, b, E⟩ : EllObj B) ⟶ W.baseChangeFunctor.obj (Over.mk e) :=
    EllObj.Hom.lift (p ≫ k) r (𝟙 (Spec (.of K))) (by rw [hpk, ← hk]; exact Category.id_comp _)
  let a' : (⟨_, b, E'⟩ : EllObj B) ⟶ W.baseChangeFunctor.obj (Over.mk e) :=
    EllObj.Hom.lift (p ≫ l) r' (𝟙 (Spec (.of K))) (by rw [hpk, ← hl]; exact Category.id_comp _)
  have ha : a ≫ p ≫ k = r := EllObj.Hom.lift_comp _ _ _ _
  have ha' : a' ≫ p ≫ l = r' := EllObj.Hom.lift_comp _ _ _ _
  have hab : a.base = 𝟙 (Spec (.of K)) := EllObj.Hom.lift_base _ _ _ _
  have hab' : a'.base = 𝟙 (Spec (.of K)) := EllObj.Hom.lift_base _ _ _ _
  have : IsIso a := (EllObj.isIso_iff_isIso_base _ a).2
    (hab ▸ inferInstanceAs (IsIso (𝟙 (Spec (.of K)))))
  have : IsIso a' := (EllObj.isIso_iff_isIso_base _ a').2
    (hab' ▸ inferInstanceAs (IsIso (𝟙 (Spec (.of K)))))
  refine ⟨asIso a ≪≫ (asIso a').symm, ?_, ?_⟩
  · have h₁ : (a ≫ inv a').base ≫ a'.base = a.base := by
      rw [← EllObj.comp_base, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hab, hab'] at h₁
    exact (Category.comp_id _).symm.trans h₁
  · have h₁ : (asIso a ≪≫ (asIso a').symm).hom ≫ r' = (a ≫ p) ≫ l := by
      rw [← ha', Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
        IsIso.inv_hom_id_assoc, Category.assoc]
    have h₂ (m : W ⟶ V) : P.map ((a ≫ p) ≫ m).op s = P.map (a ≫ p).op (P.map m.op s) := by
      rw [op_comp, Functor.map_comp_apply]
    calc P.map (asIso a ≪≫ (asIso a').symm).hom.op (P.map r'.op s)
        = P.map ((a ≫ p) ≫ l).op s := by rw [← Functor.map_comp_apply, ← op_comp, h₁]
      _ = P.map ((a ≫ p) ≫ k).op s := by rw [h₂, h₂, hkl]
      _ = P.map r.op s := by rw [Category.assoc, ha]

/-- The coarse moduli data attached to a coarse atlas. The definition is exposed because the
statements about its structure map and classifying morphisms only typecheck when its scheme unfolds
to `M`. -/
@[expose, simps M structureMap classify]
noncomputable def coarseModuliData : CoarseModuliData P where
  M := M
  structureMap := f
  classify := h.classify
  classify_over := h.classify_over
  classify_natural := h.classify_natural
  universal Z g hg := by
    obtain ⟨φ, hφ, hφu⟩ := h.existsUnique_classify (𝟙 M) (fun X α _ _ ↦ g X α)
      fun a α _ _ ↦ hg a α
    exact ⟨φ, fun X α ↦ hφ X α _ (Category.comp_id _), fun ψ hψ ↦ hφu ψ fun X α c hc ↦ by
      rw [← hψ, ← hc, Category.comp_id]⟩
  surjective_algClosed K _ _ t := by
    obtain ⟨x, hx⟩ := h.exists_comp_eq t
    let p := V.baseChangeFunctorHom (Over.mk x)
    -- `V.baseChangeFunctor.obj (Over.mk x)` is `⟨_, x ≫ V.structureMap, V.curve.baseChange x⟩`, by
    -- definition of `baseChangeFunctor`
    exact ⟨x ≫ V.structureMap, V.curve.baseChange x, P.map p.op s,
      (h.classify_map p).trans ((congrArg (· ≫ q) (EllObj.baseChangeFunctorHom_base _)).trans hx)⟩
  injective_algClosed _ _ _ _ _ _ _ _ hα := h.exists_iso_of_classify_eq hα

/-- The coarse moduli data attached to a coarse atlas are Zariski-local. -/
theorem isZariskiLocal_coarseModuliData : h.coarseModuliData.IsZariskiLocal :=
  CoarseModuliData.isZariskiLocal_iff.mpr fun _ _ i hi g hg ↦
    -- the target of `i` is `h.coarseModuliData.M`, which is `M` by `coarseModuliData_M`
    have : IsOpenImmersion (Y := M) i := hi
    h.existsUnique_classify (M := M) i g hg

end IsCoarseAtlas

end TauCeti.AlgebraicGeometry.ModuliProblem

namespace TauCeti.AlgebraicGeometry.CoarseModuliData

/-- Suppose that every level structure is fppf locally a pullback of the level structure `s` on `V`.
Then the morphism from the base of `V` to the coarse moduli scheme which classifies `s` is an
epimorphism of schemes. -/
theorem epi_classify {B : Scheme.{u}} {P : ModuliProblem B} (C : CoarseModuliData P) {V : EllObj B}
    {s : P.obj (op V)}
    (cover : ∀ (X : EllObj B) (a : P.obj (op X)), ModuliProblem.IsFppfLocallyPullback s a) :
    Epi (C.classify V s) where
  left_cancellation φ ψ h := C.hom_ext fun X a ↦ congrFun₂
    (ModuliProblem.invariant_ext_of_isFppfLocallyPullback cover
      (t := fun X a ↦ C.classify X a ≫ φ) (u := fun X a ↦ C.classify X a ≫ ψ)
      (by simp) (by simp) h) X a

end TauCeti.AlgebraicGeometry.CoarseModuliData

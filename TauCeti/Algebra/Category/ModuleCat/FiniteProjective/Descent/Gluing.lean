/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf
public import TauCeti.Algebra.Category.Ring.Presheaf.Gluing
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Prestack
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Gluing of elements and morphisms of finite projective modules

Let `R` be a presheaf of commutative rings on a category `C` and `f i : X i ⟶ S` a family of
morphisms. If compatible sections of `R` along `f` lift to `R(S)` (`TauCeti.HasScalarGluing`), then
so do compatible elements of a finite projective module over `R(S)`, by the coordinates of a dual
basis. If `R` satisfies the sheaf condition for `f` (`Presieve.IsSheafFor`), then the functor from
finite projective modules over `R(S)` to descent data along `f` is fully faithful, and conversely.

## Main definitions

* `TauCeti.finiteProjectiveOver.IsInvariant`: a family of elements `x i` of the modules `D i` of a
  descent datum `D` which is compatible with its transition morphisms.

## Main statements

* `TauCeti.finiteProjectiveOver.isInvariant_toDescentData_obj_iff`: invariance for the descent datum
  of a module over `S`.
* `TauCeti.HasScalarGluing.exists_oneTmul_eq`,
  `TauCeti.finiteProjectiveOver.eq_of_injective_of_forall_oneTmul_eq`: gluing elements of a finite
  projective module.
* `CategoryTheory.Presieve.IsSheafFor.nonempty_fullyFaithful_toDescentData`: descent of morphisms.
* `TauCeti.finiteProjectiveOver.isSheafFor_of_full_of_faithful`: descent of morphisms implies the
  sheaf condition.
* `TauCeti.finiteProjectiveOver.isEquivalence_toDescentData_of_subsingleton`: the case of zero
  rings.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, file
  `Algebra/Category/ModuleCat/FiniteProjective/Descent/Gluing.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N), the descent of morphisms of
  modules.
-/

public section

open CategoryTheory.Functor (finiteProjectiveOver)

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor (mapCompIso mapCompIso_hom mapCompIso_inv)
open CategoryTheory.Pseudofunctor.DescentData (homApp homApp_eq objIsoMk toDescentData_map_eq_iff)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {ι : Type t} {S : C}
  {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- An element of a finite projective module `M` over `S` is determined by its restrictions to the
`X i`. -/
theorem eq_of_injective_of_forall_oneTmul_eq
    (h : Function.Injective (fun a : R.obj (op S) ↦ fun i ↦ (R.map (f i).op).hom a))
    (M : Fiber R S) {m m' : carrier M}
    (hm : ∀ i, oneTmul (f i) M m = oneTmul (f i) M m') : m = m' := by
  obtain ⟨n, e, l, hl, -⟩ := exists_dualBasis M
  rw [← hl m, ← hl m']
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (· • e a) ?_
  apply h
  funext i
  exact (functional_oneTmul _ _ _).symm.trans
    ((congrArg (functional (f i) (l a)) (hm i)).trans (functional_oneTmul _ _ _))

/-- Compatible elements of the restrictions of a finite projective module `M` to the `X i` come from
an element of `M`. -/
theorem _root_.TauCeti.HasScalarGluing.exists_oneTmul_eq (h : HasScalarGluing R f) (M : Fiber R S)
    {t : ∀ i, carrier (pullbackObj (f i) M)}
    (ht : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q), restrict (f i) u q hu M (t i) = restrict (f j) v q hv M (t j)) :
    ∃ m, ∀ i, oneTmul (f i) M m = t i := by
  obtain ⟨n, e, l, -, hl⟩ := exists_dualBasis M
  choose a ha using fun b ↦ hasScalarGluing_iff.mp h
    (fun i ↦ functional (f i) (l b) (t i)) fun i j Y u v huv ↦ by
    -- The restriction maps of `R ⋙ forget CommRingCat` are those of `R`.
    change (R.map u.op).hom _ = (R.map v.op).hom _
    rw [← functional_restrict (f i) u _ rfl, ← functional_restrict (f j) v _ huv.symm,
      ht _ u v rfl huv.symm]
  refine ⟨∑ b, a b • e b, fun i ↦ ?_⟩
  rw [map_sum, ← hl (f i) (t i)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [LinearMap.map_smulₛₗ, ha]

/-! ### Invariant families of elements of a descent datum -/

/-- The transition morphisms of a descent datum are compatible with the restriction maps. -/
theorem linearMap_hom_restrict (D : (finiteProjectiveOver R).DescentData f) {Y Z : C} (q : Y ⟶ S)
    {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q) (g : Z ⟶ Y)
    {gq : Z ⟶ S} {gu : Z ⟶ X i} {gv : Z ⟶ X j} (hgu : g ≫ u = gu)
    (hgv : g ≫ v = gv) (hu' : gu ≫ f i = gq) (hv' : gv ≫ f j = gq) (y) :
    linearMap (D.hom gq gu gv hu' hv') (restrict u g gu hgu _ y) =
      restrict v g gv hgv _ (linearMap (D.hom q u v hu hv) y) := by
  rw [← D.pullHom_hom g q gq (by rw [← hu, ← Category.assoc, hgu, hu']) u v hu hv
    gu gv hgu hgv, linearMap_pullHom]

/-- A family of elements `x i` of the modules of a descent datum `D` is *invariant* if the
transition morphisms of `D` send the restriction of `x i` to the restriction of `x j`. -/
def IsInvariant (D : (finiteProjectiveOver R).DescentData f) (x : ∀ i, carrier (D.obj i)) : Prop :=
  ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
    (hv : v ≫ f j = q), linearMap (D.hom q u v hu hv) (oneTmul u _ (x i)) = oneTmul v _ (x j)

variable {D : (finiteProjectiveOver R).DescentData f}

/-- Invariance of a family of elements in terms of the transition morphisms. -/
theorem isInvariant_iff {x : ∀ i, carrier (D.obj i)} : IsInvariant D x ↔
    ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q), linearMap (D.hom q u v hu hv) (oneTmul u _ (x i)) = oneTmul v _ (x j) :=
  Iff.rfl

/-- The zero family is invariant. -/
theorem IsInvariant.zero (D : (finiteProjectiveOver R).DescentData f) :
    IsInvariant D 0 := fun Y q i j u v hu hv ↦ by simp

/-- The sum of two invariant families is invariant. -/
theorem IsInvariant.add {x y : ∀ i, carrier (D.obj i)} (hx : IsInvariant D x)
    (hy : IsInvariant D y) : IsInvariant D (x + y) := fun Y q i j u v hu hv ↦ by
  simp only [Pi.add_apply, map_add, hx q u v hu hv, hy q u v hu hv]

/-- The multiple of an invariant family by an element of `R(S)` is invariant. -/
theorem IsInvariant.smul {x : ∀ i, carrier (D.obj i)} (hx : IsInvariant D x) (a : R.obj (op S)) :
    IsInvariant D fun i ↦ (R.map (f i).op).hom a • x i := fun Y q i j u v hu hv ↦ by
  rw [(oneTmul u _).map_smulₛₗ, (oneTmul v _).map_smulₛₗ, map_smul, hx q u v hu hv,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hu, hv]

/-- For the descent datum of a finite projective module `M` over `S`, a family of elements is
invariant if and only if it is compatible in the sense of
`TauCeti.HasScalarGluing.exists_oneTmul_eq`. -/
theorem isInvariant_toDescentData_obj_iff {M : Fiber R S}
    {t : ∀ i, carrier (pullbackObj (f i) M)} :
    IsInvariant (((finiteProjectiveOver R).toDescentData f).obj M) t ↔
      ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
        (hv : v ≫ f j = q), restrict (f i) u q hu M (t i) = restrict (f j) v q hv M (t j) := by
  refine forall₅_congr fun Y q i j u ↦ forall₃_congr fun v hu hv ↦ ?_
  -- The transition morphisms of the descent datum of `M` are composites of `mapCompIso`.
  have hi : linearMap (mapCompIso (finiteProjectiveOver R) (f j) v q hv M).hom
      (restrict (f i) u q hu M (t i)) =
        linearMap ((((finiteProjectiveOver R).toDescentData f).obj M).hom q u v hu hv)
          (oneTmul u _ (t i)) := by
    rw [restrict_apply, ← linearMap_comp_apply, mapCompIso_inv, mapCompIso_hom]; rfl
  have hj := linearMap_mapCompIso_hom_restrict (f j) v q hv M (t j)
  exact ⟨fun h ↦ linearMap_injective_of_isIso _ (hi.trans (h.trans hj.symm)),
    fun h ↦ hi.symm.trans ((congrArg _ h).trans hj)⟩

/-- The restrictions to the `X i` of an element of a module over `S` form an invariant family. -/
theorem isInvariant_oneTmul (M : Fiber R S) (m : carrier M) :
    IsInvariant (((finiteProjectiveOver R).toDescentData f).obj M) fun i ↦ oneTmul (f i) M m :=
  isInvariant_toDescentData_obj_iff.mpr fun _ _ _ _ _ _ _ _ ↦ by
    rw [restrict_oneTmul, restrict_oneTmul]

/-! ### Gluing of morphisms -/

/-- Evaluate a commuting descent square on a section pulled back from the base.
The target transition may be the ordinary comparison or a twisted transition. -/
theorem linearMap_transition_oneTmul {M N : Fiber R S}
    {α : ∀ i, pullbackObj (f i) M ⟶ pullbackObj (f i) N} {Y : C} {q : Y ⟶ S} {i j : ι}
    {u : Y ⟶ X i} {v : Y ⟶ X j} {hu : u ≫ f i = q} {hv : v ≫ f j = q}
    {τ : pullbackObj u (pullbackObj (f i) N) ⟶ pullbackObj v (pullbackObj (f j) N)}
    (h : pullbackMap u (α i) ≫ τ =
      ((mapCompIso (finiteProjectiveOver R) (f i) u q hu M).inv ≫
        (mapCompIso (finiteProjectiveOver R) (f j) v q hv M).hom) ≫ pullbackMap v (α j))
    (x : carrier M) :
    linearMap τ (oneTmul u _ (linearMap (α i) (oneTmul (f i) M x))) =
      linearMap (mapCompIso (finiteProjectiveOver R) (f j) v q hv N).hom
        (restrict (f j) v q hv N (linearMap (α j) (oneTmul (f j) M x))) := by
  have h1 := congrArg (fun k ↦ linearMap k (oneTmul u _ (oneTmul (f i) M x))) h
  beta_reduce at h1
  rw [linearMap_comp_apply, linearMap_map_oneTmul, linearMap_comp_apply,
    linearMap_mapCompIso_inv_hom_oneTmul, linearMap_map_oneTmul,
    ← linearMap_mapCompIso_hom_restrict (f j) v q hv] at h1
  exact h1

/-- If `R` satisfies the sheaf condition for `f`, then morphisms between finite projective modules
satisfy descent along `f`. This is `CommAlgCat.isPrestackFor_comp_fullsubcategory` for a presheaf of
rings. -/
theorem _root_.CategoryTheory.Presieve.IsSheafFor.nonempty_fullyFaithful_toDescentData
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    Nonempty ((finiteProjectiveOver R).toDescentData f).FullyFaithful :=
  -- The presheaf of sets underlying `toCommAlgCatOp R` is `R ⋙ forget CommRingCat` by definition.
  (Pseudofunctor.isPrestackFor_ofArrows_iff _ f).1
    (CommAlgCat.isPrestackFor_comp_fullsubcategory (toCommAlgCatOp R)
      (CommAlgCat.finiteProjective _) (fun _ ↦ le_rfl) h)

/-- Multiplication by a section of the presheaf of rings. -/
private noncomputable def scalar (M : Fiber R S) (a : R.obj (op S)) : M ⟶ M :=
  homOfLinearMap (a • LinearMap.id)

private theorem linearMap_scalar (M : Fiber R S) (a : R.obj (op S)) (x : carrier M) :
    linearMap (scalar M a) x = a • x := by rw [scalar, linearMap_homOfLinearMap]; rfl

private theorem pullbackMap_scalar {Y : C} (u : Y ⟶ S) (M : Fiber R S) (a : R.obj (op S)) :
    pullbackMap u (scalar M a) = scalar (pullbackObj u M) ((R.map u.op).hom a) := by
  refine hom_ext fun x ↦ ?_
  rw [linearMap_map_oneTmul, linearMap_scalar, linearMap_scalar, LinearMap.map_smulₛₗ]

/-- Compatible scalars act on every descent datum. -/
private noncomputable def scalarOfCompatible (D : (finiteProjectiveOver R).DescentData f)
    (c : ∀ i, R.obj (op (X i)))
    (hc : Presieve.Arrows.Compatible (R ⋙ forget CommRingCat) f c) : D ⟶ D where
  hom i := scalar (D.obj i) (c i)
  comm Y q i j u v hu hv := by
    -- Express the descent datum projections as pullbacks to apply pullbackMap_scalar.
    change pullbackMap u (scalar (D.obj i) (c i)) ≫ D.hom q u v hu hv =
      D.hom q u v hu hv ≫ pullbackMap v (scalar (D.obj j) (c j))
    -- The restriction maps of `R ⋙ forget CommRingCat` are those of `R`.
    have h : (R.map u.op).hom (c i) = (R.map v.op).hom (c j) := hc i j Y u v (hu.trans hv.symm)
    refine linearMap_injective (LinearMap.ext fun x ↦ ?_)
    simp only [pullbackMap_scalar, linearMap_comp_apply, linearMap_scalar, map_smul, h]

/-- Descent of morphisms of finite projective modules implies the sheaf condition for the ring. -/
theorem isSheafFor_of_full_of_faithful [((finiteProjectiveOver R).toDescentData f).Full]
    [((finiteProjectiveOver R).toDescentData f).Faithful] :
    Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro (c : ∀ i, R.obj (op (X i))) hc
  let M := ofModule S R (R.obj (op S))
  let e := ofModuleEquiv S R (R.obj (op S))
  let F := (finiteProjectiveOver R).toDescentData f
  obtain ⟨φ, hφ⟩ := F.map_surjective (scalarOfCompatible (F.obj M) c hc)
  have hφ' (i) : pullbackMap (f i) φ = scalar (pullbackObj (f i) M) (c i) :=
    ((toDescentData_map_eq_iff φ _).mp hφ i).trans (homApp_eq _ i)
  refine ⟨e (linearMap φ (e.symm 1)), fun i ↦ ?_, fun a ha ↦ ?_⟩
  · have he (x) : functional (f i) e.toLinearMap (oneTmul (f i) M x) = (R.map (f i).op).hom (e x) :=
      functional_oneTmul (f i) e.toLinearMap x
    have h := congrArg (functional (f i) e.toLinearMap) (linearMap_map_oneTmul (f i) φ (e.symm 1))
    simp only [hφ', linearMap_scalar, map_smul, he, LinearEquiv.apply_symm_apply, map_one,
      smul_eq_mul, mul_one] at h
    exact h.symm
  · have h : scalar M a = φ := by
      refine F.map_injective (((toDescentData_map_eq_iff _ _).mpr fun i ↦ ?_).trans hφ.symm)
      exact ((pullbackMap_scalar (f i) M a).trans (congrArg (scalar _) (ha i))).trans
        (homApp_eq (scalarOfCompatible (F.obj M) c hc) i).symm
    rw [← h, linearMap_scalar, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- When the base ring `R(S)` vanishes, descent along every family over `S` is effective. -/
theorem isEquivalence_toDescentData_of_subsingleton [Subsingleton (R.obj (op S))] :
    ((finiteProjectiveOver R).toDescentData f).IsEquivalence := by
  have hsub {Y : C} (q : Y ⟶ S) (M : Fiber R Y) : Subsingleton (carrier M) :=
    let _ : Module (R.obj (op S)) (carrier M) := Module.compHom _ (R.map q.op).hom
    Module.subsingleton (R.obj (op S)) _
  have hhom {Y : C} (q : Y ⟶ S) (M N : Fiber R Y) : Subsingleton (M ⟶ N) :=
    have := hsub q N
    ⟨fun _ _ ↦ linearMap_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  exact
    { faithful := ⟨fun {M N} _ _ _ ↦ (hhom (𝟙 S) M N).elim _ _⟩
      full := ⟨fun ψ ↦ ⟨homOfLinearMap 0,
        (toDescentData_map_eq_iff _ ψ).mpr fun i ↦ (hhom (f i) _ _).elim _ _⟩⟩
      essSurj := ⟨fun D ↦ ⟨ofModule S R PUnit, ⟨objIsoMk (fun i ↦
        { hom := homOfLinearMap 0
          inv := homOfLinearMap 0
          hom_inv_id := (hhom (f i) _ _).elim _ _
          inv_hom_id := (hhom (f i) _ _).elim _ _ }) fun _ q _ _ _ _ _ _ ↦
          (hhom q _ _).elim _ _⟩⟩⟩ }

end TauCeti.finiteProjectiveOver

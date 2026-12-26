/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.CechDolbeault.Basic

/-!
# The Dolbeault isomorphism for a holomorphic vector bundle on a Riemann surface

Let `V` be a holomorphic vector bundle of finite rank over a Hausdorff σ-compact Riemann surface
`X`. This file constructs the Dolbeault isomorphism

`{smooth (0,1)-forms with values in V} / ∂bar {smooth sections of V} ≃ H¹(X, 𝒪(V))`

of complex vector spaces, where the right side is the first Čech cohomology of the sheaf of
holomorphic sections of `V`.

On an open cover `U`, a form `η` and a cocycle `c` correspond (`TauCeti.cechDolbeault F V U`) when
there are smooth sections `g i` over the `U i` with `η = ∂bar (g i)` and `c i j = g j - g i`. The
isomorphism sends the class of `η` to the class of any such `c`. Every form corresponds to some
cocycle, since `∂bar` is locally solvable. Two cocycles which correspond to the same form are
compared on the common refinement of their covers, where their difference corresponds to the form
`0` and so is a coboundary. On a σ-compact surface a smooth partition of unity shows that every
cocycle corresponds to a form, which gives surjectivity.

In particular `H¹(X, 𝒪(V))` vanishes exactly when every smooth `(0,1)`-form with values in `V` is
`∂bar` of a smooth section, and it is finite-dimensional whenever the cokernel of `∂bar` is.

## Main definitions

* `TauCeti.dolbeaultMap F V`: the class in `H¹(X, 𝒪(V))` of a smooth `(0,1)`-form.
* `TauCeti.dolbeaultEquiv F V`: the Dolbeault isomorphism.

## Main results

* `TauCeti.dolbeaultMap_eq_of_mem_cechDolbeault`: the class of a form is the class of any cocycle
  which corresponds to it, on any open cover.
* `TauCeti.dolbeaultMap_eq_zero_iff`: the class of a form vanishes exactly when the form is `∂bar`
  of a smooth section.
* `TauCeti.dbarSmoothL_surjective_iff_subsingleton_holomorphicSectionCechCohomology_one`: `∂bar` is
  onto exactly when `H¹(X, 𝒪(V)) = 0`.
* `TauCeti.finite_cechCohomology_one_of_finite_quotient_range_dbarSmoothL`: if the cokernel of
  `∂bar` on smooth sections is finite-dimensional, so is `H¹(X, 𝒪(V))`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §15 (Theorem 15.14, Dolbeault's theorem for
  the structure sheaf).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 2.6.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Set TopologicalSpace TauCeti.Topology
  TauCeti.Topology.CechOne
open scoped ContDiff Manifold

universe u v

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : X → Type v} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]

local instance instVectorBundleRealDolbeaultIsomorphism : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable {ι κ : Type u} {U : ι → Opens (TopCat.of X)} {W : κ → Opens (TopCat.of X)}
  {η : smoothZeroOneSections F V}

/-- The class in `H¹(X, 𝒪(V))` of a cocycle vanishes exactly when a form corresponding to it is
`∂bar` of a global smooth section. -/
theorem toCechCohomology_toHomology_eq_zero_iff_of_mem_cechDolbeault (hU : IsOpenCover U)
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} (h : (c, η) ∈ cechDolbeault F V U) :
    (toCechCohomology (ModuleCat.{max u v} ℂ) 1 U hU).app _ (toHomology _ U c) = 0 ↔
      η ∈ (dbarSmoothL F V).range :=
  (toCechCohomology_toHomology_eq_zero_iff _ hU c).trans
    (hU.exists_d₀₁_eq_iff_mem_range_dbarSmoothL h)

/-- Two cocycles, possibly on different covers, which correspond to the same form have the same
class in `H¹(X, 𝒪(V))`. -/
theorem toCechCohomology_toHomology_eq_of_mem_cechDolbeault (hU : IsOpenCover U)
    (hW : IsOpenCover W) {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U}
    {c' : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W} (h : (c, η) ∈ cechDolbeault F V U)
    (h' : (c', η) ∈ cechDolbeault F V W) :
    (toCechCohomology (ModuleCat.{max u v} ℂ) 1 U hU).app _ (toHomology _ U c) =
      (toCechCohomology (ModuleCat.{max u v} ℂ) 1 W hW).app _ (toHomology _ W c') := by
  -- On the common refinement the difference of the two cocycles corresponds to the form `0`.
  have hsub := sub_mem
    (cocyclesMap₁_mem_cechDolbeault (W := fun p : ι × κ ↦ U p.1 ⊓ W p.2)
      ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩ h)
    (cocyclesMap₁_mem_cechDolbeault (W := fun p : ι × κ ↦ U p.1 ⊓ W p.2)
      ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩ h')
  rw [Prod.mk_sub_mk, sub_self] at hsub
  have h0 := (toCechCohomology_toHomology_eq_zero_iff_of_mem_cechDolbeault (hU.inf hW) hsub).2
    (zero_mem _)
  rwa [map_sub, map_sub, toCechCohomology_toHomology_cocyclesMap₁ _ hU,
    toCechCohomology_toHomology_cocyclesMap₁ _ hW, sub_eq_zero] at h0

/-! ### The class of a form -/

variable [T2Space X]

variable (F V) in
/-- The linear map from forms to classes, characterized by its values on corresponding pairs. -/
private theorem exists_linearMap_eq_of_mem_cechDolbeault :
    ∃ φ : smoothZeroOneSections F V →ₗ[ℂ] holomorphicSectionCechCohomology 𝓘(ℂ) F V 1,
      ∀ {ι : Type u} {U : ι → Opens (TopCat.of X)} (hU : IsOpenCover U)
        {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} {η : smoothZeroOneSections F V},
        (c, η) ∈ cechDolbeault F V U →
          φ η = (toCechCohomology (ModuleCat.{max u v} ℂ) 1 U hU).app _ (toHomology _ U c) := by
  choose W c h using exists_pointOpenCover_mem_cechDolbeault (F := F) (V := V)
  refine ⟨{
    toFun η := (toCechCohomology (ModuleCat.{max u v} ℂ) 1 (W η).opens (W η).isOpenCover).app _
      (toHomology _ (W η).opens (c η))
    map_add' η η' := ?_
    map_smul' a η := ?_ }, fun hU _ _ h' ↦
      toCechCohomology_toHomology_eq_of_mem_cechDolbeault (W _).isOpenCover hU (h _) h'⟩
  · -- Add the two cocycles on the common refinement of their covers.
    let T (p : X × X) : Opens (TopCat.of X) := (W η).opens p.1 ⊓ (W η').opens p.2
    let φ : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ (W η).opens :=
      ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
    let φ' : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ (W η').opens :=
      ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
    rw [toCechCohomology_toHomology_eq_of_mem_cechDolbeault (W (η + η')).isOpenCover
      ((W η).isOpenCover.inf (W η').isOpenCover) (h (η + η')) (add_mem
        (cocyclesMap₁_mem_cechDolbeault φ (h η)) (cocyclesMap₁_mem_cechDolbeault φ' (h η'))),
      map_add, map_add, toCechCohomology_toHomology_cocyclesMap₁ _ (W η).isOpenCover,
      toCechCohomology_toHomology_cocyclesMap₁ _ (W η').isOpenCover]
  · rw [toCechCohomology_toHomology_eq_of_mem_cechDolbeault (W (a • η)).isOpenCover
      (W η).isOpenCover (h (a • η)) (Submodule.smul_mem _ a (h η)), map_smul, map_smul,
      RingHom.id_apply]

variable (F V) in
/-- **The cohomology class of a `(0,1)`-form.** On a Hausdorff Riemann surface, the complex linear
map which sends a smooth `(0,1)`-form `η` with values in a holomorphic vector bundle `V` to a class
in `H¹(X, 𝒪(V))`: if `η = ∂bar (g i)` on the members `U i` of an open cover, it is the class of
the cocycle `g j - g i` (`TauCeti.dolbeaultMap_eq_of_mem_cechDolbeault`). -/
def dolbeaultMap : smoothZeroOneSections F V →ₗ[ℂ] holomorphicSectionCechCohomology 𝓘(ℂ) F V 1 :=
  (exists_linearMap_eq_of_mem_cechDolbeault F V).choose

/-- The class of a form is the class of any cocycle which corresponds to it, on any open cover. -/
theorem dolbeaultMap_eq_of_mem_cechDolbeault (hU : IsOpenCover U)
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} (h : (c, η) ∈ cechDolbeault F V U) :
    dolbeaultMap F V η =
      (toCechCohomology (ModuleCat.{max u v} ℂ) 1 U hU).app _ (toHomology _ U c) :=
  (exists_linearMap_eq_of_mem_cechDolbeault F V).choose_spec hU h

/-- The class of a smooth `(0,1)`-form vanishes exactly when the form is `∂bar` of a global smooth
section. -/
theorem dolbeaultMap_eq_zero_iff : dolbeaultMap F V η = 0 ↔ η ∈ (dbarSmoothL F V).range := by
  obtain ⟨W, c, h⟩ := exists_pointOpenCover_mem_cechDolbeault η
  rw [dolbeaultMap_eq_of_mem_cechDolbeault W.isOpenCover h,
    toCechCohomology_toHomology_eq_zero_iff_of_mem_cechDolbeault W.isOpenCover h]

@[simp]
theorem ker_dolbeaultMap : (dolbeaultMap F V).ker = (dbarSmoothComplexL F V).range := by
  ext η
  rw [LinearMap.mem_ker, dolbeaultMap_eq_zero_iff]
  simp

variable [SigmaCompactSpace X]

variable (F V) in
/-- **Every class comes from a form.** On a Hausdorff σ-compact Riemann surface, every class in
`H¹(X, 𝒪(V))` is the class of a smooth `(0,1)`-form with values in `V`. -/
theorem dolbeaultMap_surjective : Function.Surjective (dolbeaultMap F V) := by
  intro x
  obtain ⟨W, c, rfl⟩ := exists_toCechCohomology_toHomology_eq x
  obtain ⟨η, h⟩ := W.isOpenCover.exists_mem_cechDolbeault c
  exact ⟨η, dolbeaultMap_eq_of_mem_cechDolbeault W.isOpenCover h⟩

/-! ### The isomorphism -/

variable (F V) in
/-- **The Dolbeault isomorphism.** Let `V` be a holomorphic vector bundle of finite rank on a
Hausdorff σ-compact Riemann surface `X`. The smooth `(0,1)`-forms with values in `V`, modulo `∂bar`
of the smooth sections of `V`, are the first Čech cohomology `H¹(X, 𝒪(V))` of the sheaf of
holomorphic sections of `V`, as complex vector spaces. -/
def dolbeaultEquiv : (smoothZeroOneSections F V ⧸ (dbarSmoothComplexL F V).range) ≃ₗ[ℂ]
    holomorphicSectionCechCohomology 𝓘(ℂ) F V 1 :=
  (Submodule.quotEquivOfEq _ _ ker_dolbeaultMap.symm).trans
    ((dolbeaultMap F V).quotKerEquivOfSurjective (dolbeaultMap_surjective F V))

@[simp]
theorem dolbeaultEquiv_mk (η : smoothZeroOneSections F V) :
    dolbeaultEquiv F V (Submodule.Quotient.mk η) = dolbeaultMap F V η := by
  simp [dolbeaultEquiv]

/-- The inverse of the Dolbeault isomorphism sends the class of a cocycle to the class of any form
which corresponds to it. -/
theorem dolbeaultEquiv_symm_eq_of_mem_cechDolbeault (hU : IsOpenCover U)
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} (h : (c, η) ∈ cechDolbeault F V U) :
    (dolbeaultEquiv F V).symm
      ((toCechCohomology (ModuleCat.{max u v} ℂ) 1 U hU).app _ (toHomology _ U c)) =
        Submodule.Quotient.mk η := by
  rw [LinearEquiv.symm_apply_eq, dolbeaultEquiv_mk, dolbeaultMap_eq_of_mem_cechDolbeault hU h]

variable (F V) in
/-- **Vanishing in Dolbeault form.** `H¹(X, 𝒪(V)) = 0` exactly when every smooth `(0,1)`-form with
values in `V` is `∂bar` of a smooth section of `V`. -/
theorem dbarSmoothL_surjective_iff_subsingleton_holomorphicSectionCechCohomology_one :
    Function.Surjective (dbarSmoothL F V) ↔
      Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) := by
  rw [← (dolbeaultEquiv F V).toEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    LinearMap.range_eq_top, ← restrictScalars_dbarSmoothComplexL, LinearMap.coe_restrictScalars]

variable (F V) in
/-- **`H¹(X, 𝒪(V))` is finite-dimensional if the cokernel of `∂bar` is.** On a Hausdorff
σ-compact Riemann surface, if the smooth `V`-valued `(0,1)`-forms modulo `∂bar` of smooth sections
are finite-dimensional over `ℝ`, then the first Čech cohomology of the sheaf of holomorphic sections
of `V` is finite-dimensional over `ℂ`. -/
theorem finite_cechCohomology_one_of_finite_quotient_range_dbarSmoothL
    [Module.Finite ℝ (smoothZeroOneSections F V ⧸ (dbarSmoothL F V).range)] :
    Module.Finite ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) := by
  have hr : (dbarSmoothComplexL F V).range.restrictScalars ℝ = (dbarSmoothL F V).range := by
    ext
    simp
  have := Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ hr.symm).trans
    (Submodule.Quotient.restrictScalarsEquiv ℝ (dbarSmoothComplexL F V).range))
  have := Module.Finite.of_restrictScalars_finite ℝ ℂ
    (smoothZeroOneSections F V ⧸ (dbarSmoothComplexL F V).range)
  exact Module.Finite.equiv (dolbeaultEquiv F V)

end TauCeti

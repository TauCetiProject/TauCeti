/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Transpose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Transposes of pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ` and `μ` a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`). Let `E`, `F`, `E'` and `F'` be smooth complex vector bundles
of finite rank over `M`, with fibrewise complex-bilinear pairings `βE x : E x × E' x → ℂ` and
`β x : F x × F' x → ℂ`, smooth on smooth sections. An operator `Q : Γ(F') → Γ(E')` is a
**transpose** of `P : Γ(E) → Γ(F)` for these pairings and `μ` when

`∫ β (P u) v dμ = ∫ βE u (Q v) dμ`

for all compactly supported smooth sections `u` of `E` and `v` of `F'`. For the evaluation pairings
of `E` and `F` with their dual bundles this is the usual transpose `Γ(F*) → Γ(E*)`, by which a
pseudodifferential operator acts on distributional sections; for the trivial line bundle with the
product pairing it is the scalar transpose of
`TauCeti.Analysis.Pseudodifferential.Manifold.Transpose`. The pairings are complex-bilinear, not
Hermitian.

This file shows that if `βE` is nondegenerate, every `βE x` being a bijection of `E x` onto the
functionals on `E' x`, then a properly supported transpose of a classical pseudodifferential
operator `P` of order `m` from `E` to `F` (`TauCeti.sectionClassicalPseudodifferentialOperators`)
is a classical pseudodifferential operator of order `m` from `F'` to `E'`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_eq`). Its principal
symbol is the transpose of that of `P` at the opposite covector: for every covector `ξ ∈ T*ₓM`,
`u ∈ E x` and `w ∈ F' x`,

`βE x u (σ_m(Q)(x, ξ) w) = β x (σ_m(P)(x, -ξ) u) w`

(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq`). This is the
bundle form of the scalar `TauCeti.classicalPrincipalSymbol_eq_neg_of_forall_integral_mul_eq`.

## The argument

The proof reduces to the scalar theorem
`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_integral_mul_eq`, in the same way as
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint` reduces formal adjoints
between bundles to the scalar case. For a smooth section `s` of `E` and a compactly supported smooth
section `σ` of `F'`, pairing with `σ` is, over the support of `σ`, a sum of cut-off frame
coefficients of `F` with smooth coefficients, so `f ↦ β (P (f s)) σ` is a classical scalar
operator of order `m`
(`TauCeti.sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`). The
transpose identity of `P` and `Q`, tested on `u s` and `v σ`, makes `g ↦ βE s (Q (g σ))` its scalar
transpose. Over a compact set the frame coefficients of `E'` are pairings with smooth sections of
`E`, by the nondegeneracy of `βE` (`TauCeti.exists_section_forall_cutoffFrameCoeff_eq`), so every
matrix entry of `Q` is a sum of smooth multiples of such scalar transposes there.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 after
  Definition 18.1.20 (operators between sections of vector bundles and their transposes).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)] [FiberBundle W' F']
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {β : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ}
  {hβ : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x)}

/-! ### Pairing the output of an operator with a section -/

/-- Reading `P` along a section `s` of `E` and pairing the result with a compactly supported section
`σ` of `F'`, `f ↦ β (P (f · s)) σ`, gives a classical pseudodifferential operator of order `m`:
over the support of `σ`, the pairing with `σ` is a sum of cut-off frame coefficients with smooth
coefficients. -/
theorem sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hσ : IsCompact σ.tsupport) :
    sectionPairing β hβ σ ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ ∈
      classicalPseudodifferentialOperators m := by
  set b := Module.finBasis ℂ W
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hsum⟩ :=
    hσ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) b
  have heq : sectionPairing β hβ σ ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _ s).restrictScalars
        ℂ =
      ∑ i, ∑ j, LinearMap.mulLeft ℂ (sectionPairing β hβ σ
        ((trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i) (b j))) ∘ₗ
          ((trivializationAt W F (c i)).cutoffFrameCoeff (ρ i) (hρ i)
            (b.coord j).toContinuousLinearMap ∘ₗ P ∘ₗ
              (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) := by
    refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.sum_apply, ContMDiffMap.coe_sum,
      Finset.sum_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      sectionPairing_apply]
    by_cases hx : x ∈ σ.tsupport
    · -- Over the support of `σ`, `P (f s)` is the sum of its cut-off frame expansion.
      rw [← hsum (P (f • s)) x hx, ContMDiffSection.coe_sum, Finset.sum_apply, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContMDiffSection.smul_apply_of_normedAlgebra, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_comm]
    · simp [σ.eq_zero_of_notMem_tsupport hx]
  rw [heq]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ mulLeft_comp_mem_classicalPseudodifferentialOperators
    (cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators _ _ _ _
      hP s) _

/-- The principal symbol at `ξ ∈ T*ₓM` of `f ↦ β (P (f · s)) σ`
(`TauCeti.sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`) is
`β x (σ_m(P)(x, ξ) (s x)) (σ x)`: near `x` the pairing with `σ` is a combination of the frame
coefficients of the preferred trivialization of `F` at `x`, whose principal symbols are read off
from `σ_m(P)` by `TauCeti.classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton`. -/
theorem classicalPrincipalSymbol_sectionPairing_comp_comp_toSpanSingleton
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hσ : IsCompact σ.tsupport) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m (sectionPairing β hβ σ ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) x ξ =
      β x (sectionClassicalPrincipalSymbol m P x ξ (s x)) (σ x) := by
  set t' := trivializationAt W F x
  set b := Module.finBasis ℂ W
  have hx : x ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  obtain ⟨ρ, hρ, hρx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (t'.open_baseSet.mem_nhds hx)
  -- Near `x`, where `ρ = 1`, the pairing with `σ` is the combination of the frame coefficients
  -- `ρ bⱼ*(t' ·)` with the smooth coefficients `gⱼ = β (ρ t'⁻¹ bⱼ) σ`.
  set g : Fin (Module.finrank ℂ W) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun j ↦ sectionPairing β hβ σ (t'.cutoffFrameSection ρ hρ (b j))
  have hA (j : Fin (Module.finrank ℂ W)) :=
    cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators t' ρ hρ
      (b.coord j).toContinuousLinearMap hP s
  have hloc : ∀ᶠ y in 𝓝 x, ∀ f, (sectionPairing β hβ σ ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _ s).restrictScalars
        ℂ) f y =
      (∑ j, LinearMap.mulLeft ℂ (g j) ∘ₗ t'.cutoffFrameCoeff ρ hρ (b.coord j).toContinuousLinearMap
        ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) f y := by
    filter_upwards [hρx, t'.open_baseSet.mem_nhds hx] with y hρy hy f
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.sum_apply, LinearMap.mulLeft_apply,
      ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      sectionPairing_apply, g, Trivialization.cutoffFrameCoeff_apply,
      Trivialization.cutoffFrameSection_apply, hρy, one_smul]
    conv_lhs => rw [← t'.sum_repr_smul_symmL b hy (P (f • s) y)]
    simp [t'.symmL_apply (R := ℂ) hy, mul_comm]
  rw [classicalPrincipalSymbol_eq_of_eventually_apply_eq
      (sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators hP s hσ)
      (Submodule.sum_mem _ fun j _ ↦ mulLeft_comp_mem_classicalPseudodifferentialOperators (hA j) _)
      hloc ξ,
    classicalPrincipalSymbol_sum _
      fun j _ ↦ mulLeft_comp_mem_classicalPseudodifferentialOperators (hA j) _]
  conv_rhs => rw [← t'.sum_repr_smul_symmL b hx (sectionClassicalPrincipalSymbol m P x ξ (s x))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [classicalPrincipalSymbol_mulLeft_comp (hA j),
    classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton hP]
  simp [g, hρx.self_of_nhds, t'.symmL_apply (R := ℂ) hx, mul_comm]

/-! ### Transposes -/

section Transpose

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
  {βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
  {hβE : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x)}
  [MeasurableSpace M] {μ : Measure M}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, Module ℝ (E x)]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (E' x)] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)] [MeasurableSpace M] in
include hβE in
/-- The pairing `βE` with its arguments exchanged is smooth on smooth sections. -/
private theorem contMDiff_flip (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ fun x ↦ (βE x).flip (s' x) (s x) := by
  simpa only [LinearMap.flip_apply] using hβE s s'

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
/-- Pairing with sections turns the transpose identity of `P` and `Q` into a scalar one:
`g ↦ βE s (Q (g · σ))` is a transpose of `f ↦ β (P (f · s)) σ` for `μ`. -/
private theorem integral_sectionPairing_comp_comp_toSpanSingleton_mul_eq
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
    (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (hu : HasCompactSupport u)
    (hv : HasCompactSupport v) :
    ∫ x, (sectionPairing β hβ σ ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) u x * v x ∂μ =
      ∫ x, u x * (sectionPairing (fun x ↦ (βE x).flip) (contMDiff_flip (hβE := hβE)) s ∘ₗ Q ∘ₗ
        (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ) v x ∂μ := by
  have ha : IsCompact (u • s).tsupport := hu.isCompact.of_isClosed_subset
    (ContMDiffSection.isClosed_tsupport _)
    ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra u s).trans inter_subset_left)
  have hb : IsCompact (v • σ).tsupport := hv.isCompact.of_isClosed_subset
    (ContMDiffSection.isClosed_tsupport _)
    ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra v σ).trans inter_subset_left)
  have h₁ (x : M) : β x (P (u • s) x) (σ x) * v x = β x (P (u • s) x) ((v • σ) x) := by
    rw [ContMDiffSection.smul_apply_of_normedAlgebra v σ x, (β x (P (u • s) x)).map_smul,
      smul_eq_mul, mul_comm]
  have h₂ (x : M) : u x * βE x (s x) (Q (v • σ) x) = βE x ((u • s) x) (Q (v • σ) x) := by
    rw [ContMDiffSection.smul_apply_of_normedAlgebra u s x, (βE x).map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, sectionPairing_apply, LinearMap.flip_apply, h₁, h₂]
  exact hPQ _ _ ha hb

omit [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
include hβ in
/-- Reading `Q` along a compactly supported section `σ` of `F'` and pairing the result with a
section `s` of `E`, `g ↦ βE s (Q (g · σ))`, gives a classical pseudodifferential operator of order
`m`: it is a properly supported transpose of the operator `f ↦ β (P (f · s)) σ` of
`TauCeti.sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`. -/
private theorem sectionPairing_comp_comp_toSpanSingleton_mem_of_forall_integral_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hσ : IsCompact σ.tsupport) :
    sectionPairing (fun x ↦ (βE x).flip) (contMDiff_flip (hβE := hβE)) s ∘ₗ Q ∘ₗ
      (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∈
        classicalPseudodifferentialOperators m :=
  mem_classicalPseudodifferentialOperators_of_forall_integral_mul_eq hμ
    (sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators (hβ := hβ)
      hP s hσ)
    (hQ.comp_comp_toSpanSingleton (fun r x h ↦ by simp [h]) σ)
    fun u v hu hv ↦ integral_sectionPairing_comp_comp_toSpanSingleton_mul_eq (hβE := hβE) hPQ s σ
      u v hu hv

include hβ hβE in
/-- **Transposes of pseudodifferential operators between vector bundles.** Let `E`, `F`, `E'` and
`F'` be smooth complex vector bundles of finite rank over a manifold `M` modelled on `ℝⁿ`, with
fibrewise complex-bilinear pairings `βE` of `E` with `E'` and `β` of `F` with `F'`, smooth on
smooth sections, `βE` being nondegenerate: every `βE x` is a bijection of `E x` onto the functionals
on `E' x`. Let `μ` be a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`). If `P : Γ(E) → Γ(F)` is a classical pseudodifferential
operator of order `m` and `Q : Γ(F') → Γ(E')` is a properly supported transpose of `P`,

`∫ β (P u) v dμ = ∫ βE u (Q v) dμ`

for all compactly supported smooth sections `u` of `E` and `v` of `F'`, then `Q` is a classical
pseudodifferential operator of order `m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hβEb : ∀ x, Function.Bijective (βE x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ) :
    Q ∈ sectionClassicalPseudodifferentialOperators m := by
  refine mem_sectionClassicalPseudodifferentialOperators_iff.2
    ⟨hQ, fun t _ ψ hψ w t' _ χ hχ ℓ ↦ ?_⟩
  refine mem_classicalPseudodifferentialOperators_iff_forall_isCompact.2
    ⟨hQ.sectionEntry t ψ hψ w t' χ hχ ℓ, fun K hK ↦ ?_⟩
  -- On functions supported in `K`, the cut-off frame section `ψ t⁻¹ w` may be replaced by a
  -- section `σ` with compact support. The outputs `Q (f σ)` are then supported in a compact set
  -- `K'`, over which every section of `E'` is the sum of its cut-off frame expansion.
  obtain ⟨σ, hσ, hfσ⟩ :=
    hK.exists_isCompact_tsupport_forall_smul_eq ℂ (t.cutoffFrameSection ψ hψ w)
  obtain ⟨K', hK', hQK', -⟩ := isSectionProperlySupported_iff.1 hQ K hK
  set b := Module.finBasis ℂ V'
  obtain ⟨ι, _, c, ρ, ψ', hρ, hψ', hsum⟩ :=
    hK'.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E') b
  -- The frame coefficients are pairings with smooth sections `r i j` of `E`.
  choose r hr using fun i j ↦ exists_section_forall_cutoffFrameCoeff_eq (hβ := hβE) hβEb
    (trivializationAt V' E' (c i)) (ρ i) (hρ i) (b.coord j).toContinuousLinearMap
  -- The entry of `Q` at `x` is `χ ℓ(t'ₓ y)` for `y = Q (f σ) x`. Expanding `y` in the cut-off frame
  -- of `E'`, it is a sum of multiples of the pairings of `y` with the sections `r i j`, each of
  -- which is a pseudodifferential operator of order `m`.
  set coef : ι → Fin (Module.finrank ℂ V') → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun i j ↦ t'.cutoffFrameCoeff χ hχ ℓ
      ((trivializationAt V' E' (c i)).cutoffFrameSection (ψ' i) (hψ' i) (b j))
  refine ⟨∑ i, ∑ j, LinearMap.mulLeft ℂ (coef i j) ∘ₗ
      (sectionPairing (fun x ↦ (βE x).flip) (contMDiff_flip (hβE := hβE)) (r i j) ∘ₗ Q ∘ₗ
        (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ),
    sum_mem fun i _ ↦ sum_mem fun j _ ↦ mulLeft_comp_mem_classicalPseudodifferentialOperators
      (sectionPairing_comp_comp_toSpanSingleton_mem_of_forall_integral_eq (hβ := hβ) (hβE := hβE)
        hμ hP hQ hPQ (r i j) hσ) _,
    fun f hf ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  simp only [sectionEntry_apply, hfσ f hf, LinearMap.sum_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply,
    sectionPairing_apply, LinearMap.flip_apply]
  by_cases hy : Q (f • σ) x = 0
  · simp [hy]
  have hxK' : x ∈ K' := hQK' (f • σ)
    ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra f σ).trans
      (inter_subset_left.trans hf))
    (by rw [ContMDiffSection.tsupport_def]; exact subset_closure hy)
  conv_lhs => rw [← hsum (Q (f • σ)) x hxK']
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContMDiffSection.smul_apply_of_normedAlgebra, map_smul, map_smul, hr, smul_eq_mul,
    Trivialization.cutoffFrameCoeff_apply, Complex.real_smul, Complex.real_smul]
  ring

include hβ hβE in
/-- **The principal symbol of a transpose is the transpose of the principal symbol at the opposite
covector.** Under the hypotheses of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_eq`, if `Q` is a
properly supported transpose of the classical pseudodifferential operator `P` of order `m`, then
at every covector `ξ ∈ T*ₓM` the principal symbol `σ_m(Q)(x, ξ) : F' x → E' x` is the transpose
of `σ_m(P)(x, -ξ) : E x → F x` for the pairings:
`βE x u (σ_m(Q)(x, ξ) w) = β x (σ_m(P)(x, -ξ) u) w`. -/
theorem apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
    [FiniteDimensional ℂ W'] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hβEb : ∀ x, Function.Bijective (βE x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) (w : F' x) :
    βE x u (sectionClassicalPrincipalSymbol m Q x ξ w) =
      β x (sectionClassicalPrincipalSymbol m P x (-ξ) u) w := by
  -- Extend `u` and `w` to compactly supported sections `s` and `σ`.
  obtain ⟨s, rfl, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (n := ∞) x u Filter.univ_mem
  obtain ⟨σ, rfl, hσ, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := W') (n := ∞) x w Filter.univ_mem
  -- The scalar operators `f ↦ β (P (f s)) σ` and `g ↦ βE s (Q (g σ))` are transposes of each
  -- other, so their principal symbols are related by `ξ ↦ -ξ`.
  have h := classicalPrincipalSymbol_eq_neg_of_forall_integral_mul_eq hμ
    (sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators (hβ := hβ)
      hP s hσ)
    (hQ.comp_comp_toSpanSingleton (fun r y h ↦ by simp [h]) σ)
    (fun u v hu hv ↦ integral_sectionPairing_comp_comp_toSpanSingleton_mul_eq (hβE := hβE) hPQ s
      σ u v hu hv) x ξ
  rw [classicalPrincipalSymbol_sectionPairing_comp_comp_toSpanSingleton
      (mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_eq (hβ := hβ)
        (hβE := hβE) hμ hβEb hP hQ hPQ) σ hs x ξ,
    classicalPrincipalSymbol_sectionPairing_comp_comp_toSpanSingleton hP s hσ x (-ξ)] at h
  simpa only [LinearMap.flip_apply] using h

end Transpose

end TauCeti

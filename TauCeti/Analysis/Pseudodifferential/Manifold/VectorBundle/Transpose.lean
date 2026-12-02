/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Transpose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.MeasureTheory.Integral.ContinuousMap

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

On a compact manifold of positive dimension, with `μ` finite, transposes exist and are unique:
every classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` has a transpose
`Q : Γ(F') → Γ(E')`, a classical pseudodifferential operator of order `m`, for which the identity
holds for all smooth sections
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_eq`), and an
operator has at most one transpose when `μ` is positive on nonempty open sets
(`TauCeti.eq_of_forall_integral_eq_of_forall_integral_eq`). These are the bundle forms of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq` and
`TauCeti.eq_of_forall_integral_mul_eq_of_forall_integral_mul_eq`.

**Pseudodifferential operators on distributional sections.** On a compact manifold, the
transpose `Q` acts on continuous linear functionals on the tests of `E'` by `T ↦ T ∘ Q`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`), and this extends `P`: if `T` is
integration against a smooth section `f` of `E`, `T φ = ∫ βE f φ dμ`, then `T ∘ Q` is integration
against `P f` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM_apply_eq_integral`). For the
evaluation pairings of `E` and `F` with their dual bundles, these functionals are the complex
distribution densities with values in `E` and `F`, of which the smooth sections are the
densities `f μ`; so `P` extends to them by transposition.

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
matrix entry of `Q` is a sum of smooth multiples of such scalar transposes there
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum`).

For the existence, take dual frames of `βE` on the compact manifold, sections `r k` of `E` and
`e k` of `E'` with `u = ∑ₖ βE u (e k) • r k` (`IsCompact.exists_sum_pairing_smul_eq`), and a
cut-off frame expansion `v = ∑ₚ gₚ(v) • σₚ` of the sections of `F'`. Then
`β (P u) v = ∑ₖ ∑ₚ Aₚₖ (βE u (e k)) · gₚ(v)` for the scalar operators
`Aₚₖ f = β (P (f • r k)) σₚ`, which are classical of order `m`. With scalar transposes `Bₚₖ` of
`Aₚₖ` (`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq`),
`Q v = ∑ₖ ∑ₚ Bₚₖ (gₚ(v)) • e k` is a transpose of `P`, and it is pseudodifferential of order `m`
by the first result. Uniqueness tests the transpose identity on the sections `conj φ • r k`, where
`φ = βE (r k) (Q₁ v - Q₂ v)`, so that `∫ |φ|² dμ = 0`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 after
  Definition 18.1.20 (operators between sections of vector bundles and their transposes).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped CompactConvergenceCLM ContDiff Manifold Topology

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
`σ` of `F'`, `f ↦ β (P (f · s)) σ`, gives a classical pseudodifferential operator of order `m`. -/
theorem sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hσ : IsCompact σ.tsupport) :
    sectionPairing β hβ σ ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ ∈
      classicalPseudodifferentialOperators m :=
  comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators_of_apply_eq hP s
    (φ := fun x ↦ (β x).flip (σ x)) (fun _ _ ↦ by simp) hσ fun x hx ↦ by
      simp [σ.eq_zero_of_notMem_tsupport hx]

/-- The principal symbol at `ξ ∈ T*ₓM` of `f ↦ β (P (f · s)) σ`
(`TauCeti.sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`) is
`β x (σ_m(P)(x, ξ) (s x)) (σ x)`. -/
theorem classicalPrincipalSymbol_sectionPairing_comp_comp_toSpanSingleton
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hσ : IsCompact σ.tsupport) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m (sectionPairing β hβ σ ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) x ξ =
      β x (sectionClassicalPrincipalSymbol m P x ξ (s x)) (σ x) :=
  classicalPrincipalSymbol_comp_comp_toSpanSingleton_of_apply_eq hP s
    (φ := fun x ↦ (β x).flip (σ x)) (fun _ _ ↦ by simp) hσ
    (fun y hy ↦ by simp [σ.eq_zero_of_notMem_tsupport hy]) x ξ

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
  have h₁ (x : M) : β x (P (u • s) x) (σ x) * v x = β x (P (u • s) x) ((v • σ) x) := by
    rw [ContMDiffSection.smul_apply_of_normedAlgebra v σ x, (β x (P (u • s) x)).map_smul,
      smul_eq_mul, mul_comm]
  have h₂ (x : M) : u x * βE x (s x) (Q (v • σ) x) = βE x ((u • s) x) (Q (v • σ) x) := by
    rw [ContMDiffSection.smul_apply_of_normedAlgebra u s x, (βE x).map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, sectionPairing_apply, LinearMap.flip_apply, h₁, h₂]
  exact hPQ _ _
    (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hu s)
    (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hv σ)

omit [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
variable (hβ) in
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

variable (hβ hβE) in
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
  refine mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum hQ
    fun σ hσ K' hK' t' _ χ hχ ℓ ↦ ?_
  -- Over `K'` every section of `E'` is the sum of its cut-off frame expansion, and the frame
  -- coefficients are pairings with smooth sections `r i j` of `E`.
  set b := Module.finBasis ℂ V'
  obtain ⟨ι, _, c, ρ, ψ', hρ, hψ', hsum⟩ :=
    hK'.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E') b
  choose r hr using fun i j ↦ exists_section_forall_cutoffFrameCoeff_eq hβE hβEb
    (trivializationAt V' E' (c i)) (ρ i) (hρ i) (b.coord j).toContinuousLinearMap
  -- So `χ ℓ(t'ₓ y)` is a sum of multiples of the pairings of `y` with the sections `r i j`, each
  -- of which, read along `σ`, is a pseudodifferential operator of order `m`.
  set e := Fintype.equivFin (ι × Fin (Module.finrank ℂ V'))
  set coef : ι × Fin (Module.finrank ℂ V') → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun p ↦ t'.cutoffFrameCoeff χ hχ ℓ
      ((trivializationAt V' E' (c p.1)).cutoffFrameSection (ψ' p.1) (hψ' p.1) (b p.2))
  set L := fun p : ι × Fin (Module.finrank ℂ V') ↦
    sectionPairing (fun x ↦ (βE x).flip) (contMDiff_flip (hβE := hβE)) (r p.1 p.2)
  refine ⟨_, fun k ↦ coef (e.symm k), fun k ↦ L (e.symm k), fun k ↦
      sectionPairing_comp_comp_toSpanSingleton_mem_of_forall_integral_eq hβ (hβE := hβE) hμ hP hQ
        hPQ _ hσ,
    fun k y x hy ↦ by simp [L, hy], fun y x hx ↦ ?_⟩
  rw [e.symm.sum_comp (fun p ↦ coef p x * L p y x), Fintype.sum_prod_type,
    Trivialization.cutoffFrameCoeff_apply, ← hsum y x hx]
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra, map_smul, hr, smul_eq_mul, coef, L,
    Trivialization.cutoffFrameCoeff_apply, Complex.real_smul, sectionPairing_apply,
    LinearMap.flip_apply]
  ring

variable (hβ hβE) in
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
      (mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_eq hβ hβE hμ hβEb hP hQ
        hPQ) σ hs x ξ,
    classicalPrincipalSymbol_sectionPairing_comp_comp_toSpanSingleton hP s hσ x (-ξ)] at h
  simpa only [LinearMap.flip_apply] using h

/-! ### Existence and uniqueness on a compact manifold -/

omit [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
include hβE in
/-- **Transposes between bundles are unique.** On a compact manifold, with a finite measure `μ`
positive on nonempty open sets and a nondegenerate pairing `βE` of `E` with `E'`, an operator
`P : Γ(E) → Γ(F)` has at most one transpose `Γ(F') → Γ(E')`: if
`∫ β (P u) v dμ = ∫ βE u (Q₁ v) dμ = ∫ βE u (Q₂ v) dμ` for all smooth sections `u` and `v`, then
`Q₁ = Q₂`. -/
theorem eq_of_forall_integral_eq_of_forall_integral_eq [CompactSpace M] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ V'] [OpensMeasurableSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hβEb : ∀ x, Function.Bijective (βE x))
    {Q₁ Q₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    (h₁ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
      ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q₁ v x) ∂μ)
    (h₂ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
      ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q₂ v x) ∂μ) :
    Q₁ = Q₂ := by
  obtain ⟨N, r, e, hre, -⟩ := isCompact_univ.exists_sum_pairing_smul_eq hβE hβEb
  refine LinearMap.ext fun v ↦ ?_
  set w := Q₁ v - Q₂ v
  have hint (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯) :
      Integrable (fun x ↦ βE x (s x) (s' x)) μ :=
    (hβE s s').continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- The pairing `φ` of `w` with each `r k` vanishes: testing with `u = conj φ • r k` gives
  -- `∫ conj φ φ dμ = 0`.
  have hφ (k : Fin N) : ⇑(sectionPairing βE hβE w (r k)) = 0 := by
    set φ := sectionPairing βE hβE w (r k)
    refine φ.contMDiff.continuous.eq_zero_of_integral_inner_self_eq_zero (𝕜 := ℂ) (μ := μ) ?_
    rw [← sub_eq_zero.2 ((h₁ (ContMDiffMap.conj φ • r k) v).symm.trans (h₂ _ v)),
      ← integral_sub (hint _ _) (hint _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [φ, w, sectionPairing_apply, ContMDiffSection.smul_apply_of_normedAlgebra,
      ContMDiffMap.conj_apply, ContMDiffSection.coe_sub, Pi.sub_apply, map_sub, map_smul,
      LinearMap.smul_apply, smul_eq_mul, RCLike.inner_apply, RCLike.star_def]
    ring
  -- So `w` vanishes, being `∑ₖ βE (r k) w • e k`.
  refine ContMDiffSection.ext fun x ↦ ?_
  have hw : w x = 0 := by
    rw [← hre x (mem_univ x) (w x)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← sectionPairing_apply (hβ := hβE), hφ k, Pi.zero_apply, zero_smul]
  simpa [w, sub_eq_zero] using hw

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
include hβE in
/-- An operator assembled from scalar transposes is a transpose. Let `(r k, e k)` be dual frames of
`βE`, with `u = ∑ₖ βE u (e k) • r k`, let `v = ∑ₚ gₚ(v) • σₚ` for all sections `v` of `F'`, and let
`B p k` be a transpose for `μ` of the scalar operator `f ↦ β (P (f • r k)) σₚ`. Then
`Q v = ∑ₖ ∑ₚ B p k (gₚ(v)) • e k` is a transpose of `P`. -/
private theorem integral_eq_integral_sum_sum [CompactSpace M] [OpensMeasurableSpace M]
    [IsFiniteMeasure μ] {N : ℕ} {ι : Type*} [Fintype ι]
    (r : Fin N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (e : Fin N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯)
    (hre : ∀ x (y : E x), ∑ k, βE x y (e k x) • r k x = y)
    (g : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (σ : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) (hv : ∀ v x, ∑ p, g p v x • σ p x = v x)
    (B : ι → Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hAB : ∀ p k (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ∫ x, (sectionPairing β hβ (σ p) ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
          (r k)).restrictScalars ℂ) a x * b x ∂μ = ∫ x, a x * B p k b x ∂μ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) :
    ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) ((∑ k, ∑ p,
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (e k)).restrictScalars ℂ ∘ₗ B p k ∘ₗ g p) v x) ∂μ := by
  set f := fun k ↦ sectionPairing βE hβE (e k) u
  -- Pointwise, both pairings are sums of products of scalar functions.
  have hu : u = ∑ k, f k • r k :=
    ContMDiffSection.ext fun x ↦ by simp [f, ContMDiffSection.smul_apply_of_normedAlgebra, hre x]
  have hl (x : M) : β x (P u x) (v x) = ∑ k, ∑ p, (sectionPairing β hβ (σ p) ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (r k)).restrictScalars ℂ) (f k) x * g p v x := by
    conv_lhs => rw [← hv v x, hu]
    simp only [map_sum, map_smul, ContMDiffSection.coe_sum, Finset.sum_apply,
      LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hr (x : M) : βE x (u x) ((∑ k, ∑ p,
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (e k)).restrictScalars ℂ ∘ₗ B p k ∘ₗ g p) v x) =
      ∑ k, ∑ p, f k x * B p k (g p v) x := by
    simp [f, ContMDiffSection.smul_apply_of_normedAlgebra, mul_comm]
  have hint (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      Integrable (fun x ↦ a x * b x) μ :=
    (a.contMDiff.continuous.mul b.contMDiff.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [hl, hr]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun p _ ↦ hint _ _,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun p _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun p _ ↦ hint _ _, integral_finsetSum _ fun p _ ↦ hint _ _]
  exact Finset.sum_congr rfl fun p _ ↦ hAB p k _ _

variable (hβ hβE) in
include hβ hβE in
/-- **Pseudodifferential operators between bundles on a compact manifold have transposes.** Let
`E`, `F`, `E'` and `F'` be smooth complex vector bundles of finite rank over a compact manifold `M`
modelled on `ℝⁿ` with `n ≠ 0`, with fibrewise complex-bilinear pairings `βE` of `E` with `E'` and
`β` of `F` with `F'`, smooth on smooth sections, `βE` being nondegenerate: every `βE x` is a
bijection of `E x` onto the functionals on `E' x`. Let `μ` be a finite measure on `M` with a smooth
positive density. Every classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` has a
transpose `Q : Γ(F') → Γ(E')`,

`∫ β (P u) v dμ = ∫ βE u (Q v) dμ`

for all smooth sections `u` of `E` and `v` of `F'`, which is a classical pseudodifferential operator
of order `m`. It is unique (`TauCeti.eq_of_forall_integral_eq_of_forall_integral_eq`), and its
principal symbol is the transpose of that of `P` at the opposite covector
(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq`). -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_eq [CompactSpace M]
    [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
    [FiniteDimensional ℂ W'] [BorelSpace M] [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hβEb : ∀ x, Function.Bijective (βE x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  -- Dual frames `(r k, e k)` of `βE`, so that `u = ∑ₖ βE u (e k) • r k`, and a cut-off frame
  -- expansion `v = ∑ₚ g p v • σ p` of the sections of `F'`.
  obtain ⟨N, r, e, -, hre⟩ := isCompact_univ.exists_sum_pairing_smul_eq hβE hβEb
  set b := Module.finBasis ℂ W'
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hsum⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F') b
  set g : ι × Fin (Module.finrank ℂ W') → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun p ↦
    (trivializationAt W' F' (c p.1)).cutoffFrameCoeff (ρ p.1) (hρ p.1)
      (b.coord p.2).toContinuousLinearMap
  set σ : ι × Fin (Module.finrank ℂ W') → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ := fun p ↦
    (trivializationAt W' F' (c p.1)).cutoffFrameSection (ψ p.1) (hψ p.1) (b p.2)
  have hv (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) (x : M) : ∑ p, g p v x • σ p x = v x := by
    rw [← hsum v x (mem_univ x)]
    simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra, Fintype.sum_prod_type, g, σ]
  -- Transposes `B p k` of the scalar operators `f ↦ β (P (f • r k)) (σ p)` assemble to `Q`.
  choose B _ hAB using fun p k ↦
    exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq hμ
      (sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
        (hβ := hβ) hP (r k) (σ p).isClosed_tsupport.isCompact)
  have hPQ := integral_eq_integral_sum_sum (hβE := hβE) (μ := μ) r e (fun x ↦ hre x (mem_univ x))
    g σ hv B fun p k ↦ (hAB p k).1
  exact ⟨_, mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_eq hβ hβE hμ hβEb hP
    (.of_compactSpace _) fun u v _ _ ↦ hPQ u v, hPQ⟩

/-! ### Pseudodifferential operators on distributional sections -/

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The transpose of a transpose extends the operator.** On a compact manifold, let
`Q : Γ(F') → Γ(E')` be a classical pseudodifferential operator which is a transpose of
`P : Γ(E) → Γ(F)` for the pairings `βE` and `β` and the measure `μ`. If the continuous linear
functional `T` on the bundle tests of `E'` is integration against a smooth section `f` of `E`,
`T φ = ∫ βE f φ dμ`, then its image `T ∘ Q` under the transpose of `Q`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) is integration against `P f`. So
`T ↦ T ∘ Q` extends `P` from smooth sections of `E`, read as functionals on the tests of `E'`
through `βE` and `μ`, to all continuous linear functionals on the tests of `E'`. -/
theorem BundleTest.sectionPseudodifferentialDualCLM_apply_eq_integral [CompactSpace M]
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [∀ x, IsScalarTower ℝ ℂ (E' x)]
    [∀ x, IsScalarTower ℝ ℂ (F' x)] (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) V' E' →L_c[ℝ] ℂ}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ φ, T φ = ∫ x, βE x (f x) (φ x) ∂μ) (ψ : BundleTest 𝓘(ℝ, CoordinateSpace n) W' F') :
    BundleTest.sectionPseudodifferentialDualCLM Q hQ T ψ = ∫ x, β x (P f x) (ψ x) ∂μ := by
  rw [BundleTest.sectionPseudodifferentialDualCLM_apply, hT]
  simp only [BundleTest.sectionPseudodifferentialCLM_apply]
  exact (hPQ f _).symm

end Transpose

end TauCeti

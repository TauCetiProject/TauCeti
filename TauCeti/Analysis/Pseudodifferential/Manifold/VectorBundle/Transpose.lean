/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Transpose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.IntegralInner
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.LocallyFiniteSum
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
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

Transposes exist on every σ-compact manifold of positive dimension, compact or not, with `μ`
finite on compact sets: every classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
has a transpose `Q : Γ(F') → Γ(E')`, a classical pseudodifferential operator of order `m`, for
which the identity holds for all smooth sections `u` and compactly supported smooth sections `v`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_isCompact_integral_eq`).
This is the bundle form of
`exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_mul_eq`, in the
namespace `TauCeti`.
For properly supported `P` and `Q`, the identity on compactly supported `u` and `v` already gives
it for all `u` (`TauCeti.integral_eq_of_forall_isCompact_integral_eq`).

On a compact manifold, with `μ` finite, the identity holds for all smooth sections
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_eq`), and an
operator has at most one transpose when `μ` is positive on nonempty open sets
(`TauCeti.eq_of_forall_integral_eq_of_forall_integral_eq`). These are the bundle forms of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq` and
`TauCeti.eq_of_forall_integral_mul_eq_of_forall_integral_mul_eq`.

**Pseudodifferential operators on distributional sections.** On a σ-compact manifold, a
classical pseudodifferential operator `Q : Γ(F') → Γ(E')` acts on continuous real-linear
functionals `T` on the tests of `E'` by `T ↦ T ∘ Q`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`). When `Q` is a transpose of `P`, tested
against compactly supported sections of `F'`, this extends `P`: if `T` is integration against a
smooth section `f` of `E`, `T φ = ∫ βE f φ dμ`, then `T ∘ Q` is integration against `P f`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM_apply_eq_integral`). Since every
classical pseudodifferential operator has such a transpose, every one extends in this way from
smooth sections of `E` to the continuous real-linear functionals on the tests of `E'`.
For bundles whose fibres carry real inner products forming smooth Riemannian metrics, a smooth
section `v` of `F` is the functional `φ ↦ ∫ ⟪v, φ⟫ dμ` on the tests of `F`
(`TauCeti.BundleTest.integralInnerL`). If `Q : Γ(F) → Γ(E)` is a formal adjoint of `P` for `μ`
and these metrics (`LinearMap.IsFormalAdjoint`), the transpose of `P` sends this functional to that
of `Q v` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM_integralInnerL`).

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
transpose. Over a compact set the nondegenerate pairing `βE` has dual frames, sections `r k` of `E`
and `e k` of `E'` with `y = ∑ₖ βE (r k) y • e k` for the sections `y` of `E'`
(`IsCompact.exists_sum_pairing_smul_eq`), so every matrix entry of `Q` is a sum of smooth multiples
of such scalar transposes there
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum`).

For the existence, take a locally finite partition of unity `gᵢ` in charts, with compact
supports, and split `P` into the pieces `u ↦ gᵢ P (gⱼ u)`. Over the compact set `supp gⱼ`, take
dual frames of `βE`, sections `r k` of `E` and `e k` of `E'` with
`gⱼ u = ∑ₖ βE (gⱼ u) (e k) • r k` (`IsCompact.exists_sum_pairing_smul_eq`), and over `supp gᵢ` a
cut-off frame expansion `gᵢ v = ∑ₚ cₚ(gᵢ v) • σₚ` of the sections of `F'`. Then
`β (P (gⱼ u)) (gᵢ v) = ∑ₖ ∑ₚ Aₚₖ (βE (gⱼ u) (e k)) · cₚ(gᵢ v)` for the scalar operators
`Aₚₖ f = β (P (f • r k)) σₚ`, which are classical of order `m`. With scalar transposes `Bₚₖ` of
`Aₚₖ` (`exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_mul_eq`,
in the namespace `TauCeti`),
`v ↦ gⱼ ∑ₖ ∑ₚ Bₚₖ (cₚ(gᵢ v)) • e k` is a transpose of the piece, with output in `supp gⱼ` and
only depending on `v` over `supp gᵢ`. Proper support of `P` leaves only finitely many nonzero
pieces near each compact set
(`IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero`),
so the locally finite sum `Q` of these transposes is properly supported
(`TauCeti.isSectionProperlySupported_locallyFiniteSum`), and it is pseudodifferential of order `m`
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
  -- Over `K'`, dual frames `(r k, e k)` of `βE` expand every `y ∈ E' x` as
  -- `∑ₖ βE (r k) y • e k`, so `χ ℓ(t'ₓ y)` is a sum of multiples of the pairings of `y` with the
  -- sections `r k`, each of which, read along `σ`, is a pseudodifferential operator of order `m`.
  obtain ⟨N, r, e, hre, -⟩ := hK'.exists_sum_pairing_smul_eq hβE hβEb
  refine ⟨N, fun k ↦ t'.cutoffFrameCoeff χ hχ ℓ (e k),
    fun k ↦ sectionPairing (fun x ↦ (βE x).flip) (contMDiff_flip (hβE := hβE)) (r k), fun k ↦
      sectionPairing_comp_comp_toSpanSingleton_mem_of_forall_integral_eq hβ (hβE := hβE) hμ hP hQ
        hPQ _ hσ,
    fun k y x hy ↦ by simp [hy], fun y x hx ↦ ?_⟩
  rw [Trivialization.cutoffFrameCoeff_apply, ← hre x hx (y x)]
  simp only [map_sum, map_smul, Finset.smul_sum, Trivialization.cutoffFrameCoeff_apply,
    sectionPairing_apply, LinearMap.flip_apply, smul_eq_mul, Complex.real_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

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

/-! ### Uniqueness on a compact manifold -/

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

/-! ### Existence on a σ-compact manifold -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
include hβE in
/-- An operator assembled from scalar transposes is a transpose. Let `u` be a compactly supported
section of `E` and `v` a section of `F'`, let `(r k, e k)` be sections of `E` and `E'` with
`u = ∑ₖ βE u (e k) • r k`, let `v = ∑ₚ gₚ(v) • σₚ` with compactly supported coefficients `gₚ(v)`,
and let `B p k` be a transpose for `μ` of the scalar operator `f ↦ β (P (f • r k)) σₚ` on compactly
supported functions. Then `∫ β (P u) v dμ = ∫ βE u (Q v) dμ` for
`Q v = ∑ₖ ∑ₚ B p k (gₚ(v)) • e k`. -/
private theorem integral_eq_integral_sum_sum [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] {N : ℕ} {ι : Type*} [Fintype ι]
    (r : Fin N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (e : Fin N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯)
    (g : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (σ : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
    (B : ι → Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hAB : ∀ p k (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯), HasCompactSupport a →
      HasCompactSupport b →
        ∫ x, (sectionPairing β hβ (σ p) ∘ₗ P ∘ₗ
          (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
            (r k)).restrictScalars ℂ) a x * b x ∂μ = ∫ x, a x * B p k b x ∂μ)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hu : IsCompact u.tsupport) (hgv : ∀ p, HasCompactSupport (g p v))
    (hre : ∀ x, ∑ k, βE x (u x) (e k x) • r k x = u x) (hv : ∀ x, ∑ p, g p v x • σ p x = v x) :
    ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) ((∑ k, ∑ p,
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (e k)).restrictScalars ℂ ∘ₗ B p k ∘ₗ g p) v x) ∂μ := by
  set f := fun k ↦ sectionPairing βE hβE (e k) u
  have hf (k : Fin N) : HasCompactSupport (f k) := hasCompactSupport_sectionPairing (.inl hu)
  -- Pointwise, both pairings are sums of products of scalar functions.
  have hu' : u = ∑ k, f k • r k :=
    ContMDiffSection.ext fun x ↦ by simp [f, ContMDiffSection.smul_apply_of_normedAlgebra, hre x]
  have hl (x : M) : β x (P u x) (v x) = ∑ k, ∑ p, (sectionPairing β hβ (σ p) ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (r k)).restrictScalars ℂ) (f k) x * g p v x := by
    conv_lhs => rw [← hv x, hu']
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
  have hint {a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
      (hab : HasCompactSupport a ∨ HasCompactSupport b) :
      Integrable (fun x ↦ a x * b x) μ :=
    (a.contMDiff.continuous.mul b.contMDiff.continuous).integrable_of_hasCompactSupport
      (hab.elim (·.mul_right) (·.mul_left))
  simp only [hl, hr]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun p _ ↦ hint (.inr (hgv p)),
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun p _ ↦ hint (.inl (hf k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun p _ ↦ hint (.inr (hgv p)),
    integral_finsetSum _ fun p _ ↦ hint (.inl (hf k))]
  exact Finset.sum_congr rfl fun p _ ↦ hAB p k _ _ (hf k) (hgv p)

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
/-- **Transposes of properly supported operators.** If `P : Γ(E) → Γ(F)` and `Q : Γ(F') → Γ(E')`
are properly supported and `∫ β (P u) v dμ = ∫ βE u (Q v) dμ` for all compactly supported smooth
sections `u` and `v`, then the identity holds for every smooth section `u` and every compactly
supported `v`. -/
theorem integral_eq_of_forall_isCompact_integral_eq (hP : IsSectionProperlySupported P)
    (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hv : IsCompact v.tsupport) :
    ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  -- `P u` on `supp v` only depends on `u` near `K₁`, and `Q v` is supported in `K₂`.
  obtain ⟨K₁, hK₁, -, hP₂⟩ := isSectionProperlySupported_iff.1 hP _ hv
  obtain ⟨K₂, hK₂, hQ₁, -⟩ := isSectionProperlySupported_iff.1 hQ _ hv
  -- A compactly supported cutoff `h`, equal to `1` near `K₁ ∪ K₂`, and `u' = h u`.
  obtain ⟨σ, hσc, hσ1⟩ :=
    (hK₁.union hK₂).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  set h := ContMDiffMap.ofReal σ
  have hh : HasCompactSupport h := ContMDiffMap.hasCompactSupport_ofReal.2 hσc
  have hhx {x : M} (hx : σ x = 1) : (h • u) x = u x := by
    rw [ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply, hx,
      Complex.ofReal_one, one_smul]
  have hP' (x : M) : β x (P u x) (v x) = β x (P (h • u) x) (v x) := by
    by_cases hx : x ∈ v.tsupport
    · have h0 := hP₂ (u - h • u) ((hσ1.filter_mono (nhdsSet_mono subset_union_left)).mono
        fun y hy ↦ by rw [ContMDiffSection.coe_sub, Pi.sub_apply, hhx hy, sub_self]) x hx
      rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
      rw [h0]
    · simp [v.eq_zero_of_notMem_tsupport hx]
  have hQ' (x : M) : βE x (u x) (Q v x) = βE x ((h • u) x) (Q v x) := by
    by_cases hx : x ∈ K₂
    · rw [hhx ((hσ1.filter_mono (nhdsSet_mono subset_union_right)).self_of_nhdsSet x hx)]
    · simp [(Q v).eq_zero_of_notMem_tsupport fun h ↦ hx (hQ₁ v subset_rfl h)]
  simp_rw [hP', hQ']
  exact hPQ _ v
    (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hh u)
    hv

section SigmaCompact

variable [BorelSpace M] [IsFiniteMeasureOnCompacts μ]

variable (hβ hβE) in
include hβ hβE in
/-- **Transposes of localized operators.** Let `g₁`, `g₂` and `h₁` be compactly supported smooth
functions with `h₁ = 1` on the support of `g₁`. If `P` is a classical pseudodifferential operator
of order `m` between bundles, then the operator `u ↦ g₁ P (g₂ u)` has a transpose `Q` on compactly
supported sections whose outputs are supported in `supp g₂` and which only depends on `g₁ v`.

Over `supp g₂`, dual frames `(r k, e k)` of `βE` give `g₂ u = ∑ₖ βE (g₂ u) (e k) • r k`, and over
`supp g₁` a cut-off frame expansion gives `g₁ v = ∑ₚ cₚ(g₁ v) • h₁ σₚ` with compactly supported
sections `h₁ σₚ`. So `Q v = g₂ ∑ₖ ∑ₚ Bₚₖ (cₚ(g₁ v)) • e k` for scalar transposes `Bₚₖ` of the
classical operators `f ↦ β (P (f • r k)) (h₁ σₚ)`. -/
private theorem exists_forall_integral_smul_comp_comp_smul_eq [SigmaCompactSpace M] [NeZero n]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
    [FiniteDimensional ℂ W']
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hβEb : ∀ x, Function.Bijective (βE x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {g₁ g₂ h₁ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg₁ : HasCompactSupport g₁)
    (hg₂ : HasCompactSupport g₂) (hh₁ : HasCompactSupport h₁) (hgh : g₁ * h₁ = g₁) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      (∀ v, (Q v).tsupport ⊆ tsupport g₂) ∧ (∀ v, g₁ • v = 0 → Q v = 0) ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          IsCompact u.tsupport → IsCompact v.tsupport →
            ∫ x, β x ((g₁ • (P ∘ₗ (g₂ • LinearMap.id))) u x) (v x) ∂μ =
              ∫ x, βE x (u x) (Q v x) ∂μ := by
  -- Dual frames `(r k, e k)` of `βE` over `supp g₂`, and a cut-off frame expansion of the sections
  -- of `F'` over `supp g₁`, with frame sections cut off by `h₁`.
  obtain ⟨N, r, e, -, hre⟩ := hg₂.isCompact.exists_sum_pairing_smul_eq hβE hβEb
  set b := Module.finBasis ℂ W'
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hsum⟩ :=
    hg₁.isCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F') b
  set g : ι × Fin (Module.finrank ℂ W') → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun p ↦
    (trivializationAt W' F' (c p.1)).cutoffFrameCoeff (ρ p.1) (hρ p.1)
      (b.coord p.2).toContinuousLinearMap
  set σ : ι × Fin (Module.finrank ℂ W') → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ := fun p ↦
    h₁ • (trivializationAt W' F' (c p.1)).cutoffFrameSection (ψ p.1) (hψ p.1) (b p.2)
  -- The expansions of `g₂ u` and `g₁ v` hold everywhere: off the supports both sides vanish.
  have hu (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
      ∑ k, βE x ((g₂ • u) x) (e k x) • r k x = (g₂ • u) x := by
    by_cases hx : g₂ x = 0
    · simp [hx]
    · exact hre x (subset_tsupport _ hx) _
  have hv (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) (x : M) :
      ∑ p, g p (g₁ • v) x • σ p x = (g₁ • v) x := by
    by_cases hx : g₁ x = 0
    · simp [g, hx]
    have hhx : h₁ x = 1 := mul_left_cancel₀ hx <| by
      simpa only [ContMDiffMap.coe_mul, Pi.mul_apply, mul_one] using congrFun (congrArg (⇑) hgh) x
    rw [← hsum (g₁ • v) x (subset_tsupport _ hx)]
    simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra, Fintype.sum_prod_type, g, σ, hhx, one_smul]
  have hgv (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) (p) : HasCompactSupport (g p (g₁ • v)) :=
    .intro' hg₁.isCompact (isClosed_tsupport _) fun x hx ↦ by
      simp [g, image_eq_zero_of_notMem_tsupport hx]
  -- Transposes `B p k` of the scalar operators `f ↦ β (P (f • r k)) (σ p)`.
  choose B _ hAB using fun p k ↦
    exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_mul_eq hμ
      (sectionPairing_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
        (hβ := hβ) hP (r k)
        (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
          hh₁ _ : IsCompact (σ p).tsupport))
  set Q₀ := ∑ k, ∑ p, (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
    (e k)).restrictScalars ℂ ∘ₗ B p k ∘ₗ g p
  refine ⟨g₂ • (Q₀ ∘ₗ (g₁ • LinearMap.id)), fun v ↦
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans inter_subset_left,
    fun v hv ↦ by simp [hv], fun u v _ _ ↦ ?_⟩
  calc _ = ∫ x, β x (P (g₂ • u) x) ((g₁ • v) x) ∂μ := integral_congr_ae (.of_forall fun x ↦ by simp)
    _ = ∫ x, βE x ((g₂ • u) x) (Q₀ (g₁ • v) x) ∂μ :=
      integral_eq_integral_sum_sum (hβE := hβE) r e g σ B (fun p k ↦ (hAB p k).1)
      (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
        hg₂ u) (hgv v) (hu u) (hv v)
    _ = _ := integral_congr_ae (.of_forall fun x ↦ by simp)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] [∀ x, Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
include hβ in
/-- **Splitting a pairing along a partition of unity.** If the functions `gᵢ` add up to `1` and the
compactly supported sections `u`, `v` are met only by the supports of the `gⱼ` with `j ∈ Fᵤ` and of
the `gᵢ` with `i ∈ Fᵥ`, then `∫ β (P u) v dμ = ∑_{i ∈ Fᵥ} ∑_{j ∈ Fᵤ} ∫ β (gᵢ P (gⱼ u)) v dμ`. -/
private theorem integral_eq_sum_sum_smul_comp_comp_smul {ι : Type*}
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg1 : ∀ x, ∑ᶠ i, g i x = 1)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hv : IsCompact v.tsupport) {Fu Fv : Finset ι}
    (hFu : ∀ i, ∀ x ∈ u.tsupport, g i x ≠ 0 → i ∈ Fu)
    (hFv : ∀ i, ∀ x ∈ v.tsupport, g i x ≠ 0 → i ∈ Fv) :
    ∫ x, β x (P u x) (v x) ∂μ = ∑ i ∈ Fv, ∑ j ∈ Fu,
      ∫ x, β x ((g i • (P ∘ₗ (g j • LinearMap.id))) u x) (v x) ∂μ := by
  -- On a compact set `K`, the `gᵢ` with `i` in a finite set containing all those not vanishing on
  -- `K` add up to `1`.
  have hsum {F : Finset ι} {K : Set M} (hF : ∀ i, ∀ x ∈ K, g i x ≠ 0 → i ∈ F) {x : M}
      (hx : x ∈ K) : ∑ i ∈ F, g i x = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun i hi ↦ hF i x hx hi, hg1 x]
  -- `u = ∑_{j ∈ Fᵤ} gⱼ u` and, pointwise, `β (P u) v = ∑_{i ∈ Fᵥ} β (gᵢ P u) v`.
  have hu : u = ∑ j ∈ Fu, g j • u := ContMDiffSection.ext fun x ↦ by
    by_cases hx : x ∈ u.tsupport
    · simp [← Finset.sum_smul, hsum hFu hx]
    · simp [u.eq_zero_of_notMem_tsupport hx]
  have hPu (x : M) : β x (P u x) (v x) = ∑ i ∈ Fv, β x ((g i • P u) x) (v x) := by
    by_cases hx : x ∈ v.tsupport
    · simp [← Finset.sum_mul, hsum hFv hx]
    · simp [v.eq_zero_of_notMem_tsupport hx]
  have hint (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      Integrable (fun x ↦ β x (w x) (v x)) μ :=
    (hβ w v).continuous.integrable_of_hasCompactSupport (hasCompactSupport_pairing (.inr hv))
  rw [integral_congr_ae (.of_forall hPu), integral_finsetSum _ fun i _ ↦ hint _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hPgu : g i • P u = ∑ j ∈ Fu, (g i • (P ∘ₗ (g j • LinearMap.id))) u := by
    conv_lhs => rw [hu]
    simp [Finset.smul_sum]
  rw [hPgu]
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum, LinearMap.sum_apply]
  rw [integral_finsetSum _ fun j _ ↦ hint _]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
include hβ hβE in
/-- **Assembling transposes of pieces.** Let `gᵢ` add up to `1`, with supports in sets `Bᵢ`
forming a locally finite family, and let `Q'ᵢⱼ` be transposes, on compactly supported sections, of
the pieces `u ↦ gᵢ P (gⱼ u)` whose outputs lie in `Bⱼ` and which only see their inputs on `Bᵢ`.
Then the locally finite sum of the `Q'ᵢⱼ` is a transpose of `P` on compactly supported sections. -/
private theorem integral_eq_integral_locallyFiniteSum {ι : Type*}
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {B : ι → Set M} (hB : LocallyFinite B)
    (hgB : ∀ i, tsupport (g i) ⊆ B i) (hg1 : ∀ x, ∑ᶠ i, g i x = 1)
    {Q' : ι × ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    {hQ' : ∀ v, LocallyFinite fun p ↦ {x | Q' p v x ≠ 0}}
    (hadj : ∀ i j (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x ((g i • (P ∘ₗ (g j • LinearMap.id))) u x) (v x) ∂μ =
          ∫ x, βE x (u x) (Q' (i, j) v x) ∂μ)
    (hQ'B : ∀ p v x, Q' p v x ≠ 0 → x ∈ B p.2 ∧ ∃ y ∈ B p.1, v y ≠ 0)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hu : IsCompact u.tsupport) (hv : IsCompact v.tsupport) :
    ∫ x, β x (P u x) (v x) ∂μ =
      ∫ x, βE x (u x) (ContMDiffSection.locallyFiniteSum Q' hQ' v x) ∂μ := by
  -- Only the pieces with `Bᵢ` meeting the support of `v` and `Bⱼ` meeting that of `u` contribute.
  have hmem {K : Set M} (hK : IsCompact K) {i : ι} {x : M} (hxB : x ∈ B i) (hxK : x ∈ K) :
      i ∈ (hB.finite_nonempty_inter_compact hK).toFinset :=
    (hB.finite_nonempty_inter_compact hK).mem_toFinset.2 ⟨x, hxB, hxK⟩
  set Fu := (hB.finite_nonempty_inter_compact hu).toFinset
  set Fv := (hB.finite_nonempty_inter_compact hv).toFinset
  have hF (p : ι × ι) (x : M) (hx : x ∈ u.tsupport) (hp : Q' p v x ≠ 0) : p ∈ Fv ×ˢ Fu := by
    obtain ⟨hxB, y, hyB, hy⟩ := hQ'B p v x hp
    exact Finset.mem_product.2 ⟨hmem hv hyB (v.mem_tsupport_of_ne_zero hy), hmem hu hxB hx⟩
  -- At the points of the support of `u`, the locally finite sum is the sum over `Fᵥ × Fᵤ`.
  have hR : ∫ x, βE x (u x) (ContMDiffSection.locallyFiniteSum Q' hQ' v x) ∂μ =
      ∑ p ∈ Fv ×ˢ Fu, ∫ x, βE x (u x) (Q' p v x) ∂μ := by
    rw [← integral_finsetSum _ fun p _ ↦ (hβE u _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pairing (.inl hu))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ u.tsupport
    · rw [ContMDiffSection.locallyFiniteSum_apply,
        finsum_eq_sum_of_support_subset _ fun p hp ↦ hF p x hx hp, map_sum]
    · simp [u.eq_zero_of_notMem_tsupport hx]
  rw [hR, Finset.sum_product, integral_eq_sum_sum_smul_comp_comp_smul (hβ := hβ) hg1 hv
    (fun i x hx hgx ↦ hmem hu (hgB i (subset_tsupport _ hgx)) hx)
    (fun i x hx hgx ↦ hmem hv (hgB i (subset_tsupport _ hgx)) hx)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hadj i j u v hu hv

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
include hβ hβE in
/-- **Transposes from a partition of unity.** Let `gᵢ` add up to `1`, with supports in compact sets
`Bᵢ` forming a locally finite family. If every piece `u ↦ gᵢ P (gⱼ u)` of a properly supported
operator `P` has a transpose on compactly supported sections with outputs in `supp gⱼ` and only
depending on `gᵢ v`, zero when the piece is, then `P` has a properly supported transpose on
compactly supported sections: the locally finite sum of the transposes of the pieces. -/
private theorem exists_isSectionProperlySupported_forall_isCompact_integral_eq_of_partition
    {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {B : ι → Set M}
    (hB : LocallyFinite B) (hBc : ∀ i, IsCompact (B i)) (hgB : ∀ i, tsupport (g i) ⊆ B i)
    (hg1 : ∀ x, ∑ᶠ i, g i x = 1) (hP : IsSectionProperlySupported P)
    (hpair : ∀ i j, ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      (∀ v, (Q v).tsupport ⊆ tsupport (g j)) ∧ (∀ v, g i • v = 0 → Q v = 0) ∧
        (∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          IsCompact u.tsupport → IsCompact v.tsupport →
            ∫ x, β x ((g i • (P ∘ₗ (g j • LinearMap.id))) u x) (v x) ∂μ =
              ∫ x, βE x (u x) (Q v x) ∂μ) ∧
        (g i • (P ∘ₗ (g j • LinearMap.id)) = 0 → Q = 0)) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      IsSectionProperlySupported Q ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          IsCompact u.tsupport → IsCompact v.tsupport →
            ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  choose Q' hQ'supp hQ'loc hQ'adj hQ'0 using hpair
  set T := fun i j ↦ g i • (P ∘ₗ (g j • LinearMap.id))
  -- The nonzero pieces sit over the sets `Bᵢ ∪ Bⱼ`, which form a locally finite family.
  set S := fun p : ι × ι ↦ {x | x ∈ B p.1 ∪ B p.2 ∧ T p.1 p.2 ≠ 0}
  have hS : LocallyFinite S := hP.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero
    hB hgB fun i ↦ (hBc i).of_isClosed_subset (isClosed_tsupport _) (hgB i)
  have hsupp (p : ι × ι) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) :
      (Q' p.1 p.2 v).tsupport ⊆ S p := by
    by_cases hT : T p.1 p.2 = 0
    · simp [hQ'0 _ _ hT, ContMDiffSection.tsupport_zero]
    · exact fun x hx ↦ ⟨Or.inr (hgB _ (hQ'supp _ _ v hx)), hT⟩
  -- `Q'ᵢⱼ v` vanishes when `v` vanishes on `Bᵢ`.
  have hvanish (p : ι × ι) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
      (hv : ∀ y ∈ B p.1, v y = 0) : Q' p.1 p.2 v = 0 :=
    hQ'loc _ _ v <| ContMDiffSection.ext fun x ↦ by
      by_cases hx : x ∈ tsupport (g p.1)
      · simp [hv x (hgB _ hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
  have hQ' (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) :
      LocallyFinite fun p : ι × ι ↦ {x | Q' p.1 p.2 v x ≠ 0} :=
    hS.subset fun p x hx ↦ hsupp p v ((Q' p.1 p.2 v).mem_tsupport_of_ne_zero hx)
  refine ⟨ContMDiffSection.locallyFiniteSum (fun p : ι × ι ↦ Q' p.1 p.2) hQ',
    isSectionProperlySupported_locallyFiniteSum hS (fun p ↦ ?_) hsupp fun p v hv ↦ ?_,
    fun u v hu hv ↦ integral_eq_integral_locallyFiniteSum (hβ := hβ) (hβE := hβE) hB hgB hg1
      hQ'adj (fun p v x hx ↦ ⟨hgB _ (hQ'supp _ _ v ((Q' p.1 p.2 v).mem_tsupport_of_ne_zero hx)),
        by_contra fun h ↦ hx <| by
          rw [hvanish p v fun y hy ↦ by_contra fun hy' ↦ h ⟨y, hy, hy'⟩,
            ContMDiffSection.coe_zero, Pi.zero_apply]⟩) hu hv⟩
  · by_cases hT : T p.1 p.2 = 0
    · simp [S, hT]
    · simpa [S, hT] using (hBc p.1).union (hBc p.2)
  · by_cases hT : T p.1 p.2 = 0
    · simp [hQ'0 _ _ hT]
    · exact hvanish p v fun y hy ↦ hv.self_of_nhdsSet y ⟨Or.inl hy, hT⟩

variable (hβ hβE) in
include hβ hβE in
/-- **Pseudodifferential operators between bundles on a σ-compact manifold have transposes.** Let
`E`, `F`, `E'` and `F'` be smooth complex vector bundles of finite rank over a σ-compact manifold
`M` modelled on `ℝⁿ` with `n ≠ 0`, compact or not, with fibrewise complex-bilinear pairings `βE` of
`E` with `E'` and `β` of `F` with `F'`, smooth on smooth sections, `βE` being nondegenerate: every
`βE x` is a bijection of `E x` onto the functionals on `E' x`. Let `μ` be a measure on `M`, finite
on compact sets, with a smooth positive density. Every classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` has a transpose `Q : Γ(F') → Γ(E')`,

`∫ β (P u) v dμ = ∫ βE u (Q v) dμ`

for all smooth sections `u` of `E` and compactly supported smooth sections `v` of `F'`, which is a
classical pseudodifferential operator of order `m`, in particular properly supported. Its principal
symbol is the transpose of that of `P` at the opposite covector
(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq`), and through `Q` the
operator `P` acts on distributional sections
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM_apply_eq_integral`). -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_isCompact_integral_eq
    [SigmaCompactSpace M] [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hβEb : ∀ x, Function.Bijective (βE x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          IsCompact v.tsupport → ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  classical
  -- A locally finite partition of unity `gᵢ = ρᵢ ∘ eᵢ` in charts, and cutoffs `hᵢ = χᵢ ∘ eᵢ` equal
  -- to `1` near the supports of the `gᵢ`, supported in compact sets `Bᵢ`, `(Bᵢ)` locally finite.
  obtain ⟨ι, c, ρ, W, hW, hWf, hρ⟩ :=
    exists_locallyFinite_finsum_cutoffPullback_eq_one (E := CoordinateSpace n) (M := M)
  set e := fun i ↦ chartAt (CoordinateSpace n) (c i)
  have he (i : ι) : e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (c i)
  choose χ _ hχ hχW using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (ρ i).hasCompactSupport.isCompact (hW i).1
    (hW i).2.1 (hW i).2.2
  set g := fun i ↦ (e i).complexCutoffPullback (he i) (ρ i) 1
  set h := fun i ↦ (e i).complexCutoffPullback (he i) (χ i) 1
  set B := fun i ↦ (e i).symm '' tsupport (χ i)
  have hBc (i : ι) : IsCompact (B i) := (e i).isCompact_symm_image_tsupport (χ i)
  have hB : LocallyFinite B := hWf.subset fun i ↦ image_mono (hχW i)
  have hhg (i : ι) : g i * h i = g i :=
    (e i).complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset (he i)
      fun y hy ↦ (hχ i).self_of_nhdsSet y hy
  have hhB (i : ι) : tsupport (h i) ⊆ B i := (e i).tsupport_complexCutoffPullback_subset (he i) _ _
  have hgB (i : ι) : tsupport (g i) ⊆ B i := by
    rw [← hhg i, ContMDiffMap.coe_mul]
    exact tsupport_mul_subset_right.trans (hhB i)
  have hgc (i : ι) : HasCompactSupport (g i) :=
    (hBc i).of_isClosed_subset (isClosed_tsupport _) (hgB i)
  have hhc (i : ι) : HasCompactSupport (h i) :=
    (hBc i).of_isClosed_subset (isClosed_tsupport _) (hhB i)
  have hg1 (x : M) : ∑ᶠ i, g i x = 1 := by
    rw [finsum_complexCutoffPullback_one_apply he, hρ x, Complex.ofReal_one]
  -- Transposes of the pieces `u ↦ gᵢ P (gⱼ u)`, chosen zero when the piece is, assemble to `Q`.
  obtain ⟨Q, hprop, hPQ⟩ :=
    exists_isSectionProperlySupported_forall_isCompact_integral_eq_of_partition (hβ := hβ)
      (hβE := hβE) hB hBc hgB hg1 (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
      fun i j ↦ by
      by_cases hT : g i • (P ∘ₗ (g j • LinearMap.id)) = 0
      · exact ⟨0, fun v ↦ by simp [ContMDiffSection.tsupport_zero], fun _ _ ↦ rfl,
          fun u v _ _ ↦ by simp [hT], fun _ ↦ rfl⟩
      · obtain ⟨Q, hQ₁, hQ₂, hQ₃⟩ := exists_forall_integral_smul_comp_comp_smul_eq hβ hβE hμ hβEb
          hP (hgc i) (hgc j) (hhc i) (hhg i)
        exact ⟨Q, hQ₁, hQ₂, hQ₃, fun h ↦ (hT h).elim⟩
  exact ⟨Q, mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_eq hβ hβE hμ hβEb hP
    hprop hPQ, fun u v hv ↦ integral_eq_of_forall_isCompact_integral_eq
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 hprop hPQ u hv⟩

end SigmaCompact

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
(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq`). This is the compact
case of
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_isCompact_integral_eq`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_eq [CompactSpace M]
    [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
    [FiniteDimensional ℂ W'] [BorelSpace M] [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hβEb : ∀ x, Function.Bijective (βE x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  obtain ⟨Q, hQ, hPQ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_isCompact_integral_eq hβ hβE hμ
      hβEb hP
  exact ⟨Q, hQ, fun u v ↦ hPQ u v v.isClosed_tsupport.isCompact⟩

/-! ### Pseudodifferential operators on distributional sections -/

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The transpose of a transpose extends the operator.** On a σ-compact manifold, let
`Q : Γ(F') → Γ(E')` be a classical pseudodifferential operator which is a transpose of
`P : Γ(E) → Γ(F)` for the pairings `βE` and `β` and the measure `μ`, tested against compactly
supported sections of `F'`. If the continuous real-linear functional `T` on the bundle tests of
`E'` is integration against a smooth section `f` of `E`, `T φ = ∫ βE f φ dμ`, then its image
`T ∘ Q` under the transpose of `Q` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) is
integration against `P f`. So `T ↦ T ∘ Q` extends `P` from smooth sections of `E`, read as
functionals on the tests of `E'` through `βE` and `μ`, to all continuous real-linear functionals
on the tests of `E'`. -/
theorem BundleTest.sectionPseudodifferentialDualCLM_apply_eq_integral [SigmaCompactSpace M]
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [∀ x, IsScalarTower ℝ ℂ (E' x)]
    [∀ x, IsScalarTower ℝ ℂ (F' x)] (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) V' E' →L_c[ℝ] ℂ}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ φ, T φ = ∫ x, βE x (f x) (φ x) ∂μ) (ψ : BundleTest 𝓘(ℝ, CoordinateSpace n) W' F') :
    BundleTest.sectionPseudodifferentialDualCLM Q hQ T ψ = ∫ x, β x (P f x) (ψ x) ∂μ := by
  rw [BundleTest.sectionPseudodifferentialDualCLM_apply, hT]
  simp only [BundleTest.sectionPseudodifferentialCLM_apply]
  exact (hPQ f _ (ContMDiffSection.mem_compactlySupported.1
    ((ofCompactlySupported _ W' F').symm ψ).property)).symm

end Transpose

end TauCeti

namespace TauCeti

/-! ### Formal adjoints and the `L²` pairing -/

open scoped RealInnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsLocallyFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

/-- **The transpose of an operator extends its formal adjoint.** If `Q` is a formal adjoint of `P`
for `μ` and the fibre metrics, the transpose by `P` of the `L²` pairing with a smooth section `v`
of `F` is the `L²` pairing with `Q v`. -/
theorem BundleTest.sectionPseudodifferentialDualCLM_integralInnerL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    BundleTest.sectionPseudodifferentialDualCLM P hP (BundleTest.integralInnerL μ v) =
      BundleTest.integralInnerL μ (Q v) := by
  ext ψ
  rw [BundleTest.sectionPseudodifferentialDualCLM_apply, BundleTest.integralInnerL_apply,
    BundleTest.integralInnerL_apply]
  simp_rw [BundleTest.sectionPseudodifferentialCLM_apply]
  -- The section underlying the test `ψ` has compact support.
  refine (integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)).trans
    ((hPQ.integral_inner_eq (t := v) (.inl (ContMDiffSection.mem_compactlySupported.1
      ((BundleTest.ofCompactlySupported _ V E).symm ψ).property))).trans
    (integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)))

end TauCeti

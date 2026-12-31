/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Topology.VectorBundle.Dual
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Coordinates
import TauCeti.Topology.Algebra.Support

/-!
# Operators with smooth kernels between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over `M`
with model fibres `V` and `W`, and let `μ` be a measure on `M` with a smooth density in every
chart. A **kernel** from `E` to `F` assigns to each pair of points `(x, y)` a continuous linear
map `K(x, y) : E_y → F_x`; an operator `P : Γ(E) → Γ(F)` is the integral operator of `K` when

`P s (x) = ∫ K(x, y) (s y) dμ(y)`

for every smooth section `s`. The fibres of `F` carry no norm, so the integral is read weakly: for
every continuous linear functional `φ` on `F_x`,

`φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)`.

This determines `P s x`, since continuous linear functionals separate the points of a fibre
(`TauCeti.separatingDual_fiber`). The kernel is **smooth** when it is smooth in trivializations:
for trivializations `t` of `E` and `t'` of `F` in their atlases and every `v` in the model fibre of
`E`, the map `(x, y) ↦ t'ₓ (K(x, y) (t_y⁻¹ v))` is smooth on the product of their base sets. For a
finite-dimensional model fibre this is smoothness of the matrix `t'ₓ ∘ K(x, y) ∘ t_y⁻¹`.

This file shows that the properly supported integral operators with smooth kernels, in particular
those with smooth compactly supported kernels, are operators of order `-∞` between the bundles
(`TauCeti.sectionSmoothingPseudodifferentialOperators`), and that conversely every operator of order
`-∞` between bundles with finite-dimensional fibres, once localized by compactly supported cutoffs,
is of this form, on any manifold of positive dimension, as in Hörmander (III, §18.1). On a compact
manifold the cutoffs can be `1`. These are the bundle versions of
`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral`,
`TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport` and
`TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_exists_apply_eq_integral` for
operators on functions. Integral operators with smooth kernels are the remainders of the
pseudodifferential calculus between bundles, and the finite-rank operators of elliptic theory, such
as the projections onto spans of finitely many smooth sections, can be written in this form.

* `TauCeti.isSectionProperlySupported_of_forall_apply_eq_integral`: an operator with a compactly
  supported kernel is properly supported. If `K` vanishes off a compact set `C ⊆ M × M`, the
  outputs are supported in the first projection of `C`, and the operator only sees its input on
  the second projection. No smoothness and no density are needed here.
* `TauCeti.contMDiff_kernel_apply`: a smooth kernel sends a smooth section `s` of `E` to a smooth
  family `(x, y) ↦ K(x, y) (s y) ∈ F_x`. Conversely, a family of maps with this property is smooth
  in trivializations (`TauCeti.contMDiffOn_continuousLinearMapAt_kernel_symmL`), and the two
  conditions are equivalent (`TauCeti.forall_contMDiff_kernel_apply_iff`). At a fixed `x` and for a
  real linear map `φ` on `F_x`, the function `y ↦ φ (K(x, y) (s y))` is smooth
  (`TauCeti.contMDiff_apply_kernel_apply`).
* `TauCeti.sectionEntry_apply_eq_integral`: the matrix entry `f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` of an
  integral operator (`TauCeti.sectionEntry`) is the scalar integral operator with kernel
  `χ(x) ψ(y) ℓ(t'ₓ (K(x, y) (t_y⁻¹ v)))`, a smooth function on `M × M` when `K` is smooth.
* `IsSectionProperlySupported.mem_sectionSmoothingPseudodifferentialOperators_of_apply_eq_integral`:
  **a properly supported operator with a smooth kernel has order `-∞`.** Its entries are properly
  supported scalar integral operators with smooth kernels, hence of order `-∞` on `M`, and an
  operator between bundles has order `-∞` exactly when it is properly supported and all its
  entries do (`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`).
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral`: in
  particular, an operator with a smooth compactly supported kernel has order `-∞`.
* `TauCeti.exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport`: **conversely, an
  operator `P` of order `-∞` between compactly supported smooth cutoffs `f` and `g` has a smooth
  compactly supported kernel**, on a manifold of positive dimension that need not be compact, for a
  measure, finite on compact sets, with smooth nonvanishing chart densities. Finitely many cut-off
  frames `ψᵢ tᵢ⁻¹ bⱼ` of `E` and `ψ'ₖ t'ₖ⁻¹ b'ₗ` of `F`, with coefficients `ρᵢ bⱼ*(tᵢ ·)` and
  `ρ'ₖ b'ₗ*(t'ₖ ·)`, expand the sections of `E` on the support of `g` and those of `F` on the
  support of `f` (`IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`). The
  entries `Qᵢⱼₖₗ` of `P` in these frames have order `-∞`, so `u ↦ f · Qᵢⱼₖₗ (g u)` has a smooth
  compactly supported kernel `kᵢⱼₖₗ` by the scalar theorem, and
  `K(x, y) = ∑ ρᵢ(y) ψ'ₖ(x) kᵢⱼₖₗ(x, y) bⱼ*(tᵢ ·) t'ₖ⁻¹ b'ₗ`. Each term is smooth in any pair of
  trivializations, because the coordinate changes are smooth on the overlaps of the base sets and
  the cutoffs vanish off them.
* `TauCeti.exists_forall_apply_eq_integral_of_mem_sectionSmoothingPseudodifferentialOperators`:
  on a compact manifold of positive dimension, an operator of order `-∞` has a smooth kernel; the
  case `f = g = 1` of the previous statement.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_forall_exists_apply_eq_integral`:
  the operators of order `-∞` between bundles are exactly the properly supported operators `P` all
  of whose localizations `s ↦ f · P (g s)`, by compactly supported smooth functions `f` and `g`,
  have smooth compactly supported kernels. The converse direction holds entrywise: the entries of
  `s ↦ f · P (g s)` are the localizations of the entries of `P`
  (`TauCeti.sectionEntry_smul_comp_smul`), and order `-∞` on functions is decided by such
  localizations (`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport`).
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral`:
  on a compact manifold, the operators of order `-∞` are the integral operators with smooth
  kernels.
* `TauCeti.sectionSmoothKernelOperator`: the integral operator of a kernel `K` that is smooth in
  trivializations and vanishes off a compact set, against a measure finite on compact sets, as a
  linear map from the smooth sections of `E` to those of `F`, for a finite-dimensional model fibre
  of `E` and a complete model fibre of `F`. Its value at `x` is the vector of `F_x` with coordinates
  `∫ tₓ (K(x, y) (s y)) dμ(y)` in the preferred trivialization `t` of `F` at `x`, so that every
  continuous linear map `L` from `F_x` to a Banach space takes it to `∫ L (K(x, y) (s y)) dμ(y)`
  (`TauCeti.sectionSmoothKernelOperator_apply`). These values form a smooth section: near a point
  the integrand is smooth in `(x, y)`, read in the trivialization of `E` at `y`, and vanishes for
  `y` off a compact set. With smooth chart densities the operator has order `-∞`
  (`TauCeti.sectionSmoothKernelOperator_mem_sectionSmoothingPseudodifferentialOperators`), and
  every operator whose values are given weakly by these integrals is equal to it
  (`TauCeti.eq_sectionSmoothKernelOperator_of_forall_apply_eq_integral`). This is the bundle form
  of `TauCeti.smoothKernelOperator`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the operators
  of order `-∞` are those with smooth kernels).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [MeasurableSpace M] {μ : Measure M} {K : ∀ x y : M, E y →L[ℂ] F x}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Operators with compactly supported kernels between bundles are properly supported.** If
`φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for every continuous linear functional `φ` on `F_x`, for a
kernel `K` vanishing off a compact set `C ⊆ M × M`, then `P s` is supported in the first projection
of `C`, and `P s` vanishes as soon as `s` vanishes on the second projection. -/
theorem isSectionProperlySupported_of_forall_apply_eq_integral
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0)
    (hP : ∀ s x (φ : F x →L[ℂ] ℂ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ) :
    IsSectionProperlySupported P := by
  obtain ⟨C, hC, hK⟩ := hKc
  -- The kernel vanishes at `(x, y)` unless `x ∈ A` and `y ∈ B`, the projections of `C`.
  set A := Prod.fst '' C
  set B := Prod.snd '' C
  have hA : IsCompact A := hC.image continuous_fst
  have hB : IsCompact B := hC.image continuous_snd
  have hK' {x y : M} (h : x ∉ A ∨ y ∉ B) : K x y = 0 :=
    hK x y fun hxy ↦ h.elim (· ⟨_, hxy, rfl⟩) (· ⟨_, hxy, rfl⟩)
  -- A value of `P s` is zero as soon as every term of its integral is.
  have hzero {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {x : M} (h : ∀ y, K x y (s y) = 0) :
      P s x = 0 := by
    have := separatingDual_fiber (𝕜 := ℂ) (F := W) F x
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun φ ↦ ?_
    simp [hP, h]
  refine isSectionProperlySupported_iff.2 fun _ _ ↦
    ⟨A ∪ B, hA.union hB, fun s _ ↦ ?_, fun s hs x _ ↦ hzero fun y ↦ ?_⟩
  · refine ((ContMDiffSection.tsupport_subset_iff hA.isClosed).2 fun x hx ↦
      hzero fun y ↦ ?_).trans subset_union_left
    simp [hK' (.inl hx)]
  · by_cases hy : y ∈ B
    · simp [hs.self_of_nhdsSet y (mem_union_right A hy)]
    · simp [hK' (.inr hy)]

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)

omit [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [MeasurableSpace M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
include hψ hχ in
/-- The kernel `(x, y) ↦ χ(x) ψ(y) ℓ(t'ₓ (K(x, y) (t_y⁻¹ v)))` of a matrix entry of an integral
operator between bundles is smooth on `M × M` when `K` is smooth in the trivializations `t` and
`t'`. -/
private theorem contMDiff_entryKernel
    (hK : ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
      (t'.baseSet ×ˢ t.baseSet)) :
    ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : M × M ↦
        (ψ p.2 • χ p.1) • ℓ (t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v))) := by
  have hcut : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞
      fun p : M × M ↦ ψ p.2 • χ p.1 :=
    (ψ.contMDiff.comp contMDiff_snd).smul (χ.contMDiff.comp contMDiff_fst)
  exact ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn hK).contMDiff_smul_of_tsupport_subset
    (t'.open_baseSet.prod t.open_baseSet) hcut.contMDiffOn
    ((tsupport_snd_smul_fst_subset ψ χ).trans (prod_mono hχ hψ))

omit [T2Space M] in
/-- **The entries of an integral operator between bundles.** If `P` acts on the section
`s = f ψ t⁻¹ v` as the integral operator of a kernel `K`, in the sense that
`φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for every continuous linear functional `φ` on `F_x`, then
its matrix entry `f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` acts on `f` as the scalar integral operator with
kernel `χ(x) ψ(y) ℓ(t'ₓ (K(x, y) (t_y⁻¹ v)))`. -/
theorem sectionEntry_apply_eq_integral
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M)
    (hP : ∀ φ : F x →L[ℂ] ℂ, φ (P (f • t.cutoffFrameSection ψ hψ v) x) =
      ∫ y, φ (K x y ((f • t.cutoffFrameSection ψ hψ v) y)) ∂μ) :
    sectionEntry t ψ hψ v t' χ hχ ℓ P f x =
      ∫ y, (ψ y • χ x) • ℓ (t'.continuousLinearMapAt ℂ x (K x y (t.symmL ℂ y v))) * f y ∂μ := by
  rw [sectionEntry_apply, ← ℓ.comp_apply, hP, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  -- Off the base set of `t` the cutoff `ψ` vanishes, and on it the frame section is `t⁻¹ (ψ v)`.
  by_cases hy : y ∈ t.baseSet
  · simp only [ContMDiffSection.smul_apply_of_normedAlgebra,
      t.cutoffFrameSection_apply_eq_symmL ψ hψ v hy, map_smul, ContinuousLinearMap.comp_apply,
      smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hψ h)
    simp [hψy]

/-- **Properly supported operators with smooth kernels between bundles have order `-∞`.** Let `μ` be
a measure on `M` with a smooth density `ρ` in every chart `e` of the maximal atlas, in the sense
that `∫ f dμ = ∫_{e.target} ρ(y) f(e⁻¹ y) dy` for continuous compactly supported functions `f`
supported in the chart source. Let `K(x, y) : E_y → F_x` be a kernel that is smooth in
trivializations: for trivializations `t` of `E` and `t'` of `F` in their atlases and every `v`,
`(x, y) ↦ t'ₓ (K(x, y) (t_y⁻¹ v))` is smooth on the product of their base sets. If `P` is properly
supported and acts on compactly supported sections as the integral operator of `K`, that is,
`φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for every compactly supported smooth section `s` and every
continuous linear functional `φ` on `F_x`, then `P` has order `-∞`. The kernel need not have compact
support. -/
theorem
    IsSectionProperlySupported.mem_sectionSmoothingPseudodifferentialOperators_of_apply_eq_integral
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hPs : IsSectionProperlySupported P)
    (hP : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport →
      ∀ (x : M) (φ : F x →L[ℂ] ℂ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ) :
    P ∈ sectionSmoothingPseudodifferentialOperators :=
  -- Each entry is a properly supported scalar operator with a smooth kernel.
  mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨hPs, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
      IsProperlySupported.mem_smoothingPseudodifferentialOperators_of_apply_eq_integral hμ
        (contMDiff_entryKernel t ψ hψ v t' χ hχ ℓ (hK t t' v))
        (hPs.sectionEntry t ψ hψ v t' χ hχ ℓ) fun f hf x ↦
          sectionEntry_apply_eq_integral t ψ hψ v t' χ hχ ℓ f x <| hP _
            (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
              hf _) x⟩

/-- **Operators with smooth compactly supported kernels between bundles have order `-∞`.** Let `μ`
be a measure on `M` with smooth chart densities and `K(x, y) : E_y → F_x` a kernel smooth in
trivializations, as in
`IsSectionProperlySupported.mem_sectionSmoothingPseudodifferentialOperators_of_apply_eq_integral`.
If `K` vanishes off a compact subset of `M × M` and `P` is the integral operator of `K`, that is,
`φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for every smooth section `s` and every continuous linear
functional `φ` on `F_x`, then `P` has order `-∞`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0)
    (hP : ∀ s x (φ : F x →L[ℂ] ℂ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ) :
    P ∈ sectionSmoothingPseudodifferentialOperators :=
  (isSectionProperlySupported_of_forall_apply_eq_integral hKc
    hP).mem_sectionSmoothingPseudodifferentialOperators_of_apply_eq_integral hμ hK fun s _ ↦ hP s

/-! ### Operators of order `-∞` have smooth kernels -/

section Kernel

omit [T2Space M] [MeasurableSpace M] in
include hψ hχ in
/-- A term `(x, y) ↦ ψ(y) χ(x) k(x, y) ℓ(t_y e) t'ₓ⁻¹ w` of the kernel of an operator of order
`-∞`, read in trivializations `T` of `E` and `T'` of `F`, is smooth on the product of their base
sets, for a smooth function `k` on `M × M`. -/
private theorem contMDiffOn_frameKernelTerm (T : Trivialization V (π V E))
    [MemTrivializationAtlas T] (T' : Trivialization W (π W F)) [MemTrivializationAtlas T']
    (v : V) {k : M × M → ℂ}
    (hk : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ k)
    (ℓ' : V →L[ℂ] ℂ) (w : W) :
    ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ ((ψ p.2 • χ p.1) • k p * ℓ' (t.continuousLinearMapAt ℂ p.2
        (T.symmL ℂ p.2 v))) • T'.continuousLinearMapAt ℂ p.1 (t'.symmL ℂ p.1 w))
      (T'.baseSet ×ˢ T.baseSet) := by
  have hcut : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞
      fun p : M × M ↦ ψ p.2 • χ p.1 :=
    (ψ.contMDiff.comp contMDiff_snd).smul (χ.contMDiff.comp contMDiff_fst)
  intro p hp
  by_cases hpc : p ∈ tsupport fun p : M × M ↦ ψ p.2 • χ p.1
  · -- On the support of the cutoff, both coordinate changes are smooth near `p`.
    have hpt := (tsupport_snd_smul_fst_subset ψ χ).trans (prod_mono hχ hψ) hpc
    have hO : (t'.baseSet ∩ T'.baseSet) ×ˢ (T.baseSet ∩ t.baseSet) ∈ 𝓝 p :=
      ((t'.open_baseSet.inter T'.open_baseSet).prod (T.open_baseSet.inter t.open_baseSet)).mem_nhds
        ⟨⟨hpt.1, hp.1⟩, hp.2, hpt.2⟩
    have hy : ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
        (fun p : M × M ↦ ℓ' (t.continuousLinearMapAt ℂ p.2 (T.symmL ℂ p.2 v)))
        ((t'.baseSet ∩ T'.baseSet) ×ˢ (T.baseSet ∩ t.baseSet)) :=
      (ℓ'.restrictScalars ℝ).contMDiff.comp_contMDiffOn
        ((T.contMDiffOn_continuousLinearMapAt_symmL t v).comp contMDiff_snd.contMDiffOn
          fun q hq ↦ hq.2)
    have hx : ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
        (fun p : M × M ↦ T'.continuousLinearMapAt ℂ p.1 (t'.symmL ℂ p.1 w))
        ((t'.baseSet ∩ T'.baseSet) ×ˢ (T.baseSet ∩ t.baseSet)) :=
      (t'.contMDiffOn_continuousLinearMapAt_symmL T' w).comp contMDiff_fst.contMDiffOn
        fun q hq ↦ hq.1
    -- Multiplication of a vector by a complex scalar is a real continuous bilinear map.
    have hc := ((hcut p).smul (hk p)).mul (hy.contMDiffAt hO)
    exact (((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).contMDiff.contMDiffAt.comp p
      hc).clm_apply (hx.contMDiffAt hO)).contMDiffWithinAt
  · -- Off the support of the cutoff, the term vanishes near `p`.
    refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hpc] with q hq
    rw [hq, Pi.zero_apply, zero_smul, zero_mul, zero_smul]

section FrameKernel

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (c : ι → M) (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt V E (c i)).baseSet)
  (c' : κ → M) (ψ' : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hψ' : ∀ k, tsupport (ψ' k) ⊆ (trivializationAt W F (c' k)).baseSet)
  (kk : ι → Fin (Module.finrank ℂ V) → κ → Fin (Module.finrank ℂ W) → M × M → ℂ)

/-- The kernel `(x, y) ↦ ∑ ρᵢ(y) ψ'ₖ(x) kᵢⱼₖₗ(x, y) bⱼ*(tᵢ ·) t'ₖ⁻¹ b'ₗ` assembled from scalar
kernels `kᵢⱼₖₗ` and cut-off frames, for bases `(bⱼ)` of `V` and `(b'ₗ)` of `W` and the preferred
trivializations `tᵢ` of `E` at `cᵢ` and `t'ₖ` of `F` at `c'ₖ`. It is read through the preferred
trivialization of `F` at `x`, so that it is a continuous linear map `E_y → F_x`. -/
private noncomputable def frameKernel (x y : M) : E y →L[ℂ] F x :=
  ((trivializationAt W F x).symmL ℂ x).comp (∑ k, ∑ l, ∑ i, ∑ j,
    ((ρ i y • ψ' k x) • kk i j k l (x, y)) •
      (((Module.finBasis ℂ V).coord j).toContinuousLinearMap.comp
        ((trivializationAt V E (c i)).continuousLinearMapAt ℂ y)).smulRight
        ((trivializationAt W F x).continuousLinearMapAt ℂ x
          ((trivializationAt W F (c' k)).symmL ℂ x (Module.finBasis ℂ W l))))

omit [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [MeasurableSpace M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
private theorem frameKernel_apply (x y : M) (e : E y) :
    frameKernel c ρ c' ψ' kk x y e = ∑ k, ∑ l, ∑ i, ∑ j,
      ((ρ i y • ψ' k x) • kk i j k l (x, y) * (Module.finBasis ℂ V).coord j
        ((trivializationAt V E (c i)).continuousLinearMapAt ℂ y e)) •
          (trivializationAt W F (c' k)).symmL ℂ x (Module.finBasis ℂ W l) := by
  simp only [frameKernel, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_smul,
    (trivializationAt W F x).symmL_continuousLinearMapAt
      (FiberBundle.mem_baseSet_trivializationAt' x), LinearMap.coe_toContinuousLinearMap']

omit [T2Space M] [MeasurableSpace M] in
include hρ hψ' in
/-- The kernel assembled from smooth scalar kernels is smooth in trivializations. -/
private theorem contMDiffOn_frameKernel
    (hkk : ∀ i j k l,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ (kk i j k l))
    (T : Trivialization V (π V E)) [MemTrivializationAtlas T] (T' : Trivialization W (π W F))
    [MemTrivializationAtlas T'] (v : V) :
    ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ T'.continuousLinearMapAt ℂ p.1 (frameKernel c ρ c' ψ' kk p.1 p.2
        (T.symmL ℂ p.2 v)))
      (T'.baseSet ×ˢ T.baseSet) := by
  -- Read in `T` and `T'`, the kernel is a finite sum of smooth terms.
  refine (contMDiffOn_finsetSum (t := .univ) fun k _ ↦ contMDiffOn_finsetSum (t := .univ)
    fun l _ ↦ contMDiffOn_finsetSum (t := .univ) fun i _ ↦ contMDiffOn_finsetSum (t := .univ)
      fun j _ ↦ contMDiffOn_frameKernelTerm (trivializationAt V E (c i)) (ρ i) (hρ i)
        (trivializationAt W F (c' k)) (ψ' k) (hψ' k) T T' v (hkk i j k l)
        ((Module.finBasis ℂ V).coord j).toContinuousLinearMap (Module.finBasis ℂ W l)).congr
    fun p _ ↦ ?_
  simp only [frameKernel_apply, map_sum, map_smul, LinearMap.coe_toContinuousLinearMap']

omit [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [MeasurableSpace M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- The kernel assembled from compactly supported scalar kernels vanishes off a compact set. -/
private theorem exists_isCompact_frameKernel_eq_zero
    (hkc : ∀ i j k l, HasCompactSupport (kk i j k l)) :
    ∃ C : Set (M × M), IsCompact C ∧
      ∀ x y, (x, y) ∉ C → frameKernel (E := E) (F := F) c ρ c' ψ' kk x y = 0 := by
  refine ⟨⋃ (i) (j) (k) (l), tsupport (kk i j k l),
    isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ isCompact_iUnion fun k ↦
      isCompact_iUnion fun l ↦ hkc i j k l, fun x y hxy ↦ ContinuousLinearMap.ext fun e ↦ ?_⟩
  -- Off the union of the supports, every scalar kernel vanishes at `(x, y)`.
  simp only [mem_iUnion, not_exists] at hxy
  simp [frameKernel_apply, image_eq_zero_of_notMem_tsupport (hxy _ _ _ _)]

omit [T2Space M] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
include hρ in
/-- The integral of the kernel assembled from smooth compactly supported scalar kernels against a
smooth section `s`, paired with a functional `φ`, splits into the integrals of the scalar kernels
against the cut-off frame coefficients of `s`. -/
private theorem integral_frameKernel [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
    (hkk : ∀ i j k l,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ (kk i j k l))
    (hkc : ∀ i j k l, HasCompactSupport (kk i j k l))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
    ∫ y, φ (frameKernel c ρ c' ψ' kk x y (s y)) ∂μ = ∑ k, ∑ l, ∑ i, ∑ j,
      ∫ y, kk i j k l (x, y) * (trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
        ((Module.finBasis ℂ V).coord j).toContinuousLinearMap s y *
        ((ψ' k x : ℂ) * φ ((trivializationAt W F (c' k)).symmL ℂ x (Module.finBasis ℂ W l)))
        ∂μ := by
  -- Each term is continuous and compactly supported, hence integrable.
  have hint (i : ι) (j : Fin (Module.finrank ℂ V)) (k : κ) (l : Fin (Module.finrank ℂ W))
      (z : ℂ) : Integrable (fun y ↦ kk i j k l (x, y) *
        (trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
          ((Module.finBasis ℂ V).coord j).toContinuousLinearMap s y * z) μ :=
    ((((hkk i j k l).continuous.comp (continuous_const.prodMk continuous_id)).mul
      (ContMDiffMap.contMDiff _).continuous).mul continuous_const).integrable_of_hasCompactSupport
        ((hkc i j k l).comp_prodMk_right x).mul_right.mul_right
  have h (y : M) : φ (frameKernel c ρ c' ψ' kk x y (s y)) =
      ∑ k, ∑ l, ∑ i, ∑ j, kk i j k l (x, y) *
        (trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
          ((Module.finBasis ℂ V).coord j).toContinuousLinearMap s y *
      ((ψ' k x : ℂ) * φ ((trivializationAt W F (c' k)).symmL ℂ x (Module.finBasis ℂ W l))) := by
    simp only [frameKernel_apply, map_sum, map_smul, smul_eq_mul, Complex.real_smul,
      Bundle.Trivialization.cutoffFrameCoeff_apply, LinearMap.coe_toContinuousLinearMap']
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  simp only [h]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _
    fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j k l _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _
    fun j _ ↦ hint i j k l _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j k l _]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j k l _

end FrameKernel

/-- **An operator of order `-∞` between bundles, between compactly supported cutoffs, has a smooth
kernel.** Let `M` be a manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, let `E` and
`F` have finite-dimensional fibres, and let `μ` be a measure on `M`, finite on compact sets, with a
smooth nonvanishing density in every chart. If `P : Γ(E) → Γ(F)` has order `-∞` and `f`, `g` are
compactly supported smooth functions, then `s ↦ f · P (g s)` is the integral operator of a kernel
`K(x, y) : E_y → F_x` which vanishes off a compact subset of `M × M` and is smooth in
trivializations: `φ (f(x) P (g s) (x)) = ∫ φ (K(x, y) (s y)) dμ(y)` for every smooth section `s`
and every continuous linear functional `φ` on `F_x`, and `(x, y) ↦ t'ₓ (K(x, y) (t_y⁻¹ v))` is
smooth on the product of the base sets of trivializations `t` of `E` and `t'` of `F` in their
atlases. -/
theorem exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    ∃ K : ∀ x y : M, E y →L[ℂ] F x,
      (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
          ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
            (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
            (t'.baseSet ×ˢ t.baseSet)) ∧
        (∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0) ∧
          ∀ s x (φ : F x →L[ℂ] ℂ), φ (f x • P (g • s) x) = ∫ y, φ (K x y (s y)) ∂μ := by
  -- Finitely many cut-off frames expand the sections of `E` on the support of `g`, and those of
  -- `F` on the support of `f`.
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hE⟩ :=
    hg.exists_smul_eq_sum_sum_mul_cutoffFrameCoeff_smul_cutoffFrameSection
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E) (Module.finBasis ℂ V)
  obtain ⟨κ, _, c', ρ', ψ', hρ', hψ', hF⟩ :=
    hf.isCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) (Module.finBasis ℂ W)
  -- The entries of `P` in these frames have order `-∞`, so between `f` and `g` they have smooth
  -- compactly supported kernels.
  have hQ := (mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 hP).2
  choose kk hkk hkkc hkkP using fun i j k l ↦
    exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport hμ
      (hQ (trivializationAt V E (c i)) (ψ i) (hψ i) (Module.finBasis ℂ V j)
        (trivializationAt W F (c' k)) (ρ' k) (hρ' k)
        ((Module.finBasis ℂ W).coord l).toContinuousLinearMap) hf hg
  refine ⟨frameKernel c ρ c' ψ' kk, contMDiffOn_frameKernel c ρ hρ c' ψ' hψ' kk hkk,
    exists_isCompact_frameKernel_eq_zero c ρ c' ψ' kk hkkc, fun s x φ ↦ ?_⟩
  rw [integral_frameKernel c ρ hρ c' ψ' kk hkk hkkc]
  simp only [integral_mul_const, ← hkkP]
  -- Both sides carry the factor `f(x)`; at a point of the support of `f`, expand `P (g s)` in the
  -- frames of `F`, and `g s` in those of `E`.
  rw [map_smul, smul_eq_mul]
  by_cases hx : x ∈ tsupport f
  swap
  · simp [image_eq_zero_of_notMem_tsupport hx]
  have hPs := hF (P (g • s)) x hx
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra] at hPs
  rw [← hPs, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, Bundle.Trivialization.apply_cutoffFrameSection]
  conv_lhs => rw [hE s]
  simp only [map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sectionEntry_apply_eq_cutoffFrameCoeff]
  ring

/-- **Operators of order `-∞` between bundles on a compact manifold have smooth kernels.** Let `M`
be compact of positive dimension, let `E` and `F` have finite-dimensional fibres, and let `μ` be a
measure on `M` with a smooth nonvanishing density in every chart. Every operator `P : Γ(E) → Γ(F)`
of order `-∞` is the integral operator of a kernel `K(x, y) : E_y → F_x` which is smooth in
trivializations: `φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for every smooth section `s` and every
continuous linear functional `φ` on `F_x`, and `(x, y) ↦ t'ₓ (K(x, y) (t_y⁻¹ v))` is smooth on the
product of the base sets of trivializations `t` of `E` and `t'` of `F` in their atlases. -/
theorem exists_forall_apply_eq_integral_of_mem_sectionSmoothingPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    ∃ K : ∀ x y : M, E y →L[ℂ] F x,
      (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
          ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
            (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
            (t'.baseSet ×ˢ t.baseSet)) ∧
        ∀ s x (φ : F x →L[ℂ] ℂ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ := by
  -- On a compact manifold the cutoffs can be `1`.
  obtain ⟨K, hK, -, hKs⟩ := exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport hμ hP
    (f := 1) (g := 1) (.of_compactSpace _) (.of_compactSpace _)
  exact ⟨K, hK, fun s x φ ↦ by simpa using hKs s x φ⟩

/-- **The operators of order `-∞` between bundles are the properly supported operators with smooth
kernels.** Let `M` be a manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, let `E` and
`F` have finite-dimensional fibres, and let `μ` be a measure on `M`, finite on compact sets, with a
smooth nonvanishing density in every chart. An operator `P : Γ(E) → Γ(F)` has order `-∞` exactly
when it is properly supported and, for all compactly supported smooth functions `f` and `g`, the
operator `s ↦ f · P (g s)` is the integral operator of a kernel `K(x, y) : E_y → F_x` which
vanishes off a compact subset of `M × M` and is smooth in trivializations. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_forall_exists_apply_eq_integral
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y)) :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔ IsSectionProperlySupported P ∧
      ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → ∃ K : ∀ x y : M, E y →L[ℂ] F x,
          (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
            (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
              ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
                (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
                (t'.baseSet ×ˢ t.baseSet)) ∧
            (∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0) ∧
              ∀ s x (φ : F x →L[ℂ] ℂ), φ (f x • P (g • s) x) = ∫ y, φ (K x y (s y)) ∂μ := by
  refine ⟨fun hP ↦ ⟨(mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 hP).1,
      fun f g hf hg ↦ exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport hμ hP hf hg⟩,
    fun ⟨hP, h⟩ ↦ mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
      ⟨hP, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩⟩
  -- Each entry is properly supported, and its localizations `f Q g` are the entries of
  -- `s ↦ f · P (g s)`, an integral operator with a smooth compactly supported kernel.
  refine mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport
    (hP.sectionEntry t ψ hψ v t' χ hχ ℓ) fun f g hf hg ↦ ?_
  obtain ⟨K, hK, hKc, hKs⟩ := h f g hf hg
  rw [← sectionEntry_smul_comp_smul]
  refine (mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1
    (mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) hK hKc fun s x φ ↦ ?_)).2
    t ψ hψ v t' χ hχ ℓ
  simpa using hKs s x φ

/-- **On a compact manifold, the operators of order `-∞` between bundles are the integral operators
with smooth kernels.** Let `M` be compact of positive dimension, let `E` and `F` have
finite-dimensional fibres, and let `μ` be a measure on `M` with a smooth nonvanishing density in
every chart. An operator `P : Γ(E) → Γ(F)` has order `-∞` exactly when there is a kernel
`K(x, y) : E_y → F_x`, smooth in trivializations, with `φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for
every smooth section `s` and every continuous linear functional `φ` on `F_x`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y)) :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔ ∃ K : ∀ x y : M, E y →L[ℂ] F x,
      (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
          ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
            (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
            (t'.baseSet ×ˢ t.baseSet)) ∧
        ∀ s x (φ : F x →L[ℂ] ℂ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ :=
  ⟨exists_forall_apply_eq_integral_of_mem_sectionSmoothingPseudodifferentialOperators hμ,
    fun ⟨_, hK, hP⟩ ↦ mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) hK
      ⟨univ, isCompact_univ, fun _ _ h ↦ (h (mem_univ _)).elim⟩ hP⟩

end Kernel

/-! ### The integral operator of a smooth kernel -/

section SectionSmoothKernelOperator

variable [FiniteDimensional ℂ V]

omit [T2Space M] [MeasurableSpace M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- A kernel smooth in trivializations, applied to a smooth section `s` and read in a
trivialization `t'` of `F`, is smooth near every point `(x₀, y₀)` with `x₀` in the base set of
`t'`. -/
private theorem contMDiffAt_continuousLinearMapAt_kernel_apply
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x₀ y₀ : M} (hx₀ : x₀ ∈ t'.baseSet) :
    ContMDiffAt (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (s p.2))) (x₀, y₀) := by
  set t := trivializationAt V E y₀
  have hy₀ : y₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  have hO : t'.baseSet ×ˢ t.baseSet ∈ 𝓝 (x₀, y₀) :=
    (t'.open_baseSet.prod t.open_baseSet).mem_nhds ⟨hx₀, hy₀⟩
  -- Read in `t'` and `t`, the kernel is a smooth family of real-linear maps `V → W`.
  have hA : ContMDiffAt (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      𝓘(ℝ, V →L[ℝ] W) ∞ (fun p : M × M ↦ (((t'.continuousLinearMapAt ℂ p.1).comp
        ((K p.1 p.2).comp (t.symmL ℂ p.2))).restrictScalars ℝ)) (x₀, y₀) :=
    contMDiffAt_clm_apply.2 fun v ↦ (hK t t' v).contMDiffAt hO
  -- The coordinates of `s` in `t` are smooth near `y₀`.
  have hs : ContMDiffAt (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
      (fun p : M × M ↦ t.continuousLinearMapAt ℂ p.2 (s p.2)) (x₀, y₀) :=
    (ContMDiffAt.contMDiffAt_continuousLinearMapAt_trivializationAt (R := ℂ)
      (s.contMDiff y₀)).comp (x₀, y₀) contMDiffAt_snd
  refine (hA.clm_apply hs).congr_of_eventuallyEq ?_
  filter_upwards [hO] with p hp
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
    Function.comp_apply, t.symmL_continuousLinearMapAt hp.2]

omit [T2Space M] [MeasurableSpace M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- A kernel `K(x, y) : E_y → F_x` that is smooth in trivializations sends every smooth section `s`
of `E` to a smooth family `(x, y) ↦ K(x, y) (s y) ∈ F_x`. -/
theorem contMDiff_kernel_apply
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
      fun p : M × M ↦ TotalSpace.mk' W p.1 (K p.1 p.2 (s p.2)) := fun p₀ ↦ by
  have hp₀ := FiberBundle.mem_baseSet_trivializationAt' (F := W) (E := F) p₀.1
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_fst,
    (contMDiffAt_continuousLinearMapAt_kernel_apply hK _ s hp₀).congr_of_eventuallyEq ?_⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((trivializationAt W F p₀.1).open_baseSet.mem_nhds hp₀)] with p hp
  exact ((trivializationAt W F p₀.1).continuousLinearMapAt_apply_of_mem ℂ hp _).symm

omit [T2Space M] [MeasurableSpace M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- At a fixed `x`, a kernel `K(x, y) : E_y → F_x` smooth in trivializations gives a smooth function
`y ↦ φ (K(x, y) (s y))` for every smooth section `s` of `E` and continuous real linear map `φ` from
`F_x` to a normed space. -/
theorem contMDiff_apply_kernel_apply
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (x : M) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (φ : F x →L[ℝ] Z)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, Z) ∞ fun y ↦ φ (K x y (s y)) := fun y ↦ by
  let e := trivializationAt W F x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt W F x
  have h := (Bundle.contMDiffAt_totalSpace_iff.1 ((contMDiff_kernel_apply hK s).comp
    (contMDiff_const.prodMk contMDiff_id : ContMDiff _ _ ∞ fun y : M ↦ (x, y)) y)).2
  refine ((φ ∘L e.symmL ℝ x).contMDiff.contMDiffAt.comp y h).congr_of_eventuallyEq
    (.of_forall fun z ↦ congrArg φ ?_)
  exact ((e.symmL_apply (R := ℝ) hx _).trans (e.symm_apply_apply_mk hx _)).symm

omit [MeasurableSpace M] [FiniteDimensional ℂ V] in
/-- Conversely, a family of maps `K(x, y) : E_y → F_x` that sends every smooth section `s` of `E` to
a smooth family `(x, y) ↦ K(x, y) (s y) ∈ F_x` is smooth in trivializations. No linearity of
`K(x, y)` is needed. -/
theorem contMDiffOn_continuousLinearMapAt_kernel_symmL
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {K : ∀ x y : M, E y → F x}
    (hK : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
        (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
        fun p : M × M ↦ TotalSpace.mk' W p.1 (K p.1 p.2 (s p.2)))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V) :
    ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
      (t'.baseSet ×ˢ t.baseSet) := by
  intro p hp
  -- Near `p`, the frame section `t⁻¹ v` is the smooth section `ψ t⁻¹ v` for a cutoff `ψ`.
  obtain ⟨ψ, hψ, hψ1, -, hψt, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, CoordinateSpace n)
      t.open_baseSet (singleton_subset_iff.2 hp.2)
  rw [nhdsSet_singleton] at hψ1
  let ψ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨ψ, hψ⟩
  have h := (t'.contMDiffAt_iff (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (f := fun q : M × M ↦ TotalSpace.mk' W q.1 (K q.1 q.2 (t.cutoffFrameSection ψ' hψt v q.2)))
    (t'.mem_source.2 hp.1)).1 (hK _ p)
  refine (h.2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(t'.open_baseSet.prod t.open_baseSet).mem_nhds hp,
    continuousAt_snd.eventually hψ1] with q hq hq1
  have hψq : ψ' q.2 = 1 := by simpa [ψ'] using hq1
  rw [t'.continuousLinearMapAt_apply_of_mem ℂ hq.1,
    t.cutoffFrameSection_apply_eq_symmL ψ' hψt v hq.2, hψq]
  simp

omit [MeasurableSpace M] in
/-- A kernel `K(x, y) : E_y → F_x` is smooth in trivializations exactly when it sends every smooth
section `s` of `E` to a smooth family `(x, y) ↦ K(x, y) (s y) ∈ F_x`. -/
theorem forall_contMDiff_kernel_apply_iff [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] :
    (∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
        (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
        fun p : M × M ↦ TotalSpace.mk' W p.1 (K p.1 p.2 (s p.2))) ↔
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet) :=
  ⟨fun hK t _ t' _ v ↦ contMDiffOn_continuousLinearMapAt_kernel_symmL (K := fun x y ↦ K x y) hK t
    t' v, contMDiff_kernel_apply⟩

omit [T2Space M] [MeasurableSpace M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V] in
/-- Multiplying a smooth kernel `K(x, y)` by `f(x) g(y)`, for smooth functions `f` and `g`, gives a
smooth kernel. -/
theorem contMDiffOn_mul_smul_kernel [∀ x, ContinuousSMul ℂ (F x)]
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V)
    (hK : ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
      (t'.baseSet ×ˢ t.baseSet))
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1
        (((f p.1 * g p.2) • K p.1 p.2) (t.symmL ℂ p.2 v))) (t'.baseSet ×ˢ t.baseSet) := by
  have hfg : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : M × M ↦ f p.1 * g p.2 :=
    (f.contMDiff.comp contMDiff_fst).mul (g.contMDiff.comp contMDiff_snd)
  simpa [Function.comp_def] using
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := W)).contMDiff.comp_contMDiffOn
      (hfg.contMDiffOn.prodMk_space hK)

omit [T2Space M] [MeasurableSpace M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V] in
/-- A sum of smooth kernels `Lₚ` supported in the sets `Tₚ` of a locally finite family in `M × M`
is a smooth kernel. -/
theorem contMDiffOn_finsum_kernel {κ : Type*} {T : κ → Set (M × M)}
    {L : κ → ∀ x y : M, E y →L[ℂ] F x} [∀ x, ContinuousAdd (F x)] (hT : LocallyFinite T)
    (hL0 : ∀ p x y, (x, y) ∉ T p → L p x y = 0) (t : Trivialization V (π V E))
    [MemTrivializationAtlas t] (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V)
    (hL : ∀ p, ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun z : M × M ↦ t'.continuousLinearMapAt ℂ z.1 (L p z.1 z.2 (t.symmL ℂ z.2 v)))
      (t'.baseSet ×ˢ t.baseSet)) :
    ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun z : M × M ↦ t'.continuousLinearMapAt ℂ z.1 ((∑ᶠ p, L p z.1 z.2) (t.symmL ℂ z.2 v)))
      (t'.baseSet ×ˢ t.baseSet) := by
  refine (contMDiffOn_finsum (f := fun (p : κ) (z : M × M) ↦
    t'.continuousLinearMapAt ℂ z.1 (L p z.1 z.2 (t.symmL ℂ z.2 v)))
      (hT.subset fun p z hz ↦ not_imp_comm.1 (hL0 p z.1 z.2) fun h ↦ hz (by simp [h])) hL).congr
      fun z _ ↦ ?_
  refine map_finsum (AddMonoidHom.mk' (fun A : E z.2 →L[ℂ] F z.1 ↦
    t'.continuousLinearMapAt ℂ z.1 (A (t.symmL ℂ z.2 v))) fun _ _ ↦ by simp) ?_
  exact (hT.point_finite z).subset fun p hp ↦ not_imp_comm.1 (hL0 p z.1 z.2) hp

variable [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]

omit [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Against a measure finite on compact sets, a kernel `K` smooth in trivializations, applied to a
smooth section `s` such that `y ↦ K(x, y) (s y)` has compact support and read through a continuous
linear map `φ` on `F_x`, is integrable. -/
theorem integrable_kernel_apply
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x : M}
    (hs : HasCompactSupport fun y ↦ K x y (s y)) {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] (φ : F x →L[ℂ] Z) :
    Integrable (fun y ↦ φ (K x y (s y))) μ := by
  have hc : Continuous fun y ↦ K x y (s y) :=
    (FiberBundle.totalSpaceMk_isInducing W F x).continuous_iff.2 <| by
      simpa [Function.comp_def] using
        (contMDiff_kernel_apply hK s).continuous.comp (.prodMk_right x)
  exact (φ.continuous.comp hc).integrable_of_hasCompactSupport (hs.comp_left (map_zero φ))

omit [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Integrating a compactly supported smooth section `s` against a sum of smooth kernels `Lₚ`
supported in the sets `Tₚ` of a locally finite family in `M × M` gives a finite sum of integrals: at
`x`, only the `p` with `Tₚ` meeting `{x} × supp s` contribute. The integrals are read through a
continuous linear map `φ` on `F_x`. -/
theorem integral_finsum_kernel_apply {κ : Type*} {T : κ → Set (M × M)}
    {L : κ → ∀ x y : M, E y →L[ℂ] F x} [∀ x, ContinuousAdd (F x)] (hT : LocallyFinite T)
    (hL0 : ∀ p x y, (x, y) ∉ T p → L p x y = 0)
    (hL : ∀ p (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun z : M × M ↦ t'.continuousLinearMapAt ℂ z.1 (L p z.1 z.2 (t.symmL ℂ z.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (hs : IsCompact s.tsupport) {x : M}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (φ : F x →L[ℂ] Z) :
    ∫ y, φ ((∑ᶠ p, L p x y) (s y)) ∂μ =
      ∑ p ∈ (hT.finite_nonempty_inter_compact ((isCompact_singleton (x := x)).prod hs)).toFinset,
        ∫ y, φ (L p x y (s y)) ∂μ := by
  have hint (p : κ) : Integrable (fun y ↦ φ (L p x y (s y))) μ :=
    integrable_kernel_apply (hL p) s (hs.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy ↦ s.mem_tsupport_of_ne_zero fun h ↦ hy (by simp [h]))
        s.isClosed_tsupport)) φ
  rw [← integral_finsetSum _ fun p _ ↦ hint p]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : s y = 0
  · simp [hy]
  dsimp only
  rw [finsum_eq_sum_of_support_subset (s := (hT.finite_nonempty_inter_compact
    ((isCompact_singleton (x := x)).prod hs)).toFinset) _ fun p hp ↦ ?_]
  · simp
  · exact (Set.Finite.mem_toFinset _).2 ⟨(x, y), not_imp_comm.1 (hL0 p x y) hp,
      mem_singleton x, s.mem_tsupport_of_ne_zero hy⟩

omit [MeasurableSpace M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [OpensMeasurableSpace M]
  [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [VectorBundle ℂ V E] in
/-- A kernel vanishing off a compact set, applied to a section, has compact support in `y`. -/
private theorem hasCompactSupport_kernel_apply
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    HasCompactSupport fun y ↦ K x y (s y) := by
  obtain ⟨C, hC, hKC⟩ := hKc
  refine HasCompactSupport.intro (hC.image continuous_snd) fun y hy ↦ ?_
  rw [hKC x y fun h ↦ hy ⟨_, h, rfl⟩, zero_apply]

/-- The value at `x` of the integral operator of `K` on `s`: the vector of `F_x` whose coordinates
in the preferred trivialization of `F` at `x` are `∫ tₓ (K(x, y) (s y)) dμ(y)`. -/
private noncomputable def kernelIntegral (μ : Measure M) (K : ∀ x y : M, E y →L[ℂ] F x)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) : F x :=
  (trivializationAt W F x).symmL ℂ x
    (∫ y, (trivializationAt W F x).continuousLinearMapAt ℂ x (K x y (s y)) ∂μ)

omit [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- A continuous linear map `L` on `F_x` takes the value of the integral operator to
`∫ L (K(x, y) (s y)) dμ(y)`. -/
private theorem map_kernelIntegral [CompleteSpace W]
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (L : F x →L[ℂ] Z) :
    L (kernelIntegral (W := W) (F := F) μ K s x) = ∫ y, L (K x y (s y)) ∂μ := by
  have hx := FiberBundle.mem_baseSet_trivializationAt W F x
  rw [kernelIntegral, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.integral_comp_comm _
    (integrable_kernel_apply hK s (hasCompactSupport_kernel_apply hKc s x) _)]
  simp only [ContinuousLinearMap.comp_apply,
    (trivializationAt W F x).symmL_continuousLinearMapAt hx]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

omit [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- The values of the integral operator of `K` on `s` form a smooth section of `F`. -/
private theorem contMDiff_kernelIntegral [CompleteSpace W]
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
      (fun x ↦ TotalSpace.mk' W x (kernelIntegral (W := W) (F := F) μ K s x)) := by
  intro x₀
  obtain ⟨C, hC, hKC⟩ := hKc
  set t' := trivializationAt W F x₀
  have hx₀ : x₀ ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x₀
  refine (contMDiffAt_section_iff x₀).2 ?_
  -- Near `x₀`, the coordinates of the value are the integral of a smooth function of `(x, y)`
  -- vanishing for `y` outside the second projection of `C`.
  refine ((hC.image continuous_snd).contMDiffAt_parametric_integral
    ((hC.image continuous_snd).measure_lt_top (μ := μ)).ne
    (f := fun x y ↦ t'.continuousLinearMapAt ℂ x (K x y (s y)))
    (fun y _ ↦ contMDiffAt_continuousLinearMapAt_kernel_apply hK t' s hx₀)
    (.of_forall fun x y hy ↦ by
      rw [hKC x y fun h ↦ hy ⟨_, h, rfl⟩, zero_apply, map_zero])).congr_of_eventuallyEq
    ?_
  filter_upwards [t'.open_baseSet.mem_nhds hx₀] with x hx
  rw [← t'.continuousLinearMapAt_apply_of_mem ℂ hx, map_kernelIntegral (μ := μ) hK ⟨C, hC, hKC⟩]

variable [CompleteSpace W]

/-- **The integral operator of a smooth kernel between bundles.** For a measure `μ` that is finite
on compact sets and a kernel `K(x, y) : E_y → F_x` that vanishes off a compact subset of `M × M`
and is smooth in trivializations, the operator `s ↦ (x ↦ ∫ K(x, y) (s y) dμ(y))` from the smooth
sections of `E` to those of `F`. The fibres of `F` carry no norm, so the integral is read weakly
(`TauCeti.sectionSmoothKernelOperator_apply`): `L (P s x) = ∫ L (K(x, y) (s y)) dμ(y)` for every
continuous linear map `L` from `F_x` to a Banach space. When `μ` has smooth chart densities the
operator has order `-∞`
(`TauCeti.sectionSmoothKernelOperator_mem_sectionSmoothingPseudodifferentialOperators`). -/
noncomputable def sectionSmoothKernelOperator (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (K : ∀ x y : M, E y →L[ℂ] F x)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ where
  toFun s := ⟨kernelIntegral μ K s, contMDiff_kernelIntegral hK hKc s⟩
  map_add' s s' := by
    ext x
    simp only [ContMDiffSection.coeFn_mk, kernelIntegral, ContMDiffSection.coe_add, Pi.add_apply,
      map_add]
    rw [integral_add (integrable_kernel_apply hK s (hasCompactSupport_kernel_apply hKc s x) _)
      (integrable_kernel_apply hK s' (hasCompactSupport_kernel_apply hKc s' x) _), map_add]
  map_smul' c s := by
    ext x
    simp only [ContMDiffSection.coeFn_mk, kernelIntegral,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, map_smul, integral_smul,
      RingHom.id_apply]

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- The value of the integral operator of a smooth kernel, read through any continuous linear map
`L` from the fibre `F_x` to a Banach space: `L (P s x) = ∫ L (K(x, y) (s y)) dμ(y)`. -/
@[simp]
theorem sectionSmoothKernelOperator_apply (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (K : ∀ x y : M, E y →L[ℂ] F x)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [CompleteSpace Z] (L : F x →L[ℂ] Z) :
    L (sectionSmoothKernelOperator μ K hK hKc s x) = ∫ y, L (K x y (s y)) ∂μ :=
  map_kernelIntegral hK hKc s x L

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- An operator whose values are given weakly by the integrals of a smooth kernel `K`, in the sense
`φ (P s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for every continuous linear functional `φ` on `F_x`, is the
integral operator of `K`: continuous linear functionals separate the points of a fibre. -/
theorem eq_sectionSmoothKernelOperator_of_forall_apply_eq_integral (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] (K : ∀ x y : M, E y →L[ℂ] F x)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ s x (φ : F x →L[ℂ] ℂ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ) :
    P = sectionSmoothKernelOperator μ K hK hKc := by
  ext s x
  have := separatingDual_fiber (𝕜 := ℂ) (F := W) F x
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ ?_
  rw [hP, sectionSmoothKernelOperator_apply]

/-- **The integral operator of a smooth kernel between bundles has order `-∞`**, for a measure
`μ`, finite on compact sets, with a smooth density in every chart. -/
theorem sectionSmoothKernelOperator_mem_sectionSmoothingPseudodifferentialOperators
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (K : ∀ x y : M, E y →L[ℂ] F x)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hKc : ∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0) :
    sectionSmoothKernelOperator μ K hK hKc ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral hμ hK hKc
    fun s x φ ↦ sectionSmoothKernelOperator_apply μ K hK hKc s x φ

end SectionSmoothKernelOperator

end TauCeti

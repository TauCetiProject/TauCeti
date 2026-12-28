/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.Sobolev
public import TauCeti.Analysis.Normed.Operator.AffineExponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.LocalSlice
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.PointwiseLimit

/-!
# Local gauge slices of the Seiberg–Witten equations on Sobolev spaces

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, without boundary, and `W → M` a complex
vector bundle with a smooth fibre metric, for instance the half-spinor bundle `W⁺` of a `Spinᶜ`
structure on a four-manifold. As in `TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.Sobolev`, an
imaginary one-form `i a` is indexed by the real form `a`. The gauge transformation `e^{i f}` acts on
configurations by

`e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)`.

For `n < 2 s` it is defined here for `f ∈ H^(s + 1)` and `(a, ψ) ∈ H^s(T*M) × H^s(W)`. The factor
`e^{i f}` is the exponential of the bounded operator `χ ↦ f · i χ` of `H^s(W)`; on smooth data it is
the fibrewise multiplication by `e^{i f(x)}`. This is an action of the additive group `H^(s + 1)`,
analytic in `f` and the configuration together, and its derivative at `f = 0` is the infinitesimal
action `d₀ f = (-2 df, f · i ψ)`.

Since `H^s(T*M) × H^s(W) = d₀ H^(s + 1) ⊕ ker d₀*`, the inverse function theorem shows that the
affine subspace `p₀ + ker d₀*` is a local slice at every configuration `p₀ = (a₀, ψ₀)` of class
`H^s`. For a closed complement `N` of the infinitesimal stabilizer `ker d₀`, the map
`(f, q) ↦ e^{i f} · (p₀ + q)` is a local analytic diffeomorphism from `N × ker d₀*` to
`H^s(T*M) × H^s(W)`. Equivalently, every configuration near `p₀` is moved into the gauge
`d₀* (p - p₀) = 0` by `e^{i f}` for a unique small `f ∈ N`. For connected `M` there are two
cases.

* If `ψ₀ ≠ 0`, then `ker d₀ = 0`, and no complement is needed.
* If `ψ₀ = 0`, then `ker d₀` is the line of constant functions, and `N` can be taken to be the space
  of functions of mean value zero
  (`TauCeti.SeibergWitten.isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero`). The
  constant gauge transformations remain and act on the slice.

## Main definitions

* `TauCeti.SeibergWitten.sobolevPhaseGenerator`: the operators `χ ↦ f · i χ`.
* `TauCeti.SeibergWitten.sobolevGaugeTransform`: the gauge transformation `e^{i f}`.

## Main results

* `TauCeti.SeibergWitten.sobolevGaugeTransform_ofContMDiffSection`: the value on smooth data.
* `TauCeti.SeibergWitten.sobolevGaugeTransform_add`: the group law.
* `TauCeti.SeibergWitten.contDiff_sobolevGaugeTransform`,
  `TauCeti.SeibergWitten.hasFDerivAt_sobolevGaugeTransform_zero`: joint analyticity, and the
  derivative at `f = 0`.
* `TauCeti.SeibergWitten.exists_openPartialHomeomorph_sobolevGaugeTransform`,
  `TauCeti.SeibergWitten.exists_openPartialHomeomorph_sobolevGaugeTransform_of_ne_zero`: the slice.
* `TauCeti.SeibergWitten.exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker`,
  `TauCeti.SeibergWitten.exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker_of_ne_zero`: moving
  configurations into the slice.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (the same construction for connections).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold ContDiff Topology

namespace TauCeti.SeibergWitten

/-! ### Preliminaries

The next lemmas are about the maps `(f, (y, z)) ↦ (y - 2 D f, exp(J f) z)` of Banach spaces, for
bounded linear `D` and `J`. They are stated for abstract spaces because instance search is slow on
products and iterated operator spaces of the Sobolev spaces below. -/

section Abstract

open ContinuousLinearMap

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : X →L[ℝ] Y)
  (J : X →L[ℝ] Z →L[ℝ] Z)

private theorem sub_affineExp_zero (p : Y × Z) :
    (p.1 - (2 : ℝ) • D 0, (J 0).affineExp 0 p.2) = p := by
  simp

variable [CompleteSpace Z]

private theorem sub_affineExp_add (hJ : ∀ f g z, J f (J g z) = J g (J f z)) (f g : X) (p : Y × Z) :
    (p.1 - (2 : ℝ) • D (f + g), (J (f + g)).affineExp 0 p.2) =
      (p.1 - (2 : ℝ) • D g - (2 : ℝ) • D f, (J f).affineExp 0 ((J g).affineExp 0 p.2)) := by
  rw [map_add, map_add, affineExp_add_zero_of_comm (hJ f g), smul_add, sub_add_eq_sub_sub_swap]

private theorem contDiff_sub_affineExp {k : WithTop ℕ∞} :
    ContDiff ℝ k fun p : X × Y × Z ↦ (p.2.1 - (2 : ℝ) • D p.1, (J p.1).affineExp 0 p.2.2) := by
  have h := (contDiff_affineExp_comp (n := k) (0 : X →L[ℝ] Z) J).comp
    (contDiff_fst.prodMk (contDiff_snd (E := X) (F := Y × Z)).snd)
  exact (contDiff_snd.fst.sub ((D.contDiff.comp contDiff_fst).const_smul _)).prodMk h

private theorem hasFDerivAt_sub_affineExp {T : X →L[ℝ] Y × Z} {p : Y × Z}
    (hT : ∀ f, T f = ((-2 : ℝ) • D f, J f p.2)) :
    HasFDerivAt (fun q : X × Y × Z ↦ (q.2.1 - (2 : ℝ) • D q.1, (J q.1).affineExp 0 q.2.2))
      (T.coprod (.id ℝ _)) (0, p) := by
  have h₁ : HasFDerivAt (fun q : X × Y × Z ↦ q.2.1 - (2 : ℝ) • D q.1)
      (fst ℝ Y Z ∘L snd ℝ X (Y × Z) - (2 : ℝ) • (D ∘L fst ℝ X (Y × Z))) (0, p) :=
    (fst ℝ Y Z ∘L snd ℝ X (Y × Z) - (2 : ℝ) • (D ∘L fst ℝ X (Y × Z))).hasFDerivAt
  have hg := hasFDerivAt_affineExp_comp_zero (0 : X →L[ℝ] Z) J p.2
  have h₂ := HasFDerivAt.comp (g := fun q : X × Z ↦ (J q.1).affineExp ((0 : X →L[ℝ] Z) q.1) q.2)
    ((0 : X), p) hg ((fst ℝ X (Y × Z)).prod (snd ℝ Y Z ∘L snd ℝ X (Y × Z))).hasFDerivAt
  refine (h₁.prodMk h₂).congr_fderiv ?_
  ext q <;> simp [hT]
end Abstract

/-- The series `e^{i t} v - v = ∑ₙ (n + 1)!⁻¹ (i t)ⁿ (i t v)`. -/
private theorem hasSum_exp_smul_sub_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (t : ℝ) (v : V) :
    HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ • (fun w : V ↦ t • Complex.I • w)^[n]
      (t • Complex.I • v)) (Complex.exp (t * Complex.I) • v - v) := by
  have hr (r : ℝ) (w : V) : (r : ℂ) • w = r • w := (RCLike.real_smul_eq_coe_smul (K := ℂ) r w).symm
  have hit (n : ℕ) : (fun w : V ↦ t • Complex.I • w)^[n] (t • Complex.I • v) =
      ((t : ℂ) * Complex.I) ^ (n + 1) • v := by
    induction n with
    | zero => rw [Function.iterate_zero_apply, zero_add, pow_one, mul_smul, hr]
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ' _ (n + 1), mul_smul _ _ v,
        mul_smul, hr]
  have h := (hasSum_nat_add_iff' 1).2 (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * Complex.I))
  rw [← Complex.exp_eq_exp_ℂ] at h
  let L : ℂ →L[ℝ] V :=
    LinearMap.toContinuousLinearMap ((LinearMap.toSpanSingleton ℂ V v).restrictScalars ℝ)
  have h2 := h.mapL L
  have hL (z : ℂ) : L z = z • v := rfl
  simp only [hL, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, sub_smul, one_smul] at h2
  refine h2.congr_fun fun n ↦ ?_
  rw [hit, ← hr, smul_smul, div_eq_inv_mul]
  push_cast
  rfl

open BundleDistribution SquareChartPartition TauCeti.Manifold CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The gauge transformations `e^{i f}` -/

/-- **Infinitesimal phase rotations on Sobolev sections**: for `f ∈ H^s` and `n < 2 s`, the bounded
operator `χ ↦ f · i χ` on `H^s(W)`, as a bounded linear function of `f`. -/
def sobolevPhaseGenerator (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    A.sobolevSpace s →L[ℝ] C.sobolevSpace s →L[ℝ] C.sobolevSpace s :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip (C.sobolevComplexStructureL s) ∘L A.sobolevSMulL C hs

/-- The defining formula `χ ↦ f · i χ`. -/
@[simp]
theorem sobolevPhaseGenerator_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f : A.sobolevSpace s) (χ : C.sobolevSpace s) :
    sobolevPhaseGenerator A C hs f χ = A.sobolevSMulL C hs f (C.sobolevComplexStructureL s χ) :=
  (rfl)

/-- Infinitesimal phase rotations commute. -/
theorem sobolevPhaseGenerator_comm (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f g : A.sobolevSpace s) (χ : C.sobolevSpace s) :
    sobolevPhaseGenerator A C hs f (sobolevPhaseGenerator A C hs g χ) =
      sobolevPhaseGenerator A C hs g (sobolevPhaseGenerator A C hs f χ) := by
  rw [sobolevPhaseGenerator_apply, sobolevPhaseGenerator_apply, sobolevPhaseGenerator_apply,
    sobolevPhaseGenerator_apply, sobolevComplexStructureL_sobolevSMulL,
    sobolevComplexStructureL_sobolevSMulL, sobolevSMulL_sobolevSMulL, sobolevSMulL_sobolevSMulL,
    sobolevSMulL_comm]

/-- **The gauge transformation `e^{i f}` on Sobolev spaces**, for `f ∈ H^(s + 1)` and `n < 2 s`:
`e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)` on `H^s(T*M) × H^s(W)`. Here `ψ ↦ e^{i f} ψ` is the
exponential of the bounded operator `χ ↦ f · i χ`, the time-one flow of this linear vector field.
See `TauCeti.SeibergWitten.sobolevGaugeTransform_ofContMDiffSection` for smooth data. -/
def sobolevGaugeTransform (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    B.sobolevSpace s × C.sobolevSpace s :=
  (p.1 - (2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M)
      ℝ).sobolevCovariantDerivativeCLM A B le_rfl f,
    (sobolevPhaseGenerator A C hs (A.inclusion (lt_add_one s).le f)).affineExp 0 p.2)

/-- The defining formula `e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)`. -/
theorem sobolevGaugeTransform_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeTransform A B C hs f p =
      (p.1 - (2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M)
          ℝ).sobolevCovariantDerivativeCLM A B le_rfl f,
        (sobolevPhaseGenerator A C hs (A.inclusion (lt_add_one s).le f)).affineExp 0 p.2) :=
  (rfl)

/-- The gauge transformation of `f = 0` is the identity. -/
@[simp]
theorem sobolevGaugeTransform_zero (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (p : B.sobolevSpace s × C.sobolevSpace s) : sobolevGaugeTransform A B C hs 0 p = p :=
  sub_affineExp_zero _ (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le) p

/-- **The group law** `e^{i (f + g)} = e^{i f} e^{i g}`. -/
theorem sobolevGaugeTransform_add (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f g : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeTransform A B C hs (f + g) p =
      sobolevGaugeTransform A B C hs f (sobolevGaugeTransform A B C hs g p) :=
  sub_affineExp_add _ (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le)
    (fun f g ↦ sobolevPhaseGenerator_comm A C hs (A.inclusion (lt_add_one s).le f)
      (A.inclusion (lt_add_one s).le g)) f g p

/-- `e^{-i f}` is a left inverse of `e^{i f}`. -/
@[simp]
theorem sobolevGaugeTransform_neg_sobolevGaugeTransform
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (f : A.sobolevSpace (s + 1))
    (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeTransform A B C hs (-f) (sobolevGaugeTransform A B C hs f p) = p := by
  rw [← sobolevGaugeTransform_add, neg_add_cancel, sobolevGaugeTransform_zero]

/-- `e^{-i f}` is a right inverse of `e^{i f}`. -/
@[simp]
theorem sobolevGaugeTransform_sobolevGaugeTransform_neg
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (f : A.sobolevSpace (s + 1))
    (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeTransform A B C hs f (sobolevGaugeTransform A B C hs (-f) p) = p := by
  rw [← sobolevGaugeTransform_add, add_neg_cancel, sobolevGaugeTransform_zero]

/-- **The gauge transformation on smooth data** is `e^{i u} · (η, σ) = (η - 2 du, e^{i u} σ)`, with
the fibrewise multiplication by `e^{i u(x)}`. -/
theorem sobolevGaugeTransform_ofContMDiffSection (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (u : Cₛ^∞⟮I₀; ℝ, Trivial M ℝ⟯)
    (η : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] ℝ, fun x : M ↦ TangentSpace I₀ x →L[ℝ] Trivial M ℝ x⟯)
    {σ ζ : Cₛ^∞⟮I₀; F, W⟯} (hζ : ∀ x, ζ x = Complex.exp ((u x : ℝ) * Complex.I) • σ x) :
    sobolevGaugeTransform A B C hs (A.ofContMDiffSection (s + 1) u)
        (B.ofContMDiffSection s η, C.ofContMDiffSection s σ) =
      (B.ofContMDiffSection s (η - (2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M)
        ℝ).smoothCovariantDerivative u), C.ofContMDiffSection s ζ) := by
  rw [sobolevGaugeTransform_apply, inclusion_ofContMDiffSection,
    sobolevCovariantDerivativeCLM_ofContMDiffSection, map_sub, map_smul]
  refine congrArg (Prod.mk _) ?_
  -- The terms of the exponential series are the classes of the smooth sections `Jⁿ (J σ)` with
  -- `J τ = u · i τ`, and in each fibre they sum to `e^{i u} σ - σ`.
  let J : Cₛ^∞⟮I₀; F, W⟯ → Cₛ^∞⟮I₀; F, W⟯ := fun τ ↦
    ((smulSection I₀ F W ∞).clmApply u).clmApply
      (ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ τ)
  have hJ (τ) : sobolevPhaseGenerator A C hs (A.ofContMDiffSection s u)
      (C.ofContMDiffSection s τ) = C.ofContMDiffSection s (J τ) := by
    rw [sobolevPhaseGenerator_apply, sobolevComplexStructureL_ofContMDiffSection,
      sobolevSMulL_ofContMDiffSection]
  have hJx (x : M) (τ : Cₛ^∞⟮I₀; F, W⟯) : J τ x = u x • Complex.I • τ x := by simp [J]
  have h := ContinuousLinearMap.hasSum_affineExp_sub_self
    (sobolevPhaseGenerator A C hs (A.ofContMDiffSection s u)) 0 (C.ofContMDiffSection s σ)
  have hit (n : ℕ) : (sobolevPhaseGenerator A C hs (A.ofContMDiffSection s u))^[n]
      (C.ofContMDiffSection s (J σ)) = C.ofContMDiffSection s (J^[n] (J σ)) :=
    ((Function.Semiconj.iterate_right (f := C.ofContMDiffSection s)
      (fun τ ↦ (hJ τ).symm) n).eq _).symm
  have hitx (x : M) (n : ℕ) (τ : Cₛ^∞⟮I₀; F, W⟯) :
      J^[n] τ x = (fun w ↦ u x • Complex.I • w)^[n] (τ x) :=
    (Function.Semiconj.iterate_right (f := fun τ : Cₛ^∞⟮I₀; F, W⟯ ↦ τ x) (ga := J)
      (gb := fun w ↦ u x • Complex.I • w) (hJx x) n).eq τ
  simp only [zero_add, hJ, hit, ← map_smul] at h
  have h' := C.eq_ofContMDiffSection_of_hasSum (nonneg_of_finrank_lt_two_mul hs) (ζ := ζ - σ) h
    fun x ↦ by
      simpa only [ContMDiffSection.coe_smul, ContMDiffSection.coe_sub, Pi.smul_apply, Pi.sub_apply,
        hitx, hJx, hζ] using hasSum_exp_smul_sub_self (u x) (σ x)
  rw [map_sub] at h'
  exact sub_left_injective h'

/-- **Joint analyticity.** The configuration `e^{i f} · p` is an analytic function of
`f ∈ H^(s + 1)` and `p ∈ H^s(T*M) × H^s(W)`. -/
theorem contDiff_sobolevGaugeTransform (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {k : ℕ∞ω} :
    ContDiff ℝ k fun p : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs p.1 p.2 :=
  contDiff_sub_affineExp _ (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le)

/-- **The infinitesimal action.** The derivative of `(f, p) ↦ e^{i f} · p` at `(0, p₀)`,
`p₀ = (a₀, ψ₀)`, is `(f, p) ↦ d₀ f + p`, where `d₀ f = (-2 df, f · i ψ₀)`. -/
theorem hasFDerivAt_sobolevGaugeTransform_zero (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (p₀ : B.sobolevSpace s × C.sobolevSpace s) :
    HasFDerivAt (fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
        sobolevGaugeTransform A B C hs q.1 q.2)
      ((sobolevGaugeDirection A B C hs p₀.2).coprod (.id ℝ _)) (0, p₀) :=
  hasFDerivAt_sub_affineExp _ (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le)
    (sobolevGaugeDirection_apply A B C hs p₀.2)

/-! ### Local slices -/

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W] [PreconnectedSpace M]
  (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (p₀ : B.sobolevSpace s × C.sobolevSpace s)

/-- **Local gauge slices.** Let `M` be connected, `n < 2 s`, and `p₀ = (a₀, ψ₀)` a configuration of
class `H^s`. For a closed complement `N` of the infinitesimal stabilizer `ker d₀` in `H^(s + 1)`,
the map `(f, q) ↦ e^{i f} · (p₀ + q)` restricts to an analytic diffeomorphism with analytic inverse
from a neighbourhood of `0` in `N × ker d₀*` to an open subset of `H^s(T*M) × H^s(W)`.

At a reducible configuration `p₀ = (a₀, 0)`, the space `N` of functions of mean value zero is such a
complement
(`TauCeti.SeibergWitten.isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero`). -/
theorem exists_openPartialHomeomorph_sobolevGaugeTransform
    {N : Submodule ℝ (A.sobolevSpace (s + 1))}
    (hN : N.IsTopCompl (sobolevGaugeDirection A B C hs p₀.2).ker) :
    ∃ e : OpenPartialHomeomorph (N × (sobolevGaugeAdjoint A B C hs p₀.2).ker)
        (B.sobolevSpace s × C.sobolevSpace s),
      0 ∈ e.source ∧ (∀ q, e q = sobolevGaugeTransform A B C hs q.1.val (p₀ + q.2.val)) ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target :=
  ContDiffOn.exists_openPartialHomeomorph_slice
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀) hN
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

/-- **Local gauge slices at irreducible configurations.** Let `M` be connected, `n < 2 s`, and
`p₀ = (a₀, ψ₀)` a configuration of class `H^s` with `ψ₀ ≠ 0`. Then `(f, q) ↦ e^{i f} · (p₀ + q)`
restricts to an analytic diffeomorphism with analytic inverse from a neighbourhood of `0` in
`H^(s + 1) × ker d₀*` to an open subset of `H^s(T*M) × H^s(W)`. -/
theorem exists_openPartialHomeomorph_sobolevGaugeTransform_of_ne_zero (hp₀ : p₀.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph
        (A.sobolevSpace (s + 1) × (sobolevGaugeAdjoint A B C hs p₀.2).ker)
        (B.sobolevSpace s × C.sobolevSpace s),
      0 ∈ e.source ∧ (∀ q, e q = sobolevGaugeTransform A B C hs q.1 (p₀ + q.2.val)) ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target :=
  ContDiffOn.exists_openPartialHomeomorph_slice_of_injective
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀)
    (sobolevGaugeDirection_injective hs hp₀)
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

/-- **Moving configurations into the slice.** Let `p₀` and `N` be as in
`TauCeti.SeibergWitten.exists_openPartialHomeomorph_sobolevGaugeTransform`. Every configuration `p`
close to `p₀` in `H^s(T*M) × H^s(W)` is moved into the slice at `p₀` by some `e^{i f(p)}` with
`f(p) ∈ N`: `d₀* (e^{i f(p)} · p - p₀) = 0`. Here `f(p)` depends analytically on `p` at `p₀`,
vanishes at `p₀`, and is the only small solution in `N`. -/
theorem exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker
    {N : Submodule ℝ (A.sobolevSpace (s + 1))}
    (hN : N.IsTopCompl (sobolevGaugeDirection A B C hs p₀.2).ker) :
    ∃ f : B.sobolevSpace s × C.sobolevSpace s → N, f p₀ = 0 ∧ ContDiffAt ℝ ω f p₀ ∧
      (∀ᶠ p in 𝓝 p₀, sobolevGaugeAdjoint A B C hs p₀.2
        (sobolevGaugeTransform A B C hs (f p).val p - p₀) = 0) ∧
      ∀ᶠ q : N × (B.sobolevSpace s × C.sobolevSpace s) in 𝓝 (0, p₀),
        sobolevGaugeAdjoint A B C hs p₀.2
          (sobolevGaugeTransform A B C hs q.1.val q.2 - p₀) = 0 → q.1 = f q.2 :=
  ContDiffOn.exists_contDiffAt_sub_mem_slice
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀)
    (sobolevGaugeTransform_zero A B C hs p₀)
    (.of_forall fun q ↦ sobolevGaugeTransform_neg_sobolevGaugeTransform A B C hs q.1 q.2) hN
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

/-- **Moving configurations into the slice at an irreducible configuration.** Let `M` be connected,
`n < 2 s`, and `p₀ = (a₀, ψ₀)` a configuration of class `H^s` with `ψ₀ ≠ 0`. Every configuration `p`
close to `p₀` is moved into the slice at `p₀` by some `e^{i f(p)}`, `f(p) ∈ H^(s + 1)`:
`d₀* (e^{i f(p)} · p - p₀) = 0`. Here `f(p)` depends analytically on `p` at `p₀`, vanishes at `p₀`,
and is the only small solution. -/
theorem exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker_of_ne_zero (hp₀ : p₀.2 ≠ 0) :
    ∃ f : B.sobolevSpace s × C.sobolevSpace s → A.sobolevSpace (s + 1),
      f p₀ = 0 ∧ ContDiffAt ℝ ω f p₀ ∧
      (∀ᶠ p in 𝓝 p₀, sobolevGaugeAdjoint A B C hs p₀.2
        (sobolevGaugeTransform A B C hs (f p) p - p₀) = 0) ∧
      ∀ᶠ q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) in 𝓝 (0, p₀),
        sobolevGaugeAdjoint A B C hs p₀.2
          (sobolevGaugeTransform A B C hs q.1 q.2 - p₀) = 0 → q.1 = f q.2 :=
  ContDiffOn.exists_contDiffAt_sub_mem_slice_of_injective
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀)
    (sobolevGaugeTransform_zero A B C hs p₀)
    (.of_forall fun q ↦ sobolevGaugeTransform_neg_sobolevGaugeTransform A B C hs q.1 q.2)
    (sobolevGaugeDirection_injective hs hp₀)
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

end TauCeti.SeibergWitten

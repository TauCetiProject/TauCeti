/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AffineExponential
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.Sobolev
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Series
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Differential
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.PointwiseLimit

/-!
# The gauge action on Seiberg–Witten configurations of Sobolev class

Let `M` be a compact manifold modelled on `ℝⁿ`, without boundary, and `W → M` a complex vector
bundle with a fibre metric, for instance the half-spinor bundle `W⁺` of a `Spinᶜ` structure on a
four-manifold. As in `TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.Sobolev`, an imaginary
one-form `i a` is indexed by the real form `a`. The gauge transformation `e^{i f}` acts on
configurations by

`e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)`.

For `n < 2 s` it is defined here for `f ∈ H^(s + 1)` and `(a, ψ) ∈ H^s(T*M) × H^s(W)`. The factor
`e^{i f}` is the exponential of the bounded operator `χ ↦ f · i χ` of `H^s(W)`; on smooth data it is
the fibrewise multiplication by `e^{i f(x)}`. This is an action of the additive group `H^(s + 1)`,
analytic in `f` and the configuration together, and its derivative at `f = 0` is the infinitesimal
action `d₀ f = (-2 df, f · i ψ)`. If `e^{i f}` maps a configuration with smooth one-form to another
one, then `2 df` is the difference of the two one-forms, so `f` is smooth by elliptic regularity.

Local slices for this action are constructed in
`TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.NonlinearSlice`.

## Main definitions

* `TauCeti.SeibergWitten.sobolevPhaseGenerator`: the operators `χ ↦ f · i χ`.
* `TauCeti.SeibergWitten.sobolevGaugeTransform`: the gauge transformation `e^{i f}`.

## Main results

* `TauCeti.SeibergWitten.sobolevGaugeTransform_ofContMDiffSection`: the value on smooth data.
* `TauCeti.SeibergWitten.sobolevGaugeTransform_add`: the group law.
* `TauCeti.SeibergWitten.contDiff_sobolevGaugeTransform`,
  `TauCeti.SeibergWitten.hasFDerivAt_sobolevGaugeTransform_zero`: joint analyticity, and the
  derivative at `f = 0`.
* `TauCeti.SeibergWitten.exists_smoothToSobolev_eq_of_sobolevGaugeTransform_eq`: a gauge
  transformation between configurations with smooth one-forms is smooth.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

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
  simp only [sobolevPhaseGenerator_apply, sobolevComplexStructureL_sobolevSMulL,
    sobolevSMulL_sobolevSMulL]
  rw [sobolevSMulL_comm]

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

/-- The defining formula, with `f ↦ (χ ↦ f · i χ)` composed with the inclusion `H^(s + 1) → H^s`:
the form to which the lemmas of the section `Abstract` apply. -/
private theorem sobolevGaugeTransform_eq_comp (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeTransform A B C hs f p =
      (p.1 - (2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M)
          ℝ).sobolevCovariantDerivativeCLM A B le_rfl f,
        ((sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le) f).affineExp 0 p.2) := by
  rw [sobolevGaugeTransform_apply, ContinuousLinearMap.comp_apply]

/-- The gauge transformation of `f = 0` is the identity. -/
@[simp]
theorem sobolevGaugeTransform_zero (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (p : B.sobolevSpace s × C.sobolevSpace s) : sobolevGaugeTransform A B C hs 0 p = p := by
  rw [sobolevGaugeTransform_eq_comp]
  exact sub_affineExp_zero _ (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le) p

/-- **The group law** `e^{i (f + g)} = e^{i f} e^{i g}`. -/
theorem sobolevGaugeTransform_add (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f g : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeTransform A B C hs (f + g) p =
      sobolevGaugeTransform A B C hs f (sobolevGaugeTransform A B C hs g p) := by
  simp only [sobolevGaugeTransform_eq_comp]
  refine sub_affineExp_add _ (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le)
    (fun f g z ↦ ?_) f g p
  simp only [ContinuousLinearMap.comp_apply]
  exact sobolevPhaseGenerator_comm A C hs _ _ z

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
  have hJx (x : M) (τ : Cₛ^∞⟮I₀; F, W⟯) : J τ x = ((u x : ℝ) * Complex.I) • τ x := by
    rw [← Complex.real_smul, smul_assoc]
    simp [J]
  have h := ContinuousLinearMap.hasSum_affineExp_sub_self
    (sobolevPhaseGenerator A C hs (A.ofContMDiffSection s u)) 0 (C.ofContMDiffSection s σ)
  have hit (n : ℕ) : (sobolevPhaseGenerator A C hs (A.ofContMDiffSection s u))^[n]
      (C.ofContMDiffSection s (J σ)) = C.ofContMDiffSection s (J^[n] (J σ)) :=
    ((Function.Semiconj.iterate_right (f := C.ofContMDiffSection s)
      (fun τ ↦ (hJ τ).symm) n).eq _).symm
  have hitx (x : M) (n : ℕ) : J^[n] (J σ) x = ((u x : ℝ) * Complex.I) ^ (n + 1) • σ x := by
    induction n with
    | zero => rw [Function.iterate_zero_apply, hJx, zero_add, pow_one]
    | succ n ih => rw [Function.iterate_succ_apply', hJx, ih, ← mul_smul, ← pow_succ']
  simp only [zero_add, hJ, hit, ← map_smul] at h
  have h' := C.eq_ofContMDiffSection_of_hasSum (nonneg_of_finrank_lt_two_mul hs) (ζ := ζ - σ) h
    fun x ↦ by
      simpa only [ContMDiffSection.coe_smul, ContMDiffSection.coe_sub, Pi.smul_apply, Pi.sub_apply,
        hitx, hζ] using Complex.hasSum_exp_smul_sub_self ((u x : ℝ) * Complex.I) (σ x)
  rw [map_sub] at h'
  exact sub_left_injective h'

/-- **Joint analyticity.** The configuration `e^{i f} · p` is an analytic function of
`f ∈ H^(s + 1)` and `p ∈ H^s(T*M) × H^s(W)`. -/
theorem contDiff_sobolevGaugeTransform (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {k : ℕ∞ω} :
    ContDiff ℝ k fun p : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs p.1 p.2 := by
  simp only [sobolevGaugeTransform_eq_comp]
  exact contDiff_sub_affineExp _ (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le)

/-- **The infinitesimal action.** The derivative of `(f, p) ↦ e^{i f} · p` at `(0, p₀)`,
`p₀ = (a₀, ψ₀)`, is `(f, p) ↦ d₀ f + p`, where `d₀ f = (-2 df, f · i ψ₀)`. -/
theorem hasFDerivAt_sobolevGaugeTransform_zero (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (p₀ : B.sobolevSpace s × C.sobolevSpace s) :
    HasFDerivAt (fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
        sobolevGaugeTransform A B C hs q.1 q.2)
      ((sobolevGaugeDirection A B C hs p₀.2).coprod (.id ℝ _)) (0, p₀) := by
  simp only [sobolevGaugeTransform_eq_comp]
  exact hasFDerivAt_sub_affineExp _
    (sobolevPhaseGenerator A C hs ∘L A.inclusion (lt_add_one s).le) fun f ↦ by
      rw [sobolevGaugeDirection_apply, ContinuousLinearMap.comp_apply, sobolevPhaseGenerator_apply]

/-! ### Regularity -/

/-- **Regularity of gauge transformations.** If `e^{i f} · p = p₀` for `f ∈ H^(s + 1)`, and the
one-forms of `p` and `p₀` are smooth, then `f` is smooth. The spinors need not be smooth. -/
theorem exists_smoothToSobolev_eq_of_sobolevGaugeTransform_eq
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {f : A.sobolevSpace (s + 1)}
    {p p₀ : B.sobolevSpace s × C.sobolevSpace s} (h : sobolevGaugeTransform A B C hs f p = p₀)
    (hp : p.1 ∈ Set.range (B.ofContMDiffSection s))
    (hp₀ : p₀.1 ∈ Set.range (B.ofContMDiffSection s)) :
    ∃ g : C^∞⟮I₀, M; ℝ⟯, smoothToSobolev A (s + 1) g = f := by
  obtain ⟨η, hη⟩ := hp
  obtain ⟨η₀, hη₀⟩ := hp₀
  refine exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq A B le_rfl
    (η := (2⁻¹ : ℝ) • (η - η₀)) ?_
  rw [map_smul, map_sub, hη, hη₀, ← h, sobolevGaugeTransform_apply, sub_sub_cancel,
    inv_smul_smul₀ two_ne_zero]

end TauCeti.SeibergWitten

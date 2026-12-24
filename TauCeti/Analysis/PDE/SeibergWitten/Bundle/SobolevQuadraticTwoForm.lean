/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothVectorBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
import TauCeti.Analysis.Calculus.Bilinear

/-!
# The Seiberg–Witten quadratic map on Sobolev spaces

Let `X` be a compact manifold with a smooth `Spinᶜ` structure `s` of rank four, with positive
half-spinor bundle `W⁺` and self-dual two-form bundle `Λ⁺`. Fibrewise, the quadratic map
`q : W⁺ → Λ⁺` (`TauCeti.SpinCStructure.quadraticTwoFormSelfDual`) has the symmetric real-bilinear
polarization `q'` (`TauCeti.SpinCStructure.quadraticTwoFormSelfDualPolar`), a smooth section of
`Hom(W⁺, Hom(W⁺, Λ⁺))`. For a real order `r` with `dim X < 2 r`, the `H^r` sections form an algebra
(`TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL`), and so `q'` induces a continuous
real-bilinear map `H^r(W⁺) × H^r(W⁺) → H^r(Λ⁺)`
(`TauCeti.SpinCStructure.sobolevQuadraticTwoFormPolarL`) and `q` a map `H^r(W⁺) → H^r(Λ⁺)`
(`TauCeti.SpinCStructure.sobolevQuadraticTwoForm`), quadratic over `ℝ`, with

`‖q'(ψ, φ)‖_{H^r} ≤ C ‖ψ‖_{H^r} ‖φ‖_{H^r}`, `‖q(ψ)‖_{H^r} ≤ C ‖ψ‖²_{H^r}`.

On a four-manifold this covers every integer `r ≥ 3`, and every
real `r > 2`. The map `q` is smooth, with derivative `φ ↦ q'(ψ, φ)` at `ψ`.

Elements of `H^r` are distributional sections, and for `r ≥ 0` they are given by locally integrable
sections (`TauCeti.SquareChartPartition.exists_ofSection_eq_toDistribution`). The maps are
characterized by their values on these: if `ψ` and `φ` are given by the sections `u` and `v`, then
`q'(ψ, φ)` is given by `x ↦ q'(u x, v x)` and `q(ψ)` by `x ↦ q(u x)`. In particular `q` is unchanged
when the spinor is multiplied by a function with values in the unit circle.

As in `TauCeti.SpinCStructure.quadraticTwoFormSelfDual`, a real self-dual form `α` stands for the
imaginary form `i α` of the Seiberg–Witten equations.

## Main definitions

* `TauCeti.SpinCStructure.sobolevQuadraticTwoFormPolarL`: the polarization `q'` on `H^r`.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoForm`: the quadratic map `q` on `H^r`.

## Main results

* `TauCeti.SpinCStructure.toDistribution_sobolevQuadraticTwoFormPolarL`,
  `TauCeti.SpinCStructure.toDistribution_sobolevQuadraticTwoForm`: the maps are pointwise `q'` and
  `q`.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoForm_add`: `q'` is the polarization of `q`.
* `TauCeti.SpinCStructure.exists_norm_sobolevQuadraticTwoFormPolarL_le`,
  `TauCeti.SpinCStructure.exists_norm_sobolevQuadraticTwoForm_le`: the bounds.
* `TauCeti.SpinCStructure.hasStrictFDerivAt_sobolevQuadraticTwoForm`,
  `TauCeti.SpinCStructure.contDiff_sobolevQuadraticTwoForm`: the derivative and smoothness.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoForm_eq_of_smul`: invariance under multiplication by
  functions with values in the unit circle.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §§4.1, 4.3.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

universe w

namespace TauCeti.SpinCStructure

open BundleDistribution SquareChartPartition TwoFormModel Orientation.HalfSpinModel

local notation "SpinC" => spinCGroup (realCliffordForm 4 0)
  (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-! ### The quadratic map of a symmetric bilinear map

Statements for arbitrary normed spaces, applied below to `q'` on the Sobolev spaces, for which
elaboration of the same computations is slow. -/

section Abstract

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] (B : Y →L[ℝ] Y →L[ℝ] Z)

private theorem inv_two_smul_apply_add (hB : ∀ y z, B y z = B z y) (y z : Y) :
    (2⁻¹ : ℝ) • B (y + z) (y + z) = (2⁻¹ : ℝ) • B y y + (2⁻¹ : ℝ) • B z z + B y z := by
  simp only [map_add, add_apply, hB z y]
  module

private theorem inv_two_smul_apply_smul (c : ℝ) (y : Y) :
    (2⁻¹ : ℝ) • B (c • y) (c • y) = c ^ 2 • (2⁻¹ : ℝ) • B y y := by
  simp only [map_smul, smul_apply]
  module

private theorem exists_norm_inv_two_smul_apply_le :
    ∃ C, 0 < C ∧ ∀ y, ‖(2⁻¹ : ℝ) • B y y‖ ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := B.isBoundedBilinearMap.bound
  refine ⟨2⁻¹ * C, by positivity, fun y ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith [h y y]

private theorem hasStrictFDerivAt_inv_two_smul_apply (hB : ∀ y z, B y z = B z y) (y : Y) :
    HasStrictFDerivAt (fun z ↦ (2⁻¹ : ℝ) • B z z) (B y) y := by
  refine ((B.hasStrictFDerivAt_apply_self y).const_smul (2⁻¹ : ℝ)).congr_fderiv ?_
  ext z
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, hB z y]
  module

end Abstract

attribute [local instance] contMDiffVectorBundle_halfSpinorBundle
  contMDiffVectorBundle_selfDualTwoFormBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {EX : Type*} [NormedAddCommGroup EX] [InnerProductSpace ℝ EX] [FiniteDimensional ℝ EX]
  [MeasurableSpace EX] [BorelSpace EX]
  {X : Type*} [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X] [T2Space X]
  [CompactSpace X]
  {F : Type*} {E : X → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, EX) IC]

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']
  (P : SquareChartPartition κ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P' : SquareChartPartition κ' 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r : ℝ} (hr : finrank ℝ EX < 2 * r)

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => selfDual o hQ b

/-- **The polarization of the Seiberg–Witten quadratic map on Sobolev spaces.** On a compact
manifold `X` and for `dim X < 2 r`, the continuous real-bilinear map
`q' : H^r(W⁺) × H^r(W⁺) → H^r(Λ⁺)` induced by the fibrewise polarization
`TauCeti.SpinCStructure.quadraticTwoFormSelfDualPolar`, for square chart partitions `P` and `P'` of
the dual-density bundles defining the Sobolev spaces. -/
def sobolevQuadraticTwoFormPolarL :
    P.sobolevSpace r →L[ℝ] P.sobolevSpace r →L[ℝ] P'.sobolevSpace r :=
  P.sobolevBilinOfFinrankLtTwoMulL P P'
    (AssociatedBundle.bilinearSection ∞ 𝓘(ℝ, EX) s.P (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
      quadraticTwoFormSelfDualPolarL_smul_smul) hr

/-- **The Seiberg–Witten quadratic map on Sobolev spaces** `q : H^r(W⁺) → H^r(Λ⁺)`,
`q(ψ) = q'(ψ, ψ) / 2`, on a compact manifold `X` with `dim X < 2 r`. It is pointwise the quadratic
map `TauCeti.SpinCStructure.quadraticTwoFormSelfDual`
(`TauCeti.SpinCStructure.toDistribution_sobolevQuadraticTwoForm`). -/
def sobolevQuadraticTwoForm (ψ : P.sobolevSpace r) : P'.sobolevSpace r :=
  (2⁻¹ : ℝ) • s.sobolevQuadraticTwoFormPolarL P P' hr ψ ψ

variable {s P}

/-- If `ψ` and `φ` are given by locally integrable sections `u` and `v` of `W⁺`, then `q'(ψ, φ)` is
given by the section `x ↦ q'(u x, v x)` of `Λ⁺`. -/
theorem toDistribution_sobolevQuadraticTwoFormPolarL {ψ φ : P.sobolevSpace r}
    {u v : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (hu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ u) (hv : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ v)
    (hψ : P.toDistribution r ψ = ofSection 𝓘(ℝ, EX) S⁺ u)
    (hφ : P.toDistribution r φ = ofSection 𝓘(ℝ, EX) S⁺ v) :
    P'.toDistribution r (s.sobolevQuadraticTwoFormPolarL P P' hr ψ φ) =
      ofSection 𝓘(ℝ, EX) Λ⁺ fun x ↦ s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (u x) (v x) :=
  (P.toDistribution_sobolevBilinOfFinrankLtTwoMulL P P' _ hr hu hv hψ hφ).trans <|
    congrArg _ <| funext fun x ↦ DFunLike.congr_fun (DFunLike.congr_fun
      (s.bilinearSection_quadraticTwoFormSelfDualPolarL_apply x) (u x)) (v x)

/-- If `ψ` is given by a locally integrable section `u` of `W⁺`, then `q(ψ)` is given by the section
`x ↦ q(u x)` of `Λ⁺`. -/
theorem toDistribution_sobolevQuadraticTwoForm {ψ : P.sobolevSpace r}
    {u : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x} (hu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ u)
    (hψ : P.toDistribution r ψ = ofSection 𝓘(ℝ, EX) S⁺ u) :
    P'.toDistribution r (s.sobolevQuadraticTwoForm P P' hr ψ) =
      ofSection 𝓘(ℝ, EX) Λ⁺ fun x ↦ s.quadraticTwoFormSelfDual o hQ b ρ hρ (u x) :=
  ((P'.toDistribution r).map_smul _ _).trans <|
    (congrArg _ (toDistribution_sobolevQuadraticTwoFormPolarL P' hr hu hu hψ hψ)).trans <|
      (ofSection_smul _ _).symm.trans <| congrArg _ <| funext fun x ↦
        (congrArg _ (s.quadraticTwoFormSelfDualPolar_self (u x))).trans
          (inv_smul_smul₀ two_ne_zero _)

/-- The polarization `q'` on `H^r` is symmetric. -/
theorem sobolevQuadraticTwoFormPolarL_comm (ψ φ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoFormPolarL P P' hr ψ φ = s.sobolevQuadraticTwoFormPolarL P P' hr φ ψ :=
  P.sobolevBilinOfFinrankLtTwoMulL_comm P' (fun x v w ↦ by
    simpa only [bilinearSection_quadraticTwoFormSelfDualPolarL_apply] using
      s.quadraticTwoFormSelfDualPolar_comm v w) hr ψ φ

/-- On the diagonal, `q'(ψ, ψ) = 2 q(ψ)`. -/
@[simp]
theorem sobolevQuadraticTwoFormPolarL_self (ψ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoFormPolarL P P' hr ψ ψ =
      (2 : ℝ) • s.sobolevQuadraticTwoForm P P' hr ψ :=
  (smul_inv_smul₀ two_ne_zero _).symm

/-- **Real polarization**: `q(ψ + φ) = q(ψ) + q(φ) + q'(ψ, φ)` on `H^r`. -/
theorem sobolevQuadraticTwoForm_add (ψ φ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoForm P P' hr (ψ + φ) = s.sobolevQuadraticTwoForm P P' hr ψ +
      s.sobolevQuadraticTwoForm P P' hr φ + s.sobolevQuadraticTwoFormPolarL P P' hr ψ φ :=
  inv_two_smul_apply_add _ (sobolevQuadraticTwoFormPolarL_comm (s := s) (P := P) P' hr) ψ φ

/-- The map `q` is homogeneous of degree two over the reals: `q(c ψ) = c² q(ψ)`. -/
theorem sobolevQuadraticTwoForm_smul (c : ℝ) (ψ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoForm P P' hr (c • ψ) = c ^ 2 • s.sobolevQuadraticTwoForm P P' hr ψ :=
  inv_two_smul_apply_smul _ c ψ

/-- **The bilinear bound** `‖q'(ψ, φ)‖_{H^r} ≤ C ‖ψ‖_{H^r} ‖φ‖_{H^r}`, for a constant `C`. -/
theorem exists_norm_sobolevQuadraticTwoFormPolarL_le :
    ∃ C, 0 < C ∧ ∀ ψ φ : P.sobolevSpace r,
      ‖s.sobolevQuadraticTwoFormPolarL P P' hr ψ φ‖ ≤ C * ‖ψ‖ * ‖φ‖ :=
  P.exists_norm_sobolevBilinOfFinrankLtTwoMulL_le P P' _ hr

/-- **The quadratic bound** `‖q(ψ)‖_{H^r} ≤ C ‖ψ‖²_{H^r}`, for a constant `C`. -/
theorem exists_norm_sobolevQuadraticTwoForm_le :
    ∃ C, 0 < C ∧ ∀ ψ : P.sobolevSpace r,
      ‖s.sobolevQuadraticTwoForm P P' hr ψ‖ ≤ C * ‖ψ‖ ^ 2 :=
  exists_norm_inv_two_smul_apply_le _

/-- **The derivative of `q` on `H^r`** at `ψ` is `φ ↦ q'(ψ, φ)`, in the strict sense. -/
theorem hasStrictFDerivAt_sobolevQuadraticTwoForm (ψ : P.sobolevSpace r) :
    HasStrictFDerivAt (s.sobolevQuadraticTwoForm P P' hr)
      (s.sobolevQuadraticTwoFormPolarL P P' hr ψ) ψ :=
  hasStrictFDerivAt_inv_two_smul_apply _
    (sobolevQuadraticTwoFormPolarL_comm (s := s) (P := P) P' hr) ψ

/-- **The map `q` is smooth on `H^r`.** -/
theorem contDiff_sobolevQuadraticTwoForm {n : ℕ∞ω} :
    ContDiff ℝ n (s.sobolevQuadraticTwoForm P P' hr) :=
  (ContinuousLinearMap.contDiff_apply_self _).const_smul (2⁻¹ : ℝ)

/-- **Invariance under circle-valued functions**: if `ψ` is given by a locally integrable section
`u` of `W⁺` and `φ` by `x ↦ g x • u x`, for a function `g` with `|g| = 1`, then `q(φ) = q(ψ)`. -/
theorem sobolevQuadraticTwoForm_eq_of_smul {ψ φ : P.sobolevSpace r}
    {u : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x} {g : X → ℂ} (hg : ∀ x, ‖g x‖ = 1)
    (hu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ u)
    (hgu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ fun x ↦ g x • u x)
    (hψ : P.toDistribution r ψ = ofSection 𝓘(ℝ, EX) S⁺ u)
    (hφ : P.toDistribution r φ = ofSection 𝓘(ℝ, EX) S⁺ fun x ↦ g x • u x) :
    s.sobolevQuadraticTwoForm P P' hr φ = s.sobolevQuadraticTwoForm P P' hr ψ :=
  P'.toDistribution_injective r <|
    (toDistribution_sobolevQuadraticTwoForm P' hr hgu hφ).trans <|
      (congrArg _ <| funext fun x ↦ s.quadraticTwoFormSelfDual_smul_of_norm_eq_one (hg x) _).trans
        (toDistribution_sobolevQuadraticTwoForm P' hr hu hψ).symm

end TauCeti.SpinCStructure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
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
(`TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDualPolarL`) and `q` a map
`H^r(W⁺) → H^r(Λ⁺)` (`TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDual`), quadratic over
`ℝ`, with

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

* `TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDualPolarL`: the polarization `q'` on `H^r`.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDual`: the quadratic map `q` on `H^r`.

## Main results

* `TauCeti.SpinCStructure.toDistribution_sobolevQuadraticTwoFormSelfDualPolarL`,
  `TauCeti.SpinCStructure.toDistribution_sobolevQuadraticTwoFormSelfDual`: the maps are pointwise
  `q'` and `q`.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDualPolarL_ofContMDiffSection`,
  `TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDual_ofContMDiffSection`: on smooth spinors the
  maps on Sobolev spaces are `q'` and `q`.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDual_add`: `q'` is the polarization of `q`.
* `TauCeti.SpinCStructure.exists_norm_sobolevQuadraticTwoFormSelfDualPolarL_le`,
  `TauCeti.SpinCStructure.exists_norm_sobolevQuadraticTwoFormSelfDual_le`: the bounds.
* `TauCeti.SpinCStructure.hasStrictFDerivAt_sobolevQuadraticTwoFormSelfDual`,
  `TauCeti.SpinCStructure.hasFDerivAt_sobolevQuadraticTwoFormSelfDual`,
  `TauCeti.SpinCStructure.fderiv_sobolevQuadraticTwoFormSelfDual`,
  `TauCeti.SpinCStructure.contDiff_sobolevQuadraticTwoFormSelfDual`: the derivative and smoothness.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDual_eq_of_smul_of_norm_eq_one`: invariance
  under multiplication by functions with values in the unit circle.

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
def sobolevQuadraticTwoFormSelfDualPolarL :
    P.sobolevSpace r →L[ℝ] P.sobolevSpace r →L[ℝ] P'.sobolevSpace r :=
  P.sobolevBilinOfFinrankLtTwoMulL P P'
    (AssociatedBundle.bilinearSection ∞ 𝓘(ℝ, EX) s.P (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
      quadraticTwoFormSelfDualPolarL_smul_smul) hr

/-- **The Seiberg–Witten quadratic map on Sobolev spaces** `q : H^r(W⁺) → H^r(Λ⁺)`,
`q(ψ) = q'(ψ, ψ) / 2`, on a compact manifold `X` with `dim X < 2 r`. It is pointwise the quadratic
map `TauCeti.SpinCStructure.quadraticTwoFormSelfDual`
(`TauCeti.SpinCStructure.toDistribution_sobolevQuadraticTwoFormSelfDual`). -/
def sobolevQuadraticTwoFormSelfDual (ψ : P.sobolevSpace r) : P'.sobolevSpace r :=
  (2⁻¹ : ℝ) • s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ ψ

/-- The defining formula `q(ψ) = q'(ψ, ψ) / 2`. It is not a `simp` lemma, since
`TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDualPolarL_self` rewrites the other way. -/
theorem sobolevQuadraticTwoFormSelfDual_def (ψ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoFormSelfDual P P' hr ψ =
      (2⁻¹ : ℝ) • s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ ψ :=
  (rfl)

variable {s P}

/-- If `ψ` and `φ` are given by locally integrable sections `u` and `v` of `W⁺`, then `q'(ψ, φ)` is
given by the section `x ↦ q'(u x, v x)` of `Λ⁺`. -/
theorem toDistribution_sobolevQuadraticTwoFormSelfDualPolarL {ψ φ : P.sobolevSpace r}
    {u v : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (hu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ u) (hv : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ v)
    (hψ : P.toDistribution r ψ = ofSection 𝓘(ℝ, EX) S⁺ u)
    (hφ : P.toDistribution r φ = ofSection 𝓘(ℝ, EX) S⁺ v) :
    P'.toDistribution r (s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ φ) =
      ofSection 𝓘(ℝ, EX) Λ⁺ fun x ↦ s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (u x) (v x) :=
  (P.toDistribution_sobolevBilinOfFinrankLtTwoMulL P P' _ hr hu hv hψ hφ).trans <|
    congrArg _ <| funext fun x ↦ DFunLike.congr_fun (DFunLike.congr_fun
      (s.bilinearSection_quadraticTwoFormSelfDualPolarL_apply x) (u x)) (v x)

/-- On smooth sections `ψ` and `φ` of `W⁺`, `q'(ψ, φ)` is the smooth section `x ↦ q'(ψ x, φ x)` of
`Λ⁺`, obtained by applying the smooth section `q'` of `Hom(W⁺, Hom(W⁺, Λ⁺))` to `ψ` and `φ`. -/
@[simp]
theorem sobolevQuadraticTwoFormSelfDualPolarL_ofContMDiffSection
    (ψ φ : Cₛ^∞⟮𝓘(ℝ, EX); S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯) :
    s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr (P.ofContMDiffSection r ψ)
        (P.ofContMDiffSection r φ) =
      P'.ofContMDiffSection r (((AssociatedBundle.bilinearSection ∞ 𝓘(ℝ, EX) s.P
        (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
          quadraticTwoFormSelfDualPolarL_smul_smul).clmApply ψ).clmApply φ) :=
  P.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection P P' _ hr ψ φ

/-- If `ψ` is given by a locally integrable section `u` of `W⁺`, then `q(ψ)` is given by the section
`x ↦ q(u x)` of `Λ⁺`. -/
theorem toDistribution_sobolevQuadraticTwoFormSelfDual {ψ : P.sobolevSpace r}
    {u : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x} (hu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ u)
    (hψ : P.toDistribution r ψ = ofSection 𝓘(ℝ, EX) S⁺ u) :
    P'.toDistribution r (s.sobolevQuadraticTwoFormSelfDual P P' hr ψ) =
      ofSection 𝓘(ℝ, EX) Λ⁺ fun x ↦ s.quadraticTwoFormSelfDual o hQ b ρ hρ (u x) :=
  ((P'.toDistribution r).map_smul _ _).trans <|
    (congrArg _ (toDistribution_sobolevQuadraticTwoFormSelfDualPolarL P' hr hu hu hψ hψ)).trans <|
      (ofSection_smul _ _).symm.trans <| congrArg _ <| funext fun x ↦
        (congrArg _ (s.quadraticTwoFormSelfDualPolar_self (u x))).trans
          (inv_smul_smul₀ two_ne_zero _)

/-- On a smooth section `ψ` of `W⁺`, `q(ψ)` is the smooth section `x ↦ q(ψ x)` of `Λ⁺`. -/
@[simp]
theorem sobolevQuadraticTwoFormSelfDual_ofContMDiffSection
    (ψ : Cₛ^∞⟮𝓘(ℝ, EX); S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯) :
    s.sobolevQuadraticTwoFormSelfDual P P' hr (P.ofContMDiffSection r ψ) =
      P'.ofContMDiffSection r ⟨fun x ↦ s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ x),
        ψ.contMDiff.quadraticTwoFormSelfDual⟩ := by
  apply P'.toDistribution_injective r
  rw [P'.toDistribution_ofContMDiffSection, toDistribution_sobolevQuadraticTwoFormSelfDual P' hr
    (ψ.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, EX))
    (P.toDistribution_ofContMDiffSection r ψ)]
  rfl

/-- The polarization `q'` on `H^r` is symmetric. -/
theorem sobolevQuadraticTwoFormSelfDualPolarL_comm (ψ φ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ φ =
      s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr φ ψ :=
  P.sobolevBilinOfFinrankLtTwoMulL_comm P' (fun x v w ↦ by
    simpa only [bilinearSection_quadraticTwoFormSelfDualPolarL_apply] using
      s.quadraticTwoFormSelfDualPolar_comm v w) hr ψ φ

/-- On the diagonal, `q'(ψ, ψ) = 2 q(ψ)`. -/
@[simp]
theorem sobolevQuadraticTwoFormSelfDualPolarL_self (ψ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ ψ =
      (2 : ℝ) • s.sobolevQuadraticTwoFormSelfDual P P' hr ψ :=
  (smul_inv_smul₀ two_ne_zero _).symm

/-- Lowering the order commutes with the quadratic map `q`. -/
theorem inclusion_sobolevQuadraticTwoFormSelfDual {r' : ℝ} (hr' : finrank ℝ EX < 2 * r')
    (h : r' ≤ r) (ψ : P.sobolevSpace r) :
    P'.inclusion h (s.sobolevQuadraticTwoFormSelfDual P P' hr ψ) =
      s.sobolevQuadraticTwoFormSelfDual P P' hr' (P.inclusion h ψ) := by
  rw [sobolevQuadraticTwoFormSelfDual_def, sobolevQuadraticTwoFormSelfDual_def, map_smul]
  exact congrArg _ (P.inclusion_sobolevBilinOfFinrankLtTwoMulL P P' _ hr' hr h ψ ψ)

/-- **Real polarization**: `q(ψ + φ) = q(ψ) + q(φ) + q'(ψ, φ)` on `H^r`. -/
theorem sobolevQuadraticTwoFormSelfDual_add (ψ φ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoFormSelfDual P P' hr (ψ + φ) =
      s.sobolevQuadraticTwoFormSelfDual P P' hr ψ + s.sobolevQuadraticTwoFormSelfDual P P' hr φ +
        s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ φ :=
  ContinuousLinearMap.inv_two_smul_apply_self_add_of_symm _
    (sobolevQuadraticTwoFormSelfDualPolarL_comm (s := s) (P := P) P' hr) ψ φ

/-- The map `q` is homogeneous of degree two over the reals: `q(c ψ) = c² q(ψ)`. -/
theorem sobolevQuadraticTwoFormSelfDual_smul (c : ℝ) (ψ : P.sobolevSpace r) :
    s.sobolevQuadraticTwoFormSelfDual P P' hr (c • ψ) =
      c ^ 2 • s.sobolevQuadraticTwoFormSelfDual P P' hr ψ :=
  ContinuousLinearMap.inv_two_smul_apply_self_smul _ c ψ

/-- **The bilinear bound** `‖q'(ψ, φ)‖_{H^r} ≤ C ‖ψ‖_{H^r} ‖φ‖_{H^r}`, for a constant `C`. -/
theorem exists_norm_sobolevQuadraticTwoFormSelfDualPolarL_le :
    ∃ C, 0 < C ∧ ∀ ψ φ : P.sobolevSpace r,
      ‖s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ φ‖ ≤ C * ‖ψ‖ * ‖φ‖ :=
  (s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr).isBoundedBilinearMap.bound

/-- **The quadratic bound** `‖q(ψ)‖_{H^r} ≤ C ‖ψ‖²_{H^r}`, for a constant `C`. -/
theorem exists_norm_sobolevQuadraticTwoFormSelfDual_le :
    ∃ C, 0 < C ∧ ∀ ψ : P.sobolevSpace r,
      ‖s.sobolevQuadraticTwoFormSelfDual P P' hr ψ‖ ≤ C * ‖ψ‖ ^ 2 :=
  ContinuousLinearMap.exists_norm_inv_two_smul_apply_self_le _

/-- **The derivative of `q` on `H^r`** at `ψ` is `φ ↦ q'(ψ, φ)`, in the strict sense. -/
theorem hasStrictFDerivAt_sobolevQuadraticTwoFormSelfDual (ψ : P.sobolevSpace r) :
    HasStrictFDerivAt (s.sobolevQuadraticTwoFormSelfDual P P' hr)
      (s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ) ψ :=
  ContinuousLinearMap.hasStrictFDerivAt_inv_two_smul_apply_self_of_symm _
    (sobolevQuadraticTwoFormSelfDualPolarL_comm (s := s) (P := P) P' hr) ψ

/-- **The derivative of `q` on `H^r`** at `ψ` is `φ ↦ q'(ψ, φ)`. -/
theorem hasFDerivAt_sobolevQuadraticTwoFormSelfDual (ψ : P.sobolevSpace r) :
    HasFDerivAt (s.sobolevQuadraticTwoFormSelfDual P P' hr)
      (s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ) ψ :=
  (hasStrictFDerivAt_sobolevQuadraticTwoFormSelfDual P' hr ψ).hasFDerivAt

/-- The Fréchet derivative of `q` on `H^r` at `ψ` is `φ ↦ q'(ψ, φ)`. -/
@[simp]
theorem fderiv_sobolevQuadraticTwoFormSelfDual (ψ : P.sobolevSpace r) :
    fderiv ℝ (s.sobolevQuadraticTwoFormSelfDual P P' hr) ψ =
      s.sobolevQuadraticTwoFormSelfDualPolarL P P' hr ψ :=
  (hasFDerivAt_sobolevQuadraticTwoFormSelfDual P' hr ψ).fderiv

/-- **The map `q` is smooth on `H^r`.** -/
theorem contDiff_sobolevQuadraticTwoFormSelfDual {n : ℕ∞ω} :
    ContDiff ℝ n (s.sobolevQuadraticTwoFormSelfDual P P' hr) :=
  (ContinuousLinearMap.contDiff_apply_self _).const_smul (2⁻¹ : ℝ)

/-- **Invariance under circle-valued functions**: if `ψ` is given by a locally integrable section
`u` of `W⁺` and `φ` by `x ↦ g x • u x`, for a function `g` with `|g| = 1`, then `q(φ) = q(ψ)`. -/
theorem sobolevQuadraticTwoFormSelfDual_eq_of_smul_of_norm_eq_one {ψ φ : P.sobolevSpace r}
    {u : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x} {g : X → ℂ} (hg : ∀ x, ‖g x‖ = 1)
    (hu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ u)
    (hgu : LocallyIntegrableSection 𝓘(ℝ, EX) S⁺ fun x ↦ g x • u x)
    (hψ : P.toDistribution r ψ = ofSection 𝓘(ℝ, EX) S⁺ u)
    (hφ : P.toDistribution r φ = ofSection 𝓘(ℝ, EX) S⁺ fun x ↦ g x • u x) :
    s.sobolevQuadraticTwoFormSelfDual P P' hr φ = s.sobolevQuadraticTwoFormSelfDual P P' hr ψ :=
  P'.toDistribution_injective r <|
    (toDistribution_sobolevQuadraticTwoFormSelfDual P' hr hgu hφ).trans <|
      (congrArg _ <| funext fun x ↦ s.quadraticTwoFormSelfDual_smul_of_norm_eq_one (hg x) _).trans
        (toDistribution_sobolevQuadraticTwoFormSelfDual P' hr hu hψ).symm

end TauCeti.SpinCStructure

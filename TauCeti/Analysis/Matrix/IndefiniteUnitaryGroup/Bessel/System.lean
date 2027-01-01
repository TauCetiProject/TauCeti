/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Algebra.Group.Units.UnitOrOne
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Cut.Pair
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.SchurBound
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.MeasureTheory.Integral.SieveSystem
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Integral.Kernel.Pairing
import TauCeti.RepresentationTheory.Irreducible

/-!
# Local bounds and Bessel systems

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` with `ϱ` hyperbolic planes,
`n = ϱ + 1`, `k = #κ` and `r = #(BesselIndex ϱ κ) = k + 2 ϱ + 1`.

The **orbital integral** of `W : G → ℂ^I` at `γ` is the tensor `∫ W(y) ⊗ W(γ⁻¹ y)^* dμ(y)`, with
coordinates `∫ W_i(y) conj(W_j(γ⁻¹ y)) dμ(y)` (`TauCeti.besselOrbitalIntegral`). Its
**normalisation** at a fixer `σ` of the hyperbolic basis and a sequence `p` of units is the tensor
at `γ = w_p σ`, for the Weyl element `w_p`, times an explicit constant
(`TauCeti.besselNormalizedOrbitalIntegral`).

**Local bounds** of `W♭` (`TauCeti.HasLocalBounds`) are forms `J i p q` that form a sieve system
(`TauCeti.SieveSystem`) over `ℂ` and whose top form is the inner product of the normalised orbital
integrals at `p` and `q` when `p_ϱ = q_ϱ = h(z, σ z)`.

A **Bessel system** with parameters `(b, f)` (`TauCeti.BesselSystem`) is a cut pair `(W, W♭)` of
continuous functions with values in `ℂ^I` of an irreducible type, such that `W` has the Schur bound
`(P, #I/deg)` for every `P ≥ b⁵`, `8 r ≤ b`, and `W♭` has local bounds with degree `deg`.

## Main definitions

* `TauCeti.besselOrbitalIntegral μ W γ`: the orbital integral.
* `TauCeti.besselOpenCellConstant`, `TauCeti.besselScaledVolumeRatio`: the constants `c_G` and `Θ`.
* `TauCeti.besselHeadWeight`, `TauCeti.besselHeadWeights`, `TauCeti.besselDampedPower`: the
  weights `w`, `Λ_i` and the function `ℓ_j(t) = t^j min(1, t)⁶`.
* `TauCeti.besselNormalizedOrbitalIntegral ϱ N μ W σ p`: the normalised orbital integral.
* `TauCeti.HasLocalBounds ϱ N μ b W deg J`, `TauCeti.BesselSystem ϱ N μ μq b f`.

## Main results

* `TauCeti.integrable_mul_conj_inv_mul`: the coordinate integrands of the orbital integral at `γ`
  are integrable if `W` and `W(γ⁻¹ ·)` are essentially bounded with product supported in a set of
  finite measure.
* `TauCeti.inner_besselOrbitalIntegral_eq_integral_prod`: the inner product of two orbital
  integrals as an integral over two copies of the group.
* `TauCeti.BesselSystem.ext`: Bessel systems with the same index set, functions, degree and type
  are equal.
* `TauCeti.BesselSystem.nonempty`, `TauCeti.BesselSystem.eight_le`: the index set is nonempty, and
  `8 ≤ b`.

## Implementation notes

The Haar measure `μ` of `G` and the quotient measure `μq` of `U \ G` are parameters, as in
`TauCeti.HasSchurBound` and `TauCeti.IsCutPair`. The type takes values in linear isometries of
`ℂ^I`; its irreducibility is Mathlib's `Representation.IsIrreducible` for the attached continuous
representation, as in the orthonormality theorems for Bessel functions such as
`TauCeti.IsBesselFunction.integral_rankOne_eq_smul_id`. In particular `ℂ^I` is nonzero, so `I` is
nonempty (`TauCeti.BesselSystem.nonempty`). `h(z, σ z)` is the corner entry of
`Matrix.frameGram`. A Bessel system asserts that forms `J` with `TauCeti.HasLocalBounds` exist and
does not contain them, since the local bounds do not determine `J`: the top form is prescribed only
where `p_ϱ = q_ϱ = h(z, σ z)`. An argument that uses the forms obtains them from
`TauCeti.BesselSystem.hasLocalBounds`. As in the source, `k - 1` is truncated, so the exponent
`(k-1)/2` of the normalisation is the intended one for `k ≥ 1`.

## References

* Adapted from `New.besselOrbitalIntegral`, `New.normalizedOrbitalIntegral`, `New.HasLocalBounds`,
  `New.Shape.openCellConst`, `New.Shape.scaledVolumeRatio` and `New.BesselSystem` in `grh-lean`
  (revision `72fead1`, `grh/src/New/Spanning/Bessel/Basic.lean`, Apache 2.0, Copyright 2026
  Anthropic PBC). There `W` and `W♭` are a family indexed by `New.FullOrCut`, here two fields, and
  the forms of the local bounds are a field, here only their existence.
-/

public section

open Matrix MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Nat

namespace TauCeti

/-! ### The orbital integral -/

section Orbital

variable {G I : Type*} [Group G] [MeasurableSpace G]

/-- The **orbital integral** `∫ W(y) ⊗ W(γ⁻¹ y)^* dμ(y)` of `W : G → ℂ^I` at `γ`, with coordinates
`∫ W_i(y) conj(W_j(γ⁻¹ y)) dμ(y)`. -/
noncomputable def besselOrbitalIntegral (μ : Measure G) (W : G → EuclideanSpace ℂ I) (γ : G) :
    EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun x ↦ ∫ y, W y x.1 * conj (W (γ⁻¹ * y) x.2) ∂μ

/-- The coordinates of the orbital integral. -/
@[simp]
theorem besselOrbitalIntegral_apply (μ : Measure G) (W : G → EuclideanSpace ℂ I) (γ : G)
    (x : I × I) :
    besselOrbitalIntegral μ W γ x = ∫ y, W y x.1 * conj (W (γ⁻¹ * y) x.2) ∂μ :=
  (rfl)

/-- The coordinate integrands of `TauCeti.besselOrbitalIntegral μ W γ` are integrable if `W` and
`y ↦ W (γ⁻¹ y)` are a.e. strongly measurable and essentially bounded, and one of them vanishes at
each point off a set `S` of finite measure. -/
theorem integrable_mul_conj_inv_mul {μ : Measure G} {W : G → EuclideanSpace ℂ I} {γ : G}
    [Fintype I] (hW : AEStronglyMeasurable W μ)
    (hW' : AEStronglyMeasurable (fun y ↦ W (γ⁻¹ * y)) μ)
    {C C' : ℝ} (hC : ∀ᵐ y ∂μ, ‖W y‖ ≤ C) (hC' : ∀ᵐ y ∂μ, ‖W (γ⁻¹ * y)‖ ≤ C')
    {S : Set G} (hS : μ S ≠ ⊤) (hsupp : ∀ y, W y ≠ 0 → W (γ⁻¹ * y) ≠ 0 → y ∈ S) (x : I × I) :
    Integrable (fun y ↦ W y x.1 * conj (W (γ⁻¹ * y) x.2)) μ := by
  have h_supp : Function.support (fun y ↦ W y x.1 * conj (W (γ⁻¹ * y) x.2)) ⊆ S := fun y hy ↦ by
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hy
    refine hsupp y (fun h ↦ h₁ ?_) fun h ↦ h₂ ?_ <;> simp [h]
  have h_meas : AEStronglyMeasurable (fun y ↦ W y x.1 * conj (W (γ⁻¹ * y) x.2)) μ :=
    ((PiLp.continuous_apply 2 _ x.1).comp_aestronglyMeasurable hW).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((PiLp.continuous_apply 2 _ x.2).comp_aestronglyMeasurable hW'))
  refine (integrableOn_iff_integrable_of_support_subset h_supp).1
    (Measure.integrableOn_of_bounded hS h_meas (M := C * C') (ae_restrict_of_ae ?_))
  filter_upwards [hC, hC'] with y hy hy'
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul ((PiLp.norm_apply_le _ _).trans hy) ((PiLp.norm_apply_le _ _).trans hy')
    (norm_nonneg _) ((norm_nonneg _).trans hy)

/-- **The inner product of two orbital integrals** at `γ` and `γ'`, whose coordinate integrands are
integrable, is the `μ × μ`-integral of `⟪W y, W y'⟫ conj ⟪W (γ⁻¹ y), W (γ'⁻¹ y')⟫`. -/
theorem inner_besselOrbitalIntegral_eq_integral_prod [Fintype I] {μ : Measure G} [SFinite μ]
    {W : G → EuclideanSpace ℂ I} {γ γ' : G}
    (h : ∀ x : I × I, Integrable (fun y ↦ W y x.1 * conj (W (γ⁻¹ * y) x.2)) μ)
    (h' : ∀ x : I × I, Integrable (fun y ↦ W y x.1 * conj (W (γ'⁻¹ * y) x.2)) μ) :
    ⟪besselOrbitalIntegral μ W γ, besselOrbitalIntegral μ W γ'⟫_ℂ =
      ∫ z, ⟪W z.1, W z.2⟫_ℂ * conj ⟪W (γ⁻¹ * z.1), W (γ'⁻¹ * z.2)⟫_ℂ ∂μ.prod μ := by
  let g (δ y : G) : EuclideanSpace ℂ (I × I) :=
    WithLp.toLp 2 fun x ↦ W y x.1 * conj (W (δ⁻¹ * y) x.2)
  have hg {δ : G} (hδ : ∀ x : I × I, Integrable (fun y ↦ W y x.1 * conj (W (δ⁻¹ * y) x.2)) μ) :
      besselOrbitalIntegral μ W δ = ∫ y, g δ y ∂μ := by
    ext x
    rw [besselOrbitalIntegral_apply, eval_integral_piLp hδ]
  rw [hg h, hg h', inner_integral_integral_eq_integral_prod (Integrable.of_eval_piLp h)
    (Integrable.of_eval_piLp h')]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [g, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, _root_.map_sum,
    map_mul, Complex.conj_conj]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring

end Orbital

/-! ### Constants and weights -/

/-- The constant `c_G = vol U(k)/vol U(r) · 2 π^k/(k-1)!` of the open cell, `r = k + 2 ϱ + 1`, with
the volumes `TauCeti.unitaryGroupVolume`. -/
noncomputable def besselOpenCellConstant (ϱ k : ℕ) : ℝ :=
  unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * (2 * (Real.pi ^ k / (k - 1)!))

/-- The defining formula of `TauCeti.besselOpenCellConstant`. -/
theorem besselOpenCellConstant_def (ϱ k : ℕ) : besselOpenCellConstant ϱ k =
    unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * (2 * (Real.pi ^ k / (k - 1)!)) :=
  (rfl)

/-- The constant `c_G` is positive. -/
theorem besselOpenCellConstant_pos (ϱ k : ℕ) : 0 < besselOpenCellConstant ϱ k :=
  mul_pos (div_pos (unitaryGroupVolume_pos _) (unitaryGroupVolume_pos _)) (by positivity)

/-- The constant `Θ = π^{(2ϱ+1)k} vol U(k)/vol U(r)`, `r = k + 2 ϱ + 1`. -/
noncomputable def besselScaledVolumeRatio (ϱ k : ℕ) : ℝ :=
  unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * Real.pi ^ ((2 * ϱ + 1) * k)

/-- The defining formula of `TauCeti.besselScaledVolumeRatio`. -/
theorem besselScaledVolumeRatio_def (ϱ k : ℕ) : besselScaledVolumeRatio ϱ k =
    unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * Real.pi ^ ((2 * ϱ + 1) * k) :=
  (rfl)

/-- The constant `Θ` is positive. -/
theorem besselScaledVolumeRatio_pos (ϱ k : ℕ) : 0 < besselScaledVolumeRatio ϱ k :=
  mul_pos (div_pos (unitaryGroupVolume_pos _) (unitaryGroupVolume_pos _)) (by positivity)

/-- The weight `w(δ) = max(1, |δ|⁻¹)^m` if `|δ| ≤ B`, and `0` otherwise. -/
noncomputable def besselHeadWeight (B : ℝ) (m : ℕ) (δ : ℂ) : ℝ :=
  if ‖δ‖ ≤ B then max 1 ‖δ‖⁻¹ ^ m else 0

/-- The weights `Λ_i(p) = ∏_{l<i} w(p₀ ⋯ p_l)` of the heads `p`, for `w = besselHeadWeight B m`. -/
noncomputable def besselHeadWeights (B : ℝ) (m i : ℕ) (p : ℕ → ℂˣ) : ℝ :=
  ∏ l ∈ range i, besselHeadWeight B m (∏ j ∈ range (l + 1), (p j : ℂ))

/-- The function `ℓ_j(t) = t^j min(1, t)⁶`. -/
noncomputable def besselDampedPower (j : ℕ) (t : ℝ) : ℝ := t ^ j * min 1 t ^ 6

/-- The weight is `max(1, |δ|⁻¹)^m` where `|δ| ≤ B`. -/
theorem besselHeadWeight_of_le {B : ℝ} {m : ℕ} {δ : ℂ} (h : ‖δ‖ ≤ B) :
    besselHeadWeight B m δ = max 1 ‖δ‖⁻¹ ^ m := by
  simp [besselHeadWeight, h]

/-- The defining formula of `TauCeti.besselHeadWeights`. -/
theorem besselHeadWeights_def (B : ℝ) (m i : ℕ) (p : ℕ → ℂˣ) : besselHeadWeights B m i p =
    ∏ l ∈ range i, besselHeadWeight B m (∏ j ∈ range (l + 1), (p j : ℂ)) :=
  (rfl)

/-- The defining formula of `TauCeti.besselDampedPower`. -/
theorem besselDampedPower_def (j : ℕ) (t : ℝ) : besselDampedPower j t = t ^ j * min 1 t ^ 6 :=
  (rfl)

/-- The weight `w` is nonnegative. -/
theorem besselHeadWeight_nonneg (B : ℝ) (m : ℕ) (δ : ℂ) : 0 ≤ besselHeadWeight B m δ := by
  unfold besselHeadWeight
  split_ifs <;> positivity

/-- The weight vanishes where `|δ| > B`. -/
theorem besselHeadWeight_of_lt {B : ℝ} {m : ℕ} {δ : ℂ} (h : B < ‖δ‖) :
    besselHeadWeight B m δ = 0 := by
  simp [besselHeadWeight, h.not_ge]

/-- The weights `Λ_i` are nonnegative. -/
theorem besselHeadWeights_nonneg (B : ℝ) (m i : ℕ) (p : ℕ → ℂˣ) :
    0 ≤ besselHeadWeights B m i p :=
  prod_nonneg fun _ _ ↦ besselHeadWeight_nonneg _ _ _

/-- The function `ℓ_j` is nonnegative on `[0, ∞)`. -/
theorem besselDampedPower_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ besselDampedPower j t :=
  mul_nonneg (pow_nonneg ht _) (pow_nonneg (le_min zero_le_one ht) _)

/-! ### Normalised orbital integrals and local bounds -/

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} {I : Type*} [Fintype I]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]

variable (ϱ N) in
/-- The **normalised orbital integral**: the orbital integral of `W` at `w_p σ`, for the Weyl
element `w_p` (`TauCeti.splitWeylElement`) with `e_a ↦ p_a e*_a` and `e*_a ↦ e_a / conj p_a` for
`a < ϱ`, times `c_G^{1/2} (|p_ϱ|² - 1)^{(k-1)/2} #I⁻¹ ∏_{a<ϱ} |p_a|^{k+1+2(ϱ-a-1)}`, where
`k = #κ` and `c_G = besselOpenCellConstant ϱ k`. -/
noncomputable def besselNormalizedOrbitalIntegral
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → EuclideanSpace ℂ I)
    (σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) (p : ℕ → ℂˣ) :
    EuclideanSpace ℂ (I × I) :=
  (√(besselOpenCellConstant ϱ (Fintype.card κ)) * √(‖(p ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) /
      Fintype.card I *
      ∏ a ∈ range ϱ, ‖(p a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) •
    besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram N) * σ)

/-- The defining formula of `TauCeti.besselNormalizedOrbitalIntegral`. -/
theorem besselNormalizedOrbitalIntegral_def
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → EuclideanSpace ℂ I)
    (σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) (p : ℕ → ℂˣ) :
    besselNormalizedOrbitalIntegral ϱ N μ W σ p =
      (√(besselOpenCellConstant ϱ (Fintype.card κ)) *
          √(‖(p ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) / Fintype.card I *
          ∏ a ∈ range ϱ, ‖(p a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) •
        besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram N) * σ) :=
  (rfl)

variable (ϱ N) in
/-- **Local bounds** of `W` with degree `deg`, for the forms `J i p q` on heads `p, q : ℕ → ℂˣ`.
Here `n = ϱ + 1` and `k = #κ`. -/
structure HasLocalBounds (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (b : ℝ) (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → EuclideanSpace ℂ I)
    (deg : ℝ) (J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ) : Prop where
  /-- The forms are a sieve system of length `ϱ` over `ℂ`, with entry map `Units.unitOrOne`, map
  back `z ↦ z⁻¹`, twist `ψ(c) = exp(c - conj c)`, bottom bound `(1 + b⁻¹⁰)/deg`, weights
  `besselHeadWeights (b ^ (60 n²)) (n⁶)` and decay `Θ b^{2000 n⁹} ℓ_{k-n⁷}(1/|ξ|)`, with
  `Θ = besselScaledVolumeRatio ϱ k` and `ℓ = besselDampedPower`. -/
  sieveSystem : SieveSystem Units.unitOrOne (fun z : ℂˣ ↦ ((z⁻¹ : ℂˣ) : ℂ)) ϱ J
    besselAddChar ((1 + b⁻¹ ^ 10) / deg) (besselHeadWeights (b ^ (60 * (ϱ + 1) ^ 2)) ((ϱ + 1) ^ 6))
    (fun ξ ↦ besselScaledVolumeRatio ϱ (Fintype.card κ) * b ^ (2000 * (ϱ + 1) ^ 9) *
      besselDampedPower (Fintype.card κ - (ϱ + 1) ^ 7) ‖ξ‖⁻¹)
  /-- If `σ` fixes the hyperbolic basis vectors and `p_ϱ = q_ϱ = h(z, σ z)`, the top form
  `J n p q` is the inner product of the normalised orbital integrals of `W` at `p` and `q`. -/
  top_eq_inner (σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram (κ := κ) N) ϱ) (p q : ℕ → ℂˣ)
    (hp : frameGram (middleGram N) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = p ϱ)
    (hq : q ϱ = p ϱ) :
    J (ϱ + 1) p q =
      ⟪besselNormalizedOrbitalIntegral ϱ N μ W σ p, besselNormalizedOrbitalIntegral ϱ N μ W σ q⟫_ℂ

/-! ### Bessel systems -/

variable (ϱ N) in
/-- A **Bessel system** with parameters `(b, f)`: continuous functions `W` (`full`) and `W♭`
(`cut`) from `G` to `ℂ^I` that form a cut pair of an irreducible type, such that `W` has the Schur
bound `(P, #I/deg)` for every `P ≥ b⁵`, `8 r ≤ b` for `r = #(BesselIndex ϱ κ)`, and `W♭` has local
bounds with degree `deg` for some forms `J`, which are not part of the system. -/
structure BesselSystem (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (b : ℝ) (f : ℕ) where
  /-- The index set `I` of the coordinates of the values. -/
  Index : Type
  /-- The index set is finite. -/
  [fintype : Fintype Index]
  /-- The full Bessel function `W`. -/
  full : C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), EuclideanSpace ℂ Index)
  /-- Its cut `W♭`. -/
  cut : C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), EuclideanSpace ℂ Index)
  /-- The degree. -/
  deg : ℝ
  /-- The degree is positive. -/
  deg_pos : 0 < deg
  /-- The type of `W` and `W♭`. -/
  type : unitaryGroup κ ℂ →* (EuclideanSpace ℂ Index ≃ₗᵢ[ℂ] EuclideanSpace ℂ Index)
  /-- The type is irreducible. -/
  irreducible : (StrongUnitary.toContRepresentation
    (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp type)).toRepresentation.IsIrreducible
  /-- `(W, W♭)` is a cut pair of type `type` with parameters `(b, f)`. -/
  isCutPair : IsCutPair ϱ N μq type b f full cut
  /-- For every `P ≥ b⁵`, `W` has the Schur bound `(P, #I/deg)`. -/
  hasSchurBound (P : ℝ) (hP : b ^ 5 ≤ P) :
    HasSchurBound ϱ N μ μq type full P (ENNReal.ofReal (Fintype.card Index / deg))
  /-- `8 r ≤ b`, for `r = #(BesselIndex ϱ κ)`. -/
  eight_mul_card_le : 8 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ b
  /-- `W♭` has local bounds with degree `deg`, for some forms `J`. -/
  hasLocalBounds : ∃ J, HasLocalBounds ϱ N μ b cut deg J

attribute [instance] BesselSystem.fintype

namespace BesselSystem

variable {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))} {b : ℝ} {f : ℕ}
  (S : BesselSystem ϱ N μ μq b f)

/-- The index set of a Bessel system is nonempty, since an irreducible representation is nonzero. -/
instance nonempty : Nonempty S.Index :=
  have := S.irreducible.nontrivial
  not_isEmpty_iff.mp fun _ ↦ not_subsingleton (EuclideanSpace ℂ S.Index) inferInstance

/-- Two Bessel systems are equal if their index sets, functions, degrees and types agree. -/
@[ext (iff := false)]
theorem ext {S T : BesselSystem ϱ N μ μq b f} (hIndex : S.Index = T.Index)
    (hfull : S.full ≍ T.full) (hcut : S.cut ≍ T.cut) (hdeg : S.deg = T.deg)
    (htype : S.type ≍ T.type) : S = T := by
  cases S with | @mk I hI
  cases T with | @mk I' hI'
  obtain rfl : I = I' := hIndex
  obtain rfl : hI = hI' := Subsingleton.elim _ _
  cases hfull
  cases hcut
  cases hdeg
  cases htype
  rfl

/-- The parameter `b` is at least `8`. -/
theorem eight_le (S : BesselSystem ϱ N μ μq b f) : 8 ≤ b := by
  refine le_trans ?_ S.eight_mul_card_le
  exact le_mul_of_one_le_right (by norm_num)
    (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨BesselIndex.z _ _⟩))

end BesselSystem

end TauCeti

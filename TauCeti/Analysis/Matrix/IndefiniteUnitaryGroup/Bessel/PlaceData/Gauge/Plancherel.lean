/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.PairingKernel
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Invariance
import TauCeti.Data.Matrix.ExtendByZero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.DiagonalConj
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel

/-!
# Plancherel's formula along the Heisenberg groups

Let `F` be a place datum with a gauge `Γ` of loss `Λ`, and let `k` be a pairing kernel for an
element `w`. Along the Heisenberg group `𝒩_a` of floor `a`, the character law of `k` turns the
partial correlation of `k` at `ν(ω, β)` into a Fourier transform in `ω` of the partial correlation
of the next floor. The kernel bound between solved measures
(`TauCeti.PlaceData.Gauge.IsSolvedOnFloor.fourierSqNormLe`), applied to the volume of floor `a + 1`
and the quadric of that floor, then bounds the integral over `𝒩_a` of the squared correlation
(Parseval's inequality).

## Notation

In the bounds, `c_P` is the Plancherel constant `P.plancherelConst` of the place, `|·|` is the
modulus `distribHaarChar A` of a unit, and `X'` is the space of the free orthonormal vectors
(`TauCeti.HyperbolicBasis.freeVectors`), so `dim X' = Fintype.card (FreeIndex ι m)`. The number of
basis vectors of floor above `a` is `r_a`, and `|u|^{r_a + 1/2}` is `TauCeti.floorModulus ϱ κ a u`.

## Main results

* `TauCeti.PlaceData.IsPairingKernel.setLIntegral_eNorm_integral_ψ_mul_partialCorrelation_sq_le`:
  the Fourier transform on floor `b` of the partial correlation from floor `b + 1` on, read through
  the orbit point `t σ⁻¹ f_b`, has squared norm on the vectors of size `j` at most
  `Λ^{99(ϱ+1)(j+6)} Λ^{99(ϱ+1)(i+12)} (c_P / |ξ|)^{dim X'}` times that of the correlation.
* `TauCeti.PlaceData.IsPairingKernel.partialCorrelation_floorHeisenbergParam_eq_integral`: if the
  characters of `n^ε x` and `n y` differ on `𝒩_a` by the frequency `ξ`, the partial correlation at
  `(n^ε x, n y)` for `n = ν(ω, β)` is the integral over floor `a + 1` of `ψ(-ξ h(ω, σ⁻¹ f_{a+1}))`
  times the partial correlation of the next floor.
*
  `TauCeti.PlaceData.IsPairingKernel.partialCorrelation_floorHeisenbergParam_eq_integral_of_splitWeylElement`:
  the frequency for the quotient `w_q⁻¹ w_p` of two Weyl elements of length `j ≤ a + 1`.
* `TauCeti.PlaceData.IsPairingKernel.lintegral_floorHeisenbergMeasure_le`: Parseval's inequality
  along `𝒩_a`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/QuadricPlancherel.lean` (`New.Floors.Gauge.correlation_plancherel`,
`New.Floors.Gauge.partialCorrelation_heisenbergElem_eq_integral`,
`New.Floors.Gauge.partialCorrelation_weylRatio_heisenbergElem`,
`New.Floors.Gauge.parseval_heisenbergMeasure_le`).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {F : PlaceData P ϱ hT ι m}
  {k : unitaryGroupOf (splitGram ϱ T) → unitaryGroupOf (splitGram ϱ T) → ℂ}
  {w : unitaryGroupOf (splitGram ϱ T)} {l : ℕ}

/-- The matrix of an element of the split unitary group. -/
local notation "mat(" g ")" =>
  (((g : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

/-- Extension by zero of the vector part of the Heisenberg group of floor `a`. -/
local notation "ext0" v => (Function.extend Subtype.val v 0 : BesselIndex ϱ κ → A)

namespace IsPairingKernel

variable [PolishSpace A] [BorelSpace A]

variable [ContinuousStar A]

/-! ### Plancherel's inequality on one floor -/

section Plancherel

variable (Γ : F.Gauge)

/-- **The support of a correlation.** Let `t ∈ H_b` with `t⁻¹ q ∈ 𝒩_{<b}`, and let `q x` have
size `i`. For almost every `σ` on floor `b` at which the partial correlation from floor `b + 1` on
at `(σ x, σ y)` does not vanish, the vector `t σ⁻¹ f_b` has size `i + 6`. -/
private theorem ae_mulVec_frameOrbitPoint_mem_vecsOfSize (hk : F.IsPairingKernel l k w)
    {b : Fin (ϱ + 1)} {i : ℕ} {t q x : unitaryGroupOf (splitGram ϱ T)}
    (ht : t ∈ floorFixingSubgroup ϱ T b) (hq : t⁻¹ * q ∈ unipotentBelow ϱ T b)
    (hx : mat(q * x) ∈ Γ.matsOfSize i) (y : unitaryGroupOf (splitGram ϱ T)) :
    ∀ᵐ σ ∂F.floorMeasure b, F.partialCorrelation (b + 1) k (σ * x) (σ * y) ≠ 0 →
      mat(t) *ᵥ frameOrbitPoint b σ ∈ Γ.vecsOfSize (i + 6) := by
  filter_upwards [F.ae_floorMeasure_mem_floorFixingSubgroup b] with σ hσ h_ne
  -- `σ t⁻¹ q σ⁻¹ ∈ Q_{b+1}` does not change nearness at `b + 1`
  have h_conj : σ * (t⁻¹ * q) * σ⁻¹ ∈ partialUnitriangularSubgroup ϱ T (b + 1) :=
    unipotentBelow_le_partialUnitriangularSubgroup _ _
      (conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hσ hq)
  have h_near : IsFloorNear F.box (b + 1) (σ * t⁻¹ * (q * x)) := by
    have := (isFloorNear_mul_iff h_conj).2 (hk.isFloorNear_of_partialCorrelation_ne_zero h_ne)
    simpa only [mul_assoc, inv_mul_cancel_left] using this
  have h_orbit := frameOrbitPoint_mul b σ t⁻¹
  rw [inv_inv] at h_orbit
  rw [← h_orbit]
  exact Γ.frameOrbitPoint_mem_vecsOfSize (mul_mem hσ (inv_mem ht)) hx h_near

/-- **Factoring a correlation through the orbit point.** Let `k` be a pairing kernel at a floor
`l ≤ b`, let `t ∈ H_b` with `t⁻¹ q ∈ 𝒩_{<b}`, and let `q x` have size `i`. The partial correlation
from floor `b + 1` on at `(σ x, σ y)` is almost everywhere on floor `b` a function `f` of
`t σ⁻¹ f_b`, measurable, integrable for the quadric measure of floor `b`, and vanishing off the
vectors of size `i + 6`. -/
private theorem exists_eq_comp_mulVec_frameOrbitPoint (hk : F.IsPairingKernel l k w)
    {b : Fin (ϱ + 1)} (hl : l ≤ b) {i : ℕ} {t q x : unitaryGroupOf (splitGram ϱ T)}
    (ht : t ∈ floorFixingSubgroup ϱ T b) (hq : t⁻¹ * q ∈ unipotentBelow ϱ T b)
    (hx : mat(q * x) ∈ Γ.matsOfSize i) (y : unitaryGroupOf (splitGram ϱ T)) :
    ∃ f : (BesselIndex ϱ κ → A) → ℂ, Measurable f ∧
      Integrable f (F.floorQuadricMeasure P ϱ b (P.frameSkew hT b)) ∧
      (∀ v ∉ Γ.vecsOfSize (i + 6), f v = 0) ∧
      ∀ᵐ σ ∂F.floorMeasure b,
        F.partialCorrelation (b + 1) k (σ * x) (σ * y) = f (mat(t) *ᵥ frameOrbitPoint b σ) := by
  -- the correlation is left invariant under `Q_{b+1} ∩ H_b`, so a function of `σ⁻¹ f_b`
  obtain ⟨f₀, hf₀_meas, hf₀⟩ := exists_measurable_comp_frameOrbitPoint (b := b)
    (hk.measurable_partialCorrelation_mul (b + 1) x y) fun s hsQ hsH g _ ↦ by
      simpa only [mul_assoc] using hk.partialCorrelation_mul_left (hl.trans (Nat.le_succ _)) hsQ
        (floorFixingSubgroup_antitone hl hsH) (g * x) (g * y)
  let f : (BesselIndex ϱ κ → A) → ℂ := (Γ.vecsOfSize (i + 6)).indicator fun v ↦ f₀ (mat(t⁻¹) *ᵥ v)
  have hf_meas : Measurable f :=
    (hf₀_meas.comp (continuous_const.matrix_mulVec continuous_id).measurable).indicator
      (Γ.measurableSet_vecsOfSize _)
  have h_law := F.measurePreserving_mulVec_frameOrbitPoint b ht
  have h_eq : ∀ᵐ σ ∂F.floorMeasure b,
      F.partialCorrelation (b + 1) k (σ * x) (σ * y) = f (mat(t) *ᵥ frameOrbitPoint b σ) := by
    filter_upwards [hk.ae_mulVec_frameOrbitPoint_mem_vecsOfSize Γ ht hq hx y,
      F.ae_floorMeasure_mem_floorFixingSubgroup b] with σ h_supp hσ
    have h_cancel : mat(t⁻¹) *ᵥ (mat(t) *ᵥ frameOrbitPoint b σ) = frameOrbitPoint b σ := by
      simp [mulVec_mulVec]
    by_cases h_mem : mat(t) *ᵥ frameOrbitPoint b σ ∈ Γ.vecsOfSize (i + 6)
    · simp only [f, Set.indicator_of_mem h_mem, h_cancel]
      exact hf₀ σ hσ
    · simp only [f, Set.indicator_of_notMem h_mem]
      exact not_not.1 (mt h_supp h_mem)
  refine ⟨f, hf_meas, (h_law.integrable_comp hf_meas.aestronglyMeasurable).1
    (hk.integrable_partialCorrelation_succ.congr h_eq), fun v hv ↦ ?_, h_eq⟩
  exact Set.indicator_of_notMem hv _

/-- **Plancherel's inequality for a correlation on one floor.** Let `k` be a pairing kernel at a
floor `l ≤ b`, let `t ∈ H_b` with `t⁻¹ q ∈ 𝒩_{<b}`, let `q x` have size `i`, and let `ρ` be solved
on floor `b` (for instance the volume of `V_b` or the quadric measure of floor `b`). Integrate the
partial correlation from floor `b + 1` on at `(σ x, σ y)` against `ψ(ξ h(v + v₀, t σ⁻¹ f_b))` over
`σ` on floor `b`. The squared norm of this transform on the vectors `v` of size `j`, for `ρ`, is at
most `Λ^{99(ϱ+1)(j+6)} Λ^{99(ϱ+1)(i+12)} (c_P / |ξ|)^{dim X'}` times the squared `L²` norm of the
correlation on floor `b`. The symbols are defined in the module docstring. -/
theorem setLIntegral_eNorm_integral_ψ_mul_partialCorrelation_sq_le
    (hk : F.IsPairingKernel l k w) {b : Fin (ϱ + 1)} (hl : l ≤ b) {i j : ℕ}
    {t q x : unitaryGroupOf (splitGram ϱ T)} (ht : t ∈ floorFixingSubgroup ϱ T b)
    (hq : t⁻¹ * q ∈ unipotentBelow ϱ T b) (hx : mat(q * x) ∈ Γ.matsOfSize i)
    (y : unitaryGroupOf (splitGram ϱ T)) (ξ : Aˣ) (v₀ : BesselIndex ϱ κ → A)
    {ρ : Measure (BesselIndex ϱ κ → A)} (hρ : Γ.IsSolvedOnFloor b ρ) :
    ∫⁻ v in Γ.vecsOfSize j,
        ‖∫ σ, (P.ψ (ξ * (star (v + v₀) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ frameOrbitPoint b σ)) : ℂ) *
          F.partialCorrelation (b + 1) k (σ * x) (σ * y) ∂F.floorMeasure b‖ₑ ^ 2 ∂ρ ≤
      (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 6)) * (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (i + 12)) *
        (P.plancherelConst / distribHaarChar A ξ) ^ Fintype.card (FreeIndex ι m) *
        ∫⁻ σ, ‖F.partialCorrelation (b + 1) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure b := by
  obtain ⟨f, hf_meas, hf_int, hf_supp, h_eq⟩ :=
    hk.exists_eq_comp_mulVec_frameOrbitPoint Γ hl ht hq hx y
  have h_law := F.measurePreserving_mulVec_frameOrbitPoint b ht
  -- the shift by `v₀` multiplies the integrand by a phase
  let φ (v : BesselIndex ϱ κ → A) : ℂ := P.ψ (ξ * (star v₀ ⬝ᵥ splitGram ϱ T *ᵥ v)) * f v
  have hψ (v : BesselIndex ϱ κ → A) (η : A) :
      Continuous fun y ↦ (P.ψ (η * (star v ⬝ᵥ splitGram ϱ T *ᵥ y)) : ℂ) :=
    (P.continuous_ψ_mul_dotProduct η).comp
      (continuous_const.prodMk (continuous_const.matrix_mulVec continuous_id))
  have hφ_meas : Measurable φ := (hψ v₀ ξ).measurable.mul hf_meas
  have hφ_int : Integrable φ (F.floorQuadricMeasure P ϱ b (P.frameSkew hT b)) :=
    hf_int.bdd_mul (c := 1) (hψ v₀ ξ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hφ_supp (v : BesselIndex ϱ κ → A) (hv : v ∉ Γ.vecsOfSize (i + 6)) : φ v = 0 := by
    simp [φ, hf_supp v hv]
  have h_fourier (v : BesselIndex ϱ κ → A) :
      ∫ σ, (P.ψ (ξ * (star (v + v₀) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ frameOrbitPoint b σ)) : ℂ) *
          F.partialCorrelation (b + 1) k (σ * x) (σ * y) ∂F.floorMeasure b =
        ∫ y, (P.ψ (ξ * (star v ⬝ᵥ splitGram ϱ T *ᵥ y)) : ℂ) * φ y
          ∂F.floorQuadricMeasure P ϱ b (P.frameSkew hT b) := by
    have hg : AEStronglyMeasurable (fun y ↦ (P.ψ (ξ * (star v ⬝ᵥ splitGram ϱ T *ᵥ y)) : ℂ) * φ y)
        (Measure.map (fun σ ↦ mat(t) *ᵥ frameOrbitPoint b σ) (F.floorMeasure b)) :=
      ((hψ v ξ).measurable.mul hφ_meas).aestronglyMeasurable
    rw [← h_law.map_eq, integral_map h_law.aemeasurable hg]
    refine integral_congr_ae (h_eq.mono fun σ hσ ↦ ?_)
    simp only [φ, hσ, star_add, add_dotProduct, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul,
      mul_assoc]
  have h_norm : ∫⁻ σ, ‖F.partialCorrelation (b + 1) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure b =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂F.floorQuadricMeasure P ϱ b (P.frameSkew hT b) := by
    rw [← h_law.lintegral_comp (hφ_meas.eNorm.pow_const 2)]
    refine lintegral_congr_ae (h_eq.mono fun σ hσ ↦ ?_)
    simp [φ, hσ]
  simp only [h_fourier, h_norm]
  exact (P.fourierSqNormLe_iff).1
    ((Γ.isSolvedOnFloor_floorQuadricMeasure b (P.frameSkew hT b)).fourierSqNormLe (i := j)
      (j := i + 6) hρ ξ) φ hφ_meas hφ_int hφ_supp

end Plancherel

/-! ### Correlations along a Heisenberg group -/

/-- **The character law along a Heisenberg group.** Let `k` be a pairing kernel for `w`,
`n = ν_a(ω, β)` in the Heisenberg group of floor `a`, and `ε : ℕ`. Suppose that
`(σ₀(w s w⁻¹) - σ₀(s^ε)) / M = ξ σ₀(s)` for `s ∈ 𝒩_a`, with `σ₀` the sum of the entries just above
the diagonal of the frame block and `M` the level. Then the partial correlation from floor `a + 1`
on at `(n^ε x, n y)` is the integral over `σ` on floor `a + 1` of `ψ(-ξ h(ω, σ⁻¹ f_{a+1}))` times
the partial correlation from floor `a + 2` on at `(σ x, σ y)`. -/
theorem partialCorrelation_floorHeisenbergParam_eq_integral (hk : F.IsPairingKernel l k w)
    (a : Fin ϱ) {ε : ℕ} {ξ : A}
    (h_twist : ∀ s ∈ floorUnipotent ϱ T a,
      ((F.level⁻¹ : Aˣ) : A) * (besselSimpleRootSum (w * s * w⁻¹) - besselSimpleRootSum (s ^ ε)) =
        ξ * besselSimpleRootSum s)
    (p : ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) × skewAdjoint A)
    (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.partialCorrelation (a + 1) k (P.floorHeisenbergParam hT a p ^ ε * x)
        (P.floorHeisenbergParam hT a p * y) =
      ∫ σ, (P.ψ (-ξ * (star (ext0 p.1) ⬝ᵥ splitGram ϱ T *ᵥ frameOrbitPoint a.succ σ)) : ℂ) *
        F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  rw [hk.partialCorrelation_eq_integral_floorMeasure]
  refine integral_congr_ae ((F.ae_floorMeasure_mem_floorFixingSubgroup _).mono fun σ hσ ↦ ?_)
  -- move `n` to the left of `σ`, and apply the character law to `s = σ n σ⁻¹ ∈ 𝒩_a`
  have hs : σ * P.floorHeisenbergParam hT a p * σ⁻¹ ∈ floorUnipotent ϱ T a :=
    conj_mem_floorUnipotent hσ (P.floorHeisenbergParam_mem_floorUnipotent hT a p)
  have hs' := (mem_floorUnipotent.1 hs).2
  have h_law := hk.equivariance (pow_mem hs' ε) hs' (σ * x) (σ * y)
  rw [h_twist _ hs, P.besselSimpleRootSum_conj_floorHeisenbergParam hT a hσ p, conj_pow] at h_law
  simpa only [mul_assoc, inv_mul_cancel_left, mul_neg, neg_mul] using h_law

/-- **The character law for two Weyl elements.** Let `j ≤ a + 1`, `ε : ℕ`, and let `k` be a
pairing kernel for the quotient `w_q⁻¹ w_p` of the Weyl elements of length `j` of `p` and `q`. Then
the partial correlation from floor `a + 1` on at `(n^ε x, n y)`, for `n = ν_a(ω, β)`, is the
integral over `σ` on floor `a + 1` of `ψ(-ξ h(ω, σ⁻¹ f_{a+1}))` times the partial correlation from
floor `a + 2` on at `(σ x, σ y)`, with `ξ = (p_a / q_a - ε) / M` if `a < j` and `ξ = (1 - ε) / M`
otherwise. -/
theorem partialCorrelation_floorHeisenbergParam_eq_integral_of_splitWeylElement {j : ℕ}
    {p q : Fin ϱ → Aˣ}
    (hk : F.IsPairingKernel l k ((splitWeylElement j q T)⁻¹ * splitWeylElement j p T))
    {a : Fin ϱ} (hj : j ≤ a + 1) {ε : ℕ}
    (t : ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) × skewAdjoint A)
    (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.partialCorrelation (a + 1) k (P.floorHeisenbergParam hT a t ^ ε * x)
        (P.floorHeisenbergParam hT a t * y) =
      ∫ σ, (P.ψ (-(((F.level⁻¹ : Aˣ) : A) *
          ((if (a : ℕ) < j then ((p a / q a : Aˣ) : A) else 1) - ε)) *
            (star (ext0 t.1) ⬝ᵥ splitGram ϱ T *ᵥ frameOrbitPoint a.succ σ)) : ℂ) *
        F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  refine hk.partialCorrelation_floorHeisenbergParam_eq_integral a (fun s hs ↦ ?_) t x y
  rw [
    besselSimpleRootSum_conj_inv_splitWeylElement_mul_splitWeylElement_sub_besselSimpleRootSum_pow
      hj p q ε hs, mul_assoc]

/-! ### Parseval's inequality along a Heisenberg group -/

section Parseval

variable (Γ : F.Gauge)

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [PolishSpace A] [BorelSpace A] [ContinuousStar A] in
/-- The phase of the character law at `ν_a(t⁻¹ ω + z, β)`, rewritten through the isometry
`t ∈ H_{a+1}` and scaled by a unit `u`. -/
private theorem phase_eq {a : Fin ϱ} {t : unitaryGroupOf (splitGram ϱ T)}
    (ht : t ∈ floorFixingSubgroup ϱ T (a + 1)) (ξ u : Aˣ)
    (v z : {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) (f : BesselIndex ϱ κ → A) :
    -(ξ : A) * (star (ext0 (mat(t⁻¹).toBlock ((a : ℕ) + 1 ≤ splitFloor ·)
        ((a : ℕ) + 1 ≤ splitFloor ·) *ᵥ v + z)) ⬝ᵥ splitGram ϱ T *ᵥ f) =
      ((-ξ * star u : Aˣ) : A) * (star (((u⁻¹ : Aˣ) : A) • (ext0 v) +
        ((u⁻¹ : Aˣ) : A) • mat(t) *ᵥ (ext0 z)) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ f) := by
  have h_iso := mem_unitaryGroupOf_iff_forall_dotProduct.1 t.property
  have h_ext : (ext0 (mat(t⁻¹).toBlock ((a : ℕ) + 1 ≤ splitFloor ·) ((a : ℕ) + 1 ≤ splitFloor ·)
      *ᵥ v + z)) = mat(t⁻¹) *ᵥ (ext0 v) + ext0 z := by
    rw [mulVec_extend_val_zero_of_apply_eq_zero (M := mat(t⁻¹))
      (p := fun i : BesselIndex ϱ κ ↦ (a : ℕ) + 1 ≤ splitFloor i) (fun i j hi hj ↦
        apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le (inv_mem ht) hi hj) v,
      ← Function.extend_add, zero_add]
  have h_inv : mat(t) *ᵥ (mat(t⁻¹) *ᵥ (ext0 v)) = ext0 v := by
    rw [Subgroup.coe_inv, Matrix.GeneralLinearGroup.mulVec_inv_mulVec]
  have hu : star (u : A) * star ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  -- apply the isometry `t` to both arguments of the form
  rw [h_ext, star_add, add_dotProduct, ← h_iso (mat(t⁻¹) *ᵥ (ext0 v)), ← h_iso (ext0 z), h_inv]
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, Units.val_mul,
    Units.val_neg, Units.coe_star]
  linear_combination (ξ : A) * (star (ext0 v) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ f +
    star (mat(t) *ᵥ (ext0 z)) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ f) * hu

/-- The partial correlation at `(n^ε x, n y)` for `n = r⁻¹ (t⁻¹ ν_a(ω, β) t) (r n₀)`, with
`r = ν_a(ω_r, β_r)` and `n₀ = ν_a(z, β_z)`, is the Fourier transform on floor `a + 1` at the
frequency `-ξ u*` of the partial correlation of the next floor, read at `(ω + t z) / u`. -/
private theorem partialCorrelation_conj_floorHeisenbergParam_eq_integral
    (hk : F.IsPairingKernel l k w) {a : Fin ϱ} {ε : ℕ} {ξ : Aˣ}
    (h_twist : ∀ s ∈ floorUnipotent ϱ T a,
      ((F.level⁻¹ : Aˣ) : A) * (besselSimpleRootSum (w * s * w⁻¹) - besselSimpleRootSum (s ^ ε)) =
        ξ * besselSimpleRootSum s)
    {t : unitaryGroupOf (splitGram ϱ T)} (ht : t ∈ floorFixingSubgroup ϱ T (a + 1)) (u : Aˣ)
    (p pr pz : ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) × skewAdjoint A)
    (x y : unitaryGroupOf (splitGram ϱ T)) {n : unitaryGroupOf (splitGram ϱ T)}
    (hn : n = (P.floorHeisenbergParam hT a pr)⁻¹ * (t⁻¹ * P.floorHeisenbergParam hT a p * t) *
      (P.floorHeisenbergParam hT a pr * P.floorHeisenbergParam hT a pz)) :
    F.partialCorrelation (a + 1) k (n ^ ε * x) (n * y) =
      ∫ σ, (P.ψ (((-ξ * star u : Aˣ) : A) * (star (((u⁻¹ : Aˣ) : A) • (ext0 p.1) +
          ((u⁻¹ : Aˣ) : A) • mat(t) *ᵥ (ext0 pz.1)) ⬝ᵥ
            splitGram ϱ T *ᵥ mat(t) *ᵥ frameOrbitPoint a.succ σ)) : ℂ) *
        F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  -- the vector part of `n` is `t⁻¹ ω + z`
  obtain ⟨β, hβ⟩ : ∃ β, n = P.floorHeisenbergParam hT a
      (mat(t⁻¹).toBlock ((a : ℕ) + 1 ≤ splitFloor ·) ((a : ℕ) + 1 ≤ splitFloor ·) *ᵥ p.1 + pz.1,
        β) := by
    simp only [hn, P.mul_floorHeisenbergParam hT a (inv_mem ht), inv_mul_cancel_right,
      P.floorHeisenbergParam_inv, P.floorHeisenbergParam_mul]
    exact ⟨_, by congr 2; abel⟩
  rw [hβ, hk.partialCorrelation_floorHeisenbergParam_eq_integral a h_twist]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  dsimp only
  rw [phase_eq ht ξ u]

/-- The Fourier transform on floor `a + 1` of the partial correlation of the next floor is
measurable in the frequency vector. -/
private theorem measurable_integral_ψ_mul_partialCorrelation (hk : F.IsPairingKernel l k w)
    (a : Fin ϱ) (η : A) (t : unitaryGroupOf (splitGram ϱ T)) (v₀ : BesselIndex ϱ κ → A)
    (x y : unitaryGroupOf (splitGram ϱ T)) :
    Measurable fun v ↦
      ∫ σ, (P.ψ (η * (star (v + v₀) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ frameOrbitPoint a.succ σ)) : ℂ) *
        F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  have h_phase : Measurable fun p : (BesselIndex ϱ κ → A) × unitaryGroupOf (splitGram ϱ T) ↦
      (P.ψ (η * (star (p.1 + v₀) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ frameOrbitPoint a.succ p.2)) : ℂ) :=
    ((P.continuous_ψ_mul_dotProduct η).comp ((continuous_fst.add continuous_const).prodMk
      (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec
        ((Matrix.continuous_frameOrbitPoint a.succ).comp continuous_snd))))).measurable
  have h_corr : Measurable fun p : (BesselIndex ϱ κ → A) × unitaryGroupOf (splitGram ϱ T) ↦
      F.partialCorrelation (a + 1 + 1) k (p.2 * x) (p.2 * y) :=
    (hk.measurable_partialCorrelation_mul _ x y).comp measurable_snd
  exact (StronglyMeasurable.integral_prod_right'
    (h_phase.mul h_corr).stronglyMeasurable).measurable

/-- Plancherel's inequality on floor `a + 1` at the frequency `-ξ u*`, with the modulus of `u` on
floor `a` and the loss of the integration over `𝒩_a`, bounded by the constant of Parseval's
inequality. -/
private theorem mul_setLIntegral_floorVolume_le (hk : F.IsPairingKernel l k w) {a : Fin ϱ}
    (hl : l ≤ a + 1) {i j : ℕ} {t q x : unitaryGroupOf (splitGram ϱ T)}
    (ht : t ∈ floorFixingSubgroup ϱ T (a + 1)) (hq : t⁻¹ * q ∈ unipotentBelow ϱ T (a + 1))
    (hx : mat(q * x) ∈ Γ.matsOfSize i) (y : unitaryGroupOf (splitGram ϱ T)) (ξ u : Aˣ)
    (v₀ : BesselIndex ϱ κ → A) (C : ℝ≥0∞) :
    floorModulus ϱ κ a u * (Γ.loss : ℝ≥0∞) ^ (j + 2) * ∫⁻ v in Γ.vecsOfSize j, C *
      ‖∫ σ, (P.ψ (((-ξ * star u : Aˣ) : A) *
          (star (v + v₀) ⬝ᵥ splitGram ϱ T *ᵥ mat(t) *ᵥ frameOrbitPoint a.succ σ)) : ℂ) *
        F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1)‖ₑ ^ 2
        ∂floorVolume A ϱ (κ ⊕ Unit) (a + 1) ≤
      C * (P.plancherelConst / distribHaarChar A (ξ * u)) ^ Fintype.card (FreeIndex ι m) *
        floorModulus ϱ κ a u * (Γ.loss : ℝ≥0∞) ^ (100 * (ϱ + 1) * (i + j + 31)) *
        ∫⁻ σ in {σ | IsFloorNear F.box (a + 2) (σ * x)},
          ‖F.partialCorrelation (a + 2) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure (a + 1) := by
  have h_fourier := hk.setLIntegral_eNorm_integral_ψ_mul_partialCorrelation_sq_le Γ
    (b := a.succ) (j := j) hl ht hq hx y (-ξ * star u) v₀
    (Γ.isSolvedOnFloor_floorVolume (b := a.succ) a.succ.is_le)
  simp only [Fin.val_succ] at h_fourier
  have h_mod : distribHaarChar A (-ξ * star u) = distribHaarChar A (ξ * u) := by
    simp only [map_mul, distribHaarChar_neg, distribHaarChar_star]
  -- the correlation vanishes unless `σ x` is near at `a + 2`
  have h_supp : ∫⁻ σ in {σ | IsFloorNear F.box (a + 2) (σ * x)},
        ‖F.partialCorrelation (a + 2) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure (a + 1) =
      ∫⁻ σ, ‖F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y)‖ₑ ^ 2
        ∂F.floorMeasure (a + 1) :=
    setLIntegral_eq_of_support_subset fun σ hσ ↦ by
      refine hk.isFloorNear_of_partialCorrelation_ne_zero (y := σ * y) fun h ↦ hσ ?_
      simp [h]
  have h_exp : (Γ.loss : ℝ≥0∞) ^ (j + 2) * ((Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 6)) *
      (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (i + 12))) ≤
        (Γ.loss : ℝ≥0∞) ^ (100 * (ϱ + 1) * (i + j + 31)) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast Γ.one_le_loss) (by nlinarith)
  rw [h_supp, lintegral_const_mul _
    ((hk.measurable_integral_ψ_mul_partialCorrelation a _ t v₀ x y).eNorm.pow_const 2)]
  grw [h_fourier, h_mod]
  calc _ = C * (P.plancherelConst / distribHaarChar A (ξ * u)) ^ Fintype.card (FreeIndex ι m) *
        floorModulus ϱ κ a u * ((Γ.loss : ℝ≥0∞) ^ (j + 2) *
          ((Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 6)) *
            (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (i + 12)))) *
        ∫⁻ σ, ‖F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y)‖ₑ ^ 2
          ∂F.floorMeasure (a + 1) := by
        ring
    _ ≤ _ := by gcongr

/-- **Parseval's inequality along a Heisenberg group.** Let `k` be a pairing kernel at a floor
`l ≤ a + 1` for `w`, and let the characters of `n^ε x` and `n y` differ on `𝒩_a` by the invertible
frequency `ξ` (`h_twist`, as in
`TauCeti.PlaceData.IsPairingKernel.partialCorrelation_floorHeisenbergParam_eq_integral`). Let `u`
be a unit, and let `Φ ≥ 0` on `𝒩_a` vanish off a set `S` and be at most `C` times the squared
partial correlation from floor `a + 1` on at `(n^ε x, n y)`. Suppose that for each `n₀ ∈ S` there
are `t ∈ Q_{a+1} ∩ H_a` and `q ∈ 𝒩_{<a+1}` such that `t q x` has size `i` and, for each `n ∈ S`,
`v / u` has size `j` for some `v` congruent modulo the `e_b` with `b < a` to
`(t n₀ (t n)⁻¹ - 1) e*_a`. Then the integral of `Φ` over `𝒩_a` is at most
`C (c_P / |ξ u|)^{dim X'} |u|^{r_a + 1/2} Λ^{100(ϱ+1)(i+j+31)}` times the integral over the `σ` on
floor `a + 1` with `σ x` near at `a + 2` of the squared partial correlation from floor `a + 2` on at
`(σ x, σ y)`. The symbols are defined in the module docstring. -/
theorem lintegral_floorHeisenbergMeasure_le (hk : F.IsPairingKernel l k w) {a : Fin ϱ}
    (hl : l ≤ a + 1) {ε : ℕ} {ξ : Aˣ}
    (h_twist : ∀ s ∈ floorUnipotent ϱ T a,
      ((F.level⁻¹ : Aˣ) : A) * (besselSimpleRootSum (w * s * w⁻¹) - besselSimpleRootSum (s ^ ε)) =
        ξ * besselSimpleRootSum s)
    (u : Aˣ) (C : ℝ≥0∞) {i j : ℕ} {S : Set (unitaryGroupOf (splitGram ϱ T))}
    {Φ : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞} {x y : unitaryGroupOf (splitGram ϱ T)}
    (hΦ : ∀ n ∈ floorUnipotent ϱ T a, Φ n ≠ 0 →
      n ∈ S ∧ Φ n ≤ C * ‖F.partialCorrelation (a + 1) k (n ^ ε * x) (n * y)‖ₑ ^ 2)
    (h_centre : ∀ n₀ ∈ S, ∃ t ∈ partialUnitriangularSubgroup ϱ T (a + 1),
      t ∈ floorFixingSubgroup ϱ T a ∧ ∃ q ∈ unipotentBelow ϱ T (a + 1),
        mat(t * q * x) ∈ Γ.matsOfSize i ∧ ∀ n ∈ S, ∃ v : BesselIndex ϱ κ → A,
          (mat(t * n₀ * (t * n)⁻¹) - 1) *ᵥ Pi.single (.inr (.inr a)) 1 - v ∈
            Submodule.span A (GramSize.splitFrameVec A ϱ κ '' Set.Iio (a : ℕ)) ∧
          ((u⁻¹ : Aˣ) : A) • v ∈ Γ.vecsOfSize j) :
    ∫⁻ n, Φ n ∂P.floorHeisenbergMeasure hT a ≤
      C * (P.plancherelConst / distribHaarChar A (ξ * u)) ^ Fintype.card (FreeIndex ι m) *
        floorModulus ϱ κ a u * (Γ.loss : ℝ≥0∞) ^ (100 * (ϱ + 1) * (i + j + 31)) *
        ∫⁻ σ in {σ | IsFloorNear F.box (a + 2) (σ * x)},
          ‖F.partialCorrelation (a + 2) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure (a + 1) := by
  -- Fix `n₀` in the support of `Φ`, write the element `h_centre` gives as `t r` with `t ∈ H_{a+1}`
  -- and `r ∈ 𝒩_a`, and substitute `n = r⁻¹ t⁻¹ ν t r n₀`.
  obtain h_zero | h_int := eq_or_ne (∫⁻ n, Φ n ∂P.floorHeisenbergMeasure hT a) 0
  · exact h_zero.trans_le zero_le
  obtain ⟨n₀, hn₀, hn₀_ne⟩ : ∃ n₀ ∈ floorUnipotent ϱ T a, Φ n₀ ≠ 0 := by
    by_contra! h
    exact h_int (by
      rw [lintegral_congr_ae ((P.ae_floorHeisenbergMeasure_mem_floorUnipotent hT a).mono h)]
      simp)
  obtain ⟨t₀, ht₀Q, ht₀H, q, hq, hx, h_close⟩ := h_centre n₀ (hΦ n₀ hn₀ hn₀_ne).1
  obtain ⟨t, ht, r, hr, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent hT ht₀Q ht₀H
  obtain ⟨pr, rfl⟩ := (P.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam hT a).1 hr
  obtain ⟨pz, rfl⟩ := (P.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam hT a).1 hn₀
  rw [← P.lintegral_floorHeisenbergMeasure_mul_conj_mul hT F.isUnit a ht (inv_mem hr)
    (mul_mem hr hn₀) Φ]
  -- the correlation at `n` is a Fourier transform on floor `a + 1` at the frequency `-ξ u*`
  set v₀ : BesselIndex ϱ κ → A := ((u⁻¹ : Aˣ) : A) • mat(t) *ᵥ (ext0 pz.1)
  have hΨ := ((hk.measurable_integral_ψ_mul_partialCorrelation a ((-ξ * star u : Aˣ) : A) t v₀ x
    y).eNorm.pow_const 2).const_mul C
  refine (Γ.lintegral_floorHeisenbergMeasure_le (j := j) a hΨ u fun p hp ↦ ?_).trans
    (hk.mul_setLIntegral_floorVolume_le Γ hl ht (q := t * _ * q)
      (by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem (mem_floorUnipotent.1 hr).2 hq)
      (by simpa only [mul_assoc] using hx) y ξ u v₀ C)
  have hn : (P.floorHeisenbergParam hT a pr)⁻¹ * (t⁻¹ * P.floorHeisenbergParam hT a p * t) *
      (P.floorHeisenbergParam hT a pr * P.floorHeisenbergParam hT a pz) ∈ floorUnipotent ϱ T a := by
    refine mul_mem (mul_mem (inv_mem hr) ?_) (mul_mem hr hn₀)
    simpa only [inv_inv] using
      conj_mem_floorUnipotent (inv_mem ht) (P.floorHeisenbergParam_mem_floorUnipotent hT a p)
  obtain ⟨hnS, hΦn⟩ := hΦ _ hn hp
  refine ⟨?_, hΦn.trans_eq ?_⟩
  · -- `t n₀ (t n)⁻¹ = ν_a(ω, β)⁻¹`
    obtain ⟨v, hv, hv_size⟩ := h_close _ hnS
    refine ⟨v, ?_, hv_size⟩
    have h_conj : t * P.floorHeisenbergParam hT a pr * P.floorHeisenbergParam hT a pz *
        (t * P.floorHeisenbergParam hT a pr * ((P.floorHeisenbergParam hT a pr)⁻¹ *
          (t⁻¹ * P.floorHeisenbergParam hT a p * t) *
            (P.floorHeisenbergParam hT a pr * P.floorHeisenbergParam hT a pz)))⁻¹ =
        (P.floorHeisenbergParam hT a p)⁻¹ := by
      group
    rw [h_conj, sub_mulVec, one_mulVec] at hv
    simpa only [floorSectionPoint_def, one_smul] using hv
  · rw [hk.partialCorrelation_conj_floorHeisenbergParam_eq_integral h_twist ht u p pr pz x y rfl]

end Parseval

end IsPairingKernel

end PlaceData

end TauCeti

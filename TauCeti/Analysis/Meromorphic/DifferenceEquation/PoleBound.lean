/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Admissible
public import TauCeti.LinearAlgebra.Matrix.LDU
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom

/-!
# Slope-pole-bounded block upper-unitriangular gauges

For `q, c : ℂˣ` and an integer slope function `μ : m → ℤ`, a matrix-valued function
`F : ℂ → Matrix m m ℂ` satisfies `TauCeti.HasSlopePoleBound q μ c F` if on
`admissibleDomain q c` it is block upper-unitriangular for `μ`, and for every positive-gap pair
`μ i < μ j`, multiplying `F z i j` by `Θ_q(z / c)^(μ j - μ i)` yields a function extending
holomorphically to `ℂˣ`.

For contracting `q` (`‖q‖ < 1`), this is equivalent to requiring block upper-unitriangularity on
`admissibleDomain q c`, entrywise meromorphicity on `ℂˣ`, entrywise analyticity on
`admissibleDomain q c`, and meromorphic order lower bounds `-(μ j - μ i)` on `ℂˣ` at all
positive-gap entries `μ i < μ j`; see
`hasSlopePoleBound_iff_blockUnitriangular_meromorphicOn_analyticOnNhd_le_meromorphicOrderAt`.
For any unit `q : ℂˣ`, `HasSlopePoleBound` depends only on the class of `c` in `ℂˣ / q^ℤ`
(`TauCeti.hasSlopePoleBound_iff_of_quotientGroup_mk_eq`) and, for finite `m`, is closed under
pointwise matrix multiplication and inversion (`TauCeti.HasSlopePoleBound.mul`,
`TauCeti.HasSlopePoleBound.inv`).

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Complex Filter Matrix Set Topology

namespace TauCeti

variable {m : Type*} [DecidableEq m]

/-- A matrix function `F : ℂ → Matrix m m ℂ` satisfies the slope pole bound for `(q, μ, c)` if
on `admissibleDomain q c` it is block upper-unitriangular for `μ`, and for every positive-gap
entry `μ i < μ j`, multiplying `F z i j` by `Θ_q(z / c)^(μ j - μ i)` yields a function extending
holomorphically to all of `ℂˣ`. -/
def HasSlopePoleBound (q : ℂˣ) (μ : m → ℤ) (c : ℂˣ) (F : ℂ → Matrix m m ℂ) : Prop :=
  (∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ) ∧
    ∀ i j, μ i < μ j → ∃ X : ℂ → ℂ, DifferentiableOn ℂ X {0}ᶜ ∧
      Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
        X (admissibleDomain (q : ℂ) (c : ℂ))

/-- Unfolding characterization of `HasSlopePoleBound`. -/
theorem hasSlopePoleBound_iff (q : ℂˣ) (μ : m → ℤ) (c : ℂˣ) (F : ℂ → Matrix m m ℂ) :
    HasSlopePoleBound q μ c F ↔
      (∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ) ∧
        ∀ i j, μ i < μ j → ∃ X : ℂ → ℂ, DifferentiableOn ℂ X {0}ᶜ ∧
          Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
            X (admissibleDomain (q : ℂ) (c : ℂ)) :=
  Iff.rfl

/-- A pole-bounded matrix function is block upper-unitriangular on `admissibleDomain q c`. -/
theorem HasSlopePoleBound.blockUnitriangular {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F)
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    (F z).BlockUnitriangular μ :=
  hF.1 z hz

/-- Every entry `F z i j` with `μ i ≤ μ j` of a pole-bounded matrix function has a holomorphic
extension of `Θ_q(z / c)^(μ j - μ i) * F z i j` to `ℂˣ`. -/
theorem HasSlopePoleBound.exists_differentiableOn_pow_mul {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F) {i j : m} (hij : μ i ≤ μ j) :
    ∃ X : ℂ → ℂ, DifferentiableOn ℂ X {0}ᶜ ∧
      Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
        X (admissibleDomain (q : ℂ) (c : ℂ)) := by
  rcases hij.lt_or_eq with hlt | heq
  · exact hF.2 i j hlt
  · refine ⟨fun _ ↦ (1 : Matrix m m ℂ) i j, differentiableOn_const _, fun z hz ↦ ?_⟩
    simp [show (μ j - μ i).toNat = 0 by omega, (hF.1 z hz).apply_of_eq heq]

/-- The constant identity matrix satisfies `HasSlopePoleBound` for every `(q, μ, c)`. -/
@[simp]
theorem hasSlopePoleBound_one (q : ℂˣ) (μ : m → ℤ) (c : ℂˣ) :
    HasSlopePoleBound q μ c (fun _ ↦ (1 : Matrix m m ℂ)) := by
  refine ⟨fun _ _ ↦ blockUnitriangular_one, fun i j hij ↦ ⟨fun _ ↦ 0, differentiableOn_const 0,
    fun z _ ↦ ?_⟩⟩
  have hne : i ≠ j := fun h ↦ hij.ne (congrArg μ h)
  simp [Matrix.one_apply_ne hne]

/-- Two matrix functions that agree on `admissibleDomain q c` satisfy `HasSlopePoleBound`
simultaneously. -/
theorem hasSlopePoleBound_congr {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {F G : ℂ → Matrix m m ℂ}
    (hFG : Set.EqOn F G (admissibleDomain (q : ℂ) (c : ℂ))) :
    HasSlopePoleBound q μ c F ↔ HasSlopePoleBound q μ c G := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ hFG hz ▸ h1 z hz, fun i j hij ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ (hFG hz).symm ▸ h1 z hz, fun i j hij ↦ ?_⟩⟩
  · obtain ⟨X, hXd, hXe⟩ := h2 i j hij
    exact ⟨X, hXd, fun z hz ↦ by dsimp only; rw [← hFG hz]; exact hXe hz⟩
  · obtain ⟨X, hXd, hXe⟩ := h2 i j hij
    exact ⟨X, hXd, fun z hz ↦ by dsimp only; rw [hFG hz]; exact hXe hz⟩

/-- Agreement on `admissibleDomain q c` preserves `HasSlopePoleBound`. -/
theorem HasSlopePoleBound.congr {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {F G : ℂ → Matrix m m ℂ}
    (hF : HasSlopePoleBound q μ c F) (hFG : Set.EqOn F G (admissibleDomain (q : ℂ) (c : ℂ))) :
    HasSlopePoleBound q μ c G :=
  (hasSlopePoleBound_congr hFG).mp hF

omit [DecidableEq m] in
private theorem eqOn_div_of_eqOn_pow_mul {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {F : ℂ → Matrix m m ℂ}
    {i j : m} {X : ℂ → ℂ}
    (hXe : Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
      X (admissibleDomain (q : ℂ) (c : ℂ))) :
    Set.EqOn (fun z ↦ F z i j)
      (fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat)
      (admissibleDomain (q : ℂ) (c : ℂ)) :=
  fun _ hz ↦ by
    dsimp only
    rw [← hXe hz, mul_div_cancel_left₀ _ (pow_ne_zero _ ((mem_admissibleDomain_iff _ _ _).mp hz).2)]

/-- For contracting `q`, every entry of a pole-bounded matrix function is meromorphic on `ℂˣ`. -/
theorem HasSlopePoleBound.meromorphicOn {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F) (i j : m) :
    MeromorphicOn (fun z ↦ F z i j) {0}ᶜ := by
  intro z₀ (hz₀ : z₀ ≠ 0)
  rcases le_or_gt (μ j) (μ i) with hle | hlt
  · have hev : (fun z ↦ F z i j) =ᶠ[𝓝[≠] z₀] fun _ ↦ (1 : Matrix m m ℂ) i j := by
      filter_upwards [admissibleDomain_mem_nhdsNE hq (Units.ne_zero c) hz₀] with z hz
      exact blockUnitriangular_iff_forall_le.mp (hF.1 z hz) i j hle
    exact (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (1 : Matrix m m ℂ) i j) z₀).meromorphicAt.congr
      hev.symm
  · obtain ⟨X, hXd, hXe⟩ := hF.2 i j hlt
    have hev : (fun z ↦ F z i j) =ᶠ[𝓝[≠] z₀]
        fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat :=
      Filter.mem_of_superset (admissibleDomain_mem_nhdsNE hq (Units.ne_zero c) hz₀)
        (eqOn_div_of_eqOn_pow_mul hXe)
    have hXana := hXd.analyticOnNhd isOpen_compl_singleton z₀ hz₀
    have hθana := (analyticAt_multTheta_div hq (Units.ne_zero c) hz₀).pow (μ j - μ i).toNat
    exact (hXana.meromorphicAt.div hθana.meromorphicAt).congr hev.symm

/-- For contracting `q`, every entry of a pole-bounded matrix function is complex analytic on
`admissibleDomain q c`. -/
theorem HasSlopePoleBound.analyticOnNhd {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F) (i j : m) :
    AnalyticOnNhd ℂ (fun z ↦ F z i j) (admissibleDomain (q : ℂ) (c : ℂ)) := by
  intro z₀ hz₀
  rcases le_or_gt (μ j) (μ i) with hle | hlt
  · refine (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (1 : Matrix m m ℂ) i j) z₀).congr ?_
    filter_upwards [(isOpen_admissibleDomain hq (Units.ne_zero c)).mem_nhds hz₀] with z hz
    exact (blockUnitriangular_iff_forall_le.mp (hF.1 z hz) i j hle).symm
  · obtain ⟨X, hXd, hXe⟩ := hF.2 i j hlt
    have hana : AnalyticAt ℂ (fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat) z₀ :=
      have hz₀' := (mem_admissibleDomain_iff _ _ _).mp hz₀
      (hXd.analyticOnNhd isOpen_compl_singleton z₀ hz₀'.1).div
        ((analyticAt_multTheta_div hq (Units.ne_zero c) hz₀'.1).pow _) (pow_ne_zero _ hz₀'.2)
    refine hana.congr ?_
    filter_upwards [(isOpen_admissibleDomain hq (Units.ne_zero c)).mem_nhds hz₀] with z hz
    exact (eqOn_div_of_eqOn_pow_mul hXe hz).symm

/-- For contracting `q` and positive slope gap `μ i < μ j`, the meromorphic order of `F z i j`
at every `z₀ ≠ 0` is at least `-(μ j - μ i)`. -/
theorem HasSlopePoleBound.le_meromorphicOrderAt {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ}
    {c : ℂˣ} {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F)
    {i j : m} (hij : μ i < μ j) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (-((μ j - μ i) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ F z i j) z₀ := by
  obtain ⟨X, hXd, hXe⟩ := hF.2 i j hij
  let d := (μ j - μ i).toNat
  have hdz : (d : ℤ) = μ j - μ i := Int.toNat_of_nonneg (by omega)
  have hXana := hXd.analyticOnNhd isOpen_compl_singleton z₀ hz₀
  have hθana := analyticAt_multTheta_div hq (Units.ne_zero c) hz₀
  have hev : (fun z ↦ F z i j) =ᶠ[𝓝[≠] z₀] fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ d := by
    filter_upwards [admissibleDomain_mem_nhdsNE hq (Units.ne_zero c) hz₀] with z hz
    exact eqOn_div_of_eqOn_pow_mul hXe hz
  have hdiv : meromorphicOrderAt (fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ d) z₀ =
      meromorphicOrderAt X z₀ - meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c) ^ d) z₀ :=
    meromorphicOrderAt_div hXana.meromorphicAt (hθana.pow d).meromorphicAt
  have hpow : meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c) ^ d) z₀ =
      (d : WithTop ℤ) * meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c)) z₀ :=
    meromorphicOrderAt_pow hθana.meromorphicAt
  rw [meromorphicOrderAt_congr hev, hdiv, hpow,
    meromorphicOrderAt_multTheta_div hq (Units.ne_zero c) hz₀]
  have hX0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt X z₀ := hXana.meromorphicOrderAt_nonneg
  induction hX : meromorphicOrderAt X z₀ using WithTop.recTopCoe with
  | top => split_ifs <;> simp
  | coe n =>
    rw [hX] at hX0
    have hn : 0 ≤ n := WithTop.coe_le_coe.mp hX0
    split_ifs
    · rw [← WithTop.coe_natCast, hdz]; norm_cast; omega
    · rw [← WithTop.coe_natCast, hdz]; norm_cast; omega

/-- For contracting `q`, a function `F` that is block upper-unitriangular on `admissibleDomain q c`,
entrywise meromorphic on `ℂˣ`, analytic on `admissibleDomain q c`, and of meromorphic order at
least `-(μ j - μ i)` at every positive-gap entry `μ i < μ j` satisfies `HasSlopePoleBound`. -/
theorem hasSlopePoleBound_of_meromorphicOn {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix m m ℂ}
    (h1 : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ)
    (h2 : ∀ i j, MeromorphicOn (fun z ↦ F z i j) {0}ᶜ)
    (h3 : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) (admissibleDomain (q : ℂ) (c : ℂ)))
    (h4 : ∀ i j, μ i < μ j → ∀ z₀ ≠ 0,
      (-((μ j - μ i) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ F z i j) z₀) :
    HasSlopePoleBound q μ c F := by
  refine ⟨h1, fun i j hij ↦ ?_⟩
  let d := (μ j - μ i).toNat
  have hdz : (d : ℤ) = μ j - μ i := Int.toNat_of_nonneg (by omega)
  let g : ℂ → ℂ := fun z ↦ multTheta (q : ℂ) (z / c) ^ d * F z i j
  have hg_mer : MeromorphicOn g {0}ᶜ := fun z₀ hz₀ ↦
    ((analyticAt_multTheta_div hq (Units.ne_zero c) hz₀).pow d).meromorphicAt.mul (h2 i j z₀ hz₀)
  have hg_div : 0 ≤ MeromorphicOn.divisor g {0}ᶜ := fun z₀ ↦ by
    by_cases hz₀ : z₀ ∈ ({0}ᶜ : Set ℂ)
    · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, hg_mer, hz₀,
        MeromorphicOn.divisor_apply, WithTop.untop₀_nonneg]
      have hθm := (analyticAt_multTheta_div hq (Units.ne_zero c) hz₀).meromorphicAt
      have hmul : meromorphicOrderAt g z₀ =
          meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c) ^ d) z₀ +
            meromorphicOrderAt (fun z ↦ F z i j) z₀ :=
        meromorphicOrderAt_mul (hθm.pow d) (h2 i j z₀ hz₀)
      have hpow : meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c) ^ d) z₀ =
          (d : ℤ) * meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c)) z₀ :=
        meromorphicOrderAt_pow hθm
      rw [hmul, hpow, meromorphicOrderAt_multTheta_div hq (Units.ne_zero c) hz₀]
      by_cases hθ0 : ∃ k : ℤ, z₀ / (c : ℂ) = -((q : ℂ) ^ k)
      · simp only [hθ0, ↓reduceIte]
        have hsum := add_le_add_left (h4 i j hij z₀ hz₀) ((μ j - μ i : ℤ) : WithTop ℤ)
        have hzero : (-((μ j - μ i : ℤ) : WithTop ℤ) + ((μ j - μ i : ℤ) : WithTop ℤ)) = 0 := by
          norm_cast; ring
        rw [hzero] at hsum
        simpa [← WithTop.coe_natCast, ← WithTop.coe_mul, hdz, mul_one, add_comm] using hsum
      · have hz_adm : z₀ ∈ admissibleDomain (q : ℂ) (c : ℂ) :=
          (mem_admissibleDomain_iff _ _ _).mpr ⟨hz₀, multTheta_ne_zero hq (not_exists.mp hθ0)⟩
        simpa [hθ0] using (h3 i j z₀ hz_adm).meromorphicOrderAt_nonneg
    · simp [hz₀]
  have hnf_div : 0 ≤ MeromorphicOn.divisor (toMeromorphicNFOn g {0}ᶜ) {0}ᶜ := by
    rwa [hg_mer.divisor_of_toMeromorphicNFOn]
  refine ⟨toMeromorphicNFOn g {0}ᶜ,
    ((meromorphicNFOn_toMeromorphicNFOn g {0}ᶜ).divisor_nonneg_iff_analyticOnNhd.mp
      hnf_div).differentiableOn, fun z hz ↦ ?_⟩
  have hz' := (mem_admissibleDomain_iff _ _ _).mp hz
  have hg_ana : AnalyticAt ℂ g z :=
    ((analyticAt_multTheta_div hq (Units.ne_zero c) hz'.1).pow d).mul (h3 i j z hz)
  exact ((toMeromorphicNFOn_eq_toMeromorphicNFAt hg_mer hz'.1).trans
    (congrFun (toMeromorphicNFAt_eq_self.mpr hg_ana.meromorphicNFAt) z)).symm

/-- For contracting `q`, `HasSlopePoleBound q μ c F` is equivalent to block upper-unitriangularity
on `admissibleDomain q c`, entrywise meromorphicity on `ℂˣ`, analyticity on `admissibleDomain q c`,
and meromorphic order lower bounds `-(μ j - μ i)` on `ℂˣ` at all positive-gap entries
`μ i < μ j`. -/
theorem hasSlopePoleBound_iff_blockUnitriangular_meromorphicOn_analyticOnNhd_le_meromorphicOrderAt
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (μ : m → ℤ) (c : ℂˣ) (F : ℂ → Matrix m m ℂ) :
    HasSlopePoleBound q μ c F ↔
      (∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ) ∧
      (∀ i j, MeromorphicOn (fun z ↦ F z i j) {0}ᶜ) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) (admissibleDomain (q : ℂ) (c : ℂ))) ∧
      (∀ i j, μ i < μ j → ∀ z₀ ≠ 0,
        (-((μ j - μ i) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ F z i j) z₀) :=
  ⟨fun h ↦ ⟨h.1, h.meromorphicOn hq, h.analyticOnNhd hq,
      fun _ _ hij _ hz₀ ↦ h.le_meromorphicOrderAt hq hij hz₀⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ hasSlopePoleBound_of_meromorphicOn hq h1 h2 h3 h4⟩

private theorem HasSlopePoleBound.exists_blockUnitriangular_differentiableOn [Fintype m]
    {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F) :
    ∃ H : ℂ → Matrix m m ℂ,
      (∀ z, (H z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) ∧
      ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
        H z = diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ (-μ i)) * F z *
          diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i) := by
  classical
  choose X hXd hXe using fun i j (hij : μ i < μ j) ↦ hF.2 i j hij
  let H (z : ℂ) : Matrix m m ℂ :=
    Matrix.of fun i j ↦ if hij : μ i < μ j then X i j hij z else (1 : Matrix m m ℂ) i j
  refine ⟨H, fun z ↦ blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ by
      simp [H, hij],
    fun i j ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hij : μ i < μ j
    · simp [H, hij, hXd i j hij]
    · simp [H, hij, differentiableOn_const]
  · ext i j
    simp only [H, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hθ : multTheta (q : ℂ) (z / c) ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).2
    rcases lt_or_ge (μ i) (μ j) with hij | hij
    · have hXe' := hXe i j hij hz
      dsimp only at hXe'
      simp only [hij, ↓reduceDIte]
      rw [← hXe', mul_right_comm, ← zpow_add₀ hθ,
        show -μ i + μ j = ((μ j - μ i).toNat : ℤ) by omega, zpow_natCast]
    · simp only [hij.not_gt, ↓reduceDIte]
      rw [blockUnitriangular_iff_forall_le.mp (hF.1 z hz) i j hij]
      by_cases heq : i = j
      · subst heq; simp [_root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hθ)]
      · simp [Matrix.one_apply_ne heq]

private theorem hasSlopePoleBound_of_exists_conj_diagonal [Fintype m]
    {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {F H : ℂ → Matrix m m ℂ}
    (hF : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ)
    (hHdiff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ)
    (hHeq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      H z = diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ (-μ i)) * F z *
        diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i)) :
    HasSlopePoleBound q μ c F := by
  refine ⟨hF, fun i j hij ↦ ⟨fun z ↦ H z i j, hHdiff i j, fun z hz ↦ ?_⟩⟩
  dsimp only
  have hθ : multTheta (q : ℂ) (z / c) ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).2
  rw [hHeq z hz, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
    ← zpow_add₀ hθ, show -μ i + μ j = ((μ j - μ i).toNat : ℤ) by omega, zpow_natCast]

private theorem diagonal_mul_diagonal_zpow [Fintype m] {q c z : ℂ} (hθ : multTheta q (z / c) ≠ 0)
    (μ : m → ℤ) :
    diagonal (fun i ↦ multTheta q (z / c) ^ μ i) *
      diagonal (fun i ↦ multTheta q (z / c) ^ (-μ i)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [_root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hθ)]
  · simp [Matrix.diagonal_apply_ne, h]

private theorem diagonal_neg_mul_diagonal_zpow [Fintype m] {q c z : ℂ}
    (hθ : multTheta q (z / c) ≠ 0) (μ : m → ℤ) :
    diagonal (fun i ↦ multTheta q (z / c) ^ (-μ i)) *
      diagonal (fun i ↦ multTheta q (z / c) ^ μ i) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [_root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hθ)]
  · simp [Matrix.diagonal_apply_ne, h]

/-- Product of two pole-bounded block upper-unitriangular matrices satisfies the same pole bound. -/
theorem HasSlopePoleBound.mul [Fintype m]
    {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {F G : ℂ → Matrix m m ℂ}
    (hF : HasSlopePoleBound q μ c F) (hG : HasSlopePoleBound q μ c G) :
    HasSlopePoleBound q μ c (fun z ↦ F z * G z) := by
  obtain ⟨HF, _, hHFdiff, hHFeq⟩ := hF.exists_blockUnitriangular_differentiableOn
  obtain ⟨HG, _, hHGdiff, hHGeq⟩ := hG.exists_blockUnitriangular_differentiableOn
  refine hasSlopePoleBound_of_exists_conj_diagonal (H := fun z ↦ HF z * HG z)
    (fun z hz ↦ (hF.1 z hz).mul (hG.1 z hz)) (fun i j z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact (AnalyticAt.matrix_mul_apply
      (fun a b ↦ hHFdiff a b |>.analyticOnNhd isOpen_compl_singleton z hz)
      (fun a b ↦ hHGdiff a b |>.analyticOnNhd isOpen_compl_singleton z hz) i j).differentiableAt
      |>.differentiableWithinAt
  · have hθ : multTheta (q : ℂ) (z / c) ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).2
    simp only [hHFeq z hz, hHGeq z hz, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i))
        (diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ (-μ i))),
      diagonal_mul_diagonal_zpow hθ μ, Matrix.one_mul]

/-- The pointwise inverse of a pole-bounded block upper-unitriangular matrix satisfies the same
pole bound. -/
theorem HasSlopePoleBound.inv [Fintype m]
    {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F) :
    HasSlopePoleBound q μ c (fun z ↦ (F z)⁻¹) := by
  obtain ⟨HF, hHFbu, hHFdiff, hHFeq⟩ := hF.exists_blockUnitriangular_differentiableOn
  refine hasSlopePoleBound_of_exists_conj_diagonal (H := fun z ↦ (HF z)⁻¹)
    (fun z hz ↦ (hF.1 z hz).inv) (fun i j z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hdet : (HF z).det ≠ 0 := (hHFbu z).det_eq_one ▸ one_ne_zero
    exact (AnalyticAt.matrix_inv_apply
      (fun a b ↦ (hHFdiff a b).analyticOnNhd isOpen_compl_singleton z hz) hdet i j)
      |>.differentiableAt.differentiableWithinAt
  · refine Matrix.inv_eq_right_inv ?_
    have hθ : multTheta (q : ℂ) (z / c) ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).2
    simp only [hHFeq z hz, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i))
        (diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ (-μ i))),
      diagonal_mul_diagonal_zpow hθ μ, Matrix.one_mul,
      ← Matrix.mul_assoc (F z) (F z)⁻¹, mul_nonsing_inv (F z) (hF.1 z hz).isUnit_det,
      Matrix.one_mul, diagonal_neg_mul_diagonal_zpow hθ μ]

private theorem HasSlopePoleBound.of_quotientGroup_mk_eq
    {q : ℂˣ} {μ : m → ℤ} {c₁ c₂ : ℂˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂)
    {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c₁ F) :
    HasSlopePoleBound q μ c₂ F := by
  have hadm : admissibleDomain (q : ℂ) (c₁ : ℂ) = admissibleDomain (q : ℂ) (c₂ : ℂ) :=
    admissibleDomain_eq_of_quotientGroup_mk_eq hmk
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_eq_mk_zpowers_iff.mp hmk.symm
  let φ : ℂ → ℂ := fun z ↦ (q : ℂ) ^ (-((-k) * (-k - 1) / 2)) * (z / c₁) ^ k
  have hφ_diff : DifferentiableOn ℂ φ {0}ᶜ :=
    (DifferentiableOn.const_mul
      ((differentiableOn_id.div_const _).zpow (Or.inl fun _ hz ↦ div_ne_zero hz (Units.ne_zero c₁)))
      _)
  refine ⟨fun z hz ↦ hF.1 z (hadm ▸ hz), fun i j hij ↦ ?_⟩
  obtain ⟨X, hXd, hXe⟩ := hF.2 i j hij
  refine ⟨fun z ↦ φ z ^ (μ j - μ i).toNat * X z, (hφ_diff.pow _).mul hXd, fun z hz ↦ ?_⟩
  have hz₁ : z ∈ admissibleDomain (q : ℂ) (c₁ : ℂ) := hadm ▸ hz
  have hz₁' := (mem_admissibleDomain_iff _ _ _).mp hz₁
  have hdiv : z / ((q ^ k * c₁ : ℂˣ) : ℂ) = (q : ℂ) ^ (-k) * (z / (c₁ : ℂ)) := by
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, _root_.zpow_neg]
    field_simp [Units.ne_zero c₁, zpow_ne_zero k (Units.ne_zero q)]
  have hθ : multTheta (q : ℂ) (z / ((q ^ k * c₁ : ℂˣ) : ℂ)) =
      φ z * multTheta (q : ℂ) (z / (c₁ : ℂ)) := by
    rw [hdiv, multTheta_zpow_mul (Units.ne_zero q) (div_ne_zero hz₁'.1 (Units.ne_zero c₁)) (-k),
      neg_neg]
  have hXe' := hXe hz₁
  dsimp only at hXe' ⊢
  rw [hθ, mul_pow, mul_assoc, hXe']

/-- `HasSlopePoleBound` depends only on the class of `c` in `ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem hasSlopePoleBound_iff_of_quotientGroup_mk_eq
    {q : ℂˣ} (μ : m → ℤ) {c₁ c₂ : ℂˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂)
    (F : ℂ → Matrix m m ℂ) :
    HasSlopePoleBound q μ c₁ F ↔ HasSlopePoleBound q μ c₂ F :=
  ⟨fun h ↦ h.of_quotientGroup_mk_eq hmk, fun h ↦ h.of_quotientGroup_mk_eq hmk.symm⟩

end TauCeti

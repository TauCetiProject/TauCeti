/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.Analysis.SpecialFunctions.MultiplicativeTheta
public import TauCeti.LinearAlgebra.Matrix.LDU
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import TauCeti.LinearAlgebra.Matrix.SylvesterMap

/-!
# Admissible directions, single-block q-difference solver, and slope pole bounds

For a contracting complex unit `q` (`0 < ‖q‖ < 1`), integral slopes `μ : ι → ℤ`, and invertible
constant matrices `C i`, a direction `c ∈ ℂˣ` is *admissible* (`IsAdmissibleDirection`) when
`c^(μ j - μ i) * α ∉ q^ℤ * β` for all `i, j` with `μ i < μ j`, `α ∈ σ(C i)`, and `β ∈ σ(C j)`.
Because `ℂˣ / q^ℤ` has finite fibres under nonzero power maps, the forbidden directions form a
finite subset of `ℂˣ / q^ℤ` (`finite_forbiddenDirections`).

Along any direction `c`, we introduce the open `q`-invariant domain `admissibleDomain q c`
(`ℂˣ \ (-c * q^ℤ)`), solve the single-block holomorphic difference equation
`X(qz) B - A X(z) = Y(z)` on `ℂˣ` under nonresonance
(`eqOn_of_differentiableOn_rescale_mul_sub_mul_eq`,
`exists_differentiableOn_rescale_mul_sub_mul_eq`), and define `HasSlopePoleBound` for block
upper-unitriangular matrix functions whose superdiagonal `(i, j)` blocks have poles only on
`-c * q^ℤ` of order at most `μ j - μ i`. These pole-bounded gauges are closed under products
and pointwise inversion (`HasSlopePoleBound.mul`, `HasSlopePoleBound.inv`).

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Complex Filter Matrix Metric Set Topology
open scoped Pointwise

namespace TauCeti

/-! ### Admissible and forbidden directions -/

section Admissible

variable {ι : Type*} {r : ι → Type*}

/-- A direction `c ∈ ℂˣ` is admissible for `(q, μ, C)` if `c^(μ j - μ i) α ∉ q^ℤ * β` whenever
`μ i < μ j`, `α ∈ σ(C i)`, and `β ∈ σ(C j)`. -/
def IsAdmissibleDirection [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : ℂˣ) (μ : ι → ℤ) (C : ∀ i, Matrix (r i) (r i) ℂ) (c : ℂˣ) : Prop :=
  ∀ i j, μ i < μ j → ∀ α ∈ spectrum ℂ (C i), ∀ β ∈ spectrum ℂ (C j), ∀ k : ℤ,
    (c : ℂ) ^ (μ j - μ i) * α ≠ (q : ℂ) ^ k * β

theorem isAdmissibleDirection_iff_of_quotientGroup_mk_eq
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) ℂ} {c₁ c₂ : ℂˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂) :
    IsAdmissibleDirection q μ C c₁ ↔ IsAdmissibleDirection q μ C c₂ := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp hmk)
  have hc₂ : (c₂ : ℂ) = (c₁ : ℂ) * (q : ℂ) ^ m := by
    have h := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (eq_mul_of_inv_mul_eq hm.symm)
    simpa [mul_comm] using h
  have hshift (c : ℂˣ) (k : ℤ) (i j : ι) (α β : ℂ) :
      ((c : ℂ) * (q : ℂ) ^ m) ^ (μ j - μ i) * α = (q : ℂ) ^ k * β ↔
        (c : ℂ) ^ (μ j - μ i) * α = (q : ℂ) ^ (k - m * (μ j - μ i)) * β := by
    rw [mul_zpow, zpow_sub₀ (Units.ne_zero q), _root_.zpow_mul, mul_right_comm, div_mul_eq_mul_div]
    have hqpow : ((q : ℂ) ^ m) ^ (μ j - μ i) ≠ 0 :=
      zpow_ne_zero _ (zpow_ne_zero _ (Units.ne_zero q))
    rw [← eq_div_iff hqpow]
  simp only [IsAdmissibleDirection, hc₂, ne_eq]
  exact ⟨fun h i j hij α hα β hβ k heq ↦
      h i j hij α hα β hβ _ ((hshift c₁ k i j α β).mp heq),
    fun h i j hij α hα β hβ k heq ↦
      h i j hij α hα β hβ (k + m * (μ j - μ i))
        ((hshift c₁ (k + m * (μ j - μ i)) i j α β).mpr (by simpa [add_sub_cancel_right] using heq))⟩

/-- The set of non-admissible directions in the multiplicative elliptic quotient `ℂˣ / q^ℤ`. -/
def forbiddenDirections [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : ℂˣ) (μ : ι → ℤ) (C : ∀ i, Matrix (r i) (r i) ℂ) :
    Set (ℂˣ ⧸ Subgroup.zpowers q) :=
  {x | ∃ c : ℂˣ, QuotientGroup.mk c = x ∧ ¬ IsAdmissibleDirection q μ C c}

theorem mem_forbiddenDirections_iff [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) ℂ} {c : ℂˣ} :
    QuotientGroup.mk (s := Subgroup.zpowers q) c ∈ forbiddenDirections q μ C ↔
      ¬ IsAdmissibleDirection q μ C c :=
  ⟨fun ⟨_, hmk, hc'⟩ ↦ mt (isAdmissibleDirection_iff_of_quotientGroup_mk_eq hmk).mpr hc',
    fun hc ↦ ⟨c, rfl, hc⟩⟩

theorem mk_notMem_forbiddenDirections_iff [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) ℂ} {c : ℂˣ} :
    QuotientGroup.mk (s := Subgroup.zpowers q) c ∉ forbiddenDirections q μ C ↔
      IsAdmissibleDirection q μ C c := by
  rw [mem_forbiddenDirections_iff, not_not]

private theorem pow_quotient_eq_iff_exists_zpow {q c u : ℂˣ} (d : ℕ) :
    (QuotientGroup.mk (s := Subgroup.zpowers q) c) ^ d = QuotientGroup.mk u ↔
      ∃ k : ℤ, (c : ℂ) ^ (d : ℤ) = (q : ℂ) ^ k * (u : ℂ) := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_iff_div_mem]
  simp only [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, Units.ext ?_⟩⟩
  · have h := congrArg (fun x : ℂˣ ↦ (x : ℂ)) hk
    simp only [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      zpow_natCast] at h ⊢
    exact (eq_div_iff (Units.ne_zero u)).mp h |>.symm
  · simp only [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      zpow_natCast] at hk ⊢
    exact (eq_div_iff (Units.ne_zero u)).mpr hk.symm

private theorem finite_pair_forbidden [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : ℂˣ) (μ : ι → ℤ) {C : ∀ i, Matrix (r i) (r i) ℂ} (hC : ∀ i, IsUnit (C i)) (i j : ι) :
    {x : ℂˣ ⧸ Subgroup.zpowers q | ∃ c : ℂˣ, QuotientGroup.mk c = x ∧
      ∃ α ∈ spectrum ℂ (C i), ∃ β ∈ spectrum ℂ (C j), ∃ k : ℤ,
        μ i < μ j ∧ (c : ℂ) ^ (μ j - μ i) * α = (q : ℂ) ^ k * β}.Finite := by
  by_cases hij : μ i < μ j
  · let d : ℕ := (μ j - μ i).toNat
    have hd : d ≠ 0 := by omega
    have hdz : (d : ℤ) = μ j - μ i := Int.toNat_of_nonneg (by omega)
    have hroot : {u : ℂˣ | u ^ d = 1}.Finite := by
      have := NeZero.mk hd
      exact Set.finite_coe_iff.mp <| Finite.of_equiv (rootsOfUnity d ℂ)
        ⟨fun u ↦ ⟨u.val, u.property⟩, fun u ↦ ⟨u.val, u.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hfib (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) :
        {x : ℂˣ ⧸ Subgroup.zpowers q | ∃ c : ℂˣ, QuotientGroup.mk c = x ∧
          ∃ k : ℤ, (c : ℂ) ^ (μ j - μ i) * α = (q : ℂ) ^ k * β}.Finite := by
      refine (QuotientGroup.finite_preimage_powMonoidHom_quotient_zpowers q hd hroot
        (QuotientGroup.mk (Units.mk0 (β / α) (div_ne_zero hβ hα)))).subset ?_
      rintro x ⟨c, rfl, k, hk⟩
      change (QuotientGroup.mk (s := Subgroup.zpowers q) c) ^ d =
        QuotientGroup.mk (Units.mk0 (β / α) (div_ne_zero hβ hα))
      rw [pow_quotient_eq_iff_exists_zpow]
      refine ⟨k, ?_⟩
      rw [hdz, Units.val_mk0, mul_div_assoc', ← hk, mul_div_cancel_right₀ _ hα]
    refine (((Matrix.finite_spectrum (C i)).biUnion fun α hα ↦
      (Matrix.finite_spectrum (C j)).biUnion fun β hβ ↦
        hfib α β (fun h0 ↦ spectrum.zero_notMem ℂ (hC i) (h0 ▸ hα))
          (fun h0 ↦ spectrum.zero_notMem ℂ (hC j) (h0 ▸ hβ)))).subset ?_
    rintro x ⟨c, rfl, α, hα, β, hβ, k, _, hk⟩
    exact Set.mem_biUnion hα (Set.mem_biUnion hβ ⟨c, rfl, k, hk⟩)
  · exact Set.finite_empty.subset fun x ⟨_, _, _, _, _, _, _, hij', _⟩ ↦ hij hij'

/-- When every `C i` is invertible and `ι` is finite, there are only finitely many forbidden
directions in `ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem finite_forbiddenDirections [Finite ι] [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : ℂˣ) (μ : ι → ℤ) {C : ∀ i, Matrix (r i) (r i) ℂ} (hC : ∀ i, IsUnit (C i)) :
    (forbiddenDirections q μ C).Finite := by
  have := Fintype.ofFinite ι
  refine ((Set.finite_univ.biUnion fun i _ ↦ Set.finite_univ.biUnion fun j _ ↦
    finite_pair_forbidden q μ hC i j)).subset ?_
  rintro x ⟨c, rfl, hc⟩
  simp only [IsAdmissibleDirection, not_forall, not_ne_iff] at hc
  obtain ⟨i, j, hij, α, hα, β, hβ, k, hk⟩ := hc
  exact Set.mem_biUnion (Set.mem_univ i)
    (Set.mem_biUnion (Set.mem_univ j) ⟨c, rfl, α, hα, β, hβ, k, hij, hk⟩)

/-- The open `q`-invariant domain `ℂˣ \ (-c * q^ℤ)` on which meromorphic summation is
holomorphic. -/
def admissibleDomain (q c : ℂ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ multTheta q (z / c) ≠ 0}

@[simp]
theorem mem_admissibleDomain_iff (q c z : ℂ) :
    z ∈ admissibleDomain q c ↔ z ≠ 0 ∧ multTheta q (z / c) ≠ 0 :=
  Iff.rfl

private theorem analyticAt_multTheta_div {q : ℂ} (hq : ‖q‖ < 1) {c z : ℂ} (hc : c ≠ 0)
    (hz : z ≠ 0) : AnalyticAt ℂ (fun w ↦ multTheta q (w / c)) z :=
  (AnalyticAt.comp (analyticOnNhd_multTheta hq (z / c) (div_ne_zero hz hc))
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ w / c) z) :
    AnalyticAt ℂ (multTheta q ∘ fun w : ℂ ↦ w / c) z)

theorem isOpen_admissibleDomain {q c : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) :
    IsOpen (admissibleDomain q c) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  have hne : ∀ᶠ w in 𝓝 z, multTheta q (w / c) ≠ 0 :=
    (analyticAt_multTheta_div hq hc hz.1).continuousAt.eventually_ne hz.2
  filter_upwards [isOpen_compl_singleton.mem_nhds hz.1, hne] with w hw1 hw2
  exact ⟨hw1, hw2⟩

theorem admissibleDomain_mul_left_iff {q c z : ℂ} (hq₀ : q ≠ 0) (hc : c ≠ 0) :
    q * z ∈ admissibleDomain q c ↔ z ∈ admissibleDomain q c := by
  simp only [mem_admissibleDomain_iff, mul_ne_zero_iff]
  refine ⟨fun ⟨hqz, hθ⟩ ↦ ⟨hqz.2, ?_⟩, fun ⟨hz, hθ⟩ ↦ ⟨⟨hq₀, hz⟩, ?_⟩⟩
  · rw [mul_div_assoc, multTheta_mul_left hq₀ (div_ne_zero hqz.2 hc), mul_ne_zero_iff] at hθ
    exact hθ.2
  · rw [mul_div_assoc, multTheta_mul_left hq₀ (div_ne_zero hz hc), mul_ne_zero_iff]
    exact ⟨inv_ne_zero (div_ne_zero hz hc), hθ⟩

theorem admissibleDomain_eq_of_quotientGroup_mk_eq {q : ℂˣ} {c₁ c₂ : ℂˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂) :
    admissibleDomain (q : ℂ) (c₁ : ℂ) = admissibleDomain (q : ℂ) (c₂ : ℂ) := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp hmk)
  have hc₂ : (c₂ : ℂ) = (q : ℂ) ^ m * (c₁ : ℂ) := by
    have h := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (eq_mul_of_inv_mul_eq hm.symm)
    simpa [mul_comm] using h
  ext z
  simp only [mem_admissibleDomain_iff, and_congr_right_iff]
  intro hz
  have hdiv : z / (c₂ : ℂ) = (q : ℂ) ^ (-m) * (z / (c₁ : ℂ)) := by
    rw [hc₂, _root_.zpow_neg]
    field_simp [Units.ne_zero c₁, zpow_ne_zero m (Units.ne_zero q)]
  rw [hdiv, multTheta_zpow_mul (Units.ne_zero q) (div_ne_zero hz (Units.ne_zero c₁)) (-m),
    mul_ne_zero_iff, mul_ne_zero_iff]
  simp [zpow_ne_zero _ (Units.ne_zero q), zpow_ne_zero m (div_ne_zero hz (Units.ne_zero c₁))]

theorem admissibleDomain_mem_nhdsWithin_ne {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ} (hc : c ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    admissibleDomain q c ∈ 𝓝[≠] z₀ := by
  let g : ℂ → ℂ := fun z ↦ multTheta q (z / c)
  have hg_ana : AnalyticAt ℂ g z₀ := analyticAt_multTheta_div hq hc hz₀
  have hg_ord : meromorphicOrderAt g z₀ ≠ ⊤ := by
    have hcomp : meromorphicOrderAt g z₀ = meromorphicOrderAt (multTheta q) (z₀ / c) :=
      meromorphicOrderAt_comp_of_deriv_ne_zero
        (by fun_prop) (by simpa [g, div_eq_mul_inv] using inv_ne_zero hc)
    rw [hcomp, meromorphicOrderAt_multTheta hq (div_ne_zero hz₀ hc)]
    exact WithTop.coe_ne_top
  filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz₀),
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hg_ana.meromorphicAt).mp hg_ord]
    with z hz₁ hz₂
  exact ⟨hz₁, hz₂⟩

end Admissible

/-! ### Single-block holomorphic difference equation on `ℂˣ` -/

section BlockEquation

/-- The linear operator `X ↦ q^k * X * B - A * X` on `m × n` matrices over `ℂ`. -/
def blockCoeffOp {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) :
    Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ :=
  (q : ℂ) ^ k • _root_.mulRightLinearMap m ℂ B - _root_.mulLeftLinearMap n ℂ A

@[simp]
theorem blockCoeffOp_apply {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) (X : Matrix m n ℂ) :
    blockCoeffOp q A B k X = (q : ℂ) ^ k • (X * B) - A * X := by
  simp [blockCoeffOp]

theorem bijective_blockCoeffOp_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) :
    Function.Bijective (blockCoeffOp q A B k) ↔
      ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, (q : ℂ) ^ k * β ≠ α := by
  have heq : blockCoeffOp q A B k = -Matrix.sylvesterMap A ((q : ℂ) ^ k • B) := by
    ext X i j
    simp [blockCoeffOp, Matrix.sylvesterMap_apply, Matrix.mul_smul, smul_eq_mul]
  have hneg : Function.Bijective (-Matrix.sylvesterMap A ((q : ℂ) ^ k • B)) ↔
      Function.Bijective (Matrix.sylvesterMap A ((q : ℂ) ^ k • B)) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y h ↦ h1 (by simp [h]), fun y ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun x y h ↦ h1 (neg_inj.mp (by simpa using h)), fun y ↦ ?_⟩⟩
    · obtain ⟨x, hx⟩ := h2 (-y)
      exact ⟨x, neg_inj.mp (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := h2 (-y)
      exact ⟨x, by simp [hx]⟩
  rw [heq, hneg, Matrix.bijective_sylvesterMap_iff]
  have hsmul : (q : ℂ) ^ k • B = (q ^ k : ℂˣ) • B := by simp [Units.smul_def]
  rw [hsmul, spectrum.unit_smul_eq_smul, Set.disjoint_left]
  refine ⟨fun h α hα β hβ heq ↦
      h hα ⟨β, hβ, by simpa [Units.smul_def, smul_eq_mul] using heq⟩,
    fun h _ hα ⟨β, hβ, hβeq⟩ ↦ h _ hα β hβ (by simpa [Units.smul_def, smul_eq_mul] using hβeq)⟩

section NormedOperator

private theorem mulLeftCLM_add {m n : Type*} [Fintype m]
    (A : Matrix m m ℂ) (X Y : m → n → ℂ) :
    (fun i j ↦ (A * Matrix.of (X + Y)) i j) =
      (fun i j ↦ (A * Matrix.of X) i j) + (fun i j ↦ (A * Matrix.of Y) i j) := by
  ext i j
  change (A * (Matrix.of X + Matrix.of Y)) i j = (A * Matrix.of X + A * Matrix.of Y) i j
  rw [Matrix.mul_add]

private theorem mulLeftCLM_smul {m n : Type*} [Fintype m]
    (A : Matrix m m ℂ) (c : ℂ) (X : m → n → ℂ) :
    (fun i j ↦ (A * Matrix.of (c • X)) i j) = c • (fun i j ↦ (A * Matrix.of X) i j) := by
  ext i j
  change (A * (c • Matrix.of X)) i j = (c • (A * Matrix.of X)) i j
  rw [Matrix.mul_smul]

private def mulLeftCLM {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℂ) :
    (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X i j ↦ (A * Matrix.of X) i j
      map_add' := mulLeftCLM_add A
      map_smul' := mulLeftCLM_smul A }

private theorem mulLeftCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (X : m → n → ℂ) (i : m) (j : n) :
    mulLeftCLM A X i j = (A * Matrix.of X) i j :=
  rfl

private theorem mulRightCLM_add {m n : Type*} [Fintype n]
    (B : Matrix n n ℂ) (X Y : m → n → ℂ) :
    (fun i j ↦ (Matrix.of (X + Y) * B) i j) =
      (fun i j ↦ (Matrix.of X * B) i j) + (fun i j ↦ (Matrix.of Y * B) i j) := by
  ext i j
  change ((Matrix.of X + Matrix.of Y) * B) i j = (Matrix.of X * B + Matrix.of Y * B) i j
  rw [Matrix.add_mul]

private theorem mulRightCLM_smul {m n : Type*} [Fintype n]
    (B : Matrix n n ℂ) (c : ℂ) (X : m → n → ℂ) :
    (fun i j ↦ (Matrix.of (c • X) * B) i j) = c • (fun i j ↦ (Matrix.of X * B) i j) := by
  ext i j
  change ((c • Matrix.of X) * B) i j = (c • (Matrix.of X * B)) i j
  rw [Matrix.smul_mul]

private def mulRightCLM {m n : Type*} [Fintype m] [Fintype n] (B : Matrix n n ℂ) :
    (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X i j ↦ (Matrix.of X * B) i j
      map_add' := mulRightCLM_add B
      map_smul' := mulRightCLM_smul B }

private theorem mulRightCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix n n ℂ) (X : m → n → ℂ) (i : m) (j : n) :
    mulRightCLM B X i j = (Matrix.of X * B) i j :=
  rfl

private def blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ) :
    (m → n → ℂ) →L[ℂ] (m → n → ℂ) :=
  (q : ℂ) ^ k • mulRightCLM B - mulLeftCLM A

private theorem isUnit_mulLeftCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : IsUnit A) : IsUnit (mulLeftCLM (n := n) A) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨fun X Y hXY ↦ ?_, fun Y ↦ ?_⟩
  · have hM : A * Matrix.of X = A * Matrix.of Y :=
      Matrix.ext fun i j ↦ congr_fun₂ hXY i j
    have hinv := congrArg (fun M ↦ ((hA.unit⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * M) hM
    simp only [← Matrix.mul_assoc, hA.val_inv_mul, Matrix.one_mul] at hinv
    exact funext fun i ↦ funext fun j ↦ congrArg (fun M : Matrix m n ℂ ↦ M i j) hinv
  · refine ⟨fun i j ↦ (((hA.unit⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * Matrix.of Y) i j, ?_⟩
    ext i j
    have hmul : A * (((hA.unit⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * Matrix.of Y) =
        Matrix.of Y := by
      rw [← Matrix.mul_assoc, hA.mul_val_inv, Matrix.one_mul]
    exact congrArg (fun M : Matrix m n ℂ ↦ M i j) hmul

private theorem isUnit_mulRightCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : IsUnit B) : IsUnit (mulRightCLM (m := m) B) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨fun X Y hXY ↦ ?_, fun Y ↦ ?_⟩
  · have hM : Matrix.of X * B = Matrix.of Y * B :=
      Matrix.ext fun i j ↦ congr_fun₂ hXY i j
    have hinv := congrArg (fun M ↦ M * ((hB.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) hM
    simp only [Matrix.mul_assoc, hB.mul_val_inv, Matrix.mul_one] at hinv
    exact funext fun i ↦ funext fun j ↦ congrArg (fun M : Matrix m n ℂ ↦ M i j) hinv
  · refine ⟨fun i j ↦ (Matrix.of Y * ((hB.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) i j, ?_⟩
    ext i j
    have hmul : (Matrix.of Y * ((hB.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) * B =
        Matrix.of Y := by
      rw [Matrix.mul_assoc, hB.val_inv_mul, Matrix.mul_one]
    exact congrArg (fun M : Matrix m n ℂ ↦ M i j) hmul

private theorem ringInverse_smul_units {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂˣ) (T : E →L[ℂ] E) :
    Ring.inverse ((a : ℂ) • T) = (a : ℂ)⁻¹ • Ring.inverse T := by
  by_cases hT : IsUnit T
  · have h1 : ((a : ℂ) • T) * ((a : ℂ)⁻¹ • Ring.inverse T) = 1 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ (Units.ne_zero a), one_smul,
        Ring.mul_inverse_cancel _ hT]
    have h2 : ((a : ℂ)⁻¹ • Ring.inverse T) * ((a : ℂ) • T) = 1 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ (Units.ne_zero a), one_smul,
        Ring.inverse_mul_cancel _ hT]
    exact Ring.inverse_unit ⟨(a : ℂ) • T, (a : ℂ)⁻¹ • Ring.inverse T, h1, h2⟩
  · have hnaT : ¬ IsUnit ((a : ℂ) • T) := fun hu ↦ hT <| by
      have : T = (a⁻¹ : ℂˣ) • ((a : ℂ) • T) := by simp [Units.smul_def, smul_smul]
      rw [this]
      exact IsUnit.smul a⁻¹ hu
    simp [Ring.inverse_non_unit _ hT, Ring.inverse_non_unit _ hnaT]

private theorem bddAbove_norm_inverse_blockCoeffCLM_nat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {A : Matrix m m ℂ} (hA : IsUnit A)
    (B : Matrix n n ℂ) :
    BddAbove (Set.range fun k : ℕ ↦ ‖Ring.inverse (blockCoeffCLM q A B (k : ℤ))‖) := by
  let L := -(mulLeftCLM (n := n) A)
  have hL : IsUnit L := (isUnit_mulLeftCLM hA).neg
  have hpow : Tendsto (fun k : ℕ ↦ (q : ℂ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hL0 : ((0 : ℂ) • mulRightCLM (m := m) B - mulLeftCLM (n := n) A) = L := by
    ext X i j; simp [L]
  have hlim : Tendsto (fun k : ℕ ↦ blockCoeffCLM q A B (k : ℤ)) atTop (𝓝 (hL.unit : _)) := by
    rw [IsUnit.unit_spec, ← hL0]
    simpa only [blockCoeffCLM, zpow_natCast] using
      (hpow.smul_const (mulRightCLM (m := m) B)).sub_const (mulLeftCLM (n := n) A)
  exact ((NormedRing.inverse_continuousAt hL.unit).tendsto.comp hlim).norm.bddAbove_range

private theorem exists_norm_inverse_blockCoeffCLM_neg_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (A : Matrix m m ℂ)
    {B : Matrix n n ℂ} (hB : IsUnit B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      ‖Ring.inverse (blockCoeffCLM q A B (-(j : ℤ)))‖ ≤ M * ‖(q : ℂ)‖ ^ j := by
  let R := mulRightCLM (m := m) B
  have hR : IsUnit R := isUnit_mulRightCLM hB
  let T (j : ℕ) := R - (q : ℂ) ^ j • mulLeftCLM (n := n) A
  have hpow : Tendsto (fun j : ℕ ↦ (q : ℂ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hR0 : R - (0 : ℂ) • mulLeftCLM (n := n) A = R := by
    ext X i j; simp
  have hlim : Tendsto T atTop (𝓝 (hR.unit : _)) := by
    rw [IsUnit.unit_spec, ← hR0]
    exact Tendsto.const_sub R (hpow.smul_const (mulLeftCLM (n := n) A))
  obtain ⟨M0, hM0⟩ :=
    ((NormedRing.inverse_continuousAt hR.unit).tendsto.comp hlim).norm.bddAbove_range
  refine ⟨max M0 0, le_max_right _ _, fun j ↦ ?_⟩
  have hEq : blockCoeffCLM q A B (-(j : ℤ)) = ((q ^ (-(j : ℤ)) : ℂˣ) : ℂ) • T j := by
    ext X i j'
    simp only [blockCoeffCLM, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, _root_.zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, T, R]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j (Units.ne_zero q)), one_mul]
  rw [hEq, ringInverse_smul_units, norm_smul, norm_inv, Units.val_zpow_eq_zpow_val,
    _root_.zpow_neg, zpow_natCast, norm_inv, inv_inv, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM0 ⟨j, rfl⟩).trans (le_max_left _ _)) (by positivity)

private theorem exists_bound_ringInverse_blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {A : Matrix m m ℂ} (hA : IsUnit A) {B : Matrix n n ℂ} (hB : IsUnit B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, ‖Ring.inverse (blockCoeffCLM q A B k)‖ ≤ M := by
  obtain ⟨Mpos, hMpos⟩ := bddAbove_norm_inverse_blockCoeffCLM_nat hq hA B
  obtain ⟨Mneg, hMneg0, hMneg⟩ := exists_norm_inverse_blockCoeffCLM_neg_le hq A hB
  refine ⟨max (max Mpos 0) Mneg, le_trans hMneg0 (le_max_right _ _), fun k ↦ ?_⟩
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · exact (hMpos ⟨j, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hMneg j).trans
      ((mul_le_of_le_one_right hMneg0 (pow_le_one₀ (norm_nonneg _) hq.le)).trans (le_max_right _ _))

end NormedOperator

private theorem mem_eball_top_diff_closedBall_zero (z : ℂ) :
    z ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 ↔ z ≠ 0 := by
  simp

private theorem hasLaurentSeries_rescale_mul_sub_mul {m n : Type*} [Fintype m] [Fintype n]
    (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (X : ℂ → (m → n → ℂ))
    (a : ℤ → (m → n → ℂ)) (hX : HasLaurentSeriesOnAnnulus X a 0 0 ⊤) :
    HasLaurentSeriesOnAnnulus
      (fun z i j ↦ (Matrix.of (X ((q : ℂ) * z)) * B - A * Matrix.of (X z)) i j)
      (fun k ↦ blockCoeffCLM q A B k (a k)) 0 0 ⊤ := by
  refine hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ ?_
  have hqz : (q : ℂ) * z ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 :=
    (mem_eball_top_diff_closedBall_zero _).mpr (mul_ne_zero (Units.ne_zero q) hz)
  have hR := (hX.hasSum hqz).map (mulRightCLM (m := m) B) (mulRightCLM B).continuous
  have hL := (hX.hasSum ((mem_eball_top_diff_closedBall_zero z).mpr hz)).map
    (mulLeftCLM (n := n) A) (mulLeftCLM A).continuous
  refine (hR.sub hL).congr_fun fun k ↦ ?_
  ext i j
  simp only [mul_zpow, sub_zero, Function.comp_apply, map_smul, blockCoeffCLM, FunLike.coe_sub,
    FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulRightCLM_apply,
    mulLeftCLM_apply]
  ring

/-- Uniqueness of holomorphic solutions on `ℂˣ` to `X(qz) B - A X(z) = Y(z)` under
nonresonance. -/
theorem eqOn_of_differentiableOn_rescale_mul_sub_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (hspec : ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, ∀ k : ℤ, (q : ℂ) ^ k * β ≠ α)
    {X₁ X₂ Y : ℂ → Matrix m n ℂ}
    (hX₁ : ∀ a b, DifferentiableOn ℂ (fun z ↦ X₁ z a b) {0}ᶜ)
    (hX₂ : ∀ a b, DifferentiableOn ℂ (fun z ↦ X₂ z a b) {0}ᶜ)
    (h₁ : ∀ z ≠ 0, X₁ (q * z) * B - A * X₁ z = Y z)
    (h₂ : ∀ z ≠ 0, X₂ (q * z) * B - A * X₂ z = Y z) :
    Set.EqOn X₁ X₂ {0}ᶜ := by
  let Z : ℂ → (m → n → ℂ) := fun z i j ↦ X₁ z i j - X₂ z i j
  have hZ_mat (w : ℂ) : Matrix.of (Z w) = X₁ w - X₂ w := Matrix.ext fun _ _ ↦ rfl
  have hZdiff : DifferentiableOn ℂ Z (eball (0 : ℂ) ⊤ \ closedBall 0 0) := by
    have hdom : eball (0 : ℂ) ⊤ \ closedBall 0 0 = {0}ᶜ :=
      Set.ext mem_eball_top_diff_closedBall_zero
    rw [hdom]
    exact differentiableOn_pi.mpr fun a ↦ differentiableOn_pi.mpr fun b ↦
      (hX₁ a b).sub (hX₂ a b)
  have hZ := hZdiff.hasLaurentSeriesOnAnnulus le_rfl zero_lt_one (by simp)
  have hL := hasLaurentSeries_rescale_mul_sub_mul q A B Z (circleLaurentCoeff Z 0 1) hZ
  have hzero : HasLaurentSeriesOnAnnulus (fun _ ↦ (0 : m → n → ℂ)) (fun _ ↦ 0) 0 0 ⊤ :=
    hasLaurentSeriesOnAnnulus_of_hasSum fun _ _ ↦ by simp
  have hL0 : HasLaurentSeriesOnAnnulus
      (fun z i j ↦ (Matrix.of (Z ((q : ℂ) * z)) * B - A * Matrix.of (Z z)) i j)
      (fun _ ↦ 0) 0 0 ⊤ := hzero.congr fun z hz ↦ by
    have hz0 : z ≠ 0 := (mem_eball_top_diff_closedBall_zero z).mp hz
    ext i j
    have heq := congrArg (fun M : Matrix m n ℂ ↦ M i j)
      (sub_eq_zero.mpr ((h₁ z hz0).trans (h₂ z hz0).symm))
    rw [hZ_mat, hZ_mat, Matrix.sub_mul, Matrix.mul_sub]
    simpa [sub_sub_sub_comm] using heq.symm
  have hcoeff := hL.coeff_unique hL0
  intro z hz
  have hsum := hZ.hasSum ((mem_eball_top_diff_closedBall_zero z).mpr hz)
  have hcoeff0 (k : ℤ) : circleLaurentCoeff Z 0 1 k = 0 := by
    have hop : blockCoeffOp q A B k (Matrix.of (circleLaurentCoeff Z 0 1 k)) = 0 := by
      ext i j
      simpa [blockCoeffOp_apply, blockCoeffCLM, mulRightCLM_apply, mulLeftCLM_apply] using
        congr_fun₂ (congrFun hcoeff k) i j
    have hbij := (bijective_blockCoeffOp_iff q A B k).mpr fun α hα β hβ ↦ hspec α hα β hβ k
    ext i j
    exact congrArg (fun M : Matrix m n ℂ ↦ M i j) (hbij.1 (hop.trans (map_zero _).symm))
  simp_rw [hcoeff0, smul_zero] at hsum
  exact sub_eq_zero.mp (Matrix.ext fun i j ↦ (congr_fun₂ (hsum.unique hasSum_zero).symm i j).symm)

private theorem bijective_blockCoeffCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (q : ℂˣ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℤ)
    (hspec : ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, (q : ℂ) ^ k * β ≠ α) :
    Function.Bijective (blockCoeffCLM q A B k) := by
  have hbij := (bijective_blockCoeffOp_iff q A B k).mpr hspec
  refine ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩
  · have h0 : blockCoeffOp q A B k (Matrix.of u) = blockCoeffOp q A B k (Matrix.of v) := by
      ext i j
      simpa [blockCoeffOp_apply, blockCoeffCLM, mulRightCLM_apply, mulLeftCLM_apply] using
        congr_fun₂ huv i j
    ext i j
    exact congrArg (fun M : Matrix m n ℂ ↦ M i j) (hbij.1 h0)
  · obtain ⟨u, hu⟩ := hbij.2 (Matrix.of v)
    refine ⟨fun i j ↦ u i j, ?_⟩
    have hu' : Matrix.of (fun i j ↦ u i j) = u := Matrix.ext fun _ _ ↦ rfl
    ext i j
    simpa [blockCoeffOp_apply, blockCoeffCLM, mulRightCLM_apply, mulLeftCLM_apply, hu'] using
      congrArg (fun M : Matrix m n ℂ ↦ M i j) hu

/-- Existence of a holomorphic solution on `ℂˣ` to `X(qz) B - A X(z) = Y(z)` when `‖q‖ < 1`,
`A` and `B` are invertible, and the nonresonance condition holds. -/
theorem exists_differentiableOn_rescale_mul_sub_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {A : Matrix m m ℂ} (hA : IsUnit A) {B : Matrix n n ℂ} (hB : IsUnit B)
    (hspec : ∀ α ∈ spectrum ℂ A, ∀ β ∈ spectrum ℂ B, ∀ k : ℤ, (q : ℂ) ^ k * β ≠ α)
    {Y : ℂ → Matrix m n ℂ} (hY : ∀ a b, DifferentiableOn ℂ (fun z ↦ Y z a b) {0}ᶜ) :
    ∃ X : ℂ → Matrix m n ℂ,
      (∀ a b, DifferentiableOn ℂ (fun z ↦ X z a b) {0}ᶜ) ∧
      ∀ z ≠ 0, X (q * z) * B - A * X z = Y z := by
  let Yf : ℂ → (m → n → ℂ) := fun z i j ↦ Y z i j
  have hdom : eball (0 : ℂ) ⊤ \ closedBall 0 0 = {0}ᶜ :=
    Set.ext mem_eball_top_diff_closedBall_zero
  have hY' : DifferentiableOn ℂ Yf (eball (0 : ℂ) ⊤ \ closedBall 0 0) := by
    rw [hdom]
    exact differentiableOn_pi.mpr fun a ↦ differentiableOn_pi.mpr fun b ↦ hY a b
  have hYL := hY'.hasLaurentSeriesOnAnnulus le_rfl zero_lt_one (by simp)
  let y := circleLaurentCoeff Yf 0 1
  let x (k : ℤ) : (m → n → ℂ) := Ring.inverse (blockCoeffCLM q A B k) (y k)
  obtain ⟨M, _, hM⟩ := exists_bound_ringInverse_blockCoeffCLM (m := m) (n := n) hq hA hB
  let X (z : ℂ) : (m → n → ℂ) := ∑' k : ℤ, z ^ k • x k
  have hX_sum {z : ℂ} (hz : z ≠ 0) : HasSum (fun k : ℤ ↦ z ^ k • x k) (X z) := by
    have hnorm : Summable fun k : ℤ ↦ ‖y k‖ * ‖z‖ ^ k := by
      simpa using hYL.summable_norm_mul_zpow (ρ := ‖z‖) (norm_pos_iff.mpr hz) (by simp)
    refine Summable.hasSum <| Summable.of_norm_bounded (hnorm.mul_left M) fun k ↦ ?_
    rw [norm_smul, norm_zpow]
    calc
      ‖z‖ ^ k * ‖x k‖ ≤ ‖z‖ ^ k * (‖Ring.inverse (blockCoeffCLM q A B k)‖ * ‖y k‖) :=
        mul_le_mul_of_nonneg_left ((Ring.inverse (blockCoeffCLM q A B k)).le_opNorm (y k))
          (by positivity)
      _ ≤ ‖z‖ ^ k * (M * ‖y k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
          (by positivity)
      _ = M * (‖y k‖ * ‖z‖ ^ k) := by ring
  have hXL : HasLaurentSeriesOnAnnulus X x 0 0 ⊤ :=
    hasLaurentSeriesOnAnnulus_of_hasSum fun z hz ↦ by simpa only [sub_zero] using hX_sum hz
  refine ⟨fun z ↦ Matrix.of (X z), fun a b ↦
    differentiableOn_pi.mp (differentiableOn_pi.mp (hdom ▸ hXL.differentiableOn) a) b,
    fun z hz ↦ ?_⟩
  have hL := hasLaurentSeries_rescale_mul_sub_mul q A B X x hXL
  have hop_eq (k : ℤ) : blockCoeffCLM q A B k (x k) = y k :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (ContinuousLinearMap.isUnit_iff_bijective.mpr
      (bijective_blockCoeffCLM q A B k fun α hα β hβ ↦ hspec α hα β hβ k))) (y k)
  have h1 := hL.hasSum ((mem_eball_top_diff_closedBall_zero z).mpr hz)
  have h2 := hYL.hasSum ((mem_eball_top_diff_closedBall_zero z).mpr hz)
  simp only [hop_eq] at h1
  ext i j
  exact congr_fun₂ (h1.unique h2) i j

end BlockEquation

/-! ### Pole-bounded block upper-unitriangular matrices -/

section PoleBound

variable {ι : Type*} {r : ι → Type*}

/-- A matrix function `F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ` has the slope pole bound for
`(q, μ, c)` if on `admissibleDomain q c` it is block upper-unitriangular for `μ ∘ Sigma.fst`, and
multiplying each `(i, j)` block (`μ i < μ j`) by `Θ_q(z / c)^(μ j - μ i)` yields a function
extending holomorphically to all of `ℂˣ`. -/
def HasSlopePoleBound [DecidableEq ι] [∀ i, DecidableEq (r i)]
    (q : ℂˣ) (μ : ι → ℤ) (c : ℂˣ) (F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ) : Prop :=
  (∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular (μ ∘ Sigma.fst)) ∧
    ∀ i j, μ i < μ j → ∀ a b, ∃ X : ℂ → ℂ, DifferentiableOn ℂ X {0}ᶜ ∧
      Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z ⟨i, a⟩ ⟨j, b⟩)
        X (admissibleDomain (q : ℂ) (c : ℂ))

theorem hasSlopePoleBound_one [DecidableEq ι] [∀ i, DecidableEq (r i)]
    (q : ℂˣ) (μ : ι → ℤ) (c : ℂˣ) :
    HasSlopePoleBound q μ c (fun _ ↦ (1 : Matrix (Σ i, r i) (Σ i, r i) ℂ)) := by
  refine ⟨fun _ _ ↦ blockUnitriangular_one, fun i j hij a b ↦ ⟨fun _ ↦ 0, differentiableOn_const 0,
    fun z _ ↦ ?_⟩⟩
  have hne : (⟨i, a⟩ : Σ i, r i) ≠ ⟨j, b⟩ := fun h ↦ hij.ne (congrArg (fun p ↦ μ p.1) h)
  simp [Matrix.one_apply_ne hne]

theorem HasSlopePoleBound.congr [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {c : ℂˣ} {F G : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ}
    (hFG : Set.EqOn F G (admissibleDomain (q : ℂ) (c : ℂ))) :
    HasSlopePoleBound q μ c F ↔ HasSlopePoleBound q μ c G := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ hFG hz ▸ h1 z hz, fun i j hij a b ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ (hFG hz).symm ▸ h1 z hz, fun i j hij a b ↦ ?_⟩⟩
  · obtain ⟨X, hXd, hXe⟩ := h2 i j hij a b
    exact ⟨X, hXd, fun z hz ↦ by dsimp only; rw [← hFG hz]; exact hXe hz⟩
  · obtain ⟨X, hXd, hXe⟩ := h2 i j hij a b
    exact ⟨X, hXd, fun z hz ↦ by dsimp only; rw [hFG hz]; exact hXe hz⟩

open Classical in
private theorem meromorphicOrderAt_multTheta_div {q : ℂ} (hq : ‖q‖ < 1) {c z : ℂ} (hc : c ≠ 0)
    (hz : z ≠ 0) :
    meromorphicOrderAt (fun w ↦ multTheta q (w / c)) z =
      if ∃ k : ℤ, z / c = -(q ^ k) then (1 : WithTop ℤ) else 0 := by
  have hcomp : meromorphicOrderAt (fun w ↦ multTheta q (w / c)) z =
      meromorphicOrderAt (multTheta q) (z / c) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero
      (by fun_prop) (by simpa [div_eq_mul_inv] using inv_ne_zero hc)
  rw [hcomp, meromorphicOrderAt_multTheta hq (div_ne_zero hz hc)]
  split_ifs <;> rfl

private theorem hasSlopePoleBound_meromorphicOn [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ} (hF : HasSlopePoleBound q μ c F) :
    ∀ p q', MeromorphicOn (fun z ↦ F z p q') {0}ᶜ := by
  rintro ⟨i, a⟩ ⟨j, b⟩ z₀ (hz₀ : z₀ ≠ 0)
  rcases le_or_gt (μ j) (μ i) with hle | hlt
  · have hev : (fun z ↦ F z ⟨i, a⟩ ⟨j, b⟩) =ᶠ[𝓝[≠] z₀]
        fun _ ↦ (1 : Matrix (Σ i, r i) (Σ i, r i) ℂ) ⟨i, a⟩ ⟨j, b⟩ := by
      filter_upwards [admissibleDomain_mem_nhdsWithin_ne hq (Units.ne_zero c) hz₀] with z hz
      exact blockUnitriangular_iff_forall_le.mp (hF.1 z hz) ⟨i, a⟩ ⟨j, b⟩ hle
    exact (analyticAt_const : AnalyticAt ℂ
      (fun _ ↦ (1 : Matrix (Σ i, r i) (Σ i, r i) ℂ) ⟨i, a⟩ ⟨j, b⟩) z₀).meromorphicAt.congr
      hev.symm
  · obtain ⟨X, hXd, hXe⟩ := hF.2 i j hlt a b
    let d := (μ j - μ i).toNat
    have hev : (fun z ↦ F z ⟨i, a⟩ ⟨j, b⟩) =ᶠ[𝓝[≠] z₀]
        fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ d := by
      filter_upwards [admissibleDomain_mem_nhdsWithin_ne hq (Units.ne_zero c) hz₀] with z hz
      rw [← hXe hz, mul_div_cancel_left₀ _ (pow_ne_zero d hz.2)]
    have hXana := hXd.analyticOnNhd isOpen_compl_singleton z₀ hz₀
    have hθana := (analyticAt_multTheta_div hq (Units.ne_zero c) hz₀).pow d
    exact (hXana.meromorphicAt.div hθana.meromorphicAt).congr hev.symm

private theorem hasSlopePoleBound_analyticOnNhd [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ} (hF : HasSlopePoleBound q μ c F) :
    ∀ p q', AnalyticOnNhd ℂ (fun z ↦ F z p q') (admissibleDomain (q : ℂ) (c : ℂ)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ z₀ hz₀
  rcases le_or_gt (μ j) (μ i) with hle | hlt
  · refine (analyticAt_const : AnalyticAt ℂ
        (fun _ ↦ (1 : Matrix (Σ i, r i) (Σ i, r i) ℂ) ⟨i, a⟩ ⟨j, b⟩) z₀).congr ?_
    filter_upwards [(isOpen_admissibleDomain hq (Units.ne_zero c)).mem_nhds hz₀] with z hz
    exact (blockUnitriangular_iff_forall_le.mp (hF.1 z hz) ⟨i, a⟩ ⟨j, b⟩ hle).symm
  · obtain ⟨X, hXd, hXe⟩ := hF.2 i j hlt a b
    let d := (μ j - μ i).toNat
    have hana : AnalyticAt ℂ (fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ d) z₀ :=
      (hXd.analyticOnNhd isOpen_compl_singleton z₀ hz₀.1).div
        ((analyticAt_multTheta_div hq (Units.ne_zero c) hz₀.1).pow d) (pow_ne_zero d hz₀.2)
    refine hana.congr ?_
    filter_upwards [(isOpen_admissibleDomain hq (Units.ne_zero c)).mem_nhds hz₀] with z hz
    rw [← hXe hz, mul_div_cancel_left₀ _ (pow_ne_zero d hz.2)]

private theorem hasSlopePoleBound_order_le [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ} (hF : HasSlopePoleBound q μ c F)
    {i j : ι} (hij : μ i < μ j) (a : r i) (b : r j) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (-((μ j - μ i) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ F z ⟨i, a⟩ ⟨j, b⟩) z₀ := by
  obtain ⟨X, hXd, hXe⟩ := hF.2 i j hij a b
  let d := (μ j - μ i).toNat
  have hdz : (d : ℤ) = μ j - μ i := Int.toNat_of_nonneg (by omega)
  have hXana := hXd.analyticOnNhd isOpen_compl_singleton z₀ hz₀
  have hθana := analyticAt_multTheta_div hq (Units.ne_zero c) hz₀
  have hev : (fun z ↦ F z ⟨i, a⟩ ⟨j, b⟩) =ᶠ[𝓝[≠] z₀]
      fun z ↦ X z / multTheta (q : ℂ) (z / c) ^ d := by
    filter_upwards [admissibleDomain_mem_nhdsWithin_ne hq (Units.ne_zero c) hz₀] with z hz
    rw [← hXe hz, mul_div_cancel_left₀ _ (pow_ne_zero d hz.2)]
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
    have hd' : (d : WithTop ℤ) = (↑(μ j - μ i) : WithTop ℤ) := by
      rw [show (d : WithTop ℤ) = (↑(d : ℤ) : WithTop ℤ) from rfl, hdz]
    split_ifs
    · rw [mul_one, hd']; norm_cast; omega
    · rw [mul_zero, sub_zero]; norm_cast; omega

private theorem hasSlopePoleBound_of_meromorphic [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ}
    (h1 : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular (μ ∘ Sigma.fst))
    (h2 : ∀ p q', MeromorphicOn (fun z ↦ F z p q') {0}ᶜ)
    (h3 : ∀ p q', AnalyticOnNhd ℂ (fun z ↦ F z p q') (admissibleDomain (q : ℂ) (c : ℂ)))
    (h4 : ∀ i j, μ i < μ j → ∀ a b, ∀ z₀ ≠ 0,
      (-((μ j - μ i) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ F z ⟨i, a⟩ ⟨j, b⟩) z₀) :
    HasSlopePoleBound q μ c F := by
  refine ⟨h1, fun i j hij a b ↦ ?_⟩
  let d := (μ j - μ i).toNat
  have hdz : (d : ℤ) = μ j - μ i := Int.toNat_of_nonneg (by omega)
  let g : ℂ → ℂ := fun z ↦ multTheta (q : ℂ) (z / c) ^ d * F z ⟨i, a⟩ ⟨j, b⟩
  have hg_mer : MeromorphicOn g {0}ᶜ := fun z₀ hz₀ ↦
    ((analyticAt_multTheta_div hq (Units.ne_zero c) hz₀).pow d).meromorphicAt.mul
      (h2 ⟨i, a⟩ ⟨j, b⟩ z₀ hz₀)
  let X : ℂ → ℂ := toMeromorphicNFOn g {0}ᶜ
  have hX_nf : MeromorphicNFOn X {0}ᶜ := meromorphicNFOn_toMeromorphicNFOn g {0}ᶜ
  have hX_div : 0 ≤ MeromorphicOn.divisor X {0}ᶜ := fun z₀ ↦ by
    by_cases hz₀ : z₀ ∈ ({0}ᶜ : Set ℂ)
    · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, hX_nf.meromorphicOn, hz₀,
        MeromorphicOn.divisor_apply, WithTop.untop₀_nonneg]
      rw [show meromorphicOrderAt X z₀ = meromorphicOrderAt g z₀ from
        meromorphicOrderAt_toMeromorphicNFOn hg_mer hz₀]
      have hθm := (analyticAt_multTheta_div hq (Units.ne_zero c) hz₀).meromorphicAt
      have hmul : meromorphicOrderAt g z₀ =
          meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c) ^ d) z₀ +
            meromorphicOrderAt (fun z ↦ F z ⟨i, a⟩ ⟨j, b⟩) z₀ :=
        meromorphicOrderAt_mul (hθm.pow d) (h2 ⟨i, a⟩ ⟨j, b⟩ z₀ hz₀)
      have hpow : meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c) ^ d) z₀ =
          (d : ℤ) * meromorphicOrderAt (fun z ↦ multTheta (q : ℂ) (z / c)) z₀ :=
        meromorphicOrderAt_pow hθm
      rw [hmul, hpow, meromorphicOrderAt_multTheta_div hq (Units.ne_zero c) hz₀]
      by_cases hθ0 : ∃ k : ℤ, z₀ / (c : ℂ) = -((q : ℂ) ^ k)
      · simp only [hθ0, ↓reduceIte, mul_one]
        have hsum := add_le_add_left (h4 i j hij a b z₀ hz₀) (↑(μ j - μ i) : WithTop ℤ)
        rw [show -(↑(μ j - μ i) : WithTop ℤ) = (↑(-(μ j - μ i)) : WithTop ℤ) from rfl,
          ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, ← hdz] at hsum
        rw [add_comm]
        exact hsum
      · have hz_adm : z₀ ∈ admissibleDomain (q : ℂ) (c : ℂ) :=
          ⟨hz₀, multTheta_ne_zero hq (not_exists.mp hθ0)⟩
        simpa [hθ0] using (h3 ⟨i, a⟩ ⟨j, b⟩ z₀ hz_adm).meromorphicOrderAt_nonneg
    · simp [hz₀]
  refine ⟨X, ((hX_nf.divisor_nonneg_iff_analyticOnNhd).mp hX_div).differentiableOn, fun z hz ↦ ?_⟩
  have hg_ana : AnalyticAt ℂ g z :=
    ((analyticAt_multTheta_div hq (Units.ne_zero c) hz.1).pow d).mul (h3 ⟨i, a⟩ ⟨j, b⟩ z hz)
  rw [show X z = toMeromorphicNFAt g z z from toMeromorphicNFOn_eq_toMeromorphicNFAt hg_mer hz.1,
    toMeromorphicNFAt_eq_self.mpr hg_ana.meromorphicNFAt]

/-- Equivalence between `HasSlopePoleBound` and explicit meromorphicity, holomorphy on
`admissibleDomain q c`, and order lower bounds `-(μ j - μ i)` on `ℂˣ`. -/
theorem hasSlopePoleBound_iff_meromorphicOn [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (μ : ι → ℤ) (c : ℂˣ)
    (F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ) :
    HasSlopePoleBound q μ c F ↔
      (∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular (μ ∘ Sigma.fst)) ∧
      (∀ p q', MeromorphicOn (fun z ↦ F z p q') {0}ᶜ) ∧
      (∀ p q', AnalyticOnNhd ℂ (fun z ↦ F z p q') (admissibleDomain (q : ℂ) (c : ℂ))) ∧
      (∀ i j, μ i < μ j → ∀ a b, ∀ z₀ ≠ 0,
        (-((μ j - μ i) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ F z ⟨i, a⟩ ⟨j, b⟩) z₀) :=
  ⟨fun h ↦ ⟨h.1, hasSlopePoleBound_meromorphicOn hq h, hasSlopePoleBound_analyticOnNhd hq h,
      fun _ _ hij a b _ hz₀ ↦ hasSlopePoleBound_order_le hq h hij a b hz₀⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ hasSlopePoleBound_of_meromorphic hq h1 h2 h3 h4⟩

private theorem hasSlopePoleBound_entry_witness [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ} (hF : HasSlopePoleBound q μ c F)
    {i j : ι} (hij : μ i ≤ μ j) (a : r i) (b : r j) :
    ∃ X : ℂ → ℂ, DifferentiableOn ℂ X {0}ᶜ ∧
      Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z ⟨i, a⟩ ⟨j, b⟩)
        X (admissibleDomain (q : ℂ) (c : ℂ)) := by
  rcases hij.lt_or_eq with hlt | heq
  · exact hF.2 i j hlt a b
  · refine ⟨fun _ ↦ (1 : Matrix (Σ i, r i) (Σ i, r i) ℂ) ⟨i, a⟩ ⟨j, b⟩,
      differentiableOn_const _, fun z hz ↦ ?_⟩
    simp [show (μ j - μ i).toNat = 0 by omega,
      (hF.1 z hz).apply_of_eq (show (μ ∘ Sigma.fst) ⟨i, a⟩ = (μ ∘ Sigma.fst) ⟨j, b⟩ from heq)]

private theorem exists_witness_sum {α : Type*} {s : Set ℂ} {S : Finset α} {f : α → ℂ → ℂ}
    (hf : ∀ p ∈ S, ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {0}ᶜ ∧ Set.EqOn (f p) W s) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {0}ᶜ ∧ Set.EqOn (fun z ↦ ∑ p ∈ S, f p z) W s := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by simp⟩
  | insert p S hp ih =>
    obtain ⟨Wp, hWpd, hWpe⟩ := hf p (Finset.mem_insert_self p S)
    obtain ⟨WS, hWSd, hWSe⟩ := ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    exact ⟨fun z ↦ Wp z + WS z, hWpd.add hWSd, fun z hz ↦ by
      dsimp only
      rw [Finset.sum_insert hp]
      exact congrArg₂ (· + ·) (hWpe hz) (hWSe hz)⟩

/-- Product of two pole-bounded block upper-unitriangular matrices satisfies the same pole bound. -/
theorem HasSlopePoleBound.mul [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {c : ℂˣ}
    {F G : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ}
    (hF : HasSlopePoleBound q μ c F) (hG : HasSlopePoleBound q μ c G) :
    HasSlopePoleBound q μ c (fun z ↦ F z * G z) := by
  refine ⟨fun z hz ↦ (hF.1 z hz).mul (hG.1 z hz), fun i j hij a b ↦ ?_⟩
  let S : Finset (Σ k, r k) := Finset.univ.filter fun p ↦ μ i ≤ μ p.1 ∧ μ p.1 ≤ μ j
  have hsum_eq : Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat *
      (F z * G z) ⟨i, a⟩ ⟨j, b⟩)
      (fun z ↦ ∑ p ∈ S, multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat *
        (F z ⟨i, a⟩ p * G z p ⟨j, b⟩))
      (admissibleDomain (q : ℂ) (c : ℂ)) := fun z hz ↦ by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Σ k, r k ↦ μ i ≤ μ p.1 ∧ μ p.1 ≤ μ j)]
    have h0 : (∑ p ∈ Finset.univ.filter (fun p : Σ k, r k ↦ ¬(μ i ≤ μ p.1 ∧ μ p.1 ≤ μ j)),
        multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * (F z ⟨i, a⟩ p * G z p ⟨j, b⟩)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        rcases not_and_or.mp hp.2 with h1 | h2
        · rw [(hF.1 z hz).blockTriangular (show (μ ∘ Sigma.fst) p < (μ ∘ Sigma.fst) ⟨i, a⟩ from
            not_le.mp h1), zero_mul, mul_zero]
        · rw [(hG.1 z hz).blockTriangular (show (μ ∘ Sigma.fst) ⟨j, b⟩ < (μ ∘ Sigma.fst) p from
            not_le.mp h2), mul_zero, mul_zero]
    rw [h0, add_zero]
  obtain ⟨W, hWd, hWe⟩ := exists_witness_sum (S := S)
    (f := fun p z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * (F z ⟨i, a⟩ p * G z p ⟨j, b⟩))
    fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      obtain ⟨XF, hXFd, hXFe⟩ := hasSlopePoleBound_entry_witness hF hp.2.1 a p.2
      obtain ⟨XG, hXGd, hXGe⟩ := hasSlopePoleBound_entry_witness hG hp.2.2 p.2 b
      refine ⟨fun z ↦ XF z * XG z, hXFd.mul hXGd, fun z hz ↦ ?_⟩
      dsimp only
      rw [show (μ j - μ i).toNat = (μ p.1 - μ i).toNat + (μ j - μ p.1).toNat by omega, pow_add,
        ← hXFe hz, ← hXGe hz]; ring
  exact ⟨W, hWd, fun z hz ↦ (hsum_eq hz).trans (hWe hz)⟩

private theorem inv_entry_eq_neg_sum [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {μ : ι → ℤ} {M : Matrix (Σ i, r i) (Σ i, r i) ℂ}
    (hM : M.BlockUnitriangular (μ ∘ Sigma.fst)) {i j : ι} (hij : μ i < μ j)
    (a : r i) (b : r j) :
    M⁻¹ ⟨i, a⟩ ⟨j, b⟩ =
      ∑ p ∈ Finset.univ.filter (fun p : Σ k, r k ↦ μ i < μ p.1 ∧ μ p.1 ≤ μ j),
        -(M ⟨i, a⟩ p * M⁻¹ p ⟨j, b⟩) := by
  let S : Finset (Σ k, r k) := Finset.univ.filter fun p ↦ μ i < μ p.1 ∧ μ p.1 ≤ μ j
  have h0 : (M * M⁻¹) ⟨i, a⟩ ⟨j, b⟩ = 0 := by
    rw [mul_nonsing_inv M hM.isUnit_det]
    exact Matrix.one_apply_ne fun h ↦ hij.ne (congrArg (fun p ↦ μ p.1) h)
  rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl S] at h0
  have hcomp : ∑ p ∈ Sᶜ, M ⟨i, a⟩ p * M⁻¹ p ⟨j, b⟩ = M⁻¹ ⟨i, a⟩ ⟨j, b⟩ := by
    rw [Finset.sum_eq_single ⟨i, a⟩]
    · rw [hM.apply_of_eq rfl, Matrix.one_apply_eq, one_mul]
    · rintro ⟨k, e⟩ hk hne
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and_or, S] at hk
      rcases hk with h1 | h2
      · rcases (not_lt.mp h1).lt_or_eq with hlt | heq
        · rw [hM.blockTriangular (show (μ ∘ Sigma.fst) ⟨k, e⟩ < (μ ∘ Sigma.fst) ⟨i, a⟩ from hlt),
            zero_mul]
        · rw [hM.apply_of_eq (show (μ ∘ Sigma.fst) ⟨i, a⟩ = (μ ∘ Sigma.fst) ⟨k, e⟩ from heq.symm),
            Matrix.one_apply_ne (Ne.symm hne), zero_mul]
      · rw [hM.inv.blockTriangular (show (μ ∘ Sigma.fst) ⟨j, b⟩ < (μ ∘ Sigma.fst) ⟨k, e⟩ from
          not_le.mp h2), mul_zero]
    · simp [S]
  rw [Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero, add_comm]
  exact hcomp ▸ h0

private theorem hasSlopePoleBound_inv_upTo [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ} (hF : HasSlopePoleBound q μ c F) (N : ℕ) :
    ∀ i j, μ i < μ j → (μ j - μ i).toNat ≤ N → ∀ a b, ∃ X : ℂ → ℂ, DifferentiableOn ℂ X {0}ᶜ ∧
      Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * (F z)⁻¹ ⟨i, a⟩ ⟨j, b⟩)
        X (admissibleDomain (q : ℂ) (c : ℂ)) := by
  induction N with
  | zero => intro i j hij hle; omega
  | succ N ih =>
    intro i j hij hle a b
    let S : Finset (Σ k, r k) := Finset.univ.filter fun p ↦ μ i < μ p.1 ∧ μ p.1 ≤ μ j
    obtain ⟨W, hWd, hWe⟩ := exists_witness_sum (S := S)
      (f := fun p z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat *
        (-(F z ⟨i, a⟩ p * (F z)⁻¹ p ⟨j, b⟩)))
      fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        obtain ⟨XF, hXFd, hXFe⟩ := hF.2 i p.1 hp.2.1 a p.2
        obtain ⟨XG, hXGd, hXGe⟩ : ∃ XG : ℂ → ℂ, DifferentiableOn ℂ XG {0}ᶜ ∧ Set.EqOn
            (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ p.1).toNat * (F z)⁻¹ p ⟨j, b⟩)
            XG (admissibleDomain (q : ℂ) (c : ℂ)) := by
          rcases hp.2.2.lt_or_eq with hlt | heq
          · exact ih p.1 j hlt (by omega) p.2 b
          · exact ⟨fun _ ↦ (1 : Matrix (Σ i, r i) (Σ i, r i) ℂ) p ⟨j, b⟩,
              differentiableOn_const _, fun z hz ↦ by
                simp [show (μ j - μ p.1).toNat = 0 by omega, ((hF.1 z hz).inv).apply_of_eq
                  (show (μ ∘ Sigma.fst) p = (μ ∘ Sigma.fst) ⟨j, b⟩ from heq)]⟩
        refine ⟨fun z ↦ -(XF z * XG z), (hXFd.mul hXGd).neg, fun z hz ↦ ?_⟩
        dsimp only
        rw [show (μ j - μ i).toNat = (μ p.1 - μ i).toNat + (μ j - μ p.1).toNat by omega, pow_add,
          ← hXFe hz, ← hXGe hz]; ring
    refine ⟨W, hWd, fun z hz ↦ ?_⟩
    dsimp only
    rw [inv_entry_eq_neg_sum (hF.1 z hz) hij a b, Finset.mul_sum]
    exact hWe hz

/-- The pointwise inverse of a pole-bounded block upper-unitriangular matrix satisfies the same
pole bound. -/
theorem HasSlopePoleBound.inv [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} {μ : ι → ℤ} {c : ℂˣ}
    {F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ} (hF : HasSlopePoleBound q μ c F) :
    HasSlopePoleBound q μ c (fun z ↦ (F z)⁻¹) :=
  ⟨fun z hz ↦ (hF.1 z hz).inv, fun i j hij a b ↦
    hasSlopePoleBound_inv_upTo hF (μ j - μ i).toNat i j hij le_rfl a b⟩

theorem hasSlopePoleBound_iff_of_quotientGroup_mk_eq [DecidableEq ι] [∀ i, DecidableEq (r i)]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (μ : ι → ℤ) {c₁ c₂ : ℂˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂)
    (F : ℂ → Matrix (Σ i, r i) (Σ i, r i) ℂ) :
    HasSlopePoleBound q μ c₁ F ↔ HasSlopePoleBound q μ c₂ F := by
  rw [hasSlopePoleBound_iff_meromorphicOn hq, hasSlopePoleBound_iff_meromorphicOn hq,
    admissibleDomain_eq_of_quotientGroup_mk_eq hmk]

end PoleBound

end TauCeti

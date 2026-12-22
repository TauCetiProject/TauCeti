/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.ProfileBases
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.NumberTheory.NumberField.CMField.HermitianCount
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Determinant
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Finite volume of the arithmetic quotients of adelic unitary groups

Let `E` be a CM field and `V = (J, x)` a hermitian space of dimension `n` with an adelic frame of
signs `s`. The group `Γ_V` of rational points is a discrete subgroup of the adelic unitary group
`G(s)`, and `Γ_V.cutoffMeasure μ` is the measure that computes integrals over `Γ_V \ G(s)`
(`Subgroup.cutoffMeasure`). This file proves that the number of rational `n × t` matrices in a
moving compact set is integrable over `Γ_V \ G(s)` if `2 t < n`, a weak form of Weil's convergence
criterion for theta integrals. The case `t = 0` says that `Γ_V \ G(s)` has finite volume.

Reduction theory gives every `g ∈ G(s)` a rational basis of some dyadic profile `x ∈ ℤ^n` at the
point `x_V g`. The count at `g` is at most a constant times `4 ^ (f t ν)`, with `ν = ∑ i, max (-x i)
0` and `f` the number of infinite places. Once there is one basis of profile `x` there are at least
a constant times `4 ^ (f T)`, with `T = ∑ i, ∑ j, max (x i - x j) 0`, so the count is bounded by the
number of bases times `4 ^ (f (t ν - T))`. Bases with the same Gram matrix differ by `Γ_V`, so
unfolding bounds the integral of the number of bases by the number of Gram matrices, which is at
most a constant times `2 ^ (f P)`, with `P = ∑ i, ∑ j, max (x i + x j) 0`. The profile is nearly
symmetric about `0`, and for `2 t < n` this makes `4 t ν + 2 P - 4 T` at most a constant minus `∑ i,
|x i|`. The sum over `x` is then dominated by a product of geometric series.

## Main results

* `TauCeti.FramedHermitianSpace.hasOrbitCutoff_rationalPoints`: `Γ_V` acts on `G(s)` with an orbit
  cutoff, so that `Γ_V.cutoffMeasure μ` does compute integrals over `Γ_V \ G(s)`.
* `TauCeti.FramedHermitianSpace.lintegral_encard_setOf_inv_adelicFrame_mul_mem_lt_top` and
  `TauCeti.FramedHermitianSpace.lintegral_encard_setOf_inv_conj_mul_mem_lt_top`: the convergence, in
  the coordinates of the frame and in rational coordinates.
* `TauCeti.FramedHermitianSpace.isFiniteMeasure_cutoffMeasure_rationalPoints`: finite volume.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113 (1965),
  1–87, Proposition 8.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
* Adapted from `New.Core.sum_toNat_neg_add_le`, `New.Space.encard_profileBases_mul_le_lintegral`,
  `New.Space.lintegral_ne_top_of_le_encard_profileBases`, `New.Space.lintegral_encard_ne_top` and
  `New.Space.isFiniteMeasure_quotMeasure` in `src/Lib/Adelic/Reduction/FiniteVolume.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open MeasureTheory Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal ENNReal Pointwise

namespace TauCeti.FramedHermitianSpace

/-! ### Exponents -/

/-- The inequality of exponents. Write `ν = ∑ max (-x i) 0`, `P = ∑ max (x i + x j) 0` and
`T = ∑ max (x i - x j) 0`. If `|x (σ i) + x i| ≤ B` for a permutation `σ`, and `2 m` is less than
the number `N` of indices unless there are none, then
`4 m ν + 2 P + ∑ |x i| ≤ 4 T + 6 (N + 1) ^ 2 B`. -/
private theorem sum_toNat_neg_add_le {ι : Type*} [Fintype ι] {m B : ℕ}
    (hm : Nonempty ι → 2 * m < Fintype.card ι) {x : ι → ℤ} {σ : Equiv.Perm ι}
    (hσ : ∀ i, (x (σ i) + x i).natAbs ≤ B) :
    4 * (m * ∑ i, (-x i).toNat) + 2 * ∑ i, ∑ j, (x i + x j).toNat + ∑ i, (x i).natAbs ≤
      4 * ∑ i, ∑ j, (x i - x j).toNat + 6 * ((Fintype.card ι + 1) ^ 2 * B) := by
  -- term by term, `∑ |x i| + 2 N ν + 2 P ≤ 2 ν + 4 T + O(B)`
  have hsum : ∑ i, ((x i).natAbs + ∑ j, 2 * ((-x (σ i)).toNat + (x i + x j).toNat)) ≤
      ∑ i, ((-x i).toNat + (-x (σ i)).toNat + B +
        ∑ j, ((x i - x j).toNat + 3 * (x i - x (σ j)).toNat + 5 * B)) := by
    gcongr with i _ j _
    · have := hσ i
      omega
    · have := hσ i
      have := hσ j
      omega
  -- the condition on `m` gives `(2 m + 1) ν ≤ N ν`
  have hmul : (2 * m + 1) * ∑ i, (-x i).toNat ≤ Fintype.card ι * ∑ i, (-x i).toNat := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hm ⟨i⟩)
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum,
    Equiv.sum_comp σ fun i ↦ (-x i).toNat, fun i ↦ Equiv.sum_comp σ fun j ↦ (x i - x j).toNat,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  lia

/-- A product of geometric series over `ℤ^ι` converges. -/
private theorem tsum_prod_inv_pow_natAbs_lt_top {ι : Type*} [Fintype ι] {q : ℝ≥0∞} (hq : 1 < q) :
    ∑' x : ι → ℤ, ∏ i, q⁻¹ ^ (x i).natAbs < ∞ := by
  have h : ∑' k : ℤ, q⁻¹ ^ k.natAbs < ∞ :=
    lt_of_le_of_lt (le_of_add_le_left (tsum_nat_add_neg CompleteLattice.summable).ge)
      (by simp [tsum_add, hq])
  rw [← ENNReal.prod_tsum fun (_ : ι) (k : ℤ) ↦ q⁻¹ ^ k.natAbs]
  exact ENNReal.prod_lt_top fun _ _ ↦ h

/-! ### Unfolding -/

section Unfolding

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- Let `r T` be a basis of profile `x` at `x_V A T` with Gram matrix `T`, for each Gram matrix `T`
of a basis of profile `x` at any point, and let `B` contain every `g ∈ G(s)` whose adelic matrix
lies in `N N⁻¹`. Then the number of bases of profile `x` at `g` is at most the number of pairs of
`γ ∈ Γ_V` and `T` with `γ g ∈ A T B`. -/
private theorem encard_profileBases_mul_le_tsum {N : Set (GL ι 𝔸[E])} {x : ι → ℤ}
    {𝒯 : Set (Matrix ι ι E)} {A : Matrix ι ι E → adelicUnitaryGroup E s}
    {r : Matrix ι ι E → GL ι E} {B : Set (adelicUnitaryGroup E s)}
    (hB : ∀ g, adelicUnitaryGroup.toAdeleGL E s g ∈ N * N⁻¹ → g ∈ B)
    (hr : ∀ (g : adelicUnitaryGroup E s),
      ∀ Z ∈ GeneralLinearGroup.profileBases N x (MulOpposite.op g • V).adelicFrame,
      (Z : Matrix ι ι E)ᴴ * V.gram * Z ∈ 𝒯 ∧
      r ((Z : Matrix ι ι E)ᴴ * V.gram * Z) ∈ GeneralLinearGroup.profileBases N x
        (MulOpposite.op (A ((Z : Matrix ι ι E)ᴴ * V.gram * Z)) • V).adelicFrame ∧
      (r ((Z : Matrix ι ι E)ᴴ * V.gram * Z) : Matrix ι ι E)ᴴ * V.gram *
        r ((Z : Matrix ι ι E)ᴴ * V.gram * Z) = (Z : Matrix ι ι E)ᴴ * V.gram * Z)
    (w : ℝ≥0∞) (g : adelicUnitaryGroup E s) :
    (GeneralLinearGroup.profileBases N x (MulOpposite.op g • V).adelicFrame).encard * w ≤
      ∑' γ : V.rationalPoints, ∑' T : 𝒯,
        ((fun h ↦ (A T)⁻¹ * h) ⁻¹' B).indicator (fun _ ↦ w) (γ • g) := by
  -- a basis `Z` at `g` with Gram matrix `T` gives `γ = r T Z⁻¹ ∈ U(J)` with `γ g ∈ A T B`, and
  -- `Z` is determined by `(T, γ)`
  let Bases := GeneralLinearGroup.profileBases N x (MulOpposite.op g • V).adelicFrame
  let F (T : 𝒯) : adelicUnitaryGroup E s → ℝ≥0∞ :=
    ((fun h ↦ (A T)⁻¹ * h) ⁻¹' B).indicator fun _ ↦ w
  let T (Z : Bases) : 𝒯 := ⟨((Z : GL ι E) : Matrix ι ι E)ᴴ * V.gram * (Z : GL ι E),
    (hr g Z Z.property).1⟩
  have hu (Z : Bases) : r (T Z) * (Z : GL ι E)⁻¹ ∈ unitaryGroupOf V.gram :=
    mem_unitaryGroupOf_iff.2 (by
      simpa only [Units.val_mul, star_eq_conjTranspose, GeneralLinearGroup.coe_inv] using
        conjTranspose_mul_inv_mul_mul_mul_inv (isUnits_det_units _) (hr g Z Z.property).2.2.symm)
  let γ (Z : Bases) : V.rationalPoints :=
    ⟨V.rationalEmbedding ⟨_, hu Z⟩, by rw [rationalPoints_def]; exact ⟨_, rfl⟩⟩
  have hinj : Function.Injective fun Z ↦ (T Z, γ Z) := by
    intro Z Z' h
    obtain ⟨hT, hγ⟩ := Prod.ext_iff.1 h
    have h' := congrArg Subtype.val (V.rationalEmbedding_injective (congrArg Subtype.val hγ))
    dsimp only at hT h'
    rw [hT] at h'
    exact Subtype.ext (inv_injective (mul_left_cancel h'))
  have hval (Z : Bases) : F (T Z) (γ Z • g) = w := by
    refine Set.indicator_of_mem (s := _ ⁻¹' B) (hB _ ?_) fun _ ↦ w
    have h₁ := GeneralLinearGroup.mem_profileBases.1 (hr g Z Z.property).2.1
    have h₂ := GeneralLinearGroup.mem_profileBases.1 Z.property
    have h := Set.mul_mem_mul h₁ (Set.inv_mem_inv.2 h₂)
    have hE : adelicUnitaryGroup.toAdeleGL E s (γ Z) = V.adelicFrame⁻¹ *
        (GeneralLinearGroup.map (algebraMap E 𝔸[E]) (r (T Z) * (Z : GL ι E)⁻¹) * V.adelicFrame) :=
      eq_inv_mul_of_mul_eq (V.adelicFrame_mul_toAdeleGL_rationalEmbedding ⟨_, hu Z⟩)
    rw [adelicFrame_smul, adelicFrame_smul] at h
    convert h using 1
    rw [Subgroup.smul_def, smul_eq_mul, map_mul, map_mul, map_inv, hE]
    simp only [map_mul, map_inv, MulOpposite.unop_op, T]
    group
  calc
    _ = ∑' Z : Bases, F (T Z) (γ Z • g) := by simp only [hval, ENNReal.tsum_set_const, Bases]
    _ ≤ ∑' q : 𝒯 × V.rationalPoints, F q.1 (q.2 • g) :=
      tsum_comp_le_tsum_of_injective hinj fun q ↦ F q.1 (q.2 • g)
    _ = _ := by rw [tsum_prod', tsum_comm]

/-- For a compact set `N ⊆ GL_n(𝔸)` there are a compact set `B ⊆ G(s)` and points `A x T ∈ G(s)`
such that the number of bases of profile `x` at `x_V g` for `N` is at most the number of pairs of
`γ ∈ Γ_V` and `T` with `γ g ∈ A x T B`. Here `T` runs through a set `𝒯 x` that contains the Gram
matrices of all bases of profile `x`. -/
private theorem exists_isCompact_forall_encard_profileBases_mul_le_tsum {N : Set (GL ι 𝔸[E])}
    (hN : IsCompact N) {𝒯 : (ι → ℤ) → Set (Matrix ι ι E)}
    (h𝒯 : ∀ (x : ι → ℤ) (g : adelicUnitaryGroup E s),
      ∀ Z ∈ GeneralLinearGroup.profileBases N x (MulOpposite.op g • V).adelicFrame,
        (Z : Matrix ι ι E)ᴴ * V.gram * Z ∈ 𝒯 x) :
    ∃ (B : Set (adelicUnitaryGroup E s)) (A : (ι → ℤ) → Matrix ι ι E → adelicUnitaryGroup E s),
      IsCompact B ∧ ∀ (x : ι → ℤ) (w : ℝ≥0∞) (g : adelicUnitaryGroup E s),
        (GeneralLinearGroup.profileBases N x (MulOpposite.op g • V).adelicFrame).encard * w ≤
          ∑' γ : V.rationalPoints, ∑' T : 𝒯 x,
            ((fun h ↦ (A x T)⁻¹ * h) ⁻¹' B).indicator (fun _ ↦ w) (γ • g) := by
  -- for each profile `x` and Gram matrix `T` that occur, fix a point `A x T` and a basis `r x T`
  let Occurs (x : ι → ℤ) (T : Matrix ι ι E) : Prop := ∃ (g : adelicUnitaryGroup E s) (Z : GL ι E),
    Z ∈ GeneralLinearGroup.profileBases N x (MulOpposite.op g • V).adelicFrame ∧
      (Z : Matrix ι ι E)ᴴ * V.gram * Z = T
  choose! A r hr hgram_r using fun x T (hT : Occurs x T) ↦ hT
  refine ⟨adelicUnitaryGroup.toAdeleMatrix E s ⁻¹' (Units.val '' (N * N⁻¹)), A,
    (adelicUnitaryGroup.isClosedEmbedding_toAdeleMatrix s).isCompact_preimage
      ((hN.mul hN.inv).image Units.continuous_val), fun x w g ↦ ?_⟩
  exact V.encard_profileBases_mul_le_tsum (r := r x)
    (B := adelicUnitaryGroup.toAdeleMatrix E s ⁻¹' (Units.val '' (N * N⁻¹)))
    (fun g hg ↦ ⟨_, hg, by simp⟩)
    (fun g Z hZ ↦ ⟨h𝒯 x g Z hZ, hr x _ ⟨g, Z, hZ, rfl⟩, hgram_r x _ ⟨g, Z, hZ, rfl⟩⟩) w g

/-- The rational points `Γ_V` are countable, as a discrete subgroup of `G(s)`. -/
instance countable_rationalPoints : Countable V.rationalPoints :=
  V.rationalPoints.countable_of_discreteTopology

/-- The rational points `Γ_V`, a discrete subgroup, act on `G(s)` with an orbit cutoff. -/
instance hasOrbitCutoff_rationalPoints [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] :
    HasOrbitCutoff (.count : Measure V.rationalPoints) (adelicUnitaryGroup E s) := by
  have : IsClosed (V.rationalPoints : Set (adelicUnitaryGroup E s)) :=
    Subgroup.isClosed_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed _

/-- **Unfolding a sum over bases.** Let `N ⊆ GL_n(𝔸)` be compact, and suppose that `f g` is at most
`ω x` times the number of rational bases of some profile `x` for `N` at the point `x_V g`. Bases
with the same Gram matrix differ by `Γ_V`, and there are
`O(2 ^ (f * ∑ i, ∑ j, max (x i + x j) 0))` Gram matrices of profile `x`, where `f` is the number of
infinite places. So the integral of `f` over `Γ_V \ G(s)` is finite if `ω x` times this power of
`2` is summable. -/
theorem lintegral_cutoffMeasure_lt_top_of_le_encard_profileBases
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    (μ : Measure (adelicUnitaryGroup E s)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {N : Set (GL ι 𝔸[E])} (hN : IsCompact N) {ω : (ι → ℤ) → ℝ≥0∞}
    (hω : ∑' x : ι → ℤ, 2 ^ (Fintype.card (InfinitePlace E) * ∑ i, ∑ j, (x i + x j).toNat) *
      ω x < ∞)
    {f : adelicUnitaryGroup E s → ℝ≥0∞}
    (hf : ∀ g, ∃ x : ι → ℤ, f g ≤ (GeneralLinearGroup.profileBases N x
      (MulOpposite.op g • V).adelicFrame).encard * ω x) :
    ∫⁻ g, f g ∂V.rationalPoints.cutoffMeasure μ < ∞ := by
  -- the scaled entries of the Gram matrices lie in a compact set; this bounds their number
  obtain ⟨S, hS, hgram⟩ := exists_isCompact_forall_twoInf_zpow_mul_gram_mem s hN
  obtain ⟨C, hC⟩ :=
    TauCeti.NumberField.IsCMField.exists_encard_setOf_isHermitian_twoInf_zpow_mul_mem_le
      (hS.matrix (m := ι) (n := ι))
  let 𝒯 (x : ι → ℤ) : Set (Matrix ι ι E) := {T | T.IsHermitian ∧ (Matrix.of fun i j ↦
    ((twoInf E ^ (-(x i + x j)) : 𝔸[E]ˣ) : 𝔸[E]) * algebraMap E 𝔸[E] (T i j)) ∈ S.matrix}
  obtain ⟨B, A, hB, hBA⟩ := V.exists_isCompact_forall_encard_profileBases_mul_le_tsum hN (𝒯 := 𝒯)
    fun x g Z hZ ↦ ⟨isHermitian_conjTranspose_mul_mul _ V.isHermitian_gram,
      fun i j ↦ hgram (MulOpposite.op g • V) x Z hZ i j⟩
  -- `F (x, T)` is `ω x` times the indicator of `A x T * B`
  let F (p : Σ x, 𝒯 x) : adelicUnitaryGroup E s → ℝ≥0∞ :=
    ((fun g ↦ (A p.1 p.2)⁻¹ * g) ⁻¹' B).indicator fun _ ↦ ω p.1
  have hF (p : Σ x, 𝒯 x) : Measurable (F p) :=
    measurable_const.indicator (measurable_const_mul (A p.1 p.2)⁻¹ hB.measurableSet)
  have hle (g : adelicUnitaryGroup E s) : f g ≤
      ∫⁻ γ : V.rationalPoints, ∑' p, F p (γ • g) ∂.count := by
    obtain ⟨x, hx⟩ := hf g
    rw [lintegral_count]
    refine (hx.trans (hBA x (ω x) g)).trans ?_
    exact tsum_le_tsum fun γ ↦
      tsum_comp_le_tsum_of_injective (sigma_mk_injective (i := x)) fun p ↦ F p (γ • g)
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    measurableSMul₂_of_countable
  have : Countable E := Countable.of_moduleFinite (R := ℚ)
  have : Countable (Matrix ι ι E) := inferInstanceAs (Countable (ι → ι → E))
  calc
    ∫⁻ g, f g ∂V.rationalPoints.cutoffMeasure μ
      ≤ ∫⁻ g, ∫⁻ γ : V.rationalPoints, ∑' p, F p (γ • g) ∂.count
          ∂V.rationalPoints.cutoffMeasure μ := lintegral_mono hle
    _ = ∑' p, ∫⁻ g, F p g ∂μ := by
      rw [← lintegral_tsum fun p ↦ (hF p).aemeasurable]
      exact lintegral_cutoffMeasure_lintegral (.tsum hF)
    -- each pair `(x, T)` contributes at most `ω x` times the measure of `A x T * B`
    _ ≤ ∑' p : Σ x, 𝒯 x, ω p.1 * μ B := tsum_le_tsum fun p ↦ by
      grw [lintegral_indicator_const_le, measure_preimage_mul]
    _ = (∑' x, (𝒯 x).encard * ω x) * μ B := by
      simp_rw [ENNReal.tsum_mul_right, tsum_sigma', ENNReal.tsum_set_const]
    _ ≤ C * (∑' x : ι → ℤ, 2 ^ (Fintype.card (InfinitePlace E) *
          ∑ i, ∑ j, (x i + x j).toNat) * ω x) * μ B := by
      rw [← ENNReal.tsum_mul_left]
      refine mul_le_mul_left (tsum_le_tsum fun x ↦ ?_) _
      dsimp only
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      have h : ((𝒯 x).encard : ℝ≥0∞) ≤ _ := ENat.toENNReal_le.2 (hC fun i j ↦ x i + x j)
      simpa using h
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hω) hB.measure_lt_top

end Unfolding

/-! ### Convergence -/

/-- The inequality `sum_toNat_neg_add_le` as an inequality of powers of `q`, `q ^ 2 = 2 ^ f`. -/
private theorem four_pow_mul_two_pow_mul_pow_le {ι : Type*} [Fintype ι] {f m B : ℕ} {q : ℝ≥0∞}
    (hq : q ^ 2 = 2 ^ f) (hq1 : 1 ≤ q) (hm : Nonempty ι → 2 * m < Fintype.card ι) {x : ι → ℤ}
    {σ : Equiv.Perm ι} (hσ : ∀ i, (x (σ i) + x i).natAbs ≤ B) :
    4 ^ (f * (m * ∑ i, (-x i).toNat)) * 2 ^ (f * ∑ i, ∑ j, (x i + x j).toNat) *
        q ^ ∑ i, (x i).natAbs ≤
      q ^ (6 * ((Fintype.card ι + 1) ^ 2 * B)) * 2 ^ (2 * f * ∑ i, ∑ j, (x i - x j).toNat) := by
  have h2 (k : ℕ) : (2 : ℝ≥0∞) ^ (f * k) = q ^ (2 * k) := by rw [pow_mul, ← hq, ← pow_mul]
  have h4 (k : ℕ) : (4 : ℝ≥0∞) ^ (f * k) = q ^ (4 * k) := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul, mul_left_comm, h2]
    ring_nf
  rw [h4, h2, mul_assoc 2 f, mul_left_comm 2 f, h2, ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hq1 ((sum_toNat_neg_add_le hm hσ).trans_eq (by ring))

/-- A square root `q` of `2 ^ f` in `ℝ≥0∞`. -/
private theorem exists_sq_eq_two_pow {f : ℕ} (hf : f ≠ 0) :
    ∃ q : ℝ≥0∞, q ^ 2 = 2 ^ f ∧ 1 < q ∧ q ≠ ∞ := by
  have hq : ((2 ^ f : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = 2 ^ f := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  refine ⟨_, hq, (ENNReal.pow_lt_pow_left_iff two_ne_zero).1 ?_, fun h ↦ ?_⟩
  · rw [one_pow, hq]
    exact one_lt_pow₀ (by norm_num) hf
  · rw [h, ENNReal.top_pow two_ne_zero] at hq
    exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top hq.symm

/-- Solving `a P Q ≤ K b` and `b ≤ R e` for `a`. -/
private theorem mul_le_mul_mul_inv_div {a b C e K P Q R : ℝ≥0∞} (hP : P ≠ 0) (hP' : P ≠ ∞)
    (hQ : Q ≠ 0) (hQ' : Q ≠ ∞) (h : a * P * Q ≤ K * b) (hb : b ≤ R * e) :
    C * a ≤ e * (C * K * R * Q⁻¹ / P) := by
  have ha : a ≤ K * (R * e) / Q / P := by
    rw [ENNReal.le_div_iff_mul_le (.inl hP) (.inl hP'),
      ENNReal.le_div_iff_mul_le (.inl hQ) (.inl hQ')]
    exact h.trans (by gcongr)
  calc C * a ≤ C * (K * (R * e) / Q / P) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

section Convergence

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  (μ : Measure (adelicUnitaryGroup E s)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- **A weak form of Weil's convergence criterion.** Let `V = (J, x)` be a hermitian space of
dimension `n` with an adelic frame and `Ω` a compact set of adelic `n × t` matrices, with `2 t < n`
unless `n = 0`. The number of rational `n × t` matrices `ξ` with `(x g)⁻¹ ξ ∈ Ω` has a finite
integral over `Γ_V \ G(s)`. -/
theorem lintegral_encard_setOf_inv_adelicFrame_mul_mem_lt_top {τ : Type*} [Fintype τ]
    {Ω : Set (Matrix ι τ 𝔸[E])} (hΩ : IsCompact Ω)
    (hτ : Nonempty ι → 2 * Fintype.card τ < Fintype.card ι) :
    ∫⁻ g, {ξ : Matrix ι τ E | (((MulOpposite.op g • V).adelicFrame⁻¹ : GL ι 𝔸[E]) :
      Matrix ι ι 𝔸[E]) * ξ.map (algebraMap E 𝔸[E]) ∈ Ω}.encard
        ∂V.rationalPoints.cutoffMeasure μ < ∞ := by
  -- reduction theory gives every `g` a basis of some profile `x`
  obtain ⟨M, c, hM, hbasis⟩ :=
    GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem (K := E)
      (ι := ι)
  obtain ⟨B, hB⟩ := exists_forall_exists_perm_natAbs_add_le s hM c
  obtain ⟨C, hC⟩ := GeneralLinearGroup.exists_encard_setOf_inv_mul_map_mem_le hM hΩ
  obtain ⟨N, hN, hmany⟩ :=
    GeneralLinearGroup.exists_isCompact_forall_two_pow_le_mul_encard_profileBases hM
  set f := Fintype.card (InfinitePlace E) with hf
  have hdeg : Module.finrank ℚ E = 2 * f := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyComplex.nrRealPlaces_eq_zero,
      zero_add, hf, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  obtain ⟨q, hq, hq1, hqtop⟩ := exists_sq_eq_two_pow (f := f) Fintype.card_ne_zero
  set R : ℝ≥0∞ := (2 ^ f * NNReal.sqrt ‖discr E‖₊) ^ (Fintype.card ι * Fintype.card ι)
  set K₀ : ℝ≥0∞ := q ^ (6 * ((Fintype.card ι + 1) ^ 2 * B))
  let P (x : ι → ℤ) : ℝ≥0∞ := 2 ^ (f * ∑ i, ∑ j, (x i + x j).toNat)
  let ω (x : ι → ℤ) : ℝ≥0∞ := C * K₀ * R * (∏ i, q⁻¹ ^ (x i).natAbs) / P x
  refine V.lintegral_cutoffMeasure_lt_top_of_le_encard_profileBases μ hN (ω := ω) ?_ fun g ↦ ?_
  · -- `P x` cancels, and a product of geometric series remains
    calc ∑' x, P x * ω x ≤ ∑' x : ι → ℤ, C * K₀ * R * ∏ i, q⁻¹ ^ (x i).natAbs :=
          tsum_le_tsum fun x ↦ ENNReal.mul_div_le
      _ < ∞ := by
        rw [ENNReal.tsum_mul_left]
        refine ENNReal.mul_lt_top ?_ (tsum_prod_inv_pow_natAbs_lt_top hq1)
        simp only [K₀, R]
        finiteness
  obtain ⟨x, Y, hY, hx⟩ := hbasis (MulOpposite.op g • V).adelicFrame
  have hne : (GeneralLinearGroup.profileBases M x (MulOpposite.op g • V).adelicFrame).Nonempty :=
    ⟨Y, GeneralLinearGroup.mem_profileBases.2 hY⟩
  obtain ⟨σ, hσ⟩ := hB _ x hne (hx (by rw [ideleNorm_det_adelicFrame]; simp))
  have hmany := hmany x _ hne
  rw [hdeg] at hmany
  refine ⟨x, (ENat.toENNReal_le.2 (hC x _ hne)).trans ?_⟩
  have h := mul_le_mul_mul_inv_div (C := C) (by positivity) (by finiteness)
    (pow_ne_zero _ (zero_lt_one.trans hq1).ne') (by finiteness)
    (four_pow_mul_two_pow_mul_pow_le hq hq1.le hτ hσ) hmany
  simpa [ω, P, Finset.prod_pow_eq_pow_sum, ENNReal.inv_pow] using h

/-- **Weil's convergence criterion for `2 t < n`, in rational coordinates.** Identify `G(s)` with
the adelic points of `U(J)` by `g ↦ x g x⁻¹`. For a compact set `Ω` of adelic `n × t` matrices, with
`2 t < n` unless `n = 0`, the number of rational `n × t` matrices `ξ` with `(x g x⁻¹)⁻¹ ξ ∈ Ω` has a
finite integral over `Γ_V \ G(s)`. -/
theorem lintegral_encard_setOf_inv_conj_mul_mem_lt_top {τ : Type*} [Fintype τ]
    {Ω : Set (Matrix ι τ 𝔸[E])} (hΩ : IsCompact Ω)
    (hτ : Nonempty ι → 2 * Fintype.card τ < Fintype.card ι) :
    ∫⁻ g, {ξ : Matrix ι τ E | (((V.adelicFrame * adelicUnitaryGroup.toAdeleGL E s g *
      V.adelicFrame⁻¹)⁻¹ : GL ι 𝔸[E]) : Matrix ι ι 𝔸[E]) *
        ξ.map (algebraMap E 𝔸[E]) ∈ Ω}.encard ∂V.rationalPoints.cutoffMeasure μ < ∞ := by
  -- `(x g)⁻¹ ξ = x⁻¹ (x g x⁻¹)⁻¹ ξ` lies in the compact set `x⁻¹ Ω`
  refine lt_of_le_of_lt (lintegral_mono fun g ↦ ENat.toENNReal_le.2 (Set.encard_le_encard ?_))
    (V.lintegral_encard_setOf_inv_adelicFrame_mul_mem_lt_top μ (hΩ.image (f := fun η ↦
      ((V.adelicFrame⁻¹ : GL ι 𝔸[E]) : Matrix ι ι 𝔸[E]) * η) (by fun_prop)) hτ)
  intro ξ hξ
  refine ⟨_, hξ, ?_⟩
  dsimp only
  rw [← Matrix.mul_assoc, ← Units.val_mul, adelicFrame_smul]
  congr 2
  simp only [MulOpposite.unop_op]
  group

/-- **Finite volume.** For a hermitian space `V` with an adelic frame of signs `s` over a CM field,
the quotient `Γ_V \ G(s)` of the adelic unitary group by the rational points has finite volume. -/
instance isFiniteMeasure_cutoffMeasure_rationalPoints :
    IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ) := by
  -- the case `t = 0`: there is one matrix with no columns
  refine ⟨?_⟩
  have h := V.lintegral_encard_setOf_inv_adelicFrame_mul_mem_lt_top μ (τ := Empty) isCompact_univ
    fun _ ↦ by simp [Fintype.card_pos]
  have h1 (g : adelicUnitaryGroup E s) : {ξ : Matrix ι Empty E |
      (((MulOpposite.op g • V).adelicFrame⁻¹ : GL ι 𝔸[E]) : Matrix ι ι 𝔸[E]) *
        ξ.map (algebraMap E 𝔸[E]) ∈ Set.univ}.encard = 1 :=
    Set.encard_eq_one.2 ⟨0, Set.eq_singleton_iff_unique_mem.2
      ⟨Set.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  simpa only [h1, ENat.toENNReal_one, lintegral_one] using h

end Convergence

end TauCeti.FramedHermitianSpace

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Topology.UniformSpace.Matrix
import TauCeti.Analysis.MeanInequalities.ScaledYoung
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.DotProductBounds
import TauCeti.Topology.Algebra.Support

/-!
# Localization estimates for Gårding's inequality

This module collects the partition-by-squares construction and pointwise energy estimate used in
`Bornology.IsBounded.exists_garding_of_uniformContinuousOn`. Uniform continuity and boundedness
of the domain give a finite cover with small entrywise oscillation and smooth square weights
`∑ J_k² = 1` (`Bornology.IsBounded.exists_garding_partition`). The exported estimate bounds the
frozen-tensor localized energy by the variable-coefficient energy plus the oscillation and
lower-order terms (`TauCeti.PDE.localized_energy_le`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- A smooth partition by squares adapted to a finite cover of a bounded open set, together with
frozen coefficient tensors whose entries approximate `A` on `Ω ∩ Function.support (J k)` for
every `k ∈ s`. -/
theorem _root_.Bornology.IsBounded.exists_garding_partition {Ω : Opens (EuclideanSpace ℝ ι)}
    [Finite κ]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    (hAc : UniformContinuousOn A Ω) {δ_entry : ℝ} (hδ_entry : 0 < δ_entry) :
    ∃ (s : Finset Ω) (J : Ω → EuclideanSpace ℝ ι → ℝ) (M Λ : ℝ),
      1 ≤ M ∧ 0 < Λ ∧
      (∀ k, ContDiff ℝ ∞ (J k)) ∧
      (∀ k, HasCompactSupport (J k)) ∧
      (∀ k ∈ s, ∀ x, |J k x| ≤ M) ∧
      (∀ k ∈ s, ∀ x, ‖∇ (J k) x‖ ≤ M) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), ∑ k ∈ s, J k x ^ 2 = 1) ∧
      (∀ k ∈ s, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), J k x ≠ 0 →
        ∀ q q', |A x q q' - A k.val q q'| ≤ δ_entry) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ q q', |A x q q'| ≤ Λ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  -- Uniform continuity gives a spatial modulus on `Ω` for each entry.
  have huc (p q : κ × ι) := Metric.uniformContinuousOn_iff.mp
    (hAc.matrix_elem p q)
  choose δ hδ hδA using fun (p q : κ × ι) => huc p q δ_entry hδ_entry
  let δ₀ : ℝ := if h : Nonempty ((κ × ι) × (κ × ι)) then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h)
      (fun r : (κ × ι) × (κ × ι) => δ r.1 r.2) else 1
  have hδ₀pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro r _
      exact hδ r.1 r.2
    · norm_num
  have hδ₀le (p q : κ × ι) : δ₀ ≤ δ p q := by
    dsimp only [δ₀]
    split_ifs with h
    · exact Finset.inf'_le _ (Finset.mem_univ (p, q))
    · exact (h ⟨(p, q)⟩).elim
  -- Cover the compact closure of `Ω` by balls of radius `2δ/3` centred at points of `Ω`.
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ ι))) := hΩ.isCompact_closure
  have hcover : closure (Ω : Set (EuclideanSpace ℝ ι)) ⊆
      ⋃ x : Ω, Metric.ball (x : EuclideanSpace ℝ ι) (2 * δ₀ / 3) := by
    intro y hy
    obtain ⟨x, hxΩ, hyx⟩ := (Metric.mem_closure_iff.mp hy) (2 * δ₀ / 3) (by positivity)
    exact Set.mem_iUnion.mpr ⟨⟨x, hxΩ⟩, by simpa [Metric.mem_ball, dist_comm] using hyx⟩
  have hUopen : ∀ x : Ω, IsOpen (Metric.ball (x : EuclideanSpace ℝ ι) (2 * δ₀ / 3)) :=
    fun _ => Metric.isOpen_ball
  obtain ⟨s, χ, hχ, _, _, hχsum⟩ :=
    hK.exists_contDiff_tsupport_subset_finset_sum_eq_one hUopen hcover
  -- Normalize the partition of unity to a partition by squares.
  let T : EuclideanSpace ℝ ι → ℝ := fun x => ∑ k ∈ s, χ k x
  let S : EuclideanSpace ℝ ι → ℝ := fun x => ∑ k ∈ s, χ k x ^ 2
  let D : EuclideanSpace ℝ ι → ℝ := fun x => S x + (1 - T x) ^ 2
  have hTcont : ContDiff ℝ ∞ T := ContDiff.sum fun k _ => (hχ k).1
  have hScont : ContDiff ℝ ∞ S := ContDiff.sum fun k _ => (hχ k).1.pow 2
  have hDcont : ContDiff ℝ ∞ D := hScont.add ((contDiff_const.sub hTcont).pow 2)
  have hDpos : ∀ x, 0 < D x := by
    intro x
    by_contra hnot
    have hSnn : 0 ≤ S x := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hsq : 0 ≤ (1 - T x) ^ 2 := sq_nonneg _
    have hzero : D x = 0 := le_antisymm (le_of_not_gt hnot) (add_nonneg hSnn hsq)
    have hsum0 := add_eq_zero_iff_of_nonneg_left hSnn hsq |>.mp hzero
    have hS0 : S x = 0 := hsum0.1
    have hχ0 : ∀ k ∈ s, χ k x = 0 := by
      intro k hk
      have hk0 : χ k x ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (χ k x))).mp hS0 k hk
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hk0
    have hT0 : T x = 0 := Finset.sum_eq_zero hχ0
    have hsq0 : (1 - T x) ^ 2 = 0 := hsum0.2
    have h1 : (1 : ℝ) = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq0
      linarith
    exact one_ne_zero h1
  let J : Ω → EuclideanSpace ℝ ι → ℝ :=
    fun k x => χ k x / Real.sqrt (D x)
  have hJcont : ∀ k, ContDiff ℝ ∞ (J k) := by
    intro k
    refine (hχ k).1.div (hDcont.sqrt fun x => (hDpos x).ne')
      fun x => (Real.sqrt_pos.2 (hDpos x)).ne'
  have hJcpt : ∀ k, HasCompactSupport (J k) := by
    intro k
    refine (hχ k).2.1.mono_of_eq_zero fun x hx => ?_
    have h0 : χ k x = 0 := by simpa only [Function.mem_support, not_not] using hx
    simp [J, h0]
  have hJsq : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
      ∑ k ∈ s, J k x ^ 2 = 1 := by
    intro x hx
    have hTx : T x = 1 := hχsum x hx
    have hDx : D x = S x := by simp [D, hTx]
    have hSpos : 0 < S x := by
      rw [← hDx]
      exact hDpos x
    have hsq : Real.sqrt (D x) ^ 2 = D x := Real.sq_sqrt (hDpos x).le
    calc ∑ k ∈ s, J k x ^ 2 = ∑ k ∈ s, χ k x ^ 2 / (Real.sqrt (D x)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [J, div_pow, Real.sq_sqrt (hDpos x).le]
      _ = S x / (Real.sqrt (D x)) ^ 2 := by rw [← Finset.sum_div]
      _ = S x / S x := by rw [hsq, hDx]
      _ = 1 := div_self hSpos.ne'
  -- A uniform bound for the square weights and their gradients.
  have hex (k : Ω) : ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |J k x| ≤ M) ∧
      ∀ x, ‖∇ (J k) x‖ ≤ M :=
    (hJcont k |>.of_le (by simp)).exists_abs_le_and_norm_gradient_le (hJcpt k)
  choose Mk hMk0 hMkJ hMkg using hex
  let M : ℝ := (∑ k ∈ s, Mk k) + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ k ∈ s, Mk k := Finset.sum_nonneg fun k _ => hMk0 k
    dsimp only [M]
    linarith
  have hMk_le : ∀ k ∈ s, Mk k ≤ M := by
    intro k hk
    have hsum : Mk k ≤ ∑ l ∈ s, Mk l :=
      Finset.single_le_sum (fun l _ => hMk0 l) hk
    dsimp only [M]
    linarith
  let Λ : ℝ := δ_entry + ∑ l ∈ s, ∑ p : κ × ι, ∑ r : κ × ι, |A l.val p r|
  have hΛpos : 0 < Λ := by
    have hnn : (0 : ℝ) ≤ ∑ l ∈ s, ∑ p : κ × ι, ∑ r : κ × ι, |A l.val p r| :=
      Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => abs_nonneg _
    dsimp only [Λ]
    linarith
  refine ⟨s, J, M, Λ, hM1, hΛpos, hJcont, hJcpt, ?_, ?_, hJsq, ?_, ?_⟩
  · intro k hk x
    exact (hMkJ k x).trans (hMk_le k hk)
  · intro k hk x
    exact (hMkg k x).trans (hMk_le k hk)
  · -- Oscillation on the support of `J k`.
    intro k _ x hxΩ hJx q q'
    have hχx : χ k x ≠ 0 := by
      intro h0
      exact hJx (by simp [J, h0])
    have hxsupp : x ∈ tsupport (χ k) := subset_tsupport _ (by
      simpa only [Function.mem_support] using hχx)
    have hxk : dist x (k : EuclideanSpace ℝ ι) < 2 * δ₀ / 3 := by
      have hmem := (hχ k).2.2 hxsupp
      simpa only [Metric.mem_ball] using hmem
    have hlt : dist x (k : EuclideanSpace ℝ ι) < δ₀ := by linarith
    have hdist := hδA q q' x hxΩ k.val k.property (hlt.trans_le (hδ₀le q q'))
    rw [Real.dist_eq] at hdist
    exact hdist.le
  · -- A uniform entrywise bound for `A` on `Ω`, from the oscillation estimate.
    intro x hxΩ q q'
    have hsum1 : ∑ k ∈ s, J k x ^ 2 = 1 := hJsq x (subset_closure hxΩ)
    have hex : ∃ k ∈ s, J k x ≠ 0 := by
      by_contra h
      push Not at h
      have hzero : ∑ k ∈ s, J k x ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [h k hk]
      linarith
    obtain ⟨k, hk, hJk⟩ := hex
    have hdiff : |A x q q' - A k.val q q'| ≤ δ_entry := by
      have hχx : χ k x ≠ 0 := by
        intro h0
        exact hJk (by simp [J, h0])
      have hxsupp : x ∈ tsupport (χ k) := subset_tsupport _ (by
        simpa only [Function.mem_support] using hχx)
      have hxk : dist x (k : EuclideanSpace ℝ ι) < 2 * δ₀ / 3 := by
        have hmem := (hχ k).2.2 hxsupp
        simpa only [Metric.mem_ball] using hmem
      have hlt : dist x (k : EuclideanSpace ℝ ι) < δ₀ := by linarith
      have hdist := hδA q q' x hxΩ k.val k.property (hlt.trans_le (hδ₀le q q'))
      rw [Real.dist_eq] at hdist
      exact hdist.le
    have hAk : |A k.val q q'| ≤
        ∑ l ∈ s, ∑ p : κ × ι, ∑ r : κ × ι, |A l.val p r| := by
      calc |A k.val q q'| ≤ ∑ r : κ × ι, |A k.val q r| :=
            Finset.single_le_sum (fun r _ => abs_nonneg (A k.val q r)) (Finset.mem_univ q')
        _ ≤ ∑ p : κ × ι, ∑ r : κ × ι, |A k.val p r| :=
            Finset.single_le_sum (fun p _ =>
              Finset.sum_nonneg fun r _ => abs_nonneg (A k.val p r)) (Finset.mem_univ q)
        _ ≤ ∑ l ∈ s, ∑ p : κ × ι, ∑ r : κ × ι, |A l.val p r| := by
            refine Finset.single_le_sum (s := s)
              (f := fun l : Ω => ∑ p : κ × ι, ∑ r : κ × ι, |A l.val p r|) ?_ hk
            intro l _
            exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => abs_nonneg _
    have htri : |A x q q'| ≤ |A x q q' - A k.val q q'| + |A k.val q q'| := by
      have h := abs_add_le (A x q q' - A k.val q q') (A k.val q q')
      simpa only [sub_add_cancel] using h
    exact htri.trans (by linarith)

/-- **Pointwise localized energy estimate.** For a partition by squares `∑ J_k² = 1` on `Ω`,
nonnegative `M`, `Λ`, `δ_entry`, and `η > 0`, with `|J_k|, ‖∇J_k‖ ≤ M`, and
`|A| ≤ Λ` on `Ω`, and `A` oscillating by at most `δ_entry` on
`Ω ∩ Function.support (J k)` for `k ∈ s`,
the sum of the frozen-tensor energies of `J_k G + V ⊗ ∇J_k` is at most the variable-coefficient
energy `G · A(x) G`, plus a gradient error `(δ_entry * #(κ×ι) + η) G·G` and a value error
`C V·V` with `C` independent of `x`, `G` and `V`. -/
lemma localized_energy_le {Ω : Opens (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {s : Finset Ω} {J : Ω → EuclideanSpace ℝ ι → ℝ} {M Λ δ_entry η : ℝ}
    (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hδ0 : 0 ≤ δ_entry) (hη0 : 0 < η)
    (hJM : ∀ k ∈ s, ∀ x, |J k x| ≤ M)
    (hJg : ∀ k ∈ s, ∀ x, ‖∇ (J k) x‖ ≤ M)
    (hJsq : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), ∑ k ∈ s, J k x ^ 2 = 1)
    (hosc : ∀ k ∈ s, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), J k x ≠ 0 →
      ∀ q q', |A x q q' - A k.val q q'| ≤ δ_entry)
    (hAb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ q q', |A x q q'| ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ (G : κ × ι → ℝ) (V : κ → ℝ),
      ∑ k ∈ s, (fun q => J k x * G q + V q.1 * ∇ (J k) x q.2) ⬝ᵥ
          (A k.val *ᵥ fun q => J k x * G q + V q.1 * ∇ (J k) x q.2) ≤
        G ⬝ᵥ (A x *ᵥ G) + δ_entry * (Fintype.card (κ × ι) : ℝ) * (G ⬝ᵥ G) +
          η * (G ⬝ᵥ G) + C * (V ⬝ᵥ V) := by
  classical
  let N : ℝ := (Fintype.card κ : ℝ)
  let I : ℝ := (Fintype.card ι : ℝ)
  let D : ℝ := (Fintype.card (κ × ι) : ℝ)
  let S : ℝ := (s.card : ℝ)
  let Bc : ℝ := 2 * Λ * S * I * M ^ 2
  let Ccross : ℝ := Bc ^ 2 * (D + 1) * N / (2 * η)
  let Cself : ℝ := Λ * S * I ^ 2 * M ^ 2 * N
  refine ⟨Ccross + Cself, by dsimp only [Ccross, Cself]; positivity, ?_⟩
  intro x hx G V
  let g : Ω → EuclideanSpace ℝ ι := fun k => ∇ (J k) x
  let H : Ω → κ × ι → ℝ := fun k q => V q.1 * g k q.2
  let W : Ω → κ × ι → ℝ := fun k q => J k x * G q + H k q
  let SG : ℝ := ∑ q : κ × ι, |G q|
  let SV : ℝ := ∑ i : κ, |V i|
  let gsum : Ω → ℝ := fun k => ∑ α : ι, |g k α|
  have hJsq_x : ∑ k ∈ s, J k x ^ 2 = 1 := hJsq x (subset_closure hx)
  have hGG : 0 ≤ G ⬝ᵥ G := Matrix.dotProduct_self_nonneg G
  have hSG2 : SG ^ 2 ≤ D * (G ⬝ᵥ G) := by
    simpa only [SG, D] using Matrix.sq_sum_abs_le_card_mul_dotProduct G
  have hSV2 : SV ^ 2 ≤ N * (V ⬝ᵥ V) := by
    simpa only [SV, N] using Matrix.sq_sum_abs_le_card_mul_dotProduct V
  have hgcoord : ∀ k ∈ s, ∀ α : ι, |g k α| ≤ M := by
    intro k hk α
    have hcoord : |g k α| ≤ ‖g k‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (g k) α
    exact hcoord.trans (by simpa only [g] using hJg k hk x)
  have hgsum_bound : ∀ k ∈ s, gsum k ≤ I * M := by
    intro k hk
    calc gsum k = ∑ α : ι, |g k α| := rfl
      _ ≤ ∑ _α : ι, M := Finset.sum_le_sum fun α _ => hgcoord k hk α
      _ = I * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSH : ∀ k, (∑ q : κ × ι, |H k q|) = SV * gsum k := by
    intro k
    simp only [H, SV, gsum, Fintype.sum_prod_type, abs_mul, g]
    rw [Finset.sum_mul_sum]
  have hJGsum : ∀ k, (∑ q : κ × ι, |(J k x • G) q|) = |J k x| * SG := by
    intro k
    simp only [SG, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [Finset.mul_sum]
  -- Exact expansion of the frozen-tensor quadratic form.
  have hquad : ∀ k : Ω,
      W k ⬝ᵥ (A k.val *ᵥ W k) =
        J k x ^ 2 * (G ⬝ᵥ (A k.val *ᵥ G)) +
          H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G)) +
          H k ⬝ᵥ (A k.val *ᵥ H k) := by
    intro k
    have hW : W k = J k x • G + H k := by
      ext q
      simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hW, Matrix.add_dotProduct_mulVec_add]
    have hdiag : (J k x • G) ⬝ᵥ (A k.val *ᵥ (J k x • G)) =
        J k x ^ 2 * (G ⬝ᵥ (A k.val *ᵥ G)) := by
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hdiag]
  have hdiag_sum : ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ (A k.val *ᵥ G)) =
      G ⬝ᵥ (A x *ᵥ G) +
        ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G)) := by
    calc ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ (A k.val *ᵥ G))
        = ∑ k ∈ s, (J k x ^ 2 * (G ⬝ᵥ (A x *ᵥ G)) +
            J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsub : G ⬝ᵥ ((A k.val - A x) *ᵥ G) =
              G ⬝ᵥ (A k.val *ᵥ G) - G ⬝ᵥ (A x *ᵥ G) := by
            rw [Matrix.sub_mulVec, dotProduct_sub]
          rw [hsub]; ring
      _ = (∑ k ∈ s, J k x ^ 2) * (G ⬝ᵥ (A x *ᵥ G)) +
            ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G)) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = G ⬝ᵥ (A x *ᵥ G) +
            ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G)) := by
          rw [hJsq_x, one_mul]
  have hterm1 : ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G)) ≤
      δ_entry * D * (G ⬝ᵥ G) := by
    calc ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G))
        ≤ ∑ k ∈ s, J k x ^ 2 * (δ_entry * D * (G ⬝ᵥ G)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hJ : J k x = 0
          · simp [hJ]
          · have hdiff : ∀ q q', |(A k.val - A x) q q'| ≤ δ_entry := by
              intro q q'
              have h := hosc k hk x hx hJ q q'
              rw [Matrix.sub_apply, abs_sub_comm]
              exact h
            have hq := Matrix.abs_dotProduct_mulVec_self_le_card hδ0 hdiff G
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hq) (sq_nonneg _)
      _ = (∑ k ∈ s, J k x ^ 2) * (δ_entry * D * (G ⬝ᵥ G)) := by
          rw [Finset.sum_mul]
      _ = δ_entry * D * (G ⬝ᵥ G) := by rw [hJsq_x, one_mul]
  have hcross_abs : ∀ k ∈ s,
      |H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G))| ≤
        2 * Λ * |J k x| * gsum k * SG * SV := by
    intro k _
    have hB : ∀ q q', |(A k.val + (A k.val)ᵀ) q q'| ≤ 2 * Λ := by
      intro q q'
      have h1 := hAb k.val k.property q q'
      have h2 := hAb k.val k.property q' q
      simp only [Matrix.add_apply, Matrix.transpose_apply]
      calc |A k.val q q' + A k.val q' q|
          ≤ |A k.val q q'| + |A k.val q' q| := abs_add_le _ _
        _ ≤ Λ + Λ := add_le_add h1 h2
        _ = 2 * Λ := by ring
    have h1 := Matrix.abs_dotProduct_mulVec_le_sum_abs hB (H k) (J k x • G)
    rw [hSH k, hJGsum k] at h1
    calc |H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G))|
        ≤ 2 * Λ * (SV * gsum k) * (|J k x| * SG) := h1
      _ = 2 * Λ * |J k x| * gsum k * SG * SV := by ring
  have hcross_sum :
      ∑ k ∈ s, H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G)) ≤
        Bc * SG * SV := by
    have hcoef0 : 0 ≤ 2 * Λ * SG * SV := by positivity
    calc ∑ k ∈ s, H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G))
        ≤ ∑ k ∈ s, 2 * Λ * |J k x| * gsum k * SG * SV :=
          Finset.sum_le_sum fun k hk => (le_abs_self _).trans (hcross_abs k hk)
      _ = (2 * Λ * SG * SV) * ∑ k ∈ s, |J k x| * gsum k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (2 * Λ * SG * SV) * ∑ _k ∈ s, M * (I * M) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoef0
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul (hJM k hk x) (hgsum_bound k hk)
            (Finset.sum_nonneg fun α _ => abs_nonneg _) hM0
      _ = Bc * SG * SV := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [S, Bc]; ring
  have hcross_final : Bc * SG * SV ≤ η * (G ⬝ᵥ G) + Ccross * (V ⬝ᵥ V) := by
    simpa only [Ccross, D, N] using TauCeti.scaled_mul_le (a := SG) (b := SV) (D := D) (N := N)
      (P := G ⬝ᵥ G) (Q := V ⬝ᵥ V) (η := η) (B := Bc)
      (by positivity) hη0 hGG hSG2 hSV2
  have hself : ∀ k ∈ s, H k ⬝ᵥ (A k.val *ᵥ H k) ≤ Λ * (SV * gsum k) ^ 2 := by
    intro k _
    have hAk : ∀ q q', |A k.val q q'| ≤ Λ := fun q q' => hAb k.val k.property q q'
    have h1 := Matrix.abs_dotProduct_mulVec_le_sum_abs hAk (H k) (H k)
    rw [hSH k] at h1
    calc H k ⬝ᵥ (A k.val *ᵥ H k) ≤ |H k ⬝ᵥ (A k.val *ᵥ H k)| := le_abs_self _
      _ ≤ Λ * (SV * gsum k) * (SV * gsum k) := h1
      _ = Λ * (SV * gsum k) ^ 2 := by ring
  have hself_sum : ∑ k ∈ s, H k ⬝ᵥ (A k.val *ᵥ H k) ≤ Cself * (V ⬝ᵥ V) := by
    have hcoef1 : 0 ≤ Λ * SV ^ 2 := mul_nonneg hΛ0 (sq_nonneg SV)
    calc ∑ k ∈ s, H k ⬝ᵥ (A k.val *ᵥ H k)
        ≤ ∑ k ∈ s, Λ * (SV * gsum k) ^ 2 := Finset.sum_le_sum hself
      _ = (Λ * SV ^ 2) * ∑ k ∈ s, gsum k ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (Λ * SV ^ 2) * (S * (I * M) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoef1
          calc ∑ k ∈ s, gsum k ^ 2 ≤ ∑ _k ∈ s, (I * M) ^ 2 :=
                Finset.sum_le_sum fun k hk =>
                  pow_le_pow_left₀ (Finset.sum_nonneg fun α _ => abs_nonneg _)
                    (hgsum_bound k hk) 2
            _ = S * (I * M) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Λ * S * I ^ 2 * M ^ 2) * SV ^ 2 := by ring
      _ ≤ (Λ * S * I ^ 2 * M ^ 2) * (N * (V ⬝ᵥ V)) := by
          have hcoef2 : 0 ≤ Λ * S * I ^ 2 * M ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hSV2 hcoef2
      _ = Cself * (V ⬝ᵥ V) := by simp only [Cself]; ring
  have hsum_exp :
      ∑ k ∈ s, W k ⬝ᵥ (A k.val *ᵥ W k) =
        (G ⬝ᵥ (A x *ᵥ G) +
          ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G))) +
        (∑ k ∈ s, H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G))) +
        ∑ k ∈ s, H k ⬝ᵥ (A k.val *ᵥ H k) := by
    rw [Finset.sum_congr rfl fun k _ => hquad k, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hdiag_sum]
  change ∑ k ∈ s, W k ⬝ᵥ (A k.val *ᵥ W k) ≤
    G ⬝ᵥ (A x *ᵥ G) + δ_entry * D * (G ⬝ᵥ G) +
      η * (G ⬝ᵥ G) + (Ccross + Cself) * (V ⬝ᵥ V)
  have hcross_le : ∑ k ∈ s, H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G)) ≤
      η * (G ⬝ᵥ G) + Ccross * (V ⬝ᵥ V) := hcross_sum.trans hcross_final
  calc ∑ k ∈ s, W k ⬝ᵥ (A k.val *ᵥ W k)
      = (G ⬝ᵥ (A x *ᵥ G) +
          ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G))) +
        (∑ k ∈ s, H k ⬝ᵥ ((A k.val + (A k.val)ᵀ) *ᵥ (J k x • G))) +
        ∑ k ∈ s, H k ⬝ᵥ (A k.val *ᵥ H k) := hsum_exp
    _ ≤ (G ⬝ᵥ (A x *ᵥ G) + δ_entry * D * (G ⬝ᵥ G)) +
        (η * (G ⬝ᵥ G) + Ccross * (V ⬝ᵥ V)) + Cself * (V ⬝ᵥ V) := by
        have h1 : G ⬝ᵥ (A x *ᵥ G) +
              ∑ k ∈ s, J k x ^ 2 * (G ⬝ᵥ ((A k.val - A x) *ᵥ G)) ≤
            G ⬝ᵥ (A x *ᵥ G) + δ_entry * D * (G ⬝ᵥ G) := by linarith [hterm1]
        exact add_le_add (add_le_add h1 hcross_le) hself_sum
    _ = G ⬝ᵥ (A x *ᵥ G) + δ_entry * D * (G ⬝ᵥ G) +
        η * (G ⬝ᵥ G) + (Ccross + Cself) * (V ⬝ᵥ V) := by ring

end TauCeti.PDE

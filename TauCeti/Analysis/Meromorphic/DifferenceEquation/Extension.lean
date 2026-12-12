/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.EndpointCharts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Meromorphic extension of local horizontal q-difference maps

For `0 < ‖q‖ < 1`, local germ solutions at `0` to `H₀(z) = L(z) H₀(qz) R(z)` extend uniquely to
meromorphic maps on `ℂ` (`existsUnique_extendFromZero`), yielding unique global extensions of local
horizontal maps from `0` to `ℂ` (`extendHorizontalFromZero`) and from `∞` to `ℙ¹ \ {0}`
(`extendHorizontalFromInfty`), compatibility with identities, compositions, inverses, and
rational/Laurent specializations, plus rational gluing
(`existsUnique_ratFunc_of_extendHorizontal_restrict_eq`).

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. **16** (2007), §4, Lemma 4.2 and Theorem 4.3.
* J. Sauloy, *Galois theory of Fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Supér. **36**
  (2003), §§1.1–1.2.
-/

public noncomputable section

open Filter Matrix Set Topology

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### Private matrix-homomorphism and iteration helpers -/

private theorem map_nonsing_inv_eq {α R S F : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) {A : Matrix α α R}
    (hA : IsUnit A.det) : (A.map f)⁻¹ = A⁻¹.map f :=
  Matrix.inv_eq_right_inv
    (by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hA,
      Matrix.map_one f (map_zero f) (map_one f)])

private def matrixDilationIter {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ℂˣ)
    (l : ℂ → Matrix κ κ ℂ) (r : ℂ → Matrix ι ι ℂ) (f₀ : ℂ → Matrix κ ι ℂ) :
    ℕ → ℂ → Matrix κ ι ℂ
  | 0, z => f₀ z
  | n + 1, z => l z * matrixDilationIter q l r f₀ n ((q : ℂ) * z) * r z

private theorem meromorphicAt_matrix_mul {α β γ : Type*} [Fintype β]
    {a : ℂ → Matrix α β ℂ} {b : ℂ → Matrix β γ ℂ} {z : ℂ}
    (ha : ∀ i k, _root_.MeromorphicAt (fun w ↦ a w i k) z)
    (hb : ∀ k j, _root_.MeromorphicAt (fun w ↦ b w k j) z) :
    ∀ i j, _root_.MeromorphicAt (fun w ↦ (a w * b w) i j) z := fun i j ↦ by
  simp only [Matrix.mul_apply]
  exact _root_.MeromorphicAt.fun_sum fun k _ ↦ (ha i k).mul (hb k j)

private theorem meromorphicAt_matrixDilationIter {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} {l : ℂ → Matrix κ κ ℂ} {r : ℂ → Matrix ι ι ℂ} {f₀ : ℂ → Matrix κ ι ℂ} {δ : ℝ}
    (hl : ∀ z i j, _root_.MeromorphicAt (fun w ↦ l w i j) z)
    (hr : ∀ z i j, _root_.MeromorphicAt (fun w ↦ r w i j) z)
    (hf₀ : ∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ i j, _root_.MeromorphicAt (fun w ↦ f₀ w i j) z) :
    ∀ (n : ℕ) (z : ℂ), ‖(q : ℂ)‖ ^ n * ‖z‖ < δ →
      ∀ i j, _root_.MeromorphicAt (fun w ↦ matrixDilationIter q l r f₀ n w i j) z
  | 0, z, hz, i, j => hf₀ z (by simpa using hz) i j
  | n + 1, z, hz, i, j => by
    have hqz : ‖(q : ℂ)‖ ^ n * ‖(q : ℂ) * z‖ < δ := by
      simpa [norm_mul, pow_succ, mul_left_comm, mul_assoc] using hz
    refine meromorphicAt_matrix_mul (meromorphicAt_matrix_mul (hl z) fun k m ↦ ?_) (hr z) i j
    exact _root_.MeromorphicAt.comp_analyticAt
      (meromorphicAt_matrixDilationIter hl hr hf₀ n ((q : ℂ) * z) hqz k m) (by fun_prop)

private theorem matrixDilationIter_succ {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} {l : ℂ → Matrix κ κ ℂ} {r : ℂ → Matrix ι ι ℂ} {f₀ : ℂ → Matrix κ ι ℂ} {δ : ℝ}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) δ, z ≠ 0 → f₀ z = l z * f₀ ((q : ℂ) * z) * r z) :
    ∀ (n : ℕ) (z : ℂ), z ≠ 0 → ‖(q : ℂ)‖ ^ n * ‖z‖ < δ →
      matrixDilationIter q l r f₀ (n + 1) z = matrixDilationIter q l r f₀ n z
  | 0, z, hz, hball => (heq z (by simpa using hball) hz).symm
  | n + 1, z, hz, hball => by
    rw [matrixDilationIter, matrixDilationIter_succ heq n ((q : ℂ) * z)
      (mul_ne_zero q.ne_zero hz) (by simpa [norm_mul, pow_succ, mul_left_comm, mul_assoc] using
        hball)]; rfl

private theorem matrixDilationIter_eq_of_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {l : ℂ → Matrix κ κ ℂ} {r : ℂ → Matrix ι ι ℂ}
    {f₀ : ℂ → Matrix κ ι ℂ} {δ : ℝ}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) δ, z ≠ 0 → f₀ z = l z * f₀ ((q : ℂ) * z) * r z)
    {n m : ℕ} (hnm : n ≤ m) {z : ℂ} (hz : z ≠ 0) (hball : ‖(q : ℂ)‖ ^ n * ‖z‖ < δ) :
    matrixDilationIter q l r f₀ m z = matrixDilationIter q l r f₀ n z := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    have hk : ‖(q : ℂ)‖ ^ k * ‖z‖ < δ := (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg _) hq.le hnk) (norm_nonneg z)).trans_lt hball
    rw [matrixDilationIter_succ heq k z hz hk, ih]

private theorem exists_pow_norm_mul_lt {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {δ : ℝ} (hδ : 0 < δ)
    (z : ℂ) : ∃ n : ℕ, ‖(q : ℂ)‖ ^ n * ‖z‖ < δ := by
  have ht : Tendsto (fun n : ℕ ↦ ‖(q : ℂ)‖ ^ n * ‖z‖) atTop (𝓝 (0 * ‖z‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).mul_const _
  rw [zero_mul] at ht; exact (ht.eventually (gt_mem_nhds hδ)).exists

private theorem meromorphicGerms_val_sum {α : Type*} (s : Finset α)
    (g : α → meromorphicGerms ℂ 0) (f : α → ℂ → ℂ)
    (hg : ∀ a, (g a).val = (f a : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    (∑ a ∈ s, g a).val = ((fun z ↦ ∑ a ∈ s, f a z : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, ZeroMemClass.coe_zero]; exact Germ.coe_zero.symm
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, AddMemClass.coe_add, ih, hg a]
    exact (Germ.coe_add (f a) (fun z ↦ ∑ b ∈ s, f b z)).symm

private theorem exists_ball_meromorphicAt_and_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (L : Matrix κ κ (MeromorphicFunction ℂ)) (R : Matrix ι ι (MeromorphicFunction ℂ))
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀ = L.map germAtZero * H₀.map (meromorphicGerms.rescale q) * R.map germAtZero) :
    ∃ (δ : ℝ) (_ : 0 < δ) (f₀ : ℂ → Matrix κ ι ℂ)
      (hf₀ : ∀ i j, _root_.MeromorphicAt (fun z ↦ f₀ z i j) 0),
      (∀ i j, meromorphicGerms.mk (fun z ↦ f₀ z i j) (hf₀ i j) = H₀ i j) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ i j, _root_.MeromorphicAt (fun w ↦ f₀ w i j) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, z ≠ 0 →
        f₀ z = (Matrix.of fun i j ↦ (L i j).finitePart z) * f₀ ((q : ℂ) * z) *
          (Matrix.of fun i j ↦ (R i j).finitePart z)) := by
  let f₀ : ℂ → Matrix κ ι ℂ := fun z i j ↦ (meromorphicGerms.exists_mk (H₀ i j)).choose z
  have hf₀ : ∀ i j, _root_.MeromorphicAt (fun z ↦ f₀ z i j) 0 := fun i j ↦
    (meromorphicGerms.exists_mk (H₀ i j)).choose_spec.choose
  have hmk : ∀ i j, meromorphicGerms.mk (fun z ↦ f₀ z i j) (hf₀ i j) = H₀ i j := fun i j ↦
    (meromorphicGerms.exists_mk (H₀ i j)).choose_spec.choose_spec
  have hana : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun w ↦ f₀ w i j) z :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hf₀ i j).eventually_analyticAt
  have heq_germ : ∀ i j, ((fun z ↦ f₀ z i j : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      ((fun z ↦ ((Matrix.of fun a b ↦ (L a b).finitePart z) * f₀ ((q : ℂ) * z) *
        (Matrix.of fun a b ↦ (R a b).finitePart z)) i j : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    intro i j
    have hmul₁ : ∀ k, ((L.map germAtZero * H₀.map (meromorphicGerms.rescale q)) i k).val =
        ((fun z ↦ ((Matrix.of fun a b ↦ (L a b).finitePart z) * f₀ ((q : ℂ) * z)) i k : ℂ → ℂ) :
          Germ (𝓝[≠] (0 : ℂ)) ℂ) := fun k ↦ by
      simp only [Matrix.mul_apply, Matrix.map_apply]
      refine meromorphicGerms_val_sum Finset.univ _ _ fun a ↦ ?_
      rw [Subring.coe_mul, germAtZero_apply, meromorphicGerms.coe_mk, ← hmk a k,
        meromorphicGerms.rescale_mk, meromorphicGerms.coe_mk]
      exact (Germ.coe_mul _ _).symm.trans (Germ.coe_eq.2 (.of_forall fun _ ↦ rfl))
    rw [← meromorphicGerms.coe_mk (fun z ↦ f₀ z i j) (hf₀ i j), hmk i j, hH₀, Matrix.mul_apply]
    refine meromorphicGerms_val_sum Finset.univ _ _ fun k ↦ ?_
    rw [Subring.coe_mul, hmul₁ k, Matrix.map_apply, germAtZero_apply, meromorphicGerms.coe_mk]
    exact (Germ.coe_mul _ _).symm.trans (Germ.coe_eq.2 (.of_forall fun _ ↦ rfl))
  have hev_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j, f₀ z i j =
      ((Matrix.of fun a b ↦ (L a b).finitePart z) * f₀ ((q : ℂ) * z) *
        (Matrix.of fun a b ↦ (R a b).finitePart z)) i j :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ Germ.coe_eq.1 (heq_germ i j)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hana.and hev_eq))
  refine ⟨δ, hδ, f₀, hf₀, hmk, fun z hz i j ↦ ?_,
    fun z hz hz0 ↦ Matrix.ext fun i j ↦ (hball hz hz0).2 i j⟩
  rcases eq_or_ne z 0 with rfl | hz0
  exacts [hf₀ i j, ((hball hz hz0).1 i j).meromorphicAt]

private theorem matrixDilationIter_stabilizes {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {l : ℂ → Matrix κ κ ℂ} {r : ℂ → Matrix ι ι ℂ}
    {f₀ : ℂ → Matrix κ ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) δ, z ≠ 0 → f₀ z = l z * f₀ ((q : ℂ) * z) * r z)
    (z₀ : ℂ) : ∃ N : ℕ, ‖(q : ℂ)‖ ^ N * ‖z₀‖ < δ ∧ ∀ᶠ w in 𝓝[≠] z₀,
      matrixDilationIter q l r f₀ (Nat.find (exists_pow_norm_mul_lt hq hδ w)) w =
        matrixDilationIter q l r f₀ N w := by
  classical
  let N := Nat.find (exists_pow_norm_mul_lt hq hδ z₀)
  have hN : ‖(q : ℂ)‖ ^ N * ‖z₀‖ < δ := Nat.find_spec (exists_pow_norm_mul_lt hq hδ z₀)
  have hw0_ev : ∀ᶠ w in 𝓝[≠] z₀, w ≠ 0 := by
    rcases eq_or_ne z₀ 0 with rfl | hz₀
    exacts [self_mem_nhdsWithin, eventually_ne_nhdsWithin hz₀]
  refine ⟨N, hN, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((isOpen_lt (continuous_const.mul continuous_norm)
    continuous_const).mem_nhds hN), hw0_ev] with w hw hw0
  let M := Nat.find (exists_pow_norm_mul_lt hq hδ w)
  rcases le_total N M with hNM | hMN
  exacts [matrixDilationIter_eq_of_le hq heq hNM hw0 hw,
    (matrixDilationIter_eq_of_le hq heq hMN hw0
      (Nat.find_spec (exists_pow_norm_mul_lt hq hδ w))).symm]

/-! ### Global meromorphic continuation on `ℂ` -/

/-- A local germ solution `H₀` at `0` to `H₀(z) = L(z) H₀(qz) R(z)` with `0 < ‖q‖ < 1` extends
uniquely to a matrix `H` of meromorphic functions on `ℂ` satisfying `H = L * (σ_q H) * R`. -/
theorem existsUnique_extendFromZero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (L : Matrix κ κ (MeromorphicFunction ℂ)) (R : Matrix ι ι (MeromorphicFunction ℂ))
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀ = L.map germAtZero * H₀.map (meromorphicGerms.rescale q) * R.map germAtZero) :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧ H = L * H.map (rescalePlane q) * R := by
  classical
  obtain ⟨δ, hδ, f₀, _, hmk, hf₀_ball, hf₀_eq⟩ := exists_ball_meromorphicAt_and_eq L R H₀ hH₀
  let l : ℂ → Matrix κ κ ℂ := fun z ↦ Matrix.of fun i j ↦ (L i j).finitePart z
  let r : ℂ → Matrix ι ι ℂ := fun z ↦ Matrix.of fun i j ↦ (R i j).finitePart z
  let h : ℂ → Matrix κ ι ℂ := fun z ↦
    matrixDilationIter q l r f₀ (Nat.find (exists_pow_norm_mul_lt hq hδ z)) z
  have hh_mero : ∀ i j z₀, _root_.MeromorphicAt (fun w ↦ h w i j) z₀ := fun i j z₀ ↦ by
    obtain ⟨N, hN, hev⟩ := matrixDilationIter_stabilizes hq hδ hf₀_eq z₀
    exact (meromorphicAt_matrixDilationIter
      (fun z a b ↦ meromorphicAt_iff_meromorphicAt.1 ((L a b).meromorphicAt_finitePart z))
      (fun z a b ↦ meromorphicAt_iff_meromorphicAt.1 ((R a b).meromorphicAt_finitePart z))
      hf₀_ball N z₀ hN i j).congr (hev.mono fun w hw ↦ (congrArg (fun M ↦ M i j) hw).symm)
  let H : Matrix κ ι (MeromorphicFunction ℂ) :=
    Matrix.of fun i j ↦ ofMeromorphic fun z ↦ meromorphicAt_iff_meromorphicAt.2 (hh_mero i j z)
  have hH_germ : H.map germAtZero = H₀ := Matrix.ext fun i j ↦ by
    have hij : H i j = ofMeromorphic fun z ↦ meromorphicAt_iff_meromorphicAt.2 (hh_mero i j z) :=
      rfl
    rw [Matrix.map_apply, hij, germAtZero_ofMeromorphic (fun w ↦ h w i j) (hh_mero i j),
      ← hmk i j, meromorphicGerms.mk_eq_mk_iff]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)] with w hw
    have h0 : Nat.find (exists_pow_norm_mul_lt hq hδ w) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_le (by simpa using hw))
    simp [h, h0, matrixDilationIter]
  have hH_eq : H = L * H.map (rescalePlane q) * R := Matrix.ext fun i j ↦
    germAtZero_injective <| by
      have hc : germAtZero ∘ rescalePlane q = meromorphicGerms.rescale q ∘ germAtZero :=
        funext (germAtZero_rescalePlane q)
      have hmat : H.map germAtZero = (L * H.map (rescalePlane q) * R).map germAtZero := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, hc, ← Matrix.map_map, hH_germ, ← hH₀]
      simpa only [Matrix.map_apply] using congrArg (fun M ↦ M i j) hmat
  refine ⟨H, ⟨hH_germ, hH_eq⟩, fun H' ⟨hH'₀, _⟩ ↦ Matrix.ext fun i j ↦ germAtZero_injective ?_⟩
  simpa only [Matrix.map_apply] using congrArg (fun M ↦ M i j) (hH'₀.trans hH_germ.symm)

/-! ### Horizontal extension from `0` to `ℂ` -/

section HorizontalPlane

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
include hq

section Core

variable [DecidableEq κ] (A : Matrix ι ι (MeromorphicFunction ℂ))
  (B : Matrix κ κ (MeromorphicFunction ℂ)) (hB : IsUnit B.det)
  (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
  (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀)
include hB hH₀

/-- A local horizontal meromorphic map at `0` from `A` to `B` (with `B` invertible over
`MeromorphicFunction ℂ`) extends uniquely to a meromorphic horizontal map on `ℂ`. -/
theorem existsUnique_horizontalOnPlane_of_germ_zero :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧ H.map (rescalePlane q) * A = B * H := by
  have hB₀ : IsUnit (B.map germAtZero).det := (germAtZero.map_det B).symm ▸ hB.map germAtZero
  have hH₀' : H₀ =
      B⁻¹.map germAtZero * H₀.map (meromorphicGerms.rescale q) * A.map germAtZero := by
    rw [← map_nonsing_inv_eq germAtZero hB, Matrix.mul_assoc, hH₀, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hB₀, Matrix.one_mul]
  obtain ⟨H, ⟨h1, h2⟩, huniq⟩ := existsUnique_extendFromZero hq B⁻¹ A H₀ hH₀'
  refine ⟨H, ⟨h1, ?_⟩, fun H' ⟨h'1, h'2⟩ ↦ huniq H' ⟨h'1, ?_⟩⟩
  · conv_rhs => rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB,
      Matrix.one_mul]
  · symm
    rw [Matrix.mul_assoc, h'2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]

/-- The unique meromorphic horizontal extension on `ℂ` of a local horizontal map `H₀` at `0`. -/
def extendHorizontalFromZero : Matrix κ ι (MeromorphicFunction ℂ) :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).exists.choose

@[simp]
theorem map_germAtZero_extendHorizontalFromZero :
    (extendHorizontalFromZero hq A B hB H₀ hH₀).map germAtZero = H₀ :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).exists.choose_spec.1

theorem rescalePlane_extendHorizontalFromZero_mul :
    (extendHorizontalFromZero hq A B hB H₀ hH₀).map (rescalePlane q) * A =
      B * extendHorizontalFromZero hq A B hB H₀ hH₀ :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).exists.choose_spec.2

theorem extendHorizontalFromZero_eq_inv_mul :
    extendHorizontalFromZero hq A B hB H₀ hH₀ =
      B⁻¹ * (extendHorizontalFromZero hq A B hB H₀ hH₀).map (rescalePlane q) * A := by
  rw [Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul B hB, Matrix.one_mul]

end Core

theorem extendHorizontalFromZero_eq_of_map_germAtZero [DecidableEq κ]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} {B : Matrix κ κ (MeromorphicFunction ℂ)}
    (hB : IsUnit B.det) {H₀ : Matrix κ ι (meromorphicGerms ℂ 0)}
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀)
    {H : Matrix κ ι (MeromorphicFunction ℂ)}
    (hH : H.map germAtZero = H₀) (hH_eq : H.map (rescalePlane q) * A = B * H) :
    H = extendHorizontalFromZero hq A B hB H₀ hH₀ :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).unique ⟨hH, hH_eq⟩
    ⟨map_germAtZero_extendHorizontalFromZero hq A B hB H₀ hH₀,
      rescalePlane_extendHorizontalFromZero_mul hq A B hB H₀ hH₀⟩

@[simp]
theorem extendHorizontalFromZero_one [DecidableEq ι]
    (A : Matrix ι ι (MeromorphicFunction ℂ)) (hA : IsUnit A.det) :
    extendHorizontalFromZero hq A A hA 1 (by simp [Matrix.map_one]) = 1 :=
  (extendHorizontalFromZero_eq_of_map_germAtZero hq hA (by simp [Matrix.map_one])
    (Matrix.map_one _ (map_zero _) (map_one _)) (by simp [Matrix.map_one])).symm

theorem extendHorizontalFromZero_mul [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} {B : Matrix κ κ (MeromorphicFunction ℂ)}
    {C : Matrix μ μ (MeromorphicFunction ℂ)} (hB : IsUnit B.det) (hC : IsUnit C.det)
    {H₁ : Matrix κ ι (meromorphicGerms ℂ 0)} {H₂ : Matrix μ κ (meromorphicGerms ℂ 0)}
    (h₁ : H₁.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₁)
    (h₂ : H₂.map (meromorphicGerms.rescale q) * B.map germAtZero = C.map germAtZero * H₂) :
    extendHorizontalFromZero hq A C hC (H₂ * H₁)
        (by rw [Matrix.map_mul, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]) =
      extendHorizontalFromZero hq B C hC H₂ h₂ * extendHorizontalFromZero hq A B hB H₁ h₁ :=
  (extendHorizontalFromZero_eq_of_map_germAtZero hq hC _
    (by rw [Matrix.map_mul, map_germAtZero_extendHorizontalFromZero,
      map_germAtZero_extendHorizontalFromZero])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul,
      ← Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul, Matrix.mul_assoc])).symm

theorem isUnit_det_extendHorizontalFromZero_iff [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction ℂ)} (hB : IsUnit B.det)
    {H₀ : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀) :
    IsUnit (extendHorizontalFromZero hq A B hB H₀ hH₀).det ↔ IsUnit H₀.det := by
  have hdet : germAtZero (extendHorizontalFromZero hq A B hB H₀ hH₀).det = H₀.det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_germAtZero_extendHorizontalFromZero]
  exact ⟨fun h ↦ hdet ▸ h.map germAtZero,
    fun h ↦ isUnit_iff_ne_zero.2 fun h0 ↦ (hdet ▸ h).ne_zero (by rw [h0, map_zero])⟩

theorem extendHorizontalFromZero_inv [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {H₀ : Matrix ι ι (meromorphicGerms ℂ 0)} (hH₀_unit : IsUnit H₀.det)
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀) :
    extendHorizontalFromZero hq B A hA H₀⁻¹
        (by
          have hres : IsUnit (H₀.map (meromorphicGerms.rescale q)).det :=
            ((meromorphicGerms.rescale q).map_det H₀).symm ▸ hH₀_unit.map _
          have hinv : (H₀.map (meromorphicGerms.rescale q))⁻¹ =
              H₀⁻¹.map (meromorphicGerms.rescale q) := Matrix.inv_eq_right_inv
            (by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv H₀ hH₀_unit,
              Matrix.map_one _ (map_zero _) (map_one _)])
          rw [← hinv]
          conv_lhs => rw [← Matrix.mul_nonsing_inv_cancel_right H₀ (B.map germAtZero) hH₀_unit]
          rw [← hH₀]; simp only [← Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul _ hres, Matrix.one_mul]) =
      (extendHorizontalFromZero hq A B hB H₀ hH₀)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← extendHorizontalFromZero_one hq A hA]
  exact extendHorizontalFromZero_eq_of_map_germAtZero hq hA _
    (by rw [Matrix.map_mul, map_germAtZero_extendHorizontalFromZero,
      map_germAtZero_extendHorizontalFromZero, Matrix.nonsing_inv_mul H₀ hH₀_unit])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul,
      ← Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul, Matrix.mul_assoc])

/-- Specialization of horizontal extension from `0` to `ℂ` for a rational system `A` and a
Laurent-polynomial model `B`. -/
theorem existsUnique_horizontalOnPlane_of_ratFunc_laurent [DecidableEq κ]
    (A : Matrix ι ι (RatFunc ℂ)) (B : Matrix κ κ (LaurentPolynomial ℂ)) (hB : IsUnit B.det)
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map (meromorphicGerms.ofRatFunc 0) =
      B.map ((meromorphicGerms.ofRatFunc 0).comp (laurentToRatFunc ℂ)) * H₀) :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧
      H.map (rescalePlane q) * A.map restrictRatFuncPlane =
        B.map (restrictRatFuncPlane.comp (laurentToRatFunc ℂ)) * H := by
  let fB := restrictRatFuncPlane.comp (laurentToRatFunc ℂ)
  refine existsUnique_horizontalOnPlane_of_germ_zero hq
    (A.map restrictRatFuncPlane) (B.map fB) ((fB.map_det B).symm ▸ hB.map fB) H₀ ?_
  simpa [fB, Matrix.map_map, Function.comp_def] using hH₀

end HorizontalPlane

/-! ### Horizontal extension from `∞` to `ℙ¹ \ {0}` -/

section HorizontalComplZero

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
include hq

section Core

variable [DecidableEq ι] (A : Matrix ι ι (MeromorphicFunction complZero)) (hA : IsUnit A.det)
  (B : Matrix κ κ (MeromorphicFunction complZero)) (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
  (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
    B.map germAtInfty * HInfty)
include hA hH

/-- A local horizontal meromorphic map at `∞` from `A` to `B` (with `A` invertible over
`MeromorphicFunction complZero`) extends uniquely to a meromorphic horizontal map on
`ℙ¹ \ {0}` (`complZero`). -/
theorem existsUnique_horizontalOnComplZero_of_germ_infty :
    ∃! H : Matrix κ ι (MeromorphicFunction complZero),
      H.map germAtInfty = HInfty ∧ H.map (rescaleComplZero q) * A = B * H := by
  let Ltilde := (B.map (rescaleComplZero q⁻¹)).map complZeroEquivPlane
  let Rtilde := (A⁻¹.map (rescaleComplZero q⁻¹)).map complZeroEquivPlane
  have hA_g : IsUnit (A.map germAtInfty).det := (germAtInfty.map_det A).symm ▸ hA.map germAtInfty
  have hH_germ : HInfty =
      Ltilde.map germAtZero * HInfty.map (meromorphicGerms.rescale q) * Rtilde.map germAtZero := by
    have h1 : HInfty.map (meromorphicGerms.rescale q⁻¹) =
        B.map germAtInfty * HInfty * A⁻¹.map germAtInfty := by
      rw [← map_nonsing_inv_eq germAtInfty hA, ← hH, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hA_g, Matrix.mul_one]
    have hLHS : (HInfty.map (meromorphicGerms.rescale q⁻¹)).map (meromorphicGerms.rescale q) =
        HInfty := by ext i j; simp [← AlgEquiv.trans_apply]
    have hL : (B.map germAtInfty).map (meromorphicGerms.rescale q) = Ltilde.map germAtZero := by
      ext i j; simp only [Ltilde, Matrix.map_apply, germAtInfty_def,
        complZeroEquivPlane_rescaleComplZero, inv_inv, germAtZero_rescalePlane]
    have hR : (A⁻¹.map germAtInfty).map (meromorphicGerms.rescale q) = Rtilde.map germAtZero := by
      ext i j; simp only [Rtilde, Matrix.map_apply, germAtInfty_def,
        complZeroEquivPlane_rescaleComplZero, inv_inv, germAtZero_rescalePlane]
    have h2 := congrArg (Matrix.map · (meromorphicGerms.rescale q)) h1
    rwa [hLHS, Matrix.map_mul, Matrix.map_mul, hL, hR] at h2
  obtain ⟨Htilde, ⟨h1, _⟩, _⟩ := existsUnique_extendFromZero hq Ltilde Rtilde HInfty hH_germ
  let H : Matrix κ ι (MeromorphicFunction complZero) := Htilde.map complZeroEquivPlane.symm
  have hH_germ' : H.map germAtInfty = HInfty := by ext i j; simp [H, germAtInfty_def, ← h1]
  have hH_eq : H.map (rescaleComplZero q) * A = B * H := Matrix.ext fun i j ↦
    germAtInfty_injective <| by
      have hcomp : germAtInfty ∘ rescaleComplZero q =
          meromorphicGerms.rescale q⁻¹ ∘ germAtInfty := funext (germAtInfty_rescaleComplZero q)
      have hmat : (H.map (rescaleComplZero q) * A).map germAtInfty = (B * H).map germAtInfty := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, hcomp, ← Matrix.map_map, hH_germ', hH]
      simpa only [Matrix.map_apply] using congrArg (fun M ↦ M i j) hmat
  refine ⟨H, ⟨hH_germ', hH_eq⟩, fun H' ⟨h'1, _⟩ ↦ Matrix.ext fun i j ↦ germAtInfty_injective ?_⟩
  simpa only [Matrix.map_apply] using congrArg (fun M ↦ M i j) (h'1.trans hH_germ'.symm)

/-- The unique meromorphic horizontal extension on `ℙ¹ \ {0}` of a local horizontal map `HInfty`
at `∞`. -/
def extendHorizontalFromInfty : Matrix κ ι (MeromorphicFunction complZero) :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).exists.choose

@[simp]
theorem map_germAtInfty_extendHorizontalFromInfty :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map germAtInfty = HInfty :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).exists.choose_spec.1

theorem rescaleComplZero_extendHorizontalFromInfty_mul :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map (rescaleComplZero q) * A =
      B * extendHorizontalFromInfty hq A hA B HInfty hH :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).exists.choose_spec.2

theorem rescaleComplZero_extendHorizontalFromInfty_eq :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map (rescaleComplZero q) =
      B * extendHorizontalFromInfty hq A hA B HInfty hH * A⁻¹ := by
  rw [← rescaleComplZero_extendHorizontalFromInfty_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A hA, Matrix.mul_one]

end Core

theorem extendHorizontalFromInfty_eq_of_map_germAtInfty [DecidableEq ι]
    {A : Matrix ι ι (MeromorphicFunction complZero)} (hA : IsUnit A.det)
    {B : Matrix κ κ (MeromorphicFunction complZero)} {HInfty : Matrix κ ι (meromorphicGerms ℂ 0)}
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty)
    {H : Matrix κ ι (MeromorphicFunction complZero)}
    (hH_germ : H.map germAtInfty = HInfty) (hH_eq : H.map (rescaleComplZero q) * A = B * H) :
    H = extendHorizontalFromInfty hq A hA B HInfty hH :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).unique ⟨hH_germ, hH_eq⟩
    ⟨map_germAtInfty_extendHorizontalFromInfty hq A hA B HInfty hH,
      rescaleComplZero_extendHorizontalFromInfty_mul hq A hA B HInfty hH⟩

@[simp]
theorem extendHorizontalFromInfty_one [DecidableEq ι]
    (A : Matrix ι ι (MeromorphicFunction complZero)) (hA : IsUnit A.det) :
    extendHorizontalFromInfty hq A hA A 1 (by simp [Matrix.map_one]) = 1 :=
  (extendHorizontalFromInfty_eq_of_map_germAtInfty hq hA (by simp [Matrix.map_one])
    (Matrix.map_one _ (map_zero _) (map_one _)) (by simp [Matrix.map_one])).symm

theorem extendHorizontalFromInfty_mul [Fintype μ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι (MeromorphicFunction complZero)}
    {B : Matrix κ κ (MeromorphicFunction complZero)}
    {C : Matrix μ μ (MeromorphicFunction complZero)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {H₁ : Matrix κ ι (meromorphicGerms ℂ 0)} {H₂ : Matrix μ κ (meromorphicGerms ℂ 0)}
    (h₁ : H₁.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty = B.map germAtInfty * H₁)
    (h₂ : H₂.map (meromorphicGerms.rescale q⁻¹) * B.map germAtInfty = C.map germAtInfty * H₂) :
    extendHorizontalFromInfty hq A hA C (H₂ * H₁)
        (by rw [Matrix.map_mul, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]) =
      extendHorizontalFromInfty hq B hB C H₂ h₂ * extendHorizontalFromInfty hq A hA B H₁ h₁ :=
  (extendHorizontalFromInfty_eq_of_map_germAtInfty hq hA _
    (by rw [Matrix.map_mul, map_germAtInfty_extendHorizontalFromInfty,
      map_germAtInfty_extendHorizontalFromInfty])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul,
      ← Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul, Matrix.mul_assoc])).symm

theorem isUnit_det_extendHorizontalFromInfty_iff [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction complZero)} (hA : IsUnit A.det)
    {HInfty : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty) :
    IsUnit (extendHorizontalFromInfty hq A hA B HInfty hH).det ↔ IsUnit HInfty.det := by
  have hdet : germAtInfty (extendHorizontalFromInfty hq A hA B HInfty hH).det = HInfty.det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_germAtInfty_extendHorizontalFromInfty]
  exact ⟨fun h ↦ hdet ▸ h.map germAtInfty,
    fun h ↦ isUnit_iff_ne_zero.2 fun h0 ↦ (hdet ▸ h).ne_zero (by rw [h0, map_zero])⟩

theorem extendHorizontalFromInfty_inv [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction complZero)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {HInfty : Matrix ι ι (meromorphicGerms ℂ 0)} (hH_unit : IsUnit HInfty.det)
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty) :
    extendHorizontalFromInfty hq B hB A HInfty⁻¹
        (by
          have hres : IsUnit (HInfty.map (meromorphicGerms.rescale q⁻¹)).det :=
            ((meromorphicGerms.rescale q⁻¹).map_det HInfty).symm ▸ hH_unit.map _
          have hinv : (HInfty.map (meromorphicGerms.rescale q⁻¹))⁻¹ =
              HInfty⁻¹.map (meromorphicGerms.rescale q⁻¹) := Matrix.inv_eq_right_inv
            (by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv HInfty hH_unit,
              Matrix.map_one _ (map_zero _) (map_one _)])
          rw [← hinv]
          conv_lhs =>
            rw [← Matrix.mul_nonsing_inv_cancel_right HInfty (B.map germAtInfty) hH_unit]
          rw [← hH]; simp only [← Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul _ hres, Matrix.one_mul]) =
      (extendHorizontalFromInfty hq A hA B HInfty hH)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← extendHorizontalFromInfty_one hq A hA]
  exact extendHorizontalFromInfty_eq_of_map_germAtInfty hq hA _
    (by rw [Matrix.map_mul, map_germAtInfty_extendHorizontalFromInfty,
      map_germAtInfty_extendHorizontalFromInfty, Matrix.nonsing_inv_mul HInfty hH_unit])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul,
      ← Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul, Matrix.mul_assoc])

/-- Specialization of horizontal extension from `∞` to `ℙ¹ \ {0}` for a rational system `A` and
a Laurent-polynomial model `B`. -/
theorem existsUnique_horizontalOnComplZero_of_ratFunc_laurent [DecidableEq ι]
    (A : Matrix ι ι (RatFunc ℂ)) (hA : IsUnit A.det) (B : Matrix κ κ (LaurentPolynomial ℂ))
    (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map meromorphicGerms.ofRatFuncAtInfty =
      B.map (meromorphicGerms.ofRatFuncAtInfty.comp (laurentToRatFunc ℂ)) * HInfty) :
    ∃! H : Matrix κ ι (MeromorphicFunction complZero),
      H.map germAtInfty = HInfty ∧
      H.map (rescaleComplZero q) * A.map restrictRatFuncComplZero =
        B.map (restrictRatFuncComplZero.comp (laurentToRatFunc ℂ)) * H := by
  refine existsUnique_horizontalOnComplZero_of_germ_infty hq (A.map restrictRatFuncComplZero)
    ((restrictRatFuncComplZero.map_det A).symm ▸ hA.map restrictRatFuncComplZero)
    (B.map (restrictRatFuncComplZero.comp (laurentToRatFunc ℂ))) HInfty ?_
  simpa [Matrix.map_map, Function.comp_def] using hH

end HorizontalComplZero

/-! ### Rational gluing over `ℂˣ` -/

/-- Two local horizontal meromorphic maps at `0` and `∞` between rational `q`-difference systems
whose extensions to `ℂ` and `ℙ¹ \ {0}` match on `ℂˣ` glue to a unique rational horizontal map. -/
theorem existsUnique_ratFunc_of_extendHorizontal_restrict_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (A : Matrix ι ι (RatFunc ℂ)) (hA : IsUnit A.det)
    (B : Matrix κ κ (RatFunc ℂ)) (hB : IsUnit B.det)
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map (meromorphicGerms.ofRatFunc 0) =
      B.map (meromorphicGerms.ofRatFunc 0) * H₀)
    (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
    (hHInfty : HInfty.map (meromorphicGerms.rescale q⁻¹) *
        A.map meromorphicGerms.ofRatFuncAtInfty =
      B.map meromorphicGerms.ofRatFuncAtInfty * HInfty)
    (hglue :
      (extendHorizontalFromZero hq (A.map restrictRatFuncPlane) (B.map restrictRatFuncPlane)
          ((restrictRatFuncPlane.map_det B).symm ▸ hB.map restrictRatFuncPlane) H₀
          (by simpa [Matrix.map_map, Function.comp_def] using hH₀)).map restrictPlaneToUnits =
        (extendHorizontalFromInfty hq (A.map restrictRatFuncComplZero)
          ((restrictRatFuncComplZero.map_det A).symm ▸ hA.map restrictRatFuncComplZero)
          (B.map restrictRatFuncComplZero) HInfty
          (by simpa [Matrix.map_map, Function.comp_def] using hHInfty)).map
          restrictComplZeroToUnits) :
    ∃! H : Matrix κ ι (RatFunc ℂ),
      H.map (meromorphicGerms.ofRatFunc 0) = H₀ ∧
      H.map meromorphicGerms.ofRatFuncAtInfty = HInfty ∧
      H.map (RatFunc.rescale q) * A = B * H := by
  have hBp : IsUnit (B.map restrictRatFuncPlane).det :=
    (restrictRatFuncPlane.map_det B).symm ▸ hB.map restrictRatFuncPlane
  have hAc : IsUnit (A.map restrictRatFuncComplZero).det :=
    (restrictRatFuncComplZero.map_det A).symm ▸ hA.map restrictRatFuncComplZero
  have hH₀' : H₀.map (meromorphicGerms.rescale q) * (A.map restrictRatFuncPlane).map germAtZero =
      (B.map restrictRatFuncPlane).map germAtZero * H₀ := by
    simpa [Matrix.map_map, Function.comp_def] using hH₀
  have hHInfty' : HInfty.map (meromorphicGerms.rescale q⁻¹) *
        (A.map restrictRatFuncComplZero).map germAtInfty =
      (B.map restrictRatFuncComplZero).map germAtInfty * HInfty := by
    simpa [Matrix.map_map, Function.comp_def] using hHInfty
  have hij : ∀ i j, ∃! r : RatFunc ℂ,
      restrictRatFuncPlane r = extendHorizontalFromZero hq (A.map restrictRatFuncPlane)
        (B.map restrictRatFuncPlane) hBp H₀ hH₀' i j ∧
      restrictRatFuncComplZero r = extendHorizontalFromInfty hq (A.map restrictRatFuncComplZero)
        hAc (B.map restrictRatFuncComplZero) HInfty hHInfty' i j :=
    fun i j ↦ existsUnique_ratFunc_of_restrict_eq (congrArg (fun M ↦ M i j) hglue)
  let H : Matrix κ ι (RatFunc ℂ) := Matrix.of fun i j ↦ (hij i j).exists.choose
  have hH₀_ext : H.map restrictRatFuncPlane = extendHorizontalFromZero hq
      (A.map restrictRatFuncPlane) (B.map restrictRatFuncPlane) hBp H₀ hH₀' :=
    Matrix.ext fun i j ↦ (hij i j).exists.choose_spec.1
  have hHInfty_ext : H.map restrictRatFuncComplZero = extendHorizontalFromInfty hq
      (A.map restrictRatFuncComplZero) hAc (B.map restrictRatFuncComplZero) HInfty hHInfty' :=
    Matrix.ext fun i j ↦ (hij i j).exists.choose_spec.2
  have hH_germ : H.map (meromorphicGerms.ofRatFunc 0) = H₀ := by
    have hc : germAtZero ∘ restrictRatFuncPlane = meromorphicGerms.ofRatFunc 0 :=
      funext germAtZero_restrictRatFuncPlane
    rw [← hc, ← Matrix.map_map, hH₀_ext]; exact map_germAtZero_extendHorizontalFromZero _ _ _ _ _ _
  refine ⟨H, ⟨hH_germ, ?_, Matrix.ext fun i j ↦ restrictRatFuncPlane.toRingHom.injective ?_⟩,
      fun H' ⟨h'0, _, _⟩ ↦ Matrix.ext fun i j ↦
        (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom.injective
          (congrArg (fun M ↦ M i j) (h'0.trans hH_germ.symm))⟩
  · have hc : germAtInfty ∘ restrictRatFuncComplZero = meromorphicGerms.ofRatFuncAtInfty :=
      funext germAtInfty_restrictRatFuncComplZero
    rw [← hc, ← Matrix.map_map, hHInfty_ext]
    exact map_germAtInfty_extendHorizontalFromInfty _ _ _ _ _ _
  · have hmul := rescalePlane_extendHorizontalFromZero_mul hq (A.map restrictRatFuncPlane)
      (B.map restrictRatFuncPlane) hBp H₀ hH₀'
    have hmap : (H.map restrictRatFuncPlane).map (rescalePlane q) =
        (H.map (RatFunc.rescale q)).map restrictRatFuncPlane := by ext a b; simp
    rw [← hH₀_ext, hmap, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    exact congrArg (fun M ↦ M i j) hmul

end TauCeti.RiemannSurface.MeromorphicFunction

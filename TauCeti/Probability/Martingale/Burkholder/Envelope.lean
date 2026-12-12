/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Splice
public import TauCeti.Probability.Martingale.PaleyWalsh.Cube
public import TauCeti.Analysis.Convex.Zigzag
public import TauCeti.Analysis.Convex.Midpoint.Continuity
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Envelopes of finite Paley–Walsh payoffs

Take the supremum of the expected terminal payoffs of a finite Paley–Walsh path and its
transform, allowing all deterministic phase sequences. Interleaving two trees after a first
split gives the midpoint inequality without making the coefficients predictable. A bound on
the payoffs at the origin controls them at every starting pair by two further splits.
For a continuous obstacle the resulting real-valued envelope is zigzag-concave and majorizes
the obstacle. This is the envelope construction for Burkholder certificates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, proof of Theorem 4.5.6, pp. 332–336.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace TauCeti

section Algebra

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Expected payoffs attainable by finite trees with deterministic phase coefficients,
starting at the pair `(x,y)`. The two terminal values use the same amplitudes. -/
def walshPayoffs (𝕜 : Type*) [NormedField 𝕜] [Module 𝕜 E]
    (φ : E → E → ℝ) (x y : E) : Set ℝ :=
  {a | ∃ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜),
    (∀ k, ‖c k‖ = 1) ∧
      a = 𝔼 e : Fin n → Bool, φ (paleyWalshCube x v n e)
        (paleyWalshCube y (fun k e ↦ c k • v k e) n e)}

/-- Membership in the set of attainable finite-tree payoffs. -/
theorem mem_walshPayoffs_iff {φ : E → E → ℝ} {x y : E} {a : ℝ} :
    a ∈ walshPayoffs 𝕜 φ x y ↔
      ∃ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜),
        (∀ k, ‖c k‖ = 1) ∧ a = 𝔼 e : Fin n → Bool,
          φ (paleyWalshCube x v n e) (paleyWalshCube y (fun k e ↦ c k • v k e) n e) := Iff.rfl

/-- A tree of depth zero attains the obstacle itself. -/
@[simp]
theorem self_mem_walshPayoffs (φ : E → E → ℝ) (x y : E) :
    φ x y ∈ walshPayoffs 𝕜 φ x y := by
  exact ⟨0, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩

/-- Attainable payoffs are closed under a fair first split. The two branches may use
unrelated depths and deterministic phase sequences. -/
theorem add_div_two_mem_walshPayoffs {φ : E → E → ℝ} (x y z : E) {c : 𝕜}
    (hc : ‖c‖ = 1) {a b : ℝ} (ha : a ∈ walshPayoffs 𝕜 φ (x + z) (y + c • z))
    (hb : b ∈ walshPayoffs 𝕜 φ (x - z) (y - c • z)) :
    (a + b) / 2 ∈ walshPayoffs 𝕜 φ x y := by
  obtain ⟨n, v, α, hα, rfl⟩ := ha
  obtain ⟨m, w, β, hβ, rfl⟩ := hb
  let r := finiteWordBits n
  let s := finiteWordBits m
  let t := paleyWalshSpliceBits n r s
  have hnorm (k : ℕ) : ‖paleyWalshSpliceCoefficients n c α β k‖ = 1 := by
    cases k <;> simp only [paleyWalshSpliceCoefficients_zero,
      paleyWalshSpliceCoefficients_succ]
    · exact hc
    · split <;> simp [hα, hβ]
  have hrlaw : (uniformOn univ : Measure (Fin n → Bool)).map (bitPrefix r n) =
      uniformOn univ := by simp [r, funext (bitPrefix_finiteWordBits n)]
  have hslaw : (uniformOn univ : Measure (Fin m → Bool)).map (bitPrefix s m) =
      uniformOn univ := by simp [s, funext (bitPrefix_finiteWordBits m)]
  have hlaw : (uniformOn univ : Measure (Bool × (Fin n → Bool) × (Fin m → Bool))).map
      (bitPrefix t (n + m + 1)) = uniformOn univ := by
    rw [TauCeti.Probability.uniformOn_univ_prod, TauCeti.Probability.uniformOn_univ_prod]
    exact map_bitPrefix_paleyWalshSpliceBits_eq_uniformOn n m
      (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _) _ _
      (fun e ↦ by simp [r, funext (bitPrefix_finiteWordBits n), uniformOn_univ,
        ENNReal.inv_pow])
      (fun e ↦ by simp [s, funext (bitPrefix_finiteWordBits m), uniformOn_univ,
        ENNReal.inv_pow])
  refine ⟨n + m + 1, paleyWalshSpliceAmplitudes n z v w,
    paleyWalshSpliceCoefficients n c α β, hnorm, ?_⟩
  rw [← expect_paleyWalshProcess_pair_eq_cube t _ hlaw,
    expect_paleyWalshProcess_splice n m r s x y z v w c α β φ,
    expect_paleyWalshProcess_pair_eq_cube r n hrlaw,
    expect_paleyWalshProcess_pair_eq_cube s m hslaw]

variable [CharZero 𝕜]

/-- An upper bound for all zero-start payoffs implies boundedness at every starting pair.
Two phase directions, `1` and `-1`, suffice for this finiteness argument. -/
theorem bddAbove_walshPayoffs_of_origin {φ : E → E → ℝ}
    (h : BddAbove (walshPayoffs 𝕜 φ 0 0)) (x y : E) :
    BddAbove (walshPayoffs 𝕜 φ x y) := by
  obtain ⟨M, hM⟩ := h
  let u := (2 : 𝕜)⁻¹ • (x + y)
  let z := (2 : 𝕜)⁻¹ • (x - y)
  have hx : u + z = x := by dsimp [u, z]; module
  have hy : u - z = y := by dsimp [u, z]; module
  refine ⟨4 * M - φ y x - 2 * φ (-u) (-u), fun a ha ↦ ?_⟩
  have hinner : (a + φ y x) / 2 ∈ walshPayoffs 𝕜 φ u u := by
    simpa only [neg_one_smul, sub_neg_eq_add, hx, hy] using
      add_div_two_mem_walshPayoffs u u z (c := (-1 : 𝕜)) (by simp)
        (by simpa only [neg_one_smul, hx, hy, ← sub_eq_add_neg] using ha)
        (by simpa only [neg_one_smul, hx, hy, sub_neg_eq_add] using
          self_mem_walshPayoffs (𝕜 := 𝕜) φ y x)
  have houter := add_div_two_mem_walshPayoffs (𝕜 := 𝕜) 0 0 u (c := 1) norm_one
    (by simpa only [zero_add, one_smul] using hinner)
    (by simpa only [zero_sub, one_smul] using
      self_mem_walshPayoffs (𝕜 := 𝕜) φ (-u) (-u))
  have := hM houter
  linarith

/-- The supremum of expected finite-tree payoffs. Its characteristic inequalities require
boundedness; a bound at the origin suffices for every starting pair. -/
def walshEnvelope (𝕜 : Type*) [NormedField 𝕜] [Module 𝕜 E]
    (φ : E → E → ℝ) (x y : E) : ℝ := sSup (walshPayoffs 𝕜 φ x y)

omit [CharZero 𝕜] in
/-- The defining supremum of the payoff envelope. -/
theorem walshEnvelope_def (φ : E → E → ℝ) (x y : E) :
    walshEnvelope 𝕜 φ x y = sSup (walshPayoffs 𝕜 φ x y) := (rfl)

/-- Every attainable payoff is below the envelope if the origin payoffs are bounded. -/
theorem le_walshEnvelope {φ : E → E → ℝ} (h : BddAbove (walshPayoffs 𝕜 φ 0 0))
    {x y : E} {a : ℝ} (ha : a ∈ walshPayoffs 𝕜 φ x y) :
    a ≤ walshEnvelope 𝕜 φ x y :=
  le_csSup (bddAbove_walshPayoffs_of_origin h x y) ha

omit [CharZero 𝕜] in
/-- The envelope is the least upper bound of all attainable payoffs. -/
theorem walshEnvelope_le {φ : E → E → ℝ} {x y : E} {M : ℝ}
    (hM : ∀ a ∈ walshPayoffs 𝕜 φ x y, a ≤ M) : walshEnvelope 𝕜 φ x y ≤ M :=
  csSup_le ⟨_, self_mem_walshPayoffs φ x y⟩ hM

/-- The payoff envelope majorizes the obstacle. -/
theorem le_walshEnvelope_self {φ : E → E → ℝ} (h : BddAbove (walshPayoffs 𝕜 φ 0 0))
    (x y : E) : φ x y ≤ walshEnvelope 𝕜 φ x y :=
  le_walshEnvelope h (self_mem_walshPayoffs φ x y)

/-- The envelope satisfies the zigzag midpoint inequality with deterministic phases. -/
theorem walshEnvelope_midpoint {φ : E → E → ℝ} (h : BddAbove (walshPayoffs 𝕜 φ 0 0))
    (x y z : E) {c : 𝕜} (hc : ‖c‖ = 1) :
    (walshEnvelope 𝕜 φ (x + z) (y + c • z) +
      walshEnvelope 𝕜 φ (x - z) (y - c • z)) / 2 ≤ walshEnvelope 𝕜 φ x y := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (le_sub_iff_add_le).mp
  apply csSup_le ⟨_, self_mem_walshPayoffs φ _ _⟩
  intro a ha
  apply (le_sub_iff_add_le).mpr
  rw [add_comm]
  apply (le_sub_iff_add_le).mp
  apply csSup_le ⟨_, self_mem_walshPayoffs φ _ _⟩
  intro b hb
  have := le_walshEnvelope h (add_div_two_mem_walshPayoffs x y z hc ha hb)
  linarith

end Algebra

section Regularity

variable {𝕜 E : Type*} [NormedField 𝕜] [CharZero 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E]

/-- A continuous obstacle whose zero-start finite-tree payoffs are bounded has a
zigzag-concave payoff envelope. No continuity of the envelope is assumed. -/
theorem zigzagConcave_walshEnvelope {φ : E → E → ℝ}
    (hφ : Continuous (Function.uncurry φ)) (h : BddAbove (walshPayoffs 𝕜 φ 0 0)) :
    ZigzagConcave 𝕜 (walshEnvelope 𝕜 φ) := by
  rw [zigzagConcave_iff]
  intro x y c hc
  apply concaveOn_univ_of_midpoint_of_locally_boundedBelow
  · intro a b
    let m := midpoint ℝ a b
    let z := (2 : ℝ)⁻¹ • (a - b)
    have hma : m + z = a := by
      dsimp [m, z]
      rw [midpoint_eq_smul_add]
      simp only [invOf_eq_inv]
      module
    have hmb : m - z = b := by
      dsimp [m, z]
      rw [midpoint_eq_smul_add]
      simp only [invOf_eq_inv]
      module
    have ha : x + m + z = x + a := by rw [add_assoc, hma]
    have hca : y + c • m + c • z = y + c • a := by rw [add_assoc, ← smul_add, hma]
    have hb : x + m - z = x + b := by rw [add_sub_assoc, hmb]
    have hcb : y + c • m - c • z = y + c • b := by rw [add_sub_assoc, ← smul_sub, hmb]
    simpa only [ha, hca, hb, hcb] using walshEnvelope_midpoint h (x + m) (y + c • m) z hc
  · have hcont : Continuous (fun z : E ↦ φ (x + z) (y + c • z)) :=
      hφ.comp ((continuous_const.add continuous_id).prodMk
        (continuous_const.add (continuous_const_smul c)))
    refine ⟨0, φ x y - 1, ?_⟩
    have hevent : ∀ᶠ z in 𝓝 (0 : E), φ x y - 1 < φ (x + z) (y + c • z) := by
      apply hcont.continuousAt.eventually (lt_mem_nhds _)
      simp
    exact hevent.mono fun z hz ↦ hz.le.trans (le_walshEnvelope_self h _ _)

end Regularity

end TauCeti

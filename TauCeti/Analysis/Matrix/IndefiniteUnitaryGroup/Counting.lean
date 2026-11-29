/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.BlockBounds
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Blocks

/-!
# Counting entry-separated subgroups of products of indefinite unitary groups

A positive entry separation at the identity gives a polynomial count in bounded
right translates. Discrete subgroups of finite products have such a separation.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

private abbrev U (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] :=
  indefiniteUnitaryGroup p q ℂ

private abbrev Mat (p q : Type*) := Matrix p q ℂ
private abbrev BlockMat (p q : Type*) := Matrix (p ⊕ q) (p ⊕ q) ℂ

private abbrev matrix (g : U p q) : BlockMat p q := (g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ)

variable {F : Type*}

/-- Every nonidentity element of the subgroup has an entry differing from that of the
identity by at least `c` in some factor. -/
def EntrySeparated (c : ℝ)
    (Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)) : Prop :=
  ∀ γ : Γ, γ ≠ 1 → ∃ k i j,
    c ≤ ‖(((γ.val k).val : Matrix (p ⊕ q) (p ⊕ q) ℂ) - 1) i j‖

/-- The entry separation condition in matrix coordinates. -/
theorem entrySeparated_iff (c : ℝ)
    (Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)) :
    EntrySeparated c Γ ↔ ∀ γ : Γ, γ ≠ 1 → ∃ k i j,
      c ≤ ‖(((γ.val k).val : Matrix (p ⊕ q) (p ⊕ q) ℂ) - 1) i j‖ :=
  by rfl

/-- Matrix tuples in a bounded right translate inherit a quantitative separation bound. -/
theorem exists_entry_sub_ge {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    {Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)} (hΓ : EntrySeparated c Γ)
    (G : F → indefiniteUnitaryGroup p q ℂ)
    {γ η : Γ} (hne : γ ≠ η)
    (hη : ∀ k i j, ‖((η.val k * G k).val : Matrix (p ⊕ q) (p ⊕ q) ℂ) i j‖ ≤ R) :
    ∃ k i j, c / (((Fintype.card p + Fintype.card q : ℕ) + 1 : ℝ) * R) ≤
      ‖((γ.val k * G k).val : Matrix (p ⊕ q) (p ⊕ q) ℂ) i j -
        ((η.val k * G k).val : Matrix (p ⊕ q) (p ⊕ q) ℂ) i j‖ := by
  let n : ℝ := (Fintype.card p + Fintype.card q : ℕ)
  let a : ℝ := c / ((n + 1) * R)
  have ha : 0 ≤ a := by positivity
  have hne' : γ * η⁻¹ ≠ 1 := by simpa [mul_inv_eq_one] using hne
  obtain ⟨k, i, j, hδ⟩ := (entrySeparated_iff c Γ).mp hΓ (γ * η⁻¹) hne'
  let x := γ.val k * G k
  let y := η.val k * G k
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply] at hδ
  have hrel : matrix (γ.val k * (η.val k)⁻¹) - 1 =
      (matrix x - matrix y) * matrix y⁻¹ := by
    have hxy : x * y⁻¹ = γ.val k * (η.val k)⁻¹ := by simp [x, y]
    simp only [matrix]
    rw [Matrix.sub_mul, ← matrix_mul x y⁻¹, ← matrix_mul y y⁻¹, hxy, mul_inv_cancel, matrix_one]
  by_contra! h
  rw [hrel, Matrix.mul_apply] at hδ
  have hsum : ‖∑ l, (matrix x - matrix y) i l * matrix y⁻¹ l j‖ ≤ n * (a * R) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _l : p ⊕ q, a * R := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul, norm_inv_entry]
        exact mul_le_mul (h k i l).le (hη k j l) (norm_nonneg _) ha
      _ = _ := by simp [n]
  have hfactor : a * R = c / (n + 1) := by
    dsimp only [a]
    have hn : 0 < n + 1 := by positivity
    field_simp
  have hlt : n * (c / (n + 1)) < c := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  exact (hδ.trans (hsum.trans_eq (congrArg (n * ·) hfactor))).not_gt hlt


/-- A bounded right translate of an entry-separated subgroup has polynomially many points
in the box of radius `R`. -/
theorem card_coset_le [Fintype F] {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    {Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)} (hΓ : EntrySeparated c Γ)
    (G : F → indefiniteUnitaryGroup p q ℂ) (t : Finset Γ)
    (hbox : ∀ γ ∈ t, ∀ k i j,
      ‖((γ.val k * G k).val : Matrix (p ⊕ q) (p ⊕ q) ℂ) i j‖ ≤ R) :
    let n := Fintype.card p + Fintype.card q
    (t.card : ℝ) ≤ ((2 * (n + 1 : ℝ) / c + 1) * R ^ 2) ^
      (2 * Fintype.card F * n ^ 2) := by
  classical
  dsimp only
  let n : ℕ := Fintype.card p + Fintype.card q
  let δ : ℝ := c / ((n + 1 : ℝ) * R)
  let ι := F × (p ⊕ q) × (p ⊕ q)
  let x (γ : Γ) (k : ι) : ℂ := matrix (γ.val k.1 * G k.1) k.2.1 k.2.2
  have hR₀ := zero_lt_one.trans_le hR
  have hδ : 0 < δ := by positivity
  have hdist (γ η : Γ) (hη : η ∈ t) (hne : γ ≠ η) : δ ≤ dist (x γ) (x η) := by
    obtain ⟨k, i, j, hij⟩ := exists_entry_sub_ge hc hR₀ hΓ G hne (hbox η hη)
    rw [dist_eq_norm]
    exact hij.trans (norm_le_pi_norm (x γ - x η) (k, i, j))
  have hinj : Set.InjOn x t := by
    intro γ _ η hη h
    by_contra hne
    simpa [h, hδ.not_ge] using hdist γ η hη hne
  have hpack : (t.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ (ι → ℂ) := by
    rw [← Finset.card_image_of_injOn hinj]
    refine TauCeti.card_le_of_le_dist_of_subset_closedBall (x := 0) hR₀.le hδ ?_ ?_
    · simp only [Finset.mem_image]
      rintro _ ⟨γ, _, rfl⟩ _ ⟨η, hη, rfl⟩ hne
      exact hdist γ η hη (fun h ↦ hne (congrArg x h))
    · intro y hy
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR₀.le]
      exact fun i ↦ hbox γ hγ i.1 i.2.1 i.2.2
  have hdim : Module.finrank ℝ (ι → ℂ) = 2 * Fintype.card F * n ^ 2 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, ι, n, pow_two, mul_assoc, mul_left_comm, mul_comm]
  have hbase : 2 * R / δ = (2 * (n + 1 : ℝ) / c) * R ^ 2 := by
    dsimp only [δ]
    rw [div_div_eq_mul_div]
    ring
  rw [hdim, hbase] at hpack
  refine hpack.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [add_mul, one_mul]
  linarith [pow_le_pow_left₀ zero_le_one hR 2]

open scoped Matrix.Norms.Elementwise in
/-- A discrete subgroup is entry-separated for some positive constant: the identity is isolated,
so a small entrywise neighbourhood of it meets the subgroup only at the identity. -/
theorem _root_.Subgroup.exists_entrySeparated [Finite F]
    (Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)) [DiscreteTopology Γ] :
    ∃ c, 0 < c ∧ EntrySeparated c Γ := by
  let _ := Fintype.ofFinite F
  have hemb : Topology.IsEmbedding (Pi.map fun _ : F ↦ fun g : U p q ↦ matrix g) :=
    .piMap fun _ ↦ (unitaryGroupOf.isClosedEmbedding_val isUnit_indefiniteDiagonal).isEmbedding
  have h1 : ({1} : Set Γ) ∈ nhds (1 : Γ) := (isOpen_discrete _).mem_nhds rfl
  rw [(hemb.comp .subtypeVal).nhds_eq_comap, Filter.mem_comap] at h1
  obtain ⟨t, ht, htΓ⟩ := h1
  obtain ⟨c, hc, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨c, hc, (entrySeparated_iff c Γ).2 fun γ hγ ↦ ?_⟩
  by_contra! h
  refine hγ (htΓ (hball ?_))
  rw [Metric.mem_ball, dist_pi_lt_iff hc]
  intro k
  rw [dist_eq_norm, Matrix.norm_lt_iff hc]
  -- Evaluate the product embedding at coordinate `k` to expose the two matrices.
  change ∀ i j, ‖(matrix (γ.val k) - matrix (1 : U p q)) i j‖ < c
  simpa only [matrix, matrix_one] using h k

end TauCeti.Matrix.indefiniteUnitaryGroup

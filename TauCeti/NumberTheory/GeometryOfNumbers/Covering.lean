/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Deviation
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Mass

/-!
# Covering a Euclidean space by a lattice and the first minimum of its dual

Let `L` be a full lattice in a Euclidean space `E` of dimension `n ≥ 1`, and let `λ₁(Lᵛ)` be the
first Euclidean minimum of its inner-product dual. This file bounds how far a point of `E` can
lie from `L`:

* every point lies within `n / λ₁(Lᵛ)` of a vector of `L`
  (`Submodule.exists_mem_norm_sub_le_finrank_div_successiveMin_dual`), and within
  `n / (2 λ₁(Lᵛ))` when `n ≥ 3`
  (`Submodule.exists_mem_norm_sub_le_finrank_div_two_mul_successiveMin_dual`);
* some point lies at distance at least `1 / (2 λ₁(Lᵛ))` from every vector of `L`
  (`Submodule.exists_forall_mem_inv_two_mul_successiveMin_dual_le_norm_sub`).

So the covering radius `μ(L) = sup_x inf_{v ∈ L} ‖x - v‖` satisfies
`1 / 2 ≤ μ(L) λ₁(Lᵛ) ≤ n`, stated here pointwise.

The upper bounds come from Gaussian masses. If every nonzero vector of `Lᵛ` has norm at least
`√n`, every translate of `L` meets the open ball of radius `√n`
(`Submodule.exists_mem_norm_sub_lt_sqrt_finrank`). Otherwise the unit Gaussian mass of the
translate would lie outside that ball, where it is at most `(2 exp(-3π/4))ⁿ < 1/3` of the
centred mass, while Poisson summation keeps it close to the covolume of `Lᵛ`. Rescaling `L`
gives the bound `n / λ₁(Lᵛ)`. The same argument at radius `√(n / 2)` gives the sharper bound
in dimension at least three. The lower bound uses a shortest nonzero vector `y` of `Lᵛ`: the
point `y / (2‖y‖²)` pairs with `y` to `1 / 2`, while every vector of `L` pairs with `y` to an
integer.

Both bounds and the Gaussian argument are from Oded Regev, *Transference Theorems*, Lecture 11
of *Lattices in Computer Science* (2004): Claim 3 is the lower bound and Theorem 4, with its
proof, gives the upper bound. The radius `√(n / 2)` in dimension at least three uses the same
proof with scale `2`.
-/

open Module Real Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Regev's covering argument.** Let `r > 0` and `κ < 1 / 3` be such that, on every
translate of every full lattice, the unit Gaussian mass outside the open ball of radius `r` is
at most `κ` times the centred mass. If every nonzero vector of the dual of `L` has norm at
least `r`, every translate of `L` meets the open ball of radius `r`. -/
private theorem exists_norm_sub_lt_of_tsum_gaussian_outside_le [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {r κ : ℝ} (hr : 0 < r) (hκ : 3 * κ < 1)
    (htail : ∀ (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] (v : E),
      (∑' x : {x : M // r ≤ ‖v + (x : E)‖}, exp (-π * ‖v + (x.val : E)‖ ^ 2)) ≤
        κ * gaussianSum M 1 0)
    (hshort : ∀ x ∈ dual L, x ≠ 0 → r ≤ ‖x‖) (u : E) :
    ∃ x ∈ L, ‖u - x‖ < r := by
  classical
  borelize E
  have : IsZLattice ℝ L := ⟨span_eq_top_of_forall_mem_dual_le_norm hr hshort⟩
  let f (x : dual L) := exp (-(π * ‖(x : E)‖ ^ 2))
  let R := ∑' x : {x : dual L // x ≠ 0}, f x.val
  have hR0 : 0 ≤ R := tsum_nonneg fun _ ↦ (exp_pos _).le
  have hmass : gaussianSum (dual L) 1 0 = 1 + R := by
    simpa only [R, f, one_pow, div_one, neg_mul] using
      gaussianSum_zero_eq_one_add_tsum_ne_zero (dual L) one_ne_zero
  -- The nonzero dual vectors lie outside the open ball, so their mass is a Gaussian tail.
  have hR : R ≤ κ * (1 + R) := by
    rw [← hmass]
    have hindex (x : dual L) : r ≤ ‖(0 : E) + (x : E)‖ ↔ x ≠ 0 := by
      simp only [zero_add]
      refine ⟨?_, fun hx ↦ hshort x x.property (Subtype.coe_ne_coe.mpr hx)⟩
      rintro hx rfl
      exact hr.not_ge (by simpa only [Submodule.coe_zero, norm_zero] using hx)
    calc
      R = ∑' x : {x : dual L // r ≤ ‖(0 : E) + (x : E)‖}, exp (-π * ‖0 + (x.val : E)‖ ^ 2) := by
        refine ((Equiv.subtypeEquivRight hindex).tsum_eq (fun x ↦ f x.val)).symm.trans ?_
        refine tsum_congr fun x ↦ ?_
        rw [Equiv.subtypeEquivRight_apply, Subtype.coe_mk]
        dsimp only [f]
        rw [zero_add, neg_mul]
      _ ≤ _ := htail (dual L) 0
  have hvol : 0 < covolume (dual L) := covolume_pos (dual L)
  -- Poisson summation keeps the mass of the translate close to the covolume of the dual.
  have hdev := abs_tsum_gaussian_dual_sub_covolume_le (dual L) u
  rw [dual_dual] at hdev
  have hdev' : |gaussianSum L 1 u - covolume (dual L)| ≤ covolume (dual L) * R := by
    rw [gaussianSum_def]
    simpa only [one_pow, div_one, neg_mul, R, f] using hdev
  have hcenter := gaussianSum_zero_eq L (s := 1) zero_lt_one
  simp only [inv_one, one_pow, mul_one, ← covolume_dual, hmass] at hcenter
  by_contra! havoid
  have hevery (x : L) : r ≤ ‖u + (x : E)‖ := by
    simpa only [sub_neg_eq_add] using havoid (-(x : E)) (L.neg_mem x.property)
  -- A translate avoiding the open ball carries only tail mass.
  have hu : gaussianSum L 1 u ≤ κ * gaussianSum L 1 0 := by
    rw [gaussianSum_def, ← (Equiv.subtypeUnivEquiv hevery).tsum_eq]
    simpa only [Equiv.subtypeUnivEquiv_apply, one_pow, div_one] using htail L u
  rw [hcenter] at hu
  have hlow : 1 - R ≤ κ * (1 + R) := by
    have h := (abs_le.mp hdev').1
    nlinarith only [h, hu, hvol]
  -- The two bounds `1 - R ≤ κ (1 + R)` and `R ≤ κ (1 + R)` force `κ ≥ 1 / 3`.
  rcases le_or_gt κ 0 with hκ0 | hκ0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hκ0 (by linarith : 0 ≤ 1 + R)]
  · nlinarith only [hlow, hR, hR0, hκ, hκ0, mul_le_mul_of_nonneg_left hR hκ0.le]

/-- The Gaussian tail at radius `√(dim / 2)` costs at most `8 / 27` of the centred mass in
dimension at least three. -/
private theorem tsum_gaussian_outside_sqrt_half_finrank_le [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : 3 ≤ finrank ℝ E) (u : E) :
    (∑' x : {x : L // √((finrank ℝ E : ℝ) / 2) ≤ ‖u + (x : E)‖},
      exp (-π * ‖u + (x.val : E)‖ ^ 2)) ≤ (8 / 27) * gaussianSum L 1 0 := by
  have h_exp : (3 : ℝ) < exp (9 / 8) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hbase : 2 * exp (-3 * π / 8) ≤ (2 / 3 : ℝ) := by
    have h := h_exp.trans (exp_lt_exp.mpr (by linarith [pi_gt_three] : 9 / 8 < 3 * π / 8))
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h.le
    rw [neg_mul, neg_div, exp_neg]
    linarith
  have hpow : (2 * exp (-3 * π / 8)) ^ finrank ℝ E ≤ (8 / 27 : ℝ) := calc
    _ ≤ (2 / 3 : ℝ) ^ finrank ℝ E := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (2 / 3 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ = _ := by norm_num
  refine (tsum_gaussian_outside_le L one_le_two (sqrt_nonneg _) u).trans ?_
  calc
    _ = (2 * exp (-3 * π / 8)) ^ finrank ℝ E * gaussianSum L 1 0 := by
      rw [sq_sqrt (by positivity), mul_pow, ← exp_natCast_mul]
      have hscale : -(π - π / (2 : ℝ) ^ 2) * ((finrank ℝ E : ℝ) / 2) =
          (finrank ℝ E : ℝ) * (-3 * π / 8) := by ring
      rw [hscale]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (gaussianSum_nonneg L 1 0)

/-- The Gaussian tail factor at radius `√dim` is less than `1 / 3` in positive dimension. -/
private theorem three_mul_two_mul_exp_pow_lt_one {n : ℕ} (hn : n ≠ 0) :
    3 * (2 * exp (-3 * π / 4)) ^ n < 1 := by
  have h_exp : (8 : ℝ) < exp (9 / 4) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hbase : 2 * exp (-3 * π / 4) ≤ (1 / 4 : ℝ) := by
    have h := h_exp.trans (exp_lt_exp.mpr (by linarith [pi_gt_three] : 9 / 4 < 3 * π / 4))
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 8) h.le
    rw [neg_mul, neg_div, exp_neg]
    linarith
  have hpow : (2 * exp (-3 * π / 4)) ^ n ≤ 2 * exp (-3 * π / 4) :=
    pow_le_of_le_one (by positivity) (hbase.trans (by norm_num)) hn
  linarith

/-- Rescaled form of Regev's covering argument: under its Gaussian tail hypothesis at
radius `r`, every point lies within `r ^ 2 / λ₁(Lᵛ)` of the full lattice `L`. -/
private theorem exists_mem_norm_sub_le_sq_div_of_tsum_gaussian_outside_le
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < finrank ℝ E) {r κ : ℝ} (hr : 0 < r) (hκ : 3 * κ < 1)
    (htail : ∀ (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] (v : E),
      (∑' x : {x : M // r ≤ ‖v + (x : E)‖}, exp (-π * ‖v + (x.val : E)‖ ^ 2)) ≤
        κ * gaussianSum M 1 0)
    (u : E) :
    ∃ x ∈ L, ‖u - x‖ ≤ r ^ 2 / successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, hn⟩ := by
  let d := successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, hn⟩
  have hd : 0 < d := successiveMin_pos (dual L)
    (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) _
  -- Scale `L` by `c = d / r`, so that the nonzero dual vectors have norm at least `r`.
  let c := d / r
  have hc : 0 < c := div_pos hd hr
  let : NeZero c := ⟨hc.ne'⟩
  have hshort (x : E) (hx : x ∈ dual (c • L)) (hx0 : x ≠ 0) : r ≤ ‖x‖ := by
    rw [dual_smul L hc.ne'] at hx
    obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
    have hy0 : y ≠ 0 := fun hy0 ↦ hx0 (by rw [hy0, smul_zero])
    have hdy : d ≤ ‖y‖ := firstMinimum_le_norm (dual L) hn hy hy0
    rw [norm_smul, norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc]
    have hrc : r * c = d := by dsimp only [c]; field_simp
    rwa [hrc]
  obtain ⟨x, hx, hux⟩ :=
    exists_norm_sub_lt_of_tsum_gaussian_outside_le (c • L) hr hκ htail hshort (c • u)
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [← smul_sub, norm_smul, norm_of_nonneg hc.le] at hux
  refine ⟨y, hy, ?_⟩
  calc
    ‖u - y‖ ≤ r / c := (le_div_iff₀ hc).2 (by linarith [hux.le])
    _ = r ^ 2 / d := by dsimp only [c]; field_simp

public section

/-- A vector `y` of the dual of `L` keeps the point `y / (2‖y‖²)` at distance at least
`1 / (2‖y‖)` from every vector of `L`: for `y ≠ 0` the point pairs with `y` to `1 / 2`, while
every vector of `L` pairs with `y` to an integer. For `y = 0` the bound is `0`. -/
theorem _root_.Submodule.inv_two_mul_norm_le_norm_sub_of_mem_dual (L : Submodule ℤ E) {y : E}
    (hy : y ∈ dual L) {x : E} (hx : x ∈ L) :
    (2 * ‖y‖)⁻¹ ≤ ‖(2 * ‖y‖ ^ 2)⁻¹ • y - x‖ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  obtain ⟨m, hm⟩ := mem_dual.1 hy x hx
  have hpair : ⟪y, (2 * ‖y‖ ^ 2)⁻¹ • y - x⟫ = 1 / 2 - m := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hm]
    field_simp
  -- An integer is at distance at least `1 / 2` from `1 / 2`.
  have hhalf : (1 / 2 : ℝ) ≤ |1 / 2 - (m : ℝ)| := by
    rcases le_or_gt m 0 with h | h
    · have h' : (m : ℝ) ≤ 0 := Int.cast_nonpos.2 h
      exact (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 - m).trans (le_abs_self _)
    · have h' : (1 : ℝ) ≤ m := by exact_mod_cast h
      exact (by linarith : (1 / 2 : ℝ) ≤ -(1 / 2 - m)).trans (neg_le_abs _)
  have hcs := abs_real_inner_le_norm y ((2 * ‖y‖ ^ 2)⁻¹ • y - x)
  rw [hpair] at hcs
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

variable [FiniteDimensional ℝ E]

/-- **Regev's covering theorem.** If every nonzero vector of the inner-product dual of a
discrete `L` has norm at least `√dim`, in positive dimension, then every point lies at distance
less than `√dim` from a vector of `L`. -/
theorem _root_.Submodule.exists_mem_norm_sub_lt_sqrt_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] (hn : 0 < finrank ℝ E)
    (hshort : ∀ x ∈ dual L, x ≠ 0 → √(finrank ℝ E : ℝ) ≤ ‖x‖) (u : E) :
    ∃ x ∈ L, ‖u - x‖ < √(finrank ℝ E : ℝ) :=
  exists_norm_sub_lt_of_tsum_gaussian_outside_le L (sqrt_pos.2 (Nat.cast_pos.2 hn))
    (three_mul_two_mul_exp_pow_lt_one hn.ne') (fun M _ _ v ↦
      tsum_gaussian_outside_sqrt_finrank_le M v) hshort u

/-- In positive dimension, every point lies within `dim / λ₁(Lᵛ)` of a vector of the full
lattice `L`, where `λ₁(Lᵛ)` is the first Euclidean minimum of its dual. -/
theorem _root_.Submodule.exists_mem_norm_sub_le_finrank_div_successiveMin_dual
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : 0 < finrank ℝ E) (u : E) :
    ∃ x ∈ L, ‖u - x‖ ≤
      (finrank ℝ E : ℝ) / successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, hn⟩ := by
  simpa only [sq_sqrt (Nat.cast_nonneg _)] using
    exists_mem_norm_sub_le_sq_div_of_tsum_gaussian_outside_le L hn
      (sqrt_pos.2 (Nat.cast_pos.2 hn)) (three_mul_two_mul_exp_pow_lt_one hn.ne')
      (fun M _ _ v ↦ tsum_gaussian_outside_sqrt_finrank_le M v) u

/-- In dimension at least three, every point lies within `dim / (2 * λ₁(Lᵛ))` of a
vector of the full lattice `L`, where `λ₁(Lᵛ)` is the first Euclidean minimum of its dual. -/
theorem _root_.Submodule.exists_mem_norm_sub_le_finrank_div_two_mul_successiveMin_dual
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 3 ≤ finrank ℝ E) (u : E) :
    ∃ x ∈ L, ‖u - x‖ ≤ (finrank ℝ E : ℝ) /
      (2 * successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩) := by
  simpa only [sq_sqrt (by positivity : (0 : ℝ) ≤ (finrank ℝ E : ℝ) / 2), div_div] using
    exists_mem_norm_sub_le_sq_div_of_tsum_gaussian_outside_le L (by omega)
      (sqrt_pos.2 (by positivity)) (by norm_num : 3 * (8 / 27 : ℝ) < 1)
      (fun M _ _ v ↦ tsum_gaussian_outside_sqrt_half_finrank_le M hn v) u

/-- In positive dimension, some point lies at distance at least `1 / (2 * λ₁(Lᵛ))` from every
vector of the full lattice `L`, where `λ₁(Lᵛ)` is the first Euclidean minimum of its dual. -/
theorem _root_.Submodule.exists_forall_mem_inv_two_mul_successiveMin_dual_le_norm_sub
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : 0 < finrank ℝ E) :
    ∃ u : E, ∀ x ∈ L,
      (2 * successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, hn⟩)⁻¹ ≤ ‖u - x‖ := by
  have hK := ConvexBody.zero_mem_interior_of_coe_eq_closedBall
    (ConvexBody.coe_closedUnitBall (E := E))
  have hd := successiveMin_nonneg (dual L) (ConvexBody.closedUnitBall E) ⟨0, hn⟩
  -- A shortest nonzero dual vector `y` has `‖y‖ ≤ λ₁(Lᵛ)`.
  obtain ⟨y, hy, hy0, hyK⟩ := (successiveMin_zero_le_iff (dual L) hK hn hd).1 le_rfl
  have hyd :=
    (ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall hd).1 hyK
  refine ⟨(2 * ‖y‖ ^ 2)⁻¹ • y, fun x hx ↦ ?_⟩
  refine le_trans ?_ (L.inv_two_mul_norm_le_norm_sub_of_mem_dual hy hx)
  exact inv_anti₀ (by positivity) (by linarith)

end

end ZLattice

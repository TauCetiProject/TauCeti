/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The discrete Sobolev inequality on the integer lattice

For a multi-index `α : Fin n → ℕ`, `fwdQuotPow h α` is the iterated forward difference quotient
`D₊^α = ∏ᵢ D₊ᵢ^{αᵢ}`, where `D₊ᵢ` is the forward quotient `fwdQuot h (Pi.single i 1)` in the `i`th
coordinate direction; the factors commute (`fwdQuot_comm`), and `D₊^{α + β} = D₊^α D₊^β`
(`fwdQuotPow_add`).

The discrete Sobolev inequality bounds the value of a finitely supported state at every lattice
point by the discrete norms of its mixed first differences: for `h > 0`,

    |v j|² ≤ Σ_{s ⊆ Fin n} ‖D₊^{1_s} v‖²_h,

where `1_s` is the indicator multi-index of `s` (`dotProduct_self_le_sum_gridNormSq_fwdQuotPow`).
The constant is `1`, independent of `h` and `n`. Applied to `D₊^β v` it gives the pointwise bound
`|D₊^β v j|² ≤ Σ_s ‖D₊^{β + 1_s} v‖²_h` on differences
(`dotProduct_self_fwdQuotPow_le_sum_gridNormSq_fwdQuotPow_add`).

It is the discrete analogue of the Sobolev inequality on a cube proved by induction over the
coordinates in F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3,
Problem 3, (3.25a)–(3.25d), pp. 169–170. In one dimension, with `a_m` the values along a line
through `j`, `|a₀|² = Σ_{m ≥ 0}(|a_m|² − |a_{m+1}|²)`, and each term is at most
`(h/2)(|a_m|² + |a_{m+1}|²) + h |h⁻¹(a_{m+1} − a_m)|²`. In `n` dimensions the one-dimensional bound
is applied in each coordinate in turn to the slices through `j`, carried out with sums in `ℝ≥0∞`.
-/

public section

open Matrix
open scoped ENNReal

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### Iterated forward difference quotients -/

/-- The forward difference quotient in direction `d` as a linear endomorphism of states. -/
noncomputable def fwdQuotLin (h : ℝ) (d : Fin n → ℤ) : Module.End ℝ (State n N) where
  toFun := fwdQuot h d
  map_add' v w := by
    ext j : 1
    simp only [fwdQuot_apply, Finsupp.add_apply]
    module
  map_smul' c v := by
    ext j : 1
    simp only [fwdQuot_apply, Finsupp.smul_apply, RingHom.id_apply]
    module

/-- Applying `fwdQuotLin` is taking the forward difference quotient. -/
@[simp] theorem fwdQuotLin_apply (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    fwdQuotLin h d v = fwdQuot h d v := by
  rw [fwdQuotLin, LinearMap.coe_mk, AddHom.coe_mk]

/-- Forward difference quotients in two directions commute as endomorphisms. -/
theorem commute_fwdQuotLin (h : ℝ) (d d' : Fin n → ℤ) :
    Commute (fwdQuotLin (N := N) h d) (fwdQuotLin h d') :=
  LinearMap.ext fun v ↦ by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      fwdQuotLin_apply, fwdQuotLin_apply, fwdQuotLin_apply, fwdQuotLin_apply, fwdQuot_comm]

/-- Powers of the coordinate forward quotients commute pairwise. -/
theorem pairwise_commute_fwdQuotLin_pow (h : ℝ) (α : Fin n → ℕ) (s : Set (Fin n)) :
    s.Pairwise
      (Function.onFun Commute fun i ↦ fwdQuotLin (N := N) h (Pi.single i 1) ^ α i) :=
  fun _ _ _ _ _ ↦ (commute_fwdQuotLin h _ _).pow_pow _ _

/-- The iterated forward difference quotient `D₊^α = ∏ᵢ D₊ᵢ^{αᵢ}` for a multi-index `α`, where
`D₊ᵢ = fwdQuot h (Pi.single i 1)` is the forward quotient in the `i`th coordinate direction. -/
noncomputable def fwdQuotPow (h : ℝ) (α : Fin n → ℕ) (v : State n N) : State n N :=
  Finset.univ.noncommProd (fun i ↦ fwdQuotLin h (Pi.single i 1) ^ α i)
    (pairwise_commute_fwdQuotLin_pow h α _) v

/-- The iterated quotient is the product over the coordinates of the powers of `D₊ᵢ`. -/
theorem fwdQuotPow_def (h : ℝ) (α : Fin n → ℕ) (v : State n N) :
    fwdQuotPow h α v = Finset.univ.noncommProd (fun i ↦ fwdQuotLin h (Pi.single i 1) ^ α i)
      (pairwise_commute_fwdQuotLin_pow h α _) v := by
  rw [fwdQuotPow]

/-- The iterated quotient of order zero is the identity. -/
@[simp] theorem fwdQuotPow_zero (h : ℝ) (v : State n N) : fwdQuotPow h 0 v = v := by
  rw [fwdQuotPow_def, Finset.noncommProd_eq_pow_card _ _ _ 1 fun i _ ↦ by simp, one_pow,
    one_apply_eq_self]

/-- Iterated quotients compose by adding multi-indices: `D₊^{α + β} = D₊^α D₊^β`. -/
theorem fwdQuotPow_add (h : ℝ) (α β : Fin n → ℕ) (v : State n N) :
    fwdQuotPow h (α + β) v = fwdQuotPow h α (fwdQuotPow h β v) := by
  rw [fwdQuotPow_def, fwdQuotPow_def, fwdQuotPow_def, ← mul_apply_eq_comp,
    ← Finset.noncommProd_mul_distrib _ _ _ _
      fun _ _ _ _ _ ↦ (commute_fwdQuotLin h _ _).pow_pow _ _]
  congr 1
  exact Finset.noncommProd_congr rfl (fun i _ ↦ by simp [pow_add]) _

/-- The iterated quotient for the unit multi-index at `i` is the forward quotient `D₊ᵢ`. -/
theorem fwdQuotPow_single (h : ℝ) (i : Fin n) (v : State n N) :
    fwdQuotPow h (Pi.single i 1) v = fwdQuot h (Pi.single i 1) v := by
  classical
  rw [fwdQuotPow_def, ← Finset.mul_noncommProd_erase _ (Finset.mem_univ i) _ _
      (pairwise_commute_fwdQuotLin_pow h _ _),
    Finset.noncommProd_eq_pow_card _ _ _ 1 fun l hl ↦ by
      simp [Finset.ne_of_mem_erase hl], one_pow, mul_one]
  simp

/-- Adding the unit multi-index at `i` applies one more forward quotient in direction `i`. -/
theorem fwdQuotPow_add_single (h : ℝ) (α : Fin n → ℕ) (i : Fin n) (v : State n N) :
    fwdQuotPow h (α + Pi.single i 1) v = fwdQuot h (Pi.single i 1) (fwdQuotPow h α v) := by
  rw [add_comm, fwdQuotPow_add, fwdQuotPow_single]

/-! ### The one-dimensional inequality -/

/-- The pointwise inequality behind the one-dimensional discrete Sobolev inequality:
`|x|² − |y|² ≤ (h/2)(|x|² + |y|²) + h |h⁻¹(y − x)|²` for `h > 0`. -/
private theorem dotProduct_self_sub_le {h : ℝ} (hh : 0 < h) (x y : Fin N → ℝ) :
    x ⬝ᵥ x - y ⬝ᵥ y ≤
      h / 2 * (x ⬝ᵥ x) + h / 2 * (y ⬝ᵥ y) + h * ((h⁻¹ • (y - x)) ⬝ᵥ (h⁻¹ • (y - x))) := by
  simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  set a := x c
  set b := y c
  have key : h * (h⁻¹ * (b - a) * (h⁻¹ * (b - a))) = (b - a) ^ 2 / h := by
    field_simp
  rw [key]
  have h3 : 0 ≤ (b - a) ^ 2 / h + (b - a) * (a + b) + h * (a + b) ^ 2 / 4 := by
    have : h * ((b - a) ^ 2 / h + (b - a) * (a + b) + h * (a + b) ^ 2 / 4) =
        ((b - a) + h * (a + b) / 2) ^ 2 := by
      field_simp
      ring
    exact (mul_nonneg_iff_of_pos_left hh).1 (this ▸ sq_nonneg _)
  nlinarith [mul_nonneg hh.le (sq_nonneg (a - b))]

/-- The value of a state at `k` vanishes far out along the line through `k` in direction `i`. -/
private theorem exists_apply_add_nsmul_eq_zero (w : State n N) (i : Fin n) (k : Fin n → ℤ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → w (k + (m : ℤ) • Pi.single i 1) = 0 := by
  refine ⟨w.support.sup (fun k' ↦ (k' i - k i).toNat) + 1, fun m hm ↦ ?_⟩
  by_contra hne
  have hle := Finset.le_sup (f := fun k' ↦ (k' i - k i).toNat) (Finsupp.mem_support_iff.2 hne)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    add_sub_cancel_left, Int.toNat_natCast] at hle
  omega

/-- The one-dimensional discrete Sobolev inequality along the line through `k` in direction `i`,
with real sums over the first `M + 1` points. -/
private theorem dotProduct_self_le_sum_range {h : ℝ} (hh : 0 < h) (w : State n N) (i : Fin n)
    (k : Fin n → ℤ) {M : ℕ} (hM : ∀ m : ℕ, M ≤ m → w (k + (m : ℤ) • Pi.single i 1) = 0) :
    w k ⬝ᵥ w k ≤ h * ∑ m ∈ Finset.range (M + 1),
      (w (k + (m : ℤ) • Pi.single i 1) ⬝ᵥ w (k + (m : ℤ) • Pi.single i 1) +
        fwdQuot h (Pi.single i 1) w (k + (m : ℤ) • Pi.single i 1) ⬝ᵥ
          fwdQuot h (Pi.single i 1) w (k + (m : ℤ) • Pi.single i 1)) := by
  set a : ℕ → Fin N → ℝ := fun m ↦ w (k + (m : ℤ) • Pi.single i 1) with ha
  have hsucc (m : ℕ) : fwdQuot h (Pi.single i 1) w (k + (m : ℤ) • Pi.single i 1) =
      h⁻¹ • (a (m + 1) - a m) := by
    simp only [fwdQuot_apply, ha, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
  simp only [hsucc]
  have hk : w k = a 0 := by simp [ha]
  have htel : a 0 ⬝ᵥ a 0 = ∑ m ∈ Finset.range M, (a m ⬝ᵥ a m - a (m + 1) ⬝ᵥ a (m + 1)) := by
    rw [Finset.sum_range_sub' (fun m ↦ a m ⬝ᵥ a m), show a M = 0 from hM M le_rfl,
      zero_dotProduct, sub_zero]
  have hnn (m : ℕ) : 0 ≤ a m ⬝ᵥ a m := dotProduct_self_nonneg _
  have hnn' (m : ℕ) : 0 ≤ (h⁻¹ • (a (m + 1) - a m)) ⬝ᵥ (h⁻¹ • (a (m + 1) - a m)) :=
    dotProduct_self_nonneg _
  have hstep := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) ↦
    dotProduct_self_sub_le hh (a m) (a (m + 1))
  rw [← htel, Finset.sum_add_distrib, Finset.sum_add_distrib] at hstep
  rw [hk, Finset.mul_sum, Finset.sum_range_succ]
  have hsplit : ∑ m ∈ Finset.range M, h * (a m ⬝ᵥ a m +
      (h⁻¹ • (a (m + 1) - a m)) ⬝ᵥ (h⁻¹ • (a (m + 1) - a m))) =
      ∑ m ∈ Finset.range M, h / 2 * (a m ⬝ᵥ a m) + ∑ m ∈ Finset.range M, h / 2 * (a m ⬝ᵥ a m) +
        ∑ m ∈ Finset.range M,
          h * ((h⁻¹ • (a (m + 1) - a m)) ⬝ᵥ (h⁻¹ • (a (m + 1) - a m))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hshift : ∑ m ∈ Finset.range M, h / 2 * (a (m + 1) ⬝ᵥ a (m + 1)) ≤
      ∑ m ∈ Finset.range M, h / 2 * (a m ⬝ᵥ a m) + h / 2 * (a M ⬝ᵥ a M) := by
    have := Finset.sum_range_succ' (fun m ↦ h / 2 * (a m ⬝ᵥ a m)) M
    rw [Finset.sum_range_succ] at this
    nlinarith [hnn 0]
  have hlast : 0 ≤ h * (a M ⬝ᵥ a M +
      (h⁻¹ • (a (M + 1) - a M)) ⬝ᵥ (h⁻¹ • (a (M + 1) - a M))) :=
    mul_nonneg hh.le (add_nonneg (hnn M) (hnn' M))
  rw [hsplit]
  nlinarith [hnn' M, hnn M]

/-! ### Slices through a lattice point -/

/-- The squared Euclidean length of a state at a lattice point, in `ℝ≥0∞`. -/
private noncomputable def sqLen (w : State n N) (k : Fin n → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (w k ⬝ᵥ w k)

/-- The one-dimensional discrete Sobolev inequality along the line through `k` in direction `i`,
in `ℝ≥0∞`. -/
private theorem sqLen_le_tsum {h : ℝ} (hh : 0 < h) (w : State n N) (i : Fin n)
    (k : Fin n → ℤ) :
    sqLen w k ≤ ENNReal.ofReal h * ∑' m : ℤ, (sqLen w (k + m • Pi.single i 1) +
      sqLen (fwdQuot h (Pi.single i 1) w) (k + m • Pi.single i 1)) := by
  obtain ⟨M, hM⟩ := exists_apply_add_nsmul_eq_zero w i k
  refine (ENNReal.ofReal_le_ofReal (dotProduct_self_le_sum_range hh w i k hM)).trans ?_
  rw [ENNReal.ofReal_mul hh.le, ENNReal.ofReal_sum_of_nonneg fun m _ ↦
    add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)]
  gcongr
  refine le_trans (le_of_eq ?_) (sum_le_tsum ((Finset.range (M + 1)).map Nat.castEmbedding))
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun m _ ↦
    ENNReal.ofReal_add (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)

/-- The displacements that vanish off the coordinates in `T`. -/
private abbrev Disp (T : Finset (Fin n)) := {g : Fin n → ℤ // ∀ l ∉ T, g l = 0}

/-- The sum of `f` over the slice through `j` spanned by the coordinate directions in `T`. -/
private noncomputable def slab (T : Finset (Fin n)) (j : Fin n → ℤ)
    (f : (Fin n → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' g : Disp T, f (j + g)

/-- The slice spanned by no directions is the point itself. -/
private theorem slab_empty (j : Fin n → ℤ) (f : (Fin n → ℤ) → ℝ≥0∞) : slab ∅ j f = f j := by
  rw [slab, tsum_eq_single ⟨0, fun _ _ ↦ rfl⟩ fun g hg ↦ ?_]
  · simp
  · exact absurd (Subtype.ext (funext fun l ↦ g.property l (Finset.notMem_empty l))) hg

/-- The slice spanned by all directions is the whole lattice. -/
private theorem slab_univ (j : Fin n → ℤ) (f : (Fin n → ℤ) → ℝ≥0∞) :
    slab Finset.univ j f = ∑' k, f k :=
  Equiv.tsum_eq ((Equiv.subtypeUnivEquiv fun _ l hl ↦ absurd (Finset.mem_univ l) hl).trans
    (Equiv.addLeft j)) f

/-- Adding a direction `i ∉ T` to a slice sums over the lines in direction `i`. -/
private theorem slab_insert {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) (j : Fin n → ℤ)
    (f : (Fin n → ℤ) → ℝ≥0∞) :
    slab (insert i T) j f = ∑' g : Disp T, ∑' m : ℤ, f (j + g.val + m • Pi.single i 1) := by
  classical
  let e : Disp T × ℤ ≃ Disp (insert i T) :=
    { toFun := fun p ↦ ⟨p.fst.val + p.snd • Pi.single i 1, fun l hl ↦ by
        rw [Finset.mem_insert, not_or] at hl
        simp [p.fst.property l hl.right, hl.left]⟩
      invFun := fun g ↦ (⟨Function.update g.val i 0, fun l hl ↦ by
        by_cases hli : l = i
        · simp [hli]
        · rw [Function.update_of_ne hli]
          exact g.property l (by simp [hli, hl])⟩, g.val i)
      left_inv := fun p ↦ by
        ext l
        · by_cases hli : l = i
          · subst hli
            simp [p.fst.property l hi]
          · simp [hli]
        · simp [p.fst.property i hi]
      right_inv := fun g ↦ by
        ext l
        by_cases hli : l = i
        · subst hli
          simp
        · simp [hli] }
  rw [slab, ← Equiv.tsum_eq e, ← tsum_prod]
  simp only [e, Equiv.coe_fn_mk, add_assoc]

/-- The slice inequality behind the discrete Sobolev inequality, by induction on the set of
directions `T`. -/
private theorem sqLen_le_slab {h : ℝ} (hh : 0 < h) (v : State n N) (j : Fin n → ℤ)
    (T : Finset (Fin n)) :
    sqLen v j ≤ ENNReal.ofReal h ^ T.card *
      ∑ s ∈ T.powerset, slab T j (sqLen (fwdQuotPow h (fun i ↦ if i ∈ s then 1 else 0) v)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.powerset_empty, Finset.sum_singleton,
      slab_empty, Finset.notMem_empty, ite_false]
    rw [← Pi.zero_def, fwdQuotPow_zero]
  | @insert i T hi ih =>
    have hstep (w : State n N) : slab T j (sqLen w) ≤ ENNReal.ofReal h *
        (slab (insert i T) j (sqLen w) +
          slab (insert i T) j (sqLen (fwdQuot h (Pi.single i 1) w))) := by
      rw [slab_insert hi, slab_insert hi, ← tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun g ↦ ?_
      rw [← tsum_add]
      exact sqLen_le_tsum hh w i (j + g)
    have hind (s : Finset (Fin n)) (hs : s ∈ T.powerset) :
        (fun l ↦ if l ∈ insert i s then 1 else 0) =
          (fun l ↦ if l ∈ s then 1 else 0) + (Pi.single i 1 : Fin n → ℕ) := by
      have his : i ∉ s := fun h ↦ hi (Finset.mem_powerset.1 hs h)
      funext l
      by_cases hli : l = i
      · subst hli
        simp [his]
      · simp [Finset.mem_insert, hli]
    calc sqLen v j ≤ ENNReal.ofReal h ^ T.card *
          ∑ s ∈ T.powerset, slab T j (sqLen (fwdQuotPow h (fun i ↦ if i ∈ s then 1 else 0) v)) :=
          ih
      _ ≤ ENNReal.ofReal h ^ T.card * ∑ s ∈ T.powerset, ENNReal.ofReal h *
          (slab (insert i T) j (sqLen (fwdQuotPow h (fun i ↦ if i ∈ s then 1 else 0) v)) +
            slab (insert i T) j (sqLen (fwdQuot h (Pi.single i 1)
              (fwdQuotPow h (fun i ↦ if i ∈ s then 1 else 0) v)))) := by
          gcongr with s
          exact hstep _
      _ = _ := by
          rw [Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi, pow_succ, mul_assoc,
            ← Finset.mul_sum, Finset.sum_add_distrib]
          congr 3
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [hind s hs, fwdQuotPow_add_single]

/-- The extended squared norm of a state is the extended `hⁿ`-weighted sum of its squared
lengths. -/
private theorem ofReal_pow_mul_tsum_sqLen {h : ℝ} (hh : 0 ≤ h) (w : State n N) :
    ENNReal.ofReal h ^ n * ∑' k, sqLen w k = ENNReal.ofReal (gridNormSq h w) := by
  rw [gridNormSq_eq_sum_of_subset h w subset_rfl, ENNReal.ofReal_mul (pow_nonneg hh n),
    ENNReal.ofReal_pow hh, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dotProduct_self_nonneg _,
    tsum_eq_sum (s := w.support) fun k hk ↦ by simp [sqLen, Finsupp.notMem_support_iff.1 hk]]
  rfl

/-! ### The discrete Sobolev inequality -/

/-- **Discrete Sobolev inequality.** For `h > 0`, the squared value of a finitely supported state
at any lattice point is at most the sum, over the sets `s` of coordinate directions, of the
squared discrete norms of its mixed forward differences `D₊^{1_s} v`:
`|v j|² ≤ Σ_{s ⊆ Fin n} ‖D₊^{1_s} v‖²_h`. -/
theorem dotProduct_self_le_sum_gridNormSq_fwdQuotPow {h : ℝ} (hh : 0 < h) (v : State n N)
    (j : Fin n → ℤ) :
    v j ⬝ᵥ v j ≤
      ∑ s : Finset (Fin n), gridNormSq h (fwdQuotPow h (fun i ↦ if i ∈ s then 1 else 0) v) := by
  have key := sqLen_le_slab hh v j Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ, Finset.mul_sum] at key
  simp only [slab_univ, ofReal_pow_mul_tsum_sqLen hh.le] at key
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ gridNormSq_nonneg hh.le _] at key
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun s _ ↦ gridNormSq_nonneg hh.le _)).1 key

/-- The discrete Sobolev inequality applied to a difference: for `h > 0`,
`|D₊^β v j|² ≤ Σ_{s ⊆ Fin n} ‖D₊^{β + 1_s} v‖²_h`. -/
theorem dotProduct_self_fwdQuotPow_le_sum_gridNormSq_fwdQuotPow_add {h : ℝ} (hh : 0 < h)
    (β : Fin n → ℕ) (v : State n N) (j : Fin n → ℤ) :
    fwdQuotPow h β v j ⬝ᵥ fwdQuotPow h β v j ≤
      ∑ s : Finset (Fin n),
        gridNormSq h (fwdQuotPow h (β + fun i ↦ if i ∈ s then 1 else 0) v) := by
  simpa only [add_comm β, fwdQuotPow_add] using
    dotProduct_self_le_sum_gridNormSq_fwdQuotPow hh (fwdQuotPow h β v) j

end TauCeti.SymmetricHyperbolic.LatticeGrid

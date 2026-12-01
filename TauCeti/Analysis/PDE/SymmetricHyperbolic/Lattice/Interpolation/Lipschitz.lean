/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Hat
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Lipschitz bound for multilinear interpolation

Write `x[i ↦ t]` for the point `x` with its `i`th coordinate replaced by `t`. Along each
coordinate line the multilinear interpolant `interp h v` is affine on every cell
`h m ≤ t ≤ h (m + 1)`, with the values at the two cell faces as end values
(`interp_update_eq`): with `m = ⌊t/h⌋` and `θ = t/h − m`,

    interp h v (x[i ↦ t]) = (1 − θ) • interp h v (x[i ↦ h m]) + θ • interp h v (x[i ↦ h m + h]).

The difference of the two face values is the interpolant of the forward difference
`v (· + eᵢ) − v`, so it is bounded by any bound `C` on that difference
(`norm_interp_update_add_sub_le`). The right derivative of the coordinate slice is therefore
bounded by `C/h` for `h > 0`, and the mean value inequality bounds the change along the line
by `(C/h) |s − t|`. Changing one coordinate at a time gives the **Lipschitz bound**
(`norm_interp_sub_le`)

    ‖interp h v x − interp h v y‖ ≤ (C/|h|) Σᵢ |xᵢ − yᵢ|.

It holds for every mesh: at `h = 0` the interpolant is constant (`interp_zero_mesh`), and a
negative mesh reduces to a positive one by `interp (−h) v (−x) = interp h v x`
(`interp_neg_mesh_neg`).

For a vector-valued lattice function with `‖D₊ᵢ v j‖ ≤ L` for all `i` and `j` this reads
`‖interp h v x − interp h v y‖ ≤ L Σᵢ |xᵢ − yᵢ|` (`norm_interp_sub_le_of_fwdQuotFun`, and
`norm_interp_sub_le_of_fwdQuot` for states).
-/

public section

open Filter Set Topology

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- On the cell `[m, m + 1]` every integer translate of the hat function is affine:
`φ(m + θ − k) = (1 − θ) φ(m − k) + θ φ(m + 1 − k)` for `θ ∈ [0, 1]`. -/
theorem hatFunction_add_sub_intCast (m k : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    hatFunction (m + θ - k) =
      (1 - θ) * hatFunction (m - k) + θ * hatFunction (m + 1 - k) := by
  have hint (z : ℤ) (hz : z ≠ 0) : hatFunction z = 0 := by
    refine hatFunction_eq_zero_iff.2 ?_
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
    exact_mod_cast this
  have hone : hatFunction 1 = 0 := by simpa using hint 1 one_ne_zero
  have hnegone : hatFunction (-1) = 0 := by rw [hatFunction_neg, hone]
  rcases eq_or_ne k m with rfl | hkm
  · rw [add_sub_cancel_left, sub_self, add_sub_cancel_left, hatFunction_of_mem_Icc h0 h1,
      hatFunction_zero, hone]
    ring
  rcases eq_or_ne k (m + 1) with rfl | hkm'
  · push_cast
    rw [show (m : ℝ) + θ - (m + 1) = θ - 1 by ring, show (m : ℝ) - (m + 1) = -1 by ring,
      sub_self, hatFunction_sub_one h0 h1, hnegone, hatFunction_zero]
    ring
  have h₁ : hatFunction (m - k) = 0 := by
    simpa using hint (m - k) (sub_ne_zero.2 hkm.symm)
  have h₂ : hatFunction (m + 1 - k) = 0 := by
    simpa using hint (m + 1 - k) (sub_ne_zero.2 hkm'.symm)
  rw [h₁, h₂, mul_zero, mul_zero, add_zero]
  refine hatFunction_eq_zero_iff.2 ?_
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (m : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : m + 2 ≤ k)
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The point `x` with its `i`th coordinate replaced by `t`. -/
private noncomputable abbrev updateCoord (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)

/-- The lattice cell of `x[i ↦ t]` has lower corner `⌊t/h⌋` in the coordinate `i`. -/
private theorem interpIndex_updateCoord (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (t : ℝ) : interpIndex h (updateCoord x i t) =
      Function.update (interpIndex h x) i ⌊t / h⌋ := by
  funext l
  rcases eq_or_ne l i with rfl | hl
  · simp
  · simp [hl]

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- At mesh `0` every point lies in the cell of the origin with position `0`, so the
interpolant is the constant `v 0`. -/
@[simp] theorem interp_zero_mesh (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp 0 v x = v 0 := by
  have hidx : interpIndex 0 x = 0 := funext fun i ↦ by simp
  have hfrac : interpFrac 0 x = 0 := funext fun i ↦ by simp
  rw [interp_def, hidx, hfrac, Finset.sum_eq_single ∅ (fun s _ hs ↦ by simp [interpWeight_zero, hs])
    (by simp)]
  simp [interpWeight_zero]

/-- Reflecting both the mesh and the point does not change the interpolant:
`interp (−h) v (−x) = interp h v x`, since `(−xᵢ)/(−h) = xᵢ/h`. -/
theorem interp_neg_mesh_neg (h : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp (-h) v (-x) = interp h v x := by
  have hidx : interpIndex (-h) (-x) = interpIndex h x := funext fun i ↦ by simp [neg_div_neg_eq]
  have hfrac : interpFrac (-h) (-x) = interpFrac h x := funext fun i ↦ by simp [neg_div_neg_eq]
  rw [interp_def, interp_def, hidx, hfrac]

/-- **Cell decomposition along a coordinate.** On the cell `h m ≤ t < h (m + 1)` with
`m = ⌊t/h⌋`, the interpolant along the `i`th coordinate line is the affine combination of its
values on the two faces of the cell, with weights `1 − θ` and `θ = t/h − m`. -/
theorem interp_update_eq (h : ℝ) (v : (Fin n → ℤ) → E)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) =
      (1 - Int.fract (t / h)) •
          interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * ⌊t / h⌋))) +
        Int.fract (t / h) •
          interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * ⌊t / h⌋ + h))) := by
  classical
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  set m := ⌊t / h⌋
  set θ := Int.fract (t / h)
  have hm0 : ⌊h * m / h⌋ = m := by rw [mul_div_cancel_left₀ _ hh, Int.floor_intCast]
  have hm1 : ⌊(h * m + h) / h⌋ = m + 1 := by
    rw [show h * m + h = h * ((m + 1 : ℤ) : ℝ) by push_cast; ring, mul_div_cancel_left₀ _ hh,
      Int.floor_intCast]
  set j := interpIndex h (updateCoord x i t)
  set K : Finset (Fin n → ℤ) := Fintype.piFinset fun l ↦ Finset.Icc (j l - 1) (j l + 2)
  have hmemK (c : Fin n → ℤ) (hc : ∀ l, j l ≤ c l ∧ c l ≤ j l + 2) : c ∈ K :=
    Fintype.mem_piFinset.2 fun l ↦ Finset.mem_Icc.2 ⟨by linarith [(hc l).1], (hc l).2⟩
  have hjc (u : ℝ) (hu : ⌊u / h⌋ = m ∨ ⌊u / h⌋ = m + 1) (s : Finset (Fin n)) :
      interpIndex h (updateCoord x i u) + latticeIndicator s ∈ K := by
    refine hmemK _ fun l ↦ ?_
    have hind := latticeIndicator_apply_eq_zero_or_eq_one s l
    simp only [Pi.add_apply, j, interpIndex_updateCoord]
    rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self]
      omega
    · simp only [Function.update_of_ne hl]
      omega
  rw [interp_eq_sum_hatFunction h v _ (hjc t (Or.inl rfl)),
    interp_eq_sum_hatFunction h v _ (hjc _ (Or.inl hm0)),
    interp_eq_sum_hatFunction h v _ (hjc _ (Or.inr hm1)), Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest (u u' : ℝ) :
      ∏ l ∈ Finset.univ.erase i,
          hatFunction ((WithLp.toLp 2 (Function.update (WithLp.ofLp x) i u)) l / h - k l) =
        ∏ l ∈ Finset.univ.erase i,
          hatFunction ((WithLp.toLp 2 (Function.update (WithLp.ofLp x) i u')) l / h - k l) :=
    Finset.prod_congr rfl fun l hl ↦ by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest (h * m) t, hrest (h * m + h) t]
  simp only [Function.update_self]
  have ht : t / h = m + θ := (Int.floor_add_fract (t / h)).symm
  rw [ht, hatFunction_add_sub_intCast m (k i) (Int.fract_nonneg _) (Int.fract_lt_one _).le,
    mul_div_cancel_left₀ _ hh, show (h * m + h) / h = m + 1 by field_simp]
  ring

end Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two face values of a cell along the `i`th coordinate line differ by the interpolant of
the forward difference `v (· + eᵢ) − v`, so by at most any bound on that difference. -/
theorem norm_interp_update_add_sub_le (h : ℝ) {v : (Fin n → ℤ) → E} {C : ℝ}
    {i : Fin n} (hv : ∀ j, ‖v (j + Pi.single i 1) - v j‖ ≤ C) (x : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    ‖interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (t + h))) -
        interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t))‖ ≤ C := by
  rcases eq_or_ne h 0 with rfl | hh
  · simpa using (norm_nonneg _).trans (hv 0)
  have hpt : WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (t + h)) =
      WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t) +
        WithLp.toLp 2 fun l ↦ h * (Pi.single i 1 : Fin n → ℤ) l := by
    ext l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · simp [hl]
  rw [hpt, ← interp_translate hh, ← interp_sub]
  exact norm_interp_le h (fun j ↦ by simpa using hv j) _

/-- Along the `i`th coordinate line, for a positive mesh, the interpolant changes by at most
`(C/h) |s − t|`: by the mean value inequality, since its right derivative is a face difference
divided by `h`. -/
private theorem norm_interp_update_sub_le_of_pos {h : ℝ} (hh : 0 < h) {v : (Fin n → ℤ) → E} {C : ℝ}
    {i : Fin n} (hv : ∀ j, ‖v (j + Pi.single i 1) - v j‖ ≤ C) (x : EuclideanSpace ℝ (Fin n))
    (s t : ℝ) :
    ‖interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i s)) -
        interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t))‖ ≤ C / h * |s - t| := by
  set g : ℝ → E := fun u ↦ interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i u))
  have hg : Continuous g :=
    (continuous_interp h v).comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_const.update i continuous_id))
  have hderiv (u : ℝ) : HasDerivWithinAt g
      (h⁻¹ • (g (h * ⌊u / h⌋ + h) - g (h * ⌊u / h⌋))) (Ici u) u := by
    set m := ⌊u / h⌋
    have haff : HasDerivAt (fun w ↦ g (h * m) + (w / h - m) • (g (h * m + h) - g (h * m)))
        (h⁻¹ • (g (h * m + h) - g (h * m))) u := by
      have := (((hasDerivAt_id u).div_const h).sub_const (m : ℝ)).smul_const
        (g (h * m + h) - g (h * m)) |>.const_add (g (h * m))
      simpa [one_div] using this
    have hlt : u < h * (m + 1) := by
      have := Int.lt_floor_add_one (u / h)
      rwa [div_lt_iff₀ hh, mul_comm] at this
    have hfl (w : ℝ) (hw : w ∈ Ico u (h * (m + 1))) : ⌊w / h⌋ = m := by
      rw [Int.floor_eq_iff]
      refine ⟨(Int.floor_le (u / h)).trans (div_le_div_of_nonneg_right hw.1 hh.le), ?_⟩
      rw [div_lt_iff₀ hh, mul_comm]
      exact hw.2
    have hcell (w : ℝ) (hw : w ∈ Ico u (h * (m + 1))) :
        g w = g (h * m) + (w / h - m) • (g (h * m + h) - g (h * m)) := by
      have := interp_update_eq h v x i w
      rw [hfl w hw, ← Int.self_sub_floor, hfl w hw] at this
      simp only [g]
      rw [this, sub_smul, one_smul, smul_sub]
      abel
    refine haff.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hcell u ⟨le_rfl, hlt⟩)
    filter_upwards [Ico_mem_nhdsGE hlt] with w hw using hcell w hw
  have hbound (u : ℝ) : ‖h⁻¹ • (g (h * ⌊u / h⌋ + h) - g (h * ⌊u / h⌋))‖ ≤ C / h := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), div_eq_inv_mul C h]
    exact mul_le_mul_of_nonneg_left (norm_interp_update_add_sub_le h hv x _)
      (inv_nonneg.2 hh.le)
  have hmono (a b : ℝ) (hab : a ≤ b) : ‖g b - g a‖ ≤ C / h * (b - a) :=
    norm_image_sub_le_of_norm_deriv_right_le_segment hg.continuousOn
      (fun u _ ↦ hderiv u) (fun u _ ↦ hbound u) b ⟨hab, le_rfl⟩
  rcases le_total t s with hts | hst
  · simpa [g, abs_of_nonneg (sub_nonneg.2 hts)] using hmono t s hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    exact hmono s t hst

/-- The Lipschitz bound for a positive mesh, changing one coordinate at a time. -/
private theorem norm_interp_sub_le_of_pos {h : ℝ} (hh : 0 < h) {v : (Fin n → ℤ) → E} {C : ℝ}
    (hv : ∀ i j, ‖v (j + Pi.single i 1) - v j‖ ≤ C) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖interp h v x - interp h v y‖ ≤ C / h * ∑ i, |x i - y i| := by
  classical
  suffices key : ∀ S : Finset (Fin n), ∀ x y : EuclideanSpace ℝ (Fin n),
      (∀ l ∉ S, x l = y l) → ‖interp h v x - interp h v y‖ ≤ C / h * ∑ i ∈ S, |x i - y i| by
    exact key Finset.univ x y (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x y hxy
    have : x = y := PiLp.ext fun l ↦ hxy l (Finset.notMem_empty l)
    simp [this]
  | insert i S hiS ih =>
    intro x y hxy
    set z := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (y i))
    have hzx : WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (x i)) = x := by simp
    have hz (l : Fin n) (hl : l ≠ i) : z l = x l := by simp [z, hl]
    have h₁ : ‖interp h v x - interp h v z‖ ≤ C / h * |x i - y i| := by
      have := norm_interp_update_sub_le_of_pos hh (hv i) x (x i) (y i)
      rwa [hzx] at this
    have h₂ : ‖interp h v z - interp h v y‖ ≤ C / h * ∑ l ∈ S, |x l - y l| := by
      have hzy : ∀ l ∉ S, z l = y l := fun l hl ↦ by
        rcases eq_or_ne l i with rfl | hli
        · simp [z]
        · rw [hz l hli]
          exact hxy l (by simp [hli, hl])
      have := ih z y hzy
      rwa [Finset.sum_congr rfl fun l hl ↦ by
        rw [hz l (fun h ↦ hiS (h ▸ hl))]] at this
    rw [Finset.sum_insert hiS, mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

/-- **Lipschitz bound for multilinear interpolation.** If consecutive values of `v` in every
coordinate direction differ by at most `C`, then
`‖interp h v x − interp h v y‖ ≤ (C/|h|) Σᵢ |xᵢ − yᵢ|`. -/
theorem norm_interp_sub_le (h : ℝ) {v : (Fin n → ℤ) → E} {C : ℝ}
    (hv : ∀ i j, ‖v (j + Pi.single i 1) - v j‖ ≤ C) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖interp h v x - interp h v y‖ ≤ C / |h| * ∑ i, |x i - y i| := by
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · rw [← interp_neg_mesh_neg h v x, ← interp_neg_mesh_neg h v y, abs_of_neg hneg]
    have := norm_interp_sub_le_of_pos (neg_pos.2 hneg) hv (-x) (-y)
    simpa [abs_sub_comm, neg_add_eq_sub] using this
  · simp
  · rw [abs_of_pos hpos]
    exact norm_interp_sub_le_of_pos hpos hv x y

/-- **Lipschitz bound for the interpolant of a lattice function.** If the forward difference
quotients satisfy `‖D₊ᵢ v j‖ ≤ L` for all `i` and `j`, then
`‖interp h v x − interp h v y‖ ≤ L Σᵢ |xᵢ − yᵢ|`. -/
theorem norm_interp_sub_le_of_fwdQuotFun (h : ℝ) {v : (Fin n → ℤ) → Fin N → ℝ}
    {L : ℝ} (hv : ∀ i j, ‖fwdQuotFun h (Pi.single i 1) v j‖ ≤ L)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖interp h v x - interp h v y‖ ≤ L * ∑ i, |x i - y i| := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [interp_zero_mesh, interp_zero_mesh, sub_self, norm_zero, Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((norm_nonneg _).trans (hv i 0)) (abs_nonneg _)
  have hC (i : Fin n) (j : Fin n → ℤ) : ‖v (j + Pi.single i 1) - v j‖ ≤ |h| * L := by
    have := hv i j
    rwa [fwdQuotFun_apply, norm_smul, norm_inv, Real.norm_eq_abs,
      inv_mul_le_iff₀ (abs_pos.2 hh)] at this
  have := norm_interp_sub_le h hC x y
  rwa [mul_div_cancel_left₀ _ (abs_ne_zero.2 hh)] at this

/-- **Lipschitz bound for the interpolant of a state.** If the forward difference quotients of a
finitely supported state satisfy `‖D₊ᵢ v j‖ ≤ L`, then
`‖interp h v x − interp h v y‖ ≤ L Σᵢ |xᵢ − yᵢ|`. -/
theorem norm_interp_sub_le_of_fwdQuot (h : ℝ) {v : State n N} {L : ℝ}
    (hv : ∀ i j, ‖fwdQuot h (Pi.single i 1) v j‖ ≤ L) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖interp h v x - interp h v y‖ ≤ L * ∑ i, |x i - y i| :=
  norm_interp_sub_le_of_fwdQuotFun h (fun i j ↦ by simpa [coe_fwdQuot] using hv i j) x y

end TauCeti.SymmetricHyperbolic.LatticeGrid

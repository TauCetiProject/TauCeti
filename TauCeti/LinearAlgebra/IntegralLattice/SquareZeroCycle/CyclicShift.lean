/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Transvection
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Splitting

/-!
# Cyclic shift isometry for a split square-zero cycle

Given a square-zero cycle `C` of length `n ≥ 1` in an integral lattice `L` and a splitting
`S : C.Splitting` (a vector `e ∈ L` with `δ · e = 1`), each cycle component decomposes as
`D_i = Dbar_i + d_i δ`, where `Dbar_i = S.projOrthogonal D_i ∈ E_e = (ℤe + ℤδ)^⊥` and `d_i = e · D_i`
satisfies `∑ i, d_i = 1`.

When `n ≥ 2`, each `Dbar_i` has norm `-2` and induces a reflection `S.compReflection hn i` of `L`
fixing `e`, `δ`, and `K = M^⊥`. The ordered product `s_0 s_1 ⋯ s_{n-2}` (and the identity for
`n = 1`) is an isometry `S.cyclicShift` of `L` that fixes `e`, `δ`, and `K`, satisfies
`S.cyclicShift ^ n = 1`, and cyclically shifts `Dbar_i ↦ Dbar_{i+1}`. Consequently, it induces a group
homomorphism `S.cyclicShiftHom : Multiplicative (ZMod n) →* Isometry L L`.

Composing `S.cyclicShiftHom (.ofAdd k)` with an Eichler transvection `E_{δ, w}` sends `D_i` to
`D_{i+k}` for all `i` if and only if `Dbar_j · w = d_{j-k} - d_j` for all `j`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981).
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560 (2015).
* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compos. Math. 151 (2015), 265–291.
-/

public section

namespace TauCeti.IntegralLattice.SquareZeroCycle.Splitting

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] {C : SquareZeroCycle L n} (S : C.Splitting)

/-! ## Splitting coefficients and projected components -/

/-- The splitting coefficient `d_i = e · D_i` of the `i`-th cycle component. -/
noncomputable def compCoeff (i : ZMod n) : ℤ :=
  L.integralForm S.e (C.comp i)

/-- Unfolding rule for `compCoeff`. -/
theorem compCoeff_def (i : ZMod n) : S.compCoeff i = L.integralForm S.e (C.comp i) := (rfl)

/-- The splitting coefficients sum to `1`. -/
@[simp]
theorem sum_compCoeff : ∑ i : ZMod n, S.compCoeff i = 1 := by
  simp only [compCoeff_def, ← map_sum, ← C.nullClass_def, S.integralForm_e_nullClass]

/-- Decomposition `D_i = Dbar_i + d_i δ` along the splitting. -/
theorem comp_eq_projOrthogonal_add (i : ZMod n) :
    C.comp i = (S.projOrthogonal (C.comp i) : L) + S.compCoeff i • C.nullClass := by
  have h := S.coe_projOrthogonal_of_mem_nullOrthogonal ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩
  rw [compCoeff_def, h]; abel

/-- The projected cycle components sum to zero. -/
@[simp]
theorem sum_projOrthogonal_comp : ∑ i : ZMod n, (S.projOrthogonal (C.comp i) : L) = 0 := by
  have h : (∑ i : ZMod n, S.projOrthogonal (C.comp i)) = S.projOrthogonal C.nullClass := by
    rw [C.nullClass_def, map_sum]
  rw [← Submodule.coe_sum, h, S.projOrthogonal_nullClass, Submodule.coe_zero]

/-- The pairing of two projected components agrees with the pairing of the original components. -/
@[simp]
theorem integralForm_projOrthogonal_comp (i j : ZMod n) :
    L.integralForm (S.projOrthogonal (C.comp i) : L) (S.projOrthogonal (C.comp j) : L) =
      L.integralForm (C.comp i) (C.comp j) := by
  rw [S.coe_projOrthogonal_of_mem_nullOrthogonal ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩,
    S.coe_projOrthogonal_of_mem_nullOrthogonal ⟨C.comp j, C.comp_mem_nullOrthogonal j⟩]
  simp [map_sub, C.integralForm_comp_nullClass, C.integralForm_nullClass_comp,
    C.integralForm_nullClass_self]

/-- When `n ≥ 2`, every projected cycle component has norm `-2`. -/
theorem integralNorm_projOrthogonal_comp (hn : 2 ≤ n) (i : ZMod n) :
    L.integralNorm (S.projOrthogonal (C.comp i) : L) = -2 := by
  have : Fact (1 < n) := ⟨by omega⟩
  rw [integralNorm_apply, S.integralForm_projOrthogonal_comp, C.integralForm_comp]
  have h1 : i ≠ i + 1 := fun h ↦ one_ne_zero (α := ZMod n) (by linear_combination -h)
  have h2 : i ≠ i - 1 := fun h ↦ one_ne_zero (α := ZMod n) (by linear_combination h)
  simp [h1, h2]

/-! ## Reflections in projected components -/

/-- The reflection in the projected component `Dbar_i` (for `n ≥ 2`). -/
noncomputable def compReflection (hn : 2 ≤ n) (i : ZMod n) : Isometry L L :=
  negRootReflection (S.projOrthogonal (C.comp i) : L) (S.integralNorm_projOrthogonal_comp hn i)

/-- Every component reflection fixes the null class `δ`. -/
@[simp]
theorem compReflection_carrierEquiv_nullClass (hn : 2 ≤ n) (i : ZMod n) :
    (S.compReflection hn i).carrierEquiv C.nullClass = C.nullClass := by
  rw [compReflection, negRootReflection_carrierEquiv_apply,
    L.isSymm_integralForm.eq (S.projOrthogonal (C.comp i) : L) C.nullClass,
    (S.mem_orthogonal_iff.mp (S.projOrthogonal (C.comp i)).property).1, zero_smul, add_zero]

/-- Every component reflection fixes the splitting vector `e`. -/
@[simp]
theorem compReflection_carrierEquiv_e (hn : 2 ≤ n) (i : ZMod n) :
    (S.compReflection hn i).carrierEquiv S.e = S.e := by
  rw [compReflection, negRootReflection_carrierEquiv_apply,
    L.isSymm_integralForm.eq (S.projOrthogonal (C.comp i) : L) S.e,
    (S.mem_orthogonal_iff.mp (S.projOrthogonal (C.comp i)).property).2, zero_smul, add_zero]

/-- Every component reflection fixes `K = M^⊥` pointwise. -/
theorem compReflection_carrierEquiv_of_mem_cycleOrthogonal (hn : 2 ≤ n) (i : ZMod n)
    {κ : L} (hκ : κ ∈ C.cycleOrthogonal) :
    (S.compReflection hn i).carrierEquiv κ = κ := by
  rw [compReflection, negRootReflection_carrierEquiv_apply,
    S.coe_projOrthogonal_of_mem_nullOrthogonal ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩]
  have h1 : L.integralForm (C.comp i) κ = 0 := (C.mem_cycleOrthogonal_iff κ).mp hκ i
  have h2 : L.integralForm C.nullClass κ = 0 :=
    (L.isSymm_integralForm.eq _ _).trans
      ((C.mem_nullOrthogonal_iff κ).mp (C.cycleOrthogonal_le_nullOrthogonal hκ))
  simp [map_sub, h1, h2]

/-- Every component reflection shifts any lattice vector by an element of `M₀ = M ∩ E_e`. -/
theorem compReflection_sub_mem_map_spanInfOrthogonal (hn : 2 ≤ n) (i : ZMod n) (x : L) :
    (S.compReflection hn i).carrierEquiv x - x ∈ S.spanInfOrthogonal.map S.orthogonal.subtype := by
  rw [compReflection, negRootReflection_carrierEquiv_apply, add_sub_cancel_left]
  exact Submodule.smul_mem _ _
    (Submodule.mem_map_of_mem (S.projOrthogonal_mem_spanInfOrthogonal (C.comp_mem_spanSubmodule i)))

/-! ## The cyclic shift isometry `σ` -/

private noncomputable def sumBar (k : ℕ) : L :=
  ∑ t ∈ Finset.range k, (S.projOrthogonal (C.comp t) : L)

private theorem sumBar_n : S.sumBar n = 0 := by
  rw [sumBar, ← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_).trans
    S.sum_projOrthogonal_comp
  exact congrArg (fun i : ZMod n ↦ (S.projOrthogonal (C.comp i) : L))
    (by
      have hval : ((ZMod.finEquiv n) j).val = j.val := by
        cases n with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ m => exact rfl
      rw [← hval, ZMod.natCast_zmod_val]; rfl)

private theorem integralForm_comp_sumBar {m k : ℕ}
    (hm : m + 1 < n) (hk : 1 ≤ k) (hk' : k < n) :
    L.integralForm (S.projOrthogonal (C.comp m) : L) (S.sumBar k) =
      (if k = m then 1 else 0) - (if k = m + 1 then 1 else 0) - (if m = 0 then 1 else 0) := by
  let f : ℕ → ℤ := fun t ↦
    (if (t : ZMod n) = m then 1 else 0) - (if (t : ZMod n) = (m + 1 : ℕ) then 1 else 0)
  have hstep (t : ℕ) : L.integralForm (S.projOrthogonal (C.comp m) : L)
      (S.projOrthogonal (C.comp t) : L) = f (t + 1) - f t := by
    rw [S.integralForm_projOrthogonal_comp, C.integralForm_comp]
    have h1 : ((t + 1 : ℕ) : ZMod n) = m ↔ (t : ZMod n) = (m : ZMod n) - 1 := by
      rw [Nat.cast_add_one]; constructor <;> intro h <;> linear_combination h
    have h2 : ((t + 1 : ℕ) : ZMod n) = (m + 1 : ℕ) ↔ (t : ZMod n) = m := by
      rw [Nat.cast_add_one, Nat.cast_add_one]; exact add_right_cancel_iff
    have h3 : (t : ZMod n) = (m + 1 : ℕ) ↔ (t : ZMod n) = (m : ZMod n) + 1 := by
      rw [Nat.cast_add_one]
    have h4 : (m : ZMod n) = (t : ZMod n) ↔ (t : ZMod n) = m := eq_comm
    simp only [f, h1, h2, h3, h4]
    ring
  rw [sumBar, map_sum, Finset.sum_congr rfl fun t _ ↦ hstep t, Finset.sum_range_sub]
  have hcast_eq (a b : ℕ) (ha : a < n) (hb : b < n) : ((a : ZMod n) = (b : ZMod n)) ↔ a = b :=
    ⟨fun h ↦ by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv,
    fun h ↦ by rw [h]⟩
  simp only [f, hcast_eq k m hk' (by omega), hcast_eq k (m + 1) hk' hm,
    hcast_eq 0 m (by omega) (by omega), hcast_eq 0 (m + 1) (by omega) hm,
    show 0 ≠ m + 1 by omega, ↓reduceIte, sub_zero, eq_comm (a := 0)]

private theorem compReflection_sumBar (hn : 2 ≤ n) {m k : ℕ}
    (hm : m + 1 < n) (hk : 1 ≤ k) (hk' : k < n) :
    (S.compReflection hn m).carrierEquiv (S.sumBar k) =
      if m = 0 then (if k = 1 then -S.sumBar 1 else S.sumBar k - S.sumBar 1)
      else if k = m then S.sumBar (m + 1)
      else if k = m + 1 then S.sumBar m
      else S.sumBar k := by
  rw [compReflection, negRootReflection_carrierEquiv_apply,
    S.integralForm_comp_sumBar hm hk hk']
  have hbar : (S.projOrthogonal (C.comp m) : L) = S.sumBar (m + 1) - S.sumBar m := by
    simp [sumBar, Finset.sum_range_succ]
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : (S.projOrthogonal (C.comp 0) : L) = S.sumBar 1 := by simp [sumBar]
    by_cases hk1 : k = 1
    · subst hk1; simp [h1]; module
    · have hk0 : k ≠ 0 := by omega
      simp [hk0, hk1, h1]; module
  · by_cases hkm : k = m
    · subst hkm; simp [hm0, hbar]
    · by_cases hkm1 : k = m + 1
      · subst hkm1; simp [hm0, hbar]
      · simp [hm0, hkm, hkm1]

private noncomputable def cyclicShiftPrefix (hn : 2 ≤ n) : ℕ → Isometry L L
  | 0 => 1
  | m + 1 => cyclicShiftPrefix hn m * S.compReflection hn m

private theorem cyclicShiftPrefix_sumBar (hn : 2 ≤ n) :
    ∀ m, 1 ≤ m → m < n → ∀ k, 1 ≤ k → k < n →
      (S.cyclicShiftPrefix hn m).carrierEquiv (S.sumBar k) =
        if k < m then S.sumBar (k + 1) - S.sumBar 1
        else if k = m then -S.sumBar 1
        else S.sumBar k - S.sumBar 1 := by
  intro m hm_lo hm_hi
  induction m with
  | zero => omega
  | succ m ih =>
    intro k hk_lo hk_hi
    rw [cyclicShiftPrefix, Isometry.mul_def, Isometry.carrierEquiv_trans, LinearEquiv.trans_apply,
      S.compReflection_sumBar hn hm_hi hk_lo hk_hi]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [cyclicShiftPrefix, Isometry.one_def, Isometry.carrierEquiv_refl,
        LinearEquiv.refl_apply, ↓reduceIte]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have hlt : ¬ k < 1 := by omega
        simp [hk1, hlt]
    · have ih' := ih (by omega) (by omega)
      rw [ite_eq_right hm0]
      by_cases hkm : k = m
      · subst hkm
        rw [ite_eq_left rfl, ih' (k + 1) (by omega) hm_hi,
          ite_eq_right (by omega : ¬ (k + 1 < k)), ite_eq_right (by omega : ¬ (k + 1 = k)),
          ite_eq_left (by omega : k < k + 1)]
      · by_cases hkm1 : k = m + 1
        · subst hkm1
          rw [ite_eq_right hkm, ite_eq_left rfl, ih' m (by omega) (by omega),
            ite_eq_right (by omega : ¬ (m < m)), ite_eq_left rfl,
            ite_eq_right (by omega : ¬ (m + 1 < m + 1)), ite_eq_left rfl]
        · rw [ite_eq_right hkm, ite_eq_right hkm1, ih' k hk_lo hk_hi]
          by_cases hlt : k < m
          · rw [ite_eq_left hlt, ite_eq_left (by omega : k < m + 1)]
          · rw [ite_eq_right hlt, ite_eq_right hkm, ite_eq_right (by omega : ¬ (k < m + 1)),
              ite_eq_right hkm1]

private theorem cyclicShiftPrefix_fix (hn : 2 ≤ n) (m : ℕ) :
    (S.cyclicShiftPrefix hn m).carrierEquiv C.nullClass = C.nullClass ∧
    (S.cyclicShiftPrefix hn m).carrierEquiv S.e = S.e ∧
    (∀ κ ∈ C.cycleOrthogonal, (S.cyclicShiftPrefix hn m).carrierEquiv κ = κ) ∧
    (∀ x, (S.cyclicShiftPrefix hn m).carrierEquiv x - x ∈
      S.spanInfOrthogonal.map S.orthogonal.subtype) := by
  induction m with
  | zero => simp [cyclicShiftPrefix, Isometry.one_def]
  | succ m ih =>
    rcases ih with ⟨hδ, he, hK, hM⟩
    refine ⟨by simp [cyclicShiftPrefix, Isometry.mul_def, hδ],
      by simp [cyclicShiftPrefix, Isometry.mul_def, he],
      fun κ hκ ↦ by simp [cyclicShiftPrefix, Isometry.mul_def,
        S.compReflection_carrierEquiv_of_mem_cycleOrthogonal hn m hκ, hK κ hκ],
      fun x ↦ ?_⟩
    rw [cyclicShiftPrefix, Isometry.mul_def, Isometry.carrierEquiv_trans, LinearEquiv.trans_apply]
    set y := (S.compReflection hn m).carrierEquiv x
    rw [show (S.cyclicShiftPrefix hn m).carrierEquiv y - x =
      ((S.cyclicShiftPrefix hn m).carrierEquiv y - y) + (y - x) by abel]
    exact add_mem (hM y) (S.compReflection_sub_mem_map_spanInfOrthogonal hn m x)

/-- The cyclic shift isometry `σ` attached to a splitting `S`, sending `Dbar_i` to `Dbar_{i+1}` and
fixing `e`, `δ`, and `K = M^⊥`. -/
noncomputable def cyclicShift : Isometry L L :=
  if hn : 2 ≤ n then S.cyclicShiftPrefix hn (n - 1) else 1

/-- The cyclic shift fixes the null class `δ`. -/
@[simp]
theorem cyclicShift_carrierEquiv_nullClass :
    S.cyclicShift.carrierEquiv C.nullClass = C.nullClass := by
  by_cases hn : 2 ≤ n <;> simp [cyclicShift, hn, Isometry.one_def, (S.cyclicShiftPrefix_fix _ _).1]

/-- The cyclic shift fixes the splitting vector `e`. -/
@[simp]
theorem cyclicShift_carrierEquiv_e :
    S.cyclicShift.carrierEquiv S.e = S.e := by
  by_cases hn : 2 ≤ n <;> simp [cyclicShift, hn, Isometry.one_def, (S.cyclicShiftPrefix_fix _ _).2.1]

/-- The cyclic shift fixes `K = M^⊥` pointwise. -/
theorem cyclicShift_carrierEquiv_of_mem_cycleOrthogonal {κ : L} (hκ : κ ∈ C.cycleOrthogonal) :
    S.cyclicShift.carrierEquiv κ = κ := by
  by_cases hn : 2 ≤ n <;>
    simp [cyclicShift, hn, Isometry.one_def, (S.cyclicShiftPrefix_fix _ _).2.2.1 κ hκ]

/-- The cyclic shift moves every lattice vector by an element of `M₀ = M ∩ E_e`. -/
theorem cyclicShift_sub_mem_map_spanInfOrthogonal (x : L) :
    S.cyclicShift.carrierEquiv x - x ∈ S.spanInfOrthogonal.map S.orthogonal.subtype := by
  by_cases hn : 2 ≤ n <;>
    simp [cyclicShift, hn, Isometry.one_def, (S.cyclicShiftPrefix_fix _ _).2.2.2 x]

private theorem cyclicShift_sumBar (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n) :
    S.cyclicShift.carrierEquiv (S.sumBar k) = S.sumBar (k + 1) - S.sumBar 1 := by
  have hcs : S.cyclicShift = S.cyclicShiftPrefix hn (n - 1) := by simp [cyclicShift, hn]
  rw [hcs]
  by_cases hk0 : k = 0
  · subst hk0; simp [sumBar]
  · by_cases hkn : k = n
    · subst hkn
      rw [S.sumBar_n, map_zero, sumBar, Finset.sum_range_succ, ← sumBar, S.sumBar_n, zero_add]
      simp [sumBar]
    · rw [S.cyclicShiftPrefix_sumBar hn (n - 1) (by omega) (by omega) k (by omega) (by omega)]
      by_cases hlast : k = n - 1
      · subst hlast
        rw [ite_eq_right (by omega : ¬ (n - 1 < n - 1)), ite_eq_left rfl,
          show n - 1 + 1 = n by omega, S.sumBar_n, zero_sub]
      · rw [ite_eq_left (by omega : k < n - 1)]

/-- The cyclic shift sends each projected component `Dbar_i` to `Dbar_{i+1}`. -/
@[simp]
theorem cyclicShift_carrierEquiv_projOrthogonal_comp (i : ZMod n) :
    S.cyclicShift.carrierEquiv (S.projOrthogonal (C.comp i) : L) =
      (S.projOrthogonal (C.comp (i + 1)) : L) := by
  by_cases hn1 : n = 1
  · subst hn1; simp [cyclicShift, Isometry.one_def, Subsingleton.elim (i + 1) i]
  have hn : 2 ≤ n := by have := NeZero.pos n; omega
  have hbar (k : ℕ) : (S.projOrthogonal (C.comp k) : L) = S.sumBar (k + 1) - S.sumBar k := by
    simp [sumBar, Finset.sum_range_succ]
  rw [← ZMod.natCast_zmod_val i, hbar i.val, map_sub,
    S.cyclicShift_sumBar hn (by have := i.val_lt; omega),
    S.cyclicShift_sumBar hn (by have := i.val_lt; omega),
    sub_sub_sub_cancel_right, ← hbar (i.val + 1), Nat.cast_add_one]

/-- Action of `S.cyclicShift` on the cycle components `D_i`. -/
theorem cyclicShift_carrierEquiv_comp (i : ZMod n) :
    S.cyclicShift.carrierEquiv (C.comp i) =
      C.comp (i + 1) + (S.compCoeff i - S.compCoeff (i + 1)) • C.nullClass := by
  conv_lhs => rw [S.comp_eq_projOrthogonal_add i]
  rw [map_add, map_zsmul, S.cyclicShift_carrierEquiv_projOrthogonal_comp,
    S.cyclicShift_carrierEquiv_nullClass]
  conv_rhs => arg 1; rw [S.comp_eq_projOrthogonal_add (i + 1)]
  rw [sub_smul]; abel

private theorem cyclicShift_pow_projOrthogonal (m : ℕ) (i : ZMod n) :
    (S.cyclicShift ^ m).carrierEquiv (S.projOrthogonal (C.comp i) : L) =
      (S.projOrthogonal (C.comp (i + m)) : L) := by
  induction m with
  | zero => simp [Isometry.one_def]
  | succ m ih =>
    rw [pow_succ', Isometry.mul_def, Isometry.carrierEquiv_trans, LinearEquiv.trans_apply, ih,
      S.cyclicShift_carrierEquiv_projOrthogonal_comp, Nat.cast_succ, add_assoc]

private theorem cyclicShift_pow_sub_mem (m : ℕ) (x : L) :
    (S.cyclicShift ^ m).carrierEquiv x - x ∈ S.spanInfOrthogonal.map S.orthogonal.subtype := by
  induction m generalizing x with
  | zero => simp [Isometry.one_def]
  | succ m ih =>
    rw [pow_succ, Isometry.mul_def, Isometry.carrierEquiv_trans, LinearEquiv.trans_apply]
    set y := S.cyclicShift.carrierEquiv x
    rw [show (S.cyclicShift ^ m).carrierEquiv y - x =
      ((S.cyclicShift ^ m).carrierEquiv y - y) + (y - x) by abel]
    exact add_mem (ih y) (S.cyclicShift_sub_mem_map_spanInfOrthogonal x)

/-- The cyclic shift isometry has order dividing `n`: `S.cyclicShift ^ n = 1`. -/
@[simp]
theorem cyclicShift_pow_n : S.cyclicShift ^ n = 1 := by
  apply Isometry.carrierEquiv_injective
  ext x
  rw [Isometry.one_def, Isometry.carrierEquiv_refl, LinearEquiv.refl_apply]
  set u : L := (S.cyclicShift ^ n).carrierEquiv x - x
  have hu_mem : u ∈ S.spanInfOrthogonal.map S.orthogonal.subtype := S.cyclicShift_pow_sub_mem n x
  have hu_orth (i : ZMod n) : L.integralForm (S.projOrthogonal (C.comp i) : L) u = 0 := by
    have hfix : (S.cyclicShift ^ n).carrierEquiv (S.projOrthogonal (C.comp i) : L) =
        (S.projOrthogonal (C.comp i) : L) := by
      rw [S.cyclicShift_pow_projOrthogonal, ZMod.natCast_self, add_zero]
    have hmap := (S.cyclicShift ^ n).carrierEquiv_map_integralForm
      (S.projOrthogonal (C.comp i) : L) x
    rw [hfix] at hmap
    simp [u, map_sub, hmap]
  have huu : L.integralForm u u = 0 := by
    obtain ⟨y, hy, hyu⟩ := Submodule.mem_map.mp hu_mem
    have hy' : (S.projOrthogonal (y : L) : L) = u := by
      rw [S.projOrthogonal_of_mem_orthogonal y]; exact hyu
    have hmem : (y : L) ∈ Submodule.span ℤ (Set.range C.comp) := by
      rw [← C.spanSubmodule_def]; exact (S.mem_spanInfOrthogonal_iff.mp hy)
    have h := Submodule.span_induction (p := fun z _ ↦ L.integralForm (S.projOrthogonal z : L) u = 0)
      (fun z hz ↦ by obtain ⟨i, rfl⟩ := hz; exact hu_orth i) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [map_add, ha, hb])
      (fun _ _ _ ha ↦ by simp [ha]) hmem
    rwa [hy'] at h
  have hzero : u = 0 := by
    by_contra hne
    let y : S.spanInfOrthogonal.map S.orthogonal.subtype := ⟨u, hu_mem⟩
    let q : C.cycleQuotientLattice :=
      S.spanInfOrthogonalIsometry.symm.carrierEquiv (L.restrictCarrierEquiv _ y)
    have hq_ne : q.val ≠ 0 := fun hq0 ↦ hne <| by
      have hq' : q = 0 := Subtype.ext hq0
      have h0 : L.restrictCarrierEquiv _ y = 0 := by
        rw [← (S.spanInfOrthogonalIsometry.carrierEquiv).apply_symm_apply
          (L.restrictCarrierEquiv _ y), ← Isometry.carrierEquiv_symm]
        exact (congrArg S.spanInfOrthogonalIsometry.carrierEquiv hq').trans (map_zero _)
      exact congrArg Subtype.val ((L.restrictCarrierEquiv _).map_eq_zero_iff.mp h0)
    have hlt := C.cycleQuotientLattice.isNegDef_iff.mp C.isNegDef_cycleQuotientLattice q.val hq_ne
    have hpair : C.cycleQuotientLattice.integralForm q q = 0 :=
      (S.spanInfOrthogonalIsometry.symm.carrierEquiv_map_integralForm
        (L.restrictCarrierEquiv _ y) (L.restrictCarrierEquiv _ y)).trans
        ((integralForm_restrictCarrierEquiv _ _ y y).trans huu)
    rw [← C.cycleQuotientLattice.integralForm_cast, hpair, Int.cast_zero] at hlt
    exact lt_irrefl _ hlt
  exact congrArg Subtype.val (sub_eq_zero.mp hzero)

/-- The cyclic shift action `Multiplicative (ZMod n) →* Isometry L L`. -/
noncomputable def cyclicShiftHom : Multiplicative (ZMod n) →* Isometry L L where
  toFun k := S.cyclicShift ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, ZMod.val_add]
    rw [← pow_add, ← pow_mod_orderOf,
      Nat.mod_mod_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr S.cyclicShift_pow_n), pow_mod_orderOf]

/-- The generator `1` acts by `S.cyclicShift`. -/
@[simp]
theorem cyclicShiftHom_ofAdd_one : S.cyclicShiftHom (.ofAdd 1) = S.cyclicShift := by
  by_cases hn1 : n = 1
  · subst hn1; simp [cyclicShiftHom, show S.cyclicShift = 1 by simpa using S.cyclicShift_pow_n]
  have : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
  simp [cyclicShiftHom, ZMod.val_one]

/-- Every cyclic shift fixes `δ`. -/
@[simp]
theorem cyclicShiftHom_carrierEquiv_nullClass (k : ZMod n) :
    (S.cyclicShiftHom (.ofAdd k)).carrierEquiv C.nullClass = C.nullClass := by
  simp only [cyclicShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  induction k.val with
  | zero => simp [Isometry.one_def]
  | succ m ih => simp [pow_succ', Isometry.mul_def, ih]

/-- Every cyclic shift fixes `e`. -/
@[simp]
theorem cyclicShiftHom_carrierEquiv_e (k : ZMod n) :
    (S.cyclicShiftHom (.ofAdd k)).carrierEquiv S.e = S.e := by
  simp only [cyclicShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  induction k.val with
  | zero => simp [Isometry.one_def]
  | succ m ih => simp [pow_succ', Isometry.mul_def, ih]

/-- Every cyclic shift fixes `K = M^⊥` pointwise. -/
theorem cyclicShiftHom_carrierEquiv_of_mem_cycleOrthogonal (k : ZMod n)
    {κ : L} (hκ : κ ∈ C.cycleOrthogonal) :
    (S.cyclicShiftHom (.ofAdd k)).carrierEquiv κ = κ := by
  simp only [cyclicShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  induction k.val with
  | zero => simp [Isometry.one_def]
  | succ m ih =>
    simp [pow_succ', Isometry.mul_def, S.cyclicShift_carrierEquiv_of_mem_cycleOrthogonal hκ, ih]

/-- The cyclic shift by `k` sends `Dbar_i` to `Dbar_{i+k}`. -/
@[simp]
theorem cyclicShiftHom_carrierEquiv_projOrthogonal_comp (k i : ZMod n) :
    (S.cyclicShiftHom (.ofAdd k)).carrierEquiv (S.projOrthogonal (C.comp i) : L) =
      (S.projOrthogonal (C.comp (i + k)) : L) := by
  simp only [cyclicShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    S.cyclicShift_pow_projOrthogonal, ZMod.natCast_zmod_val]

/-- The cyclic shift by `k` sends `D_i` to `D_{i+k} + (d_i - d_{i+k}) δ`. -/
theorem cyclicShiftHom_carrierEquiv_comp (k i : ZMod n) :
    (S.cyclicShiftHom (.ofAdd k)).carrierEquiv (C.comp i) =
      C.comp (i + k) + (S.compCoeff i - S.compCoeff (i + k)) • C.nullClass := by
  conv_lhs => rw [S.comp_eq_projOrthogonal_add i]
  rw [map_add, map_zsmul, S.cyclicShiftHom_carrierEquiv_projOrthogonal_comp,
    S.cyclicShiftHom_carrierEquiv_nullClass]
  conv_rhs => rw [S.comp_eq_projOrthogonal_add (i + k)]
  rw [sub_smul]; abel

/-! ## Composition with Eichler transvections -/

/-- Composing `S.cyclicShiftHom (.ofAdd k)` with an Eichler transvection `E_{δ, w}` sends `D_i`
to `D_{i+k}` for every `i` if and only if `Dbar_j · w = d_{j-k} - d_j` for every `j`. -/
theorem eichlerTransvection_mul_cyclicShiftHom_comp_iff
    (w : L.evenOrthogonal C.nullClass) (k : ZMod n) :
    (∀ i : ZMod n,
      (eichlerTransvection C.integralNorm_nullClass w *
        S.cyclicShiftHom (.ofAdd k)).carrierEquiv (C.comp i) = C.comp (i + k)) ↔
    ∀ j : ZMod n,
      L.integralForm (S.projOrthogonal (C.comp j) : L) w =
        S.compCoeff (j - k) - S.compCoeff j := by
  have hact (i : ZMod n) :
      (eichlerTransvection C.integralNorm_nullClass w *
          S.cyclicShiftHom (.ofAdd k)).carrierEquiv (C.comp i) =
        C.comp (i + k) + (S.compCoeff i - S.compCoeff (i + k) -
          L.integralForm (S.projOrthogonal (C.comp (i + k)) : L) w) • C.nullClass := by
    rw [Isometry.mul_def, Isometry.carrierEquiv_trans, LinearEquiv.trans_apply,
      S.cyclicShiftHom_carrierEquiv_comp, map_add, map_zsmul,
      eichlerTransvection_carrierEquiv_self,
      eichlerTransvection_carrierEquiv_of_mem_orthogonal _ _
        (C.nullOrthogonal_def ▸ C.comp_mem_nullOrthogonal (i + k))]
    have hpair : L.integralForm (C.comp (i + k)) w =
        L.integralForm (S.projOrthogonal (C.comp (i + k)) : L) w := by
      conv_lhs => rw [S.comp_eq_projOrthogonal_add (i + k)]
      simp [(mem_evenOrthogonal_iff.mp w.property).1]
    rw [hpair]; module
  constructor
  · intro h j
    have hj := h (j - k)
    rw [hact (j - k), sub_add_cancel] at hj
    have hsmul : (S.compCoeff (j - k) - S.compCoeff j -
        L.integralForm (S.projOrthogonal (C.comp j) : L) w) • C.nullClass = 0 := by
      simpa using sub_eq_zero.mpr hj
    exact (sub_eq_zero.mp (C.isPrimitive_nullClass.zsmul_left_injective (by simpa using hsmul))).symm
  · intro h i
    rw [hact i, h (i + k), add_sub_cancel_right, sub_self, zero_smul, add_zero]

end TauCeti.IntegralLattice.SquareZeroCycle.Splitting

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Surjective
public import TauCeti.RingTheory.StableRange.Relative
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Opposite

/-!
# Relative stability, normality of `Eₙ(R, I)`, and Bass–Milnor–Serre commutator theorems

Over a possibly noncommutative ring `R` of Bass stable range at most `s`
(`TauCeti.HasStableRangeLE R s`) and a two-sided ideal `I` of `R`, this file establishes the
relative stability theorems of Bass, Milnor and Serre (`§7` of *Solution of the congruence
subgroup problem for `SLₙ` (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*):

* **Relative unimodular transitivity (`s + 1 ≤ |m|`, BMS Lemma 7.3).** The relative elementary
  subgroup `Eₘ(R, I)` acts transitively on unimodular rows (`HasStableRangeLE.exists_vecMul_...`)
  and unimodular columns (`HasStableRangeLE.exists_relativeElementarySubgroup_mulVec_eq_single`)
  congruent to a standard basis vector `e_{i₀}` modulo `I`. Over a commutative ring `A` this
  specializes to transitivity of `Eₘ(A, I)` on `I.relUnimodular i₀` (`Um(A, I)`).
* **Relative surjective stability (`s ≤ |n|`, BMS Theorem 7.4(a)).** Every matrix in the
  congruence subgroup `GL_{n ⊕ k}(R, I)` factors as `fromBlocks h 0 0 1 * e` with
  `h ∈ GLₙ(R, I)` and `e ∈ E_{n ⊕ k}(R, I)`.
* **Normality of `Eₙ(R, I)` (`s + 1 ≤ |n|`, BMS Theorem 7.4(b)).** The relative elementary
  subgroup `Eₙ(R, I)` is normal in `GL n R`.
* **Relative commutator theorems (BMS Theorem 7.5).** Whenever `s + 1 ≤ |n|`,
  `⁅GEₙ(R), GLₙ(R, I)⁆ ≤ Eₙ(R, I)` and `⁅Eₙ(R), GLₙ(R, I)⁆ ≤ Eₙ(R, I)`, with equality when in
  addition `3 ≤ |n|`. Whenever `max 3 (2 * s) ≤ |n|`,
  `⁅⊤, GLₙ(R, I)⁆ = Eₙ(R, I)` (and over a commutative ring, `⁅SLₙ(A), SLₙ(A, I)⁆ = Eₙ(A, I)`).

## Main results

* `TauCeti.HasStableRangeLE.exists_vecMul_relativeElementarySubgroup_eq_single`: transitive action
  of `Eₘ(R, I)` on relative unimodular rows for `s + 1 ≤ Fintype.card m`.
* `TauCeti.HasStableRangeLE.exists_relativeElementarySubgroup_mulVec_eq_single`: column version for
  `s + 1 ≤ Fintype.card m`.
* `TauCeti.HasStableRangeLE.exists_mem_relativeElementarySubgroup_mulVec_single`,
  `TauCeti.HasStableRangeLE.exists_mem_relativeElementarySubgroup_mulVec_eq`: `Eₘ(A, I)` acts
  transitively on `Um(A, I)` for `s + 1 ≤ Fintype.card m`.
* `TauCeti.relative_surjective_stability`: relative surjective stability for `GL_{n ⊕ k}(R, I)`
  when `s ≤ Fintype.card n`.
* `TauCeti.relativeElementarySubgroup_normal_of_hasStableRangeLE`: normality of `Eₙ(R, I)` in
  `GL n R` for `s + 1 ≤ Fintype.card n`.
* `TauCeti.commutator_elementarySubgroup_ker_le_of_hasStableRangeLE`,
  `TauCeti.commutator_generalElementarySubgroup_ker_le_of_hasStableRangeLE`,
  `TauCeti.commutator_elementarySubgroup_ker_of_hasStableRangeLE`,
  `TauCeti.commutator_generalElementarySubgroup_ker_of_hasStableRangeLE`:
  `⁅Eₙ(R), GLₙ(R, I)⁆ = ⁅GEₙ(R), GLₙ(R, I)⁆ = Eₙ(R, I)` for `s + 1 ≤ |n|` and `3 ≤ |n|`.
* `TauCeti.commutator_ker_quotientMk_of_hasStableRangeLE`: `⁅⊤, GLₙ(R, I)⁆ = Eₙ(R, I)` for
  `2 * s ≤ Fintype.card n` and `3 ≤ Fintype.card n`.
* `TauCeti.commutator_ker_map_quotientMk`,
  `TauCeti.commutator_range_toGL_ker_specialLinearGroup_map_quotientMk`: commutative-ring
  compatibility statements using `GeneralLinearGroup.map` and `SpecialLinearGroup.map`.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), §7, Lemma 7.3 and
  Theorems 7.4–7.5.
-/

public section

noncomputable section

open Matrix

open scoped commutatorElement

namespace TauCeti

/-! ## Relative unimodular orbits (`Eₘ(R, I)`-transitivity, BMS Lemma 7.3) -/

/-- Row reduction on `ι ⊕ Unit` in `E(R, I)`: a unimodular row `(a', d)` congruent modulo `I` to
`Pi.single (Sum.inl i₀) 1` is mapped to `Pi.single (Sum.inl i₀) 1` by an element of `E(R, I)`
whenever `s ≤ Fintype.card ι`. -/
private theorem exists_relativeElementarySubgroup_vecMul_eq_single_sum {R ι : Type*} [Ring R]
    [Fintype ι] [DecidableEq ι] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hι : s ≤ Fintype.card ι) {a' : ι → R} {d : R} (i₀ : ι)
    (ha' : ∀ j, j ≠ i₀ → a' j ∈ I) (ha'0 : a' i₀ - 1 ∈ I) (hd : d ∈ I)
    (ha : Module.IsUnimodular R (Sum.elim a' (fun _ : Unit ↦ d))) :
    ∃ e ∈ relativeElementarySubgroup (ι ⊕ Unit) R I,
      Sum.elim a' (fun _ : Unit ↦ d) ᵥ* (e : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) =
        Pi.single (Sum.inl i₀) 1 := by
  obtain ⟨c, hcI, hc⟩ := hR.exists_isUnimodular_add_mul_mem_sum hι hd ha
  obtain ⟨b, hb⟩ := TauCeti.Module.isUnimodular_pi_iff.mp hc
  let u : ι → R := fun j ↦ a' j + d * c j
  have hu_ne : ∀ j, j ≠ i₀ → u j ∈ I := fun j hj ↦
    I.add_mem (ha' j hj) (I.mul_mem_right _ hd)
  have hu0 : u i₀ - 1 ∈ I := by
    simpa [u, add_sub_right_comm] using I.add_mem ha'0 (I.mul_mem_right _ hd)
  have h1ud : 1 - u i₀ - d ∈ I :=
    I.sub_mem (by simpa [neg_sub] using I.neg_mem hu0) hd
  let e₁ : GL (ι ⊕ Unit) R := lowerBlockGL (Matrix.of fun _ j ↦ c j)
  let e₂ : GL (ι ⊕ Unit) R := upperBlockGL (Matrix.of fun i _ ↦ b i * (1 - u i₀ - d))
  let e₃ : GL (ι ⊕ Unit) R := transvectionUnit (by simp : (Sum.inr () : ι ⊕ Unit) ≠ Sum.inl i₀) 1
  let row : ι ⊕ Unit → R := Sum.elim (Function.update u i₀ 1) (fun _ : Unit ↦ 1 - u i₀)
  let φ₀ := Equiv.subtypeNeSumPUnit.{0} (Sum.inl i₀ : ι ⊕ Unit)
  let e₄ : GL (ι ⊕ Unit) R :=
    φ₀.reindexGL R (lowerBlockGL (Matrix.of fun (_ : Unit) x ↦ -row x.val))
  have he₄ : e₄ ∈ relativeElementarySubgroup (ι ⊕ Unit) R I := by
    rw [Equiv.reindexGL_mem_relativeElementarySubgroup_iff]
    refine lowerBlockGL_mem_relativeElementarySubgroup fun _ x ↦ I.neg_mem ?_
    rcases hx : x.val with j | ⟨⟩
    · have hne : j ≠ i₀ := fun h ↦ x.property (by rw [hx, h])
      dsimp only [row]
      rw [Sum.elim_inl, Function.update_of_ne hne]
      exact hu_ne j hne
    · dsimp only [row]
      rw [Sum.elim_inr, ← neg_sub]
      exact I.neg_mem hu0
  refine ⟨e₁ * e₂ * (e₃ * e₄ * e₃⁻¹), mul_mem
    (mul_mem (lowerBlockGL_mem_relativeElementarySubgroup fun _ j ↦ hcI j)
      (upperBlockGL_mem_relativeElementarySubgroup fun i _ ↦ I.mul_mem_left _ h1ud))
    (conj_mem_relativeElementarySubgroup (transvectionUnit_mem_elementarySubgroup _ _) he₄), ?_⟩
  have hv₁ : Sum.elim a' (fun _ : Unit ↦ d) ᵥ* (e₁ : Matrix _ _ R) =
      Sum.elim u (fun _ : Unit ↦ d) := by
    ext (j | ⟨⟩) <;> simp [e₁, u, vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hv₂ : Sum.elim u (fun _ : Unit ↦ d) ᵥ* (e₂ : Matrix _ _ R) =
      Sum.elim u (fun _ : Unit ↦ 1 - u i₀) := by
    ext (j | ⟨⟩)
    · simp [e₂, vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · simp only [e₂, coe_upperBlockGL, vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one]
      have hsum : (∑ i : ι, u i * (b i * (1 - u i₀ - d))) = (u ⬝ᵥ b) * (1 - u i₀ - d) := by
        simp only [dotProduct, Finset.sum_mul, mul_assoc]
      have hub : u ⬝ᵥ b = 1 := hb
      rw [hsum, hub, one_mul]
      abel
  have hv₃ : Sum.elim u (fun _ : Unit ↦ 1 - u i₀) ᵥ*
      (e₃ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) = row := by
    rw [show (e₃ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) =
      1 + single (Sum.inr ()) (Sum.inl i₀) 1 from coe_transvectionUnit_eq_one_add_single _ _,
      vecMul_add, vecMul_one]
    have hsingle : ∀ k : ι ⊕ Unit, (Sum.elim u (fun _ : Unit ↦ 1 - u i₀) ᵥ*
        single (Sum.inr ()) (Sum.inl i₀) (1 : R)) k =
        if Sum.inl i₀ = k then 1 - u i₀ else 0 := fun k ↦ by
      rw [vecMul, dotProduct, Fintype.sum_sum_type]
      simp [single_apply, eq_comm]
    ext (j | ⟨⟩) <;> dsimp only [row] <;> simp only [Pi.add_apply, hsingle]
    · by_cases hj : j = i₀
      · subst hj
        simp [add_sub_cancel]
      · have hij : (Sum.inl i₀ : ι ⊕ Unit) ≠ Sum.inl j := fun h ↦ hj (Sum.inl.inj h).symm
        simp [hj, hij]
    · simp
  have hv₄ : row ᵥ* (e₄ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) = Pi.single (Sum.inl i₀) 1 := by
    ext k; obtain ⟨p, rfl⟩ := φ₀.surjective k
    have hrow0 : row (Sum.inl i₀) = 1 := by
      simp only [row, Sum.elim_inl, Function.update_self]
    simp only [e₄, Equiv.coe_reindexGL, submatrix_apply, vecMul, dotProduct]
    rw [← φ₀.sum_comp]
    simp only [φ₀.symm_apply_apply]
    rcases p with x | ⟨⟩
    · simp [φ₀, Fintype.sum_sum_type, Matrix.one_apply, hrow0, x.property]
    · simp [φ₀, Fintype.sum_sum_type, hrow0]
  have hv₅ : Pi.single (Sum.inl i₀) (1 : R) ᵥ*
      ((e₃⁻¹ : GL (ι ⊕ Unit) R) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) =
      Pi.single (Sum.inl i₀) 1 := by
    have he₃inv : (e₃⁻¹ : GL (ι ⊕ Unit) R) =
        transvectionUnit (by simp : (Sum.inr () : ι ⊕ Unit) ≠ Sum.inl i₀) (-1) :=
      transvectionUnit_inv _ _
    rw [he₃inv]
    ext (j | ⟨⟩)
    · by_cases hj : j = i₀ <;>
        simp [vecMul, dotProduct, coe_transvectionUnit_eq_one_add_single, Fintype.sum_sum_type,
          Matrix.one_apply, hj]
    · simp [vecMul, dotProduct, coe_transvectionUnit_eq_one_add_single, Matrix.one_apply]
  simp only [Units.val_mul, ← vecMul_vecMul, hv₁, hv₂, hv₃, hv₄, hv₅]

/-- **BMS Lemma 7.3 (row version):** over a ring `R` of Bass stable range at most `s` and a
two-sided ideal `I`, if `s + 1 ≤ Fintype.card m`, then `Eₘ(R, I)` acts transitively on unimodular
rows congruent modulo `I` to `Pi.single i₀ 1`. -/
theorem HasStableRangeLE.exists_vecMul_relativeElementarySubgroup_eq_single {R m : Type*} [Ring R]
    [Fintype m] [DecidableEq m] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hm : s + 1 ≤ Fintype.card m) {a : m → R}
    (ha : Module.IsUnimodular R a) (i₀ : m)
    (haI : ∀ i, a i - (Pi.single i₀ 1 : m → R) i ∈ I) :
    ∃ e ∈ relativeElementarySubgroup m R I, a ᵥ* (e : Matrix m m R) = Pi.single i₀ 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : Subsingleton R := hasStableRangeLE_zero_iff.mp hR
    refine ⟨1, one_mem _, Subsingleton.elim _ _⟩
  · have h2 : 2 ≤ Fintype.card m := by omega
    have : Nontrivial m := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := exists_ne i₀
    let φ := Equiv.subtypeNeSumPUnit.{0} j₀
    have hcard : s ≤ Fintype.card {i : m // i ≠ j₀} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    let a' : {i : m // i ≠ j₀} → R := fun i ↦ a i.val
    let i₀' : {i : m // i ≠ j₀} := ⟨i₀, hj₀.symm⟩
    have ha_sum : Module.IsUnimodular R (Sum.elim a' (fun _ : Unit ↦ a j₀)) := by
      have hcomp : Sum.elim a' (fun _ : Unit ↦ a j₀) =
          LinearEquiv.funCongrLeft R R φ a := by
        ext (i | ⟨⟩) <;> rfl
      rw [hcomp, LinearEquiv.isUnimodular_apply_iff]
      exact ha
    have ha' : ∀ j, j ≠ i₀' → a' j ∈ I := fun j hj ↦ by
      have hne : j.val ≠ i₀ := fun h ↦ hj (Subtype.ext h)
      simpa [a', hne] using haI j.val
    have ha'0 : a' i₀' - 1 ∈ I := by simpa [a', i₀'] using haI i₀
    have hd : a j₀ ∈ I := by simpa [hj₀] using haI j₀
    obtain ⟨e₀, he₀, he₀_mul⟩ := exists_relativeElementarySubgroup_vecMul_eq_single_sum
      hR hcard i₀' ha' ha'0 hd ha_sum
    refine ⟨φ.reindexGL R e₀, (φ.reindexGL_mem_relativeElementarySubgroup_iff).mpr he₀, ?_⟩
    ext k; obtain ⟨x, rfl⟩ := φ.surjective k
    have hmul : (a ᵥ* (φ.reindexGL R e₀ : Matrix m m R)) (φ x) =
        (Sum.elim a' (fun _ : Unit ↦ a j₀) ᵥ* (e₀ : Matrix _ _ R)) x := by
      simp only [Equiv.coe_reindexGL, submatrix_apply, vecMul, dotProduct]
      rw [← φ.sum_comp]
      simp only [φ.symm_apply_apply]
      exact Fintype.sum_congr _ _ fun y ↦ by rcases y with i | ⟨⟩ <;> simp [φ, a']
    rw [hmul, he₀_mul]
    rcases x with i | ⟨⟩
    · by_cases hi : i = i₀'
      · subst hi; simp [φ, i₀']
      · have hne : i.val ≠ i₀ := fun h ↦ hi (Subtype.ext h)
        simp [φ, hi, hne]
    · simp [φ, hj₀]

/-- Transposing into the opposite ring sends `transvectionUnit hij a` to
`transvectionUnit hij.symm (op a)`. -/
private theorem unop_transposeOpEquiv_transvectionUnit {R m : Type*} [Ring R] [Fintype m]
    [DecidableEq m] {i j : m} (hij : i ≠ j) (a : R) :
    (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)
      (transvectionUnit hij a)).unop = transvectionUnit hij.symm (MulOpposite.op a) := by
  apply Units.ext
  ext p q
  simp only [GeneralLinearGroup.coe_unop_transposeOpEquiv, Matrix.map_apply,
    Matrix.transpose_apply, coe_transvectionUnit_eq_one_add_single]
  by_cases hpq : p = q <;> by_cases hq : q = i <;> by_cases hp : p = j <;>
    simp_all [eq_comm]

/-- Inverse of `transposeOpEquiv` on `op (transvectionUnit hij a)`. -/
private theorem transposeOpEquiv_symm_op_transvectionUnit {R m : Type*} [Ring R] [Fintype m]
    [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rᵐᵒᵖ) :
    (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm
      (MulOpposite.op (transvectionUnit hij a)) = transvectionUnit hij.symm a.unop := by
  apply (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).injective
  rw [MulEquiv.apply_symm_apply]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_op, unop_transposeOpEquiv_transvectionUnit hij.symm a.unop,
    MulOpposite.op_unop]

/-- Transposing out of the opposite ring preserves membership in `elementarySubgroup`. -/
private theorem transposeOpEquiv_symm_op_mem_elementarySubgroup {R m : Type*} [Ring R] [Fintype m]
    [DecidableEq m] {e : GL m Rᵐᵒᵖ} (he : e ∈ elementarySubgroup m Rᵐᵒᵖ) :
    (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm (MulOpposite.op e) ∈
      elementarySubgroup m R := by
  let H : Subgroup (GL m Rᵐᵒᵖ) :=
    { carrier := {x : GL m Rᵐᵒᵖ |
        (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm (MulOpposite.op x) ∈
          elementarySubgroup m R}
      one_mem' := by
        change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm (MulOpposite.op 1) ∈
          elementarySubgroup m R
        rw [MulOpposite.op_one, map_one]
        exact one_mem _
      mul_mem' := fun {x y} hx hy ↦ by
        change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm
          (MulOpposite.op (x * y)) ∈ elementarySubgroup m R
        rw [MulOpposite.op_mul, map_mul]
        exact mul_mem hy hx
      inv_mem' := fun {x} hx ↦ by
        change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm
          (MulOpposite.op x⁻¹) ∈ elementarySubgroup m R
        rw [MulOpposite.op_inv, map_inv]
        exact inv_mem hx }
  have hle : elementarySubgroup m Rᵐᵒᵖ ≤ H := elementarySubgroup_le_iff.2 fun i j hij a ↦ by
    change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm
      (MulOpposite.op (transvectionUnit hij a)) ∈ elementarySubgroup m R
    rw [transposeOpEquiv_symm_op_transvectionUnit]
    exact transvectionUnit_mem_elementarySubgroup _ _
  exact hle he

/-- Transposing out of `Eₘ(Rᵐᵒᵖ, I.toTwoSided.op.asIdeal)` lands in `Eₘ(R, I)`. -/
private theorem transposeOpEquiv_symm_op_mem_relativeElementarySubgroup {R m : Type*} [Ring R]
    [Fintype m] [DecidableEq m] {I : Ideal R} [I.IsTwoSided] {g : GL m Rᵐᵒᵖ}
    (hg : g ∈ relativeElementarySubgroup m Rᵐᵒᵖ I.toTwoSided.op.asIdeal) :
    (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm (MulOpposite.op g) ∈
      relativeElementarySubgroup m R I := by
  let H : Subgroup (GL m Rᵐᵒᵖ) :=
    { carrier := {x : GL m Rᵐᵒᵖ |
        (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm (MulOpposite.op x) ∈
          relativeElementarySubgroup m R I}
      one_mem' := by
        change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm (MulOpposite.op 1) ∈
          relativeElementarySubgroup m R I
        rw [MulOpposite.op_one, map_one]
        exact one_mem _
      mul_mem' := fun {x y} hx hy ↦ by
        change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm
          (MulOpposite.op (x * y)) ∈ relativeElementarySubgroup m R I
        rw [MulOpposite.op_mul, map_mul]
        exact mul_mem hy hx
      inv_mem' := fun {x} hx ↦ by
        change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm
          (MulOpposite.op x⁻¹) ∈ relativeElementarySubgroup m R I
        rw [MulOpposite.op_inv, map_inv]
        exact inv_mem hx }
  have hle : relativeElementarySubgroup m Rᵐᵒᵖ I.toTwoSided.op.asIdeal ≤ H :=
    relativeElementarySubgroup_le_iff.2 fun u hu i j hij a ha ↦ by
      change (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm
        (MulOpposite.op (u * transvectionUnit hij a * u⁻¹)) ∈ relativeElementarySubgroup m R I
      rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv, map_mul, map_mul, map_inv,
        transposeOpEquiv_symm_op_transvectionUnit]
      have haI : a.unop ∈ I := by
        simpa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_op_iff, Ideal.mem_toTwoSided] using ha
      simpa [mul_assoc] using conj_transvectionUnit_mem_relativeElementarySubgroup
        (inv_mem (transposeOpEquiv_symm_op_mem_elementarySubgroup hu)) hij.symm haI
  exact hle hg

/-- **BMS Lemma 7.3 (column version):** over a ring `R` of Bass stable range at most `s` and a
two-sided ideal `I`, if `s + 1 ≤ Fintype.card m`, then `Eₘ(R, I)` acts transitively on columns
having a left inverse and congruent modulo `I` to `Pi.single i₀ 1`. -/
theorem HasStableRangeLE.exists_relativeElementarySubgroup_mulVec_eq_single {R m : Type*} [Ring R]
    [Fintype m] [DecidableEq m] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hm : s + 1 ≤ Fintype.card m) {a v : m → R}
    (hav : a ⬝ᵥ v = 1) (i₀ : m)
    (hv : ∀ i, v i - (Pi.single i₀ 1 : m → R) i ∈ I) :
    ∃ e ∈ relativeElementarySubgroup m R I, (e : Matrix m m R) *ᵥ v = Pi.single i₀ 1 := by
  let v' : m → Rᵐᵒᵖ := fun i ↦ MulOpposite.op (v i)
  let a' : m → Rᵐᵒᵖ := fun i ↦ MulOpposite.op (a i)
  have hv'u : Module.IsUnimodular Rᵐᵒᵖ v' := by
    refine TauCeti.Module.isUnimodular_pi_iff.mpr ⟨a', ?_⟩
    simpa [v', a', dotProduct, ← MulOpposite.op_mul, ← Finset.op_sum] using
      congrArg MulOpposite.op hav
  have hv'I : ∀ i, v' i - (Pi.single i₀ 1 : m → Rᵐᵒᵖ) i ∈ I.toTwoSided.op.asIdeal := fun i ↦ by
    have hsingle : (Pi.single i₀ (1 : Rᵐᵒᵖ) : m → Rᵐᵒᵖ) i =
        MulOpposite.op ((Pi.single i₀ (1 : R) : m → R) i) := by
      by_cases hi : i = i₀ <;> simp [hi]
    rw [hsingle, ← MulOpposite.op_sub, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_op_iff,
      MulOpposite.unop_op, Ideal.mem_toTwoSided]
    exact hv i
  obtain ⟨e', he', he'_mul⟩ :=
    (hasStableRangeLE_mop_iff.mpr hR).exists_vecMul_relativeElementarySubgroup_eq_single
      hm hv'u i₀ hv'I
  let e : GL m R :=
    (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R)).symm (MulOpposite.op e')
  have he'eq : (GeneralLinearGroup.transposeOpEquiv (n := m) (R := R) e).unop = e' := by simp [e]
  refine ⟨e, transposeOpEquiv_symm_op_mem_relativeElementarySubgroup he', ?_⟩
  ext i
  apply MulOpposite.op_injective
  have hcomp : MulOpposite.op (((e : Matrix m m R) *ᵥ v) i) = (v' ᵥ* (e' : Matrix m m Rᵐᵒᵖ)) i := by
    rw [mulVec, vecMul, dotProduct, dotProduct, Finset.op_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : MulOpposite.op ((e : Matrix m m R) i j) = (e' : Matrix m m Rᵐᵒᵖ) j i := by
      have h := congrFun (congrFun (GeneralLinearGroup.coe_unop_transposeOpEquiv e) j) i
      simpa [he'eq] using h.symm
    rw [MulOpposite.op_mul, hij]
  rw [hcomp, he'_mul]
  by_cases hi : i = i₀ <;> simp [hi]

section CommRing

variable {A m : Type*} [CommRing A] [Fintype m] [DecidableEq m] {I : Ideal A}

/-- Over a commutative ring of Bass stable range at most `s`, `Eₘ(A, I)` sends every vector of
`Um(A, I)` to the standard basis vector `e_{i₀}` whenever `s + 1 ≤ Fintype.card m`. -/
theorem HasStableRangeLE.exists_mem_relativeElementarySubgroup_mulVec_single {s : ℕ}
    (hA : HasStableRangeLE A s) (hm : s + 1 ≤ Fintype.card m) {i₀ : m}
    {v : m → A} (hv : v ∈ I.relUnimodular i₀) :
    ∃ e ∈ relativeElementarySubgroup m A I, (e : Matrix m m A) *ᵥ v = Pi.single i₀ 1 := by
  rw [Ideal.mem_relUnimodular_iff] at hv
  obtain ⟨a, ha⟩ := TauCeti.Module.isUnimodular_pi_iff.mp hv.1
  have hav : a ⬝ᵥ v = 1 := by
    simpa [dotProduct, mul_comm (a _)] using ha
  exact hA.exists_relativeElementarySubgroup_mulVec_eq_single hm hav i₀ hv.2

/-- **BMS Lemma 7.3 (commutative form):** over a commutative ring `A` of Bass stable range at most
`s`, `Eₘ(A, I)` acts transitively on `Um(A, I)` (`I.relUnimodular i₀`) whenever
`s + 1 ≤ Fintype.card m`. -/
theorem HasStableRangeLE.exists_mem_relativeElementarySubgroup_mulVec_eq {s : ℕ}
    (hA : HasStableRangeLE A s) (hm : s + 1 ≤ Fintype.card m) {i₀ : m}
    {v w : m → A} (hv : v ∈ I.relUnimodular i₀) (hw : w ∈ I.relUnimodular i₀) :
    ∃ e ∈ relativeElementarySubgroup m A I, (e : Matrix m m A) *ᵥ v = w := by
  obtain ⟨e₁, he₁, hve₁⟩ := hA.exists_mem_relativeElementarySubgroup_mulVec_single hm hv
  obtain ⟨e₂, he₂, hwe₂⟩ := hA.exists_mem_relativeElementarySubgroup_mulVec_single hm hw
  refine ⟨e₂⁻¹ * e₁, mul_mem (inv_mem he₂) he₁, ?_⟩
  rw [Units.val_mul, ← mulVec_mulVec, hve₁, ← hwe₂, mulVec_mulVec, Units.inv_mul, one_mulVec]

end CommRing

/-! ## Relative surjective stability (BMS Theorem 7.4(a)) -/

/-- Single-step relative surjective stability on `m ⊕ Unit`. -/
private theorem relative_surjective_stability_unit {R m : Type*} [Ring R] [Fintype m]
    [DecidableEq m] {I : Ideal R} [I.IsTwoSided] {s : ℕ} (hR : HasStableRangeLE R s)
    (hm : s ≤ Fintype.card m) {g : GL (m ⊕ Unit) R}
    (hg : g ∈ (Units.map
      (RingHom.mapMatrix (m := m ⊕ Unit) (Ideal.Quotient.mk I)).toMonoidHom).ker) :
    ∃ (h : GL m R) (e : GL (m ⊕ Unit) R),
      h ∈ (Units.map (RingHom.mapMatrix (m := m) (Ideal.Quotient.mk I)).toMonoidHom).ker ∧
        e ∈ relativeElementarySubgroup (m ⊕ Unit) R I ∧
        g = fromBlocksGL (h, (1 : GL Unit R)) * e := by
  have hgI := mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 hg
  let row : m ⊕ Unit → R := (g : Matrix (m ⊕ Unit) (m ⊕ Unit) R) (Sum.inr ())
  have hrow_unim : Module.IsUnimodular R row := g.isUnimodular_apply (Sum.inr ())
  have hrow_I : ∀ x, row x - (Pi.single (Sum.inr ()) 1 : m ⊕ Unit → R) x ∈ I := fun x ↦ by
    rcases x with j | ⟨⟩
    · simpa [row, Matrix.one_apply] using hgI (Sum.inr ()) (Sum.inl j)
    · simpa [row, Matrix.one_apply] using hgI (Sum.inr ()) (Sum.inr ())
  obtain ⟨e₀, he₀, he₀_mul⟩ := hR.exists_vecMul_relativeElementarySubgroup_eq_single
    (by rw [Fintype.card_sum, Fintype.card_unit]; omega) hrow_unim (Sum.inr ()) hrow_I
  have hge₀_ker : g * e₀ ∈
      (Units.map (RingHom.mapMatrix (m := m ⊕ Unit) (Ideal.Quotient.mk I)).toMonoidHom).ker :=
    mul_mem hg (relativeElementarySubgroup_le_ker_quotientMk he₀)
  have hge₀I := mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 hge₀_ker
  have hbot : ((g * e₀ : GL (m ⊕ Unit) R) : Matrix (m ⊕ Unit) (m ⊕ Unit) R) (Sum.inr ()) =
      Sum.elim (0 : m → R) (fun _ : Unit ↦ 1) := by
    rw [Units.val_mul, Matrix.mul_apply_eq_vecMul]
    change row ᵥ* (e₀ : Matrix (m ⊕ Unit) (m ⊕ Unit) R) = _
    rw [he₀_mul]
    ext (j | ⟨⟩) <;> simp
  have h₂₁ : ((g * e₀ : GL (m ⊕ Unit) R) : Matrix (m ⊕ Unit) (m ⊕ Unit) R).toBlocks₂₁ = 0 := by
    ext ⟨⟩ j; simpa [toBlocks₂₁] using congrFun hbot (Sum.inl j)
  have h₂₂ : ((g * e₀ : GL (m ⊕ Unit) R) : Matrix (m ⊕ Unit) (m ⊕ Unit) R).toBlocks₂₂ = 1 := by
    ext ⟨⟩ ⟨⟩; simpa [toBlocks₂₂] using congrFun hbot (Sum.inr ())
  let h : GL m R := (g * e₀).toBlocks₁₁GL h₂₁ h₂₂
  have hh_ker :
      h ∈ (Units.map (RingHom.mapMatrix (m := m) (Ideal.Quotient.mk I)).toMonoidHom).ker :=
    mem_ker_unitsMap_mapMatrix_quotientMk_iff.2 fun i j ↦ by
      simpa [h, toBlocks₁₁, Matrix.one_apply] using hge₀I (Sum.inl i) (Sum.inl j)
  let X : Matrix m Unit R := (↑h⁻¹ : Matrix m m R) *
    ((g * e₀ : GL (m ⊕ Unit) R) : Matrix (m ⊕ Unit) (m ⊕ Unit) R).toBlocks₁₂
  have hXI : ∀ i j, X i j ∈ I := fun i j ↦ by
    refine I.sum_mem fun k _ ↦ I.mul_mem_left _ ?_
    simpa [toBlocks₁₂, Matrix.one_apply] using hge₀I (Sum.inl k) (Sum.inr j)
  have hge₀ : g * e₀ = fromBlocksGL (h, (1 : GL Unit R)) * upperBlockGL X :=
    (g * e₀).eq_fromBlocksGL_mul_upperBlockGL h₂₁ h₂₂
  refine ⟨h, upperBlockGL X * e₀⁻¹, hh_ker,
    mul_mem (upperBlockGL_mem_relativeElementarySubgroup hXI) (inv_mem he₀), ?_⟩
  calc g = g * e₀ * e₀⁻¹ := by group
    _ = fromBlocksGL (h, (1 : GL Unit R)) * (upperBlockGL X * e₀⁻¹) := by rw [hge₀]; group

/-- **Relative surjective stability (BMS Theorem 7.4(a)):** if `R` has Bass stable range at most
`s`, `I` is a two-sided ideal of `R`, and `s ≤ Fintype.card n`, every matrix in the principal
congruence subgroup `GL_{n ⊕ k}(R, I)` factors as `fromBlocks h 0 0 1 * e` with `h ∈ GLₙ(R, I)` and
`e ∈ E_{n ⊕ k}(R, I)`. -/
theorem relative_surjective_stability {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (s : ℕ) (hR : HasStableRangeLE R s)
    (n k : Type*) [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (hn : s ≤ Fintype.card n) {g : GL (n ⊕ k) R}
    (hg : g ∈ (Units.map (RingHom.mapMatrix (m := n ⊕ k) (Ideal.Quotient.mk I)).toMonoidHom).ker) :
    ∃ (h : GL n R) (e : GL (n ⊕ k) R),
      h ∈ (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker ∧
        e ∈ relativeElementarySubgroup (n ⊕ k) R I ∧
        (g : Matrix (n ⊕ k) (n ⊕ k) R) =
          Matrix.fromBlocks (h : Matrix n n R) 0 0 1 * (e : Matrix (n ⊕ k) (n ⊕ k) R) := by
  suffices ∀ c : ℕ, ∀ (k : Type _) [Fintype k] [DecidableEq k], Fintype.card k = c →
      ∀ g : GL (n ⊕ k) R,
        g ∈ (Units.map (RingHom.mapMatrix (m := n ⊕ k) (Ideal.Quotient.mk I)).toMonoidHom).ker →
        ∃ (h : GL n R) (e : GL (n ⊕ k) R),
          h ∈ (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker ∧
            e ∈ relativeElementarySubgroup (n ⊕ k) R I ∧
            g = fromBlocksGL (h, 1) * e by
    obtain ⟨h, e, hh, he, hge⟩ := this (Fintype.card k) k rfl g hg
    exact ⟨h, e, hh, he, by rw [hge]; simp⟩
  intro c
  induction c with
  | zero =>
    intro k _ _ hk g hg
    have : IsEmpty k := Fintype.card_eq_zero_iff.mp hk
    let h : GL n R := g.toBlocks₁₁GL (by ext x _; exact isEmptyElim x)
      (by ext x _; exact isEmptyElim x)
    have hh : h ∈ (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker :=
      mem_ker_unitsMap_mapMatrix_quotientMk_iff.2 fun i j ↦ by
        simpa [h, toBlocks₁₁, Matrix.one_apply] using
          mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 hg (Sum.inl i) (Sum.inl j)
    refine ⟨h, 1, hh, one_mem _, Units.ext ?_⟩
    ext (i | x) (j | y) <;> first | exact isEmptyElim x | exact isEmptyElim y | simp [h, toBlocks₁₁]
  | succ m ih =>
    intro k _ _ hk g hg
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card k)
    let φ := (Equiv.sumAssoc n {x : k // x ≠ x₀} Unit).trans
      (Equiv.sumCongr (Equiv.refl n) (Equiv.subtypeNeSumPUnit.{0} x₀))
    have hcard_k' : Fintype.card {x : k // x ≠ x₀} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have hg_re : φ.symm.reindexGL R g ∈ (Units.map (RingHom.mapMatrix
        (m := (n ⊕ {x : k // x ≠ x₀}) ⊕ Unit) (Ideal.Quotient.mk I)).toMonoidHom).ker := by
      refine mem_ker_unitsMap_mapMatrix_quotientMk_iff.2 fun p q ↦ ?_
      have hsub := mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 hg (φ p) (φ q)
      simpa [Equiv.coe_reindexGL, Matrix.one_apply, φ.apply_eq_iff_eq] using hsub
    obtain ⟨g₁, e₁, hg₁_ker, he₁, hg'⟩ := relative_surjective_stability_unit hR
      (by rw [Fintype.card_sum]; omega) hg_re
    obtain ⟨h, e₂, hh_ker, he₂, hg₁⟩ := ih {x : k // x ≠ x₀} hcard_k' g₁ hg₁_ker
    let e₀ := fromBlocksGL (e₂, (1 : GL Unit R)) * e₁
    have he₀ : e₀ ∈ relativeElementarySubgroup ((n ⊕ {x : k // x ≠ x₀}) ⊕ Unit) R I :=
      mul_mem (map_relativeElementarySubgroup_le_relativeElementarySubgroup ⟨e₂, he₂, rfl⟩) he₁
    refine ⟨h, φ.reindexGL R e₀, hh_ker, (φ.reindexGL_mem_relativeElementarySubgroup_iff).mpr he₀,
      ?_⟩
    have hdecomp : φ.symm.reindexGL R g =
        fromBlocksGL (fromBlocksGL (h, (1 : GL {x : k // x ≠ x₀} R)), (1 : GL Unit R)) * e₀ := by
      rw [hg', hg₁]; simp only [e₀, ← mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_one]
    have hre : φ.reindexGL R (fromBlocksGL (fromBlocksGL (h, (1 : GL {x : k // x ≠ x₀} R)),
        (1 : GL Unit R))) = fromBlocksGL (h, (1 : GL k R)) := by
      dsimp only [φ]
      rw [← Equiv.reindexGL_trans_reindexGL, MulEquiv.trans_apply,
        Equiv.reindexGL_sumAssoc_fromBlocksGL, Equiv.reindexGL_sumCongr_fromBlocksGL]
      simp [Prod.mk_one_one]
    calc g = φ.reindexGL R (φ.symm.reindexGL R g) := by simp
      _ = fromBlocksGL (h, 1) * φ.reindexGL R e₀ := by rw [hdecomp, map_mul, hre]

/-! ## Normality of `Eₙ(R, I)` (BMS Theorem 7.4(b)) -/

/-- **Normality of `Eₙ(R, I)` (BMS Theorem 7.4(b)):** over a ring `R` of Bass stable range at
most `s` and a two-sided ideal `I`, the relative elementary subgroup `Eₙ(R, I)` is normal in
`GL n R` whenever `s + 1 ≤ Fintype.card n`. -/
theorem relativeElementarySubgroup_normal_of_hasStableRangeLE {R n : Type*} [Ring R] [Fintype n]
    [DecidableEq n] {I : Ideal R} [I.IsTwoSided] {s : ℕ} (hR : HasStableRangeLE R s)
    (hn : s + 1 ≤ Fintype.card n) :
    (relativeElementarySubgroup n R I).Normal := by
  have helem : (elementarySubgroup n R).Normal :=
    elementarySubgroup_normal_of_hasStableRangeLE hR hn
  have htr : ∀ (g : GL n R) (i j : n) (hij : i ≠ j) (a : R), a ∈ I →
      g * transvectionUnit hij a * g⁻¹ ∈ relativeElementarySubgroup n R I := by
    intro g i j hij a ha
    let φ := Equiv.subtypeNeSumPUnit.{0} i
    have hcard : s ≤ Fintype.card {k : n // k ≠ i} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    obtain ⟨h, e, he, hginv⟩ :=
      surjective_stability s hR {k : n // k ≠ i} Unit hcard (φ.symm.reindexGL R g)⁻¹
    have hginv' : (φ.symm.reindexGL R g)⁻¹ = fromBlocksGL (h, (1 : GL Unit R)) * e :=
      Units.ext (by simpa using hginv)
    have hg' : φ.symm.reindexGL R g = e⁻¹ * fromBlocksGL (h⁻¹, (1 : GL Unit R)) := by
      calc φ.symm.reindexGL R g = ((φ.symm.reindexGL R g)⁻¹)⁻¹ := (inv_inv _).symm
        _ = e⁻¹ * (fromBlocksGL (h, (1 : GL Unit R)))⁻¹ := by rw [hginv', _root_.mul_inv_rev]
        _ = e⁻¹ * fromBlocksGL (h⁻¹, (1 : GL Unit R)) := by congr 1; rw [← map_inv]; simp
    let Y : Matrix Unit {k : n // k ≠ i} R := Matrix.single () ⟨j, hij.symm⟩ a
    have htr_re : φ.symm.reindexGL R (transvectionUnit hij a) = lowerBlockGL Y := by
      refine Units.ext ?_; ext (p | ⟨⟩) (q | ⟨⟩)
      · simp [φ, coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Subtype.ext_iff,
          p.property.symm]
      · simp [φ, coe_transvectionUnit_eq_one_add_single, p.property, p.property.symm]
      · simp [φ, Y, coe_transvectionUnit_eq_one_add_single, single_apply, Subtype.ext_iff,
          q.property.symm]
      · simp [φ, coe_transvectionUnit_eq_one_add_single, hij.symm]
    have hmid : fromBlocksGL (h⁻¹, (1 : GL Unit R)) * lowerBlockGL Y *
        (fromBlocksGL (h⁻¹, (1 : GL Unit R)))⁻¹ =
        lowerBlockGL (Y * (h : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R)) := by
      refine Units.ext ?_
      have hh : (↑(fromBlocksGL (h⁻¹, (1 : GL Unit R)))⁻¹ :
          Matrix ({k : n // k ≠ i} ⊕ Unit) ({k : n // k ≠ i} ⊕ Unit) R) =
          fromBlocks (h : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R) 0 0 1 := by
        rw [← map_inv]; simp
      rw [Units.val_mul, Units.val_mul, hh]; simp [fromBlocks_multiply]
    have hYI : ∀ b r, (Y * (h : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R)) b r ∈ I := by
      intro b r
      refine I.sum_mem fun q _ ↦ I.mul_mem_right _ ?_
      rcases eq_or_ne ⟨j, hij.symm⟩ q with hq | hq <;> simp [Y, hq, ha]
    have hconj : φ.symm.reindexGL R (g * transvectionUnit hij a * g⁻¹) =
        e⁻¹ * lowerBlockGL (Y * (h : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R)) * e := by
      rw [map_mul, map_mul, map_inv, hg', htr_re]
      calc _ = e⁻¹ * (fromBlocksGL (h⁻¹, (1 : GL Unit R)) * lowerBlockGL Y *
            (fromBlocksGL (h⁻¹, (1 : GL Unit R)))⁻¹) * e := by group
        _ = _ := by rw [hmid]
    have hmem : e⁻¹ * lowerBlockGL (Y * (h : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R)) * e ∈
        relativeElementarySubgroup ({k : n // k ≠ i} ⊕ Unit) R I :=
      conj_mem_relativeElementarySubgroup (inv_mem he)
        (lowerBlockGL_mem_relativeElementarySubgroup hYI)
    simpa [← hconj] using (φ.reindexGL_mem_relativeElementarySubgroup_iff).mpr hmem
  refine ⟨fun x hx g ↦ ?_⟩
  suffices relativeElementarySubgroup n R I ≤
      (relativeElementarySubgroup n R I).comap (MulAut.conj g).toMonoidHom from this hx
  refine relativeElementarySubgroup_le_iff.2 fun e he i j hij a ha ↦ ?_
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hmul : g * (e * transvectionUnit hij a * e⁻¹) * g⁻¹ =
      (g * e * g⁻¹) * (g * transvectionUnit hij a * g⁻¹) * (g * e * g⁻¹)⁻¹ := by group
  rw [hmul]
  exact conj_mem_relativeElementarySubgroup (helem.conj_mem e he g) (htr g i j hij a ha)

/-! ## Commutator theorems (BMS Theorem 7.5) -/

/-- Helper: for distinct indices `j ≠ i₀` and any unit `u : Rˣ`, the two-entry diagonal matrix
`diagGL (Pi.mulSingle j u * Pi.mulSingle i₀ u⁻¹)` lies in `elementarySubgroup n R`. -/
private theorem diagGL_mulSingle_mul_inv_mem_elementarySubgroup {R n : Type*} [Ring R] [Fintype n]
    [DecidableEq n] {j i₀ : n} (hji₀ : j ≠ i₀) (u : Rˣ) :
    diagGL (Pi.mulSingle j u * Pi.mulSingle i₀ u⁻¹) ∈ elementarySubgroup n R := by
  let emb : Unit ⊕ Unit ↪ n :=
    ⟨Sum.elim (fun _ ↦ j) (fun _ ↦ i₀), by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact (hji₀ h).elim
      · exact (hji₀ h.symm).elim
      · rfl⟩
  let w : GL Unit R := GeneralLinearGroup.scalar Unit u
  have hw : fromBlocksGL (w, w⁻¹) ∈ elementarySubgroup (Unit ⊕ Unit) R :=
    fromBlocksGL_inv_mem_elementarySubgroup w
  have heq : emb.extendGL R (fromBlocksGL (w, w⁻¹)) =
      diagGL (Pi.mulSingle j u * Pi.mulSingle i₀ u⁻¹) := by
    have hinl : emb (Sum.inl ()) = j := rfl
    have hinr : emb (Sum.inr ()) = i₀ := rfl
    refine Function.Embedding.extendGL_apply_eq_iff.2 ⟨fun a b ↦ ?_, fun p q hpq ↦ ?_⟩
    · rcases a with ⟨⟩ | ⟨⟩ <;> rcases b with ⟨⟩ | ⟨⟩ <;>
        simp [hinl, hinr, w, ← map_inv, hji₀, hji₀.symm]
    · by_cases h : p = q
      · subst h
        have hpj : p ≠ j := fun hp ↦ hpq.elim (fun hn ↦ hn ⟨Sum.inl (), hp.symm⟩)
          (fun hn ↦ hn ⟨Sum.inl (), hp.symm⟩)
        have hpi : p ≠ i₀ := fun hp ↦ hpq.elim (fun hn ↦ hn ⟨Sum.inr (), hp.symm⟩)
          (fun hn ↦ hn ⟨Sum.inr (), hp.symm⟩)
        simp [hpj, hpi]
      · simp [h]
  exact heq ▸ emb.map_extendGL_elementarySubgroup_le R ⟨_, hw, rfl⟩

/-- Helper: subgroup of elements whose commutators with `GLₙ(R, I)` lie in `Eₙ(R, I)`,
given that `Eₙ(R, I)` is normal in `GLₙ(R)`. -/
private def relCommSubgroup (n R : Type*) [Ring R] [Fintype n] [DecidableEq n] (I : Ideal R)
    [I.IsTwoSided] (hN : (relativeElementarySubgroup n R I).Normal) : Subgroup (GL n R) where
  carrier := {x | ∀ g ∈ (Units.map (RingHom.mapMatrix (m := n)
    (Ideal.Quotient.mk I)).toMonoidHom).ker, ⁅x, g⁆ ∈ relativeElementarySubgroup n R I}
  one_mem' g _ := by simp [one_mem]
  mul_mem' {x y} hx hy g hg := by
    change ⁅x * y, g⁆ ∈ relativeElementarySubgroup n R I
    have hmul : ⁅x * y, g⁆ = (x * ⁅y, g⁆ * x⁻¹) * ⁅x, g⁆ := by
      simp only [commutatorElement_def]; group
    rw [hmul]
    exact mul_mem (hN.conj_mem _ (hy g hg) x) (hx g hg)
  inv_mem' {x} hx g hg := by
    change ⁅x⁻¹, g⁆ ∈ relativeElementarySubgroup n R I
    have hinv : ⁅x⁻¹, g⁆ = x⁻¹ * ⁅x, g⁆⁻¹ * x := by
      simp only [commutatorElement_def]; group
    rw [hinv]
    exact hN.conj_mem _ (inv_mem (hx g hg)) x⁻¹

/-- Helper: over a ring of stable range at most `s` with `s + 1 ≤ Fintype.card n` and a two-sided
ideal `I`, every commutator `⁅transvectionUnit hij a, g⁆` with `g ∈ GLₙ(R, I)` lies in
`Eₙ(R, I)`. -/
private theorem commutatorElement_transvectionUnit_mem_relativeElementarySubgroup {R n : Type*}
    [Ring R] [Fintype n] [DecidableEq n] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hn : s + 1 ≤ Fintype.card n) {i j : n} (hij : i ≠ j)
    (a : R) {g : GL n R}
    (hg : g ∈ (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker) :
    ⁅transvectionUnit hij a, g⁆ ∈ relativeElementarySubgroup n R I := by
  have hN : (relativeElementarySubgroup n R I).Normal :=
    relativeElementarySubgroup_normal_of_hasStableRangeLE hR hn
  let φ := Equiv.subtypeNeSumPUnit.{0} i
  have hcard : s ≤ Fintype.card {k : n // k ≠ i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  have hg_re : φ.symm.reindexGL R g ∈ (Units.map (RingHom.mapMatrix
      (m := {k : n // k ≠ i} ⊕ Unit) (Ideal.Quotient.mk I)).toMonoidHom).ker := by
    refine mem_ker_unitsMap_mapMatrix_quotientMk_iff.2 fun p q ↦ ?_
    have hsub := mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 hg (φ p) (φ q)
    simpa [Equiv.coe_reindexGL, Matrix.one_apply, φ.apply_eq_iff_eq] using hsub
  obtain ⟨h, e, hh_ker, he, hge⟩ := relative_surjective_stability_unit hR hcard hg_re
  let h₀ : GL n R := φ.reindexGL R (fromBlocksGL (h, (1 : GL Unit R)))
  let e₀ : GL n R := φ.reindexGL R e
  have he₀ : e₀ ∈ relativeElementarySubgroup n R I :=
    (φ.reindexGL_mem_relativeElementarySubgroup_iff).mpr he
  have hg_eq : g = h₀ * e₀ := by
    apply (φ.symm.reindexGL R).injective
    simp [h₀, e₀, hge, map_mul]
  let Y : Matrix Unit {k : n // k ≠ i} R := Matrix.single () ⟨j, hij.symm⟩ a
  let hinvM : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R := (h⁻¹ : GL {k : n // k ≠ i} R)
  let oneSubHinvM : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R := 1 - hinvM
  have htr : φ.symm.reindexGL R (transvectionUnit hij a) = lowerBlockGL Y := by
    refine Units.ext ?_; ext (p | ⟨⟩) (q | ⟨⟩)
    · simp [φ, coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Subtype.ext_iff,
        p.property.symm]
    · simp [φ, coe_transvectionUnit_eq_one_add_single, p.property, p.property.symm]
    · simp [φ, Y, coe_transvectionUnit_eq_one_add_single, single_apply, Subtype.ext_iff,
        q.property.symm]
    · simp [φ, coe_transvectionUnit_eq_one_add_single, hij.symm]
  have hcomm_re : φ.symm.reindexGL R ⁅transvectionUnit hij a, h₀⁆ =
      lowerBlockGL (Y * oneSubHinvM) := by
    have hh₀ : φ.symm.reindexGL R h₀ = fromBlocksGL (h, (1 : GL Unit R)) := by simp [h₀]
    rw [map_commutatorElement, hh₀, htr]
    refine Units.ext ?_
    have hhinv : (↑(fromBlocksGL (h, (1 : GL Unit R)))⁻¹ :
        Matrix ({k : n // k ≠ i} ⊕ Unit) ({k : n // k ≠ i} ⊕ Unit) R) =
        fromBlocks hinvM 0 0 1 := by
      rw [← map_inv]; simp [hinvM]
    have hlyinv : (↑(lowerBlockGL Y)⁻¹ :
        Matrix ({k : n // k ≠ i} ⊕ Unit) ({k : n // k ≠ i} ⊕ Unit) R) =
        fromBlocks 1 0 (-Y) 1 := by
      rw [lowerBlockGL_inv]; simp
    have hh_inv : (h : Matrix {k : n // k ≠ i} {k : n // k ≠ i} R) * hinvM = 1 := by
      simp [hinvM, ← Units.val_mul]
    rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hhinv, hlyinv]
    simp [fromBlocks_multiply, hh_inv, oneSubHinvM, Matrix.add_mul, Matrix.neg_mul,
      Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_neg, sub_eq_add_neg]
  have hY1hI : ∀ b q, (Y * oneSubHinvM) b q ∈ I :=
    fun b q ↦ I.sum_mem fun r _ ↦ I.mul_mem_left _ <| by
      have hhi := mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 (inv_mem hh_ker) r q
      simpa [oneSubHinvM, hinvM, Matrix.sub_apply] using I.neg_mem hhi
  have hcomm₁ : ⁅transvectionUnit hij a, h₀⁆ ∈ relativeElementarySubgroup n R I :=
    (φ.symm.reindexGL_mem_relativeElementarySubgroup_iff).mp <| by
      rw [hcomm_re]
      exact lowerBlockGL_mem_relativeElementarySubgroup hY1hI
  have hcomm₂ : h₀ * ⁅transvectionUnit hij a, e₀⁆ * h₀⁻¹ ∈ relativeElementarySubgroup n R I :=
    hN.conj_mem _
      (by
        rw [commutatorElement_def]
        exact mul_mem (conj_mem_relativeElementarySubgroup
          (transvectionUnit_mem_elementarySubgroup _ _) he₀) (inv_mem he₀)) h₀
  have hsplit : ⁅transvectionUnit hij a, g⁆ =
      ⁅transvectionUnit hij a, h₀⁆ * (h₀ * ⁅transvectionUnit hij a, e₀⁆ * h₀⁻¹) := by
    rw [hg_eq]
    simp only [commutatorElement_def]
    group
  rw [hsplit]
  exact mul_mem hcomm₁ hcomm₂

/-- **BMS Theorem 7.5 (inclusion for `Eₙ(R)`):** over a ring `R` of Bass stable range at most `s`
and a two-sided ideal `I`, `⁅Eₙ(R), GLₙ(R, I)⁆ ≤ Eₙ(R, I)` whenever `s + 1 ≤ Fintype.card n`. -/
theorem commutator_elementarySubgroup_ker_le_of_hasStableRangeLE {R n : Type*} [Ring R]
    [Fintype n] [DecidableEq n] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hn : s + 1 ≤ Fintype.card n) :
    ⁅elementarySubgroup n R,
      (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker⁆ ≤
      relativeElementarySubgroup n R I := by
  have hN : (relativeElementarySubgroup n R I).Normal :=
    relativeElementarySubgroup_normal_of_hasStableRangeLE hR hn
  let H := relCommSubgroup n R I hN
  have hle : elementarySubgroup n R ≤ H :=
    elementarySubgroup_le_iff.2 fun i j hij a g hg ↦
      commutatorElement_transvectionUnit_mem_relativeElementarySubgroup hR hn hij a hg
  exact Subgroup.commutator_le.2 fun x hx g hg ↦ hle hx g hg

/-- Helper: a single-entry diagonal matrix `diagGL t'` (with `t' j = 1` for `j ≠ i₀`) commutes
into `Eₙ(R, I)` with `GLₙ(R, I)` whenever `s + 1 ≤ Fintype.card n`. -/
private theorem diagGL_single_mem_relCommSubgroup {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    {I : Ideal R} [I.IsTwoSided] {s : ℕ} (hR : HasStableRangeLE R s) (hn : s + 1 ≤ Fintype.card n)
    (hN : (relativeElementarySubgroup n R I).Normal) (i₀ : n) {t' : n → Rˣ}
    (ht' : ∀ j, j ≠ i₀ → t' j = 1) :
    diagGL t' ∈ relCommSubgroup n R I hN := by
  intro g hg
  change ⁅diagGL t', g⁆ ∈ relativeElementarySubgroup n R I
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : Subsingleton R := hasStableRangeLE_zero_iff.mp hR
    rw [Subsingleton.elim ⁅diagGL t', g⁆ 1]
    exact one_mem _
  · let φ := Equiv.subtypeNeSumPUnit.{0} i₀
    have hcard : s ≤ Fintype.card {k : n // k ≠ i₀} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have hg_re : φ.symm.reindexGL R g ∈ (Units.map (RingHom.mapMatrix
        (m := {k : n // k ≠ i₀} ⊕ Unit) (Ideal.Quotient.mk I)).toMonoidHom).ker := by
      refine mem_ker_unitsMap_mapMatrix_quotientMk_iff.2 fun p q ↦ ?_
      have hsub := mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 hg (φ p) (φ q)
      simpa [Equiv.coe_reindexGL, Matrix.one_apply, φ.apply_eq_iff_eq] using hsub
    obtain ⟨h, e, _, he, hge⟩ := relative_surjective_stability_unit hR hcard hg_re
    let h₀ : GL n R := φ.reindexGL R (fromBlocksGL (h, (1 : GL Unit R)))
    let e₀ : GL n R := φ.reindexGL R e
    have he₀ : e₀ ∈ relativeElementarySubgroup n R I :=
      (φ.reindexGL_mem_relativeElementarySubgroup_iff).mpr he
    have hg_eq : g = h₀ * e₀ := by
      apply (φ.symm.reindexGL R).injective
      simp [h₀, e₀, hge, map_mul]
    have hcomm_dh : ⁅diagGL t', h₀⁆ = 1 := by
      apply (φ.symm.reindexGL R).injective
      have hdt : φ.symm.reindexGL R (diagGL t') =
          fromBlocksGL ((1 : GL {k : n // k ≠ i₀} R), diagGL (fun _ : Unit ↦ t' i₀)) := by
        refine Units.ext ?_
        ext (p | ⟨⟩) (q | ⟨⟩)
        · by_cases hpq : p = q
          · subst hpq
            simp [φ, ht' p.val p.property]
          · simp [φ, hpq, Subtype.coe_injective.ne hpq]
        · simp [φ, p.property]
        · simp [φ, q.property.symm]
        · simp [φ]
      have hh₀ : φ.symm.reindexGL R h₀ = fromBlocksGL (h, (1 : GL Unit R)) := by simp [h₀]
      rw [map_commutatorElement, map_one, hdt, hh₀, commutatorElement_def]
      simp only [← map_inv, ← map_mul]
      simp [Prod.mk_one_one]
    have hcomm_de : ⁅diagGL t', e₀⁆ ∈ relativeElementarySubgroup n R I := by
      rw [commutatorElement_def]
      exact mul_mem ((diagGL_mem_normalizer_relativeElementarySubgroup t' e₀).1 he₀) (inv_mem he₀)
    have hsplit : ⁅diagGL t', g⁆ = ⁅diagGL t', h₀⁆ * (h₀ * ⁅diagGL t', e₀⁆ * h₀⁻¹) := by
      rw [hg_eq]; simp only [commutatorElement_def]; group
    rw [hsplit, hcomm_dh, one_mul]
    exact hN.conj_mem _ hcomm_de h₀

/-- **BMS Theorem 7.5 (inclusion for `GEₙ(R)`):** over a ring `R` of Bass stable range at most `s`
and a two-sided ideal `I`, `⁅GEₙ(R), GLₙ(R, I)⁆ ≤ Eₙ(R, I)` whenever `s + 1 ≤ Fintype.card n`. -/
theorem commutator_generalElementarySubgroup_ker_le_of_hasStableRangeLE {R n : Type*} [Ring R]
    [Fintype n] [DecidableEq n] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hn : s + 1 ≤ Fintype.card n) :
    ⁅generalElementarySubgroup n R,
      (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker⁆ ≤
      relativeElementarySubgroup n R I := by
  have hN : (relativeElementarySubgroup n R I).Normal :=
    relativeElementarySubgroup_normal_of_hasStableRangeLE hR hn
  let H := relCommSubgroup n R I hN
  have hE : elementarySubgroup n R ≤ H := fun x hx g hg ↦
    (commutator_elementarySubgroup_ker_le_of_hasStableRangeLE hR hn)
      (Subgroup.commutator_mem_commutator hx hg)
  have hdiag : ∀ t : n → Rˣ, diagGL t ∈ H := fun t ↦ by
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
    have hind : ∀ S : Finset n, ∀ t' : n → Rˣ, (∀ j ∉ S, j ≠ i₀ → t' j = 1) →
        diagGL t' ∈ H := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro t' ht'
        exact diagGL_single_mem_relCommSubgroup hR hn hN i₀ fun j hj ↦
          ht' j (Finset.notMem_empty _) hj
      | @insert j S hj ih =>
        intro t' ht'
        by_cases hji₀ : j = i₀
        · subst hji₀
          refine ih t' fun k hkS hki₀ ↦ ht' k (Finset.mem_insert.not.mpr
            (not_or.mpr ⟨hki₀, hkS⟩)) hki₀
        · let d := diagGL (Pi.mulSingle j (t' j) * Pi.mulSingle i₀ (t' j)⁻¹)
          have hd_mem : d ∈ H := hE (diagGL_mulSingle_mul_inv_mem_elementarySubgroup hji₀ (t' j))
          have hrest : d⁻¹ * diagGL t' ∈ H := by
            rw [← map_inv, ← map_mul]
            refine ih _ fun k hkS hki₀ ↦ ?_
            by_cases hkj : k = j
            · subst hkj; simp [hji₀]
            · simp [hkj, hki₀, ht' k (by simp [Finset.mem_insert, hkj, hkS]) hki₀]
          simpa [mul_assoc] using H.mul_mem hd_mem hrest
    exact hind (Finset.univ.erase i₀) t fun j hj hji₀ ↦ (hj (Finset.mem_erase.2 ⟨hji₀,
      Finset.mem_univ _⟩)).elim
  exact Subgroup.commutator_le.2 fun x hx g hg ↦
    (generalElementarySubgroup_le_iff.2 ⟨hE, hdiag⟩) hx g hg

/-- **BMS Theorem 7.5 (equality for `Eₙ(R)`):** over a ring `R` of Bass stable range at most `s`
and a two-sided ideal `I`, `⁅Eₙ(R), GLₙ(R, I)⁆ = Eₙ(R, I)` whenever `s + 1 ≤ Fintype.card n` and
`3 ≤ Fintype.card n`. -/
theorem commutator_elementarySubgroup_ker_of_hasStableRangeLE {R n : Type*} [Ring R]
    [Fintype n] [DecidableEq n] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hn : s + 1 ≤ Fintype.card n) (hn3 : 3 ≤ Fintype.card n) :
    ⁅elementarySubgroup n R,
      (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker⁆ =
      relativeElementarySubgroup n R I :=
  le_antisymm (commutator_elementarySubgroup_ker_le_of_hasStableRangeLE hR hn)
    (relativeElementarySubgroup_le_commutator_elementarySubgroup_ker hn3)

/-- **BMS Theorem 7.5 (equality for `GEₙ(R)`):** over a ring `R` of Bass stable range at most `s`
and a two-sided ideal `I`, `⁅GEₙ(R), GLₙ(R, I)⁆ = Eₙ(R, I)` whenever `s + 1 ≤ Fintype.card n` and
`3 ≤ Fintype.card n`. -/
theorem commutator_generalElementarySubgroup_ker_of_hasStableRangeLE {R n : Type*} [Ring R]
    [Fintype n] [DecidableEq n] {I : Ideal R} [I.IsTwoSided] {s : ℕ}
    (hR : HasStableRangeLE R s) (hn : s + 1 ≤ Fintype.card n) (hn3 : 3 ≤ Fintype.card n) :
    ⁅generalElementarySubgroup n R,
      (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker⁆ =
      relativeElementarySubgroup n R I :=
  le_antisymm (commutator_generalElementarySubgroup_ker_le_of_hasStableRangeLE hR hn)
    ((relativeElementarySubgroup_le_commutator_elementarySubgroup_ker hn3).trans
      (Subgroup.commutator_mono elementarySubgroup_le_generalElementarySubgroup le_rfl))

/-- **BMS Theorem 7.5 (`[GLₙ(R), GLₙ(R, I)] = Eₙ(R, I)`):** over a ring `R` of Bass stable range
at most `s` and a two-sided ideal `I`, `⁅⊤, GLₙ(R, I)⁆ = Eₙ(R, I)` whenever
`2 * s ≤ Fintype.card n` and `3 ≤ Fintype.card n`. -/
theorem commutator_ker_quotientMk_of_hasStableRangeLE {R n : Type*} [Ring R] [Fintype n]
    [DecidableEq n] {I : Ideal R} [I.IsTwoSided] {s : ℕ} (hR : HasStableRangeLE R s)
    (hn : 2 * s ≤ Fintype.card n) (hn3 : 3 ≤ Fintype.card n) :
    ⁅(⊤ : Subgroup (GL n R)),
      (Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom).ker⁆ =
      relativeElementarySubgroup n R I := by
  refine le_antisymm ?_
    ((relativeElementarySubgroup_le_commutator_elementarySubgroup_ker hn3).trans
      (Subgroup.commutator_mono le_top le_rfl))
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : Subsingleton R := hasStableRangeLE_zero_iff.mp hR
    refine Subgroup.commutator_le.2 fun g _ x _ ↦ ?_
    rw [Subsingleton.elim ⁅g, x⁆ 1]
    exact one_mem _
  · have hn1 : s + 1 ≤ Fintype.card n := by omega
    have hN : (relativeElementarySubgroup n R I).Normal :=
      relativeElementarySubgroup_normal_of_hasStableRangeLE hR hn1
    let φ : Fin s ⊕ Fin (Fintype.card n - s) ≃ n :=
      (finSumFinEquiv.trans (finCongr (by omega))).trans (Fintype.equivFin n).symm
    let ψ : Fin (Fintype.card n - s) ⊕ Fin s ≃ n := (Equiv.sumComm _ _).trans φ
    refine Subgroup.commutator_le.2 fun g _ x hx ↦ ?_
    obtain ⟨A, e₁, he₁, hg_eq⟩ := surjective_stability s hR (Fin s) (Fin (Fintype.card n - s))
      (by simp) (φ.symm.reindexGL R g)
    have hg' : φ.symm.reindexGL R g =
        fromBlocksGL (A, (1 : GL (Fin (Fintype.card n - s)) R)) * e₁ :=
      Units.ext (by simpa using hg_eq)
    have hx_re : ψ.symm.reindexGL R x ∈ (Units.map (RingHom.mapMatrix
        (m := Fin (Fintype.card n - s) ⊕ Fin s) (Ideal.Quotient.mk I)).toMonoidHom).ker := by
      refine mem_ker_unitsMap_mapMatrix_quotientMk_iff.2 fun p q ↦ ?_
      have hsub := mem_ker_unitsMap_mapMatrix_quotientMk_iff.1 hx (ψ p) (ψ q)
      simpa [Equiv.coe_reindexGL, Matrix.one_apply, ψ.apply_eq_iff_eq] using hsub
    obtain ⟨B, e₂, _, he₂, hx_eq⟩ := relative_surjective_stability s hR
      (Fin (Fintype.card n - s)) (Fin s) (by simp; omega) hx_re
    have hx' : ψ.symm.reindexGL R x = fromBlocksGL (B, (1 : GL (Fin s) R)) * e₂ :=
      Units.ext (by simpa using hx_eq)
    let h₁ : GL n R := φ.reindexGL R (fromBlocksGL (A, (1 : GL (Fin (Fintype.card n - s)) R)))
    let e₁' : GL n R := φ.reindexGL R e₁
    have he₁' : e₁' ∈ elementarySubgroup n R :=
      (φ.reindexGL_mem_elementarySubgroup_iff).mpr he₁
    let h₂ : GL n R := φ.reindexGL R (fromBlocksGL ((1 : GL (Fin s) R), B))
    let e₂' : GL n R := ψ.reindexGL R e₂
    have he₂' : e₂' ∈ relativeElementarySubgroup n R I :=
      (ψ.reindexGL_mem_relativeElementarySubgroup_iff).mpr he₂
    have hg_decomp : g = h₁ * e₁' := by
      apply (φ.symm.reindexGL R).injective
      simp [h₁, e₁', hg', map_mul]
    have hx_decomp : x = h₂ * e₂' := by
      have hswap : (Equiv.sumComm (Fin (Fintype.card n - s)) (Fin s)).reindexGL R
          (fromBlocksGL (B, (1 : GL (Fin s) R))) = fromBlocksGL ((1 : GL (Fin s) R), B) := by
        refine Units.ext ?_; ext (p | p) (q | q) <;> simp
      calc x = ψ.reindexGL R (ψ.symm.reindexGL R x) := by simp
        _ = ψ.reindexGL R (fromBlocksGL (B, (1 : GL (Fin s) R))) * ψ.reindexGL R e₂ := by
            rw [hx', map_mul]
        _ = φ.reindexGL R ((Equiv.sumComm _ _).reindexGL R
              (fromBlocksGL (B, (1 : GL (Fin s) R)))) * e₂' := by
            dsimp only [ψ, e₂']
            rw [← Equiv.reindexGL_trans_reindexGL, MulEquiv.trans_apply]
        _ = h₂ * e₂' := by rw [hswap]
    have hcomm₁₂ : ⁅h₁, h₂⁆ = 1 := by
      apply (φ.symm.reindexGL R).injective
      have hh₁ : φ.symm.reindexGL R h₁ =
          fromBlocksGL (A, (1 : GL (Fin (Fintype.card n - s)) R)) := by simp [h₁]
      have hh₂ : φ.symm.reindexGL R h₂ = fromBlocksGL ((1 : GL (Fin s) R), B) := by simp [h₂]
      rw [map_commutatorElement, map_one, hh₁, hh₂, commutatorElement_def]
      simp only [← map_inv, ← map_mul]
      simp [Prod.mk_one_one]
    have hcomm_e₁x : ⁅e₁', x⁆ ∈ relativeElementarySubgroup n R I :=
      (commutator_elementarySubgroup_ker_le_of_hasStableRangeLE hR hn1)
        (Subgroup.commutator_mem_commutator he₁' hx)
    have hcomm_h₁e₂ : ⁅h₁, e₂'⁆ ∈ relativeElementarySubgroup n R I := by
      rw [commutatorElement_def]
      exact mul_mem (hN.conj_mem _ he₂' h₁) (inv_mem he₂')
    have hsplit : ⁅g, x⁆ =
        (h₁ * ⁅e₁', x⁆ * h₁⁻¹) * (⁅h₁, h₂⁆ * (h₂ * ⁅h₁, e₂'⁆ * h₂⁻¹)) := by
      rw [hg_decomp]
      calc ⁅h₁ * e₁', x⁆ = (h₁ * ⁅e₁', x⁆ * h₁⁻¹) * ⁅h₁, x⁆ := by
            simp only [commutatorElement_def]; group
        _ = (h₁ * ⁅e₁', x⁆ * h₁⁻¹) * (⁅h₁, h₂⁆ * (h₂ * ⁅h₁, e₂'⁆ * h₂⁻¹)) := by
            rw [hx_decomp]
            congr 1
            simp only [commutatorElement_def]; group
    rw [hsplit, hcomm₁₂, one_mul]
    exact mul_mem (hN.conj_mem _ hcomm_e₁x h₁) (hN.conj_mem _ hcomm_h₁e₂ h₂)

section CommRing

variable {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n] {I : Ideal A}

/-- Over a commutative ring of Bass stable range at most `s`,
`⁅Eₙ(A), (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ = Eₙ(A, I)` whenever
`s + 1 ≤ Fintype.card n` and `3 ≤ Fintype.card n`. -/
theorem commutator_elementarySubgroup_ker_map_quotientMk {s : ℕ}
    (hA : HasStableRangeLE A s) (hn : s + 1 ≤ Fintype.card n) (hn3 : 3 ≤ Fintype.card n) :
    ⁅elementarySubgroup n A, (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ =
      relativeElementarySubgroup n A I :=
  commutator_elementarySubgroup_ker_of_hasStableRangeLE hA hn hn3

/-- Over a commutative ring of Bass stable range at most `s`,
`⁅GEₙ(A), (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ = Eₙ(A, I)` whenever
`s + 1 ≤ Fintype.card n` and `3 ≤ Fintype.card n`. -/
theorem commutator_generalElementarySubgroup_ker_map_quotientMk {s : ℕ}
    (hA : HasStableRangeLE A s) (hn : s + 1 ≤ Fintype.card n) (hn3 : 3 ≤ Fintype.card n) :
    ⁅generalElementarySubgroup n A, (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ =
      relativeElementarySubgroup n A I :=
  commutator_generalElementarySubgroup_ker_of_hasStableRangeLE hA hn hn3

/-- Over a commutative ring of Bass stable range at most `s`,
`⁅(⊤ : Subgroup (GL n A)), (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ = Eₙ(A, I)`
whenever `2 * s ≤ Fintype.card n` and `3 ≤ Fintype.card n`. -/
theorem commutator_ker_map_quotientMk {s : ℕ}
    (hA : HasStableRangeLE A s) (hn : 2 * s ≤ Fintype.card n) (hn3 : 3 ≤ Fintype.card n) :
    ⁅(⊤ : Subgroup (GL n A)), (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ =
      relativeElementarySubgroup n A I :=
  commutator_ker_quotientMk_of_hasStableRangeLE hA hn hn3

/-- Over a commutative ring of Bass stable range at most `s`,
`⁅SLₙ(A), SLₙ(A, I)⁆ = Eₙ(A, I)` (inside `GL n A`) whenever `2 * s ≤ Fintype.card n` and
`3 ≤ Fintype.card n`. -/
theorem commutator_range_toGL_ker_specialLinearGroup_map_quotientMk {s : ℕ}
    (hA : HasStableRangeLE A s) (hn : 2 * s ≤ Fintype.card n) (hn3 : 3 ≤ Fintype.card n) :
    ⁅MonoidHom.range (SpecialLinearGroup.toGL : SpecialLinearGroup n A →* GL n A),
      ((SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker).map
        SpecialLinearGroup.toGL⁆ = relativeElementarySubgroup n A I := by
  let SL := MonoidHom.range (SpecialLinearGroup.toGL : SpecialLinearGroup n A →* GL n A)
  let SL_I := ((SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker).map
    SpecialLinearGroup.toGL
  have hSL : ∀ u : SpecialLinearGroup n A, SpecialLinearGroup.toGL u ∈ SL := fun u ↦ ⟨u, rfl⟩
  have hmap : ∀ u : SpecialLinearGroup n A,
      SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Ideal.Quotient.mk I)) u) =
        GeneralLinearGroup.map (Ideal.Quotient.mk I) (SpecialLinearGroup.toGL u) :=
    fun _ ↦ Units.ext rfl
  refine le_antisymm ?_ ?_
  · refine (Subgroup.commutator_mono le_top ?_).trans
      (commutator_ker_map_quotientMk hA hn hn3).le
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hg
    rw [MonoidHom.mem_ker]
    simpa [← hmap g] using congrArg SpecialLinearGroup.toGL hg
  · have hsub : elementarySubgroup n A ≤ SL := by
      dsimp only [SL]
      rw [SpecialLinearGroup.range_toGL_eq_ker_det]
      exact elementarySubgroup_le_ker_det
    have hconj : ∀ e ∈ SL, ∀ x ∈ ⁅SL, SL_I⁆, e * x * e⁻¹ ∈ ⁅SL, SL_I⁆ := by
      intro e he x hx
      let H : Subgroup (GL n A) :=
        { carrier := {y | e * y * e⁻¹ ∈ ⁅SL, SL_I⁆}
          one_mem' := by simp [one_mem]
          mul_mem' := fun {y z} hy hz ↦ by
            change e * (y * z) * e⁻¹ ∈ ⁅SL, SL_I⁆
            have hmul : e * (y * z) * e⁻¹ = (e * y * e⁻¹) * (e * z * e⁻¹) := by group
            rw [hmul]
            exact mul_mem hy hz
          inv_mem' := fun {y} hy ↦ by
            change e * y⁻¹ * e⁻¹ ∈ ⁅SL, SL_I⁆
            have hinv : e * y⁻¹ * e⁻¹ = (e * y * e⁻¹)⁻¹ := by group
            rw [hinv]
            exact inv_mem hy }
      have hle : ⁅SL, SL_I⁆ ≤ H := Subgroup.commutator_le.2 fun a ha b hb ↦ by
        change e * ⁅a, b⁆ * e⁻¹ ∈ ⁅SL, SL_I⁆
        have hcom : e * ⁅a, b⁆ * e⁻¹ = ⁅e * a * e⁻¹, e * b * e⁻¹⁆ := by
          simp only [commutatorElement_def]; group
        rw [hcom]
        obtain ⟨ea, rfl⟩ := he
        obtain ⟨ba, hba, rfl⟩ := hb
        have heb : SpecialLinearGroup.toGL ea * SpecialLinearGroup.toGL ba *
            (SpecialLinearGroup.toGL ea)⁻¹ ∈ SL_I := by
          refine ⟨ea * ba * ea⁻¹, (MonoidHom.normal_ker _).conj_mem _ hba ea, ?_⟩
          simp [map_mul, map_inv]
        exact Subgroup.commutator_mem_commutator
          (mul_mem (mul_mem (hSL ea) ha) (inv_mem (hSL ea))) heb
      exact hle hx
    have hnorm : elementarySubgroup n A ≤
        Subgroup.normalizer ((⁅SL, SL_I⁆ : Subgroup (GL n A)) : Set (GL n A)) :=
      fun e he x ↦ ⟨fun hx ↦ hconj e (hsub he) x hx, fun hx ↦ by
        have h := hconj e⁻¹ (hsub (inv_mem he)) (e * x * e⁻¹) hx
        simpa [mul_assoc] using h⟩
    refine (relativeElementarySubgroup_le_iff_of_le_normalizer hnorm).2 fun i j hij a ha ↦ ?_
    obtain ⟨l, hli, hlj⟩ := Cardinal.exists_ne_ne_of_three_le (by simpa using hn3) i j
    rw [Subgroup.commutator_comm, ← mul_one a,
      ← commutatorElement_transvectionUnit hli.symm hlj hij]
    have htr_SLI : transvectionUnit hli.symm a ∈ SL_I := by
      have hdet : transvectionUnit hli.symm a ∈ SL :=
        hsub (transvectionUnit_mem_elementarySubgroup _ _)
      obtain ⟨g, hg⟩ := hdet
      refine ⟨g, ?_, hg⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      apply SpecialLinearGroup.toGL_injective
      rw [hmap g, map_one, hg]
      change Units.map (RingHom.mapMatrix (m := n) (Ideal.Quotient.mk I)).toMonoidHom
        (transvectionUnit hli.symm a) = 1
      rw [RingHom.toMonoidHom_eq_coe, RingHom.unitsMap_mapMatrix_transvectionUnit,
        Ideal.Quotient.eq_zero_iff_mem.2 ha, transvectionUnit_zero]
    exact Subgroup.commutator_mem_commutator htr_SLI
      (hsub (transvectionUnit_mem_elementarySubgroup _ _))

end CommRing

end TauCeti

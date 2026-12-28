/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.LectureKernel
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.FreeAbelianGroup.Basic
import TauCeti.RingTheory.BlochGroup.InversionSymbol
import TauCeti.RingTheory.BlochGroup.SmallField

/-!
# Checks for the full-tensor lecture kernel and the lecture obstruction

* `B_raw(𝔽₂) = 0`, since `𝔽₂` has no exceptional unit.
* Over `𝔽₃` the free abelian group `A₀` on the exceptional units is infinite cyclic on `[-1]`, the
  tensor square `T` of the unit group is cyclic of order two on the lecture boundary
  `(-1) ⊗ (-1)` of `[-1]`, and `B_raw(𝔽₃)` consists of the even multiples of `[-1]`.
* Over `𝔽₅` the five-term element of the pair `(2, 3)` is `[4]`, whose lecture boundary `2 ⊗ 4` has
  order two, so the five-term relations do not lie in `B_raw(𝔽₅)`. The lecture cycle `2 • [4]`
  lies in the kernel `K_raw` of `B_raw(𝔽₅) → B(𝔽₅)` and has infinite order.
* Over `ℚ` the lecture cycle `4 • [-1]` lies in the kernel of `B_raw(ℚ) → B(ℚ)` and has infinite
  order.
* For the lecture obstruction `B(F) → E/L`: over `𝔽₂` the group `E` of symmetrized lecture
  boundaries is zero, and over `𝔽₃` there is no five-term relation, `E` is zero, and
  `B_raw(𝔽₃) → B(𝔽₃)` is surjective. Over `𝔽₅` the lecture cycle `4 • [3]` maps to `2 • c`, a
  generator of `B(𝔽₅)`.

The lecture boundaries are detected by the bilinear forms `(a, b) ↦ s(a) s(b)` on the unit groups,
for a homomorphism `s` from the unit group to `ℤ/2` (over `𝔽₃`) or `ℤ/4` (over `𝔽₅`). Infinite
order holds because a free abelian group has unique division (`FreeAddCommGroup.instHasUniqueDiv`)
and its generators are nonzero (`FreeAddCommGroup.of_ne_zero`).
-/

public section

namespace TauCeti.LectureKernelChecks

open Additive TensorProduct
open scoped Ring

/-- A nonzero multiple of the generator `[x]` of an exceptional unit has infinite order: a free
abelian group has unique division (`FreeAddCommGroup.instHasUniqueDiv`), hence is torsion-free, and
its generators are nonzero. -/
private theorem addOrderOf_nsmul_rawSymbol {A : Type*} [CommRing A] {x : A}
    (hx : x ∈ exceptionalUnits A) {n : ℕ} (hn : n ≠ 0) :
    addOrderOf (n • preBlochReducedRawSymbol x) = 0 := by
  rw [addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_eq_zero, preBlochReducedRawSymbol_of_mem hx]
  exact fun h =>
    FreeAddCommGroup.of_ne_zero _ (nsmul_right_injective hn (h.trans (nsmul_zero n).symm))

/-! ### The field with two elements -/

/-- `B_raw(𝔽₂) = 0`: the free abelian group on the exceptional units of `𝔽₂` is zero, since `𝔽₂`
has no element outside `{0, 1}`. -/
example : lectureKernel (ZMod 2) = ⊥ := by
  have h : ∀ x : ZMod 2, ¬(x ≠ 0 ∧ x ≠ 1) := by decide
  have : IsEmpty (exceptionalUnits (ZMod 2)) :=
    ⟨fun x => h x (mem_exceptionalUnits_iff_ne.1 x.property)⟩
  exact AddSubgroup.eq_bot_of_subsingleton _

/-! ### The field with three elements -/

/-- `[-1]` generates the free abelian group on the exceptional units of `𝔽₃`, since `-1` is the
only exceptional unit. -/
theorem zmultiples_preBlochReducedRawSymbol_neg_one_zmod_three :
    AddSubgroup.zmultiples (preBlochReducedRawSymbol (-1 : ZMod 3)) = ⊤ := by
  have hW : ∀ x : ZMod 3, x ≠ 0 ∧ x ≠ 1 → x = -1 := by decide
  refine (AddSubgroup.eq_top_iff' _).2 fun α => ?_
  induction α using FreeAddCommGroup.induction_on with
  | zero => exact zero_mem _
  | of w =>
    obtain ⟨x, hx⟩ := w
    obtain rfl := hW x (mem_exceptionalUnits_iff_ne.1 hx)
    rw [← preBlochReducedRawSymbol_of_mem hx]
    exact AddSubgroup.mem_zmultiples _
  | neg w ih => exact neg_mem ih
  | add α β hα hβ => exact add_mem hα hβ

/-- Over `𝔽₃` the lecture boundary of `[-1]` is `(-1) ⊗ (-1)`, since `1 - (-1) = -1`. -/
theorem lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three :
    lectureBoundary (ZMod 3) (preBlochReducedRawSymbol (-1)) =
      ofMul (-1 : (ZMod 3)ˣ) ⊗ₜ ofMul (-1 : (ZMod 3)ˣ) := by
  have h := lectureBoundary_preBlochReducedRawSymbol_coe (A := ZMod 3) (u := -1) (v := -1)
    (by decide)
  rwa [Units.val_neg, Units.val_one] at h

/-- Over `𝔽₃` the lecture boundary `(-1) ⊗ (-1)` of `[-1]` has order two: the bilinear form
`(a, b) ↦ s(a) s(b)`, with `s` the sign `𝔽₃ˣ → ℤ/2`, takes the value `1` on it. -/
theorem addOrderOf_lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three :
    addOrderOf (lectureBoundary (ZMod 3) (preBlochReducedRawSymbol (-1))) = 2 := by
  rw [lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three]
  have hs (x y : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0) :
      (if x * y = -1 then 1 else 0 : ZMod 2) = (if x = -1 then 1 else 0) +
        (if y = -1 then 1 else 0) := by
    revert x y; decide
  let s : Additive (ZMod 3)ˣ →+ ZMod 2 :=
    AddMonoidHom.mk' (fun a => if (a.toMul : ZMod 3) = -1 then 1 else 0) fun a b =>
      hs _ _ a.toMul.ne_zero b.toMul.ne_zero
  refine addOrderOf_eq_prime ?_ (ne_zero_of_map (f := TensorProduct.lift
    ((LinearMap.mul ℤ (ZMod 2)).compl₁₂ s.toIntLinearMap s.toIntLinearMap)) ?_)
  · rw [← tmul_smul, ← ofMul_pow, neg_one_sq, ofMul_one, tmul_zero]
  · simp [s]

/-- Over `𝔽₃` the tensor square of the unit group is generated by `(-1) ⊗ (-1)`. Every unit is
`1` or `-1`, so `-1` generates the unit group, and the tensors of generators of two modules
generate their tensor product: Mathlib's `Submodule.map₂_span_span` for the tensor product map,
which sends `⊤ × ⊤` onto everything (`TensorProduct.map₂_mk_top_top_eq_top`). -/
private theorem zmultiples_ofMul_neg_one_tmul_ofMul_neg_one_zmod_three :
    AddSubgroup.zmultiples (ofMul (-1 : (ZMod 3)ˣ) ⊗ₜ[ℤ] ofMul (-1 : (ZMod 3)ˣ)) = ⊤ := by
  have h : Submodule.span ℤ {ofMul (-1 : (ZMod 3)ˣ)} = ⊤ := by
    rw [← Submodule.toAddSubgroup_inj, Submodule.span_singleton_toAddSubgroup_eq_zmultiples,
      Submodule.top_toAddSubgroup, AddSubgroup.eq_top_iff']
    intro a
    obtain ha | ha := (by decide : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1) a.toMul
    · rw [← ofMul_toMul a, ha, ofMul_one]
      exact zero_mem _
    · rw [← ofMul_toMul a, ha]
      exact AddSubgroup.mem_zmultiples _
  have hT := Submodule.map₂_span_span ℤ (TensorProduct.mk ℤ _ _) {ofMul (-1 : (ZMod 3)ˣ)}
    {ofMul (-1 : (ZMod 3)ˣ)}
  rw [h, TensorProduct.map₂_mk_top_top_eq_top, Set.image2_singleton, TensorProduct.mk_apply] at hT
  rw [← Submodule.span_singleton_toAddSubgroup_eq_zmultiples]
  exact Submodule.toAddSubgroup_eq_top.2 hT.symm

/-- Over `𝔽₃` the free abelian group on the exceptional units is infinite cyclic on `[-1]`, and the
tensor square of the unit group is cyclic of order two on the lecture boundary `(-1) ⊗ (-1)` of
`[-1]`. -/
example : AddSubgroup.zmultiples (preBlochReducedRawSymbol (-1 : ZMod 3)) = ⊤ ∧
    addOrderOf (preBlochReducedRawSymbol (-1 : ZMod 3)) = 0 ∧
    lectureBoundary (ZMod 3) (preBlochReducedRawSymbol (-1)) =
      ofMul (-1 : (ZMod 3)ˣ) ⊗ₜ ofMul (-1 : (ZMod 3)ˣ) ∧
    AddSubgroup.zmultiples (lectureBoundary (ZMod 3) (preBlochReducedRawSymbol (-1))) = ⊤ ∧
    addOrderOf (lectureBoundary (ZMod 3) (preBlochReducedRawSymbol (-1))) = 2 := by
  refine ⟨zmultiples_preBlochReducedRawSymbol_neg_one_zmod_three, ?_,
    lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three, ?_,
    addOrderOf_lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three⟩
  · simpa using addOrderOf_nsmul_rawSymbol
      (mem_exceptionalUnits_iff_ne.2 ⟨by decide, by decide⟩ : (-1 : ZMod 3) ∈ _) one_ne_zero
  · rw [lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three]
    exact zmultiples_ofMul_neg_one_tmul_ofMul_neg_one_zmod_three

/-- `B_raw(𝔽₃)` consists of the even multiples of `[-1]`, since `[-1]` generates the free abelian
group on the exceptional units and its lecture boundary has order two. -/
example : lectureKernel (ZMod 3) =
    AddSubgroup.zmultiples (2 • preBlochReducedRawSymbol (-1 : ZMod 3)) := by
  refine le_antisymm (fun α hα => ?_) (AddSubgroup.zmultiples_le_of_mem ?_)
  · obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((AddSubgroup.eq_top_iff' _).1 zmultiples_preBlochReducedRawSymbol_neg_one_zmod_three α)
    rw [mem_lectureKernel, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero,
      addOrderOf_lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three, Nat.cast_ofNat] at hα
    obtain ⟨k, rfl⟩ := hα
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by module⟩
  · rw [mem_lectureKernel, map_nsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1
      (dvd_of_eq addOrderOf_lectureBoundary_preBlochReducedRawSymbol_neg_one_zmod_three)

/-! ### The field with five elements -/

/-- Over `𝔽₅` the five-term element of the pair `(2, 3)` is `[4]`: its five arguments are `2`,
`3`, `3/2 = 4`, `(1 - 1/2)/(1 - 1/3) = 2` and `(1 - 2)/(1 - 3) = 3`. -/
theorem preBlochReducedFiveTerm_two_three_zmod_five :
    preBlochReducedFiveTerm (2 : ZMod 5) 3 = preBlochReducedRawSymbol 4 := by
  have hinv (a b : ZMod 5) (h : a * b = 1) : a⁻¹ʳ = b :=
    Ring.inverse_unit ⟨a, b, h, (mul_comm b a).trans h⟩
  rw [preBlochReducedFiveTerm_def, hinv 2 3 (by decide), hinv 3 2 (by decide),
    hinv (1 - 2) 4 (by decide), hinv (1 - 3) 2 (by decide), (by decide : (3 * 3 : ZMod 5) = 4),
    (by decide : ((1 - 3) * 4 : ZMod 5) = 2), (by decide : ((1 - 2) * 2 : ZMod 5) = 3)]
  abel

/-- Over `𝔽₅` the generator `[4]` lies in the five-term relations, as the five-term element of
the admissible pair `(2, 3)`. -/
theorem preBlochReducedRawSymbol_four_mem_preBlochReducedRelations_zmod_five :
    preBlochReducedRawSymbol (4 : ZMod 5) ∈ preBlochReducedRelations (ZMod 5) :=
  preBlochReducedFiveTerm_two_three_zmod_five ▸
    preBlochReducedFiveTerm_mem_preBlochReducedRelations
      ⟨mem_exceptionalUnits.2 ⟨.of_mul_eq_one 3 (by decide), .of_mul_eq_one 4 (by decide)⟩,
        mem_exceptionalUnits.2 ⟨.of_mul_eq_one 2 (by decide), .of_mul_eq_one 2 (by decide)⟩,
        .of_mul_eq_one 4 (by decide)⟩

/-- Over `𝔽₅` the lecture boundary of `[4]` has order two. It is `2 ⊗ 4 = 2 • (2 ⊗ 2)`, killed by
two since `2⁴ = 1`, and the bilinear form `(a, b) ↦ ℓ(a) ℓ(b)`, with `ℓ : 𝔽₅ˣ → ℤ/4` the
logarithm to the base `2`, takes the value `2` on it. -/
theorem addOrderOf_lectureBoundary_preBlochReducedRawSymbol_four_zmod_five :
    addOrderOf (lectureBoundary (ZMod 5) (preBlochReducedRawSymbol 4)) = 2 := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = 2 := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have hu4 : ((u ^ 2 : (ZMod 5)ˣ) : ZMod 5) = 4 := by rw [Units.val_pow_eq_pow_val, hu]; decide
  rw [← hu4, lectureBoundary_preBlochReducedRawSymbol_coe (v := u) (by rw [hu4, hu]; decide),
    ofMul_pow, tmul_smul]
  let L : ZMod 5 → ZMod 4 := fun z =>
    if z = 2 then 1 else if z = 4 then 2 else if z = 3 then 3 else 0
  have hL : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → L (x * y) = L x + L y := by simp only [L]; decide
  have : Fact (1 < 5) := ⟨by decide⟩
  let ℓ : Additive (ZMod 5)ˣ →+ ZMod 4 :=
    AddMonoidHom.mk' (fun a => L a.toMul) fun a b => hL _ _ a.toMul.ne_zero b.toMul.ne_zero
  -- The form `(a, b) ↦ ℓ(a) ℓ(b)` takes the value `2 • (ℓ 2 * ℓ 2) = 2 ≠ 0` on `2 • (2 ⊗ 2)`.
  refine addOrderOf_eq_prime ?_ (ne_zero_of_map (f := TensorProduct.lift
    ((LinearMap.mul ℤ (ZMod 4)).compl₁₂ ℓ.toIntLinearMap ℓ.toIntLinearMap)) ?_)
  · have hu1 : u ^ (2 * 2) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu]; decide)
    rw [smul_smul, ← tmul_smul, ← ofMul_pow, hu1, ofMul_one, tmul_zero]
  · simp only [map_nsmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, toMul_ofMul, hu, ↓reduceIte,
      LinearMap.mul_apply_apply, mul_one, ℓ, L]
    decide

/-- Over `𝔽₅` the five-term element of the pair `(2, 3)` is `[4]`, whose lecture boundary has order
two, so the five-term relations do not lie in `B_raw(𝔽₅)`. -/
example : preBlochReducedFiveTerm (2 : ZMod 5) 3 = preBlochReducedRawSymbol 4 ∧
    addOrderOf (lectureBoundary (ZMod 5) (preBlochReducedRawSymbol 4)) = 2 ∧
    ¬preBlochReducedRelations (ZMod 5) ≤ lectureKernel (ZMod 5) := by
  refine ⟨preBlochReducedFiveTerm_two_three_zmod_five,
    addOrderOf_lectureBoundary_preBlochReducedRawSymbol_four_zmod_five, fun h => ?_⟩
  have h4 := addOrderOf_lectureBoundary_preBlochReducedRawSymbol_four_zmod_five
  rw [mem_lectureKernel.1 (h preBlochReducedRawSymbol_four_mem_preBlochReducedRelations_zmod_five),
    addOrderOf_zero] at h4
  omega

/-- Over `𝔽₅` the lecture cycle `2 • [4]` lies in the kernel `K_raw` of `B_raw(𝔽₅) → B(𝔽₅)`, and
it has infinite order: `K_raw` is not a torsion group. -/
example : ∃ h : 2 • preBlochReducedRawSymbol (4 : ZMod 5) ∈ lectureKernel (ZMod 5),
    ⟨_, h⟩ ∈ lectureKernel.relations (ZMod 5) ∧
      lectureKernel.toBlochGroup (ZMod 5) ⟨_, h⟩ = 0 ∧
      addOrderOf (2 • preBlochReducedRawSymbol (4 : ZMod 5)) = 0 := by
  have hR := nsmul_mem preBlochReducedRawSymbol_four_mem_preBlochReducedRelations_zmod_five 2
  refine ⟨?_, lectureKernel.mem_relations.2 hR, lectureKernel.toBlochGroup_eq_zero_iff.2 hR,
    addOrderOf_nsmul_rawSymbol
      (mem_exceptionalUnits.2 ⟨.of_mul_eq_one 4 (by decide), .of_mul_eq_one 3 (by decide)⟩)
      two_ne_zero⟩
  rw [mem_lectureKernel, map_nsmul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1
    (dvd_of_eq addOrderOf_lectureBoundary_preBlochReducedRawSymbol_four_zmod_five)

/-! ### The rationals -/

/-- Over `ℚ` the lecture cycle `4 • [-1]` maps to zero in `B(ℚ)` and has infinite order. Its
lecture boundary is `4 • (2 ⊗ (-1)) = 2 ⊗ (-1)⁴ = 0`, and its class `4 • [-1] = 2 • ⟨-1⟩` in
`P(ℚ)` vanishes because over a field with at least four elements every inversion symbol is killed
by two. -/
example : ∃ h : 4 • preBlochReducedRawSymbol (-1 : ℚ) ∈ lectureKernel ℚ,
    lectureKernel.toBlochGroup ℚ ⟨_, h⟩ = 0 ∧
      addOrderOf (4 • preBlochReducedRawSymbol (-1 : ℚ)) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ℚˣ, (u : ℚ) = 2 := ⟨Units.mk0 2 two_ne_zero, rfl⟩
  have hl : lectureBoundary ℚ (preBlochReducedRawSymbol (-1)) = ofMul u ⊗ₜ ofMul (-1 : ℚˣ) := by
    have h := lectureBoundary_preBlochReducedRawSymbol_coe (A := ℚ) (u := -1) (v := u)
      (by rw [hu]; norm_num)
    rwa [Units.val_neg, Units.val_one] at h
  refine ⟨?_, ?_, addOrderOf_nsmul_rawSymbol
    (mem_exceptionalUnits_iff_ne.2 ⟨by norm_num, by norm_num⟩) four_ne_zero⟩
  · rw [mem_lectureKernel, map_nsmul, hl, ← tmul_smul, ← ofMul_pow, Even.neg_one_pow ⟨2, rfl⟩,
      ofMul_one, tmul_zero]
  · rw [← ZeroMemClass.coe_eq_zero, lectureKernel.coe_toBlochGroup, AddSubgroup.coe_mk, map_nsmul,
      preBloch.reducedMk_preBlochReducedRawSymbol]
    have h := two_nsmul_preBlochInvSymbol (F := ℚ) (by simp) (-1)
    rwa [preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv, inv_neg_one, ← two_nsmul,
      smul_smul] at h

/-! ### The lecture obstruction -/

/-- Over `𝔽₂`, `E = 0`, hence also `L = 0`. -/
example : lectureObstruction.boundaries (ZMod 2) = ⊥ :=
  lectureObstruction.boundaries_eq_bot_of_not_four_le_enatCard (by norm_num)

/-- Over `𝔽₃` there is no admissible pair, so `R₅ = 0`; with `E = 0`, every Bloch element is the
image of a lecture cycle. -/
example : preBlochReducedRelations (ZMod 3) = ⊥ ∧ lectureObstruction.boundaries (ZMod 3) = ⊥ ∧
    Function.Surjective (lectureKernel.toBlochGroup (ZMod 3)) := by
  have hW : ∀ x : ZMod 3, x ≠ 0 ∧ x ≠ 1 → x = -1 := by decide
  refine ⟨eq_bot_iff.2 (preBlochReducedRelations_le_iff.2 fun x y h => ?_),
    lectureObstruction.boundaries_eq_bot_of_not_four_le_enatCard (by norm_num),
    lectureKernel.toBlochGroup_surjective_of_not_four_le_enatCard (by norm_num)⟩
  have hx := hW x (mem_exceptionalUnits_iff_ne.1 h.left_mem)
  have hy := hW y (mem_exceptionalUnits_iff_ne.1 h.right_mem)
  exact absurd h.isUnit_sub (by rw [hx, hy, sub_self]; exact not_isUnit_zero)

local instance fact_prime_five_lectureKernelChecks : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `𝔽₅` the lecture cycle `4 • [3]` maps to `4 • [3] = 2 • c`, a generator of
`B(𝔽₅) ≅ ℤ/3`; so `μ` is surjective there, while its kernel contains the lecture cycle `2 • [4]`
of infinite order. -/
example : ∃ h : 4 • preBlochReducedRawSymbol (3 : ZMod 5) ∈ lectureKernel (ZMod 5),
    (lectureKernel.toBlochGroup (ZMod 5) ⟨_, h⟩ : preBloch (ZMod 5)) = 2 • blochC (ZMod 5) ∧
      AddSubgroup.zmultiples (2 • blochC (ZMod 5)) = blochGroup (ZMod 5) := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = 3 := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  have hu4 : u ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu]; decide)
  have hc : blochC (ZMod 5) = 2 • preBlochSymbol 3 := by
    rw [blochC_zmod_five, preBlochSymbol_two_zmod_five]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_lectureKernel, map_nsmul, ← hu,
      lectureBoundary_preBlochReducedRawSymbol_coe (v := u) (by rw [hu]; decide), ← tmul_smul,
      ← ofMul_pow, hu4, ofMul_one, tmul_zero]
  · rw [lectureKernel.coe_toBlochGroup, map_nsmul, preBloch.reducedMk_preBlochReducedRawSymbol, hc,
      smul_smul]
    norm_num
  · -- `c` has order three, so `c = 2 • (2 • c)` and `2 • c` generates `zmultiples c = B(𝔽₅)`.
    have h3 : 3 • blochC (ZMod 5) = 0 := by
      rw [← addOrderOf_blochC_zmod_five, addOrderOf_nsmul_eq_zero]
    have hc4 : 2 • 2 • blochC (ZMod 5) = blochC (ZMod 5) := by
      rw [smul_smul, show 2 * 2 = 3 + 1 from rfl, add_nsmul, h3, zero_add, one_nsmul]
    have hmem := AddSubgroup.nsmul_mem_zmultiples (2 • blochC (ZMod 5)) 2
    rw [hc4] at hmem
    exact blochGroup_zmod_five ▸ le_antisymm
      (AddSubgroup.zmultiples_le_of_mem (nsmul_mem (AddSubgroup.mem_zmultiples _) 2))
      (AddSubgroup.zmultiples_le_of_mem hmem)

end TauCeti.LectureKernelChecks

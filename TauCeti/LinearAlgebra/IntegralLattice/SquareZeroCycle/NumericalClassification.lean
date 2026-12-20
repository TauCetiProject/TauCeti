/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Enriques.NumericalLattice
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Splitting
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

/-!
# Numerical classification of square-zero cycles in rank-ten lattices

For `C : SquareZeroCycle L n` (`n ≥ 1`), this file computes the ranks, evenness, and definiteness
of `M = span ℤ (range D)`, `M^sat`, `E = L.isotropicQuotient δ`, and
`R = C.isotropicQuotientOrthogonal`, treats the full-rank case `n + 1 = rank L`, excludes
`(n, s) = (4, 2)` when `M^sat / ℤδ` is even, and proves that the exact set of pairs `(n, s)` for
rank-ten unimodular lattices with even isotropic quotient is
`{(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (9, 3)}`.
All ten pairs are realized in `U ⊕ E₈(-1)`, and `(4, 2)` is realized in `U ⊕ I₈(-1)`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. (2) 114 (1981).
* H. Sakai, *Rational surfaces associated with affine root systems*, Comm. Math. Phys. 220 (2001).
* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties*, Selecta Math. 30 (2024).
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice.SquareZeroCycle

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

/-! ## Ranks, evenness, and definiteness of cycle sublattices -/

private theorem finrank_range_restrictMap (L : IntegralLattice V) (S : Submodule ℤ L) :
    Module.finrank ℚ (LinearMap.range (L.restrictMap S)) = Module.finrank ℤ S := by
  rw [LinearMap.finrank_range_of_inj (L.restrictMap_injective S),
    ← (L.restrict S).finrank_carrier, (L.restrictCarrierEquiv S).symm.finrank_eq]

/-- The cycle sublattice `M = span ℤ (range D)` has rank `n`. -/
@[simp]
theorem finrank_spanSubmodule : Module.finrank ℤ C.spanSubmodule = n :=
  (Module.finrank_eq_card_basis ((Basis.span C.linearIndependent).map
    (LinearEquiv.ofEq _ _ C.spanSubmodule_def.symm))).trans (ZMod.card n)

/-- The saturation `M^sat` of the cycle sublattice has rank `n`. -/
@[simp]
theorem finrank_saturationSubmodule : Module.finrank ℤ C.saturationSubmodule = n := by
  have he := L.restrictIsometryEquivOfLeSaturation C.spanSubmodule_le_saturationSubmodule
    C.saturationSubmodule_def.le
  rw [(L.restrictCarrierEquiv C.saturationSubmodule).finrank_eq,
    (L.restrict C.saturationSubmodule).finrank_carrier, ← he.toLinearEquiv.finrank_eq,
    ← (L.restrict C.spanSubmodule).finrank_carrier,
    ← (L.restrictCarrierEquiv C.spanSubmodule).finrank_eq, C.finrank_spanSubmodule]

/-- In a nondegenerate lattice, `δ^⊥` has rank one less than `L`. -/
theorem finrank_nullOrthogonal_add_one [L.IsNondegenerate] :
    Module.finrank ℤ C.nullOrthogonal + 1 = Module.finrank ℤ L :=
  C.nullOrthogonal_def ▸ L.finrank_orthogonal_span_singleton_add_one C.nullClass fun h ↦
    C.nullClass_ne_zero <| ((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1
      C.nullClass fun y ↦ by simpa using DFunLike.congr_fun h y

/-- In a nondegenerate lattice, `rank K + n = rank L`. -/
theorem finrank_cycleOrthogonal_add [L.IsNondegenerate] :
    Module.finrank ℤ C.cycleOrthogonal + n = Module.finrank ℤ L := by
  have := L.finiteDimensional
  have hperp := L.form.finrank_orthogonal L.form_nondegenerate
    (LinearMap.range (L.restrictMap C.spanSubmodule))
  rw [← L.range_restrictMap_orthogonal C.spanSubmodule, finrank_range_restrictMap,
    finrank_range_restrictMap, ← C.cycleOrthogonal_def, C.finrank_spanSubmodule,
    ← L.finrank_carrier] at hperp
  have := C.finrank_spanSubmodule ▸ C.spanSubmodule.finrank_le; omega

/-- In a nondegenerate lattice, the projected cycle sublattice `C.isotropicQuotientCycle` in `E`
has rank `n - 1`. -/
@[simp]
theorem finrank_isotropicQuotientCycle [L.IsNondegenerate] :
    Module.finrank ℤ C.isotropicQuotientCycle = n - 1 := by
  let P := L.integralForm.orthogonal (ℤ ∙ C.nullClass)
  let M_in := C.spanSubmodule.comap P.subtype
  let f := (L.isotropicQuotientMap C.nullClass).comp M_in.subtype
  have hrange : LinearMap.range f = C.isotropicQuotientCycle := by
    rw [C.isotropicQuotientCycle_eq_map, LinearMap.range_comp, Submodule.range_subtype]
  have hspan_rank : Module.finrank ℤ M_in = n := by
    have hle : C.spanSubmodule ≤ P := by
      dsimp only [P]; rw [← C.nullOrthogonal_def]; exact C.spanSubmodule_le_nullOrthogonal
    have he := Submodule.equivMapOfInjective P.subtype P.injective_subtype M_in
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle] at he
    exact he.finrank_eq.trans C.finrank_spanSubmodule
  let δ' : M_in := ⟨⟨C.nullClass,
    L.integralForm.self_mem_orthogonal_span_singleton C.integralForm_nullClass_self⟩,
    C.nullClass_mem_spanSubmodule⟩
  have hker : LinearMap.ker f = ℤ ∙ δ' := by
    ext ⟨⟨x, hxP⟩, hxM⟩
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mem_span_singleton, L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (Subtype.ext hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, congrArg (fun z : M_in ↦ (z.val : L)) hk⟩⟩
  have hδne : δ' ≠ 0 := fun h ↦ C.nullClass_ne_zero (congrArg (fun z : M_in ↦ (z.val : L)) h)
  have hker1 : Module.finrank ℤ (ℤ ∙ δ') = 1 := by
    have he := LinearEquiv.ofInjective (LinearMap.toSpanSingleton ℤ M_in δ')
      (smul_left_injective ℤ hδne)
    rw [← LinearMap.span_singleton_eq_range] at he; simpa using he.symm.finrank_eq
  have hrank := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, hrange, hspan_rank, hker, hker1] at hrank; omega

/-- In a nondegenerate lattice, `rank R + (n - 1) = rank E`. -/
theorem finrank_isotropicQuotientOrthogonal_add [L.IsNondegenerate] :
    Module.finrank ℤ C.isotropicQuotientOrthogonal + (n - 1) =
      Module.finrank ℤ (L.isotropicQuotient C.nullClass) := by
  have := (L.isotropicQuotient C.nullClass).finiteDimensional
  have hperp := (L.isotropicQuotient C.nullClass).form.finrank_orthogonal
    (L.isotropicQuotient C.nullClass).form_nondegenerate
    (LinearMap.range ((L.isotropicQuotient C.nullClass).restrictMap C.isotropicQuotientCycle))
  rw [← (L.isotropicQuotient C.nullClass).range_restrictMap_orthogonal C.isotropicQuotientCycle,
    finrank_range_restrictMap, finrank_range_restrictMap,
    ← C.isotropicQuotientOrthogonal_eq_orthogonal, C.finrank_isotropicQuotientCycle,
    ← (L.isotropicQuotient C.nullClass).finrank_carrier] at hperp
  have hle : n - 1 ≤ Module.finrank ℤ (L.isotropicQuotient C.nullClass) :=
    C.finrank_isotropicQuotientCycle ▸ C.isotropicQuotientCycle.finrank_le
  omega

/-- In a nondegenerate lattice, `rank R + n + 1 = rank L`. -/
theorem finrank_isotropicQuotientOrthogonal_add_succ [L.IsNondegenerate] :
    Module.finrank ℤ C.isotropicQuotientOrthogonal + n + 1 = Module.finrank ℤ L := by
  have := C.finrank_isotropicQuotientOrthogonal_add
  have := L.finrank_isotropicQuotient_add_two C.nullClass_ne_zero C.integralForm_nullClass_self
  have : 1 ≤ n := NeZero.pos n; omega

include C in
/-- A square-zero cycle of length `n` in a nondegenerate lattice forces `n + 1 ≤ rank L`. -/
theorem add_one_le_finrank [L.IsNondegenerate] : n + 1 ≤ Module.finrank ℤ L := by
  have := C.finrank_isotropicQuotientOrthogonal_add_succ; omega

include C in
/-- A square-zero cycle in a nondegenerate lattice of rank `10` has length at most `9`. -/
theorem le_nine_of_finrank_eq_ten [L.IsNondegenerate] (hrank : Module.finrank ℤ L = 10) :
    n ≤ 9 := by
  have := C.add_one_le_finrank; omega

/-- If `E = L.isotropicQuotient δ` is even, then `M^sat / ℤδ` is even. -/
theorem isEven_saturatedCycleQuotientLattice_of_isEven_isotropicQuotient
    (heven : (L.isotropicQuotient C.nullClass).IsEven) :
    C.saturatedCycleQuotientLattice.IsEven := by
  refine ((L.isEven_restrict_iff C.saturationSubmodule).mpr fun x ↦ ?_).radicalQuotient
  have hx : (x : L) ∈ L.integralForm.orthogonal (ℤ ∙ C.nullClass) :=
    C.nullOrthogonal_def ▸ C.saturationSubmodule_le_nullOrthogonal x.property
  rw [show L.integralNorm (x : L) = (L.isotropicQuotient C.nullClass).integralNorm
    (L.isotropicQuotientMap C.nullClass ⟨x.val, hx⟩) by
    rw [integralNorm_apply, integralNorm_apply, L.integralForm_restrictRadicalQuotientMap]]
  exact ((L.isotropicQuotient C.nullClass).even_integralNorm_iff _).mpr
    (heven.exists_norm_eq_two_mul _)

/-- If `E = L.isotropicQuotient δ` is even, then the restricted orthogonal complement `R` is
even. -/
theorem isEven_restrict_isotropicQuotientOrthogonal
    (heven : (L.isotropicQuotient C.nullClass).IsEven) :
    ((L.isotropicQuotient C.nullClass).restrict C.isotropicQuotientOrthogonal).IsEven :=
  ((L.isotropicQuotient C.nullClass).isEven_restrict_iff _).mpr fun x ↦
    ((L.isotropicQuotient C.nullClass).even_integralNorm_iff x.val).mpr
      (heven.exists_norm_eq_two_mul x.val)

/-- In a unimodular lattice of positive index `1`, the restricted orthogonal complement `R` is
negative definite. -/
theorem isNegDef_restrict_isotropicQuotientOrthogonal (hL : L.IsUnimodular)
    (hsig : L.sigPos = 1) :
    ((L.isotropicQuotient C.nullClass).restrict C.isotropicQuotientOrthogonal).IsNegDef :=
  (L.isNegDef_isotropicQuotient_of_sigPos_eq_one hL hsig
    C.nullClass_ne_zero C.integralForm_nullClass_self).restrict _
/-! ## Full-rank saturation (`n + 1 = rank L`) -/
/-- When `n + 1 = rank L`, the saturation `M^sat` equals the entire hyperplane `δ^⊥`. -/
theorem saturationSubmodule_eq_nullOrthogonal_of_finrank_eq [L.IsNondegenerate]
    (h : n + 1 = Module.finrank ℤ L) : C.saturationSubmodule = C.nullOrthogonal := by
  refine le_antisymm C.saturationSubmodule_le_nullOrthogonal fun x hx ↦ ?_
  have hle : LinearMap.range (L.restrictMap C.spanSubmodule) ≤
      LinearMap.range (L.restrictMap C.nullOrthogonal) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, L.restrictMap_baseChange_inclusion C.spanSubmodule_le_nullOrthogonal a⟩
  have hrank : Module.finrank ℚ (LinearMap.range (L.restrictMap C.spanSubmodule)) =
      Module.finrank ℚ (LinearMap.range (L.restrictMap C.nullOrthogonal)) := by
    rw [finrank_range_restrictMap, finrank_range_restrictMap, C.finrank_spanSubmodule]
    have := C.finrank_nullOrthogonal_add_one; omega
  have hxmem : (x : V) ∈ LinearMap.range (L.restrictMap C.nullOrthogonal) :=
    ⟨1 ⊗ₜ[ℤ] ⟨x, hx⟩, by simp⟩
  rw [← Submodule.eq_of_le_of_finrank_eq hle hrank] at hxmem
  obtain ⟨a, ha⟩ := hxmem
  obtain ⟨k, hk, s, hs⟩ := L.exists_ne_zero_smul_restrictMap_eq C.spanSubmodule a
  rw [ha] at hs
  refine (C.mem_saturationSubmodule_iff x).mpr ⟨k, hk, (Subtype.ext (by
    simpa only [Submodule.coe_smul, Int.cast_smul_eq_zsmul] using hs) :
    k • x = (s : L)) ▸ s.property⟩

/-- When `n + 1 = rank L`, the projected orthogonal complement `R` is trivial. -/
theorem isotropicQuotientOrthogonal_eq_bot_of_finrank_eq [L.IsNondegenerate]
    (h : n + 1 = Module.finrank ℤ L) : C.isotropicQuotientOrthogonal = ⊥ := by
  have hr : Module.finrank ℤ C.isotropicQuotientOrthogonal = 0 := by
    have := C.finrank_isotropicQuotientOrthogonal_add_succ; omega
  have := (Module.finrank_eq_zero_iff_of_free ℤ C.isotropicQuotientOrthogonal).mp hr
  exact eq_bot_iff.mpr fun x hx ↦
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : C.isotropicQuotientOrthogonal) 0)

/-- When `n + 1 = rank L`, the cycle orthogonal complement is `K = ℤδ`. -/
theorem cycleOrthogonal_eq_span_nullClass_of_finrank_eq [L.IsNondegenerate]
    (h : n + 1 = Module.finrank ℤ L) : C.cycleOrthogonal = ℤ ∙ C.nullClass := by
  refine le_antisymm (fun x hx ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr C.nullClass_mem_cycleOrthogonal)
  have hxP : x ∈ L.integralForm.orthogonal (ℤ ∙ C.nullClass) :=
    C.nullOrthogonal_def ▸ C.cycleOrthogonal_le_nullOrthogonal hx
  have hmem : L.isotropicQuotientMap C.nullClass ⟨x, hxP⟩ ∈ C.isotropicQuotientOrthogonal :=
    C.isotropicQuotientOrthogonal_eq_map ▸ ⟨⟨x, hxP⟩, hx, rfl⟩
  rw [C.isotropicQuotientOrthogonal_eq_bot_of_finrank_eq h, Submodule.mem_bot] at hmem
  exact (L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass ⟨x, hxP⟩).mp hmem

private theorem isUnimodular_radicalQuotient_restrict_of_eq {S T : Submodule ℤ L} (h : S = T)
    (hT : (L.restrict T).radicalQuotient.IsUnimodular) :
    (L.restrict S).radicalQuotient.IsUnimodular := h ▸ hT

/-- When `L` is unimodular and `n + 1 = rank L`, `M^sat / ℤδ` is unimodular. -/
theorem isUnimodular_saturatedCycleQuotientLattice_of_finrank_eq (hL : L.IsUnimodular)
    (h : n + 1 = Module.finrank ℤ L) : C.saturatedCycleQuotientLattice.IsUnimodular := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  exact isUnimodular_radicalQuotient_restrict_of_eq
    ((C.saturationSubmodule_eq_nullOrthogonal_of_finrank_eq h).trans C.nullOrthogonal_def)
    (L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self)

/-- When `L` is unimodular and `n + 1 = rank L`, the saturation index satisfies `s ^ 2 = n`. -/
theorem saturationIndex_sq_eq_of_finrank_eq (hL : L.IsUnimodular)
    (h : n + 1 = Module.finrank ℤ L) : C.saturationIndex ^ 2 = n := by
  have hdisc := C.saturatedCycleQuotientLattice.isUnimodular_iff_discriminant_eq_one.mp
    (C.isUnimodular_saturatedCycleQuotientLattice_of_finrank_eq hL h)
  have hmul := C.discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq
  rwa [hdisc, one_mul] at hmul

/-- A square-zero cycle of length `9` in a unimodular rank-ten lattice has `s = 3`. -/
theorem saturationIndex_eq_three_of_nine {C : SquareZeroCycle L 9} (hL : L.IsUnimodular)
    (hrank : Module.finrank ℤ L = 10) : C.saturationIndex = 3 := by
  have hsq : C.saturationIndex ^ 2 = 9 := C.saturationIndex_sq_eq_of_finrank_eq hL (by omega)
  nlinarith

/-! ## Exclusion of `(n, s) = (4, 2)` for even overlattices -/

private theorem zmod_four_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
private theorem sum_zmod_four (f : ZMod 4 → ℤ) : ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [← (ZMod.finEquiv 4).sum_comp, Fin.sum_univ_four]; rfl
private theorem odd_sq_mod_eight {a : ℤ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := ha; obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact (show (2 * k + 1) ^ 2 = 8 * m + 1 by linarith) ▸ by omega
private theorem exists_two_smul_mem_spanSubmodule_of_saturationIndex_eq_two
    (hs : C.saturationIndex = 2) :
    ∃ x ∈ C.saturationSubmodule, x ∉ C.spanSubmodule ∧ (2 : ℤ) • x ∈ C.spanSubmodule := by
  let M_in := C.spanSubmodule.toAddSubgroup.addSubgroupOf C.saturationSubmodule.toAddSubgroup
  have hcard : Nat.card (C.saturationSubmodule.toAddSubgroup ⧸ M_in) = 2 := by
    rw [← hs, C.saturationIndex_eq_relIndex, AddSubgroup.relIndex, AddSubgroup.index]
  have := Nat.finite_of_card_ne_zero (α := C.saturationSubmodule.toAddSubgroup ⧸ M_in) (by omega)
  have : Nontrivial (C.saturationSubmodule.toAddSubgroup ⧸ M_in) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hq⟩ := exists_ne (0 : C.saturationSubmodule.toAddSubgroup ⧸ M_in)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨x.val, x.property, fun hx ↦ hq ((QuotientAddGroup.eq_zero_iff x).mpr hx), ?_⟩
  have h2q : (2 : ℕ) • (QuotientAddGroup.mk x : C.saturationSubmodule.toAddSubgroup ⧸ M_in) = 0 :=
    hcard ▸ card_nsmul_eq_zero'
  change (2 : ℤ) • x.val ∈ C.spanSubmodule.toAddSubgroup
  exact (natCast_zsmul x.val 2).symm ▸
    AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff ((2 : ℕ) • x)).mp h2q)
private theorem parity_even_of_two_smul_four {C : SquareZeroCycle L 4} {x : L} {c : ZMod 4 → ℤ}
    (hxc : (2 : ℤ) • x = ∑ i : ZMod 4, c i • C.comp i) : Even (c 0 + c 2) ∧ Even (c 1 + c 3) := by
  have hpair (j : ZMod 4) : 2 * L.integralForm x (C.comp j) = -2 * c j + c (j + 1) + c (j - 1) := by
    have h := congrArg (fun v ↦ L.integralForm v (C.comp j)) hxc
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply] at h
    rw [h]; simp_rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, C.integralForm_comp,
      sum_zmod_four]
    rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
      simp only [show (0 + 1 : ZMod 4) = 1 by decide, show (0 - 1 : ZMod 4) = 3 by decide,
        show (1 + 1 : ZMod 4) = 2 by decide, show (1 - 1 : ZMod 4) = 0 by decide,
        show (2 + 1 : ZMod 4) = 3 by decide, show (2 - 1 : ZMod 4) = 1 by decide,
        show (3 + 1 : ZMod 4) = 0 by decide, show (3 - 1 : ZMod 4) = 2 by decide,
        show ∀ a b : ZMod 4, a = b ↔ a.val = b.val from
          fun _ _ ↦ (ZMod.val_injective 4).eq_iff.symm, ZMod.val_zero,
        show (1 : ZMod 4).val = 1 by decide, show (2 : ZMod 4).val = 2 by decide,
        show (3 : ZMod 4).val = 3 by decide, ↓reduceIte] <;> norm_num <;> ring
  have h1 := hpair 1; have h0 := hpair 0
  rw [show (1 + 1 : ZMod 4) = 2 by decide, show (1 - 1 : ZMod 4) = 0 by decide] at h1
  rw [show (0 + 1 : ZMod 4) = 1 by decide, show (0 - 1 : ZMod 4) = 3 by decide] at h0
  exact ⟨⟨L.integralForm x (C.comp 1) + c 1, by linarith⟩,
    ⟨L.integralForm x (C.comp 0) + c 0, by linarith⟩⟩
private theorem parity_diff_of_four {C : SquareZeroCycle L 4} {x : L} {c : ZMod 4 → ℤ}
    (hx_not : x ∉ C.spanSubmodule) (hxc : (2 : ℤ) • x = ∑ i : ZMod 4, c i • C.comp i) :
    ∀ i : ZMod 4, Odd (c i - c (i - 1)) := by
  obtain ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ := parity_even_of_two_smul_four hxc
  have hsub (i : ZMod 4) (h : (c 0 + c 1) % 2 = 1) : Odd (c i - c (i - 1)) :=
    Int.odd_iff.mpr <| by rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
      simp only [show (0 - 1 : ZMod 4) = 3 by decide, show (1 - 1 : ZMod 4) = 0 by decide,
        show (2 - 1 : ZMod 4) = 1 by decide, show (3 - 1 : ZMod 4) = 2 by decide] <;> omega
  rcases Int.even_or_odd (c 0) with ⟨a0, ha0⟩ | ⟨a0, ha0⟩ <;>
  rcases Int.even_or_odd (c 1) with ⟨a1, ha1⟩ | ⟨a1, ha1⟩
  · exfalso; let a : ZMod 4 → ℤ := ![a0, a1, b0 - a0, b1 - a1]
    have hc2 (i : ZMod 4) : c i = 2 * a i := by
      rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> simp [a] <;> linarith
    have hx_eq : x = ∑ i : ZMod 4, a i • C.comp i :=
      smul_right_injective L (by decide : (2 : ℤ) ≠ 0) <|
        show (2 : ℤ) • x = (2 : ℤ) • ∑ i : ZMod 4, a i • C.comp i by
          rw [hxc, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hc2 i, mul_smul]
    exact hx_not (hx_eq ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (C.comp_mem_spanSubmodule i))
  · exact fun i ↦ hsub i (by omega)
  · exact fun i ↦ hsub i (by omega)
  · exfalso; let a : ZMod 4 → ℤ := ![a0, a1, b0 - a0 - 1, b1 - a1 - 1]
    have hc2 (i : ZMod 4) : c i = 2 * a i + 1 := by
      rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> simp [a] <;> linarith
    obtain ⟨f, hf⟩ := isPrimitive_def.mp C.isPrimitive_nullClass
    have hδ : C.nullClass = (2 : ℤ) • (x - ∑ i : ZMod 4, a i • C.comp i) := by
      have h : (2 : ℤ) • x = (2 : ℤ) • (∑ i : ZMod 4, a i • C.comp i) + C.nullClass := by
        rw [hxc, C.nullClass_def, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hc2 i, add_smul, one_smul, mul_smul]
      rw [smul_sub]; exact eq_sub_of_add_eq' h.symm
    have h2 : (2 : ℤ) * f (x - ∑ i : ZMod 4, a i • C.comp i) = 1 := by
      rw [← hf, hδ, map_zsmul, smul_eq_mul]
    omega

/-- For a square-zero cycle of length `4` whose saturated quotient `M^sat / ℤδ` is even,
the saturation index must be `1`. -/
theorem saturationIndex_eq_one_of_four_of_isEven {C : SquareZeroCycle L 4}
    (heven : C.saturatedCycleQuotientLattice.IsEven) : C.saturationIndex = 1 := by
  have hle : C.saturationIndex ≤ 2 := by
    nlinarith [Nat.le_of_dvd (by decide) C.saturationIndex_sq_dvd, C.saturationIndex_pos]
  by_contra hne
  have hs : C.saturationIndex = 2 := by have := C.saturationIndex_pos; omega
  obtain ⟨x, hxsat, hxnot, h2x⟩ := C.exists_two_smul_mem_spanSubmodule_of_saturationIndex_eq_two hs
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (C.spanSubmodule_def ▸ h2x)
  have hpar := parity_diff_of_four hxnot hc.symm
  have h4norm : 4 * L.integralNorm x = -∑ i : ZMod 4, (c i - c (i - 1)) ^ 2 := by
    have h := congrArg (fun v ↦ L.integralForm v v) hc.symm
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← integralNorm_apply, C.integralForm_sum_smul_comp_self] at h
    linarith
  have hmod : (∑ i : ZMod 4, (c i - c (i - 1)) ^ 2) % 8 = 4 := by
    rw [sum_zmod_four]
    have := odd_sq_mod_eight (hpar 0); have := odd_sq_mod_eight (hpar 1)
    have := odd_sq_mod_eight (hpar 2); have := odd_sq_mod_eight (hpar 3); omega
  obtain ⟨m, hm⟩ : Even (L.integralNorm x) := by
    have he := (C.saturatedCycleQuotientLattice.even_integralNorm_iff
      (C.toSaturatedCycleQuotient ⟨x, hxsat⟩)).mpr (heven.exists_norm_eq_two_mul _)
    simpa only [integralNorm_apply, L.integralForm_restrictRadicalQuotientMap] using he
  omega

/-- For a square-zero cycle of length `4` in a lattice with even isotropic quotient,
the saturation index must be `1`. -/
theorem saturationIndex_eq_one_of_four_of_isEven_isotropicQuotient {C : SquareZeroCycle L 4}
    (heven : (L.isotropicQuotient C.nullClass).IsEven) : C.saturationIndex = 1 :=
  C.saturationIndex_eq_one_of_four_of_isEven
    (C.isEven_saturatedCycleQuotientLattice_of_isEven_isotropicQuotient heven)

/-! ## The ten numerical pairs and exhaustion -/

/-- The ten pairs `(n, s)` of boundary component count and saturation index for square-zero
cycles in unimodular rank-ten lattices with even isotropic quotient. -/
def multiplicativeNumericalPairs : Finset (ℕ × ℕ) :=
  {(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (9, 3)}

/-- There are exactly ten numerical pairs in `multiplicativeNumericalPairs`. -/
@[simp] theorem card_multiplicativeNumericalPairs : multiplicativeNumericalPairs.card = 10 := by
  decide

/-- Every square-zero cycle in a unimodular rank-ten lattice with even isotropic quotient has
`(n, s) ∈ multiplicativeNumericalPairs`. -/
theorem mem_multiplicativeNumericalPairs (hL : L.IsUnimodular) (hrank : Module.finrank ℤ L = 10)
    (heven : (L.isotropicQuotient C.nullClass).IsEven) :
    (n, C.saturationIndex) ∈ multiplicativeNumericalPairs := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hn1 := NeZero.pos n; have hn9 := C.le_nine_of_finrank_eq_ten hrank
  have hspos := C.saturationIndex_pos; have hdvd := C.saturationIndex_sq_dvd
  have hle : C.saturationIndex ^ 2 ≤ n := Nat.le_of_dvd hn1 hdvd
  have hs12 : n ≤ 8 → C.saturationIndex = 1 ∨ C.saturationIndex = 2 := fun _ ↦ by
    have : C.saturationIndex ≤ 2 := by nlinarith
    omega
  by_cases h3 : n ≤ 3
  · rw [show C.saturationIndex = 1 by nlinarith]; interval_cases n <;> decide
  · by_cases h4 : n = 4
    · subst h4; simp [multiplicativeNumericalPairs,
        C.saturationIndex_eq_one_of_four_of_isEven_isotropicQuotient heven]
    · by_cases h9 : n = 9
      · subst h9; simp [multiplicativeNumericalPairs, C.saturationIndex_eq_three_of_nine hL hrank]
      · rcases hs12 (by omega) with hs | hs
        · rw [hs]; interval_cases n <;> first | contradiction | decide
        · rw [hs] at hdvd ⊢; interval_cases n <;>
            first | contradiction | (norm_num at hdvd; done) | decide

/-- Variant of `mem_multiplicativeNumericalPairs` when `δ` is characteristic in `L`. -/
theorem mem_multiplicativeNumericalPairs_of_isCharacteristicVector (hL : L.IsUnimodular)
    (hrank : Module.finrank ℤ L = 10) (hchar : L.IsCharacteristicVector C.nullClass) :
    (n, C.saturationIndex) ∈ multiplicativeNumericalPairs :=
  C.mem_multiplicativeNumericalPairs hL hrank
    (L.isEven_isotropicQuotient_of_isCharacteristicVector hchar)

/-! ## Realization of all ten pairs in `U ⊕ E₈(-1)` and sharpness counterexample -/

section Realization

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

private def IsAChain (M : IntegralLattice W) {m : ℕ} (β : Fin m → M) : Prop :=
  ∀ i j : Fin m, M.integralForm (β i) (β j) =
    if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

private theorem chain_sum_pair {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsAChain M β) (k : Fin m) : M.integralForm (β k) (∑ l : Fin m, β l) =
      2 - (if k.val + 1 < m then 1 else 0) - (if 0 < k.val then 1 else 0) := by
  rw [map_sum]; simp_rw [hβ k]
  have hsplit (l : Fin m) :
      (if k = l then (2 : ℤ) else if k.val + 1 = l.val ∨ l.val + 1 = k.val then -1 else 0) =
        (if k = l then 2 else 0) + (if k.val + 1 = l.val then -1 else 0) +
          (if l.val + 1 = k.val then -1 else 0) := by
    by_cases h1 : k = l <;> by_cases h2 : k.val + 1 = l.val <;>
      by_cases h3 : l.val + 1 = k.val <;> simp [h1, h2, h3] <;> omega
  have hsingle (p : Fin m → Prop) [DecidablePred p] (c : Prop) [Decidable c]
      (f : c → Fin m) (hf : ∀ h l, p l ↔ l = f h) (hno : ¬c → ∀ l, ¬p l) :
      ∑ l : Fin m, (if p l then (-1 : ℤ) else 0) = if c then -1 else 0 := by
    split_ifs with h
    · simp_rw [hf h]; simp
    · exact Finset.sum_eq_zero fun l _ ↦ by simp [hno h l]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show ∑ l : Fin m, (if k = l then (2 : ℤ) else 0) = 2 by simp,
    hsingle _ (k.val + 1 < m) (fun h ↦ ⟨k.val + 1, h⟩) (fun _ _ ↦ by simp [Fin.ext_iff, eq_comm])
      (fun h l ↦ by have := l.isLt; omega),
    hsingle _ (0 < k.val) (fun h ↦ ⟨k.val - 1, by have := k.isLt; omega⟩)
      (fun h l ↦ by simp [Fin.ext_iff]; omega) (fun h l ↦ by omega)]
  split_ifs <;> ring
private theorem chain_sum_self {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsAChain M β) :
    M.integralForm (∑ k : Fin m, β k) (∑ k : Fin m, β k) = if m = 0 then 0 else 2 := by
  rw [map_sum]
  simp_rw [show ∀ k : Fin m, M.integralForm (∑ l, β l) (β k) = M.integralForm (β k) (∑ l, β l) from
    fun _ ↦ M.isSymm_integralForm.eq _ _, chain_sum_pair hβ, Finset.sum_sub_distrib]
  by_cases hm : m = 0
  · subst hm; simp
  · have hcnt (p : Fin m → Prop) [DecidablePred p] (k₀ : Fin m) (hp : ∀ k, p k ↔ k ≠ k₀) :
        ∑ k : Fin m, (if p k then (1 : ℤ) else 0) = (m : ℤ) - 1 := by
      simp_rw [show ∀ k, (if p k then (1 : ℤ) else 0) = if k = k₀ then 0 else 1 from
        fun k ↦ by by_cases h : k = k₀ <;> simp [hp, h]]
      simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]; omega
    rw [hcnt _ ⟨m - 1, by omega⟩ fun k ↦ by have := k.isLt; simp [Fin.ext_iff]; omega,
      hcnt _ ⟨0, by omega⟩ fun k ↦ by simp [Fin.ext_iff]; omega]
    simp only [hm, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
private noncomputable def negChainComp (M : IntegralLattice W) (n : ℕ)
    (β : Fin (n - 1) → M) (i : ZMod n) : hyperbolicPlane.orthogonalSum (-M) :=
  if h : i.val < n - 1 then orthogonalSumInr hyperbolicPlane (-M) (β ⟨i.val, h⟩)
  else orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) +
    orthogonalSumInr hyperbolicPlane (-M) (-(∑ k : Fin (n - 1), β k))
private theorem negChainComp_integralForm_lt_last {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) {i j : ZMod n} (hi : i.val < n - 1) :
    (hyperbolicPlane.orthogonalSum (-M)).integralForm (negChainComp M n β i) (negChainComp M n β j)
      = -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0) := by
  have hn : 1 ≤ n := NeZero.pos n; have := i.val_lt; have := j.val_lt
  have hsucc (a b : ZMod n) (ha : a.val < n - 1) : b = a + 1 ↔ b.val = a.val + 1 := by
    rw [← (ZMod.val_injective n).eq_iff, ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : a.val + 1 < n)]
  by_cases hj : j.val < n - 1
  · simp only [negChainComp, hi, hj, ↓reduceDIte, integralForm_orthogonalSum, orthogonalSumFst_inr,
      orthogonalSumSnd_inr, map_zero, zero_add, integralForm_neg_apply, hβ ⟨i.val, hi⟩ ⟨j.val, hj⟩,
      show (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j by
        rw [Fin.ext_iff, (ZMod.val_injective n).eq_iff],
      hsucc i j hi, show j = i - 1 ↔ i.val = j.val + 1 by
        rw [eq_sub_iff_add_eq, eq_comm]; exact hsucc j i hj]
    by_cases h1 : i = j <;> simp only [h1, ↓reduceIte] <;> split_ifs <;> omega
  · have hmod : (n - 1 + 1 % n) % n = 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.sub_add_cancel hn, Nat.mod_self]
    simp only [negChainComp, hi, hj, ↓reduceDIte, integralForm_orthogonalSum, map_add,
      orthogonalSumFst_inl, orthogonalSumFst_inr, orthogonalSumSnd_inl, orthogonalSumSnd_inr,
      add_zero, zero_add, map_zero, LinearMap.zero_apply, map_neg, integralForm_neg_apply, neg_neg,
      chain_sum_pair hβ, show i ≠ j from fun h ↦ by subst h; omega, ↓reduceIte,
      show j = i + 1 ↔ i.val + 1 = n - 1 by rw [hsucc i j hi, show j.val = n - 1 by omega, eq_comm],
      show j = i - 1 ↔ i.val = 0 by
        rw [eq_sub_iff_add_eq, ← (ZMod.val_injective n).eq_iff, ZMod.val_add,
          show j.val = n - 1 by omega, ZMod.val_one_eq_one_mod, hmod, eq_comm]]
    split_ifs <;> omega
private theorem negChainComp_integralForm {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) (i j : ZMod n) :
    (hyperbolicPlane.orthogonalSum (-M)).integralForm (negChainComp M n β i) (negChainComp M n β j)
      = -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0) := by
  by_cases hi : i.val < n - 1
  · exact negChainComp_integralForm_lt_last hβ hi
  · by_cases hj : j.val < n - 1
    · rw [(hyperbolicPlane.orthogonalSum (-M)).isSymm_integralForm.eq,
        negChainComp_integralForm_lt_last hβ hj]
      simp only [show (j = i) ↔ (i = j) from eq_comm,
        show (i = j + 1) ↔ (j = i - 1) by rw [eq_sub_iff_add_eq, eq_comm],
        show (i = j - 1) ↔ (j = i + 1) by rw [eq_sub_iff_add_eq, eq_comm]]; ring
    · have := i.val_lt; have := j.val_lt
      have heq : i = j := ZMod.val_injective n (by omega); subst heq
      have h00 : hyperbolicPlane.integralForm (hyperbolicPlaneBasis 0) (hyperbolicPlaneBasis 0) =
          0 := by rw [integralForm_hyperbolicPlaneBasis_apply]; decide
      rw [show (hyperbolicPlane.orthogonalSum (-M)).integralForm (negChainComp M n β i)
          (negChainComp M n β i) = if n - 1 = 0 then 0 else -2 by
        simp only [negChainComp, hi, ↓reduceDIte, integralForm_orthogonalSum, map_add,
          LinearMap.add_apply, orthogonalSumFst_inl, orthogonalSumFst_inr, orthogonalSumSnd_inl,
          orthogonalSumSnd_inr, zero_add, map_neg, LinearMap.neg_apply,
          integralForm_neg_apply, h00, chain_sum_self hβ]; split_ifs <;> norm_num]
      by_cases h1 : n = 1
      · subst h1; have hp : i = i + 1 := Subsingleton.elim _ _
        have hm : i = i - 1 := Subsingleton.elim _ _
        simp only [Nat.sub_self, ↓reduceIte, ← hp, ← hm]; norm_num
      · have hne1 : (1 : ZMod n) ≠ 0 := fun h ↦ by
          have hv := congrArg ZMod.val h
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
        simp [show n - 1 ≠ 0 by omega,
          show i ≠ i + 1 from fun h ↦ hne1 (by simpa using congrArg (· - i) h.symm),
          show i ≠ i - 1 from fun h ↦ hne1 (by simpa using congrArg (i - ·) h.symm)]
private theorem negChainComp_isPrimitive_sum (M : IntegralLattice W) (n : ℕ) [NeZero n]
    (β : Fin (n - 1) → M) : IsPrimitive (∑ i : ZMod n, negChainComp M n β i) := by
  have hn : 1 ≤ n := NeZero.pos n; have hcast : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hsum : ∑ i : ZMod n, negChainComp M n β i =
      orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) := by
    rw [← (ZMod.finEquiv n).toEquiv.sum_comp]
    change ∑ i : Fin n, negChainComp M n β (ZMod.finEquiv n i) = _
    rw [(Equiv.sum_comp (finCongr hcast.symm) _).symm]
    change ∑ k : Fin ((n - 1) + 1),
      negChainComp M n β (ZMod.finEquiv n (Fin.cast hcast.symm k)) = _
    rw [Fin.sum_univ_castSucc, show ∑ k : Fin (n - 1),
        negChainComp M n β (ZMod.finEquiv n (Fin.cast hcast.symm k.castSucc)) =
        orthogonalSumInr hyperbolicPlane (-M) (∑ k : Fin (n - 1), β k) by
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hv : (ZMod.finEquiv n (Fin.cast hcast.symm k.castSucc)).val = k.val := by
        simpa using ZMod.val_natCast_of_lt (a := k.val) (n := n) (by have := k.isLt; omega)
      simp only [negChainComp, hv, k.isLt, ↓reduceDIte]]
    have hlast : (ZMod.finEquiv n (Fin.cast hcast.symm (Fin.last (n - 1)))).val = n - 1 := by
      simp
    simp only [negChainComp, hlast, lt_self_iff_false, ↓reduceDIte, map_neg]; abel
  rw [hsum]; exact isPrimitive_def.mpr
    ⟨(hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane (-M)), by
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]⟩
private noncomputable def ofNegativeChain {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) :
    SquareZeroCycle (hyperbolicPlane.orthogonalSum (-M)) n :=
  ⟨negChainComp M n β, negChainComp_integralForm hβ, negChainComp_isPrimitive_sum M n β⟩
private theorem mem_spanSubmodule_ofNegativeChain_mp {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β)
    {x : hyperbolicPlane.orthogonalSum (-M)} (hx : x ∈ (ofNegativeChain hβ).spanSubmodule) :
    (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) x) = 0 ∧
      (orthogonalSumSnd hyperbolicPlane (-M) x : W) ∈
        (Submodule.span ℤ (Set.range β)).map M.carrier.subtype := by
  refine Submodule.span_induction
    (p := fun a _ ↦ (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) a) = 0 ∧
      (orthogonalSumSnd hyperbolicPlane (-M) a : W) ∈
        (Submodule.span ℤ (Set.range β)).map M.carrier.subtype) ?_ ⟨by simp, by simp⟩
    (fun _ _ _ _ ha hb ↦ ⟨by rw [map_add, map_add, ha.1, hb.1, add_zero],
      by rw [map_add, Submodule.coe_add]; exact add_mem ha.2 hb.2⟩)
    (fun r _ _ ha ↦ ⟨by rw [map_zsmul, map_zsmul, ha.1, smul_zero],
      by rw [map_zsmul, Submodule.coe_smul]; exact Submodule.smul_mem _ r ha.2⟩)
    (spanSubmodule_def (ofNegativeChain hβ) ▸ hx)
  rintro _ ⟨i, rfl⟩; dsimp only [ofNegativeChain, negChainComp]
  by_cases hi : i.val < n - 1
  · simp only [hi, ↓reduceDIte, orthogonalSumFst_inr, map_zero, orthogonalSumSnd_inr, true_and]
    exact ⟨β ⟨i.val, hi⟩, Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩, rfl⟩
  · simp only [hi, ↓reduceDIte, map_add, orthogonalSumFst_inl, orthogonalSumFst_inr,
      orthogonalSumSnd_inl, orthogonalSumSnd_inr, add_zero, zero_add, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), true_and]
    exact ⟨-(∑ k, β k), neg_mem (Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩), rfl⟩
private theorem mem_spanSubmodule_ofNegativeChain_mpr {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) {x : hyperbolicPlane.orthogonalSum (-M)}
    (h1 : (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) x) = 0)
    (h2 : (orthogonalSumSnd hyperbolicPlane (-M) x : W) ∈
      (Submodule.span ℤ (Set.range β)).map M.carrier.subtype) :
    x ∈ (ofNegativeChain hβ).spanSubmodule := by
  have hn : 1 ≤ n := NeZero.pos n; let last : ZMod n := (n - 1 : ℕ)
  have hlast : last.val = n - 1 := ZMod.val_natCast_of_lt (by omega)
  let c0 := (hyperbolicPlaneBasis.coord 0) (orthogonalSumFst hyperbolicPlane (-M) x)
  have hfst : orthogonalSumFst hyperbolicPlane (-M) x = c0 • hyperbolicPlaneBasis 0 := by
    have h := hyperbolicPlaneBasis.sum_repr (orthogonalSumFst hyperbolicPlane (-M) x)
    rw [Fin.sum_univ_two, show hyperbolicPlaneBasis.repr (orthogonalSumFst _ _ x) 1 = 0 by
      simpa [Module.Basis.coord_apply] using h1, zero_smul, add_zero] at h
    simpa [c0, Module.Basis.coord_apply] using h.symm
  obtain ⟨y, hy, hyx⟩ := h2; obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  have hx_eq : x = c0 • (ofNegativeChain hβ).comp last +
      ∑ k : Fin (n - 1), (b k + c0) • (ofNegativeChain hβ).comp (k.val : ZMod n) := by
    apply (orthogonalSumCarrierEquiv hyperbolicPlane (-M)).injective
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [← orthogonalSumFst_apply hyperbolicPlane (-M) x,
        ← orthogonalSumFst_apply hyperbolicPlane (-M)]
      simp only [map_add, map_zsmul, map_sum, ofNegativeChain, negChainComp, hlast,
        lt_self_iff_false, ↓reduceDIte, orthogonalSumFst_inl, orthogonalSumFst_inr, add_zero, hfst]
      rw [Finset.sum_eq_zero fun k _ ↦ by
        simp [ZMod.val_natCast_of_lt (by omega : k.val < n), k.isLt], add_zero]
    · rw [← orthogonalSumSnd_apply hyperbolicPlane (-M) x,
        ← orthogonalSumSnd_apply hyperbolicPlane (-M)]
      have hcomp (k : Fin (n - 1)) : (orthogonalSumSnd hyperbolicPlane (-M)
          ((ofNegativeChain hβ).comp (k.val : ZMod n)) : W) = (β k : W) := by
        simp [ofNegativeChain, negChainComp, ZMod.val_natCast_of_lt (by omega : k.val < n), k.isLt]
      have hbW : ∑ k : Fin (n - 1), b k • (β k : W) =
          (orthogonalSumSnd hyperbolicPlane (-M) x : W) := by
        have := congrArg Subtype.val hb
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this; exact this.trans hyx
      simp only [map_add, map_zsmul, map_sum, Submodule.coe_add, Submodule.coe_smul,
        Submodule.coe_sum]; simp_rw [hcomp]
      rw [show (ofNegativeChain hβ).comp last =
        orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) +
          orthogonalSumInr hyperbolicPlane (-M) (-(∑ k : Fin (n - 1), β k)) by
          simp only [ofNegativeChain, negChainComp, hlast, lt_self_iff_false, ↓reduceDIte]]
      simp only [map_add, orthogonalSumSnd_inl, orthogonalSumSnd_inr, zero_add, Submodule.coe_neg,
        Submodule.coe_sum, smul_neg, ← hbW]
      simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; abel
  exact hx_eq ▸ add_mem (Submodule.smul_mem _ _ (comp_mem_spanSubmodule _ _))
    (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (comp_mem_spanSubmodule _ _))

private theorem saturationIndex_ofNegativeChain_eq_one {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β)
    (hsat : ∀ (k : ℤ) (y : M), k ≠ 0 → k • y ∈ Submodule.span ℤ (Set.range β) →
      y ∈ Submodule.span ℤ (Set.range β)) : (ofNegativeChain hβ).saturationIndex = 1 := by
  let C := ofNegativeChain hβ
  have heq : C.saturationSubmodule = C.spanSubmodule := le_antisymm (fun x hx ↦ by
    obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff x).mp hx
    obtain ⟨h1, z, hz, hzy⟩ := mem_spanSubmodule_ofNegativeChain_mp hβ hkx
    refine mem_spanSubmodule_ofNegativeChain_mpr hβ
      ((mul_eq_zero.mp (by simpa [map_zsmul, zsmul_eq_mul] using h1)).resolve_left hk) ?_
    let y : M := ⟨(orthogonalSumSnd hyperbolicPlane (-M) x : W),
      (orthogonalSumSnd hyperbolicPlane (-M) x).property⟩
    have hky : k • y = z := Subtype.ext (by
      have := hzy.symm; simp only [map_zsmul, Submodule.coe_smul] at this; exact this)
    exact ⟨y, hsat k y hk (hky ▸ hz), rfl⟩) C.spanSubmodule_le_saturationSubmodule
  rw [C.saturationIndex_eq_relIndex, heq, AddSubgroup.relIndex_self]
private theorem saturationIndex_ofNegativeChain_eq_two {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) (hn : n < 9) {y : M}
    (hy : y ∉ Submodule.span ℤ (Set.range β)) (h2y : (2 : ℤ) • y ∈ Submodule.span ℤ (Set.range β)) :
    (ofNegativeChain hβ).saturationIndex = 2 := by
  let C := ofNegativeChain hβ
  have hne1 : C.saturationIndex ≠ 1 := fun h1 ↦ by
    let x := orthogonalSumInr hyperbolicPlane (-M) y
    have hxsat : x ∈ C.saturationSubmodule := (C.mem_saturationSubmodule_iff x).mpr
      ⟨2, by decide, mem_spanSubmodule_ofNegativeChain_mpr hβ (by simp [x])
        ⟨(2 : ℤ) • y, h2y, by simp [x]⟩⟩
    obtain ⟨_, z, hz, hzy⟩ := mem_spanSubmodule_ofNegativeChain_mp hβ
      (AddSubgroup.relIndex_eq_one.mp (C.saturationIndex_eq_relIndex.symm.trans h1) hxsat)
    exact hy ((Subtype.ext (by simpa [x] using hzy : (z : W) = (y : W))) ▸ hz)
  have hle : C.saturationIndex ^ 2 ≤ n := Nat.le_of_dvd (NeZero.pos n) C.saturationIndex_sq_dvd
  have hpos := C.saturationIndex_pos; dsimp only [C] at hne1 hle hpos
  have : (ofNegativeChain hβ).saturationIndex ≤ 2 := by nlinarith
  omega
private def e8ChainIdx : Fin 7 → Fin 8 := ![0, 2, 3, 4, 5, 6, 7]
private theorem e8Chain_pairing (i j : Fin 7) :
    CartanMatrix.E 8 (e8ChainIdx i) (e8ChainIdx j) =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  revert i j; decide
private theorem exists_enriques_cycle_one (n : ℕ) [NeZero n] (hn : n ≤ 8) :
    ∃ C : SquareZeroCycle enriquesNumericalLattice n, C.saturationIndex = 1 := by
  rw [enriquesNumericalLattice_def]
  let β : Fin (n - 1) → typeE₈RootLattice :=
    fun k ↦ typeE₈SimpleRootBasis (e8ChainIdx ⟨k.val, by omega⟩)
  have hinj : Function.Injective e8ChainIdx := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [e8ChainIdx] at h ⊢
  have hβ : IsAChain typeE₈RootLattice β := fun i j ↦ by
    simp only [β, integralForm_typeE₈SimpleRootBasis]
    rw [e8Chain_pairing ⟨i.val, by omega⟩ ⟨j.val, by omega⟩]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show (⟨i.val, by omega⟩ : Fin 7) ≠ ⟨j.val, by omega⟩ from
        fun e ↦ h (Fin.ext (congrArg (Fin.val (n := 7)) e))]
  have hrepr (f : Fin (n - 1) → ℤ) (j : Fin 8) :
      typeE₈SimpleRootBasis.coord j (∑ l : Fin (n - 1), f l • β l) =
        ∑ l : Fin (n - 1), f l * (if e8ChainIdx ⟨l.val, by omega⟩ = j then 1 else 0) := by
    simp only [map_sum, map_zsmul, smul_eq_mul, β, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, eq_comm]
  refine ⟨ofNegativeChain hβ, saturationIndex_ofNegativeChain_eq_one hβ fun k y hk hky ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hky
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    ⟨fun l ↦ typeE₈SimpleRootBasis.coord (e8ChainIdx ⟨l.val, by omega⟩) y, ?_⟩
  apply typeE₈SimpleRootBasis.repr.injective; ext j
  change typeE₈SimpleRootBasis.coord j _ = typeE₈SimpleRootBasis.coord j y; rw [hrepr]
  by_cases hj : ∃ l₀ : Fin (n - 1), e8ChainIdx ⟨l₀.val, by omega⟩ = j
  · obtain ⟨l₀, rfl⟩ := hj
    refine (Finset.sum_eq_single l₀ (fun l _ hl ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ l₀) h)).trans (by simp)
    rw [ite_eq_right_iff.mpr fun e ↦
      absurd (Fin.ext (congrArg (Fin.val (n := 7)) (hinj e)) : l = l₀) hl, mul_zero]
  · have hz : ∀ l : Fin (n - 1), e8ChainIdx ⟨l.val, by omega⟩ ≠ j := fun l e ↦ hj ⟨l, e⟩
    have h := congrArg (typeE₈SimpleRootBasis.coord j) hc
    rw [hrepr, map_zsmul, smul_eq_mul, Finset.sum_eq_zero fun l _ ↦ by simp [hz l]] at h
    rw [(mul_eq_zero.mp h.symm).resolve_left hk]
    exact Finset.sum_eq_zero fun l _ ↦ by simp [hz l]
private def a7PrimeE8Coords : Fin 7 → Fin 8 → ℤ :=
  ![![-2, -2, -3, -4, -3, -2, -1, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0]]
private def a8E8Coords : Fin 8 → Fin 8 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1], ![-2, -3, -4, -6, -5, -4, -3, -2]]
private theorem finrank_enriquesNumericalLattice : Module.finrank ℤ enriquesNumericalLattice = 10 :=
  by
    have hsig := signature_enriquesNumericalLattice
    have hsum := enriquesNumericalLattice.signature_sum_eq_finrank
    rw [← enriquesNumericalLattice.finrank_carrier] at hsum
    simp only [signature, Prod.mk.injEq] at hsig; omega
private theorem exists_enriques_cycle_eight_two :
    ∃ C : SquareZeroCycle enriquesNumericalLattice 8, C.saturationIndex = 2 := by
  rw [enriquesNumericalLattice_def]
  let β : Fin 7 → typeE₈RootLattice := fun k ↦ typeE₈CoordinateEquiv (a7PrimeE8Coords k)
  have hβ : IsAChain typeE₈RootLattice β := fun i j ↦ by
    simp only [β, integralForm_typeE₈CoordinateEquiv]; revert i j; decide
  let y : typeE₈RootLattice := typeE₈CoordinateEquiv (Pi.single 1 1)
  refine ⟨ofNegativeChain hβ, saturationIndex_ofNegativeChain_eq_two hβ (by decide) (y := y)
    (fun hy ↦ ?_) ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨![-1, -2, -3, -4, -3, -2, -1],
      by apply typeE₈CoordinateEquiv.symm.injective; ext j
         simp only [map_sum, map_zsmul, β, LinearEquiv.symm_apply_apply, y]; revert j; decide⟩)⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  have h := congrArg (fun z ↦ typeE₈CoordinateEquiv.symm z 1) hc
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    β, LinearEquiv.symm_apply_apply, y] at h
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, a7PrimeE8Coords, Pi.single_apply] at h; omega
private theorem exists_enriques_cycle_nine_three :
    ∃ C : SquareZeroCycle enriquesNumericalLattice 9, C.saturationIndex = 3 := by
  have hU : (hyperbolicPlane.orthogonalSum (-typeE₈RootLattice)).IsUnimodular :=
    enriquesNumericalLattice_def ▸ isUnimodular_enriquesNumericalLattice
  have hrank : Module.finrank ℤ (hyperbolicPlane.orthogonalSum (-typeE₈RootLattice)) = 10 :=
    enriquesNumericalLattice_def ▸ finrank_enriquesNumericalLattice
  rw [enriquesNumericalLattice_def]
  have hβ : IsAChain typeE₈RootLattice (fun k : Fin 8 ↦ typeE₈CoordinateEquiv (a8E8Coords k)) :=
    fun i j ↦ by simp only [integralForm_typeE₈CoordinateEquiv]; revert i j; decide
  exact ⟨ofNegativeChain hβ, saturationIndex_eq_three_of_nine hU hrank⟩

/-- Every pair `(n, s) ∈ multiplicativeNumericalPairs` is realized by a square-zero cycle in the
Enriques lattice `U ⊕ E₈(-1)`. -/
theorem exists_enriquesNumericalLattice_cycle_of_mem {n s : ℕ} [NeZero n]
    (h : (n, s) ∈ multiplicativeNumericalPairs) :
    ∃ C : SquareZeroCycle enriquesNumericalLattice n, C.saturationIndex = s := by
  simp only [multiplicativeNumericalPairs, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact exists_enriques_cycle_one _ (by decide)
          | exact exists_enriques_cycle_eight_two | exact exists_enriques_cycle_nine_three

/-- **Exact numerical exhaustion of square-zero cycles in rank-ten unimodular lattices with even
isotropic quotient.** -/
theorem mem_multiplicativeNumericalPairs_iff {n s : ℕ} [NeZero n] :
    (n, s) ∈ multiplicativeNumericalPairs ↔
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (L : IntegralLattice V),
        L.IsUnimodular ∧ Module.finrank ℤ L = 10 ∧ ∃ C : SquareZeroCycle L n,
          (L.isotropicQuotient C.nullClass).IsEven ∧ C.saturationIndex = s :=
  ⟨fun h ↦ let ⟨C, hC⟩ := exists_enriquesNumericalLattice_cycle_of_mem h
      ⟨_, _, _, enriquesNumericalLattice, isUnimodular_enriquesNumericalLattice,
        finrank_enriquesNumericalLattice, C,
        isEven_isotropicQuotient_of_isEven isEven_enriquesNumericalLattice C.nullClass, hC⟩,
    fun ⟨_, _, _, _, hL, hrank, C, heven, hs⟩ ↦
      hs ▸ C.mem_multiplicativeNumericalPairs hL hrank heven⟩

private def oddFourTwoCoords : Fin 3 → Fin 8 → ℤ :=
  ![![1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, -1, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0]]

/-- **Sharpness of the evenness hypothesis at `(n, s) = (4, 2)`.** There exists a square-zero
cycle of length `4` and saturation index `2` in `U ⊕ I₈(-1)` of signature `(1, 0, 9)`. -/
theorem exists_four_saturationIndex_two_unimodular_rank_ten :
    (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))).IsUnimodular ∧
      Module.finrank ℤ (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))) = 10 ∧
      (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))).signature = (1, 0, 9) ∧
      ∃ C : SquareZeroCycle (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))) 4,
        C.saturationIndex = 2 := by
  let L := hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))
  have hU : L.IsUnimodular := (isUnimodular_orthogonalSum_iff _ _).mpr
    ⟨isUnimodular_hyperbolicPlane, (isUnimodular_neg_iff _).mpr (isUnimodular_unitLattice _)⟩
  have hsig : L.signature = (1, 0, 9) := by
    have hU' := hyperbolicPlane_signature; have hI' := unitLattice_signature (Fin 8)
    have hIn := signature_neg (unitLattice (Fin 8)); simp only [signature, Prod.mk.injEq] at *
    simp [L, hU', hI', hIn]
  have hrank : Module.finrank ℤ L = 10 := by
    have hsum := L.signature_sum_eq_finrank; rw [← L.finrank_carrier] at hsum
    simp only [signature, Prod.mk.injEq] at hsig; omega
  let β : Fin 3 → unitLattice (Fin 8) :=
    fun k ↦ unitLatticeCarrierEquiv (Fin 8) (oddFourTwoCoords k)
  have hβ : IsAChain (unitLattice (Fin 8)) β := fun i j ↦ by
    simp only [β, integralForm_unitLatticeCarrierEquiv]; revert i j; decide
  let y : unitLattice (Fin 8) := unitLatticeCarrierEquiv (Fin 8) (Pi.single 0 1)
  refine ⟨hU, hrank, hsig, ofNegativeChain hβ,
    saturationIndex_ofNegativeChain_eq_two hβ (by decide) (y := y) (fun hy ↦ ?_)
      ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨![1, 0, 1], by
        apply (unitLatticeCarrierEquiv (Fin 8)).symm.injective; ext j
        simp only [map_sum, map_zsmul, β, LinearEquiv.symm_apply_apply, y]; revert j; decide⟩)⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  have hev : Even (∑ j : Fin 8, (unitLatticeCarrierEquiv (Fin 8)).symm y j) := by
    rw [← hc, map_sum]; simp_rw [Finset.sum_apply]; rw [Finset.sum_comm]
    refine Finset.even_sum _ fun k _ ↦ ?_
    simp only [map_zsmul, β, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    exact (by fin_cases k <;> decide : Even (∑ j : Fin 8, oddFourTwoCoords k j)).mul_left _
  have h1 : ∑ j : Fin 8, (unitLatticeCarrierEquiv (Fin 8)).symm y j = 1 := by
    simp [y, Pi.single_apply]
  exact Int.not_even_one (h1 ▸ hev)

end Realization

end TauCeti.IntegralLattice.SquareZeroCycle

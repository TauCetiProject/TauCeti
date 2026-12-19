/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Data.ZMod.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# The weighted pairing and discriminant quotient of a square-zero cycle

For a square-zero cycle `C : SquareZeroCycle L n`, let `E = L.isotropicQuotient C.nullClass`,
`Mbar = C.isotropicQuotientCycle`, and `R = C.isotropicQuotientOrthogonal = Mbar^⊥`. Here
`Dbar_i = C.isotropicQuotientComp i` and `s = C.saturationIndex` is the index
`[Mbar^sat : Mbar]`. This file defines the saturation
`Mbar^sat` of `Mbar` in `E`, the weighted pairing `c : E →ₗ[ℤ] ZMod n` given
by `c(w) = ∑ i, i * (Dbar_i · w)`, the restriction map `E →ₗ[ℤ] R^*` given by `w ↦ (κ ↦ -(w · κ))`,
and the map `b : R →ₗ[ℤ] R^*` given by `b(η)(κ) = -(κ · η)`.

When `L` is nondegenerate, the kernel of `w ↦ (-(w · -)|_R, c(w))` is `Mbar` and the image of
`Mbar^sat` under `c` is `(n / s)ℤ / nℤ`. When `L` is unimodular, `E → R^*` is surjective, the image
of `E` under `c` is `sℤ / nℤ`, and `w ↦ c(w) mod c(Mbar^sat)` induces an isomorphism
`R^* / b(R) ≃ₗ[ℤ] c(E) / c(Mbar^sat)` of cardinality `n / s ^ 2`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981).
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560.
-/

public section

open Module Submodule

namespace TauCeti.IntegralLattice.SquareZeroCycle

universe u

private theorem natCard_range_integralForm_quotient_comap_aux {W : Type*} [AddCommGroup W]
    [Module ℚ W] (E' : IntegralLattice W) {M S R : Submodule ℤ E'}
    (hMS : M ≤ S) (hSR : S ≤ E'.integralForm.orthogonal R)
    (hdisj : Disjoint R (E'.integralForm.orthogonal R))
    (hR : ∀ x : E', (∀ m ∈ M, E'.integralForm m x = 0) → x ∈ R)
    [(E'.restrict S).IsNondegenerate] :
    Nat.card (LinearMap.range (E'.integralForm.restrict S) ⧸
      ((LinearMap.range (E'.integralForm.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (E'.integralForm.restrict S))) =
      Nat.card (S ⧸ M.submoduleOf S) := by
  let g := (E'.integralForm.restrict S).rangeRestrict
  have hginj : Function.Injective g := fun _ _ hxy ↦
    E'.integralForm_restrict_injective S (congrArg Subtype.val hxy)
  let eg := LinearEquiv.ofBijective g ⟨hginj, LinearMap.surjective_rangeRestrict _⟩
  have hmap : (M.submoduleOf S).map eg.toLinearMap =
      ((LinearMap.range (E'.integralForm.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (E'.integralForm.restrict S)) := by
    ext ⟨f, hf⟩; simp only [Submodule.mem_map, Submodule.mem_submoduleOf, Submodule.mem_comap]
    refine ⟨fun ⟨x, hxM, hxf⟩ ↦ ⟨⟨x.val, hxM⟩, LinearMap.ext fun y ↦
      LinearMap.congr_fun (congrArg Subtype.val hxf) (Submodule.inclusion hMS y)⟩, ?_⟩
    rintro ⟨⟨u, huM⟩, hu⟩
    obtain ⟨x, hx⟩ := eg.surjective ⟨f, hf⟩
    have hsub : x.val - u ∈ R := hR _ fun m hm ↦ by
      have h1 := LinearMap.congr_fun (congrArg Subtype.val hx) ⟨m, hMS hm⟩
      have h2 := LinearMap.congr_fun hu ⟨m, hm⟩
      rw [map_sub, E'.isSymm_integralForm.eq m x.val, E'.isSymm_integralForm.eq m u]
      exact sub_eq_zero.mpr (h1.trans h2.symm)
    have hxu : x.val = u := sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ hsub
      ((E'.integralForm.orthogonal R).sub_mem (hSR x.property) (hSR (hMS huM))))
    exact ⟨x, hxu.symm ▸ huM, hx⟩
  exact (Nat.card_congr (Submodule.Quotient.equiv _ _ eg hmap).toEquiv).symm

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)
local notation "E" => L.isotropicQuotient C.nullClass

/-! ## Saturation of `Mbar` in `E` and restriction isometries -/

/-- The saturation `Mbar^sat` of `Mbar` inside `E`. -/
noncomputable def isotropicQuotientSaturation : Submodule ℤ E :=
  Submodule.saturation (nonZeroDivisors ℤ) C.isotropicQuotientCycle

/-- Unfolding `isotropicQuotientSaturation`. -/
theorem isotropicQuotientSaturation_def :
    C.isotropicQuotientSaturation =
      Submodule.saturation (nonZeroDivisors ℤ) C.isotropicQuotientCycle := (rfl)

/-- Membership in the saturation means that some nonzero multiple lies in the cycle. -/
theorem mem_isotropicQuotientSaturation_iff (w : E) :
    w ∈ C.isotropicQuotientSaturation ↔ ∃ k : ℤ, k ≠ 0 ∧ k • w ∈ C.isotropicQuotientCycle := by
  simp only [isotropicQuotientSaturation_def, Submodule.mem_saturation_iff,
    mem_nonZeroDivisors_iff_ne_zero]

/-- `Mbar` is contained in its saturation `Mbar^sat`. -/
theorem isotropicQuotientCycle_le_isotropicQuotientSaturation :
    C.isotropicQuotientCycle ≤ C.isotropicQuotientSaturation :=
  fun _ ↦ Submodule.mem_saturation_of_mem

/-- Inside `E`, `Mbar^sat` equals `R^⊥ = Mbar^⊥⊥`. -/
theorem isotropicQuotientSaturation_eq_orthogonal_orthogonal :
    C.isotropicQuotientSaturation =
      (E).integralForm.orthogonal C.isotropicQuotientOrthogonal := by
  rw [isotropicQuotientSaturation_def, C.isotropicQuotientOrthogonal_eq_orthogonal,
    (E).orthogonal_orthogonal_eq_saturation]

/-- `Mbar^sat` is the image of `M^sat ∩ δ^⊥` under `isotropicQuotientMap`. -/
theorem isotropicQuotientSaturation_eq_map [L.IsNondegenerate] :
    C.isotropicQuotientSaturation =
      (C.saturationSubmodule.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass) := by
  ext w; rw [isotropicQuotientSaturation_def, Submodule.mem_saturation_iff]
  constructor
  · rintro ⟨k, hk, hkw⟩
    obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective P w
    rw [C.isotropicQuotientCycle_eq_map] at hkw
    obtain ⟨y, hy, hyx⟩ := hkw
    have hdiff : L.isotropicQuotientMap C.nullClass (k • x - y) = 0 := by
      rw [map_sub, map_zsmul, hyx, sub_self]
    rw [L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass] at hdiff
    have hkx : k • x.val ∈ C.spanSubmodule := by
      simpa [sub_add_cancel] using C.spanSubmodule.add_mem hy (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr C.nullClass_mem_spanSubmodule) hdiff)
    exact ⟨x, (C.mem_saturationSubmodule_iff x.val).mpr
      ⟨k, mem_nonZeroDivisors_iff_ne_zero.mp hk, hkx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff x.val).mp hx
    exact ⟨k, mem_nonZeroDivisors_iff_ne_zero.mpr hk, by
      rw [← map_zsmul, C.isotropicQuotientCycle_eq_map]; exact ⟨k • x, hkx, rfl⟩⟩

/-- `Mbar^sat` is nondegenerate inside `E`. -/
instance instIsNondegenerateRestrictIsotropicQuotientSaturation :
    ((E).restrict C.isotropicQuotientSaturation).IsNondegenerate := by
  rw [C.isotropicQuotientSaturation_eq_orthogonal_orthogonal]
  exact ((E).isNondegenerate_restrict_orthogonal_iff C.isotropicQuotientOrthogonal).mpr
    C.instIsNondegenerateRestrictIsotropicQuotientOrthogonal

private noncomputable def restrictQuotientMap {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass)) :
    S →ₗ[ℤ] T :=
  LinearMap.codRestrict T
    ((L.isotropicQuotientMap C.nullClass).comp (Submodule.inclusion hSP)) fun x ↦ by
      rw [hT]; exact ⟨Submodule.inclusion hSP x, x.property, rfl⟩

private theorem restrictQuotientMap_surjective {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass)) :
    Function.Surjective (C.restrictQuotientMap hSP hT) := fun ⟨_, hw⟩ ↦ by
  rw [hT] at hw; obtain ⟨⟨x, _⟩, hxS, rfl⟩ := hw; exact ⟨⟨x, hxS⟩, Subtype.ext rfl⟩

private theorem ker_restrictQuotientMap [L.IsNondegenerate] {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ C.nullClass).comap S.subtype) :
    LinearMap.ker (C.restrictQuotientMap hSP hT) =
      LinearMap.ker (L.restrictRadicalQuotientMap S) := by
  rw [hker]; ext ⟨x, hxS⟩
  have h : C.restrictQuotientMap hSP hT ⟨x, hxS⟩ = 0 ↔
      L.isotropicQuotientMap C.nullClass (Submodule.inclusion hSP ⟨x, hxS⟩) = 0 :=
    Subtype.ext_iff
  rw [LinearMap.mem_ker, h, Submodule.mem_comap, Submodule.coe_subtype]
  exact L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass
    (Submodule.inclusion hSP ⟨x, hxS⟩)

private noncomputable def radicalQuotientIsometryRestrictOfLe [L.IsNondegenerate]
    {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ C.nullClass).comap S.subtype) :
    Isometry (L.restrict S).radicalQuotient ((E).restrict T) :=
  Isometry.ofCarrierEquiv
    ((LinearMap.equivOfSurjectiveOfKerEq _ _ (L.restrictRadicalQuotientMap_surjective S)
      (C.restrictQuotientMap_surjective hSP hT)
      (C.ker_restrictQuotientMap hSP hT hker).symm).trans ((E).restrictCarrierEquiv T))
    fun a b ↦ by
      obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective S a
      obtain ⟨y, rfl⟩ := L.restrictRadicalQuotientMap_surjective S b
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        LinearMap.equivOfSurjectiveOfKerEq_apply, LinearMap.equivOfSurjectiveOfKerEq_apply,
        integralForm_restrictCarrierEquiv]
      exact (L.integralForm_restrictRadicalQuotientMap P _ _).trans
        (L.integralForm_restrictRadicalQuotientMap S x y).symm

/-- Isometry identifying `M / ℤδ` with `Mbar ⊆ E`. -/
noncomputable def cycleQuotientIsometryRestrict [L.IsNondegenerate] :
    Isometry C.cycleQuotientLattice ((E).restrict C.isotropicQuotientCycle) :=
  C.radicalQuotientIsometryRestrictOfLe (C.nullOrthogonal_def ▸ C.spanSubmodule_le_nullOrthogonal)
    C.isotropicQuotientCycle_eq_map C.ker_toCycleQuotient

/-- Isometry identifying `M^sat / ℤδ` with `Mbar^sat ⊆ E`. -/
noncomputable def saturatedCycleQuotientIsometryRestrict [L.IsNondegenerate] :
    Isometry C.saturatedCycleQuotientLattice ((E).restrict C.isotropicQuotientSaturation) :=
  C.radicalQuotientIsometryRestrictOfLe
    (C.nullOrthogonal_def ▸ C.saturationSubmodule_le_nullOrthogonal)
    C.isotropicQuotientSaturation_eq_map C.ker_toSaturatedCycleQuotient

/-- The discriminant of `Mbar` in `E` is `n`. -/
@[simp]
theorem discriminant_restrict_isotropicQuotientCycle [L.IsNondegenerate] :
    ((E).restrict C.isotropicQuotientCycle).discriminant = n := by
  rw [← C.cycleQuotientIsometryRestrict.discriminant_eq, C.discriminant_cycleQuotientLattice]

/-- The discriminant of `Mbar^sat` satisfies `disc(Mbar^sat) * s ^ 2 = n`. -/
theorem discriminant_restrict_isotropicQuotientSaturation_mul_sq [L.IsNondegenerate] :
    ((E).restrict C.isotropicQuotientSaturation).discriminant * C.saturationIndex ^ 2 = n := by
  rw [← C.saturatedCycleQuotientIsometryRestrict.discriminant_eq]
  exact C.discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq

/-- The index `[Mbar^sat : Mbar]` equals the saturation index `s`. -/
theorem natCard_quotient_isotropicQuotientSaturation [L.IsNondegenerate] :
    Nat.card (C.isotropicQuotientSaturation ⧸
      C.isotropicQuotientCycle.submoduleOf C.isotropicQuotientSaturation) = C.saturationIndex :=
  (Submodule.natCard_quotient_submoduleOf C.isotropicQuotientCycle
    C.isotropicQuotientSaturation).trans (by
    rw [isotropicQuotientSaturation_def, Submodule.relIndex_saturation,
      C.natCard_torsion_isotropicQuotientCycle])

/-! ## The weighted pairing `c : E →ₗ[ℤ] ZMod n` and exact image of `Mbar → ℤ^n` -/

/-- The weighted pairing `c : E →ₗ[ℤ] ZMod n`, `c(w) = ∑ i, i * (Dbar_i · w)`. -/
noncomputable def weightedPairing : E →ₗ[ℤ] ZMod n where
  toFun w := ∑ i : ZMod n, i * (((E).integralForm (C.isotropicQuotientComp i) w : ℤ) : ZMod n)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_zsmul, zsmul_eq_mul, smul_eq_mul, Int.cast_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit formula for `weightedPairing`. -/
theorem weightedPairing_apply (w : E) :
    C.weightedPairing w =
      ∑ i : ZMod n, i * (((E).integralForm (C.isotropicQuotientComp i) w : ℤ) : ZMod n) := (rfl)

/-- Every cycle component lies in the kernel of `weightedPairing`. -/
@[simp]
theorem weightedPairing_isotropicQuotientComp (j : ZMod n) :
    C.weightedPairing (C.isotropicQuotientComp j) = 0 := by
  rw [weightedPairing_apply]
  simp only [C.integralForm_isotropicQuotientComp, C.integralForm_comp]
  have hterm (i : ZMod n) :
      i * ((-2 * (if i = j then (1 : ℤ) else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0) : ℤ) : ZMod n) =
      (if i = j then -2 * i else 0) + (if i = j - 1 then i else 0) +
        (if i = j + 1 then i else 0) := by
    have h1 : (j = i + 1) ↔ (i = j - 1) := by constructor <;> rintro rfl <;> abel
    have h2 : (j = i - 1) ↔ (i = j + 1) := by constructor <;> rintro rfl <;> abel
    simp only [h1, h2]; push_cast; split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- The cycle sublattice `Mbar` lies in the kernel of `weightedPairing`. -/
theorem isotropicQuotientCycle_le_ker_weightedPairing :
    C.isotropicQuotientCycle ≤ LinearMap.ker C.weightedPairing := by
  rw [C.isotropicQuotientCycle_eq_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩; exact C.weightedPairing_isotropicQuotientComp j

/-- `R = Mbar^⊥` lies in the kernel of `weightedPairing`. -/
theorem isotropicQuotientOrthogonal_le_ker_weightedPairing :
    C.isotropicQuotientOrthogonal ≤ LinearMap.ker C.weightedPairing := fun w hw ↦ by
  rw [LinearMap.mem_ker, weightedPairing_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(C.mem_isotropicQuotientOrthogonal_iff w).mp hw i]; simp

private theorem exists_antidiff_of_sum_eq_zero (b : ZMod n → ℤ)
    (hb_sum : ∑ j : ZMod n, b j = 0) :
    ∃ a : ZMod n → ℤ, ∀ j : ZMod n, a (j + 1) - a j = b j := by
  refine ⟨fun j ↦ ∑ k ∈ Finset.range j.val, b k, fun j ↦ ?_⟩
  dsimp only
  by_cases hlt : j.val + 1 < n
  · have : Fact (1 < n) := ⟨by omega⟩
    have hj1 : (j + 1).val = j.val + 1 := by
      rw [ZMod.val_add j 1, ZMod.val_one, Nat.mod_eq_of_lt hlt]
    rw [hj1, Finset.sum_range_succ, add_sub_cancel_left, ZMod.natCast_zmod_val]
  · have hlast : j.val + 1 = n := by have := ZMod.val_lt j; omega
    have hj1 : (j + 1).val = 0 := by
      by_cases hn : n = 1
      · subst hn; exact (ZMod.val_eq_zero _).mpr (Subsingleton.elim _ _)
      · have : Fact (1 < n) := ⟨by omega⟩
        rw [ZMod.val_add j 1, ZMod.val_one, hlast, Nat.mod_self]
    have hsum_range : ∑ k ∈ Finset.range n, b k = 0 := by
      rw [Finset.sum_range, Fintype.sum_equiv (ZMod.finEquiv n) _ b
        (fun m ↦ by simp [ZMod.finEquiv_apply]), hb_sum]
    have hsplit : (∑ k ∈ Finset.range j.val, b k) + b j = 0 := by
      simpa [hlast, ZMod.natCast_zmod_val] using
        (Finset.sum_range_succ (fun k : ℕ ↦ b k) j.val).symm.trans (hlast.symm ▸ hsum_range)
    rw [hj1, Finset.range_zero, Finset.sum_empty]
    linarith

private theorem exists_zero_sum_diff_eq (v : ZMod n → ℤ)
    (hsum : ∑ j : ZMod n, v j = 0)
    (hw : ∑ j : ZMod n, j * (v j : ZMod n) = 0) :
    ∃ b : ZMod n → ℤ, (∑ j : ZMod n, b j = 0) ∧ ∀ j : ZMod n, b j - b (j - 1) = v j := by
  have hsum_shift : ∑ j : ZMod n, v (j + 1) = 0 :=
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ v fun _ ↦ rfl).trans hsum
  obtain ⟨b0, hb0'⟩ := exists_antidiff_of_sum_eq_zero (fun j ↦ v (j + 1)) hsum_shift
  have hb0 (j : ZMod n) : b0 j - b0 (j - 1) = v j := by simpa using hb0' (j - 1)
  have hdvd : (n : ℤ) ∣ ∑ j : ZMod n, b0 j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp ?_
    have hparts : -∑ j : ZMod n, (b0 j : ZMod n) = ∑ j : ZMod n, j * (v j : ZMod n) := by
      simp_rw [← hb0, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      have hreindex : ∑ j : ZMod n, j * (b0 (j - 1) : ZMod n) =
          ∑ j : ZMod n, (j + 1) * (b0 j : ZMod n) :=
        Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun j ↦ by simp
      rw [hreindex, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    push_cast
    exact neg_eq_zero.mp (hparts.trans hw)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨fun j ↦ b0 j - q, ?_, fun j ↦ by simpa using hb0 j⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, hq]
  ring

/-- Pairing with a cycle component gives the cyclic second difference of the coefficients. -/
theorem integralForm_isotropicQuotientComp_sum (a : ZMod n → ℤ) (j : ZMod n) :
    (E).integralForm (C.isotropicQuotientComp j) (∑ k, a k • C.isotropicQuotientComp k) =
      a (j - 1) - 2 * a j + a (j + 1) := by
  rw [map_sum]
  simp only [map_zsmul, smul_eq_mul, C.integralForm_isotropicQuotientComp, C.integralForm_comp]
  have hterm (k : ZMod n) :
      a k * (-2 * (if j = k then 1 else 0) + (if k = j + 1 then 1 else 0) +
        (if k = j - 1 then 1 else 0)) =
      (if j = k then -2 * a k else 0) + (if k = j + 1 then a k else 0) +
        (if k = j - 1 then a k else 0) := by split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Every vector `v : ZMod n → ℤ` with sum `0` and weighted sum `0` modulo `n` is realized as
`j ↦ Dbar_j · u` for some `u ∈ Mbar`. -/
theorem exists_mem_isotropicQuotientCycle_integralForm_eq (v : ZMod n → ℤ)
    (hsum : ∑ j : ZMod n, v j = 0)
    (hw : ∑ j : ZMod n, j * (v j : ZMod n) = 0) :
    ∃ u ∈ C.isotropicQuotientCycle,
      ∀ j : ZMod n, (E).integralForm (C.isotropicQuotientComp j) u = v j := by
  obtain ⟨b, hb_sum, hb_diff⟩ := exists_zero_sum_diff_eq v hsum hw
  obtain ⟨a, ha_diff⟩ := exists_antidiff_of_sum_eq_zero b hb_sum
  refine ⟨∑ k : ZMod n, a k • C.isotropicQuotientComp k,
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (C.isotropicQuotientComp_mem_isotropicQuotientCycle k), fun j ↦ ?_⟩
  rw [C.integralForm_isotropicQuotientComp_sum]
  have h2 := ha_diff (j - 1); rw [sub_add_cancel] at h2
  linarith [ha_diff j, hb_diff j]

/-! ## Dual restriction `E → R^*`, map `b : R → R^*`, and the quotient `R^* / b(R)` -/

/-- The restriction map `E →ₗ[ℤ] R^*`, `w ↦ (κ ↦ -(w · κ))`. -/
noncomputable def negPairingOnOrthogonal :
    E →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal :=
  (-(E).integralForm).compl₂ C.isotropicQuotientOrthogonal.subtype

/-- Evaluation of `negPairingOnOrthogonal`. -/
@[simp]
theorem negPairingOnOrthogonal_apply (w : E) (κ : C.isotropicQuotientOrthogonal) :
    C.negPairingOnOrthogonal w κ = -(E).integralForm w κ := (rfl)

/-- The map `b : R →ₗ[ℤ] R^*`, `b(η)(κ) = -(κ · η)`. -/
noncomputable def negToDual :
    C.isotropicQuotientOrthogonal →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal :=
  C.negPairingOnOrthogonal.comp C.isotropicQuotientOrthogonal.subtype

/-- Evaluation of `negToDual`. -/
@[simp]
theorem negToDual_apply (η κ : C.isotropicQuotientOrthogonal) :
    C.negToDual η κ = -(E).integralForm κ η :=
  congrArg Neg.neg ((E).isSymm_integralForm.eq η κ)

/-- `b : R → R^*` is injective because `R` is nondegenerate. -/
theorem negToDual_injective : Function.Injective C.negToDual := by
  intro x y hxy
  apply (E).integralForm_restrict_injective C.isotropicQuotientOrthogonal
  ext z
  exact neg_injective (LinearMap.congr_fun hxy z)

/-- The combined map `E →ₗ[ℤ] R^* × ZMod n`, `w ↦ (-(w · -)|_R, c(w))`. -/
noncomputable def dualProdWeightedPairing :
    E →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal × ZMod n :=
  C.negPairingOnOrthogonal.prod C.weightedPairing

/-- Evaluation of `dualProdWeightedPairing`. -/
@[simp]
theorem dualProdWeightedPairing_apply (w : E) :
    C.dualProdWeightedPairing w = (C.negPairingOnOrthogonal w, C.weightedPairing w) := (rfl)

/-- The kernel of `E → R^*` is `Mbar^sat`. -/
theorem ker_negPairingOnOrthogonal :
    LinearMap.ker C.negPairingOnOrthogonal = C.isotropicQuotientSaturation := by
  rw [C.isotropicQuotientSaturation_eq_orthogonal_orthogonal]
  ext w
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, negPairingOnOrthogonal_apply,
    LinearMap.zero_apply, neg_eq_zero, LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun h κ hκ ↦ (E).isSymm_integralForm.eq w κ ▸ h ⟨κ, hκ⟩,
    fun h ⟨κ, hκ⟩ ↦ (E).isSymm_integralForm.eq κ w ▸ h κ hκ⟩

/-- A vector `w ∈ E` with `c(w) = 0` differs from a vector of `Mbar` by an element of `R`. -/
theorem exists_mem_isotropicQuotientCycle_sub_mem_orthogonal {w : E}
    (hw : C.weightedPairing w = 0) :
    ∃ u ∈ C.isotropicQuotientCycle, w - u ∈ C.isotropicQuotientOrthogonal := by
  let v : ZMod n → ℤ := fun j ↦ (E).integralForm (C.isotropicQuotientComp j) w
  have hsum : ∑ j : ZMod n, v j = 0 := by
    have := congrArg (fun x : E ↦ (E).integralForm x w) C.sum_isotropicQuotientComp
    simpa only [v, map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] using this
  obtain ⟨u, huM, hu⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hsum hw
  exact ⟨u, huM, (C.mem_isotropicQuotientOrthogonal_iff _).mpr fun j ↦ by
    rw [map_sub, hu j, sub_self]⟩

/-- The kernel of `w ↦ (-(w · -)|_R, c(w))` is `Mbar`. -/
theorem ker_dualProdWeightedPairing :
    LinearMap.ker C.dualProdWeightedPairing = C.isotropicQuotientCycle := by
  apply le_antisymm
  · intro w hw
    rw [dualProdWeightedPairing, LinearMap.ker_prod, Submodule.mem_inf,
      C.ker_negPairingOnOrthogonal, LinearMap.mem_ker] at hw
    obtain ⟨u, huM, hsubR⟩ := C.exists_mem_isotropicQuotientCycle_sub_mem_orthogonal hw.2
    have hsubSat : w - u ∈ (E).integralForm.orthogonal C.isotropicQuotientOrthogonal := by
      rw [← C.isotropicQuotientSaturation_eq_orthogonal_orthogonal]
      exact C.isotropicQuotientSaturation.sub_mem hw.1
        (C.isotropicQuotientCycle_le_isotropicQuotientSaturation huM)
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
      ((E).disjoint_orthogonal_of_restrict_isNondegenerate C.isotropicQuotientOrthogonal))
      (w - u) hsubR hsubSat) ▸ huM
  · rw [dualProdWeightedPairing, LinearMap.ker_prod]
    exact le_inf (C.isotropicQuotientCycle_le_isotropicQuotientSaturation.trans_eq
        C.ker_negPairingOnOrthogonal.symm)
      C.isotropicQuotientCycle_le_ker_weightedPairing

/-- When `L` is unimodular, `E → R^*` is surjective. -/
theorem negPairingOnOrthogonal_surjective (hL : L.IsUnimodular) :
    Function.Surjective C.negPairingOnOrthogonal := by
  have hE : (E).IsUnimodular := L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self
  have hsat : Module.IsTorsionFree ℤ (E ⧸ C.isotropicQuotientOrthogonal) :=
    Submodule.isTorsionFree_quotient_iff.mpr fun k w hk hkw ↦ by
      rw [C.mem_isotropicQuotientOrthogonal_iff] at hkw ⊢
      exact fun i ↦ (mul_eq_zero.mp (by
        simpa [map_zsmul, smul_eq_mul] using hkw i)).resolve_left hk.ne_zero
  intro f
  obtain ⟨w, hw⟩ := hE.surjective_integralForm_compl₂
    C.isotropicQuotientOrthogonal hsat (-f)
  exact ⟨w, LinearMap.ext fun κ ↦ by simpa using congrArg Neg.neg (LinearMap.congr_fun hw κ)⟩

/-- The image of `Mbar^sat` under `weightedPairing` has cardinality `s`. -/
theorem natCard_map_isotropicQuotientSaturation_weightedPairing [L.IsNondegenerate] :
    Nat.card (C.isotropicQuotientSaturation.map C.weightedPairing) = C.saturationIndex := by
  let f : C.isotropicQuotientSaturation →ₗ[ℤ] ZMod n :=
    C.weightedPairing.comp C.isotropicQuotientSaturation.subtype
  have hker : LinearMap.ker f =
      C.isotropicQuotientCycle.submoduleOf C.isotropicQuotientSaturation := by
    ext ⟨w, hw⟩
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_submoduleOf]
    refine ⟨fun hcw ↦ ?_, fun hwM ↦ C.isotropicQuotientCycle_le_ker_weightedPairing hwM⟩
    rw [← C.ker_dualProdWeightedPairing, dualProdWeightedPairing, LinearMap.ker_prod,
      Submodule.mem_inf, C.ker_negPairingOnOrthogonal, LinearMap.mem_ker]
    exact ⟨hw, hcw⟩
  have hrange : LinearMap.range f = C.isotropicQuotientSaturation.map C.weightedPairing := by
    rw [show f = C.weightedPairing.comp C.isotropicQuotientSaturation.subtype from rfl,
      LinearMap.range_comp, Submodule.range_subtype]
  rw [← hrange, ← C.natCard_quotient_isotropicQuotientSaturation, ← hker]
  exact (Nat.card_congr f.quotKerEquivRange.toEquiv).symm

/-- The image of `Mbar^sat` under `weightedPairing` is `(n / s)ℤ / nℤ`. -/
theorem map_isotropicQuotientSaturation_weightedPairing_toAddSubgroup_eq_zmultiples
    [L.IsNondegenerate] :
    (C.isotropicQuotientSaturation.map C.weightedPairing).toAddSubgroup =
      AddSubgroup.zmultiples ((n / C.saturationIndex : ℕ) : ZMod n) :=
  toAddSubgroup_eq_zmultiples_of_natCard C.saturationIndex_dvd
    C.natCard_map_isotropicQuotientSaturation_weightedPairing

private noncomputable def dualWeightedPairing :
    Module.Dual ℤ C.isotropicQuotientCycle →ₗ[ℤ] ZMod n where
  toFun f := ∑ i : ZMod n, i * ((f ⟨C.isotropicQuotientComp i,
    C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩ : ℤ) : ZMod n)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dualWeightedPairing_integralForm (w : E) :
    C.dualWeightedPairing ((E).integralForm.compl₂ C.isotropicQuotientCycle.subtype w) =
      C.weightedPairing w :=
  Finset.sum_congr rfl fun i _ ↦ by
    congr 2
    exact (E).isSymm_integralForm.eq w _

private theorem ker_dualWeightedPairing_eq_range :
    LinearMap.ker C.dualWeightedPairing =
      LinearMap.range ((E).integralForm.restrict C.isotropicQuotientCycle) := by
  ext f; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    let v : ZMod n → ℤ := fun i ↦ f ⟨C.isotropicQuotientComp i,
      C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩
    have hsum : ∑ i : ZMod n, v i = 0 := by
      have : (∑ i : ZMod n, (⟨C.isotropicQuotientComp i,
          C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩ :
            C.isotropicQuotientCycle)) = 0 := Subtype.ext (by simp [C.sum_isotropicQuotientComp])
      simpa [v, ← map_sum] using congrArg f this
    obtain ⟨u, huM, hu⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hsum hf
    refine ⟨⟨u, huM⟩, LinearMap.ext fun m ↦ ?_⟩
    have hm : (m : E) ∈ Submodule.span ℤ (Set.range C.isotropicQuotientComp) := by
      rw [← C.isotropicQuotientCycle_eq_span]; exact m.property
    suffices h : ∀ (x : E) (hx : x ∈ Submodule.span ℤ (Set.range C.isotropicQuotientComp)),
        ((E).integralForm u x : ℤ) = f ⟨x, C.isotropicQuotientCycle_eq_span.symm ▸ hx⟩ from
      h m.val hm
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ ?_) ?_
      (fun a b ha hb iha ihb ↦ ?_) (fun r a ha iha ↦ ?_) hx
    · obtain ⟨i, rfl⟩ := hy
      exact ((E).isSymm_integralForm.eq u _).trans (hu i)
    · rw [map_zero]
      exact (map_zero f).symm
    · rw [map_add, iha, ihb, ← map_add]; rfl
    · rw [map_zsmul, iha, ← map_zsmul]; rfl
  · rintro ⟨⟨u, huM⟩, rfl⟩
    have h := LinearMap.mem_ker.mp (C.isotropicQuotientCycle_le_ker_weightedPairing huM)
    exact (C.dualWeightedPairing_integralForm u).trans h

omit [NeZero n] in
private theorem natCard_range_weightedPairing_aux {W : Type*} [AddCommGroup W] [Module ℚ W]
    (E' : IntegralLattice W) {M S R : Submodule ℤ E'}
    (hMS : M ≤ S) (hSR : S ≤ E'.integralForm.orthogonal R)
    (hdisj : Disjoint R (E'.integralForm.orthogonal R))
    (hR : ∀ x : E', (∀ m ∈ M, E'.integralForm m x = 0) → x ∈ R)
    (hsat : ∀ s ∈ S, ∃ k : ℤ, k ≠ 0 ∧ k • s ∈ M)
    [(E'.restrict S).IsNondegenerate]
    (dw : Module.Dual ℤ M →ₗ[ℤ] ZMod n) (c : E' →ₗ[ℤ] ZMod n)
    (hker : LinearMap.ker dw = LinearMap.range (E'.integralForm.restrict M))
    (hres : Function.Surjective (E'.integralForm.compl₂ S.subtype))
    (hfac : c = dw.comp ((Submodule.inclusion hMS).dualMap.comp
      (E'.integralForm.compl₂ S.subtype))) :
    Nat.card (LinearMap.range c) =
      (E'.restrict S).discriminant * Nat.card (S ⧸ M.submoduleOf S) := by
  -- Compute [Dual M : Q0] via Qsat. The two factors are disc(S) and [S : M].
  let Q0 := (LinearMap.range (E'.integralForm.restrict M)).comap
    (Submodule.inclusion hMS).dualMap
  let Qsat := LinearMap.range (E'.integralForm.restrict S)
  have hQ0_le : Q0 ≤ Qsat := by
    intro f hf
    obtain ⟨⟨u, huM⟩, hu⟩ := hf
    refine ⟨⟨u, hMS huM⟩, LinearMap.ext fun s ↦ ?_⟩
    obtain ⟨k, hk, hks⟩ := hsat s.val s.property
    have h1 := LinearMap.congr_fun hu ⟨k • s.val, hks⟩
    have h2 : k * (E'.integralForm.restrict S ⟨u, hMS huM⟩ s) = k * f s := by
      have hLHS : k * (E'.integralForm.restrict S ⟨u, hMS huM⟩ s) =
          E'.integralForm.restrict M ⟨u, huM⟩ ⟨k • s.val, hks⟩ := by
        rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          map_zsmul, smul_eq_mul]
      have hRHS : f (Submodule.inclusion hMS ⟨k • s.val, hks⟩) = k * f s := by
        have hsub : Submodule.inclusion hMS ⟨k • s.val, hks⟩ = k • s := Subtype.ext rfl
        rw [hsub, map_zsmul, smul_eq_mul]
      exact hLHS.trans (h1.trans hRHS)
    exact mul_left_cancel₀ hk h2
  have hreq : LinearMap.range (dw.comp (Submodule.inclusion hMS).dualMap) = LinearMap.range c := by
    rw [hfac, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hres, Submodule.map_top]
  have h := (dw.comp (Submodule.inclusion hMS).dualMap).quotKerEquivRange
  rw [LinearMap.ker_comp, hker] at h
  have hidx : Q0.toAddSubgroup.relIndex Qsat.toAddSubgroup * Qsat.toAddSubgroup.index =
      Q0.toAddSubgroup.index :=
    AddSubgroup.relIndex_mul_index hQ0_le
  rw [← hreq, ← Nat.card_congr h.toEquiv]
  refine hidx.symm.trans ?_
  rw [mul_comm, AddSubgroup.index, AddSubgroup.relIndex]
  exact congrArg₂ (· * ·)
    (natCard_dual_quotient_range_integralForm E' S)
    (natCard_range_integralForm_quotient_comap_aux E' hMS hSR hdisj hR)

/-- The image of `E` under `weightedPairing` has cardinality `n / s`. -/
theorem natCard_range_weightedPairing (hL : L.IsUnimodular) :
    Nat.card (LinearMap.range C.weightedPairing) = n / C.saturationIndex := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hE : (E).IsUnimodular := L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self
  have hcard := natCard_range_weightedPairing_aux E
    C.isotropicQuotientCycle_le_isotropicQuotientSaturation
    C.isotropicQuotientSaturation_eq_orthogonal_orthogonal.le
    ((E).disjoint_orthogonal_of_restrict_isNondegenerate C.isotropicQuotientOrthogonal)
    (fun x hx ↦ (C.mem_isotropicQuotientOrthogonal_iff x).mpr fun i ↦
      hx _ (C.isotropicQuotientComp_mem_isotropicQuotientCycle i))
    (fun s ↦ (C.mem_isotropicQuotientSaturation_iff s).mp)
    C.dualWeightedPairing C.weightedPairing C.ker_dualWeightedPairing_eq_range
    (hE.surjective_integralForm_compl₂ C.isotropicQuotientSaturation
      (Submodule.isTorsionFree_quotient_iff.mpr fun k w hk hkw ↦
        Submodule.mem_saturation_of_smul_mem dvd_rfl
          (mem_nonZeroDivisors_iff_ne_zero.mpr hk.ne_zero) hkw))
    (LinearMap.ext fun w ↦ (C.dualWeightedPairing_integralForm w).symm)
  rw [hcard, C.natCard_quotient_isotropicQuotientSaturation]
  obtain ⟨k, hk⟩ := C.saturationIndex_sq_dvd
  have hdisc : ((E).restrict C.isotropicQuotientSaturation).discriminant = k :=
    Nat.eq_of_mul_eq_mul_right (pow_pos C.saturationIndex_pos 2)
      (C.discriminant_restrict_isotropicQuotientSaturation_mul_sq.trans (hk.trans (mul_comm _ _)))
  rw [hdisc]
  refine (Nat.mul_div_cancel_left (k * C.saturationIndex) C.saturationIndex_pos).symm.trans ?_
  exact congrArg (· / C.saturationIndex) ((by ring : C.saturationIndex * (k * C.saturationIndex) =
    C.saturationIndex ^ 2 * k).trans hk.symm)

/-- When `L` is unimodular, the image of `E` under `weightedPairing` is `sℤ / nℤ`. -/
theorem range_weightedPairing_toAddSubgroup_eq_zmultiples (hL : L.IsUnimodular) :
    (LinearMap.range C.weightedPairing).toAddSubgroup =
      AddSubgroup.zmultiples ((C.saturationIndex : ℕ) : ZMod n) := by
  have h := toAddSubgroup_eq_zmultiples_of_natCard
    (Nat.div_dvd_of_dvd C.saturationIndex_dvd) (C.natCard_range_weightedPairing hL)
  rw [Nat.div_div_self C.saturationIndex_dvd (NeZero.ne n)] at h
  exact h

omit [NeZero n] in
private theorem ker_mkQ_prod_eq {W : Type*} [AddCommGroup W] [Module ℚ W]
    (E' : IntegralLattice W) (R M Msat : Submodule ℤ E') (c : E' →ₗ[ℤ] ZMod n)
    (b : E' →ₗ[ℤ] Module.Dual ℤ R)
    (hker_b : LinearMap.ker b = Msat) (hM_le : M ≤ Msat)
    (hR_le : R ≤ LinearMap.ker c)
    (hdecomp : ∀ w : E', c w = 0 → ∃ u ∈ M, w - u ∈ R) :
    LinearMap.ker ((LinearMap.range (b.comp R.subtype)).mkQ.comp b) =
      LinearMap.ker (((Msat.map c).submoduleOf (LinearMap.range c)).mkQ.comp c.rangeRestrict) := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_submoduleOf]
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨w - η.val, ?_, by rw [map_sub, hR_le η.property, sub_zero]; rfl⟩
    rw [← hker_b, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      show b η.val = (b.comp R.subtype) η from rfl, hη, sub_self]
  · rintro ⟨s, hs, hsw⟩
    obtain ⟨u, huM, hR⟩ := hdecomp (w - s) (by
      rw [map_sub, show c w = (c.rangeRestrict w).val from rfl, hsw, sub_self])
    refine ⟨⟨w - s - u, hR⟩, ?_⟩
    have hsu : s + u ∈ LinearMap.ker b := hker_b ▸ Msat.add_mem hs (hM_le huM)
    rw [LinearMap.comp_apply, Submodule.coe_subtype]
    dsimp only
    rw [show w - s - u = w - (s + u) by abel, map_sub, LinearMap.mem_ker.mp hsu, sub_zero]

/-- When `L` is unimodular, the homomorphism `w ↦ c(w) mod c(Mbar^sat)` induces an isomorphism
`R^* / b(R) ≃ₗ[ℤ] c(E) / c(Mbar^sat)`. -/
noncomputable def dualModNegToDualEquiv (hL : L.IsUnimodular) :
    (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negToDual) ≃ₗ[ℤ]
      (LinearMap.range C.weightedPairing ⧸
        (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
          (LinearMap.range C.weightedPairing)) :=
  LinearMap.equivOfSurjectiveOfKerEq
    (g := (LinearMap.range C.negToDual).mkQ.comp C.negPairingOnOrthogonal)
    (h := ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)).mkQ.comp C.weightedPairing.rangeRestrict)
    (by
      intro x; obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, rfl⟩ := C.negPairingOnOrthogonal_surjective hL f; exact ⟨w, rfl⟩)
    (by
      intro x; obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, rfl⟩ := LinearMap.surjective_rangeRestrict C.weightedPairing f; exact ⟨w, rfl⟩)
    (ker_mkQ_prod_eq E C.isotropicQuotientOrthogonal C.isotropicQuotientCycle
      C.isotropicQuotientSaturation C.weightedPairing C.negPairingOnOrthogonal
      C.ker_negPairingOnOrthogonal C.isotropicQuotientCycle_le_isotropicQuotientSaturation
      C.isotropicQuotientOrthogonal_le_ker_weightedPairing
      (fun _ hw ↦ C.exists_mem_isotropicQuotientCycle_sub_mem_orthogonal hw))

/-- For `w ∈ E`, `dualModNegToDualEquiv` sends the class of `-(w · -)|_R` to the class of
`c(w)`. -/
theorem dualModNegToDualEquiv_mk (hL : L.IsUnimodular) (w : E) :
    C.dualModNegToDualEquiv hL (Submodule.Quotient.mk (C.negPairingOnOrthogonal w)) =
      Submodule.Quotient.mk ⟨C.weightedPairing w, LinearMap.mem_range_self _ w⟩ := by
  exact LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ w

/-- When `L` is unimodular, `[R^* : b(R)] = n / s ^ 2`. -/
theorem natCard_dualModNegToDual (hL : L.IsUnimodular) :
    Nat.card (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negToDual) =
      n / C.saturationIndex ^ 2 := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  rw [Nat.card_congr (C.dualModNegToDualEquiv hL).toEquiv]
  have hle : C.isotropicQuotientSaturation.map C.weightedPairing ≤
      LinearMap.range C.weightedPairing := fun _ ⟨w, _, hw⟩ ↦ ⟨w, hw⟩
  have hcard_mul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)).toAddSubgroup
  have hsub_card : Nat.card ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)) = C.saturationIndex := by
    rw [Nat.card_congr (Submodule.submoduleOfEquivOfLe hle).toEquiv,
      C.natCard_map_isotropicQuotientSaturation_weightedPairing]
  have hmul : Nat.card (LinearMap.range C.weightedPairing ⧸
        (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
          (LinearMap.range C.weightedPairing)) * C.saturationIndex = n / C.saturationIndex := by
    have hK := C.natCard_range_weightedPairing hL
    have : Nat.card (LinearMap.range C.weightedPairing) =
        Nat.card (LinearMap.range C.weightedPairing ⧸
          (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
            (LinearMap.range C.weightedPairing)) *
          Nat.card ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
            (LinearMap.range C.weightedPairing)) := hcard_mul
    rw [hK, hsub_card] at this
    exact this.symm
  rw [sq, ← Nat.div_div_eq_div_mul, ← hmul, Nat.mul_div_cancel _ C.saturationIndex_pos]

end TauCeti.IntegralLattice.SquareZeroCycle

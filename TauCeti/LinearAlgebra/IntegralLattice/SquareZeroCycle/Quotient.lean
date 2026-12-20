/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient
import TauCeti.LinearAlgebra.Submodule.Quotient
import Mathlib.LinearAlgebra.Quotient.Card
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation

/-!
# The ambient isotropic quotient of a square-zero cycle

For a cycle with span `M` and null class `δ`, project the cycle into the radical quotient
`E` of `δ^⊥`. The image of `M^⊥` is the orthogonal complement of the projected cycle in `E`.
Both restrictions are nondegenerate. For a nondegenerate ambient lattice, the saturation
index of the projection equals the original saturation index of the cycle.
The restriction isometries identify the cycle quotient and its saturation with the
corresponding projected lattices. Their discriminants are `n` and `n / s²`, respectively,
where `s` is the saturation index.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. (2) 114 (1981),
  267–322.
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560 (2015).
* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compos. Math. 151 (2015), 265–291.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

namespace SquareZeroCycle

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)
local notation "E" => L.isotropicQuotient C.nullClass

/-- The component vector in the domain of the isotropic quotient projection. -/
noncomputable def nullOrthogonalComp (i : ZMod n) : P :=
  ⟨C.comp i, C.nullOrthogonal_def ▸ C.comp_mem_nullOrthogonal i⟩

@[simp]
theorem coe_nullOrthogonalComp (i : ZMod n) : (C.nullOrthogonalComp i : L) = C.comp i := (rfl)

/-- The null class in the domain of the isotropic quotient projection. -/
noncomputable def nullOrthogonalNullClass : P :=
  ⟨C.nullClass, L.integralForm.self_mem_orthogonal_span_singleton C.integralForm_nullClass_self⟩

@[simp] theorem coe_nullOrthogonalNullClass : (C.nullOrthogonalNullClass : L) = C.nullClass := (rfl)

/-! ## The images `Mbar` of `M` and `R` of `K = M^⊥` in `E` -/

/-- The image `Dbar_i` of the `i`-th cycle component in `E`. -/
noncomputable def isotropicQuotientComp (i : ZMod n) : E :=
  L.isotropicQuotientMap C.nullClass (C.nullOrthogonalComp i)

theorem isotropicQuotientComp_def (i : ZMod n) :
    C.isotropicQuotientComp i = L.isotropicQuotientMap C.nullClass (C.nullOrthogonalComp i) := by
  rw [isotropicQuotientComp]

@[simp] theorem sum_isotropicQuotientComp : ∑ i : ZMod n, C.isotropicQuotientComp i = 0 := by
  have hsum : (∑ i : ZMod n, C.nullOrthogonalComp i) =
      C.nullOrthogonalNullClass := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, coe_nullOrthogonalComp, coe_nullOrthogonalNullClass] using
      C.nullClass_def.symm
  simp only [C.isotropicQuotientComp_def, ← map_sum, hsum]
  exact L.isotropicQuotientMap_self C.integralForm_nullClass_self

@[simp] theorem integralForm_isotropicQuotientComp (i j : ZMod n) :
    (E).integralForm
      (C.isotropicQuotientComp i) (C.isotropicQuotientComp j) =
      L.integralForm (C.comp i) (C.comp j) :=
  L.integralForm_restrictRadicalQuotientMap P _ _

/-- The sublattice `Mbar = ∑ ℤ Dbar_i` inside `E`. -/
noncomputable def isotropicQuotientCycle : Submodule ℤ E :=
  Submodule.span ℤ (Set.range C.isotropicQuotientComp)

/-- The projected cycle sublattice is the span of the projected component vectors. -/
theorem isotropicQuotientCycle_eq_span :
    C.isotropicQuotientCycle = Submodule.span ℤ (Set.range C.isotropicQuotientComp) := (rfl)

@[simp] theorem isotropicQuotientComp_mem_isotropicQuotientCycle (i : ZMod n) :
    C.isotropicQuotientComp i ∈ C.isotropicQuotientCycle :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `Mbar` is the image of `M` under `isotropicQuotientMap`. -/
theorem isotropicQuotientCycle_eq_map :
    C.isotropicQuotientCycle =
      (C.spanSubmodule.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass) := by
  have hspan : C.spanSubmodule.comap (P).subtype =
      Submodule.span ℤ (Set.range fun i ↦
        C.nullOrthogonalComp i) := by
    apply Submodule.map_injective_of_injective (P).injective_subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr
      (C.nullOrthogonal_def ▸ C.spanSubmodule_le_nullOrthogonal),
      Submodule.map_span, ← Set.range_comp]
    exact C.spanSubmodule_def
  rw [hspan, Submodule.map_span, ← Set.range_comp]
  exact C.isotropicQuotientCycle_eq_span

/-- An isotropic vector in the cycle span maps to zero in the ambient quotient. -/
private theorem isotropicQuotientMap_eq_zero_of_self_pairing {x : P}
    (hx : x.val ∈ C.spanSubmodule) (h : L.integralForm x x = 0) :
    L.isotropicQuotientMap C.nullClass x = 0 := by
  let y : C.spanSubmodule := ⟨x, hx⟩
  have hy : C.toCycleQuotient y = 0 := by
    by_contra hn
    have hlt := C.cycleQuotientLattice.isNegDef_iff.mp C.isNegDef_cycleQuotientLattice
      _ (Submodule.coe_eq_zero.not.mpr hn)
    have hpair : C.cycleQuotientLattice.integralForm (C.toCycleQuotient y)
        (C.toCycleQuotient y) = 0 :=
      (L.integralForm_restrictRadicalQuotientMap _ y y).trans h
    rw [← C.cycleQuotientLattice.integralForm_cast, hpair, Int.cast_zero] at hlt
    exact (lt_irrefl _ hlt)
  have hmem : y ∈ LinearMap.ker C.toCycleQuotient := hy
  rw [C.ker_toCycleQuotient, Submodule.mem_comap, Submodule.mem_span_singleton] at hmem
  obtain ⟨k, hk⟩ := hmem
  have heq : x = k • C.nullOrthogonalNullClass :=
    Subtype.ext hk.symm
  rw [heq, map_smul, nullOrthogonalNullClass,
    L.isotropicQuotientMap_self C.integralForm_nullClass_self,
    smul_zero]

/-- The sublattice generated by the projected components is nondegenerate. -/
instance instIsNondegenerateRestrictIsotropicQuotientCycle :
    ((E).restrict C.isotropicQuotientCycle).IsNondegenerate := by
  let N := C.isotropicQuotientCycle
  refine ⟨(nondegenerate_integralForm_iff _).mp
    (((E).restrict N).isSymm_integralForm.isRefl.nondegenerate_iff_separatingLeft.mpr ?_)⟩
  intro z hz
  obtain ⟨w, rfl⟩ := ((E).restrictCarrierEquiv N).surjective z
  have hw := hz ((E).restrictCarrierEquiv N w)
  rw [integralForm_restrictCarrierEquiv] at hw
  refine ((E).restrictCarrierEquiv N).map_eq_zero_iff.mpr (Subtype.ext ?_)
  have hm : w.val ∈ C.isotropicQuotientCycle := w.property
  rw [C.isotropicQuotientCycle_eq_map] at hm
  obtain ⟨x, hx, he⟩ := hm
  rw [← he, L.integralForm_restrictRadicalQuotientMap P] at hw
  exact he.symm.trans (C.isotropicQuotientMap_eq_zero_of_self_pairing hx hw)

/-- The image `R` of `K = M^⊥` in `E`. -/
noncomputable def isotropicQuotientOrthogonal : Submodule ℤ E :=
  (C.cycleOrthogonal.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass)

/-- `R` is the image of `K` under the projection from `δ^⊥` to `E`. -/
theorem isotropicQuotientOrthogonal_eq_map :
    C.isotropicQuotientOrthogonal =
      (C.cycleOrthogonal.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass) := (rfl)

/-- The image `R` of `K = M^⊥` in `E` equals the orthogonal complement `Mbar^⊥` of `Mbar` in `E`. -/
theorem isotropicQuotientOrthogonal_eq_orthogonal :
    C.isotropicQuotientOrthogonal =
      (E).integralForm.orthogonal C.isotropicQuotientCycle := by
  ext w
  rw [C.isotropicQuotientOrthogonal_eq_map, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, hxk, rfl⟩ m hm
    rw [isotropicQuotientCycle_eq_map] at hm
    obtain ⟨⟨y, hy⟩, hym, rfl⟩ := hm
    rw [(E).isSymm_integralForm.eq,
      L.integralForm_restrictRadicalQuotientMap P]
    have hxk' : x ∈ C.cycleOrthogonal := Submodule.mem_comap.mp hxk
    rw [C.cycleOrthogonal_def] at hxk'
    exact (L.isSymm_integralForm.eq x y).trans (hxk' y (Submodule.mem_comap.mp hym))
  · intro hw
    obtain ⟨⟨x, hx⟩, rfl⟩ := L.restrictRadicalQuotientMap_surjective P w
    refine ⟨⟨x, hx⟩, (C.mem_cycleOrthogonal_iff x).mpr fun i ↦ ?_, rfl⟩
    exact (L.integralForm_restrictRadicalQuotientMap P (C.nullOrthogonalComp i) ⟨x, hx⟩).symm.trans
      (hw (C.isotropicQuotientComp i) (C.isotropicQuotientComp_mem_isotropicQuotientCycle i))

@[simp] theorem mem_isotropicQuotientOrthogonal_iff (w : E) :
    w ∈ C.isotropicQuotientOrthogonal ↔
      ∀ i : ZMod n, (E).integralForm (C.isotropicQuotientComp i) w = 0 := by
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal, isotropicQuotientCycle]
  exact LinearMap.BilinForm.mem_orthogonal_span_range_iff

/-- `Mbar` and `R = Mbar^⊥` are disjoint in `E`. -/
theorem disjoint_isotropicQuotientCycle_isotropicQuotientOrthogonal :
    Disjoint C.isotropicQuotientCycle C.isotropicQuotientOrthogonal := by
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal]
  exact (E).disjoint_orthogonal_of_restrict_isNondegenerate
    C.isotropicQuotientCycle

/-- `R = Mbar^⊥` is nondegenerate. -/
instance instIsNondegenerateRestrictIsotropicQuotientOrthogonal :
    ((E).restrict C.isotropicQuotientOrthogonal).IsNondegenerate := by
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal]
  exact ((E).isNondegenerate_restrict_orthogonal_iff
    C.isotropicQuotientCycle).mpr
    C.instIsNondegenerateRestrictIsotropicQuotientCycle

/-- Projecting the cycle to the ambient quotient preserves the saturation index. -/
theorem natCard_torsion_isotropicQuotientCycle [L.IsNondegenerate] :
    Nat.card (Submodule.torsion ℤ (E ⧸ C.isotropicQuotientCycle)) =
      C.saturationIndex := by
  rw [C.isotropicQuotientCycle_eq_map, C.saturationIndex_def]
  exact L.natCard_torsion_quotient_isotropicQuotient C.isPrimitive_nullClass C.spanSubmodule
    C.nullClass_mem_spanSubmodule (C.nullOrthogonal_def ▸ C.spanSubmodule_le_nullOrthogonal)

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

@[simp] private theorem restrictQuotientMap_apply {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass))
    (x : S) : (C.restrictQuotientMap hSP hT x : E) =
      L.isotropicQuotientMap C.nullClass (Submodule.inclusion hSP x) := rfl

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

@[simp] private theorem radicalQuotientIsometryRestrictOfLe_apply [L.IsNondegenerate]
    {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ C.nullClass).comap S.subtype) (x : S) :
    (((E).restrictCarrierEquiv T).symm
      ((C.radicalQuotientIsometryRestrictOfLe hSP hT hker).carrierEquiv
        (L.restrictRadicalQuotientMap S x)) : E) =
      L.isotropicQuotientMap C.nullClass (Submodule.inclusion hSP x) := by
  delta radicalQuotientIsometryRestrictOfLe
  rw [Isometry.carrierEquiv_ofCarrierEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.equivOfSurjectiveOfKerEq_apply, restrictQuotientMap_apply]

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

/-- The saturated cycle quotient isometry sends a representative to its isotropic quotient class. -/
@[simp] theorem saturatedCycleQuotientIsometryRestrict_apply [L.IsNondegenerate]
    (x : C.saturationSubmodule) :
    (((E).restrictCarrierEquiv C.isotropicQuotientSaturation).symm
      (C.saturatedCycleQuotientIsometryRestrict.carrierEquiv (C.toSaturatedCycleQuotient x)) : E) =
      L.isotropicQuotientMap C.nullClass
        (Submodule.inclusion (C.nullOrthogonal_def ▸ C.saturationSubmodule_le_nullOrthogonal) x) :=
  C.radicalQuotientIsometryRestrictOfLe_apply
    (C.nullOrthogonal_def ▸ C.saturationSubmodule_le_nullOrthogonal)
    C.isotropicQuotientSaturation_eq_map C.ker_toSaturatedCycleQuotient x

/-- The cycle quotient isometry sends a representative to its isotropic quotient class. -/
@[simp] theorem cycleQuotientIsometryRestrict_apply [L.IsNondegenerate]
    (x : C.spanSubmodule) :
    (((E).restrictCarrierEquiv C.isotropicQuotientCycle).symm
      (C.cycleQuotientIsometryRestrict.carrierEquiv (C.toCycleQuotient x)) : E) =
      L.isotropicQuotientMap C.nullClass
        (Submodule.inclusion (C.nullOrthogonal_def ▸ C.spanSubmodule_le_nullOrthogonal) x) :=
  C.radicalQuotientIsometryRestrictOfLe_apply
    (C.nullOrthogonal_def ▸ C.spanSubmodule_le_nullOrthogonal)
    C.isotropicQuotientCycle_eq_map C.ker_toCycleQuotient x

/-- The discriminant of `Mbar` in `E` is `n`. -/
@[simp]
theorem discriminant_restrict_isotropicQuotientCycle [L.IsNondegenerate] :
    ((E).restrict C.isotropicQuotientCycle).discriminant = n := by
  rw [← C.cycleQuotientIsometryRestrict.discriminant_eq, C.discriminant_cycleQuotientLattice]

/-- The discriminant of `Mbar^sat` satisfies `disc(Mbar^sat) * s ^ 2 = n`. -/
theorem discriminant_restrict_isotropicQuotientSaturation_mul_saturationIndex_sq
    [L.IsNondegenerate] :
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

end SquareZeroCycle

end TauCeti.IntegralLattice

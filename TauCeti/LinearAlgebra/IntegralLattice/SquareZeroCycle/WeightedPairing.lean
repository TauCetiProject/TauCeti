/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.LinearAlgebra.LinearMap.Ker
import Mathlib.Algebra.Exact.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Data.ZMod.Cyclic
import TauCeti.Data.ZMod.Torsor

/-!
# The weighted pairing and discriminant quotient of a square-zero cycle

For a square-zero cycle `C : SquareZeroCycle L n`, let `E = L.isotropicQuotient C.nullClass`,
`Mbar = C.isotropicQuotientCycle`, and `R = C.isotropicQuotientOrthogonal = Mbar^⊥`. Here
`Dbar_i = C.isotropicQuotientComp i` and `s = C.saturationIndex` is the index
`[M^sat : M]` before projection. For nondegenerate `L` this equals `[Mbar^sat : Mbar]`.
This file defines the weighted pairing `c : E →ₗ[ℤ] ZMod n` given
by `c(w) = ∑ i, i * (Dbar_i · w)`, the restriction map `E →ₗ[ℤ] R^*` given by `w ↦ (κ ↦ -(w · κ))`,
and the map `b : R →ₗ[ℤ] R^*` given by `b(η)(κ) = -(η · κ)`.

The kernel of `w ↦ (-(w · -)|_R, c(w))` is `Mbar`. When `L` is nondegenerate, the image of
`Mbar^sat` under `c` is `(n / s)ℤ / nℤ`. If `E` is also unimodular, `E → R^*` is surjective and
the image of `E` under `c` is `sℤ / nℤ`.
`w ↦ c(w) mod c(Mbar^sat)` induces an isomorphism
`R^* / b(R) ≃ₗ[ℤ] c(E) / c(Mbar^sat)` of cardinality `n / s ^ 2`.
The explicit cyclic quotient is given by `dualQuotRangeNegToDualEquivSpanQuot`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981).
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560.
-/

public section

open Module Submodule

namespace TauCeti.IntegralLattice.SquareZeroCycle

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)
local notation "E" => L.isotropicQuotient C.nullClass

/-! ## The weighted pairing `c : E →ₗ[ℤ] ZMod n` and exact image of `Mbar → ℤ^n` -/

/-- The first moment of a character evaluated on the projected components. -/
noncomputable def dualWeightedPairing :
    Module.Dual ℤ C.isotropicQuotientCycle →ₗ[ℤ] ZMod n :=
  ∑ i : ZMod n, (Module.Dual.eval ℤ C.isotropicQuotientCycle
    ⟨C.isotropicQuotientComp i, C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩).smulRight i

/-- Evaluation of the first moment on a character. -/
theorem dualWeightedPairing_apply (f : Module.Dual ℤ C.isotropicQuotientCycle) :
    C.dualWeightedPairing f = ∑ i : ZMod n, i * ((f ⟨C.isotropicQuotientComp i,
      C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩ : ℤ) : ZMod n) := by
  unfold dualWeightedPairing
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    (LinearMap.smulRight_apply _ i f).trans (zsmul_eq_mul' i _)

/-- The weighted pairing `c : E →ₗ[ℤ] ZMod n`, `c(w) = ∑ i, i * (Dbar_i · w)`. -/
noncomputable def weightedPairing : E →ₗ[ℤ] ZMod n :=
  C.dualWeightedPairing.comp ((E).integralForm.compl₂ C.isotropicQuotientCycle.subtype)

/-- Explicit formula for `weightedPairing`. -/
theorem weightedPairing_apply (w : E) :
    C.weightedPairing w =
      ∑ i : ZMod n, i * (((E).integralForm (C.isotropicQuotientComp i) w : ℤ) : ZMod n) := by
  unfold weightedPairing
  rw [LinearMap.comp_apply, dualWeightedPairing_apply]
  simp only [LinearMap.compl₂_apply, Submodule.coe_subtype]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(E).isSymm_integralForm.eq w]

/-- Every cycle component lies in the kernel of `weightedPairing`. -/
@[simp]
theorem weightedPairing_isotropicQuotientComp (j : ZMod n) :
    C.weightedPairing (C.isotropicQuotientComp j) = 0 := by
  rw [weightedPairing_apply]
  have h := congrArg (Int.cast : ℤ → ZMod n)
    (C.integralForm_isotropicQuotientComp_sum_smul_isotropicQuotientComp
      (fun i ↦ (i.val : ℤ)) j)
  simp only [map_sum, map_zsmul, smul_eq_mul] at h
  push_cast at h
  simp only [ZMod.natCast_zmod_val] at h
  simp_rw [(E).isSymm_integralForm.eq _ (C.isotropicQuotientComp j)]
  rw [h]
  ring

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

/-- Every vector `v : ZMod n → ℤ` with sum `0` and weighted sum `0` modulo `n` is realized as
`j ↦ Dbar_j · u` for some `u ∈ Mbar`. -/
theorem exists_mem_isotropicQuotientCycle_integralForm_eq (v : ZMod n → ℤ)
    (hsum : ∑ j : ZMod n, v j = 0)
    (hw : ∑ j : ZMod n, j * (v j : ZMod n) = 0) :
    ∃ u ∈ C.isotropicQuotientCycle,
      ∀ j : ZMod n, (E).integralForm (C.isotropicQuotientComp j) u = v j := by
  obtain ⟨b, hb_sum, hb_diff⟩ := exists_sum_eq_zero_and_sub_sub_one_eq v hsum hw
  obtain ⟨a, ha⟩ := exists_forall_vadd_one_eq_add hb_sum
  have ha_diff (j : ZMod n) : a (j + 1) - a j = b j := by
    rw [add_comm, ← vadd_eq_add, ha, add_sub_cancel_left]
  refine ⟨∑ k : ZMod n, a k • C.isotropicQuotientComp k,
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (C.isotropicQuotientComp_mem_isotropicQuotientCycle k), fun j ↦ ?_⟩
  rw [C.integralForm_isotropicQuotientComp_sum_smul_isotropicQuotientComp]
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

/-- The map `b : R →ₗ[ℤ] R^*`, `b(η)(κ) = -(η · κ)`. -/
noncomputable def negToDual :
    C.isotropicQuotientOrthogonal →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal :=
  -((E).integralForm.restrict C.isotropicQuotientOrthogonal)


/-- Evaluation of `negToDual`. -/
@[simp]
theorem negToDual_apply (η κ : C.isotropicQuotientOrthogonal) :
    C.negToDual η κ = -(E).integralForm η κ := (rfl)

@[simp] theorem negPairingOnOrthogonal_coe (η : C.isotropicQuotientOrthogonal) :
    C.negPairingOnOrthogonal (η : E) = C.negToDual η := by
  ext κ
  rw [negPairingOnOrthogonal_apply, negToDual_apply]

theorem negPairingOnOrthogonal_comp_subtype :
    C.negPairingOnOrthogonal.comp C.isotropicQuotientOrthogonal.subtype = C.negToDual := by
  ext η : 1
  rw [LinearMap.comp_apply, Submodule.coe_subtype, negPairingOnOrthogonal_coe]

/-- `b : R → R^*` is injective because `R` is nondegenerate. -/
theorem negToDual_injective : Function.Injective C.negToDual := by
  rw [negToDual, LinearMap.coe_neg]
  exact neg_injective.comp ((E).integralForm_restrict_injective C.isotropicQuotientOrthogonal)

/-- The combined map `E →ₗ[ℤ] R^* × ZMod n`, `w ↦ (-(w · -)|_R, c(w))`. -/
noncomputable def negPairingOnOrthogonalProdWeightedPairing :
    E →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal × ZMod n :=
  C.negPairingOnOrthogonal.prod C.weightedPairing

/-- Evaluation of `negPairingOnOrthogonalProdWeightedPairing`. -/
@[simp]
theorem negPairingOnOrthogonalProdWeightedPairing_apply (w : E) :
    C.negPairingOnOrthogonalProdWeightedPairing w =
      (C.negPairingOnOrthogonal w, C.weightedPairing w) := (rfl)

/-- The kernel of `E → R^*` is `Mbar^sat`. -/
theorem ker_negPairingOnOrthogonal :
    LinearMap.ker C.negPairingOnOrthogonal = C.isotropicQuotientSaturation := by
  rw [C.isotropicQuotientSaturation_eq_orthogonal_isotropicQuotientOrthogonal]
  have he : C.negPairingOnOrthogonal =
      -(C.isotropicQuotientOrthogonal.dualRestrict.comp (LinearMap.flip (E).integralForm)) := by
    ext w κ
    rw [negPairingOnOrthogonal_apply, (E).isSymm_integralForm.eq]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, Submodule.dualRestrict_apply,
      LinearMap.flip_apply]
  rw [he, LinearMap.ker_neg, LinearMap.BilinForm.ker_dualRestrict_comp_flip]

/-- The first moment of the character induced by a cycle element is its weighted pairing. -/
theorem dualWeightedPairing_restrict (u : C.isotropicQuotientCycle) :
    C.dualWeightedPairing ((E).integralForm.restrict C.isotropicQuotientCycle u) =
      C.weightedPairing u.val := by
  unfold weightedPairing
  rw [LinearMap.comp_apply]
  apply congrArg C.dualWeightedPairing
  ext v
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.compl₂_apply, Submodule.coe_subtype,
    LinearMap.domRestrict_apply]

/-- The first moment vanishes exactly on the image of the restricted pairing. -/
theorem ker_dualWeightedPairing_eq_range :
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
    rw [dualWeightedPairing_apply] at hf
    obtain ⟨u, huM, hu⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hsum hf
    refine ⟨⟨u, huM⟩, LinearMap.ext_on_range
      ((Submodule.span_range_subtype_eq_top_iff _
        C.isotropicQuotientComp_mem_isotropicQuotientCycle).mpr
          C.isotropicQuotientCycle_eq_span.symm) fun i ↦ ?_⟩
    rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    exact ((E).isSymm_integralForm.eq u _).trans (hu i)
  · rintro ⟨⟨u, huM⟩, rfl⟩
    rw [dualWeightedPairing_restrict]
    exact LinearMap.mem_ker.mp (C.isotropicQuotientCycle_le_ker_weightedPairing huM)

/-- Every residue class occurs as the first moment of an integral character. -/
theorem dualWeightedPairing_surjective : Function.Surjective C.dualWeightedPairing := by
  have hc : Nat.card (LinearMap.range C.dualWeightedPairing) = Nat.card (ZMod n) := by
    rw [LinearMap.natCard_range_eq_index_ker, C.ker_dualWeightedPairing_eq_range,
      AddSubgroup.index_eq_card, Nat.card_zmod]
    exact (natCard_dual_quotient_range_integralForm_restrict _ _).trans
      C.discriminant_restrict_isotropicQuotientCycle
  exact LinearMap.range_eq_top.mp (Submodule.toAddSubgroup_eq_top.mp
    (AddSubgroup.eq_top_of_card_eq _ hc))

/-- The first moment identifies the discriminant quotient of the projected cycle with
the cyclic group of order `n`. -/
noncomputable def dualWeightedPairingEquiv :
    (Module.Dual ℤ C.isotropicQuotientCycle ⧸
      LinearMap.range ((E).integralForm.restrict C.isotropicQuotientCycle)) ≃ₗ[ℤ] ZMod n :=
  (LinearMap.exact_iff.mpr C.ker_dualWeightedPairing_eq_range).linearEquivOfSurjective
    C.dualWeightedPairing_surjective

@[simp] theorem dualWeightedPairingEquiv_mk (f : Module.Dual ℤ C.isotropicQuotientCycle) :
    C.dualWeightedPairingEquiv (Submodule.Quotient.mk f) = C.dualWeightedPairing f := by
  rw [dualWeightedPairingEquiv]
  exact ((LinearEquiv.symm_apply_eq _).mp
    (Function.Exact.linearEquivOfSurjective_symm_apply
      (LinearMap.exact_iff.mpr C.ker_dualWeightedPairing_eq_range)
      C.dualWeightedPairing_surjective f)).symm

/-- A vector `w ∈ E` with `c(w) = 0` differs from a vector of `Mbar` by an element of `R`. -/
theorem exists_mem_isotropicQuotientCycle_sub_mem_isotropicQuotientOrthogonal {w : E}
    (hw : C.weightedPairing w = 0) :
    ∃ u ∈ C.isotropicQuotientCycle, w - u ∈ C.isotropicQuotientOrthogonal := by
  have hf : (E).integralForm.compl₂ C.isotropicQuotientCycle.subtype w ∈
      LinearMap.ker C.dualWeightedPairing := LinearMap.mem_ker.mpr hw
  rw [C.ker_dualWeightedPairing_eq_range] at hf
  obtain ⟨u, hu⟩ := hf
  refine ⟨u, u.property, (C.mem_isotropicQuotientOrthogonal_iff _).mpr fun j ↦ ?_⟩
  have he := LinearMap.congr_fun hu
    ⟨C.isotropicQuotientComp j, C.isotropicQuotientComp_mem_isotropicQuotientCycle j⟩
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    LinearMap.compl₂_apply, Submodule.coe_subtype] at he
  rw [map_sub, (E).isSymm_integralForm.eq _ w, (E).isSymm_integralForm.eq _ u.val, he, sub_self]

/-- The weighted pairing cuts out the projected cycle inside its saturation. -/
theorem isotropicQuotientSaturation_inf_ker_weightedPairing :
    C.isotropicQuotientSaturation ⊓ LinearMap.ker C.weightedPairing =
      C.isotropicQuotientCycle := by
  apply le_antisymm
  · intro w hw
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hw
    obtain ⟨u, huM, hsubR⟩ :=
      C.exists_mem_isotropicQuotientCycle_sub_mem_isotropicQuotientOrthogonal hw.2
    have hsubSat : w - u ∈ (E).integralForm.orthogonal C.isotropicQuotientOrthogonal := by
      rw [← C.isotropicQuotientSaturation_eq_orthogonal_isotropicQuotientOrthogonal]
      exact C.isotropicQuotientSaturation.sub_mem hw.1
        (C.isotropicQuotientCycle_le_isotropicQuotientSaturation huM)
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
      ((E).disjoint_orthogonal_of_restrict_isNondegenerate C.isotropicQuotientOrthogonal))
      (w - u) hsubR hsubSat) ▸ huM
  · exact le_inf C.isotropicQuotientCycle_le_isotropicQuotientSaturation
      C.isotropicQuotientCycle_le_ker_weightedPairing

/-- The kernel of `w ↦ (-(w · -)|_R, c(w))` is `Mbar`. -/
theorem ker_negPairingOnOrthogonalProdWeightedPairing :
    LinearMap.ker C.negPairingOnOrthogonalProdWeightedPairing = C.isotropicQuotientCycle := by
  rw [negPairingOnOrthogonalProdWeightedPairing, LinearMap.ker_prod,
    C.ker_negPairingOnOrthogonal, C.isotropicQuotientSaturation_inf_ker_weightedPairing]


/-- When `E` is unimodular, `E → R^*` is surjective. -/
theorem negPairingOnOrthogonal_surjective (hE : (E).IsUnimodular) :
    Function.Surjective C.negPairingOnOrthogonal := by
  have hsat : Module.IsTorsionFree ℤ (E ⧸ C.isotropicQuotientOrthogonal) :=
    by rw [C.isotropicQuotientOrthogonal_eq_orthogonal]; infer_instance
  intro f
  obtain ⟨w, hw⟩ := hE.integralForm_compl₂_surjective
    C.isotropicQuotientOrthogonal hsat (-f)
  exact ⟨w, LinearMap.ext fun κ ↦ by simpa using congrArg Neg.neg (LinearMap.congr_fun hw κ)⟩

/-- When `L` is nondegenerate, the image of `Mbar^sat` under `weightedPairing`
  has cardinality `s`. -/
theorem natCard_map_isotropicQuotientSaturation_weightedPairing [L.IsNondegenerate] :
    Nat.card (C.isotropicQuotientSaturation.map C.weightedPairing) = C.saturationIndex := by
  calc
    Nat.card (C.isotropicQuotientSaturation.map C.weightedPairing) =
        Nat.card (C.isotropicQuotientSaturation.toAddSubgroup.map
          C.weightedPairing.toAddMonoidHom) :=
      congrArg (fun S : AddSubgroup (ZMod n) ↦ Nat.card S)
        (Submodule.map_toAddSubgroup C.weightedPairing C.isotropicQuotientSaturation)
    _ = C.saturationIndex := by
      rw [← AddSubgroup.relIndex_ker, ← AddSubgroup.inf_relIndex_left,
        ← LinearMap.ker_toAddSubgroup]
      -- Submodules and their underlying additive subgroups have the same intersection.
      change
        (C.isotropicQuotientSaturation ⊓ LinearMap.ker C.weightedPairing).toAddSubgroup.relIndex
          C.isotropicQuotientSaturation.toAddSubgroup = C.saturationIndex
      rw [C.isotropicQuotientSaturation_inf_ker_weightedPairing]
      exact (Submodule.natCard_quotient_submoduleOf C.isotropicQuotientCycle
        C.isotropicQuotientSaturation).symm.trans
          C.natCard_quotient_isotropicQuotientCycle_submoduleOf_isotropicQuotientSaturation

/-- When `L` is nondegenerate, the image of `Mbar^sat` under `weightedPairing`
  is `(n / s)ℤ / nℤ`. -/
theorem map_isotropicQuotientSaturation_weightedPairing_eq_span
    [L.IsNondegenerate] :
    C.isotropicQuotientSaturation.map C.weightedPairing =
      ℤ ∙ ((n / C.saturationIndex : ℕ) : ZMod n) := by
  apply Submodule.toAddSubgroup_injective
  rw [Submodule.span_singleton_toAddSubgroup_eq_zmultiples]
  exact
    AddSubgroup.eq_zmultiples_of_natCard_eq
      (C.isotropicQuotientSaturation.map C.weightedPairing).toAddSubgroup
      C.natCard_map_isotropicQuotientSaturation_weightedPairing

/-- The weighted pairing factors through restriction of characters from the saturation. -/
theorem weightedPairing_eq_comp_dualMap :
    C.weightedPairing = C.dualWeightedPairing.comp
      ((Submodule.inclusion C.isotropicQuotientCycle_le_isotropicQuotientSaturation).dualMap.comp
        ((E).integralForm.compl₂ C.isotropicQuotientSaturation.subtype)) := by
  refine LinearMap.ext fun x ↦ congrArg C.dualWeightedPairing ?_
  ext v
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.compl₂_apply,
    Submodule.coe_subtype, Submodule.coe_inclusion]

/-- Unimodularity gives every integral character of the saturated projected cycle. -/
theorem integralForm_compl₂_isotropicQuotientSaturation_surjective
    (hE : (E).IsUnimodular) :
    Function.Surjective ((E).integralForm.compl₂ C.isotropicQuotientSaturation.subtype) :=
  hE.integralForm_compl₂_surjective C.isotropicQuotientSaturation (by
    rw [C.isotropicQuotientSaturation_eq_orthogonal_isotropicQuotientOrthogonal]
    infer_instance)

/-- For nondegenerate `L` and surjective restriction to the dual of the saturation,
the image has cardinality `n / s`. -/
theorem natCard_range_weightedPairing [L.IsNondegenerate]
    (hE : Function.Surjective ((E).integralForm.compl₂ C.isotropicQuotientSaturation.subtype)) :
    Nat.card (LinearMap.range C.weightedPairing) = n / C.saturationIndex := by
  have hcard := natCard_range_comp_dualMap E
    C.isotropicQuotientCycle_le_isotropicQuotientSaturation
    (fun s ↦ (C.mem_isotropicQuotientSaturation_iff s).mp)
    C.dualWeightedPairing C.ker_dualWeightedPairing_eq_range
    hE
  rw [C.weightedPairing_eq_comp_dualMap, hcard,
    C.natCard_quotient_isotropicQuotientCycle_submoduleOf_isotropicQuotientSaturation]
  apply Nat.eq_div_of_mul_eq_left C.saturationIndex_pos.ne'
  simpa only [sq, mul_assoc] using
    C.discriminant_restrict_isotropicQuotientSaturation_mul_saturationIndex_sq

/-- For nondegenerate `L` and surjective restriction to the dual of the saturation,
the image is `sℤ / nℤ`. -/
theorem range_weightedPairing_eq_span [L.IsNondegenerate]
    (hE : Function.Surjective ((E).integralForm.compl₂ C.isotropicQuotientSaturation.subtype)) :
    LinearMap.range C.weightedPairing = ℤ ∙ (C.saturationIndex : ZMod n) := by
  apply Submodule.toAddSubgroup_injective
  rw [Submodule.span_singleton_toAddSubgroup_eq_zmultiples]
  have h := AddSubgroup.eq_zmultiples_of_natCard_eq
    (LinearMap.range C.weightedPairing).toAddSubgroup
    (C.natCard_range_weightedPairing hE)
  rw [Nat.div_div_self C.saturationIndex_dvd (NeZero.ne n)] at h
  exact h

/-- If the negative pairing is surjective, the map `w ↦ c(w) mod c(Mbar^sat)` induces an isomorphism
`R^* / b(R) ≃ₗ[ℤ] c(E) / c(Mbar^sat)`. -/
noncomputable def dualQuotRangeNegToDualEquivWeightedPairingQuot
    (hs : Function.Surjective C.negPairingOnOrthogonal) :
    (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negToDual) ≃ₗ[ℤ]
      (LinearMap.range C.weightedPairing ⧸
        (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
          (LinearMap.range C.weightedPairing)) :=
  LinearMap.equivOfSurjectiveOfKerEq
    (g := (LinearMap.range C.negToDual).mkQ.comp C.negPairingOnOrthogonal)
    (h := ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)).mkQ.comp C.weightedPairing.rangeRestrict)
    ((Submodule.mkQ_surjective _).comp hs)
    ((Submodule.mkQ_surjective _).comp (LinearMap.surjective_rangeRestrict C.weightedPairing))
    (by
      rw [← C.negPairingOnOrthogonal_comp_subtype]
      exact LinearMap.ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict
        C.negPairingOnOrthogonal C.isotropicQuotientOrthogonal C.isotropicQuotientSaturation
        C.weightedPairing C.ker_negPairingOnOrthogonal
        C.isotropicQuotientOrthogonal_le_ker_weightedPairing (by
          intro w hw
          obtain ⟨u, hu, hr⟩ :=
            C.exists_mem_isotropicQuotientCycle_sub_mem_isotropicQuotientOrthogonal hw
          exact Submodule.mem_sup.mpr ⟨u,
            C.isotropicQuotientCycle_le_isotropicQuotientSaturation hu,
            w - u, hr, by abel⟩))

/-- For `w ∈ E`, `dualQuotRangeNegToDualEquivWeightedPairingQuot` sends the class of `-(w · -)|_R`
to the class of `c(w)`. -/
@[simp] theorem dualQuotRangeNegToDualEquivWeightedPairingQuot_mk
    (hs : Function.Surjective C.negPairingOnOrthogonal) (w : E) :
    C.dualQuotRangeNegToDualEquivWeightedPairingQuot hs
      (Submodule.Quotient.mk (C.negPairingOnOrthogonal w)) =
      Submodule.Quotient.mk ⟨C.weightedPairing w, LinearMap.mem_range_self _ w⟩ := by
  have hw :
      C.dualQuotRangeNegToDualEquivWeightedPairingQuot hs
        (((LinearMap.range C.negToDual).mkQ.comp C.negPairingOnOrthogonal) w) =
      (((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
        (LinearMap.range C.weightedPairing)).mkQ.comp C.weightedPairing.rangeRestrict) w :=
    LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ w
  have hwRange : C.weightedPairing.rangeRestrict w =
      ⟨C.weightedPairing w, LinearMap.mem_range_self _ w⟩ :=
    Subtype.ext (LinearMap.codRestrict_apply _ _ w)
  simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, hwRange] using hw

/-- For nondegenerate `L` and unimodular `E`, the discriminant group of the orthogonal
complement is the quotient of the multiples of `s` by the multiples of `n / s` in `ZMod n`. -/
noncomputable def dualQuotRangeNegToDualEquivSpanQuot [L.IsNondegenerate]
    (hE : (E).IsUnimodular) :
    (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negToDual) ≃ₗ[ℤ]
      ((ℤ ∙ (C.saturationIndex : ZMod n)) ⧸
        (ℤ ∙ ((n / C.saturationIndex : ℕ) : ZMod n)).submoduleOf
          (ℤ ∙ (C.saturationIndex : ZMod n))) :=
  (C.dualQuotRangeNegToDualEquivWeightedPairingQuot
    (C.negPairingOnOrthogonal_surjective hE)).trans
      (Submodule.subquotientEquivOfEq _ _ _ _
        C.map_isotropicQuotientSaturation_weightedPairing_eq_span
        (C.range_weightedPairing_eq_span
          (C.integralForm_compl₂_isotropicQuotientSaturation_surjective hE)))

/-- The discriminant group comparison sends the negative pairing with `w` to the residue
class of its weighted pairing in the cyclic quotient. -/
@[simp] theorem dualQuotRangeNegToDualEquivSpanQuot_mk [L.IsNondegenerate]
    (hE : (E).IsUnimodular) (w : E) :
    C.dualQuotRangeNegToDualEquivSpanQuot hE
      (Submodule.Quotient.mk (C.negPairingOnOrthogonal w)) =
      Submodule.Quotient.mk ⟨C.weightedPairing w, by
        rw [← C.range_weightedPairing_eq_span
          (C.integralForm_compl₂_isotropicQuotientSaturation_surjective hE)]
        exact LinearMap.mem_range_self _ w⟩ := by
  let e := Submodule.subquotientEquivOfEq _ _ _ _
    C.map_isotropicQuotientSaturation_weightedPairing_eq_span
    (C.range_weightedPairing_eq_span
      (C.integralForm_compl₂_isotropicQuotientSaturation_surjective hE))
  exact (congrArg e (C.dualQuotRangeNegToDualEquivWeightedPairingQuot_mk
    (C.negPairingOnOrthogonal_surjective hE) w)).trans
    (Submodule.subquotientEquivOfEq_mk _ _ _ _ _ _
      ⟨C.weightedPairing w, LinearMap.mem_range_self _ w⟩)

/-- For nondegenerate `L` and unimodular `E`, `[R^* : b(R)] = n / s ^ 2`. -/
theorem natCard_dual_quotient_range_negToDual [L.IsNondegenerate]
    (hE : (E).IsUnimodular) :
    Nat.card (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negToDual) =
      n / C.saturationIndex ^ 2 := by
  rw [Nat.card_congr (C.dualQuotRangeNegToDualEquivWeightedPairingQuot
    (C.negPairingOnOrthogonal_surjective hE)).toEquiv]
  let S := (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
    (LinearMap.range C.weightedPairing)
  have hle : C.isotropicQuotientSaturation.map C.weightedPairing ≤
      LinearMap.range C.weightedPairing := LinearMap.map_le_range
  have hsub_card : Nat.card S = C.saturationIndex := by
    rw [Nat.card_congr (Submodule.submoduleOfEquivOfLe hle).toEquiv,
      C.natCard_map_isotropicQuotientSaturation_weightedPairing]
  have hindex : Nat.card (LinearMap.range C.weightedPairing ⧸ S) =
      Nat.card (LinearMap.range C.weightedPairing) / Nat.card S := by
    refine (AddSubgroup.index_eq_card S.toAddSubgroup).symm.trans ?_
    rw [AddSubgroup.index_eq_card_sub]
    exact congrArg (fun T : Set (LinearMap.range C.weightedPairing) ↦
      Nat.card (LinearMap.range C.weightedPairing) / Nat.card T) (Submodule.coe_toAddSubgroup S)
  have hs := C.integralForm_compl₂_isotropicQuotientSaturation_surjective hE
  rw [hindex, C.natCard_range_weightedPairing hs, hsub_card, Nat.div_div_eq_div_mul, sq]

end TauCeti.IntegralLattice.SquareZeroCycle

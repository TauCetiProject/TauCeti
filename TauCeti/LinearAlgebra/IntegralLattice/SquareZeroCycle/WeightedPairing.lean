/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.Data.ZMod.Cyclic
import TauCeti.Data.ZMod.Torsor
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The weighted pairing and discriminant quotient of a square-zero cycle

For a square-zero cycle `C : SquareZeroCycle L n`, let `E = L.isotropicQuotient C.nullClass`,
`Mbar = C.isotropicQuotientCycle`, and `R = C.isotropicQuotientOrthogonal = Mbar^⊥`. Here
`Dbar_i = C.isotropicQuotientComp i` and `s = C.saturationIndex` is the index
`[M^sat : M]` before projection. For nondegenerate `L` this equals `[Mbar^sat : Mbar]`.
This file defines the weighted pairing `c : E →ₗ[ℤ] ZMod n` given
by `c(w) = ∑ i, i * (Dbar_i · w)`, the restriction map `E →ₗ[ℤ] R^*` given by `w ↦ (κ ↦ -(w · κ))`,
and the map `b : R →ₗ[ℤ] R^*` given by `b(η)(κ) = -(κ · η)`.

The kernel of `w ↦ (-(w · -)|_R, c(w))` is `Mbar`. When `L` is nondegenerate, the image of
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

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)
local notation "E" => L.isotropicQuotient C.nullClass

/-! ## The weighted pairing `c : E →ₗ[ℤ] ZMod n` and exact image of `Mbar → ℤ^n` -/

/-- The first moment of a character evaluated on the projected components. -/
noncomputable def dualWeightedPairing :
    Module.Dual ℤ C.isotropicQuotientCycle →ₗ[ℤ] ZMod n where
  toFun f := ∑ i : ZMod n, i * ((f ⟨C.isotropicQuotientComp i,
    C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩ : ℤ) : ZMod n)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Evaluation of the first moment on a character. -/
theorem dualWeightedPairing_apply (f : Module.Dual ℤ C.isotropicQuotientCycle) :
    C.dualWeightedPairing f = ∑ i : ZMod n, i * ((f ⟨C.isotropicQuotientComp i,
      C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩ : ℤ) : ZMod n) := (rfl)

/-- The weighted pairing `c : E →ₗ[ℤ] ZMod n`, `c(w) = ∑ i, i * (Dbar_i · w)`. -/
noncomputable def weightedPairing : E →ₗ[ℤ] ZMod n :=
  C.dualWeightedPairing.comp ((E).integralForm.compl₂ C.isotropicQuotientCycle.subtype)

/-- Explicit formula for `weightedPairing`. -/
theorem weightedPairing_apply (w : E) :
    C.weightedPairing w =
      ∑ i : ZMod n, i * (((E).integralForm (C.isotropicQuotientComp i) w : ℤ) : ZMod n) := by
  refine (C.dualWeightedPairing_apply ((E).integralForm w ∘ₗ
    C.isotropicQuotientCycle.subtype)).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  exact (E).isSymm_integralForm.eq w _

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
  obtain ⟨b, hb_sum, hb_diff⟩ := exists_sum_eq_zero_and_sub_sub_one_eq v hsum hw
  obtain ⟨a, ha⟩ := exists_forall_vadd_one_eq_add hb_sum
  have ha_diff (j : ZMod n) : a (j + 1) - a j = b j := by
    rw [add_comm, ← vadd_eq_add, ha, add_sub_cancel_left]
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
  rw [weightedPairing_apply] at hw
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
    by rw [C.isotropicQuotientOrthogonal_eq_orthogonal]; infer_instance
  intro f
  obtain ⟨w, hw⟩ := hE.integralForm_compl₂_surjective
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
    simp only [f, LinearMap.range_comp, Submodule.range_subtype]
  rw [← hrange, ← C.natCard_quotient_isotropicQuotientSaturation, ← hker]
  exact (Nat.card_congr f.quotKerEquivRange.toEquiv).symm

/-- The image of `Mbar^sat` under `weightedPairing` is `(n / s)ℤ / nℤ`. -/
theorem map_isotropicQuotientSaturation_weightedPairing_toAddSubgroup_eq_zmultiples
    [L.IsNondegenerate] :
    (C.isotropicQuotientSaturation.map C.weightedPairing).toAddSubgroup =
      AddSubgroup.zmultiples ((n / C.saturationIndex : ℕ) : ZMod n) :=
  AddSubgroup.eq_zmultiples_of_natCard_zmod
    (C.isotropicQuotientSaturation.map C.weightedPairing).toAddSubgroup C.saturationIndex_dvd
    C.natCard_map_isotropicQuotientSaturation_weightedPairing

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
    obtain ⟨u, huM, hu⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hsum hf
    refine ⟨⟨u, huM⟩, LinearMap.ext_on_range
      ((Submodule.span_range_subtype_eq_top_iff _
        C.isotropicQuotientComp_mem_isotropicQuotientCycle).mpr
          C.isotropicQuotientCycle_eq_span.symm) fun i ↦ ?_⟩
    exact ((E).isSymm_integralForm.eq u _).trans (hu i)
  · rintro ⟨⟨u, huM⟩, rfl⟩
    exact LinearMap.mem_ker.mp (C.isotropicQuotientCycle_le_ker_weightedPairing huM)

/-- The weighted pairing factors through restriction of characters from the saturation. -/
theorem weightedPairing_eq_comp_dualMap :
    C.weightedPairing = C.dualWeightedPairing.comp
      ((Submodule.inclusion C.isotropicQuotientCycle_le_isotropicQuotientSaturation).dualMap.comp
        ((E).integralForm.compl₂ C.isotropicQuotientSaturation.subtype)) :=
  -- The dual inclusion precomposes a character with the inclusion of the cycle.
  LinearMap.ext fun _ ↦ rfl

/-- The image of `E` under `weightedPairing` has cardinality `n / s`. -/
theorem natCard_range_weightedPairing (hL : L.IsUnimodular) :
    Nat.card (LinearMap.range C.weightedPairing) = n / C.saturationIndex := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hE : (E).IsUnimodular := L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self
  have hcard := natCard_range_comp_dualMap E
    C.isotropicQuotientCycle_le_isotropicQuotientSaturation
    (fun s ↦ (C.mem_isotropicQuotientSaturation_iff s).mp)
    C.dualWeightedPairing C.ker_dualWeightedPairing_eq_range
    (hE.integralForm_compl₂_surjective C.isotropicQuotientSaturation
      (by rw [C.isotropicQuotientSaturation_eq_orthogonal_orthogonal]; infer_instance))
  rw [C.weightedPairing_eq_comp_dualMap, hcard, C.natCard_quotient_isotropicQuotientSaturation]
  obtain ⟨k, hk⟩ := C.saturationIndex_sq_dvd
  have hdisc : ((E).restrict C.isotropicQuotientSaturation).discriminant = k :=
    Nat.eq_of_mul_eq_mul_right (pow_pos C.saturationIndex_pos 2)
      (C.discriminant_restrict_isotropicQuotientSaturation_mul_saturationIndex_sq.trans
        (hk.trans (mul_comm _ _)))
  rw [hdisc]
  refine Eq.trans ?_ (congrArg (· / C.saturationIndex) hk.symm)
  rw [sq, mul_assoc, Nat.mul_div_cancel_left _ C.saturationIndex_pos, mul_comm]

/-- When `L` is unimodular, the image of `E` under `weightedPairing` is `sℤ / nℤ`. -/
theorem range_weightedPairing_toAddSubgroup_eq_zmultiples (hL : L.IsUnimodular) :
    (LinearMap.range C.weightedPairing).toAddSubgroup =
      AddSubgroup.zmultiples ((C.saturationIndex : ℕ) : ZMod n) := by
  have h := AddSubgroup.eq_zmultiples_of_natCard_zmod
    (LinearMap.range C.weightedPairing).toAddSubgroup
    (Nat.div_dvd_of_dvd C.saturationIndex_dvd) (C.natCard_range_weightedPairing hL)
  rw [Nat.div_div_self C.saturationIndex_dvd (NeZero.ne n)] at h
  exact h

/-- If `ker b = Msat`, `M ≤ Msat`, `c` kills `R` and `ker c ≤ M ⊔ R`, then the kernel of
`b` modulo `b(R)` equals the kernel of the range restriction of `c` modulo `c(Msat)`. -/
private theorem ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict
    {K : Type*} [Ring K] {E' G H : Type*} [AddCommGroup E'] [AddCommGroup G]
    [AddCommGroup H]
    [Module K E'] [Module K G] [Module K H] (R M Msat : Submodule K E') (c : E' →ₗ[K] G)
    (b : E' →ₗ[K] H)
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
    rw [LinearMap.comp_apply, Submodule.coe_subtype] at hη
    refine ⟨w - η.val, ?_, by rw [map_sub, hR_le η.property, sub_zero,
      LinearMap.rangeRestrict, LinearMap.codRestrict_apply]⟩
    rw [← hker_b, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      hη, sub_self]
  · rintro ⟨s, hs, hsw⟩
    -- The range restriction has the same value after coercion to G.
    rw [LinearMap.rangeRestrict, LinearMap.codRestrict_apply] at hsw
    obtain ⟨u, huM, hR⟩ := hdecomp (w - s) (by rw [map_sub, hsw, sub_self])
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
    (ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict
      C.isotropicQuotientOrthogonal C.isotropicQuotientCycle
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
theorem natCard_dual_quotient_range_negToDual (hL : L.IsUnimodular) :
    Nat.card (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negToDual) =
      n / C.saturationIndex ^ 2 := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  rw [Nat.card_congr (C.dualModNegToDualEquiv hL).toEquiv]
  have hle : C.isotropicQuotientSaturation.map C.weightedPairing ≤
      LinearMap.range C.weightedPairing := fun _ ⟨w, _, hw⟩ ↦ ⟨w, hw⟩
  have hcard_mul := Submodule.card_eq_card_quotient_mul_card
    ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing))
  have hsub_card : Nat.card ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)) = C.saturationIndex := by
    rw [Nat.card_congr (Submodule.submoduleOfEquivOfLe hle).toEquiv,
      C.natCard_map_isotropicQuotientSaturation_weightedPairing]
  have hmul : Nat.card (LinearMap.range C.weightedPairing ⧸
        (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
          (LinearMap.range C.weightedPairing)) * C.saturationIndex = n / C.saturationIndex := by
    rw [C.natCard_range_weightedPairing hL, hsub_card, mul_comm] at hcard_mul
    exact hcard_mul.symm
  rw [sq, ← Nat.div_div_eq_div_mul, ← hmul, Nat.mul_div_cancel _ C.saturationIndex_pos]

end TauCeti.IntegralLattice.SquareZeroCycle

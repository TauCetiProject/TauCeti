/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Completion
public import TauCeti.NumberTheory.LocalField.UnitFiltration.PadicModule
public import TauCeti.NumberTheory.Padics.IwasawaLog
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.NumberTheory.LocalField.DeepUnits.Basic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# The Iwasawa logarithm of a finite extension of `ℚ_[p]`

The p-adic absolute value on a finite extension of `ℚ_[p]` permits the construction
`TauCeti.localIwasawaLog` on its given topological field. The resulting logarithm uses the
principal-unit series and vanishes at the rational prime `p`. The construction uses a power
that brings an element into the product of the principal units and the powers of `p`.

The logarithm on integral units has kernel the roots of unity and the same image as on principal
units. The image is an open `ℤ_[p]`-submodule of the field. For absolute ramification index
one and odd `p`, the logarithm on principal units identifies them with `p 𝒪[K]`.
The logarithm on the pro-`p` completion of the integral units becomes an isomorphism after
extending scalars to `ℚ_[p]`.

## Main results

* `TauCeti.finiteExtensionIwasawaLog` and `TauCeti.finiteExtensionIwasawaLogHom` are the normalized
  logarithm and its bundled restriction to the multiplicative group.
* `TauCeti.finiteExtensionIwasawaLog_eq_zero_iff` characterizes its kernel on integral units.
* `TauCeti.principalUnitIwasawaLog` is the linear logarithm on principal units, with open range.
* `TauCeti.integralUnitIwasawaLogRatEquiv` is the rationalized logarithm on the completed units.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Proposition 5.4.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  [arXiv:2412.04241v2](https://arxiv.org/abs/2412.04241v2), §3.1 for the normalization used
  in local dilogarithm calculations.
-/

public section

open ValuativeRel NormedSpace Multiplicative
open scoped TensorProduct

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

private theorem norm_sub_one_lt_one_of_mem_unitFiltration_one {u : Kˣ}
    (hu : u ∈ unitFiltration K 1) :
    let _ := padicNormedField K p
    ‖(u : K) - 1‖ < 1 := by
  let _ := padicNormedField K p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [← norm_one (α := K), lt_iff_not_ge, padicNormedField_norm_le_norm_iff p, map_one]
  exact ((mem_unitFiltration_iff_valuation_le hπ).mp hu).2.trans_lt
    (by simpa using Valuation.integer.v_irreducible_lt_one hπ) |>.not_ge

variable (K) in
/-- Every nonzero element of a finite extension of `ℚ_[p]` has a positive power which, after
multiplication by a suitable power of `p`, is a principal unit. -/
theorem hasIwasawaDecomposition_finitePadicExtension :
    let _ := padicNormedField K p
    HasIwasawaDecomposition p K := by
  let _ := padicNormedField K p
  have := FinitePadicExtension.charZero K p
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hval : normalizedValuation K (Units.mk0 (p : K) hp) ≠ 1 := by
    intro h
    have := (mem_unitFiltration_zero (Units.mk0 (p : K) hp)).mp
      (by rwa [← ker_normalizedValuation, MonoidHom.mem_ker])
    exact (valuation_residuePrime_lt_one K p).ne (by simpa using this)
  obtain ⟨N, hN, hpow⟩ := exists_forall_pow_eq_mem_unitFiltration_mul_zpow 1 hval
  refine hasIwasawaDecomposition_iff.mpr fun x hx ↦ ?_
  obtain ⟨u, hu, m, hm⟩ := hpow (Units.mk0 x hx)
  have heq : x ^ N = (u : K) * (p : K) ^ m := by
    simpa using congrArg (Units.val : Kˣ → K) hm
  refine ⟨N, Nat.pos_of_ne_zero hN, m, ?_⟩
  rw [heq, mul_assoc, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, mul_one]
  exact norm_sub_one_lt_one_of_mem_unitFiltration_one p hu

variable (K) in
/-- The Iwasawa logarithm on a finite extension `K` of `ℚ_[p]`, with value zero at `p` and at
zero. Its restriction to the principal units is the logarithm series. -/
noncomputable def finiteExtensionIwasawaLog (x : K) : K :=
  letI := padicNormedField K p
  localIwasawaLog p K x

variable (K) in
/-- On the given field endowed with its spectral norm, the finite-extension logarithm is
the general Iwasawa logarithm. -/
theorem finiteExtensionIwasawaLog_def (x : K) :
    let _ := padicNormedField K p
    finiteExtensionIwasawaLog K p x = localIwasawaLog p K x :=
  (rfl)

variable (K) in
/-- The finite-extension logarithm has the defining properties of the Iwasawa logarithm for
the spectral p-adic norm. -/
theorem isIwasawaLog_finiteExtensionIwasawaLog :
    let _ := padicNormedField K p
    IsIwasawaLog p (finiteExtensionIwasawaLog K p) := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  exact isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_finitePadicExtension K p)

variable (K) in
/-- The totalized Iwasawa logarithm is zero at zero. -/
@[simp] theorem finiteExtensionIwasawaLog_zero : finiteExtensionIwasawaLog K p 0 = 0 := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_zero

variable (K) in
/-- The Iwasawa logarithm is normalized to vanish at the rational prime `p`. -/
@[simp] theorem finiteExtensionIwasawaLog_natCast_p : finiteExtensionIwasawaLog K p p = 0 := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_p

/-- On principal units the Iwasawa logarithm agrees with the logarithm series. -/
theorem finiteExtensionIwasawaLog_eq_log {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    finiteExtensionIwasawaLog K p (u : K) = log (u : K) := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_of_norm_sub_one_lt_one
    (norm_sub_one_lt_one_of_mem_unitFiltration_one p hu)

variable (K) in
/-- The Iwasawa logarithm on the multiplicative group of a finite extension of `ℚ_[p]`, as a
continuous homomorphism to the additive field. -/
noncomputable def finiteExtensionIwasawaLogHom : Kˣ →ₜ* Multiplicative K := by
  letI := padicNormedField K p
  have hlog := isIwasawaLog_finiteExtensionIwasawaLog K p
  let f : Kˣ →* Multiplicative K :=
    { toFun := fun u ↦ ofAdd (finiteExtensionIwasawaLog K p (u : K))
      map_one' := by simpa only [Units.val_one, ofAdd_zero] using congrArg ofAdd hlog.map_one
      map_mul' := fun u v ↦ congrArg ofAdd (hlog.map_mul u.ne_zero v.ne_zero) }
  refine ⟨f, continuous_of_continuousAt_one f ?_⟩
  let U := (isOpen_unitFiltration (K := K) 1).isOpenEmbedding_subtypeVal
  refine (U.continuousAt_iff (x := (1 : unitFiltration K 1))).mp ?_
  refine ((continuous_ofAdd.comp
    (continuous_log_unitFiltration (K := K) p le_rfl)).continuousAt
      (x := (1 : unitFiltration K 1))).congr ?_
  exact Filter.Eventually.of_forall fun u ↦
    congrArg ofAdd (finiteExtensionIwasawaLog_eq_log p u.property).symm

variable (K) in
/-- Evaluation of the bundled Iwasawa logarithm on a nonzero element. -/
@[simp]
theorem finiteExtensionIwasawaLogHom_apply (u : Kˣ) :
    finiteExtensionIwasawaLogHom K p u = ofAdd (finiteExtensionIwasawaLog K p (u : K)) :=
  (rfl)

/-- On integral units the zeroes of the Iwasawa logarithm are exactly the roots of unity.
The assertion includes roots of `p`-power order. -/
theorem finiteExtensionIwasawaLog_eq_zero_iff {u : Kˣ} (hu : u ∈ unitFiltration K 0) :
    finiteExtensionIwasawaLog K p (u : K) = 0 ↔ IsOfFinOrder u := by
  let _ := padicNormedField K p
  have := FinitePadicExtension.charZero K p
  have hlog := isIwasawaLog_finiteExtensionIwasawaLog K p
  refine ⟨fun hz ↦ ?_, fun hfin ↦ ?_⟩
  · let i := absoluteRamificationIndex K p + 1
    have hi : absoluteRamificationIndex K p < (p - 1) * i :=
      absoluteRamificationIndex_lt_sub_one_mul_of_lt (Nat.lt_succ_self _)
    let n := (unitFiltration K i).relIndex (unitFiltration K 0)
    have hn : n ≠ 0 := Subgroup.relIndex_ne_zero
    have hu' : u ^ n ∈ unitFiltration K i := Subgroup.pow_relIndex_mem _ hu
    have he : log ((u ^ n : Kˣ) : K) = 0 := by
      rw [← finiteExtensionIwasawaLog_eq_log p (unitFiltration_antitone (by simp [i]) hu'),
        Units.val_pow_eq_pow_val, hlog.map_pow u.ne_zero, hz, mul_zero]
    have h := log_unitFiltration_injective hi (a₁ := ⟨u ^ n, hu'⟩) (a₂ := 1) (by simpa using he)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, congrArg Subtype.val h⟩
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact hlog.eq_zero_of_pow_eq_one hn (by simpa using congrArg Units.val h)

/-- The Iwasawa logarithm is injective on a step of the filtration beyond the ramification
bound, even when it has a kernel on the full group of principal units. -/
theorem injective_finiteExtensionIwasawaLog_unitFiltration {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) :
    Function.Injective
      (fun u : unitFiltration K i ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) := by
  intro u v huv
  have hi₀ : 1 ≤ i := Nat.pos_of_ne_zero fun hi₀ ↦ by simp [hi₀] at hi
  apply log_unitFiltration_injective hi
  exact (finiteExtensionIwasawaLog_eq_log p (unitFiltration_antitone hi₀ u.property)).symm.trans
    (huv.trans (finiteExtensionIwasawaLog_eq_log p (unitFiltration_antitone hi₀ v.property)))

/-- For every sufficiently deep step of the unit filtration, the image of the Iwasawa logarithm
is the corresponding power of the maximal ideal inside the field. -/
theorem range_finiteExtensionIwasawaLog_unitFiltration {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) :
    Set.range (fun u : unitFiltration K i ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) =
      Subtype.val '' ((𝓂[K] ^ i : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  have hi₀ : 1 ≤ i := Nat.pos_of_ne_zero fun hi₀ ↦ by simp [hi₀] at hi
  let e := deepUnitExpLogEquiv K hi
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, (e u).toAdd.property, by
      dsimp only
      rw [coe_deepUnitExpLogEquiv_apply, finiteExtensionIwasawaLog_eq_log p
        (unitFiltration_antitone hi₀ u.property)]⟩
  · rintro ⟨x, hx, rfl⟩
    let u := e.symm (ofAdd ⟨x, hx⟩)
    refine ⟨u, ?_⟩
    dsimp only
    rw [finiteExtensionIwasawaLog_eq_log p (unitFiltration_antitone hi₀ u.property),
      ← coe_deepUnitExpLogEquiv_apply hi]
    simp [u, e]

-- The coercion simp rules expand the principal component into a product before this rule can match.
/-- Removing the Teichmüller factor of an integral unit preserves its Iwasawa logarithm. -/
theorem finiteExtensionIwasawaLog_principalComponent (u : unitFiltration K 0) :
    finiteExtensionIwasawaLog K p (((unitFiltrationZeroEquivProd K u).2 : Kˣ) : K) =
      finiteExtensionIwasawaLog K p ((u : Kˣ) : K) := by
  let _ := padicNormedField K p
  have hlog := isIwasawaLog_finiteExtensionIwasawaLog K p
  let a := unitFiltrationZeroEquivProd K u
  have hu : (u : Kˣ) = (a.1 : Kˣ) * (a.2 : Kˣ) := by
    simpa only [a, ContinuousMulEquiv.symm_apply_apply] using
      coe_unitFiltrationZeroEquivProd_symm_apply K a
  have hroot : IsOfFinOrder (a.1 : Kˣ) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card 𝓀[K] - 1, ?_, ?_⟩
    · exact Nat.sub_pos_of_lt Finite.one_lt_card
    · exact (mem_rootsOfUnity _ _).mp a.1.property
  have ha₀ := torsion_units_le_unitFiltration_zero K ((CommGroup.mem_torsion _).mpr hroot)
  have he := (finiteExtensionIwasawaLog_eq_zero_iff p ha₀).mpr hroot
  calc
    _ = finiteExtensionIwasawaLog K p ((a.1 : Kˣ) : K) +
        finiteExtensionIwasawaLog K p ((a.2 : Kˣ) : K) := by rw [he, zero_add]
    _ = _ := by rw [hu, Units.val_mul, hlog.map_mul a.1.val.ne_zero a.2.val.ne_zero]

/-- Every logarithm of an integral unit is already the logarithm of a principal unit. -/
theorem range_finiteExtensionIwasawaLog_integralUnits :
    Set.range (fun u : unitFiltration K 0 ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) =
      Set.range (fun u : unitFiltration K 1 ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨(unitFiltrationZeroEquivProd K u).2, finiteExtensionIwasawaLog_principalComponent p u⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨⟨u, unitFiltration_antitone (Nat.zero_le 1) u.property⟩, rfl⟩

variable (K) in
/-- The restriction of the Iwasawa logarithm to the principal units is `ℤ_[p]`-linear.
The scalar action on principal units is p-adic exponentiation. The scalar action on the field
is via the inclusion into `ℚ_[p]`. -/
noncomputable def principalUnitIwasawaLog :
    letI := charP_residueField K p
    letI := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    Additive (unitFiltration K 1) →ₗ[ℤ_[p]] K := by
  letI := charP_residueField K p
  letI := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  letI := padicNormedField K p
  letI := padicNormedAlgebra K p
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let f : Additive (unitFiltration K 1) →+ K :=
    (finiteExtensionIwasawaLogHom K p).toMonoidHom.toAdditive.comp
      (unitFiltration K 1).subtype.toAdditive
  have hf : Continuous f :=
    continuous_toAdd.comp ((finiteExtensionIwasawaLogHom K p).continuous.comp
      (continuous_subtypeVal.comp continuous_toMul))
  exact { f with map_smul' := map_padicInt_smul f hf }

variable (K) in
/-- Evaluation of the linear logarithm on a principal unit. -/
@[simp]
theorem principalUnitIwasawaLog_apply (u : Additive (unitFiltration K 1)) :
    principalUnitIwasawaLog K p u = finiteExtensionIwasawaLog K p ((u.toMul : Kˣ) : K) :=
  (rfl)

/-- The range of the linear logarithm on the principal units is open in the field. It is also
the range on all integral units, by `range_finiteExtensionIwasawaLog_integralUnits`. -/
theorem isOpen_range_principalUnitIwasawaLog :
    let _ := charP_residueField K p
    let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    IsOpen ((principalUnitIwasawaLog K p).range : Set K) := by
  have := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  let i := absoluteRamificationIndex K p + 1
  have hi := absoluteRamificationIndex_lt_sub_one_mul_succ K p
  let H := ((𝓂[K] ^ i : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom)
  refine AddSubgroup.isOpen_mono (H₁ := H)
    (H₂ := (principalUnitIwasawaLog K p).range.toAddSubgroup) ?_
    (isOpen_image_maximalIdeal_pow K i)
  intro x hx
  have hx' : x ∈ Subtype.val '' ((𝓂[K] ^ i : Ideal 𝒪[K]) : Set 𝒪[K]) := hx
  rw [← range_finiteExtensionIwasawaLog_unitFiltration p hi] at hx'
  obtain ⟨u, hu⟩ := hx'
  let v : unitFiltration K 1 := ⟨u, unitFiltration_antitone (Nat.succ_pos _) u.property⟩
  exact ⟨Additive.ofMul v, by simpa [v] using hu⟩

/-- The linear logarithm on principal units realizes the passage from `ℤ_[p]` to `ℚ_[p]`.
Every vector of the field has a nonzero integral multiple in the image, and equality of
logarithms is equality up to torsion. -/
theorem isBaseChange_principalUnitIwasawaLog :
    let _ := charP_residueField K p
    let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    let _ : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange ℚ_[p] (principalUnitIwasawaLog K p) := by
  have := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[p]) ℚ_[p] _).mp ⟨?_, ?_, ?_⟩
  · intro s
    rw [← (Algebra.lsmul ℤ_[p] (A := ℚ_[p]) ℤ_[p] K).commutes]
    exact (IsLocalization.map_units ℚ_[p] s).map _
  · intro z
    obtain ⟨u, hu, c, hc, h⟩ := exists_mem_unitFiltration_log_eq_smul p 1 z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective ℤ_[p] c
    have ha : a ≠ 0 := by
      intro ha
      simp [ha] at hc
    let v : Additive (unitFiltration K 1) := Additive.ofMul ⟨u, hu⟩
    have hlog : principalUnitIwasawaLog K p v =
        (algebraMap ℤ_[p] ℚ_[p] a / algebraMap ℤ_[p] ℚ_[p] b) • z :=
      (principalUnitIwasawaLog_apply K p v).trans ((finiteExtensionIwasawaLog_eq_log p hu).trans h)
    refine ⟨⟨b • v, ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩⟩, ?_⟩
    rw [Submonoid.smul_def, map_smul, hlog, ← algebraMap_smul ℚ_[p] a, ← algebraMap_smul ℚ_[p] b,
      smul_smul, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
  · intro v w h
    let u := (v - w).toMul
    have hu : finiteExtensionIwasawaLog K p ((u : Kˣ) : K) = 0 := by
      rw [← principalUnitIwasawaLog_apply K p (v - w), map_sub, h, sub_self]
    have hfin := (finiteExtensionIwasawaLog_eq_zero_iff p
      (unitFiltration_antitone (Nat.zero_le 1) u.property)).mp hu
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')⟩, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      ← sub_eq_zero, ← nsmul_sub]
    apply Additive.toMul.injective
    exact Subtype.ext hn'

variable (K) in
/-- The rationalized logarithm identifies the scalar extension of the principal units with
the additive local field. -/
noncomputable def principalUnitIwasawaLogRatEquiv :
    letI := charP_residueField K p
    ℚ_[p] ⊗[ℤ_[p]] Additive (unitFiltration K 1) ≃ₗ[ℚ_[p]] K :=
  letI := charP_residueField K p
  letI : Module ℤ_[p] K := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  haveI : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (isBaseChange_principalUnitIwasawaLog (K := K) p).equiv

variable (K) in
/-- The rationalized logarithm on pure tensors is scalar multiplication of the logarithm. -/
@[simp]
theorem principalUnitIwasawaLogRatEquiv_tmul (a : ℚ_[p]) (u : Additive (unitFiltration K 1)) :
    let _ := charP_residueField K p
    principalUnitIwasawaLogRatEquiv K p (a ⊗ₜ[ℤ_[p]] u) =
      a • finiteExtensionIwasawaLog K p ((u.toMul : Kˣ) : K) := by
  have := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [principalUnitIwasawaLogRatEquiv, IsBaseChange.equiv_tmul, principalUnitIwasawaLog_apply]

/-- If the absolute ramification index is one and `p > 2`, the logarithms of the principal units
fill exactly `p 𝒪[K]` inside the local field. -/
theorem range_finiteExtensionIwasawaLog_principalUnits_of_unramified
    (he : absoluteRamificationIndex K p = 1) (hp₂ : 2 < p) :
    Set.range (fun u : unitFiltration K 1 ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) =
      Subtype.val '' ((Ideal.span {(p : 𝒪[K])} : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  have hp : absoluteRamificationIndex K p < (p - 1) * 1 := by omega
  rw [range_finiteExtensionIwasawaLog_unitFiltration p hp, pow_one]
  congr 1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have := FinitePadicExtension.charZero K p
  have hp₀ : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hval : valuation K ((p : 𝒪[K]) : K) = valuation K (π : K) := by
    rw [Subring.coe_natCast, valuation_natCast_eq_pow hπ p hp₀,
      ← absoluteRamificationIndex_eq_natCastValuation, he, pow_one]
  rw [hπ.maximalIdeal_eq_setOfPred_le_v_coe (valuation K),
    Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe, hval]

variable (K) in
/-- The pro-`p` completion of the integral units, tensored with `ℚ_[p]`, is identified with the
field by the Iwasawa logarithm. The inverse of the canonical comparison with principal units
provides the representative used by the logarithm. -/
noncomputable def integralUnitIwasawaLogRatEquiv :
    letI := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
    ℚ_[p] ⊗[ℤ_[p]] Additive (maximalProPQuotient p (unitFiltration K 0)) ≃ₗ[ℚ_[p]] K := by
  letI := charP_residueField K p
  letI := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
  haveI := IsProP.continuousSMul_module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
    isProP_maximalProPQuotient
  let e := (principalUnitsEquivMaximalProPQuotient K p).symm
  let a : Additive (maximalProPQuotient p (unitFiltration K 0)) ≃+
      Additive (unitFiltration K 1) := AddEquiv.toMultiplicative.symm e.toMulEquiv
  have ha : Continuous a := continuous_ofMul.comp (e.continuous.comp continuous_toMul)
  exact ((a.toLinearEquiv (map_padicInt_smul a ha)).baseChange ℤ_[p] ℚ_[p] _ _).trans
    (principalUnitIwasawaLogRatEquiv K p)

variable (K) in
/-- The rationalized logarithm of the class of an integral unit is its original logarithm,
extended `ℚ_[p]`-linearly. -/
theorem integralUnitIwasawaLogRatEquiv_tmul_mk
    (a : ℚ_[p]) (u : unitFiltration K 0) :
    let _ := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
    integralUnitIwasawaLogRatEquiv K p
      (a ⊗ₜ[ℤ_[p]] Additive.ofMul (maximalProPQuotient.mk p (unitFiltration K 0) u)) =
      a • finiteExtensionIwasawaLog K p ((u : Kˣ) : K) := by
  have := charP_residueField K p
  let _ := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
  simp only [integralUnitIwasawaLogRatEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    principalUnitIwasawaLogRatEquiv_tmul]
  -- The additive tags leave the underlying application of the comparison inverse unchanged.
  exact (congrArg (fun v : unitFiltration K 1 ↦ a • finiteExtensionIwasawaLog K p ((v : Kˣ) : K))
    (principalUnitsEquivMaximalProPQuotient_symm_mk K p u)).trans
      (congrArg (a • ·) (finiteExtensionIwasawaLog_principalComponent p u))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Localization commutes with integral lattice duality

The dual of a nondegenerate integral lattice need not have an integral form, so its localization
is formed from its carrier rather than by treating it as another integral lattice. The canonical map
from
`ℤ_p ⊗[ℤ] L.dualCarrier` to the completed rational space has image exactly the dual of the
localized carrier with respect to the completed rational form. This identifies the embedded local
dual, including at the prime `2`, with both carriers in the same completed ambient space and
with the same pairing.

The perfect integral pairing `TauCeti.IntegralLattice.dualPairingEquiv` is scalar-extended using
`TauCeti.Module.Dual.baseChangeEvaluationEquiv`. The localized dual carrier therefore represents
every `ℤ_p`-linear functional on the localized carrier.

## Main results

* `TauCeti.IntegralLattice.isBaseChange_localizationDualToCompletion`: the completed ambient
  space is the scalar extension of the localized dual carrier.
* `TauCeti.IntegralLattice.localCarrierToDual`: the localized inclusion `L_p → ℤ_p ⊗[ℤ] Lᵛ`,
  which is injective and compatible with the embeddings into the completed ambient space.
* `TauCeti.IntegralLattice.localDualPairingEquiv` and
  `TauCeti.IntegralLattice.localDualPairingEquiv_localCarrierToDual`: the perfect pairing after
  localization and its compatibility with `localIntegralForm`.
* `TauCeti.IntegralLattice.completedRationalForm_localizationDualToCompletion`: compatibility
  with the completed rational form.
* `TauCeti.IntegralLattice.range_localizationDualToCompletion`: equality of the localized dual
  and the dual of the localized carrier.
* `TauCeti.IntegralLattice.diagonalDualVec`,
  `TauCeti.IntegralLattice.localDualPairingEquiv_basis`,
  `TauCeti.IntegralLattice.localDualPairingEquiv_diagonalDualVec`,
  `TauCeti.IntegralLattice.pow_nsmul_diagonalDualVec`, and
  `TauCeti.IntegralLattice.pow_nsmul_mkQ_diagonalDualVec`:
  dual basis vectors `p^{-kᵢ} bᵢ` for a diagonal Jordan basis and their `pᵏⁱ`-torsion classes.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Chapter VIII.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable (L : IntegralLattice V) (p : ℕ) [Fact p.Prime]

/-- The scalar extension to `ℤ_p` of the dual carrier of an integral lattice. -/
abbrev LocalDualCarrier := ℤ_[p] ⊗[ℤ] L.dualCarrier

/-- The canonical embedding map from the localized dual carrier into the completed ambient
rational space, sending `a ⊗ x` to `a ⊗ x`. -/
noncomputable def localizationDualToCompletion :
    L.LocalDualCarrier p →ₗ[ℤ_[p]] ℚ_[p] ⊗[ℚ] V :=
  (((TensorProduct.mk ℚ ℚ_[p] V 1).restrictScalars ℤ).comp
    L.dualCarrier.subtype).liftBaseChange ℤ_[p]

/-- The localized dual-carrier map on pure tensors. -/
@[simp]
theorem localizationDualToCompletion_tmul (a : ℤ_[p]) (x : L.dualCarrier) :
    L.localizationDualToCompletion p (a ⊗ₜ x) = (a : ℚ_[p]) ⊗ₜ (x : V) := by
  rw [localizationDualToCompletion, LinearMap.liftBaseChange_tmul]
  simp [TensorProduct.smul_tmul', Algebra.smul_def]

/-- Extending the localized dual carrier from `ℤ_p` to `ℚ_p` recovers the completed ambient
space. This requires no nondegeneracy: the dual carrier contains the original full carrier. -/
theorem isBaseChange_localizationDualToCompletion :
    IsBaseChange ℚ_[p] (L.localizationDualToCompletion p) := by
  have hL : IsLocalizedModule (nonZeroDivisors ℤ) L.carrier.subtype :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
      (Submodule.isBaseChange_subtype L.carrier)
  let : IsLocalizedModule (nonZeroDivisors ℤ) L.dualCarrier.subtype :=
    { map_units := hL.map_units
      surj := fun v ↦ by
        obtain ⟨⟨x, s⟩, hs⟩ := hL.surj v
        exact ⟨(⟨x, L.le_dualCarrier x.property⟩, s), hs⟩
      exists_of_eq := fun h ↦ ⟨1, by simpa using L.dualCarrier.subtype_injective h⟩ }
  refine (TensorProduct.isBaseChange ℤ L.dualCarrier ℤ_[p]).of_comp ?_
  convert (IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ) ℚ L.dualCarrier.subtype).comp
    (TensorProduct.isBaseChange ℚ V ℚ_[p])
  ext x
  simp

/-- The localization of the dual carrier embeds injectively in the completed rational space. -/
theorem localizationDualToCompletion_injective :
    Function.Injective (L.localizationDualToCompletion p) := by
  let : HasUniqueDiv V := .of_module_rat V
  exact (L.isBaseChange_localizationDualToCompletion p).injective_of_tensorProduct_mk_injective
    (Module.Flat.tensorProduct_mk_injective ℤ_[p] (L.LocalDualCarrier p) ℚ_[p])

/-- The localization at `p` of the inclusion of the carrier of `L` in its dual carrier. -/
noncomputable def localCarrierToDual : L.LocalCarrier p →ₗ[ℤ_[p]] L.LocalDualCarrier p :=
  (Submodule.inclusion L.le_dualCarrier).baseChange ℤ_[p]

/-- The localized inclusion on pure tensors. -/
@[simp]
theorem localCarrierToDual_tmul (a : ℤ_[p]) (x : L) :
    L.localCarrierToDual p (a ⊗ₜ x) = a ⊗ₜ ⟨(x : V), L.le_dualCarrier x.property⟩ :=
  (rfl)

/-- In the completed rational space, the localized inclusion is the inclusion of `L_p` in the
localized dual. -/
@[simp]
theorem localizationDualToCompletion_localCarrierToDual (x : L.LocalCarrier p) :
    L.localizationDualToCompletion p (L.localCarrierToDual p x) =
      L.localizationToCompletion p x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The localized inclusion of the carrier in the dual carrier is injective. -/
theorem localCarrierToDual_injective : Function.Injective (L.localCarrierToDual p) := fun x y h ↦
  L.localizationToCompletion_injective p <| by
    rw [← localizationDualToCompletion_localCarrierToDual, h,
      localizationDualToCompletion_localCarrierToDual]

variable [L.IsNondegenerate]

/-- The perfect pairing between the localized dual carrier and the localized carrier. -/
noncomputable def localDualPairingEquiv :
    L.LocalDualCarrier p ≃ₗ[ℤ_[p]] Module.Dual ℤ_[p] (L.LocalCarrier p) :=
  (LinearEquiv.baseChange ℤ ℤ_[p] _ _ L.dualPairingEquiv).trans
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := ℤ) (A := ℤ_[p]) (M := L))

/-- The localized perfect pairing on pure tensors. -/
@[simp]
theorem localDualPairingEquiv_tmul (a b : ℤ_[p]) (x : L.dualCarrier) (y : L) :
    L.localDualPairingEquiv p (a ⊗ₜ x) (b ⊗ₜ y) =
      a * b * (L.dualPairing x y : ℤ_[p]) := by
  rw [localDualPairingEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
    TauCeti.Module.Dual.baseChangeEvaluation_tmul]
  rw [← LinearEquiv.coe_toLinearMap, L.dualPairingEquiv_toLinearMap]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]

/-- The completed rational pairing restricts to the localized perfect integral pairing between
localizations of the dual carrier and the original carrier. -/
@[simp]
theorem completedRationalForm_localizationDualToCompletion
    (x : L.LocalDualCarrier p) (y : L.LocalCarrier p) :
    L.completedRationalForm p (L.localizationDualToCompletion p x)
        (L.localizationToCompletion p y) =
      algebraMap ℤ_[p] ℚ_[p] (L.localDualPairingEquiv p x y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b y =>
      rw [localizationDualToCompletion_tmul, localizationToCompletion_tmul,
        completedRationalForm_tmul, localDualPairingEquiv_tmul, ← L.dualPairing_cast x y,
        Rat.cast_intCast, PadicInt.algebraMap_apply]
      push_cast
      ring

/-- Restricting the localized dual pairing along the carrier inclusion recovers the localized
integral bilinear form. -/
@[simp]
theorem localDualPairingEquiv_localCarrierToDual (x y : L.LocalCarrier p) :
    L.localDualPairingEquiv p (L.localCarrierToDual p x) y = L.localIntegralForm p x y := by
  apply FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]
  rw [← completedRationalForm_localizationDualToCompletion,
    localizationDualToCompletion_localCarrierToDual, completedRationalForm_localizationToCompletion]

/-- Localization commutes with duality as embedded carriers in the completed rational space.
This equality uses the completed rational form on both sides and holds at every prime. -/
@[simp]
theorem range_localizationDualToCompletion :
    LinearMap.range (L.localizationDualToCompletion p) =
      (L.completedRationalForm p).dualSubmodule
        (LinearMap.range (L.localizationToCompletion p)) := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    rintro w ⟨y, rfl⟩
    rw [completedRationalForm_localizationDualToCompletion]
    exact Submodule.mem_one.mpr ⟨_, rfl⟩
  · intro v hv
    let f : Module.Dual ℤ_[p] (L.LocalCarrier p) :=
      ((L.completedRationalForm p).dualSubmoduleToDual
        (LinearMap.range (L.localizationToCompletion p)) ⟨v, hv⟩).comp
          (L.localizationToCompletion p).rangeRestrict
    obtain ⟨x, hx⟩ := (L.localDualPairingEquiv p).surjective f
    refine ⟨x, ?_⟩
    have hpair (y : L.LocalCarrier p) :
        L.completedRationalForm p (L.localizationDualToCompletion p x)
            (L.localizationToCompletion p y) =
          L.completedRationalForm p v (L.localizationToCompletion p y) := by
      rw [completedRationalForm_localizationDualToCompletion, hx]
      exact (L.completedRationalForm p).dualSubmodulePairing_spec
        ⟨v, hv⟩ ((L.localizationToCompletion p).rangeRestrict y)
    apply LinearMap.ker_eq_bot.mp
      ((L.nondegenerate_completedRationalForm_iff p).mpr L.form_nondegenerate).ker_eq_bot
    apply LinearMap.ext_on (L.span_range_localizationToCompletion p)
    rintro w ⟨y, rfl⟩
    exact hpair y

/-! ### Diagonal dual basis vectors -/

section DiagonalDual

variable {L} {p} {ι : Type*} {b : Basis ι ℤ_[p] (L.LocalCarrier p)} {u : ι → ℤ_[p]ˣ} {k : ι → ℕ}

/-- For a diagonal Jordan form `B(bᵢ, bᵢ) = uᵢ pᵏⁱ`, the vector `p^{-kᵢ} bᵢ` of the completed
rational space lies in the localized dual. -/
private theorem exists_localizationDualToCompletion_eq
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) (i : ι) :
    ∃ y : L.LocalDualCarrier p, L.localizationDualToCompletion p y =
      ((p : ℚ_[p]) ^ k i)⁻¹ • L.localizationToCompletion p (b i) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← LinearMap.mem_range, range_localizationDualToCompletion,
    LinearMap.BilinForm.mem_dualSubmodule]
  rintro _ ⟨x, rfl⟩
  refine Submodule.mem_one.mpr ⟨b.repr x i * u i, ?_⟩
  rw [LinearMap.BilinForm.smul_left, completedRationalForm_localizationToCompletion,
    hb.apply_basis_left, hbu]
  simp only [map_mul, map_pow, map_natCast]
  field_simp

/-- Chosen `p`-adic dual vector representing `p^{-kᵢ} bᵢ` for a diagonal Jordan form
`B(bᵢ, bᵢ) = uᵢ pᵏⁱ`. -/
noncomputable def diagonalDualVec
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) (i : ι) :
    L.LocalDualCarrier p :=
  Classical.choose (exists_localizationDualToCompletion_eq hb hbu i)

/-- The chosen dual vector `diagonalDualVec` embeds into the completed rational space as
`p^{-kᵢ} bᵢ`. -/
@[simp]
theorem localizationDualToCompletion_diagonalDualVec
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) (i : ι) :
    L.localizationDualToCompletion p (diagonalDualVec hb hbu i) =
      ((p : ℚ_[p]) ^ k i)⁻¹ • L.localizationToCompletion p (b i) :=
  Classical.choose_spec (exists_localizationDualToCompletion_eq hb hbu i)

variable {y : ι → L.LocalDualCarrier p}

/-- The dual vector `p^{-kᵢ} bᵢ` pairs with `bⱼ` to `δᵢⱼ uᵢ`. -/
theorem localDualPairingEquiv_basis [DecidableEq ι]
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i)
    (hy : ∀ i, L.localizationDualToCompletion p (y i) =
      ((p : ℚ_[p]) ^ k i)⁻¹ • L.localizationToCompletion p (b i)) (i j : ι) :
    L.localDualPairingEquiv p (y i) (b j) = if i = j then (u i : ℤ_[p]) else 0 := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]
  rw [← completedRationalForm_localizationDualToCompletion, hy, LinearMap.BilinForm.smul_left,
    completedRationalForm_localizationToCompletion]
  split_ifs with hij
  · subst hij
    rw [hbu]
    simp only [map_mul, map_pow, map_natCast]
    field_simp
  · simp [LinearMap.BilinForm.iIsOrtho_def.mp hb i j hij]

/-- The chosen dual vector `diagonalDualVec hb hbu i` pairs with `b j` to `δᵢⱼ uᵢ`. -/
theorem localDualPairingEquiv_diagonalDualVec [DecidableEq ι]
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) (i j : ι) :
    L.localDualPairingEquiv p (L.diagonalDualVec hb hbu i) (b j) =
      if i = j then (u i : ℤ_[p]) else 0 :=
  localDualPairingEquiv_basis hb hbu (localizationDualToCompletion_diagonalDualVec hb hbu) i j

omit [L.IsNondegenerate] in
/-- `pᵏⁱ` times the dual vector `p^{-kᵢ} bᵢ` is `bᵢ`. -/
theorem pow_nsmul_eq_localCarrierToDual
    (hy : ∀ i, L.localizationDualToCompletion p (y i) =
      ((p : ℚ_[p]) ^ k i)⁻¹ • L.localizationToCompletion p (b i)) (i : ι) :
    p ^ k i • y i = L.localCarrierToDual p (b i) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply L.localizationDualToCompletion_injective p
  rw [map_nsmul, localizationDualToCompletion_localCarrierToDual, hy,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero _ hp),
    one_smul]

/-- `pᵏⁱ` times `diagonalDualVec hb hbu i` is `bᵢ` in the localized dual. -/
theorem pow_nsmul_diagonalDualVec
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) (i : ι) :
    p ^ k i • L.diagonalDualVec hb hbu i = L.localCarrierToDual p (b i) :=
  pow_nsmul_eq_localCarrierToDual (localizationDualToCompletion_diagonalDualVec hb hbu) i

/-- The local discriminant class of `diagonalDualVec hb hbu i` is killed by `pᵏⁱ`. -/
theorem pow_nsmul_mkQ_diagonalDualVec
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) (i : ι) :
    p ^ k i • (LinearMap.range (L.localCarrierToDual p)).mkQ (L.diagonalDualVec hb hbu i) =
      0 := by
  rw [← map_nsmul, pow_nsmul_diagonalDualVec hb hbu i, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range_self _ (b i)

end DiagonalDual

end TauCeti.IntegralLattice

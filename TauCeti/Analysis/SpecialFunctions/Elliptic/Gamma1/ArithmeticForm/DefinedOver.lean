/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Diamond
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.CharZero
public import TauCeti.NumberTheory.ModularForms.Integral.Rational
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Diamond

/-!
# Arithmetic modular forms and modular forms with `q`-expansion in a subfield of `ℂ`

Let `N ≥ 1`, let `k` be an integer and let `K` be a subfield of `ℂ`. Extending scalars to `ℂ` and
taking analytic avatars identifies the arithmetic modular forms of weight `k` on `Γ₁(N)` over `K`
with the modular forms in `M_k(Γ₁(N))` whose `q`-expansion at `∞` has coefficients in `K`
(`TauCeti.arithmeticFormsEquivDefinedOver`), and the arithmetic cusp forms over `K` with the cusp
forms in `S_k(Γ₁(N))` with this property (`TauCeti.arithmeticCuspFormsEquivDefinedOver`). There is
no condition on the weight; in particular `k = 1` is included.

The isomorphisms carry the canonical Tate expansion to the `q`-expansion and the diamond operators
on arithmetic forms to those on modular forms, and they are compatible with extension of `K`.

Arithmetic modular forms have a diamond action over `K` and commute with extension of the base
field. For modular forms this says that the forms with `q`-expansion in `K`

* are stable under the diamond operators (`TauCeti.ModularForm.diamondOp_mem_definedOver`), although
  the condition concerns the cusp `∞` alone;
* are a `K`-structure on `M_k(Γ₁(N))` (`TauCeti.ModularForm.instIsFullLatticeDefinedOver`,
  `TauCeti.ModularForm.isBaseChange_definedOver`). For `K = ℚ`, the modular forms with rational
  `q`-expansion span `M_k(Γ₁(N))`
  (`TauCeti.ModularForm.span_setOf_forall_exists_ratCast_eq_eq_top`).

For cusp forms these consequences are in `TauCeti.NumberTheory.ModularForms.Integral.Rational`, with
a proof by Galois conjugation in the function field of `X(N)`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.6.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm TensorProduct

namespace TauCeti

variable {K : IntermediateField ℚ ℂ} {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Diamond operators over `ℂ` -/

/-- **Over `ℂ`, the diamond operators on arithmetic modular forms are those on modular forms.** -/
@[simp]
theorem arithmeticFormsEquivModularForm_arithmeticDiamond (d : (ZMod N)ˣ)
    (f : arithmeticForms ℂ N k) :
    arithmeticFormsEquivModularForm N k (arithmeticDiamond ℂ N k d f) =
      diamondOp k d (arithmeticFormsEquivModularForm N k f) :=
  DFunLike.coe_injective <| by
    rw [coe_arithmeticFormsEquivModularForm_apply, ← analyticAvatar_weakArithmeticDiamond
      (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f) d
      (coe_arithmeticFormsEquivModularForm_apply f).symm, ← inclusion_arithmeticDiamond,
      Submodule.coe_inclusion]

/-- **Over `ℂ`, the diamond operators on arithmetic cusp forms are those on cusp forms.** -/
@[simp]
theorem arithmeticCuspFormsEquivCuspForm_arithmeticCuspDiamond (d : (ZMod N)ˣ)
    (f : arithmeticCuspForms ℂ N k) :
    arithmeticCuspFormsEquivCuspForm N k (arithmeticCuspDiamond ℂ N k d f) =
      diamondOpCusp k d (arithmeticCuspFormsEquivCuspForm N k f) :=
  DFunLike.coe_injective <| by
    rw [coe_arithmeticCuspFormsEquivCuspForm_apply, ← analyticAvatar_weakArithmeticDiamond_cuspForm
      (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms f) d
      (coe_arithmeticCuspFormsEquivCuspForm_apply f).symm,
      ← inclusion_arithmeticCuspDiamond_eq_weakArithmeticDiamond, Submodule.coe_inclusion]

/-! ### Modular forms -/

variable (K N k) in
/-- The modular form attached to an arithmetic modular form over a subfield `K` of `ℂ`, as a
`K`-linear map. -/
private noncomputable def arithmeticFormsToModularForm :
    arithmeticForms K N k →ₗ[K] ModularForm (Gamma1 N) k :=
  ((arithmeticFormsEquivModularForm N k).toLinearMap.comp
    (arithmeticForms.extendScalars ℂ k)).restrictScalarsₛₗ fun _ ↦ rfl

variable (K) in
private theorem range_arithmeticFormsToModularForm :
    LinearMap.range (arithmeticFormsToModularForm K N k) = ModularForm.definedOver K N k := by
  ext F
  have h := exists_arithmeticForm_iff_qExpansion_coeff_mem K F
  simp only [← arithmeticForms.coe_extendScalars, ← coe_arithmeticFormsEquivModularForm_apply,
    DFunLike.coe_fn_eq] at h
  simpa [arithmeticFormsToModularForm] using h

variable (K N k) in
/-- **Arithmetic modular forms over a subfield of `ℂ`**: extending scalars to `ℂ` and taking
analytic avatars is an isomorphism from the arithmetic modular forms of weight `k` on `Γ₁(N)` over
`K` to the modular forms of weight `k` for `Γ₁(N)` whose `q`-expansion at `∞` has coefficients in
`K`. -/
noncomputable def arithmeticFormsEquivDefinedOver :
    arithmeticForms K N k ≃ₗ[K] ModularForm.definedOver K N k :=
  .ofInjective (arithmeticFormsToModularForm K N k) (by
      simpa [arithmeticFormsToModularForm] using
        (arithmeticFormsEquivModularForm N k).injective.comp
          (arithmeticForms.extendScalars_injective ℂ)) ≪≫ₗ
    .ofEq _ _ (range_arithmeticFormsToModularForm K)

/-- The modular form attached to an arithmetic modular form over `K` is that of its extension of
scalars to `ℂ`. -/
@[simp]
theorem coe_arithmeticFormsEquivDefinedOver_apply (f : arithmeticForms K N k) :
    (arithmeticFormsEquivDefinedOver K N k f : ModularForm (Gamma1 N) k) =
      arithmeticFormsEquivModularForm N k (arithmeticForms.extendScalars ℂ k f) := by
  rw [arithmeticFormsEquivDefinedOver, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]
  simp [arithmeticFormsToModularForm]

/-- The arithmetic modular form over `K` attached to a modular form `F` with `q`-expansion in `K`
extends to the arithmetic modular form over `ℂ` attached to `F`. -/
@[simp]
theorem extendScalars_arithmeticFormsEquivDefinedOver_symm (F : ModularForm.definedOver K N k) :
    arithmeticForms.extendScalars ℂ k ((arithmeticFormsEquivDefinedOver K N k).symm F) =
      (arithmeticFormsEquivModularForm N k).symm F := by
  rw [LinearEquiv.eq_symm_apply, ← coe_arithmeticFormsEquivDefinedOver_apply,
    LinearEquiv.apply_symm_apply]

/-- **The canonical Tate expansion is the `q`-expansion**: the coefficients of the canonical Tate
expansion of an arithmetic modular form over `K` are the `q`-expansion coefficients of the attached
modular form. -/
@[simp]
theorem qExpansionCoeffDefinedOverₗ_arithmeticFormsEquivDefinedOver (n : ℕ)
    (f : arithmeticForms K N k) :
    ModularForm.qExpansionCoeffDefinedOverₗ n (arithmeticFormsEquivDefinedOver K N k f) =
      (canonicalTateExpansion K N k
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f)).coeff n := by
  apply (algebraMap K ℂ).injective
  simpa using congrArg (HahnSeries.coeff · (n : ℤ))
    (arithmeticForms.mapRingHom_canonicalTateExpansion_eq_qExpansion f).symm

/-- **Diamond equivariance** of the isomorphism from the arithmetic modular forms over `K` to the
modular forms with `q`-expansion in `K`. -/
theorem coe_arithmeticFormsEquivDefinedOver_arithmeticDiamond (d : (ZMod N)ˣ)
    (f : arithmeticForms K N k) :
    (arithmeticFormsEquivDefinedOver K N k (arithmeticDiamond K N k d f) :
      ModularForm (Gamma1 N) k) = diamondOp k d (arithmeticFormsEquivDefinedOver K N k f) := by
  simp

/-- The modular form attached to an arithmetic modular form does not change under extension of
the field `K`. -/
theorem coe_arithmeticFormsEquivDefinedOver_extendScalars {L : IntermediateField ℚ ℂ} [Algebra K L]
    [IsScalarTower K L ℂ] (f : arithmeticForms K N k) :
    (arithmeticFormsEquivDefinedOver L N k (arithmeticForms.extendScalars L k f) :
      ModularForm (Gamma1 N) k) = arithmeticFormsEquivDefinedOver K N k f := by
  simp

/-! ### Cusp forms -/

variable (K N k) in
/-- The cusp form attached to an arithmetic cusp form over a subfield `K` of `ℂ`, as a `K`-linear
map. -/
private noncomputable def arithmeticCuspFormsToCuspForm :
    arithmeticCuspForms K N k →ₗ[K] CuspForm (Gamma1 N) k :=
  ((arithmeticCuspFormsEquivCuspForm N k).toLinearMap.comp
    (arithmeticCuspForms.extendScalars ℂ k)).restrictScalarsₛₗ fun _ ↦ rfl

variable (K) in
private theorem range_arithmeticCuspFormsToCuspForm :
    LinearMap.range (arithmeticCuspFormsToCuspForm K N k) = CuspForm.definedOver K N k := by
  ext F
  have h := exists_arithmeticCuspForm_iff_qExpansion_coeff_mem K F
  simp only [← arithmeticCuspForms.coe_extendScalars, ← coe_arithmeticCuspFormsEquivCuspForm_apply,
    DFunLike.coe_fn_eq] at h
  simpa [arithmeticCuspFormsToCuspForm] using h

variable (K N k) in
/-- **Arithmetic cusp forms over a subfield of `ℂ`**: extending scalars to `ℂ` and taking analytic
avatars is an isomorphism from the arithmetic cusp forms of weight `k` on `Γ₁(N)` over `K` to the
cusp forms of weight `k` for `Γ₁(N)` whose `q`-expansion at `∞` has coefficients in `K`. For
`K = ℚ` these are the cusp forms with rational `q`-expansion. -/
noncomputable def arithmeticCuspFormsEquivDefinedOver :
    arithmeticCuspForms K N k ≃ₗ[K] CuspForm.definedOver K N k :=
  .ofInjective (arithmeticCuspFormsToCuspForm K N k) (by
      simpa [arithmeticCuspFormsToCuspForm] using
        (arithmeticCuspFormsEquivCuspForm N k).injective.comp
          (arithmeticCuspForms.extendScalars_injective ℂ)) ≪≫ₗ
    .ofEq _ _ (range_arithmeticCuspFormsToCuspForm K)

/-- The cusp form attached to an arithmetic cusp form over `K` is that of its extension of scalars
to `ℂ`. -/
@[simp]
theorem coe_arithmeticCuspFormsEquivDefinedOver_apply (f : arithmeticCuspForms K N k) :
    (arithmeticCuspFormsEquivDefinedOver K N k f : CuspForm (Gamma1 N) k) =
      arithmeticCuspFormsEquivCuspForm N k (arithmeticCuspForms.extendScalars ℂ k f) := by
  rw [arithmeticCuspFormsEquivDefinedOver, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]
  simp [arithmeticCuspFormsToCuspForm]

/-- The arithmetic cusp form over `K` attached to a cusp form `F` with `q`-expansion in `K` extends
to the arithmetic cusp form over `ℂ` attached to `F`. -/
@[simp]
theorem extendScalars_arithmeticCuspFormsEquivDefinedOver_symm (F : CuspForm.definedOver K N k) :
    arithmeticCuspForms.extendScalars ℂ k ((arithmeticCuspFormsEquivDefinedOver K N k).symm F) =
      (arithmeticCuspFormsEquivCuspForm N k).symm F := by
  rw [LinearEquiv.eq_symm_apply, ← coe_arithmeticCuspFormsEquivDefinedOver_apply,
    LinearEquiv.apply_symm_apply]

/-- The isomorphisms for cusp forms and for modular forms agree on arithmetic cusp forms. -/
theorem coe_arithmeticFormsEquivDefinedOver_inclusion (f : arithmeticCuspForms K N k) :
    (arithmeticFormsEquivDefinedOver K N k
      (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f) : ModularForm (Gamma1 N) k) =
        (arithmeticCuspFormsEquivDefinedOver K N k f : CuspForm (Gamma1 N) k) :=
  DFunLike.coe_injective <| by simp

/-- **The canonical Tate expansion is the `q`-expansion**: the coefficients of the canonical Tate
expansion of an arithmetic cusp form over `K` are the `q`-expansion coefficients of the attached
cusp form. -/
@[simp]
theorem qExpansionCoeffDefinedOverₗ_arithmeticCuspFormsEquivDefinedOver (n : ℕ)
    (f : arithmeticCuspForms K N k) :
    CuspForm.qExpansionCoeffDefinedOverₗ n (arithmeticCuspFormsEquivDefinedOver K N k f) =
      (canonicalTateExpansion K N k
        (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms f)).coeff n := by
  apply (algebraMap K ℂ).injective
  simpa using congrArg (HahnSeries.coeff · (n : ℤ))
    (arithmeticCuspForms.mapRingHom_canonicalTateExpansion_eq_qExpansion f).symm

/-- **Diamond equivariance** of the isomorphism from the arithmetic cusp forms over `K` to the cusp
forms with `q`-expansion in `K`. -/
theorem coe_arithmeticCuspFormsEquivDefinedOver_arithmeticCuspDiamond (d : (ZMod N)ˣ)
    (f : arithmeticCuspForms K N k) :
    (arithmeticCuspFormsEquivDefinedOver K N k (arithmeticCuspDiamond K N k d f) :
      CuspForm (Gamma1 N) k) = diamondOpCusp k d (arithmeticCuspFormsEquivDefinedOver K N k f) := by
  simp

/-- The cusp form attached to an arithmetic cusp form does not change under extension of the
field `K`. -/
theorem coe_arithmeticCuspFormsEquivDefinedOver_extendScalars {L : IntermediateField ℚ ℂ}
    [Algebra K L] [IsScalarTower K L ℂ] (f : arithmeticCuspForms K N k) :
    (arithmeticCuspFormsEquivDefinedOver L N k (arithmeticCuspForms.extendScalars L k f) :
      CuspForm (Gamma1 N) k) = arithmeticCuspFormsEquivDefinedOver K N k f := by
  simp

/-! ### The `K`-structure on modular forms -/

namespace ModularForm

/-- **Diamond stability.** The diamond translates of a modular form with `q`-expansion coefficients
at `∞` in `K` have their `q`-expansion coefficients at `∞` in `K`. At level `0` the diamond
operators are `⟨1⟩ = 1` and `⟨-1⟩ = (-1) ^ k`. -/
theorem diamondOp_mem_definedOver {N : ℕ} (d : (ZMod N)ˣ) {F : ModularForm (Gamma1 N) k}
    (hF : F ∈ definedOver K N k) : diamondOp k d F ∈ definedOver K N k := by
  rcases eq_zero_or_neZero N with rfl | _
  · obtain rfl | rfl : d = 1 ∨ d = -1 := Int.units_eq_one_or d
    · simpa using hF
    · rw [diamondOp_neg_one]
      simpa [algebra_compatible_smul ℂ] using
        (definedOver K 0 k).smul_mem (⟨(-1) ^ k, zpow_mem (neg_mem (one_mem K)) k⟩ : K) hF
  obtain ⟨f, hf⟩ := (arithmeticFormsEquivDefinedOver K N k).surjective ⟨F, hF⟩
  obtain rfl : (arithmeticFormsEquivDefinedOver K N k f : ModularForm (Gamma1 N) k) = F :=
    congrArg Subtype.val hf
  rw [← coe_arithmeticFormsEquivDefinedOver_arithmeticDiamond]
  exact SetLike.coe_mem _

/-- **The `K`-structure.** The modular forms defined over `K` are a full `K`-lattice in
`M_k(Γ₁(N))`: a finite-dimensional `K`-subspace spanning `M_k(Γ₁(N))` over `ℂ` whose
`K`-linearly independent families are linearly independent over `ℂ`. -/
instance instIsFullLatticeDefinedOver : (definedOver K N k).IsFullLattice ℂ := by
  let b := Module.finBasis K (arithmeticForms K N k)
  let B := (b.baseChange ℂ).map
    (arithmeticForms.baseChangeEquiv ℂ k ≪≫ₗ arithmeticFormsEquivModularForm N k)
  have hB : ⇑B = arithmeticFormsToModularForm K N k ∘ b := by
    ext i : 1
    simp [B, arithmeticFormsToModularForm]
  rw [← range_arithmeticFormsToModularForm, LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span,
    ← Set.range_comp, ← hB]
  infer_instance

/-- **Base change.** The inclusion of the modular forms defined over `K` exhibits `M_k(Γ₁(N))` as
their base change to `ℂ`: `ℂ ⊗_K M_k(Γ₁(N); K) ≅ M_k(Γ₁(N))`. -/
theorem isBaseChange_definedOver : IsBaseChange ℂ (definedOver K N k).subtype :=
  Submodule.isBaseChange_subtype _

/-- The modular forms defined over `K` have dimension over `K` the dimension of `M_k(Γ₁(N))`. -/
theorem finrank_definedOver :
    Module.finrank K (definedOver K N k) = Module.finrank ℂ (ModularForm (Gamma1 N) k) :=
  Submodule.IsFullLattice.finrank_eq ℂ _

/-- The modular forms defined over `K` span `M_k(Γ₁(N))` over `ℂ`. -/
theorem span_definedOver_eq_top :
    Submodule.span ℂ (definedOver K N k : Set (ModularForm (Gamma1 N) k)) = ⊤ :=
  Submodule.IsFullLattice.span_eq_top

/-- **Descent along an extension.** For subfields `K ⊆ L` of `ℂ`, the modular forms defined over
`L` are the `L`-linear combinations of those defined over `K`. -/
theorem span_definedOver_of_le {L : IntermediateField ℚ ℂ} (h : K ≤ L) :
    Submodule.span L (definedOver K N k : Set (ModularForm (Gamma1 N) k)) =
      definedOver L N k := by
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦ mem_definedOver_of_le h hf) fun F hF ↦ ?_
  let _ : Algebra K L := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K L ℂ := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨t, ht⟩ := (arithmeticForms.baseChangeEquiv (K := K) L k ≪≫ₗ
    arithmeticFormsEquivDefinedOver L N k).surjective ⟨F, hF⟩
  obtain rfl := congrArg Subtype.val ht
  clear ht hF
  induction t with
  | add x y hx hy => simpa only [map_add, Submodule.coe_add] using add_mem hx hy
  | tmul a f =>
    rw [LinearEquiv.trans_apply, arithmeticForms.baseChangeEquiv_tmul, map_smul,
      Submodule.coe_smul, coe_arithmeticFormsEquivDefinedOver_extendScalars]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (SetLike.coe_mem _))

variable (N k) in
/-- **Rational spanning.** The modular forms on `Γ₁(N)` with rational `q`-expansion coefficients at
`∞` span `M_k(Γ₁(N))` over `ℂ`. -/
theorem span_setOf_forall_exists_ratCast_eq_eq_top :
    Submodule.span ℂ {F : ModularForm (Gamma1 N) k |
      ∀ n : ℕ, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 F).coeff n} = ⊤ := by
  convert span_definedOver_eq_top (K := ⊥) (N := N) (k := k) using 2
  ext F
  simp [IntermediateField.mem_bot]

end ModularForm

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Subtorus
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Star

/-!
# The reflex norm factors through the subtorus `x ι_E(x) ∈ 𝔾_m`

Let `E` be a CM field with complex conjugation `ι_E`, and let `TauCeti.cmSubtorusUnits E R` be
the `R`-points of the subtorus `x ι_E(x) ∈ 𝔾_m` of `Res_{E/ℚ} 𝔾_m`, for a commutative
`ℚ`-algebra `R`. For a CM type `Φ` on `E` and a subfield `k ⊆ ℂ` of finite degree containing the
reflex field, Milne's identity `N_{k,Φ}(a) · (ι_E ⊗ id)(N_{k,Φ}(a)) = 1 ⊗ Nm_{R ⊗_ℚ k / R}(a)`
(`TauCeti.CMType.reflexNormBaseChange_mul_complexConjBaseChange`) shows that the reflex norm
`N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ` takes values in this subgroup (Milne, *Complex
Multiplication*, Remark 1.24(b), p.16).

## Main definitions

* `TauCeti.CMType.reflexNormSubtorus Φ R hk`: the reflex norm `N_{k,Φ}` with values in
  `cmSubtorusUnits E R`.

## Main results

* `TauCeti.CMType.reflexNormUnits_mem_cmSubtorusUnits`: the reflex norm takes values in the
  subtorus.
* `TauCeti.CMType.subtype_comp_reflexNormSubtorus`: the factorization of `N_{k,Φ}` through the
  subtorus.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace CMType

variable {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm lies in the subtorus `x ι_E(x) ∈ 𝔾_m`.** For a unit `a` of `k ⊗_ℚ R`,
`N_{k,Φ}(a)` lies in `cmSubtorusUnits E R`. -/
theorem reflexNormUnits_mem_cmSubtorusUnits (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (k ⊗[ℚ] R)ˣ) : Φ.reflexNormUnits hk R a ∈ cmSubtorusUnits E R :=
  mem_cmSubtorusUnits.2
    ⟨((a.isUnit.map (Algebra.TensorProduct.comm ℚ k R)).map (Algebra.norm R)).unit, by
      rw [IsUnit.unit_spec, coe_reflexNormUnits_apply]
      exact reflexNormBaseChange_mul_complexConjBaseChange Φ hk R a⟩

variable (R) in
/-- **The reflex norm factors through the subtorus `x ι_E(x) ∈ 𝔾_m`.** The reflex norm
`N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ` with values in the `R`-points `cmSubtorusUnits E R` of the
subtorus of `Res_{E/ℚ} 𝔾_m`. -/
def reflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (k ⊗[ℚ] R)ˣ →* cmSubtorusUnits E R :=
  (Φ.reflexNormUnits hk R).codRestrict _ (reflexNormUnits_mem_cmSubtorusUnits Φ hk)

/-- The reflex norm with values in the subtorus, followed by the inclusion into
`(E ⊗_ℚ R)ˣ`, is the reflex norm `N_{k,Φ}`. -/
@[simp]
theorem coe_reflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : (k ⊗[ℚ] R)ˣ) :
    (Φ.reflexNormSubtorus R hk a : (E ⊗[ℚ] R)ˣ) = Φ.reflexNormUnits hk R a :=
  (rfl)

/-- The reflex norm with values in the subtorus, composed with the inclusion of the subtorus,
is `TauCeti.CMType.reflexNormUnits`. -/
@[simp]
theorem subtype_comp_reflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (cmSubtorusUnits E R).subtype.comp (Φ.reflexNormSubtorus R hk) = Φ.reflexNormUnits hk R :=
  (rfl)

end CMType

end TauCeti

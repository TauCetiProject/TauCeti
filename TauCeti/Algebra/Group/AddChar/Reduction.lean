/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Reducing an additive character modulo a principal ideal

Let `O` be a subring of a commutative ring `F`, `ϖ` a unit of `F` lying in `O`, and
`π : O →+* R` a surjection with kernel `ϖ O`, such as the reduction `O → O / ϖ O` of the integers
of a non-archimedean local field modulo a uniformiser. An additive character `ψ` of `F` with
conductor `O`, that is, trivial on `t O` exactly when `t ∈ O`, induces the additive character
`π x ↦ ψ (ϖ⁻¹ x)` of `R`, and this character is primitive.

* `TauCeti.exists_addChar_apply_eq`: the reduced additive character exists if `ψ` is trivial on `O`.
* `TauCeti.exists_isPrimitive_addChar_apply_eq`: the reduced additive character exists and is
  primitive.
* `AddChar.natCast_card_residueField_ne_zero`: if an additive character is trivial on a local ring
  with finite residue field and maximal ideal contained in `(ϖ)`, but not on the multiples of `ϖ⁻¹`,
  then the number of elements of the residue field is not zero in the coefficients.
-/

public section

namespace TauCeti

variable {F R : Type*} [CommRing F] [CommRing R] {O : Subring F} {ϖ : Fˣ} {π : O →+* R}

/-- Let `ψ` be an additive character of `F` that is trivial on `O`. Then `π x ↦ ψ (ϖ⁻¹ x)` is a
well-defined additive character of `R = O / ϖ O`. -/
theorem exists_addChar_apply_eq {M : Type*} [CommMonoid M] (hϖ : (ϖ : F) ∈ O)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩})
    {ψ : AddChar F M} (hψ : ∀ x ∈ O, ψ x = 1) :
    ∃ φ : AddChar R M, ∀ x : O, φ (π x) = ψ (((ϖ⁻¹ : Fˣ) : F) * x) := by
  -- `x ↦ ψ (ϖ⁻¹ x)` on `O` is trivial on the kernel of `π`, so it factors through `π`
  let ψO := (ψ.mulShift ((ϖ⁻¹ : Fˣ) : F)).compAddMonoidHom O.subtype.toAddMonoidHom
  have hle : π.toAddMonoidHom.ker ≤ (AddChar.toAddMonoidHomEquiv ψO).ker := fun x hx ↦ by
    simpa [ψO] using hψ _ ((map_eq_zero_iff_inv_mul_mem hϖ hker x).mp hx)
  obtain ⟨φ, hφ, -⟩ := (AddMonoidHom.existsUnique_comp_eq_iff_ker_le
    (AddChar.toAddMonoidHomEquiv ψO) π.toAddMonoidHom hπ).2 hle
  refine ⟨AddChar.toAddMonoidHomEquiv.symm φ, fun x ↦ ?_⟩
  simpa [ψO] using congr_arg Additive.toMul (DFunLike.congr_fun hφ x)

/-- **The reduced additive character.** Let `ψ` be an additive character of `F` with conductor
`O`, that is, trivial on `t O` exactly when `t ∈ O`. Then `π x ↦ ψ (ϖ⁻¹ x)` is a well-defined
primitive additive character of `R = O / ϖ O`. -/
theorem exists_isPrimitive_addChar_apply_eq {M : Type*} [CommMonoid M] (hϖ : (ϖ : F) ∈ O)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩})
    {ψ : AddChar F M} (hψ : ∀ t : F, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) :
    ∃ φ : AddChar R M, φ.IsPrimitive ∧ ∀ x : O, φ (π x) = ψ (((ϖ⁻¹ : Fˣ) : F) * x) := by
  have hzero := map_eq_zero_iff_inv_mul_mem hϖ hker
  obtain ⟨φ, hs⟩ := exists_addChar_apply_eq hϖ hπ hker fun x hx ↦ by
    simpa using (hψ 1).mpr O.one_mem x hx
  refine ⟨φ, fun a ha h ↦ ?_, hs⟩
  obtain ⟨x, rfl⟩ := hπ a
  -- `ϖ⁻¹ x ∉ O`, so `ψ (ϖ⁻¹ x y) ≠ 1` for some `y ∈ O`
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ O, ψ (((ϖ⁻¹ : Fˣ) : F) * x * y) ≠ 1 := by
    by_contra! h'
    exact ha ((hzero x).mpr ((hψ _).mp h'))
  apply hne
  have h2 := DFunLike.congr_fun h (π ⟨y, hy⟩)
  rw [AddChar.mulShift_apply, one_apply, ← map_mul] at h2
  rw [← h2]
  refine Eq.trans ?_ (hs (x * ⟨y, hy⟩)).symm
  simp [mul_assoc]

end TauCeti

open IsLocalRing in
/-- Let `R` be a local ring with finite residue field whose maximal ideal is contained in `(ϖ)`, for
instance a discrete valuation ring with uniformizer `ϖ`, and `ψ` an additive character of an
`R`-algebra `K` in which `ϖ` is a unit `π`. If `ψ` is trivial on `R` but not on `π⁻¹ R`, then the
number of elements of the residue field is not zero in the reduced ring `S` in which `ψ` takes its
values. -/
theorem AddChar.natCast_card_residueField_ne_zero {R K S : Type*} [CommRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [CommRing K] [Algebra R K] [CommRing S] [IsReduced S] {ϖ : R}
    (hϖ : maximalIdeal R ≤ Ideal.span {ϖ}) {π : Kˣ} (hπ : algebraMap R K ϖ = π)
    {ψ : AddChar K Sˣ} (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ (((π⁻¹ : Kˣ) : K) * algebraMap R K x) ≠ 1) :
    (Nat.card (ResidueField R) : S) ≠ 0 := by
  -- `x ↦ ψ (π⁻¹ x)` is trivial on the maximal ideal, so it factors through the residue field
  let ψR : AddChar R S := (Units.coeHom S).compAddChar
    ((ψ.mulShift ((π⁻¹ : Kˣ) : K)).compAddMonoidHom (algebraMap R K).toAddMonoidHom)
  have hψR (x : R) : ψR x = ψ (((π⁻¹ : Kˣ) : K) * algebraMap R K x) := by simp [ψR]
  have hle : (residue R).toAddMonoidHom.ker ≤ (toAddMonoidHomEquiv ψR).ker := fun x hx ↦ by
    have hx' : x ∈ maximalIdeal R := by simpa using hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (hϖ hx')
    have h : ψR (ϖ * y) = 1 := by
      rw [hψR, map_mul (algebraMap R K), hπ, Units.inv_mul_cancel_left, hψ, Units.val_one]
    simpa using h
  obtain ⟨φ, hφ, -⟩ := (AddMonoidHom.existsUnique_comp_eq_iff_ker_le
    (toAddMonoidHomEquiv ψR) (residue R).toAddMonoidHom residue_surjective).2 hle
  have := Fintype.ofFinite (ResidueField R)
  rw [Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := hψ'
  refine natCast_card_ne_zero_of_ne_one (ψ := toAddMonoidHomEquiv.symm φ) fun h ↦ hx ?_
  have h1 : ψR x = 1 := by
    simpa using (congrArg Additive.toMul (DFunLike.congr_fun hφ x)).symm.trans
      (DFunLike.congr_fun h (residue R x))
  exact Units.val_eq_one.1 ((hψR x).symm.trans h1)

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

* `TauCeti.exists_addChar_apply_eq`: the reduced additive character exists if `ψ` is trivial on `O`,
  also for a ring homomorphism into `F` in place of the inclusion of `O`.
* `TauCeti.exists_isPrimitive_addChar_apply_eq`: the reduced additive character exists and is
  primitive.
* `AddChar.natCast_card_residueField_ne_zero`: if an additive character is trivial on a local ring
  with finite residue field and maximal ideal contained in `(ϖ)`, but not on the multiples of `ϖ⁻¹`,
  then the number of elements of the residue field is not zero in the coefficients.
-/

public section

namespace TauCeti

/-- Let `f : A →+* F` be a ring homomorphism that sends `a` to the unit `ϖ`, and let `π : A →+* R`
be a surjection whose kernel is contained in `(a)`. If the additive character `ψ` of `F` is trivial
on the image of `f`, then `π x ↦ ψ (ϖ⁻¹ f(x))` is a well-defined additive character of `R`. For the
inclusion `f` of a subring `O` and `R = O / ϖ O` this is the character `π x ↦ ψ (ϖ⁻¹ x)`. -/
theorem exists_addChar_apply_eq {A F R M : Type*} [CommRing A] [Ring F] [Ring R] [Monoid M]
    (f : A →+* F) {a : A} {ϖ : Fˣ} (ha : f a = ϖ) {π : A →+* R} (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≤ Ideal.span {a}) {ψ : AddChar F M} (hψ : ∀ x, ψ (f x) = 1) :
    ∃ φ : AddChar R M, ∀ x, φ (π x) = ψ (((ϖ⁻¹ : Fˣ) : F) * f x) := by
  -- `x ↦ ψ (ϖ⁻¹ f(x))` is trivial on the kernel of `π`, so it factors through `π`
  let ψA := ψ.compAddMonoidHom ((AddMonoidHom.mulLeft ((ϖ⁻¹ : Fˣ) : F)).comp f.toAddMonoidHom)
  have hle : π.toAddMonoidHom.ker ≤ (AddChar.toAddMonoidHomEquiv ψA).ker := fun x hx ↦ by
    have hx' : x ∈ RingHom.ker π := by simpa using hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (hker hx')
    simpa [ψA, ha] using hψ y
  obtain ⟨φ, hφ, -⟩ := (AddMonoidHom.existsUnique_comp_eq_iff_ker_le
    (AddChar.toAddMonoidHomEquiv ψA) π.toAddMonoidHom hπ).2 hle
  refine ⟨AddChar.toAddMonoidHomEquiv.symm φ, fun x ↦ ?_⟩
  simpa [ψA] using congr_arg Additive.toMul (DFunLike.congr_fun hφ x)

variable {F R : Type*} [CommRing F] [CommRing R] {O : Subring F} {ϖ : Fˣ} {π : O →+* R}

/-- **The reduced additive character.** Let `ψ` be an additive character of `F` with conductor
`O`, that is, trivial on `t O` exactly when `t ∈ O`. Then `π x ↦ ψ (ϖ⁻¹ x)` is a well-defined
primitive additive character of `R = O / ϖ O`. -/
theorem exists_isPrimitive_addChar_apply_eq {M : Type*} [CommMonoid M] (hϖ : (ϖ : F) ∈ O)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩})
    {ψ : AddChar F M} (hψ : ∀ t : F, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) :
    ∃ φ : AddChar R M, φ.IsPrimitive ∧ ∀ x : O, φ (π x) = ψ (((ϖ⁻¹ : Fˣ) : F) * x) := by
  have hzero := map_eq_zero_iff_inv_mul_mem hϖ hker
  obtain ⟨φ, hs⟩ := exists_addChar_apply_eq O.subtype (a := ⟨ϖ, hϖ⟩) (O.subtype_apply _) hπ hker.le
    fun x ↦ by simpa using (hψ 1).mpr O.one_mem x x.property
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
  obtain ⟨φ, hφ⟩ := TauCeti.exists_addChar_apply_eq (algebraMap R K) hπ residue_surjective
    (ker_residue.trans_le hϖ) (ψ := (Units.coeHom S).compAddChar ψ) (by simp [hψ])
  have := Fintype.ofFinite (ResidueField R)
  rw [Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := hψ'
  refine natCast_card_ne_zero_of_ne_one (ψ := φ) fun h ↦ hx ?_
  simpa [h] using (hφ x).symm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Hilbert's Theorem 90 for a finite faithful action

Noether's form of Hilbert 90 holds for every finite group `G` that acts faithfully on a field `E`
by ring automorphisms, since `G` is then the Galois group of `E` over its fixed field. Mathlib
proves it for the group `E ≃ₐ[K] E` of a finite Galois extension,
`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`, and this file transports it
along `FixedPoints.toAlgAutMulEquiv`.

A consequence is that a character `χ` of a finite group with values fixed by the action has an
eigenvector `x`: `π h • x = χ h * x`.

## Main results

* `groupCohomology.IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul`: Noether's form of Hilbert 90
  for a finite group acting faithfully on a field.
* `MonoidHom.exists_smul_eq_mul_of_injective`: a character `χ` of a finite group `H`, embedded
  by `π` in such a group, with fixed values has an eigenvector: `π h • x = χ h * x`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
-/

public section

open groupCohomology

namespace TauCeti

/- A group acting on a field acts on its units through Mathlib's
`Units.mulDistribMulActionRight`, which is not a global instance. -/
attribute [local instance] Units.mulDistribMulActionRight

variable {G E : Type*} [Field E]

/-- **Noether's form of Hilbert's Theorem 90 for a faithful action.** Let a finite group `G` act
faithfully on a field `E` by ring automorphisms. Every multiplicative `1`-cocycle `f : G → Eˣ`,
that is `f (g * h) = g • f h * f g`, is a coboundary: `f g = g • x / x` for some `x : Eˣ`. -/
theorem _root_.groupCohomology.IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul [Group G] [Finite G]
    [MulSemiringAction G E] [FaithfulSMul G E] {f : G → Eˣ} (hf : IsMulCocycle₁ f) :
    IsMulCoboundary₁ f := by
  -- The transport argument follows
  -- `TauCeti.IsProfiniteGaloisGroup.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`.
  -- `G` is the Galois group of `E` over its fixed field.
  let e := FixedPoints.toAlgAutMulEquiv G E
  have he (g : G) (y : Eˣ) : (e g : E ≃ₐ[FixedPoints.subfield G E] E) • y = g • y :=
    Units.ext (by simp [e, AlgEquiv.smul_units_def, FixedPoints.toAlgAutMulEquiv])
  have hf' : IsMulCocycle₁ (f ∘ e.symm) := fun σ τ ↦ by
    simp only [Function.comp_apply, map_mul]
    rw [hf, ← he (e.symm σ), MulEquiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hf'
  exact ⟨x, fun g ↦ by simpa [he] using hx (e g)⟩

/-- **Eigenvectors of a character.** Let `π : H →* G` be an injective homomorphism from a finite
group `H` to a monoid `G` that acts faithfully on a field `E`. Let `χ : H →* Eˣ` be a character
whose values are fixed by the elements `π g`. Then some unit `x` satisfies `π h • x = χ h * x`
for every `h`. -/
theorem _root_.MonoidHom.exists_smul_eq_mul_of_injective [Monoid G] [MulSemiringAction G E]
    [FaithfulSMul G E] {H : Type*} [Group H] [Finite H]
    (π : H →* G) (hπ : Function.Injective π) (χ : H →* Eˣ) (hχ : ∀ g h : H, π g • χ h = χ h) :
    ∃ x : Eˣ, ∀ h, π h • x = χ h * x := by
  let _ : MulSemiringAction H E := MulSemiringAction.compHom E π
  have : FaithfulSMul H E := ⟨fun h ↦ hπ (eq_of_smul_eq_smul h)⟩
  -- `H` acts on `E` through `π` by the definition of `MulSemiringAction.compHom`, so `h` and `π h`
  -- act in the same way on the units of `E`.
  have hsmul (h : H) (y : Eˣ) : h • y = π h • y := Units.ext rfl
  -- A character with fixed values is a cocycle.
  obtain ⟨x, hx⟩ := IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul (f := χ) fun g h ↦ by
    rw [map_mul, hsmul, hχ, mul_comm]
  exact ⟨x, fun h ↦ by rw [← hsmul, ← div_eq_iff_eq_mul, hx h]⟩

end TauCeti

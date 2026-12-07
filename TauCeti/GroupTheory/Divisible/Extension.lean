/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.GroupTheory.Divisible.Basic

/-!
# Extending homomorphisms into divisible groups

A homomorphism into a divisible abelian group extends along a map into an abelian group
if and only if it kills the kernel of that map. This is Baer's criterion
(`Module.Baer.of_divisible`), applied after descent to the image
(`AddMonoidHom.exists_comp_eq_iff_ker_le_ker_of_divisibleBy`), and its multiplicative form
(`MonoidHom.exists_comp_eq_iff_ker_le_ker_of_rootableBy`).
-/

public section

namespace AddMonoidHom

/-- A homomorphism `χ` into a divisible additive commutative group factors through a map `f` into
an additive commutative group if and only if it vanishes on the kernel of `f`. The domain need not
be commutative. -/
theorem exists_comp_eq_iff_ker_le_ker_of_divisibleBy {H G A : Type*} [AddGroup H]
    [AddCommGroup G] [AddCommGroup A] [DivisibleBy A ℤ] (f : H →+ G) (χ : H →+ A) :
    (∃ ψ : G →+ A, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    simp [AddMonoidHom.mem_ker.mp hx]
  have hker : f.rangeRestrict.ker ≤ χ.ker := by simpa using h
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    f.range.subtype Subtype.coe_injective
    (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ, hker⟩)
  refine ⟨F, AddMonoidHom.ext fun x ↦ ?_⟩
  simpa using DFunLike.congr_fun hF (f.rangeRestrict x)

end AddMonoidHom

namespace MonoidHom

/-- A homomorphism `χ` into a divisible commutative group factors through a map `f` into an
abelian group if and only if it is trivial on the kernel of `f`. The domain need not be abelian. -/
theorem exists_comp_eq_iff_ker_le_ker_of_rootableBy {H G A : Type*} [Group H] [CommGroup G]
    [CommGroup A] [RootableBy A ℕ] (f : H →* G) (χ : H →* A) :
    (∃ ψ : G →* A, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    simp [MonoidHom.mem_ker.mp hx]
  let : DivisibleBy (Additive A) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨F, hF⟩ := (f.toAdditive.exists_comp_eq_iff_ker_le_ker_of_divisibleBy χ.toAdditive).2
    fun x hx ↦ h hx
  exact ⟨MonoidHom.toAdditive.symm F, MonoidHom.ext fun x ↦
    congrArg Additive.toMul (DFunLike.congr_fun hF (Additive.ofMul x))⟩

end MonoidHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Extending homomorphisms into divisible groups

A homomorphism into a divisible abelian group extends along a map into an abelian group
if and only if it kills the kernel of that map. This is Baer's criterion
(`Module.Baer.of_divisible`), applied after descent to the image
(`AddMonoidHom.exists_comp_eq_iff_ker_le_ker_of_divisibleBy`), and its multiplicative form
(`MonoidHom.exists_comp_eq_iff_ker_le_ker_of_rootableBy`).

The domain of an injective map need not be a group: a homomorphism from a commutative monoid into a
divisible commutative group extends along every injective homomorphism into a cancellative
commutative monoid (`AddMonoidHom.exists_comp_eq_of_injective_of_divisibleBy` and
`MonoidHom.exists_comp_eq_of_injective_of_rootableBy`). Both monoids are replaced by their
Grothendieck groups, between which the induced map is again injective.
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

open Algebra GrothendieckAddGroup in
/-- A homomorphism `χ` from a commutative monoid into a divisible additive commutative group
extends along every injective homomorphism `f` into a cancellative commutative monoid. -/
theorem exists_comp_eq_of_injective_of_divisibleBy {M N A : Type*} [AddCommMonoid M]
    [AddCommMonoid N] [IsCancelAdd N] [AddCommGroup A] [DivisibleBy A ℤ] {f : M →+ N}
    (hf : Function.Injective f) (χ : M →+ A) : ∃ ψ : N →+ A, ψ.comp f = χ := by
  -- The map induced by `f` on Grothendieck groups is injective, so `lift χ` extends along it.
  let g : GrothendieckAddGroup M →+ GrothendieckAddGroup N :=
    (AddLocalization.addMonoidOf ⊤).map (g := f) (fun _ ↦ AddSubmonoid.mem_top _)
      (AddLocalization.addMonoidOf ⊤)
  have hg : g.ker = ⊥ := g.ker_eq_bot_iff.2 <|
    AddSubmonoid.LocalizationMap.map_injective_of_surjOn_or_injective _ _ (.inr of_injective) hf
  obtain ⟨ψ, hψ⟩ :=
    (g.exists_comp_eq_iff_ker_le_ker_of_divisibleBy (lift χ)).2 (hg.trans_le bot_le)
  have hgof (m : M) : g (of m) = of (f m) := AddSubmonoid.LocalizationMap.map_eq _ _ m
  refine ⟨ψ.comp of, AddMonoidHom.ext fun m ↦ ?_⟩
  simpa only [AddMonoidHom.comp_apply, hgof, lift_of] using DFunLike.congr_fun hψ (of m)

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

/-- A homomorphism `χ` from a commutative monoid into a divisible commutative group extends along
every injective homomorphism `f` into a cancellative commutative monoid. -/
theorem exists_comp_eq_of_injective_of_rootableBy {M N A : Type*} [CommMonoid M] [CommMonoid N]
    [IsCancelMul N] [CommGroup A] [RootableBy A ℕ] {f : M →* N} (hf : Function.Injective f)
    (χ : M →* A) : ∃ ψ : N →* A, ψ.comp f = χ := by
  let : DivisibleBy (Additive A) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨F, hF⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_divisibleBy
    (f := f.toAdditive) hf χ.toAdditive
  exact ⟨MonoidHom.toAdditive.symm F, MonoidHom.ext fun x ↦
    congrArg Additive.toMul (DFunLike.congr_fun hF (Additive.ofMul x))⟩

end MonoidHom

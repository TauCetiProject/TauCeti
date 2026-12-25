/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Extending homomorphisms into divisible groups

A homomorphism into a divisible abelian group extends along a map into an abelian group
if and only if it kills the kernel of that map. This is Baer's criterion
(`Module.Baer.of_isDivisibleBy`), applied after descent to the image
(`AddMonoidHom.exists_comp_eq_iff_ker_le_ker_of_isDivisibleBy`), and its multiplicative form
(`MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy`).
Consequently, a homomorphism `ψ` from a commutative group into a divisible commutative group that
is trivial on `R ⊓ U` agrees on `U` with a homomorphism trivial on `R`
(`MonoidHom.exists_le_ker_and_eqOn_of_inf_le_ker`).

The domain of an injective map need not be a group: a homomorphism from a commutative monoid into a
divisible commutative group extends along every injective homomorphism into a cancellative
commutative monoid (`AddMonoidHom.exists_comp_eq_of_injective_of_isDivisibleBy` and
`MonoidHom.exists_comp_eq_of_injective_of_isRootableBy`). Both monoids are replaced by their
Grothendieck groups, between which the induced map is again injective. Applied to the power maps of
the Grothendieck group, this shows that homomorphisms from a torsion-free commutative monoid into a
divisible commutative group have roots of all orders (`MonoidHom.exists_pow_eq_of_isRootableBy`).

In particular the values of a homomorphism into a divisible group can be prescribed on any family
of `ℤ`-linearly independent elements of an abelian group
(`LinearIndependent.exists_addMonoidHom_apply_eq` and
`LinearIndependent.exists_monoidHom_apply_eq`): the family generates a free abelian subgroup, from
which the homomorphism is extended.
-/

public section

namespace AddMonoidHom

/-- A homomorphism `χ` into a divisible additive commutative group factors through a map `f` into
an additive commutative group if and only if it vanishes on the kernel of `f`. The domain need not
be commutative. -/
theorem exists_comp_eq_iff_ker_le_ker_of_isDivisibleBy {H G A : Type*} [AddGroup H]
    [AddCommGroup G] [AddCommGroup A] [IsDivisibleBy A ℤ] (f : H →+ G) (χ : H →+ A) :
    (∃ ψ : G →+ A, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    simp [AddMonoidHom.mem_ker.mp hx]
  have hker : f.rangeRestrict.ker ≤ χ.ker := by simpa using h
  have := AddGroup.isDivisibleBy_int_iff_isDivisibleBy_nat.1 ‹IsDivisibleBy A ℤ›
  obtain ⟨F, hF⟩ := (Module.Baer.of_isDivisibleBy A).extension_property_addMonoidHom
    f.range.subtype Subtype.coe_injective
    (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ, hker⟩)
  refine ⟨F, AddMonoidHom.ext fun x ↦ ?_⟩
  simpa using DFunLike.congr_fun hF (f.rangeRestrict x)

open Algebra GrothendieckAddGroup in
/-- A homomorphism `χ` from a commutative monoid into a divisible additive commutative group
extends along every injective homomorphism `f` into a cancellative commutative monoid. -/
theorem exists_comp_eq_of_injective_of_isDivisibleBy {M N A : Type*} [AddCommMonoid M]
    [AddCommMonoid N] [IsCancelAdd N] [AddCommGroup A] [IsDivisibleBy A ℤ] {f : M →+ N}
    (hf : Function.Injective f) (χ : M →+ A) : ∃ ψ : N →+ A, ψ.comp f = χ := by
  -- The map induced by `f` on Grothendieck groups is injective, so `lift χ` extends along it.
  let g : GrothendieckAddGroup M →+ GrothendieckAddGroup N :=
    (AddLocalization.addMonoidOf ⊤).map (g := f) (fun _ ↦ AddSubmonoid.mem_top _)
      (AddLocalization.addMonoidOf ⊤)
  have hg : g.ker = ⊥ := g.ker_eq_bot_iff.2 <|
    AddSubmonoid.LocalizationMap.map_injective_of_surjOn_or_injective _ _ (.inr of_injective) hf
  obtain ⟨ψ, hψ⟩ :=
    (g.exists_comp_eq_iff_ker_le_ker_of_isDivisibleBy (lift χ)).2 (hg.trans_le bot_le)
  have hgof (m : M) : g (of m) = of (f m) := AddSubmonoid.LocalizationMap.map_eq _ _ m
  refine ⟨ψ.comp of, AddMonoidHom.ext fun m ↦ ?_⟩
  simpa only [AddMonoidHom.comp_apply, hgof, lift_of] using DFunLike.congr_fun hψ (of m)

end AddMonoidHom

namespace MonoidHom

/-- A homomorphism `χ` into a divisible commutative group factors through a map `f` into an
abelian group if and only if it is trivial on the kernel of `f`. The domain need not be abelian. -/
theorem exists_comp_eq_iff_ker_le_ker_of_isRootableBy {H G A : Type*} [Group H] [CommGroup G]
    [CommGroup A] [IsRootableBy A ℕ] (f : H →* G) (χ : H →* A) :
    (∃ ψ : G →* A, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    simp [MonoidHom.mem_ker.mp hx]
  obtain ⟨F, hF⟩ := (f.toAdditive.exists_comp_eq_iff_ker_le_ker_of_isDivisibleBy χ.toAdditive).2
    fun x hx ↦ h hx
  exact ⟨MonoidHom.toAdditive.symm F, MonoidHom.ext fun x ↦
    congrArg Additive.toMul (DFunLike.congr_fun hF (Additive.ofMul x))⟩

/-- A homomorphism `ψ` from a commutative group into a divisible commutative group that is trivial
on `R ⊓ U` agrees on `U` with a homomorphism trivial on `R`. -/
theorem exists_le_ker_and_eqOn_of_inf_le_ker {G A : Type*} [CommGroup G] [CommGroup A]
    [IsRootableBy A ℕ] {R U : Subgroup G} (ψ : G →* A) (hψ : R ⊓ U ≤ ψ.ker) :
    ∃ θ : G →* A, R ≤ θ.ker ∧ Set.EqOn θ ψ U := by
  -- `ψ|_U` is trivial on `R ⊓ U`, the kernel of `U → G ⧸ R`, so it factors through `G ⧸ R`.
  obtain ⟨e, he⟩ := (exists_comp_eq_iff_ker_le_ker_of_isRootableBy
    ((QuotientGroup.mk' R).comp U.subtype) (ψ.comp U.subtype)).2 fun a ha ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff] at ha
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact MonoidHom.mem_ker.mp (hψ (Subgroup.mem_inf.mpr ⟨ha, a.property⟩))
  refine ⟨e.comp (QuotientGroup.mk' R), fun r hr ↦ ?_, fun a ha ↦ ?_⟩
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff r).mpr hr, map_one]
  · simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply] using
      DFunLike.congr_fun he ⟨a, ha⟩

/-- A homomorphism `χ` from a commutative monoid into a divisible commutative group extends along
every injective homomorphism `f` into a cancellative commutative monoid. -/
theorem exists_comp_eq_of_injective_of_isRootableBy {M N A : Type*} [CommMonoid M] [CommMonoid N]
    [IsCancelMul N] [CommGroup A] [IsRootableBy A ℕ] {f : M →* N} (hf : Function.Injective f)
    (χ : M →* A) : ∃ ψ : N →* A, ψ.comp f = χ := by
  obtain ⟨F, hF⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_isDivisibleBy
    (f := f.toAdditive) hf χ.toAdditive
  exact ⟨MonoidHom.toAdditive.symm F, MonoidHom.ext fun x ↦
    congrArg Additive.toMul (DFunLike.congr_fun hF (Additive.ofMul x))⟩

open Algebra GrothendieckGroup in
/-- A homomorphism from a torsion-free commutative monoid into a divisible commutative group has an
`n`-th root for every `n ≠ 0`. -/
theorem exists_pow_eq_of_isRootableBy {M A : Type*} [CommMonoid M] [IsMulTorsionFree M]
    [CommGroup A] [IsRootableBy A ℕ] (χ : M →* A) {n : ℕ} (hn : n ≠ 0) :
    ∃ ψ : M →* A, ψ ^ n = χ := by
  -- The Grothendieck group of `M` is again torsion-free.
  have hinj : Function.Injective (powMonoidHom (α := GrothendieckGroup M) n) := by
    refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
    obtain ⟨a, b, hab⟩ := exists_mul_of_eq_of x
    have h : of (a ^ n) = of (b ^ n) := by
      rw [map_pow, map_pow, ← hab, mul_pow, show x ^ n = 1 from hx, one_mul]
    obtain ⟨⟨c, _⟩, hc⟩ := (Localization.monoidOf (⊤ : Submonoid M)).eq_iff_exists.mp h
    have hc : (c * c ^ (n - 1)) * a ^ n = (c * c ^ (n - 1)) * b ^ n := by
      rw [mul_right_comm, hc, mul_right_comm]
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), ← mul_pow, ← mul_pow] at hc
    have hcab := congrArg (of (M := M))
      (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (.all _ _) hc)
    rw [map_mul, map_mul, ← hab, mul_right_inj, mul_eq_right] at hcab
    exact hcab
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_injective_of_isRootableBy hinj (lift χ)
  refine ⟨ψ.comp of, MonoidHom.ext fun x ↦ ?_⟩
  exact (map_pow ψ (of x) n).symm.trans ((DFunLike.congr_fun hψ (of x)).trans (lift_of χ x))

end MonoidHom

namespace LinearIndependent

/-- **Homomorphisms into a divisible group have arbitrary values on linearly independent
elements.** For a `ℤ`-linearly independent family `v` in an abelian group `M` and any family `c` in
a divisible abelian group `A`, there is a homomorphism `M →+ A` with value `c i` at each `v i`. -/
theorem exists_addMonoidHom_apply_eq {ι M A : Type*} [AddCommGroup M] [AddCommGroup A]
    [IsDivisibleBy A ℤ] {v : ι → M} (hv : LinearIndependent ℤ v) (c : ι → A) :
    ∃ ψ : M →+ A, ∀ i, ψ (v i) = c i := by
  -- Extend the homomorphism `ℤ^(ι) → A` given by `c` along the injective map given by `v`.
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_isDivisibleBy
    (f := (Finsupp.linearCombination ℤ v).toAddMonoidHom) hv
    (Finsupp.linearCombination ℤ c).toAddMonoidHom
  exact ⟨ψ, fun i ↦ by simpa using DFunLike.congr_fun hψ (Finsupp.single i 1)⟩

/-- **Characters with values in a divisible group have arbitrary values on linearly independent
elements.** For a `ℤ`-linearly independent family `v` in an abelian group `M` and any family `c` in
a divisible commutative group `A`, written multiplicatively, there is a homomorphism from `M` to `A`
with value `c i` at each `v i`. -/
theorem exists_monoidHom_apply_eq {ι M A : Type*} [AddCommGroup M] [CommGroup A]
    [IsRootableBy A ℕ] {v : ι → M} (hv : LinearIndependent ℤ v) (c : ι → A) :
    ∃ ψ : Multiplicative M →* A, ∀ i, ψ (Multiplicative.ofAdd (v i)) = c i := by
  obtain ⟨ψ, hψ⟩ := hv.exists_addMonoidHom_apply_eq fun i ↦ Additive.ofMul (c i)
  exact ⟨AddMonoidHom.toMultiplicativeLeft ψ, fun i ↦ congrArg Additive.toMul (hψ i)⟩

end LinearIndependent

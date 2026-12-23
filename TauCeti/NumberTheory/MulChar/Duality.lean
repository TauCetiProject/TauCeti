/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.MulChar.Duality
import TauCeti.Algebra.Group.Hom.Instances

/-!
# The finite type of multiplicative characters of a monoid with finitely many units

Let `M` be a commutative monoid with finitely many units and `R` a domain. Mathlib's
`MulChar.finite` says that there are only finitely many characters `MulChar M R`. This file adds
the `Fintype` instance that sums over all characters need.

The characters trivial on a subgroup `H` of `Mˣ` are the characters of the quotient `Mˣ ⧸ H`.

If `Mˣ` has nonzero exponent and `R` contains enough roots of unity for it, all characters of `M`
with values in a domain containing `R` already take values in `R`.

## Main results

* `MulChar.instFintypeMulChar`: `MulChar M R` is a `Fintype` for `Mˣ` finite and `R` a domain.
* `MulChar.subtypeTrivialOnEquivQuotientToUnitHom`: the characters trivial on `H` correspond to the
  homomorphisms `Mˣ ⧸ H →* Rˣ`.
* `MulChar.bijective_ringHomCompHom`: an injective ring homomorphism `R →+* R'` into a domain
  identifies the characters with values in `R` with those with values in `R'`, if `R` has enough
  roots of unity for the exponent of `Mˣ`, which is nonzero.
-/

public section

namespace MulChar

/-- The characters of a monoid with finitely many units, with values in a domain, form a finite
type (Mathlib's `MulChar.finite`). This instance lets one write sums over all characters. -/
noncomputable instance instFintypeMulChar {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
    [IsDomain R] : Fintype (MulChar M R) :=
  .ofFinite _

/-- If the exponent of `Mˣ` is nonzero and `R` has enough roots of unity for it, an injective ring
homomorphism `σ : R →+* R'` into a domain identifies the characters of `M` with values in `R` with
those with values in `R'`: the values at units are roots of unity, which all come from `R`. -/
theorem bijective_ringHomCompHom {M R R' : Type*} [CommMonoid M] [NeZero (Monoid.exponent Mˣ)]
    [CommRing R] [CommRing R'] [IsDomain R'] [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]
    {σ : R →+* R'} (hσ : Function.Injective σ) :
    Function.Bijective (ringHomCompHom (R := M) σ) := by
  have : IsDomain R := hσ.isDomain σ
  refine ⟨injective_ringHomComp hσ, fun χ ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R (Monoid.exponent Mˣ)
  obtain ⟨f, hf⟩ := (MonoidHom.compHom_bijective_of_forall_pow_eq_one
    (f := Units.map (σ : R →* R')) (Units.map_injective hσ) Monoid.pow_exponent_eq_one
    fun y hy ↦ by
      obtain ⟨x, -, hx⟩ := (hζ.map_rootsOfUnity hσ).ge ((mem_rootsOfUnity _ y).mpr hy)
      exact ⟨x, hx⟩).surjective (equivToUnitHom χ)
  refine ⟨equivToUnitHom.symm f, MulChar.ext fun u ↦ ?_⟩
  simpa using congrArg Units.val (DFunLike.congr_fun hf u)

section TrivialOn

variable {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]

/-- The characters trivial on a subgroup `H` of `Mˣ` correspond to the homomorphisms
`Mˣ ⧸ H →* Rˣ`: Mathlib's `MulChar.equivToUnitHom` followed by
`MonoidHom.domRestrictHomKerEquiv`. -/
noncomputable def subtypeTrivialOnEquivQuotientToUnitHom (H : Subgroup Mˣ) :
    {χ : MulChar M R // ∀ h ∈ H, χ h = 1} ≃ (Mˣ ⧸ H →* Rˣ) :=
  (equivToUnitHom.subtypeEquiv fun χ ↦ by
    simp [MonoidHom.mem_ker, MonoidHom.domRestrict_eq_one_iff, Units.ext_iff]).trans
    (MonoidHom.domRestrictHomKerEquiv Rˣ H).toEquiv

/-- The quotient character attached to `χ` takes the value `χ u` at the class of `u`. -/
@[simp]
theorem subtypeTrivialOnEquivQuotientToUnitHom_apply (H : Subgroup Mˣ)
    (χ : {χ : MulChar M R // ∀ h ∈ H, χ h = 1}) (u : Mˣ) :
    (subtypeTrivialOnEquivQuotientToUnitHom H χ (u : Mˣ ⧸ H) : R) = (χ : MulChar M R) u := by
  simp [subtypeTrivialOnEquivQuotientToUnitHom]

/-- The character attached to a quotient character `ψ` takes the value `ψ u` at a unit `u`. -/
@[simp]
theorem subtypeTrivialOnEquivQuotientToUnitHom_symm_apply (H : Subgroup Mˣ) (ψ : Mˣ ⧸ H →* Rˣ)
    (u : Mˣ) :
    ((subtypeTrivialOnEquivQuotientToUnitHom H).symm ψ : MulChar M R) u =
      ((ψ (u : Mˣ ⧸ H) : Rˣ) : R) := by
  rw [← subtypeTrivialOnEquivQuotientToUnitHom_apply, Equiv.apply_symm_apply]

end TrivialOn

end MulChar

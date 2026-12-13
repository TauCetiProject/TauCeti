/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Range and codomain restrictions of `⋆`-algebra homomorphisms, and suprema of `⋆`-subalgebras

Mathlib defines `codRestrict` and `rangeRestrict` for `NonUnitalStarAlgHom`
(`Mathlib/Algebra/Star/NonUnitalSubalgebra.lean`) and `StarAlgHom`
(`Mathlib/Algebra/Star/Subalgebra.lean`), but omits surjectivity of `rangeRestrict` and
compatibility of `TwoSidedIdeal.ker` with codomain and range restriction. We supply both in
nonunital and unital generality, mirroring `AlgHom.rangeRestrict_surjective` and
`AlgHom.ker_rangeRestrict`. We also record that a nonunital `⋆`-algebra homomorphism factors
through any injective one whose range contains its range. Finally, the supremum of a family of
`⋆`-subalgebras has, as underlying subalgebra, the supremum of the underlying subalgebras,
complementing Mathlib's `StarSubalgebra.iInf_toSubalgebra`.

## Main results

* `NonUnitalStarAlgHom.rangeRestrict_surjective` and `StarAlgHom.rangeRestrict_surjective`:
  restricting a `⋆`-algebra homomorphism to its `⋆`-subalgebra range yields a surjective map.
* `NonUnitalStarAlgHom.ker_codRestrict`, `NonUnitalStarAlgHom.ker_rangeRestrict`,
  `StarAlgHom.ker_codRestrict`, and `StarAlgHom.ker_rangeRestrict`: restricting the codomain or
  range preserves `TwoSidedIdeal.ker`.
* `NonUnitalStarAlgHom.exists_comp_eq_of_range_le`: if `φ.range ≤ ψ.range` with `ψ` injective,
  then `φ` factors as `ψ.comp g`.
* `StarSubalgebra.iSup_toSubalgebra`: `(⨆ i, S i).toSubalgebra = ⨆ i, (S i).toSubalgebra`.

## Implementation notes

`NonUnitalStarAlgHom.rangeRestrict` is an `abbrev` for `NonUnitalStarAlgHom.codRestrict`, so
`@[simp]` is placed on `NonUnitalStarAlgHom.ker_codRestrict` (which already simplifies
`TwoSidedIdeal.ker f.rangeRestrict`), whereas `StarAlgHom.rangeRestrict` is an irreducible `def` and
receives its own `@[simp]` attribute.
-/

public section

namespace NonUnitalStarAlgHom

section RangeRestrict

variable {R A B : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module R B] [Star B]

/-- Restricting a nonunital `⋆`-algebra homomorphism to its range gives a surjective map. -/
theorem rangeRestrict_surjective (f : A →⋆ₙₐ[R] B) : Function.Surjective f.rangeRestrict :=
  fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩

end RangeRestrict

section Factor

variable {R A B C : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [Star A]
  [NonUnitalSemiring B] [Module R B] [Star B]
  [NonUnitalSemiring C] [Module R C] [Star C]

/-- A nonunital `⋆`-algebra homomorphism whose range lies in the range of an injective one factors
through it. -/
theorem exists_comp_eq_of_range_le {φ : A →⋆ₙₐ[R] C} {ψ : B →⋆ₙₐ[R] C}
    (hψ : Function.Injective ψ) (h : φ.range ≤ ψ.range) : ∃ g : A →⋆ₙₐ[R] B, ψ.comp g = φ := by
  let e := StarAlgEquiv.ofInjective' ψ hψ
  refine ⟨(NonUnitalStarAlgHom.ofClass e.symm).comp
    (φ.codRestrict ψ.range fun x ↦ h (φ.mem_range_self x)), ext fun x ↦ ?_⟩
  rw [comp_apply, ← StarAlgEquiv.ofInjective'_apply ψ hψ]
  simp [e]

end Factor

section Ker

variable {R A B : Type*} [CommSemiring R]
  [NonUnitalNonAssocRing A] [Module R A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module R B] [Star B]

/-- Restricting the codomain of a nonunital `⋆`-algebra homomorphism to a nonunital `⋆`-subalgebra
preserves its two-sided ideal kernel. -/
@[simp]
theorem ker_codRestrict (f : A →⋆ₙₐ[R] B) (S : NonUnitalStarSubalgebra R B)
    (hf : ∀ x, f x ∈ S) :
    TwoSidedIdeal.ker (f.codRestrict S hf) = TwoSidedIdeal.ker f := by
  ext a
  rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, Subtype.ext_iff]
  rfl

/-- Restricting a nonunital `⋆`-algebra homomorphism to its range preserves its two-sided ideal
kernel. -/
theorem ker_rangeRestrict (f : A →⋆ₙₐ[R] B) :
    TwoSidedIdeal.ker f.rangeRestrict = TwoSidedIdeal.ker f :=
  f.ker_codRestrict f.range f.mem_range_self

end Ker

end NonUnitalStarAlgHom

namespace StarAlgHom

section RangeRestrict

variable {R A B : Type*} [CommSemiring R] [StarRing R]
  [Semiring A] [Algebra R A] [StarRing A]
  [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]

/-- Restricting a unital `⋆`-algebra homomorphism to its range gives a surjective map. -/
theorem rangeRestrict_surjective (f : A →⋆ₐ[R] B) : Function.Surjective f.rangeRestrict :=
  f.toAlgHom.rangeRestrict_surjective

end RangeRestrict

section Ker

variable {R A B : Type*} [CommSemiring R] [StarRing R]
  [Ring A] [Algebra R A] [StarRing A]
  [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]

/-- Restricting the codomain of a unital `⋆`-algebra homomorphism to a `⋆`-subalgebra preserves its
two-sided ideal kernel. -/
@[simp]
theorem ker_codRestrict (f : A →⋆ₐ[R] B) (S : StarSubalgebra R B) (hf : ∀ x, f x ∈ S) :
    TwoSidedIdeal.ker (f.codRestrict S hf) = TwoSidedIdeal.ker f :=
  f.toNonUnitalStarAlgHom.ker_codRestrict S.toNonUnitalStarSubalgebra hf

/-- Restricting a unital `⋆`-algebra homomorphism to its range preserves its two-sided ideal kernel.
-/
@[simp]
theorem ker_rangeRestrict (f : A →⋆ₐ[R] B) :
    TwoSidedIdeal.ker f.rangeRestrict = TwoSidedIdeal.ker f :=
  f.ker_codRestrict f.range fun x => ⟨x, rfl⟩

end Ker

end StarAlgHom

namespace StarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R]
  [Semiring A] [Algebra R A] [StarRing A] [StarModule R A]

/-- The supremum of a family of `⋆`-subalgebras is the subalgebra generated by the family: the
subalgebra supremum is already closed under `star`. -/
@[simp]
theorem iSup_toSubalgebra {ι : Sort*} (S : ι → StarSubalgebra R A) :
    (⨆ i, S i).toSubalgebra = ⨆ i, (S i).toSubalgebra := by
  refine le_antisymm ?_ (iSup_le fun i => toSubalgebra_le_iff.2 (le_iSup S i))
  have hle (i : ι) : (S i).toSubalgebra ≤ ⨆ i, (S i).toSubalgebra :=
    le_iSup (fun i => (S i).toSubalgebra) i
  have hstar : ⨆ i, (S i).toSubalgebra ≤ star (⨆ i, (S i).toSubalgebra) :=
    iSup_le fun i x hx => (Subalgebra.mem_star_iff _ x).2 (hle i (star_mem (s := S i) hx))
  -- The subalgebra supremum, as a `⋆`-subalgebra.
  let T : StarSubalgebra R A :=
    { ⨆ i, (S i).toSubalgebra with
      star_mem' := fun hx => (Subalgebra.mem_star_iff _ _).1 (hstar hx) }
  exact toSubalgebra_le_iff.2 (iSup_le fun i => toSubalgebra_le_iff.1 (hle i) : ⨆ i, S i ≤ T)

end StarSubalgebra

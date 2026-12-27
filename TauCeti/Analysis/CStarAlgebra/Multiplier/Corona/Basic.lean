/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# The corona algebra

A C⋆-algebra `A` is a closed two-sided ideal of its multiplier algebra `𝓜(ℂ, A)`. The quotient
`𝓜(ℂ, A) ⧸ A` is the **corona algebra** of `A`, and `0 → A → 𝓜(ℂ, A) → 𝓜(ℂ, A) ⧸ A → 0` is the
corona extension. For the compact operators on a Hilbert space `H` this is the Calkin extension,
since `𝓜(ℂ, K(H)) ≅ B(H)`.

## Main declarations

* `DoubleCentralizer.coeTwoSidedIdeal A`: the closed two-sided ideal `A` of `𝓜(ℂ, A)`.
* `TauCeti.CoronaAlgebra A`: the corona algebra, a unital C⋆-algebra.
* `TauCeti.CoronaAlgebra.exact_coeHom_mkStarAlgHom`: exactness of the corona extension.
* `TauCeti.CoronaAlgebra.subsingleton_iff`: the corona algebra is zero exactly when `A` has a unit.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.7.3.
* J. Roe, *Lectures on K-Theory and Operator Algebras*, Chapter 12.
-/

public section

noncomputable section

open scoped MultiplierAlgebra

variable (A : Type*) [NonUnitalCStarAlgebra A]

namespace DoubleCentralizer

/-- The C⋆-algebra `A` as a two-sided ideal of its multiplier algebra. -/
def coeTwoSidedIdeal : TwoSidedIdeal 𝓜(ℂ, A) :=
  .mk' (Set.range (DoubleCentralizer.coe ℂ : A → 𝓜(ℂ, A))) ⟨0, coe_zero⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, coe_add a b⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, coe_neg a⟩)
    (by rintro m _ ⟨a, rfl⟩; exact ⟨m.fst a, (mul_coe_eq_coe_fst m a).symm⟩)
    (by rintro _ m ⟨a, rfl⟩; exact ⟨m.snd a, (coe_mul_eq_coe_snd a m).symm⟩)

variable {A}

@[simp]
theorem mem_coeTwoSidedIdeal {m : 𝓜(ℂ, A)} :
    m ∈ coeTwoSidedIdeal A ↔ ∃ a : A, (a : 𝓜(ℂ, A)) = m :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ m

theorem coe_coeTwoSidedIdeal :
    (coeTwoSidedIdeal A : Set 𝓜(ℂ, A)) = Set.range (DoubleCentralizer.coe ℂ : A → 𝓜(ℂ, A)) :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

instance isClosed_coeTwoSidedIdeal : IsClosed (coeTwoSidedIdeal A : Set 𝓜(ℂ, A)) := by
  rw [coe_coeTwoSidedIdeal]
  exact (isometry_coe (𝕜 := ℂ)).isClosedEmbedding.isClosed_range

end DoubleCentralizer

namespace TauCeti

open DoubleCentralizer TwoSidedIdeal.Quotient

/-- The **corona algebra** `𝓜(ℂ, A) ⧸ A` of a C⋆-algebra `A`: its multipliers modulo `A` itself. -/
abbrev CoronaAlgebra : Type _ :=
  𝓜(ℂ, A) ⧸ coeTwoSidedIdeal A

namespace CoronaAlgebra

/-- The corona extension `A → 𝓜(ℂ, A) → 𝓜(ℂ, A) ⧸ A` is exact. -/
theorem exact_coeHom_mkStarAlgHom :
    Function.Exact (coeHom : A →⋆ₙₐ[ℂ] 𝓜(ℂ, A)) (mkStarAlgHom (coeTwoSidedIdeal A)) := fun m ↦ by
  simp [eq_zero_iff_mem]

variable {A} in
/-- The corona algebra is zero exactly when `A` has a unit. -/
theorem subsingleton_iff :
    Subsingleton (CoronaAlgebra A) ↔ ∃ e : A, ∀ a, e * a = a ∧ a * e = a := by
  rw [← subsingleton_iff_zero_eq_one, eq_comm, ← map_one (mkUnitalStarAlgHom (coeTwoSidedIdeal A)),
    mkUnitalStarAlgHom_apply, eq_zero_iff_mem, mem_coeTwoSidedIdeal]
  refine exists_congr fun e ↦ ⟨fun h a ↦ ?_, fun h ↦ ext_fst fun a ↦ by simpa using (h a).1⟩
  constructor
  · simpa using congr(($h).fst a)
  · simpa using congr(($h).snd a)

end CoronaAlgebra

end TauCeti

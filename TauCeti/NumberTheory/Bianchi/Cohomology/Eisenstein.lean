/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Bianchi.Cohomology.Rotation

/-!
# The Eisenstein quotient of Bianchi cohomology

For `Γ ≤ GL₂(K)` and a trivial representation `A` of `Γ`, the **Eisenstein quotient** is
`H¹_Eis(Γ, A) = H¹(Γ, A) / H¹_cusp(Γ, A)`. This file defines it together with the quotient map
and its kernel, and proves the vanishing criterion of §1.2: if every cusp of `Γ` is rotating
(i.e. for every cusp some stabilizer element has diagonal ratio `≠ 1`), then `H¹_cusp(Γ, A)` is
all of `H¹(Γ, A)` and `H¹_Eis(Γ, A)` is a subsingleton.

## Main definitions

* `TauCeti.Bianchi.eisensteinH1`: the quotient `H¹ / H¹_cusp`.
* `TauCeti.Bianchi.eisensteinMk`: the quotient map `H¹ → H¹_Eis`.

## Main results

* `TauCeti.Bianchi.ker_eisensteinMk`: the kernel of `eisensteinMk` is `H¹_cusp`.
* `TauCeti.Bianchi.cuspidalH1_eq_top_of_forall_cuspDiagRatio_ne_one`: if every cusp is rotating,
  then `H¹_cusp = H¹`.
* `TauCeti.Bianchi.subsingleton_eisensteinH1_of_forall_cuspDiagRatio_ne_one`: under the same
  hypothesis the Eisenstein quotient is a subsingleton.
-/

public section

universe u

open groupCohomology CategoryTheory MulAction
open scoped LinearAlgebra.Projectivization nonZeroDivisors

namespace TauCeti.Bianchi

section Eisenstein

variable {K : Type u} [Field K]

variable {k : Type u} [CommRing k] {Γ : Subgroup (GL (Fin 2) K)} (A : Rep k Γ) [A.IsTrivial]

/-- The **Eisenstein quotient** `H¹_Eis(Γ, A) = H¹(Γ, A) / H¹_cusp(Γ, A)`. -/
noncomputable abbrev eisensteinH1 (K : Type u) [Field K] {k : Type u} [CommRing k]
    {Γ : Subgroup (GL (Fin 2) K)} (A : Rep k Γ) [A.IsTrivial] :=
  H1 A ⧸ cuspidalH1 K A

/-- The quotient map `H¹(Γ, A) → H¹_Eis(Γ, A)`. -/
noncomputable def eisensteinMk (K : Type u) [Field K] {k : Type u} [CommRing k]
    {Γ : Subgroup (GL (Fin 2) K)} (A : Rep k Γ) [A.IsTrivial] :
    H1 A →ₗ[k] eisensteinH1 K A :=
  (cuspidalH1 K A).mkQ

/-- The kernel of the Eisenstein quotient map is the cuspidal cohomology. -/
@[simp]
theorem ker_eisensteinMk (K : Type u) [Field K] {k : Type u} [CommRing k]
    {Γ : Subgroup (GL (Fin 2) K)} (A : Rep k Γ) [A.IsTrivial] :
    LinearMap.ker (eisensteinMk K A) = cuspidalH1 K A :=
  Submodule.ker_mkQ (cuspidalH1 K A)

/-- The Eisenstein quotient map is surjective. -/
theorem eisensteinMk_surjective (K : Type u) [Field K] {k : Type u} [CommRing k]
    {Γ : Subgroup (GL (Fin 2) K)} (A : Rep k Γ) [A.IsTrivial] :
    Function.Surjective (eisensteinMk K A) :=
  Submodule.mkQ_surjective (cuspidalH1 K A)

end Eisenstein

section RotatingCusps

variable {K : Type u} [Field K] {k : Type u} [CommRing k] {Γ : Subgroup (GL (Fin 2) K)}
  {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
  [IsIntegrallyClosed 𝒪] [Finite 𝒪ˣ] {𝔫 : Ideal 𝒪} {𝔞 : FractionalIdeal 𝒪⁰ K}
  (A : Rep k Γ) [A.IsTrivial] [IsAddTorsionFree A]

/-- **All-rotating cusps imply cuspidality is automatic**: if every cusp of `Γ` has a stabilizer
element with diagonal ratio `≠ 1`, then `H¹_cusp(Γ, A)` is all of `H¹(Γ, A)`. -/
theorem cuspidalH1_eq_top_of_forall_cuspDiagRatio_ne_one
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞)
    (hrot : ∀ c : ℙ K (Fin 2 → K), ∃ γ₀ : stabilizer Γ c, Γ.cuspDiagRatio c γ₀ ≠ 1) :
    cuspidalH1 K A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_cuspidalH1_iff_forall_cuspDiagRatio_eq_one hΓ]
  intro c hc
  obtain ⟨γ₀, hγ₀⟩ := hrot c
  exact (hγ₀ (by rw [hc]; rfl)).elim

/-- **Vanishing of the Eisenstein quotient**: if every cusp of `Γ` is rotating, then
`H¹_Eis(Γ, A)` is a subsingleton. -/
theorem subsingleton_eisensteinH1_of_forall_cuspDiagRatio_ne_one
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞)
    (hrot : ∀ c : ℙ K (Fin 2 → K), ∃ γ₀ : stabilizer Γ c, Γ.cuspDiagRatio c γ₀ ≠ 1) :
    Subsingleton (eisensteinH1 K A) := by
  change Subsingleton (H1 A ⧸ cuspidalH1 K A)
  rw [Submodule.Quotient.subsingleton_iff]
  exact cuspidalH1_eq_top_of_forall_cuspDiagRatio_ne_one A hΓ hrot

end RotatingCusps

end TauCeti.Bianchi

end

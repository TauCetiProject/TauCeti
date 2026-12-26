/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.EulerFactor
public import TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Local Euler factors from a cyclotomic quotient

For a finite commutative group `G` and a map `f : (ZMod N)ˣ →* G`, pull each character of `G`
back along `f` and take its primitive Dirichlet character. Fix a prime `p`, possibly dividing
`N`. The characters ramified at `p` contribute a factor of one. The others are the characters
of the quotient of `G` by the image of inertia. On this quotient they evaluate at Frobenius.

This extends the product calculation in
`TauCeti.NumberTheory.DirichletCharacter.Polynomial` to cyclotomic subfields. It uses the
Frobenius coset description and the finite abelian group Euler factor. The map need not
be surjective.
-/

public section

open Polynomial DirichletCharacter

namespace MonoidHom

variable {G R : Type*} [CommGroup G] [Finite G] [CommRing R] [IsDomain R]
variable {N p : ℕ} [NeZero N]

/-- Discard the ramified characters in a product at `p` and index the remaining terms
by characters of the inertia quotient, evaluated at any representative of Frobenius. -/
theorem prod_primitiveCharacter_comp_prime_eq {M : Type*} [CommMonoid M]
    (f : (ZMod N)ˣ →* G) (hp : p.Prime) {g : G} (hg : g ∈ f.frobeniusCoset hp 1)
    {F : R → M} (hF : F 0 = 1) :
    ∏ χ : G →* Rˣ, F ((primitiveCharacter (MulChar.ofUnitHom (χ.comp f))) p) =
      ∏ ψ : (G ⧸ f.cyclotomicInertia p) →* Rˣ,
        F (ψ (QuotientGroup.mk' (f.cyclotomicInertia p) g) : R) := by
  let I := f.cyclotomicInertia p
  let π := QuotientGroup.mk' I
  symm
  refine Fintype.prod_of_injective (fun ψ : (G ⧸ I) →* Rˣ ↦ ψ.comp π)
    (fun _ _ h ↦ (MonoidHom.cancel_right (QuotientGroup.mk'_surjective I)).mp h) _ _ ?_ ?_
  · intro χ hχ
    have hd : p ∣ conductor (MulChar.ofUnitHom (χ.comp f)) := by
      by_contra h
      have hI := (f.not_dvd_conductor_ofUnitHom_comp_iff χ hp).mp h
      exact hχ ⟨QuotientGroup.lift I χ hI, QuotientGroup.lift_comp_mk' I χ hI⟩
    rw [primitiveCharacter_apply_prime_eq_zero _ hp hd, hF]
  · intro ψ
    obtain ⟨u, hu, rfl⟩ := (f.mem_frobeniusCoset_iff hp).mp hg
    have hI : I ≤ (ψ.comp π).ker := by
      intro x hx
      have hπ : x ∈ π.ker := by rwa [QuotientGroup.ker_mk']
      exact mem_ker.mpr (by rw [comp_apply, mem_ker.mp hπ, map_one])
    exact congrArg F (by simpa only [pow_one, comp_apply] using
      (f.primitiveCharacter_apply_pow_eq_of_le_ker (ψ.comp π) hp hI hu).symm)

/-- The polynomial Euler factor of the primitive pullbacks is determined by the order
of Frobenius modulo inertia and the size of that quotient. -/
theorem prod_one_sub_C_primitiveCharacter_comp_prime_mul_X
    (f : (ZMod N)ˣ →* G) (hp : p.Prime) {g : G} (hg : g ∈ f.frobeniusCoset hp 1)
    [HasEnoughRootsOfUnity R (Monoid.exponent (G ⧸ f.cyclotomicInertia p))] :
    let a := QuotientGroup.mk' (f.cyclotomicInertia p) g
    ∏ χ : G →* Rˣ, (1 - C ((primitiveCharacter (MulChar.ofUnitHom (χ.comp f))) p) * X) =
      (1 - X ^ orderOf a) ^ (Nat.card (G ⧸ f.cyclotomicInertia p) / orderOf a) := by
  rw [f.prod_primitiveCharacter_comp_prime_eq hp hg (F := fun z : R ↦ 1 - C z * X) (by simp)]
  exact CommGroup.prod_one_sub_C_monoidHom_mul_X _

/-- The local factor evaluated at `z`, including at primes dividing the ambient level. -/
theorem prod_one_sub_primitiveCharacter_comp_prime_mul
    (f : (ZMod N)ˣ →* G) (hp : p.Prime) {g : G} (hg : g ∈ f.frobeniusCoset hp 1)
    [HasEnoughRootsOfUnity R (Monoid.exponent (G ⧸ f.cyclotomicInertia p))] (z : R) :
    let a := QuotientGroup.mk' (f.cyclotomicInertia p) g
    ∏ χ : G →* Rˣ, (1 - (primitiveCharacter (MulChar.ofUnitHom (χ.comp f))) p * z) =
      (1 - z ^ orderOf a) ^ (Nat.card (G ⧸ f.cyclotomicInertia p) / orderOf a) := by
  have h := congrArg (Polynomial.eval z)
    (f.prod_one_sub_C_primitiveCharacter_comp_prime_mul_X (R := R) hp hg)
  simpa [eval_prod] using h

end MonoidHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.LocalizationAtPrime
public import TauCeti.GroupTheory.Divisible.RatModule
public import TauCeti.RingTheory.AdicCompletion.Regular.Basis
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Rational vector spaces associated to completion at a prime

Let `M` be a module without `p`-torsion over a commutative ring in which the integers prime
to `p` are units. The kernel of the map to the `p`-adic completion is the maximal divisible
subgroup. Both this kernel and the cokernel admit rational vector-space structures.

If `P` is the span of lifts of a basis modulo `p`, the quotient of `M` by the sum of `P` and
the maximal divisible subgroup also admits a rational vector-space structure. This does
not assert that `P` is a direct summand of `M`. No finiteness hypothesis on the basis is
required. As in `TauCeti.nonempty_ratModule`, we leave the choice of the unique structure
local to callers.

## References

* C. Weibel, *The K-book*, proof of Proposition VI.7.3 and Warning VI.7.5.
* C. Weibel, *Algebraic K-theory of rings of integers in local and global fields*,
  Handbook of K-theory, Corollary 63.
-/

public section

open AdicCompletion Function Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {p : ℕ}
  (hp : p.Prime) (hR : ∀ n : ℕ, n.Coprime p → IsUnit (n : R))

namespace TauCeti

include hp hR in
/-- For a module over a `ℤ_(p)`-algebra, bijectivity of multiplication by `p` gives a rational
vector-space structure. -/
theorem nonempty_ratModule_of_bijective_smul_prime (hM : Bijective fun x : M ↦ (p : R) • x) :
    Nonempty (Module ℚ M) := by
  have h := fun {n : ℕ} (hn : n ≠ 0) ↦ bijective_nsmul_of_bijective_smul_prime hp hR hM hn
  let : DivisibleBy M ℕ := divisibleByOfSMulRightSurj M ℕ fun hn ↦ (h hn).surjective
  have : HasUniqueDiv M := hasUniqueDiv_iff_isSMulRegular.mpr fun _ hn ↦ (h hn).injective
  exact nonempty_ratModule M

end TauCeti

open TauCeti TauCeti.AddCommGroup

variable {I : Ideal R} (hI : I = Ideal.span {(p : R)}) (hM : IsSMulRegular M (p : R))

include hp hR hI hM

/-- For a `p`-torsion-free module over a `ℤ_(p)`-algebra, the kernel of completion at `p`
is precisely the maximal divisible subgroup. -/
theorem TauCeti.AddCommGroup.maxDivisible_eq_ker_adicCompletionOf :
    maxDivisible M = (LinearMap.ker (of I M)).toAddSubgroup := by
  rw [hI, ker_of_span_singleton, maxDivisible_eq_toAddSubgroup_iInf_pow_smul_top hp hR hM]

/-- The kernel of completion at `p` admits a rational vector-space structure. -/
theorem IsSMulRegular.nonempty_ratModule_ker_adicCompletionOf :
    Nonempty (Module ℚ (LinearMap.ker (of I M))) := by
  apply nonempty_ratModule_of_bijective_smul_prime hp hR
  refine ⟨fun x y h ↦ Subtype.ext (hM (congrArg Subtype.val h)), fun x ↦ ?_⟩
  have hker := maxDivisible_eq_ker_adicCompletionOf hp hR hI hM
  have hx : x.val ∈ maxDivisible M := hker.symm ▸ x.property
  obtain ⟨y, hy, he⟩ := exists_mem_maxDivisible_nsmul_eq hx hp.ne_zero
  rw [hker] at hy
  exact ⟨⟨y, hy⟩, Subtype.ext ((Nat.cast_smul_eq_nsmul R p y).trans he)⟩

/-- The cokernel of completion at `p` admits a rational vector-space structure. -/
theorem IsSMulRegular.nonempty_ratModule_quotient_range_adicCompletionOf :
    Nonempty (Module ℚ (AdicCompletion I M ⧸ LinearMap.range (of I M))) := by
  rw [hI]
  exact nonempty_ratModule_of_bijective_smul_prime hp hR
    hM.bijective_smul_quotient_range_adicCompletionOf

/-- The quotient by the sum of the span of the lifts and the maximal divisible subgroup is
a rational vector space. This makes no splitting assertion about the span. -/
theorem Module.Basis.nonempty_ratModule_quotient_span_sup_maxDivisible {ι : Type*}
    (b : Module.Basis ι (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M)))
    (v : ι → M) (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) :
    Nonempty (Module ℚ (M ⧸ ((span R (Set.range v)).toAddSubgroup ⊔ maxDivisible M))) := by
  rw [maxDivisible_eq_toAddSubgroup_iInf_pow_smul_top hp hR hM,
    ← sup_toAddSubgroup, ← Finsupp.range_linearCombination]
  -- Infer the scalar action on the submodule quotient before viewing it as the quotient
  -- by the underlying additive subgroup.
  have h := nonempty_ratModule_of_bijective_smul_prime hp hR
    (hM.bijective_smul_quotient_range_sup_iInf
      (b.bijective_quotSMulTop_map_linearCombination v hv hI))
  exact h

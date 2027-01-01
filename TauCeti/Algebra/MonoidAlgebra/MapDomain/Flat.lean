/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.Group.Hom.Integral
import Mathlib.Algebra.MonoidAlgebra.Support
import TauCeti.RingTheory.Flat.FiniteSubset
import TauCeti.RingTheory.RingHom.Flat

/-!
# Flatness of monoid algebras along integral homomorphisms

For an injective integral homomorphism `f : M → N` of commutative monoids with cancellative
target, `R[N]` is flat over `R[M]` for any commutative ring `R`.
This applies to local monomial charts of toroidal morphisms when the map of characteristic
monoids is injective and integral. Conversely, if the target is cancellative, flatness over
any nonzero commutative ring implies integrality. The converse follows by applying
the equational criterion for flatness to a two-term relation between monomials.

Each finite set of exponents is covered by disjoint translates of the image of `f`.
The monomials at the translating elements are linearly independent over the source algebra,
so every finite subset of the target algebra lies in a free submodule. This argument also
applies when there is no global choice of such representatives, as for `ℕ → ℤ`.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, Proposition 4.1.
-/

public section

open MonoidAlgebra

namespace TauCeti.MonoidAlgebra

variable {M N : Type*} [Monoid M] [Monoid N] [IsRightCancelMul N] {f : M →* N}

/-- For an injective homomorphism into a right-cancellative monoid, monomials at representatives
of pairwise disjoint right translates of the image are linearly independent over the source
monoid algebra. -/
@[to_additive (dont_translate := R)
  TauCeti.AddMonoidAlgebra.linearIndependent_single_of_pairwiseDisjoint
  /-- For an injective homomorphism into a right-cancellative additive monoid, monomials at
  representatives of pairwise disjoint right translates of the image are linearly independent
  over the source additive monoid algebra. -/]
theorem linearIndependent_single_of_pairwiseDisjoint (R : Type*) [Semiring R]
    (hf : Function.Injective f) {t : Set N}
    (hd : t.PairwiseDisjoint fun y ↦ Set.range fun a ↦ f a * y) :
    letI := (mapDomainRingHom R f).toModule
    LinearIndependent R[M] (fun y : t ↦ single y.val (1 : R)) := by
  let := (mapDomainRingHom R f).toModule
  classical
  refine linearIndependent_iff'ₛ.mpr fun s u v huv y hy ↦ ?_
  ext a
  have hcoeff (w : t → R[M]) :
      (∑ z ∈ s, w z • single z.val (1 : R)).coeff (f a * y.val) = (w y).coeff a := by
    simp only [RingHom.toModule_smul, mapDomainRingHom_apply, coeff_sum, sum_apply]
    rw [Finset.sum_eq_single_of_mem y hy]
    · rw [coeff_mul_single_eq_coeff_mul (f a) (fun _ _ ↦ mul_left_inj y.val), mul_one,
        coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hf]
    · intro z _ hzy
      by_contra h
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp
        (support_coeff_mul_single_subset _ _ _ (Finsupp.mem_support_iff.mpr h))
      rw [coeff_mapDomain] at hu
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
      exact Set.disjoint_left.mp (hd y.property z.property
        (fun h ↦ hzy (Subtype.ext h.symm))) ⟨a, rfl⟩ ⟨b, he⟩
  rw [← hcoeff, ← hcoeff, huv]

end TauCeti.MonoidAlgebra

namespace MonoidHom

variable {M N : Type*} [CommMonoid M] [CommMonoid N] [IsCancelMul N]

/-- An injective integral homomorphism with cancellative target induces a flat map of monoid
algebras over any commutative ring. -/
@[to_additive (dont_translate := R)
  /-- An injective integral additive homomorphism with cancellative target induces a flat map
  of additive monoid algebras over any commutative ring. -/]
theorem IsIntegral.flat_mapDomainRingHom {f : M →* N} (hint : f.IsIntegral)
    (hf : Function.Injective f) (R : Type*) [CommRing R] : (mapDomainRingHom R f).Flat := by
  classical
  let := (mapDomainRingHom R f).toModule
  refine Module.Flat.of_forall_finset_subset fun s ↦ ?_
  obtain ⟨t, -, hd, hcov⟩ := hint.exists_finite_pairwiseDisjoint_cover
    (s.biUnion fun x ↦ x.coeff.support).finite_toSet
  let P := Submodule.span R[M] (Set.range fun y : t ↦ single y.val (1 : R))
  have : Module.Free R[M] P :=
    Module.Free.of_basis (Module.Basis.span
      (TauCeti.MonoidAlgebra.linearIndependent_single_of_pairwiseDisjoint R hf hd))
  refine ⟨P, Module.Flat.of_free, fun x hx ↦ ?_⟩
  rw [← sum_coeff_single x, Finsupp.sum]
  refine P.sum_mem fun n hn ↦ ?_
  obtain ⟨y, hy, a, rfl⟩ := hcov n (Finset.mem_biUnion.mpr ⟨x, hx, hn⟩)
  have h : single y (1 : R) ∈ P := Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  simpa only [RingHom.toModule_smul, mapDomainRingHom_apply, mapDomain_single,
    single_mul_single, mul_one] using P.smul_mem (single a (x.coeff (f a * y))) h

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- For a homomorphism of commutative monoids with cancellative target, flatness of the induced
map of monoid algebras over a nonzero commutative ring implies Kato's factorization criterion,
even without assuming injectivity. -/
@[to_additive (dont_translate := R)
  /-- For a homomorphism of additive commutative monoids with cancellative target, flatness of
  the induced map of additive monoid algebras over a nonzero commutative ring implies Kato's
  factorization criterion, even without assuming injectivity. -/]
theorem isIntegral_of_flat_mapDomainRingHom (f : M →* N) (hf : (mapDomainRingHom R f).Flat) :
    f.IsIntegral := by
  classical
  apply isIntegral_iff.mpr
  intro a₁ a₂ b₁ b₂ h
  -- Trivialize the two-term relation between monomials.
  obtain ⟨k, c, y, hy, hc⟩ := hf.exists_eq_sum_mul_of_sum_mul_eq_zero
    (f := ![single a₁ (1 : R), -single a₂ 1]) (x := ![single b₁ (1 : R), single b₂ 1])
    (by
      simp [Fin.sum_univ_two, -mapDomainRingHom_apply, neg_mul]
      simp [single_mul_single, h])
  -- Some summand contributes to the coefficient at b₁.
  have hsum : (∑ j, (mapDomain f (c 0 j) * y j).coeff b₁) = 1 := by
    simpa [sum_apply] using congrArg (fun z : R[N] ↦ z.coeff b₁) (hy 0).symm
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  obtain ⟨u, hu, b, -, hub⟩ := Finset.mem_mul.mp
    (support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr hj))
  -- Translate in the cancellative target before lifting a surviving exponent to the source.
  have hmem : f a₁ * u ∈ (mapDomain f (single a₁ (1 : R) * c 0 j)).coeff.support := by
    rw [mapDomain_mul, mapDomain_single, Finsupp.mem_support_iff, coeff_single_mul_mul, one_mul]
    exact Finsupp.mem_support_iff.mp hu
  rw [coeff_mapDomain] at hmem
  obtain ⟨m, hm, hfm⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  obtain ⟨a₃, -, rfl⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset _ _ _ hm)
  rw [map_mul, mul_right_inj] at hfm
  subst u
  -- Its matching exponent in the same column gives the other factor.
  have heq : single a₁ (1 : R) * c 0 j = single a₂ 1 * c 1 j := by
    simpa [Fin.sum_univ_two, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using hc j
  rw [heq] at hm
  obtain ⟨a₄, -, ha⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset _ _ _ hm)
  refine ⟨a₃, a₄, b, hub.symm, mul_left_cancel (a := f a₂) ?_, ha.symm⟩
  calc
    f a₂ * b₂ = f a₁ * (f a₃ * b) := by rw [hub, h]
    _ = f (a₂ * a₄) * b := by rw [ha, map_mul, mul_assoc]
    _ = f a₂ * (f a₄ * b) := by rw [map_mul, mul_assoc]

end MonoidHom

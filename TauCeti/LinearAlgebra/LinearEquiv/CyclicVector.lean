/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.CyclicVector
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Cyclic vectors for semilinear automorphisms

A semilinear automorphism of an `n`-dimensional vector space has a basis consisting of
the first `n` iterates of one vector if the first `n` powers of the scalar automorphism
are distinct. In particular this holds when the scalar automorphism has infinite order.
Such a basis turns a finite-dimensional difference module into a scalar equation of order `n`.

The proof expands the determinant of the iterates of a linear combination of vectors.
Dedekind's independence of multiplicative characters isolates a coefficient equal to one.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Lemma 2.1.1.
-/

open Function Module TauCeti
open scoped BigOperators

namespace LinearEquiv

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The character attached to a choice of a summand in each column of the determinant. -/
private def iterateCharacter (σ : K ≃+* K) {n : ℕ} (f : Fin n → Fin n) :
    (Fin n → K) →* K :=
  ∏ i : Fin n, ((σ ^ (i : ℕ)).toRingHom.toMonoidHom).comp
    (Pi.evalMonoidHom (fun _ : Fin n ↦ K) (f i))

private theorem iterateCharacter_apply (σ : K ≃+* K) {n : ℕ} (f : Fin n → Fin n)
    (a : Fin n → K) :
    iterateCharacter σ f a = ∏ i : Fin n, (σ ^ (i : ℕ)) (a (f i)) := by
  simp [iterateCharacter, MonoidHom.finsetProd_apply]

private theorem iterateCharacter_update (σ : K ≃+* K) {n : ℕ} {f : Fin n → Fin n}
    (hf : Injective f) (i : Fin n) (a : K) :
    iterateCharacter σ f (update 1 (f i) a) = (σ ^ (i : ℕ)) a := by
  rw [iterateCharacter_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [update_of_ne (hf.ne hj)]
  · simp

private theorem eq_id_of_iterateCharacter_eq (σ : K ≃+* K) {n : ℕ}
    (hσ : Injective fun i : Fin n ↦ σ ^ (i : ℕ)) {f : Fin n → Fin n}
    (h : iterateCharacter σ f = iterateCharacter σ id) : f = id := by
  have hsurj : Surjective f := by
    intro j
    by_contra! hj
    have hl : iterateCharacter σ f (update 1 j 0) = 1 := by
      simp [iterateCharacter_apply, update_of_ne (hj _)]
    have hr : iterateCharacter σ id (update 1 j 0) = 0 := by
      simpa only [id_eq, map_zero] using iterateCharacter_update σ injective_id j 0
    exact one_ne_zero (hl.symm.trans ((DFunLike.congr_fun h _).trans hr))
  funext i
  apply hσ
  ext a
  have hl := iterateCharacter_update σ (Finite.injective_iff_surjective.mpr hsurj) i a
  have hr := iterateCharacter_update σ injective_id (f i) a
  exact hr.symm.trans ((DFunLike.congr_fun h _).symm.trans hl)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {σ : K ≃+* K}

private theorem exists_det_iterate_ne_zero (Φ : V ≃ₛₗ[(σ : K →+* K)] V) {n : ℕ}
    (b : Basis (Fin n) K V) (hσ : Injective fun i : Fin n ↦ σ ^ (i : ℕ)) :
    ∃ v : V, b.det (fun i : Fin n ↦ Φ^[i.val] v) ≠ 0 := by
  classical
  by_contra! h
  let e (i : Fin n) : V := Φ.symm^[i.val] (b i)
  let c (f : Fin n → Fin n) : K := b.det fun i ↦ Φ^[i.val] (e (f i))
  have hc : c id = 1 := by
    have he (i : Fin n) : Φ^[i.val] (e i) = b i :=
      LeftInverse.iterate Φ.apply_symm_apply i.val (b i)
    simpa only [c, id_eq, he] using b.det_self
  -- Expand by multilinearity in the columns of the iterate determinant.
  have hsum (a : Fin n → K) : ∑ f, c f * iterateCharacter σ f a = 0 := by
    specialize h (∑ j, a j • e j)
    simp only [TauCeti.iterate_map_sum, TauCeti.iterate_map_smulₛₗ, RingHom.coe_coe,
      ← RingAut.coe_pow] at h
    rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum] at h
    simpa only [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap,
      RingHom.id_apply, smul_eq_mul, iterateCharacter_apply, c, mul_comm] using h
  -- Group coincident characters. Only the identity choice contributes to its character.
  let s := Finset.univ.image (iterateCharacter σ (n := n))
  have ha := (linearIndependent_iff'.mp (linearIndependent_monoidHom (Fin n → K) K)) s
    (fun χ ↦ ∑ f ∈ Finset.univ.filter (fun f ↦ iterateCharacter σ f = χ), c f) (by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
      calc
        _ = ∑ χ ∈ s, ∑ f ∈ Finset.univ.filter (fun f ↦ iterateCharacter σ f = χ),
            c f * iterateCharacter σ f a := by
          refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun f hf ↦ ?_
          rw [(Finset.mem_filter.mp hf).2]
        _ = 0 := (Finset.sum_fiberwise_of_maps_to
          (fun f hf ↦ Finset.mem_image_of_mem (iterateCharacter σ) hf) _).trans (hsum a))
  have hz := ha (iterateCharacter σ (id : Fin n → Fin n))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hf : Finset.univ.filter
      (fun f : Fin n → Fin n ↦ iterateCharacter σ f = iterateCharacter σ id) = {id} := by
    ext f
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
      ⟨eq_id_of_iterateCharacter_eq σ hσ, fun hf ↦ congrArg (iterateCharacter σ) hf⟩
  rw [hf, Finset.sum_singleton, hc] at hz
  exact one_ne_zero hz

/-- A semilinear automorphism of a finite-dimensional vector space has an iterate basis
if the first `finrank K V` powers of the scalar automorphism are distinct. -/
public theorem exists_cyclicVector_of_injective_pow (Φ : V ≃ₛₗ[(σ : K →+* K)] V)
    [FiniteDimensional K V] (hσ : Injective fun i : Fin (finrank K V) ↦ σ ^ (i : ℕ)) :
    ∃ v : V, IsCyclicVector K Φ.toLinearMap.toAddMonoidHom (finrank K V) v := by
  let b := Module.finBasis K V
  obtain ⟨v, hv⟩ := exists_det_iterate_ne_zero Φ b hσ
  let D : AddMonoid.End V := Φ.toLinearMap.toAddMonoidHom
  have hpow (i : Fin (finrank K V)) : (D ^ (i : ℕ)) v = Φ^[i.val] v :=
    congrFun (AddMonoid.End.coe_pow V D i.val) v
  refine ⟨v, (isCyclicVector_iff_isUnit_det (D := D) b).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  rwa [funext hpow]

/-- The cyclic-vector theorem for an infinite-order scalar automorphism. The iterates of a
single vector under the semilinear automorphism form a basis, starting with the vector itself. -/
public theorem exists_cyclicVector (Φ : V ≃ₛₗ[(σ : K →+* K)] V) [FiniteDimensional K V]
    (hσ : ¬ IsOfFinOrder σ) :
    ∃ v : V, IsCyclicVector K Φ.toLinearMap.toAddMonoidHom (finrank K V) v :=
  Φ.exists_cyclicVector_of_injective_pow
    ((injective_pow_iff_not_isOfFinOrder.mpr hσ).comp Fin.val_injective)

/-- In a nonempty iterate basis, the coefficient of the cyclic vector in the first
iterate beyond the basis is nonzero. Over a ring, its negative is the constant
coefficient of the monic scalar equation satisfied by that vector. Over a commutative
ring, `TauCeti.IsCyclicVector.of_basis` turns such a basis into a cyclicity witness,
and `TauCeti.IsCyclicVector.coe_basis` describes the basis recovered from a witness. -/
public theorem repr_iterate_zero_ne_zero {R M : Type*} [Semiring R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] {σ : R ≃+* R} (Φ : M ≃ₛₗ[(σ : R →+* R)] M)
    {n : ℕ} [NeZero n] (b : Basis (Fin n) R M) {v : M} (hb : ∀ i, b i = Φ^[i.val] v) :
    b.repr (Φ^[n] v) 0 ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro h
  -- If the coefficient vanished, the image of every basis vector would have zero
  -- first coordinate, contradicting surjectivity of the semilinear automorphism.
  have hcoord (i : Fin (n + 1)) : b.repr (Φ (b i)) 0 = 0 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [hb, Fin.val_last, iterate_succ_apply'] using h
    · have hshift : Φ (b j.castSucc) = b j.succ := by
        simp only [hb, Fin.val_castSucc, Fin.val_succ, iterate_succ_apply']
      simp [hshift]
  obtain ⟨x, hx⟩ := Φ.surjective (b 0)
  have hsum : ∑ i, σ (b.repr x i) • Φ (b i) = b 0 := by
    simpa only [map_sum, map_smulₛₗ, RingHom.coe_coe] using
      (congrArg Φ (b.sum_repr x)).trans hx
  have hz := congrArg (b.coord 0) hsum
  simp [hcoord] at hz

end LinearEquiv

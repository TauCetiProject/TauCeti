/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.Jordan.PowerAssoc
public import TauCeti.Algebra.Polynomial.Smeval.Spectral
import Mathlib.Algebra.Module.Torsion.Field
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Polynomial.Roots

/-!
# Spectral resolution of one element

A complete system consists of nonzero pairwise orthogonal idempotents summing to the unit.
Unlike Mathlib's `CompleteOrthogonalIdempotents`, `TauCeti.Jordan.IsCompleteSystem` makes
sense without associative multiplication and excludes zero members. The index type may be
empty, as it must be in the zero algebra. In an associative semiring a complete system is a
complete orthogonal family of nonzero idempotents
(`TauCeti.Jordan.isCompleteSystem_iff_completeOrthogonalIdempotents`). Combinations of its
members multiply coordinatewise (`TauCeti.Jordan.IsCompleteSystem.sum_smul_mul_sum_smul`), so
their span is an image of the product ring. When scalar multiplication cancels nonzero
coefficients, for instance over a division ring, the members are linearly independent
(`TauCeti.Jordan.IsCompleteSystem.linearIndependent`), so the span is a copy of the product ring.

For bilinear multiplication, multiplying a linear combination by a member of the system on
either side extracts its corresponding term (`IsCompleteSystem.mul_sum_smul` and
`IsCompleteSystem.sum_smul_mul`). Over a commutative ring, each member is thus an eigenvector
of left multiplication by the combination (`IsCompleteSystem.hasEigenvector_mulLeft_sum_smul`).
In a commutative Jordan ring without `2`-torsion, the left multiplication operators of any two
combinations of one complete system commute (`IsCompleteSystem.commute_mulLeft_sum_smul` and
`IsCompleteSystem.mul_left_comm_sum_smul`).

A linear combination of a complete system admits a polynomial calculus. Recursive powers
act on the coefficients separately, so Lagrange interpolation acts coordinatewise
(`IsCompleteSystem.smeval_interpolate_sum_smul`) and recovers the idempotents when the
coefficients are distinct. In particular, both the set of coefficients
(`IsCompleteSystem.range_eq_of_sum_smul_eq_sum_smul`) and the result of applying a scalar function
to them (`IsCompleteSystem.sum_comp_smul_eq_of_sum_smul_eq_sum_smul`) depend only on the element,
even with repeated coefficients. This gives uniqueness without any Jordan identity.

In a finite-dimensional formally real Jordan algebra over a real closed field, the minimal
polynomial splits and is squarefree. Evaluating the Lagrange basis at the element constructs
its complete system (`spectralResolution`). In particular, if `0` and `1` are the only
idempotents, every element is a scalar multiple of `1`
(`TauCeti.Jordan.span_singleton_one_eq_top_of_forall_isIdempotentElem`). The interpolation
and uniqueness results (`TauCeti.Jordan.IsCompleteSystem.npowRec_sum_smul`,
`TauCeti.Jordan.IsCompleteSystem.smeval_sum_smul`,
`TauCeti.Jordan.IsCompleteSystem.smeval_lagrangeBasis_sum_smul`, `spectralResolution_unique`)
use `npowRec` in `Polynomial.smeval`, so they require no global power instance. The
construction (`TauCeti.Jordan.isCompleteSystem_smevalRingHom_lagrangeBasis`) and the eigenvalue
results below take any `NatPowAssoc` power instead.

For a split squarefree minimal polynomial, the named spectral idempotents of the element at its
eigenvalues form a complete system (`TauCeti.Jordan.isCompleteSystem_spectralIdempotent`).
Conversely, for any power-associative power, the minimal polynomial of `∑ i, c i • p i` is the
product of the `X - μ` over the distinct coefficients `μ`
(`TauCeti.Jordan.IsCompleteSystem.minpoly_sum_smul`), its eigenvalues are the coefficients, and
when they are distinct its spectral idempotents are the members of the system
(`TauCeti.Jordan.IsCompleteSystem.spectralIdempotent_sum_smul_of_injective`).

The polynomial recovery formula is the nonassociative counterpart of
`CompleteOrthogonalIdempotents.aeval_lagrangeBasis_sum_smul`.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Theorem III.1.1.
-/

public section

open Polynomial

namespace TauCeti.Jordan

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [NonAssocSemiring J]

/-- A complete system of nonzero orthogonal idempotents. Idempotence follows from the
other laws by multiplication with the sum of the family. -/
structure IsCompleteSystem (p : ι → J) : Prop where
  /-- Every member is nonzero. -/
  nonzero : ∀ i, p i ≠ 0
  /-- Products at distinct indices vanish. -/
  orthogonal : Pairwise fun i j ↦ p i * p j = 0
  /-- The family sums to the unit. -/
  sum_eq_one : ∑ i, p i = 1

namespace IsCompleteSystem

variable {p : ι → J}

/-- Each member of a complete system is idempotent. -/
theorem isIdempotentElem (hp : IsCompleteSystem p) (i : ι) : IsIdempotentElem (p i) := by
  have h := congrArg (p i * ·) hp.sum_eq_one
  rwa [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun _ _ hji ↦ hp.orthogonal hji.symm), mul_one] at h

/-- Reindexing along an equivalence preserves and reflects completeness. -/
@[simp]
theorem comp_equiv_iff (e : κ ≃ ι) : IsCompleteSystem (p ∘ e) ↔ IsCompleteSystem p := by
  have hn := e.forall_congr_right (q := fun i ↦ p i ≠ 0)
  have ho := e.bijective.pairwise_comp_iff (r := fun i j ↦ p i * p j = 0)
  constructor
  · exact fun hp ↦ ⟨hn.mp hp.nonzero, ho.mp hp.orthogonal,
      (Equiv.sum_comp e p).symm.trans hp.sum_eq_one⟩
  · exact fun hp ↦ ⟨hn.mpr hp.nonzero, ho.mpr hp.orthogonal,
      (Equiv.sum_comp e p).trans hp.sum_eq_one⟩

/-- The product of two members of a complete system is the member itself or `0`. -/
theorem mul_eq [DecidableEq ι] (hp : IsCompleteSystem p) (i j : ι) :
    p i * p j = if i = j then p i else 0 := by
  split_ifs with hij
  · rw [hij, (hp.isIdempotentElem j).eq]
  · exact hp.orthogonal hij

/-- Any partial sum of a complete system is idempotent. -/
theorem isIdempotentElem_sum (hp : IsCompleteSystem p) (S : Finset ι) :
    IsIdempotentElem (∑ i ∈ S, p i) := by
  classical
  rw [IsIdempotentElem, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [hp.mul_eq, hi]

section Multiplication

variable {R : Type*} [Semiring R] [Module R J] [SMulCommClass R J J]

/-- Multiplying a combination of a complete system by one of its members extracts the
corresponding coefficient. -/
theorem mul_sum_smul (hp : IsCompleteSystem p) (a : ι → R) (j : ι) :
    p j * ∑ i, a i • p i = a j • p j := by
  classical
  simp [Finset.mul_sum, mul_smul_comm, hp.mul_eq]

omit [SMulCommClass R J J] in
/-- Multiplying a combination of a complete system on the right by one of its members
extracts the corresponding term. -/
theorem sum_smul_mul [IsScalarTower R J J] (hp : IsCompleteSystem p) (a : ι → R) (j : ι) :
    (∑ i, a i • p i) * p j = a j • p j := by
  classical
  simp [Finset.sum_mul, smul_mul_assoc, hp.mul_eq]

/-- Combinations of the members of a complete system multiply coordinatewise: the map
`a ↦ ∑ i, a i • p i` is multiplicative, so their span is an image of the product ring `ι → R`. -/
theorem sum_smul_mul_sum_smul [IsScalarTower R J J] (hp : IsCompleteSystem p) (a b : ι → R) :
    (∑ i, a i • p i) * ∑ i, b i • p i = ∑ i, (a i * b i) • p i := by
  simp [Finset.sum_mul, smul_mul_assoc, hp.mul_sum_smul, mul_smul]

/-- For a complete system, the left multiplication operators sum to the identity. -/
theorem sum_mulLeft_eq_id (hp : IsCompleteSystem p) :
    ∑ i, LinearMap.mulLeft R (p i) = LinearMap.id := by
  ext x
  simp [← Finset.sum_mul, hp.sum_eq_one]

end Multiplication

/-- Each member of a complete system is an eigenvector of left multiplication by a linear
combination of the system, with its coefficient as eigenvalue. -/
theorem hasEigenvector_mulLeft_sum_smul {R J : Type*} [CommRing R] [NonAssocRing J]
    [Module R J] [SMulCommClass R J J] [IsScalarTower R J J] {p : ι → J}
    (hp : IsCompleteSystem p) (a : ι → R) (i : ι) :
    Module.End.HasEigenvector (LinearMap.mulLeft R (∑ j, a j • p j)) (a i) (p i) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply]
  exact ⟨hp.sum_smul_mul a i, hp.nonzero i⟩

/-- Left multiplication operators of two combinations of one complete system commute. -/
theorem commute_mulLeft_sum_smul {R A : Type*} [CommSemiring R] [NonAssocCommRing A]
    [Module R A] [SMulCommClass R A A] [IsCommJordan A] {p : ι → A} (hp : IsCompleteSystem p)
    (h2 : IsSMulRegular A (2 : ℕ)) (a b : ι → R) :
    Commute (LinearMap.mulLeft R (∑ i, a i • p i)) (LinearMap.mulLeft R (∑ j, b j • p j)) := by
  let : IsScalarTower R A A := IsScalarTower.of_commMagma R A
  have hL (x : A) : LinearMap.mulLeft R x = LinearMap.mul R A x :=
    LinearMap.ext fun y ↦ by simp
  simp only [hL, map_sum, map_smul]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  apply Commute.smul_left
  apply Commute.smul_right
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  · exact LinearMap.ext (mul_left_comm_of_mul_eq_self_or_zero h2 (hp.isIdempotentElem i).eq
      (Or.inr (hp.orthogonal hij)))

/-- The pointwise commutation law for linear combinations of a complete system. -/
theorem mul_left_comm_sum_smul {R A : Type*} [CommSemiring R] [NonAssocCommRing A]
    [Module R A] [SMulCommClass R A A] [IsCommJordan A] {p : ι → A} (hp : IsCompleteSystem p)
    (h2 : IsSMulRegular A (2 : ℕ)) (a b : ι → R) (w : A) :
    (∑ i, a i • p i) * ((∑ j, b j • p j) * w) =
      (∑ j, b j • p j) * ((∑ i, a i • p i) * w) := by
  simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply] using
    LinearMap.congr_fun (hp.commute_mulLeft_sum_smul h2 a b).eq w

/-- Over a ring without zero divisors acting torsion-freely, for instance a division ring, the
members of a complete system are linearly independent. -/
theorem linearIndependent {R : Type*} [Ring R] [IsCancelMulZero R] [Module R J]
    [Module.IsTorsionFree R J] [SMulCommClass R J J] (hp : IsCompleteSystem p) :
    LinearIndependent R p := by
  refine Fintype.linearIndependent_iffₛ.mpr fun a b h j ↦ ?_
  have h := (hp.mul_sum_smul a j).symm.trans <| (congrArg (p j * ·) h).trans (hp.mul_sum_smul b j)
  let := Module.addCommMonoidToAddCommGroup R (M := J)
  exact smul_left_injective R (hp.nonzero j) h

section Map

variable {J' F : Type*} [NonAssocSemiring J'] [FunLike F J J'] [NonUnitalRingHomClass F J J']
  (f : F) [DecidablePred fun i ↦ f (p i) ≠ 0]

/-- A unital multiplicative additive map sends a complete system to a complete system after
discarding the zero images. To transport a spectral resolution along a unital Jordan
homomorphism, apply `map_sum` and `map_smul` to the weighted sum, then use
`Finset.sum_subtype_eq_sum_of_mem` to discard the zero terms.
Restricting the coefficients along `Subtype.val` preserves their injectivity. -/
theorem map (hp : IsCompleteSystem p) (h1 : f 1 = 1) :
    IsCompleteSystem (fun i : {i // f (p i) ≠ 0} ↦ f (p i)) where
  nonzero i := i.property
  orthogonal i j h := by simp only [← map_mul, hp.orthogonal (Subtype.coe_ne_coe.mpr h), map_zero]
  sum_eq_one := by
    rw [Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun i _ ↦ Finset.mem_univ i)
      (fun i ↦ f (p i)) (by simp), ← map_sum, hp.sum_eq_one, h1]

end Map

/-- The product of two complete systems: the pairs `(p i, 0)` and `(0, q j)` form a complete system
of the product algebra. -/
protected theorem prod {J' : Type*} [NonAssocSemiring J'] {q : κ → J'} (hp : IsCompleteSystem p)
    (hq : IsCompleteSystem q) :
    IsCompleteSystem (Sum.elim (fun i ↦ (p i, (0 : J'))) fun j ↦ ((0 : J), q j)) where
  nonzero := by simp [Prod.ext_iff, hp.nonzero, hq.nonzero]
  orthogonal := by
    rintro (i | i) (j | j) h
    · simp [hp.orthogonal (ne_of_apply_ne _ h)]
    · simp
    · simp
    · simp [hq.orthogonal (ne_of_apply_ne _ h)]
  sum_eq_one := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, hp.sum_eq_one, hq.sum_eq_one]

section Evaluation

variable {R : Type*} [Semiring R] [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]

/-- Powers of a linear combination in a complete system are computed coefficientwise. -/
theorem npowRec_sum_smul (hp : IsCompleteSystem p) (a : ι → R) (n : ℕ) :
    npowRec n (∑ i, a i • p i) = ∑ i, a i ^ n • p i := by
  induction n with
  | zero => simp [npowRec, hp.sum_eq_one]
  | succ n ih => simp only [npowRec, ih, hp.sum_smul_mul_sum_smul, pow_succ]

/-- Evaluating a polynomial with the recursive powers amounts to evaluating it separately
on each coefficient. Repeated coefficients are allowed. -/
theorem smeval_sum_smul (hp : IsCompleteSystem p) (a : ι → R) (g : R[X]) :
    let _ : Pow J ℕ := ⟨fun x n ↦ npowRec n x⟩
    g.smeval (∑ i, a i • p i) = ∑ i, g.eval (a i) • p i := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh =>
    simp only [smeval_add, hg, hh, eval_add, add_smul, Finset.sum_add_distrib]
  | monomial n r =>
    simp only [smeval_monomial, eval_monomial, mul_smul, ← Finset.smul_sum]
    exact congrArg (r • ·) (hp.npowRec_sum_smul a n)

end Evaluation

/-- A spectral coefficient occurs exactly when its grouped idempotent is nonzero. -/
theorem sum_filter_ne_zero_iff {β : Type*} [DecidableEq β] (hp : IsCompleteSystem p)
    (a : ι → β) (t : β) : ∑ i with a i = t, p i ≠ 0 ↔ t ∈ Set.range a := by
  classical
  constructor
  · intro hn
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, rfl⟩ hz
    apply hp.nonzero i
    simpa [Finset.mul_sum, hp.mul_eq] using congrArg (p i * ·) hz

variable {K : Type*} [Field K] [Module K J] [SMulCommClass K J J] [IsScalarTower K J J]
  {a : ι → K} {b : κ → K} {q : κ → J}

/-- The Lagrange polynomial at a scalar recovers the sum of all members with that
coefficient. The interpolation set may contain extra nodes. -/
theorem smeval_lagrangeBasis_sum_smul [DecidableEq K] (hp : IsCompleteSystem p)
    {s : Finset K} (hs : ∀ i, a i ∈ s) (t : K) :
    let _ : Pow J ℕ := ⟨fun x n ↦ npowRec n x⟩
    (Lagrange.basis s id t).smeval (∑ i, a i • p i) = ∑ i with a i = t, p i := by
  simp only [hp.smeval_sum_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Lagrange.eval_basis_id_of_mem (hs i), ite_smul, one_smul, zero_smul]

/-- Interpolation on any set containing the coefficients acts coordinatewise. -/
theorem smeval_interpolate_sum_smul [DecidableEq K] (hp : IsCompleteSystem p)
    {s : Finset K} (ha : ∀ i, a i ∈ s) (f : K → K) :
    let _ : Pow J ℕ := ⟨fun x n ↦ npowRec n x⟩
    (Lagrange.interpolate s id f).smeval (∑ i, a i • p i) = ∑ i, f (a i) • p i := by
  intro _
  rw [hp.smeval_sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (· • p i) (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (ha i))

/-- Grouping by equal coefficients gives the same idempotents in any two decompositions
of the same element. -/
theorem sum_filter_eq_of_sum_smul_eq_sum_smul [DecidableEq K] (hp : IsCompleteSystem p)
    (hq : IsCompleteSystem q) (h : ∑ i, a i • p i = ∑ j, b j • q j) (t : K) :
    ∑ i with a i = t, p i = ∑ j with b j = t, q j := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  have ha : ∀ i, a i ∈ s := fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem a (by simp))
  have hb : ∀ j, b j ∈ s := fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem b (by simp))
  rw [← hp.smeval_lagrangeBasis_sum_smul ha t, ← hq.smeval_lagrangeBasis_sum_smul hb t, h]

/-- The range of coefficients is intrinsic, including for repeated coefficients. -/
theorem range_eq_of_sum_smul_eq_sum_smul (hp : IsCompleteSystem p) (hq : IsCompleteSystem q)
    (h : ∑ i, a i • p i = ∑ j, b j • q j) : Set.range a = Set.range b := by
  classical
  ext t
  rw [← hp.sum_filter_ne_zero_iff, ← hq.sum_filter_ne_zero_iff,
    hp.sum_filter_eq_of_sum_smul_eq_sum_smul hq h]

/-- A scalar function has the same value on any two representations of the same element. -/
theorem sum_comp_smul_eq_of_sum_smul_eq_sum_smul (hp : IsCompleteSystem p)
    (hq : IsCompleteSystem q) (h : ∑ i, a i • p i = ∑ j, b j • q j) (f : K → K) :
    ∑ i, f (a i) • p i = ∑ j, f (b j) • q j := by
  classical
  have hab := hp.range_eq_of_sum_smul_eq_sum_smul hq h
  have ha (i) : a i ∈ Finset.univ.image a := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hb (j) : b j ∈ Finset.univ.image a := by
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range, hab] using
      Set.mem_range_self (f := b) j
  rw [← hp.smeval_interpolate_sum_smul ha, ← hq.smeval_interpolate_sum_smul hb, h]

/-- When the first decomposition has distinct coefficients, each of its idempotents
is the sum of the idempotents with the same coefficient in the second decomposition. -/
theorem eq_sum_filter_of_sum_smul_eq_sum_smul [DecidableEq K] (hp : IsCompleteSystem p)
    (hq : IsCompleteSystem q) (ha : Function.Injective a)
    (h : ∑ i, a i • p i = ∑ j, b j • q j) (i : ι) :
    p i = ∑ j with b j = a i, q j := by
  rw [← hp.sum_filter_eq_of_sum_smul_eq_sum_smul hq h, sum_filter_eq_apply_of_injective ha]

/-- Each spectral idempotent belongs to the span of the powers of the element. -/
theorem mem_span_range_npowRec (hp : IsCompleteSystem p) (ha : Function.Injective a) (i : ι) :
    p i ∈ Submodule.span K (Set.range fun n ↦ npowRec n (∑ j, a j • p j)) := by
  classical
  have hs : ∀ j, a j ∈ Finset.univ.image a := fun j ↦ Finset.mem_image_of_mem a (Finset.mem_univ j)
  have h := hp.smeval_lagrangeBasis_sum_smul hs (a i)
  rw [sum_filter_eq_apply_of_injective ha] at h
  rw [← h, smeval_eq_sum]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private theorem exists_matching_index (hp : IsCompleteSystem p) (hq : IsCompleteSystem q)
    (ha : Function.Injective a) (h : ∑ i, a i • p i = ∑ j, b j • q j) (i : ι) :
    ∃ j, a i = b j := by
  classical
  have hn := hp.nonzero i
  rw [hp.eq_sum_filter_of_sum_smul_eq_sum_smul hq ha h i] at hn
  obtain ⟨j, hj, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨j, (Finset.mem_filter.mp hj).2.symm⟩

end IsCompleteSystem

/-- In an associative semiring a complete system is a complete orthogonal family of nonzero
idempotents in the sense of Mathlib's `CompleteOrthogonalIdempotents`. -/
theorem isCompleteSystem_iff_completeOrthogonalIdempotents {S : Type*} [Semiring S] {e : ι → S} :
    IsCompleteSystem e ↔ CompleteOrthogonalIdempotents e ∧ ∀ i, e i ≠ 0 :=
  ⟨fun h ↦ ⟨⟨⟨h.isIdempotentElem, h.orthogonal⟩, h.sum_eq_one⟩, h.nonzero⟩,
    fun h ↦ ⟨h.2, h.1.ortho, h.1.complete⟩⟩

/-- **Uniqueness of the spectral resolution.** Two complete systems with distinct
coefficients representing the same element coincide up to reindexing. -/
theorem spectralResolution_unique {K : Type*} [Field K] [Module K J] [SMulCommClass K J J]
    [IsScalarTower K J J] {p : ι → J} {q : κ → J} {a : ι → K} {b : κ → K}
    (hp : IsCompleteSystem p) (hq : IsCompleteSystem q)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : ∑ i, a i • p i = ∑ j, b j • q j) :
    ∃ σ : ι ≃ κ, ∀ i, a i = b (σ i) ∧ p i = q (σ i) := by
  classical
  choose σ hσ using hp.exists_matching_index hq ha h
  have hinj : Function.Injective σ := fun i j hij ↦ ha (by rw [hσ i, hσ j, hij])
  have hsurj : Function.Surjective σ := by
    intro j
    obtain ⟨i, hi⟩ := hq.exists_matching_index hp hb h.symm j
    exact ⟨i, hb ((hσ i).symm.trans hi.symm)⟩
  have hbij : Function.Bijective σ := ⟨hinj, hsurj⟩
  refine ⟨Equiv.ofBijective σ hbij, fun i ↦ ⟨hσ i, ?_⟩⟩
  refine (hp.eq_sum_filter_of_sum_smul_eq_sum_smul hq ha h i).trans ?_
  rw [hσ i, Equiv.ofBijective_apply, sum_filter_eq_apply_of_injective hb]

section Interpolation

open TauCeti.NatPowAssoc

variable {K : Type*} [Field K] [DecidableEq K] [Module K J] [SMulCommClass K J J]
  [IsScalarTower K J J] [Pow J ℕ] [NatPowAssoc J] (x : J)
  (hs : (NatPowAssoc.minpoly K x).Splits) (hq : Squarefree (NatPowAssoc.minpoly K x))

include hs hq

/-- The spectral idempotents obtained from the Lagrange basis at the roots of a split
squarefree minimal polynomial form a complete system. -/
theorem isCompleteSystem_smevalRingHom_lagrangeBasis :
    IsCompleteSystem (fun t : (NatPowAssoc.minpoly K x).roots.toFinset ↦
      smevalRingHom K x (Lagrange.basis (NatPowAssoc.minpoly K x).roots.toFinset id t.val)) where
  nonzero i hi := by
    have h := (smevalRingHom_eq_iff x hs hq).mp (hi.trans (map_zero _).symm)
      i.val (Multiset.mem_toFinset.mp i.property)
    exact one_ne_zero ((Lagrange.eval_basis_self (v := id) (Set.injOn_id _) i.property).symm.trans
      (h.trans eval_zero))
  orthogonal i j hij := by
    dsimp only
    rw [← map_mul, ← map_zero (smevalRingHom K x)]
    apply (smevalRingHom_eq_iff x hs hq).mpr
    intro t ht
    have ht' := Multiset.mem_toFinset.mpr ht
    rw [eval_mul, eval_zero]
    rcases eq_or_ne i.val t with rfl | h
    · exact mul_eq_zero_of_right _ (Lagrange.eval_basis_of_ne (v := id)
        (Subtype.coe_ne_coe.mpr hij.symm) ht')
    · exact mul_eq_zero_of_left (Lagrange.eval_basis_of_ne (v := id) h ht') _
  sum_eq_one := by
    have h := smevalRingHom_eq_sum_lagrangeBasis x hs hq 1
    rw [← Finset.sum_coe_sort] at h
    simpa using h.symm

end Interpolation

section Eigenvalues

open TauCeti.NatPowAssoc

/-- When the minimal polynomial of `x` splits and is squarefree, the spectral idempotents of `x`
at its eigenvalues form a complete system. -/
theorem isCompleteSystem_spectralIdempotent {K : Type*} [Field K] [DecidableEq K] [Module K J]
    [SMulCommClass K J J] [IsScalarTower K J J] [Pow J ℕ] [NatPowAssoc J] {x : J}
    (hs : (NatPowAssoc.minpoly K x).Splits) (hq : Squarefree (NatPowAssoc.minpoly K x)) :
    IsCompleteSystem fun μ : eigenvalues K x ↦ spectralIdempotent K x μ := by
  simp only [spectralIdempotent_def]
  rw [eigenvalues_def]
  exact isCompleteSystem_smevalRingHom_lagrangeBasis x hs hq

namespace IsCompleteSystem

variable [Pow J ℕ] [NatPowAssoc J] {p : ι → J}

section Semiring

variable {R : Type*} [Semiring R] [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]

/-- The powers of a combination of a complete system are computed coordinatewise. This is
`TauCeti.Jordan.IsCompleteSystem.npowRec_sum_smul` for any power-associative power. -/
theorem pow_sum_smul (hp : IsCompleteSystem p) (a : ι → R) (n : ℕ) :
    (∑ i, a i • p i) ^ n = ∑ i, a i ^ n • p i := by
  induction n with
  | zero => simp [hp.sum_eq_one]
  | succ n ih => simp only [npow_add, ih, npow_one, hp.sum_smul_mul_sum_smul, pow_succ]

/-- A polynomial is evaluated at a combination of a complete system coordinatewise. -/
theorem smevalRingHom_sum_smul (hp : IsCompleteSystem p) (a : ι → R) (g : R[X]) :
    smevalRingHom R (∑ i, a i • p i) g = ∑ i, g.eval (a i) • p i := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, add_smul, Finset.sum_add_distrib]
  | monomial n r => simp [hp.pow_sum_smul, Finset.smul_sum, smul_smul]

end Semiring

variable {e : ι → J}

/-- A polynomial vanishes at a combination of a complete system exactly when it vanishes at every
coefficient. -/
theorem smevalRingHom_sum_smul_eq_zero_iff {R : Type*} [Ring R] [IsCancelMulZero R] [Module R J]
    [Module.IsTorsionFree R J] [SMulCommClass R J J] [IsScalarTower R J J]
    (he : IsCompleteSystem e) (c : ι → R) {f : R[X]} :
    smevalRingHom R (∑ i, c i • e i) f = 0 ↔ ∀ i, f.eval (c i) = 0 := by
  rw [he.smevalRingHom_sum_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact Fintype.linearIndependent_iffₛ.mp he.linearIndependent _ 0 (by simpa using h)

variable {K : Type*} [Field K] [DecidableEq K] [Module K J] [SMulCommClass K J J]
  [IsScalarTower K J J]

/-- The minimal polynomial of a combination of a complete system is the product of the
`X - μ` over the distinct coefficients `μ`. -/
theorem minpoly_sum_smul (he : IsCompleteSystem e) (c : ι → K) :
    NatPowAssoc.minpoly K (∑ i, c i • e i) = ∏ μ ∈ Finset.univ.image c, (X - C μ) := by
  refine (eq_minpoly_of_monic _ (monic_prod_of_monic _ _ fun μ _ ↦ monic_X_sub_C μ) ?_).symm
  ext f
  rw [mem_annIdeal, he.smevalRingHom_sum_smul_eq_zero_iff, Ideal.mem_span_singleton,
    Finset.prod_X_sub_C_dvd_iff, Finset.forall_mem_image]
  simp [IsRoot.def]

/-- The eigenvalues of a combination of a complete system are its coefficients. -/
theorem eigenvalues_sum_smul (he : IsCompleteSystem e) (c : ι → K) :
    eigenvalues K (∑ i, c i • e i) = Finset.univ.image c := by
  rw [eigenvalues_def, he.minpoly_sum_smul, roots_prod_X_sub_C, Finset.val_toFinset]

/-- The spectral idempotent of a combination of a complete system at one of its coefficients is
the sum of the members carrying that coefficient. -/
theorem spectralIdempotent_sum_smul (he : IsCompleteSystem e) (c : ι → K) (i : ι) :
    spectralIdempotent K (∑ j, c j • e j) (c i) = ∑ j with c j = c i, e j := by
  rw [spectralIdempotent_def, he.smevalRingHom_sum_smul, he.eigenvalues_sum_smul,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lagrange.eval_basis_id_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ j)), ite_smul,
    one_smul, zero_smul]

/-- When the coefficients are distinct, the spectral idempotents of a combination of a complete
system are its members. -/
theorem spectralIdempotent_sum_smul_of_injective (he : IsCompleteSystem e) {c : ι → K}
    (hc : Function.Injective c) (i : ι) : spectralIdempotent K (∑ j, c j • e j) (c i) = e i := by
  rw [he.spectralIdempotent_sum_smul, sum_filter_eq_apply_of_injective hc]

end IsCompleteSystem

end Eigenvalues

/-- **Spectral theorem for one element.** In a finite-dimensional formally real Jordan
algebra over a real closed field, every element is a linear combination of a complete
system with distinct coefficients. The zero algebra has the empty resolution. -/
theorem spectralResolution (K : Type*) [Field K] [IsRealClosed K] {A : Type*}
    [NonAssocCommRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [IsCommJordan A] [Module.Finite K A] [IsFormallyReal A] (x : A) :
    ∃ (n : ℕ) (p : Fin n → A) (a : Fin n → K),
      IsCompleteSystem p ∧ Function.Injective a ∧ x = ∑ i, a i • p i := by
  classical
  let : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
  have : NatPowAssoc A := natPowAssoc (nsmul_right_injective two_ne_zero)
  have hs := NatPowAssoc.splits_minpoly K x
  have hq := NatPowAssoc.squarefree_minpoly x (NatPowAssoc.monic_minpoly (K := K) x).ne_zero
  let s := (NatPowAssoc.minpoly K x).roots.toFinset
  let e := (Fintype.equivFin s).symm
  have hp := isCompleteSystem_smevalRingHom_lagrangeBasis x hs hq
  refine ⟨_, _, fun i ↦ (e i).val, (IsCompleteSystem.comp_equiv_iff e).mpr hp,
    Subtype.val_injective.comp e.injective, ?_⟩
  have h := NatPowAssoc.smevalRingHom_eq_sum_lagrangeBasis x hs hq X
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e] at h
  simpa only [NatPowAssoc.smevalRingHom_X, eval_X, Function.comp_apply] using h

/-- In a finite-dimensional formally real Jordan algebra over a real closed field whose only
idempotents are `0` and `1`, every element is a scalar multiple of `1`. -/
theorem span_singleton_one_eq_top_of_forall_isIdempotentElem (K : Type*) [Field K]
    [IsRealClosed K] {A : Type*} [NonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    [IsCommJordan A] [Module.Finite K A] [IsFormallyReal A]
    (h : ∀ p : A, IsIdempotentElem p → p = 0 ∨ p = 1) : K ∙ (1 : A) = ⊤ := by
  have := IsScalarTower.of_commMagma K A
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨n, p, a, hp, -, rfl⟩ := spectralResolution K x
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [(h _ (hp.isIdempotentElem i)).resolve_left (hp.nonzero i)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)

end TauCeti.Jordan

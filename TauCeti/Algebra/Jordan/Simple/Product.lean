/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Algebra.Jordan.Simple.Basic
import TauCeti.Algebra.Jordan.Simple.Decomposition

/-!
# Products of simple Jordan algebras

A finite-dimensional formally real Jordan algebra over a real closed field is isomorphic to the
product of its minimal nonzero ideals, which are simple algebras
(`TauCeti.Jordan.exists_linearEquiv_pi_isSimpleJordan`). This file proves that such a
decomposition is unique.

If only zero annihilates every member of a family of minimal nonzero ideals, there are no other
minimal nonzero ideals (`TauCeti.Jordan.minimalNonzeroIdeals_eq_range`). So the minimal nonzero
ideals of a product of simple algebras are its factors. An isomorphism of an algebra with such a
product matches the factors with the minimal nonzero ideals of the algebra
(`TauCeti.Jordan.exists_equiv_minimalNonzeroIdeals`), and an isomorphism between two such products
is a permutation of the factors followed by isomorphisms of the factors
(`TauCeti.Jordan.exists_equiv_of_linearEquiv_pi`). The products may be infinite.

The factors have to satisfy one condition: an element is determined by its products with all others.
It holds for unital algebras and for rings in which only zero has square zero. Without it the
decomposition is not unique: over a field, any two different lines of a plane with zero
multiplication are simple ideals and the plane is their product.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition III.4.4.
-/

public section

open TauCeti.Jordan

namespace Submodule

variable {R J J' : Type*} [Semiring R] [NonUnitalNonAssocCommSemiring J] [Module R J]
  [NonUnitalNonAssocCommSemiring J'] [Module R J']

/-- The inverse of a multiplicative linear equivalence is multiplicative. -/
private theorem symm_apply_mul (e : J ≃ₗ[R] J') (he : ∀ x y, e (x * y) = e x * e y) (x y : J') :
    e.symm (x * y) = e.symm x * e.symm y := by
  rw [e.symm_apply_eq, he, e.apply_symm_apply, e.apply_symm_apply]

/-- The preimage of a Jordan ideal under a multiplicative linear map is a Jordan ideal. -/
theorem IsJordanIdeal.comap {I : Submodule R J'} (hI : I.IsJordanIdeal) (f : J →ₗ[R] J')
    (hf : ∀ x y, f (x * y) = f x * f y) : (I.comap f).IsJordanIdeal where
  mul_mem_left x y hy := by
    rw [mem_comap] at hy ⊢
    exact hf x y ▸ hI.mul_mem_left (f x) hy

/-- An isomorphism carries minimal nonzero ideals to minimal nonzero ideals. -/
theorem IsMinimalNonzeroIdeal.comap_equiv {I : Submodule R J'} (hI : I.IsMinimalNonzeroIdeal)
    (e : J ≃ₗ[R] J') (he : ∀ x y, e (x * y) = e x * e y) :
    (I.comap e.toLinearMap).IsMinimalNonzeroIdeal where
  isJordanIdeal := hI.isJordanIdeal.comap _ he
  ne_bot h := by
    refine hI.ne_bot (map_injective_of_injective (f := e.symm.toLinearMap) e.symm.injective ?_)
    rw [← comap_equiv_eq_map_symm, h, Submodule.map_bot]
  eq_bot_or_eq {L} hL hLI := by
    have hL' := hL.comap e.symm.toLinearMap (symm_apply_mul e he)
    have hLL : (L.comap e.symm.toLinearMap).comap e.toLinearMap = L := by ext; simp
    rw [← hLL]
    refine (hI.eq_bot_or_eq hL' fun x hx ↦ ?_).imp (fun h ↦ ?_) fun h ↦ by rw [h]
    · simpa using hLI hx
    · rw [h, comap_equiv_eq_map_symm, Submodule.map_bot]

end Submodule

namespace TauCeti.Jordan

section Uniqueness

variable {R J : Type*} [Semiring R] [NonUnitalNonAssocCommSemiring J] [Module R J] {ι κ : Type*}

/-- Simplicity is invariant under isomorphisms. -/
theorem IsSimpleJordan.of_linearEquiv {J' : Type*} [NonUnitalNonAssocCommSemiring J'] [Module R J']
    (hs : IsSimpleJordan R J) (e : J ≃ₗ[R] J') (he : ∀ x y, e (x * y) = e x * e y) :
    IsSimpleJordan R J' := by
  rw [isSimpleJordan_iff_isMinimalNonzeroIdeal_top] at hs ⊢
  exact hs.comap_equiv e.symm (Submodule.symm_apply_mul e he)

/-- If only zero annihilates every member of a family of minimal nonzero ideals, the family contains
every minimal nonzero ideal. -/
theorem minimalNonzeroIdeals_eq_range {I : ι → Submodule R J}
    (hI : ∀ i, (I i).IsMinimalNonzeroIdeal)
    (hann : ∀ x : J, (∀ i, ∀ y ∈ I i, x * y = 0) → x = 0) :
    minimalNonzeroIdeals R J = Set.range I := by
  refine Set.Subset.antisymm (fun L hL ↦ ?_)
    (Set.range_subset_iff.2 fun i ↦ mem_minimalNonzeroIdeals.2 (hI i))
  rw [mem_minimalNonzeroIdeals] at hL
  by_contra hne
  -- An ideal that is not in the family annihilates every member of it.
  refine hL.ne_bot ((Submodule.eq_bot_iff _).2 fun x hx ↦ hann x fun i y hy ↦ ?_)
  exact hL.isJordanIdeal.mul_eq_zero_of_disjoint (hI i).isJordanIdeal
    (hL.disjoint_of_ne (hI i) fun h ↦ hne ⟨i, h.symm⟩) hx hy

variable {A : ι → Type*} [∀ i, NonUnitalNonAssocCommSemiring (A i)]
  [∀ i, Module R (A i)]

/-- An element of a product lies in a factor exactly when it is supported there. -/
private theorem mem_range_single [DecidableEq ι] {i : ι} {x : ∀ i, A i} :
    x ∈ LinearMap.range (LinearMap.single R A i) ↔ Pi.single i (x i) = x :=
  ⟨by rintro ⟨y, rfl⟩; simp, fun h ↦ ⟨x i, h⟩⟩

/-- A simple factor of a product is a minimal nonzero ideal. -/
theorem IsSimpleJordan.isMinimalNonzeroIdeal_range_single [DecidableEq ι] {i : ι}
    (hA : IsSimpleJordan R (A i)) :
    (LinearMap.range (LinearMap.single R A i)).IsMinimalNonzeroIdeal where
  isJordanIdeal := by
    refine ⟨?_⟩
    rintro x _ ⟨y, rfl⟩
    exact ⟨x i * y, Pi.single_mul_right y⟩
  ne_bot := by
    have := hA.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : A i)
    exact (Submodule.ne_bot_iff _).2 ⟨_, ⟨x, rfl⟩, by simpa using hx⟩
  eq_bot_or_eq {L} hL hLi := by
    have h := hA.eq_bot_or_eq_top (hL.comap (LinearMap.single R A i) (Pi.single_mul i))
    rw [← Submodule.map_comap_eq_of_le hLi]
    refine h.imp (fun h ↦ ?_) fun h ↦ ?_
    · rw [h, Submodule.map_bot]
    · rw [h, Submodule.map_top]

variable (hA : ∀ i, IsSimpleJordan R (A i)) (hA' : ∀ i (x x' : A i), (∀ y, x * y = x' * y) → x = x')

include hA hA'

/-- The minimal nonzero ideals of a product of simple algebras are its factors. -/
theorem minimalNonzeroIdeals_pi [DecidableEq ι] : minimalNonzeroIdeals R (∀ i, A i) =
    Set.range fun i ↦ LinearMap.range (LinearMap.single R A i) :=
  minimalNonzeroIdeals_eq_range (fun i ↦ (hA i).isMinimalNonzeroIdeal_range_single)
    fun x hx ↦ funext fun i ↦ hA' i _ _ fun y ↦ by simpa using congrFun (hx i _ ⟨y, rfl⟩) i

/-- An isomorphism of an algebra with a product of simple algebras matches the factors with
the minimal nonzero ideals of the algebra. -/
theorem exists_equiv_minimalNonzeroIdeals [DecidableEq ι] (e : J ≃ₗ[R] ∀ i, A i)
    (he : ∀ x y, e (x * y) = e x * e y) :
    ∃ σ : ι ≃ minimalNonzeroIdeals R J, ∀ i,
      (σ i : Submodule R J) = (LinearMap.range (LinearMap.single R A i)).comap e.toLinearMap := by
  let I (i : ι) : Submodule R J := (LinearMap.range (LinearMap.single R A i)).comap e.toLinearMap
  have hI (i : ι) : (I i).IsMinimalNonzeroIdeal :=
    (hA i).isMinimalNonzeroIdeal_range_single.comap_equiv e he
  have hinj : Function.Injective I := fun i j hij ↦ by
    by_contra hne
    have := (hA i).nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : A i)
    have h : e.symm (Pi.single i x) ∈ I j := hij ▸ ⟨x, by simp⟩
    obtain ⟨y, hy⟩ := h
    refine hx ?_
    simpa [Pi.single_eq_of_ne hne] using (congrFun hy i).symm
  have hsurj (L : minimalNonzeroIdeals R J) : ∃ i, I i = L := by
    have hL := (mem_minimalNonzeroIdeals.1 L.property).comap_equiv e.symm
      (Submodule.symm_apply_mul e he)
    rw [← mem_minimalNonzeroIdeals, minimalNonzeroIdeals_pi hA hA'] at hL
    obtain ⟨i, hi⟩ := hL
    refine ⟨i, ?_⟩
    ext x
    simp only [I, hi]
    simp
  exact ⟨.ofBijective (fun i ↦ ⟨I i, mem_minimalNonzeroIdeals.2 (hI i)⟩)
    ⟨fun i j h ↦ hinj congr(($h).val), fun L ↦ (hsurj L).imp fun i h ↦ Subtype.ext h⟩,
    fun i ↦ rfl⟩

/-- An isomorphism between two products of simple algebras is a permutation of the factors followed
by isomorphisms of the factors. -/
theorem exists_equiv_of_linearEquiv_pi {B : κ → Type*} [∀ j, NonUnitalNonAssocCommSemiring (B j)]
    [∀ j, Module R (B j)] (hB : ∀ j, IsSimpleJordan R (B j))
    (hB' : ∀ j (x x' : B j), (∀ y, x * y = x' * y) → x = x')
    (e : (∀ i, A i) ≃ₗ[R] ∀ j, B j) (he : ∀ x y, e (x * y) = e x * e y) :
    ∃ (σ : ι ≃ κ) (f : ∀ i, A i ≃ₗ[R] B (σ i)),
      (∀ i x y, f i (x * y) = f i x * f i y) ∧ ∀ x i, e x (σ i) = f i (x i) := by
  classical
  -- Both families of factors are matched with the minimal nonzero ideals of the first product.
  obtain ⟨ρ, hρ⟩ := exists_equiv_minimalNonzeroIdeals hA hA' (.refl R _) fun _ _ ↦ rfl
  obtain ⟨τ, hτ⟩ := exists_equiv_minimalNonzeroIdeals hB hB' e he
  let σ : ι ≃ κ := ρ.trans τ.symm
  have hmem (i : ι) (x : ∀ i, A i) : Pi.single i (x i) = x ↔
      Pi.single (σ i) (e x (σ i)) = e x := by
    have h : (ρ i : Submodule R (∀ i, A i)) = τ (σ i) := by simp [σ]
    rw [hρ, hτ] at h
    rw [← mem_range_single (R := R), ← mem_range_single (R := R)]
    exact SetLike.ext_iff.1 h x
  have h₁ (i : ι) (x : A i) :
      Pi.single (σ i) (e (Pi.single i x) (σ i)) = e (Pi.single i x) :=
    (hmem i _).1 (by simp)
  have h₂ (i : ι) (y : B (σ i)) :
      Pi.single i (e.symm (Pi.single (σ i) y) i) = e.symm (Pi.single (σ i) y) :=
    (hmem i _).2 (by simp)
  let f (i : ι) : A i ≃ₗ[R] B (σ i) := .ofLinearMap
    (LinearMap.proj (σ i) ∘ₗ e.toLinearMap ∘ₗ LinearMap.single R A i)
    (LinearMap.proj i ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single R B (σ i))
    (LinearMap.ext fun y ↦ by simp [h₂]) (LinearMap.ext fun x ↦ by simp [h₁])
  have hf (i : ι) (x : A i) : f i x = e (Pi.single i x) (σ i) := rfl
  have hmul (i : ι) (x y : A i) : f i (x * y) = f i x * f i y := by
    rw [hf, hf, hf, Pi.single_mul, he, Pi.mul_apply]
  -- Compare the products of both sides with the elements of the factor.
  refine ⟨σ, f, hmul, fun x i ↦ hB' _ _ _ fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (f i).surjective z
  rw [← hmul, hf, hf, ← Pi.mul_apply, ← he, Pi.single_mul_right]

end Uniqueness

section Existence

/-- If finitely many ideals are pairwise disjoint and span an algebra in which only zero has square
zero, the algebra is isomorphic to their product, and every element is the sum of its components. -/
theorem exists_linearEquiv_pi_of_iSup_eq_top {R J ι : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing J] [Module R J] [Fintype ι] {A : ι → NonUnitalSubalgebra R J}
    (hsq : ∀ {x : J}, x * x = 0 → x = 0) (hA : ∀ i, (A i).toSubmodule.IsJordanIdeal)
    (hd : Pairwise fun i j ↦ Disjoint (A i).toSubmodule (A j).toSubmodule)
    (htop : ⨆ i, (A i).toSubmodule = ⊤) :
    ∃ e : J ≃ₗ[R] ∀ i, A i, (∀ x y, e (x * y) = e x * e y) ∧ ∀ x, ∑ i, (e x i : J) = x := by
  classical
  let S : (∀ i, A i) →ₗ[R] J :=
    ∑ i, (NonUnitalSubalgebraClass.subtype (A i)).toLinearMap ∘ₗ LinearMap.proj i
  have hS (x : ∀ i, A i) : S x = ∑ i, (x i : J) := by simp [S]
  -- The sum of the components is multiplicative, because different ideals annihilate each other.
  have hmul (x : ∀ i, A i) (i) (y : A i) : (y : J) * S x = y * x i := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_eq_single i (fun j _ hj ↦ (hA i).mul_eq_zero_of_disjoint (hA j) (hd hj.symm)
      y.property (x j).property) (by simp)
  have hSmul (x y : ∀ i, A i) : S (x * y) = S x * S y := by
    rw [hS, hS x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (hmul y i (x i)).symm
  have hinj : Function.Injective S := (injective_iff_map_eq_zero S).2 fun x hx ↦ funext fun i ↦ by
    have h := hmul x i (x i)
    rw [hx, mul_zero] at h
    exact Subtype.ext (hsq h.symm)
  have hsurj : Function.Surjective S := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← htop]
    refine iSup_le fun i x hx ↦ ⟨Pi.single i ⟨x, hx⟩, ?_⟩
    rw [hS, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  let e : (∀ i, A i) ≃ₗ[R] J := .ofBijective S ⟨hinj, hsurj⟩
  have he (x : J) : S (e.symm x) = x := e.apply_symm_apply x
  refine ⟨e.symm, fun x y ↦ ?_, fun x ↦ (hS _).symm.trans (he x)⟩
  exact hinj (by rw [hSmul, he, he, he])

/-- A finite-dimensional formally real Jordan algebra over a real closed field is isomorphic to a
finite product of simple algebras, which are ideals of it. Every element is the sum of its
components. -/
theorem exists_linearEquiv_pi_isSimpleJordan (K : Type*) [Field K] [IsRealClosed K] (J : Type*)
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    [Module.Finite K J] [IsFormallyReal J] :
    ∃ (n : ℕ) (A : Fin n → NonUnitalSubalgebra K J) (e : J ≃ₗ[K] ∀ i, A i),
      (∀ i, (A i).toSubmodule.IsJordanIdeal ∧ IsSimpleJordan K (A i)) ∧
      (∀ x y, e (x * y) = e x * e y) ∧ ∀ x, ∑ i, (e x i : J) = x := by
  classical
  obtain ⟨hfin, hint⟩ := simpleDecomposition K (J := J)
  have := hfin.to_subtype
  let ν := (Finite.equivFin (minimalNonzeroIdeals K J)).symm
  have hν (i) : (ν i : Submodule K J).IsMinimalNonzeroIdeal :=
    mem_minimalNonzeroIdeals.1 (ν i).property
  obtain ⟨A, hA⟩ : ∃ A : Fin _ → NonUnitalSubalgebra K J, ∀ i, (A i).toSubmodule = ν i :=
    ⟨fun i ↦ (ν i : Submodule K J).toNonUnitalSubalgebra
      fun _ _ _ hy ↦ (hν i).isJordanIdeal.mul_mem_left _ hy, fun i ↦ rfl⟩
  have hI (i) : (A i).toSubmodule.IsMinimalNonzeroIdeal := hA i ▸ hν i
  have htop : ⨆ i, (A i).toSubmodule = ⊤ := by
    simp only [hA]
    exact (ν.iSup_comp (g := fun I : minimalNonzeroIdeals K J ↦ (I : Submodule K J))).trans
      hint.submodule_iSup_eq_top
  obtain ⟨e, he⟩ := exists_linearEquiv_pi_of_iSup_eq_top (A := A)
    IsFormallyReal.eq_zero_of_mul_self_eq_zero (fun i ↦ (hI i).isJordanIdeal)
    (fun i j hij ↦ (hI i).disjoint_of_ne (hI j) fun h ↦
      hij (ν.injective (Subtype.ext (by rw [← hA, h, hA])))) htop
  exact ⟨_, A, e, fun i ↦ ⟨(hI i).isJordanIdeal,
    (NonUnitalSubalgebra.isSimpleJordan_iff_isMinimalNonzeroIdeal (hI i).isJordanIdeal).2 (hI i)⟩,
    he⟩

end Existence

end TauCeti.Jordan

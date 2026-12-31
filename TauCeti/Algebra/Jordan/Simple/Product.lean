/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Algebra.Jordan.Simple.Basic
import TauCeti.Algebra.Jordan.Simple.Decomposition
import TauCeti.LinearAlgebra.LinearEquiv.Range

/-!
# Products of simple Jordan algebras

A finite-dimensional formally real Jordan algebra over a real closed field is isomorphic to the
product of its minimal nonzero ideals, which are simple algebras
(`TauCeti.Jordan.exists_linearEquiv_pi_isSimpleJordan`). This file proves that such a
decomposition is unique.

By `TauCeti.Jordan.minimalNonzeroIdeals_eq_range`, the minimal nonzero ideals of a product of
simple algebras in which only zero annihilates every element are its factors
(`TauCeti.Jordan.minimalNonzeroIdeals_pi`). An isomorphism of an algebra with such a product
matches the factors with the minimal nonzero ideals of the algebra
(`TauCeti.Jordan.exists_equiv_minimalNonzeroIdeals`), and an isomorphism between two products of
simple algebras, with this condition on one side, is a permutation of the factors followed by
isomorphisms of the factors (`TauCeti.Jordan.exists_equiv_of_linearEquiv_pi`). The products may
be infinite.

The factors have to satisfy one condition: only zero annihilates every element. It holds for
unital algebras and for algebras in which only zero has square zero. Without it the decomposition
is not unique: over a field, any two different lines of a plane with zero multiplication are
simple ideals and the plane is their product.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition III.4.4.
-/

public section

namespace TauCeti.Jordan

section Uniqueness

variable {R ι : Type*} [Semiring R] {A : ι → Type*}
  [∀ i, NonUnitalNonAssocCommSemiring (A i)] [∀ i, Module R (A i)]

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

variable (hA : ∀ i, IsSimpleJordan R (A i)) (hA' : ∀ i (x : A i), (∀ y, x * y = 0) → x = 0)

include hA hA'

/-- For a family of simple algebras in which only zero annihilates every element, the minimal
nonzero ideals of the product are its factors. -/
theorem minimalNonzeroIdeals_pi [DecidableEq ι] : minimalNonzeroIdeals R (∀ i, A i) =
    Set.range fun i ↦ LinearMap.range (LinearMap.single R A i) :=
  minimalNonzeroIdeals_eq_range (fun i ↦ (hA i).isMinimalNonzeroIdeal_range_single)
    fun x hx ↦ funext fun i ↦ hA' i _ fun y ↦ by simpa using congrFun (hx i _ ⟨y, rfl⟩) i

/-- An isomorphism of an algebra with a product of simple algebras, in each of which only zero
annihilates every element, matches the factors with the minimal nonzero ideals of the algebra. -/
theorem exists_equiv_minimalNonzeroIdeals {J : Type*} [AddCommMonoid J] [Module R J] [CommMagma J]
    [DecidableEq ι] (e : J ≃ₗ[R] ∀ i, A i) (he : ∀ x y, e (x * y) = e x * e y) :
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
      (MulEquiv.mk e.toEquiv he).symm_map_mul
    rw [← mem_minimalNonzeroIdeals, minimalNonzeroIdeals_pi hA hA'] at hL
    obtain ⟨i, hi⟩ := hL
    refine ⟨i, ?_⟩
    ext x
    simp only [I, hi]
    simp
  exact ⟨.ofBijective (fun i ↦ ⟨I i, mem_minimalNonzeroIdeals.2 (hI i)⟩)
    ⟨fun i j h ↦ hinj congr(($h).val), fun L ↦ (hsurj L).imp fun i h ↦ Subtype.ext h⟩,
    fun i ↦ rfl⟩

/-- An isomorphism between two products of simple algebras, where in each factor of the first
product only zero annihilates every element, is a permutation of the factors followed by
isomorphisms of the factors. -/
theorem exists_equiv_of_linearEquiv_pi {κ : Type*} {B : κ → Type*}
    [∀ j, NonUnitalNonAssocCommSemiring (B j)] [∀ j, Module R (B j)]
    (hB : ∀ j, IsSimpleJordan R (B j)) (e : (∀ i, A i) ≃ₗ[R] ∀ j, B j)
    (he : ∀ x y, e (x * y) = e x * e y) :
    ∃ (σ : ι ≃ κ) (f : ∀ i, A i ≃ₗ[R] B (σ i)),
      (∀ i x y, f i (x * y) = f i x * f i y) ∧ ∀ x i, e x (σ i) = f i (x i) := by
  classical
  -- Transport the trivial-annihilator condition through `e` to the factors `B j`.
  have hB' (j : κ) (b : B j) (hb : ∀ y, b * y = 0) : b = 0 := by
    have h0 : e.symm (Pi.single j b) = 0 := funext fun i ↦ hA' i _ fun y ↦ by
      have h : e (e.symm (Pi.single j b) * Pi.single i y) = 0 := by
        rw [he, e.apply_symm_apply, mul_comm, ← Pi.single_mul_right, mul_comm, hb, Pi.single_zero]
      simpa using congrFun (e.injective (h.trans (map_zero e).symm)) i
    exact Pi.single_injective j <| by
      rw [← e.apply_symm_apply (Pi.single j b), h0, map_zero, Pi.single_zero]
  -- Both families of factors are matched with the minimal nonzero ideals of the first product.
  obtain ⟨ρ, hρ⟩ := exists_equiv_minimalNonzeroIdeals hA hA' (.refl R _) fun _ _ ↦ rfl
  obtain ⟨τ, hτ⟩ := exists_equiv_minimalNonzeroIdeals hB hB' e he
  let σ : ι ≃ κ := ρ.trans τ.symm
  have hmem (i : ι) (x : ∀ i, A i) : x ∈ LinearMap.range (LinearMap.single R A i) ↔
      e x ∈ LinearMap.range (LinearMap.single R B (σ i)) := by
    have h : (ρ i : Submodule R (∀ i, A i)) = τ (σ i) := by simp [σ]
    rw [hρ, hτ] at h
    simpa only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.refl_apply] using
      SetLike.ext_iff.1 h x
  -- `e` identifies the ranges of the inclusions of `A i` and of `B (σ i)`.
  let g (i : ι) := (LinearMap.single R B (σ i)).equivOfMemIffApplyMemRange
    (Pi.single_injective (σ i)) e _ (hmem i)
  let f (i : ι) : A i ≃ₗ[R] B (σ i) :=
    (LinearEquiv.ofInjective (LinearMap.single R A i) (Pi.single_injective i)).trans (g i).symm
  have hf (i : ι) (x : A i) : e (Pi.single i x) = Pi.single (σ i) (f i x) := by
    have hg : (g i (f i x) : ∀ i, A i) = Pi.single i x := by
      rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      exact LinearEquiv.ofInjective_apply ..
    rw [← hg]
    exact LinearMap.apply_equivOfMemIffApplyMemRange ..
  have hmul (i : ι) (x y : A i) : f i (x * y) = f i x * f i y :=
    Pi.single_injective (σ i) (by rw [← hf, Pi.single_mul, he, hf, hf, Pi.single_mul])
  -- Split off the `i`-th coordinate; the remainder annihilates the `i`-th factor.
  refine ⟨σ, f, hmul, fun x i ↦ ?_⟩
  let v : ∀ i, A i := Function.update x i 0
  have hx : x = Pi.single i (x i) + v := funext fun k ↦ by
    rcases eq_or_ne k i with rfl | hk <;> simp [v, *]
  have hv : e v (σ i) = 0 := hB' (σ i) _ fun z ↦ by
    obtain ⟨y, rfl⟩ := (f i).surjective z
    refine Pi.single_injective (σ i) ?_
    rw [Pi.single_mul_right, ← hf, ← he, ← Pi.single_mul_right, Pi.single_zero]
    simp [v]
  conv_lhs => rw [hx]
  rw [map_add, hf, Pi.add_apply, Pi.single_eq_same, hv, add_zero]

end Uniqueness

section Existence

/-- A finite-dimensional formally real Jordan algebra over a real closed field is isomorphic to a
finite product of simple algebras, which are ideals of it. Every element is the sum of its
components. -/
theorem exists_linearEquiv_pi_isSimpleJordan (K : Type*) [Field K] [IsRealClosed K] (J : Type*)
    [NonUnitalNonAssocCommSemiring J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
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
    (fun x hx ↦ IsFormallyReal.eq_zero_of_mul_self_eq_zero (hx x))
    (fun i ↦ (hI i).isJordanIdeal)
    (fun i j hij ↦ (hI i).disjoint_of_ne (hI j) fun h ↦
      hij (ν.injective (Subtype.ext (by rw [← hA, h, hA])))) htop
  exact ⟨_, A, e, fun i ↦ ⟨(hI i).isJordanIdeal,
    (NonUnitalSubalgebra.isSimpleJordan_iff_isMinimalNonzeroIdeal (hI i).isJordanIdeal).2 (hI i)⟩,
    he⟩

end Existence

end TauCeti.Jordan

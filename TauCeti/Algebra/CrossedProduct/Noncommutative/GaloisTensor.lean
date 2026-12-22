/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Simple
public import TauCeti.Algebra.TensorProduct.Galois
public import Mathlib.Algebra.Central.Basic
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Crossed products with coefficients in a scalar extension with a Galois group

Let `L / F` be a field extension with a Galois group `G`, finite or infinite, let `K` be a
commutative `F`-algebra, and let `c` be a crossed system over `K` with coefficients `K ⊗[F] L`, in
which `G` acts through the factor `L`. In general the coefficient ring is not a field: for `K = L`
it is not a field as soon as `G` is nontrivial, and it has zero divisors if `L / F` is also
algebraic, in particular if `G` is finite. The extension `L / F` is not assumed to be algebraic.
The crossed product is central over `K` and it is simple when `K` is a field. For a nontrivial `K`,
`Module.finrank K` of the crossed product is `Nat.card G ^ 2`; both sides are `0` when `G` is
infinite.

## Main results

* `TauCeti.CrossedSystem.eq_zero_of_forall_mul_action_sub_eq_zero`: the action is free.
* `TauCeti.CrossedSystem.Algebra.isSimpleRing_of_isGaloisGroup`: simplicity for a field `K`.
* `TauCeti.CrossedSystem.Algebra.isCentral_of_isGaloisGroup`: centrality over `K`.
* `TauCeti.CrossedSystem.Algebra.finrank_eq_card_sq_of_isGaloisGroup`: `Module.finrank K` is
  `Nat.card G ^ 2`.

## References

* G. Karpilovsky, *Projective Representations of Finite Groups* (1985).
-/

public section

open scoped TensorProduct

namespace TauCeti.CrossedSystem

universe u v w x

section Faithful

variable {F : Type u} {L : Type v} {K : Type w} {G : Type x} [CommSemiring F]
  [DivisionRing L] [_root_.Algebra F L] [CommRing K] [_root_.Algebra F K] [Monoid G]
  [MulAction G L] [FaithfulSMul G L] (c : CrossedSystem K (K ⊗[F] L) G)

/-- Let `G` act faithfully on the division ring `L`, an algebra over `F`, and let the automorphisms
of the crossed system on `K ⊗[F] L` act through the factor `L`. Then the action is free: for
`g ≠ 1`, only `y = 0` satisfies `y * (g s - s) = 0` for all `s`. -/
theorem eq_zero_of_forall_mul_action_sub_eq_zero
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) :
    ∀ g ≠ 1, ∀ y : K ⊗[F] L, (∀ s, y * (c.action g s - s) = 0) → y = 0 := by
  intro g hg y hy
  obtain ⟨l, hl⟩ : ∃ l : L, g • l ≠ l := by
    by_contra h
    push Not at h
    exact hg (eq_of_smul_eq_smul fun l : L => by rw [h, one_smul])
  have hunit : IsUnit ((1 : K) ⊗ₜ[F] (g • l - l)) :=
    (IsUnit.mk0 _ (sub_ne_zero.2 hl)).map
      (Algebra.TensorProduct.includeRight : L →ₐ[F] K ⊗[F] L)
  refine hunit.mul_left_eq_zero.1 ?_
  rw [TensorProduct.tmul_sub, ← hc]
  exact hy _

end Faithful

/-- If the automorphisms of the crossed system on `K ⊗[F] L` act through the factor `L`, then they
are induced by the action of `G` on the right factor. -/
private theorem action_eq_map {F : Type u} {L : Type v} {K : Type w} {G : Type x} [CommRing F]
    [CommRing L] [_root_.Algebra F L] [CommRing K] [_root_.Algebra F K] [Monoid G]
    [MulSemiringAction G L] [SMulCommClass G F L] (c : CrossedSystem K (K ⊗[F] L) G)
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) (g : G) (z : K ⊗[F] L) :
    c.action g z = TensorProduct.map LinearMap.id (DistribSMul.toLinearMap F L g) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x l => simp [hc]
  | add a b ha hb => simp only [map_add, ha, hb]

namespace Algebra

variable {F : Type u} {L : Type v} {K : Type w} {G : Type x} [Field F] [Field L]
  [_root_.Algebra F L] [Group G] [MulSemiringAction G L] [IsGaloisGroup G F L]

section CommRing

variable [CommRing K] [_root_.Algebra F K] (c : CrossedSystem K (K ⊗[F] L) G)

/-- Let `G` be a Galois group of the field extension `L / F`. For a nontrivial `K`,
`Module.finrank K` of a crossed product of `G` with coefficients `K ⊗[F] L` is `Nat.card G ^ 2`;
both sides are `0` when `G` is infinite. -/
theorem finrank_eq_card_sq_of_isGaloisGroup [Nontrivial K] :
    Module.finrank K (Algebra c) = Nat.card G ^ 2 := by
  rw [finrank_eq_card_mul, Module.finrank_baseChange, ← IsGaloisGroup.card_eq_finrank G F L, sq]

/-- Let `G` be a Galois group of the field extension `L / F`, and let the automorphisms of
the crossed system on `K ⊗[F] L` act through the factor `L`. Then the crossed product is central
over `K`, for each commutative `F`-algebra `K`. -/
theorem isCentral_of_isGaloisGroup
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) :
    _root_.Algebra.IsCentral K (Algebra c) where
  out a ha := by
    have := IsGaloisGroup.faithful (G := G) (A := F) (B := L)
    have := IsGaloisGroup.commutes (G := G) (A := F) (B := L)
    have := (IsGaloisGroup.isInvariant : _root_.Algebra.IsInvariant F L G)
    have := SMulCommClass.symm G F L
    obtain ⟨s, hs, rfl⟩ :=
      (mem_center_iff c (eq_zero_of_forall_mul_action_sub_eq_zero c hc) a).1 ha
    set e := Algebra.TensorProduct.comm F L K
    obtain ⟨r, hr⟩ := (GaloisDescent.tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq G
      (e.symm s)).1 fun g => by
        apply e.injective
        have hg : TensorProduct.map LinearMap.id (DistribSMul.toLinearMap F L g) s = s :=
          (action_eq_map c hc g s).symm.trans (hs g)
        rw [e.apply_symm_apply, ← TauCeti.tensorProductMap_toLinearMap_eq_smul]
        -- `e` is `TensorProduct.comm` as a map, so it exchanges the two factors of `map`.
        exact (TensorProduct.map_comm _ _ _).symm.trans
          ((congrArg _ (e.apply_symm_apply s)).trans hg)
    have hrs : algebraMap K (K ⊗[F] L) r = s := by
      simpa [e, Algebra.TensorProduct.algebraMap_apply] using congrArg e hr
    rw [← hrs, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r

end CommRing

section Field

variable [Field K] [_root_.Algebra F K] (c : CrossedSystem K (K ⊗[F] L) G)

/-- Let `G` be a Galois group of the field extension `L / F`, let `K` be a field, and let
the automorphisms of the crossed system on `K ⊗[F] L` act through the factor `L`. Then the crossed
product is a simple ring. -/
theorem isSimpleRing_of_isGaloisGroup
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) : IsSimpleRing (Algebra c) := by
  have := IsGaloisGroup.faithful (G := G) (A := F) (B := L)
  have := IsGaloisGroup.commutes (G := G) (A := F) (B := L)
  have hS : Nontrivial (K ⊗[F] L) := (_root_.Algebra.TensorProduct.includeRight_injective (A := K)
    (B := L) (algebraMap F K).injective).nontrivial
  refine (isSimpleRing_iff c (eq_zero_of_forall_mul_action_sub_eq_zero c hc)).2
    ⟨hS, fun J hJ => ?_⟩
  have := (IsGaloisGroup.isInvariant : _root_.Algebra.IsInvariant F L G)
  have hstab (g : G) (y : K ⊗[F] L) (hy : y ∈ J) :
      TensorProduct.map LinearMap.id (DistribSMul.toLinearMap F L g) y ∈ J := by
    rw [← action_eq_map c hc]
    exact hJ g y hy
  rw [← Ideal.map_comap_includeLeft_eq_of_forall_map_mem G J hstab]
  rcases Ideal.eq_bot_or_top
    (J.comap (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[F] L)) with h | h
  · exact Or.inl (by rw [h, Ideal.map_bot])
  · exact Or.inr (by rw [h, Ideal.map_top])

end Field

/-- The assumption on the automorphisms is satisfied: there is a crossed system with trivial factor
on `K ⊗[F] L` in which `G` acts through `L`. For `K = L` the coefficient ring is `L ⊗[F] L`. -/
example [CommRing K] [_root_.Algebra F K] :
    ∃ c : CrossedSystem K (K ⊗[F] L) G,
      ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l) := by
  have := IsGaloisGroup.commutes (G := G) (A := F) (B := L)
  let := _root_.Algebra.TensorProduct.rightMulSemiringAction (K := F) K L G
  let σ (g : G) : K ⊗[F] L ≃ₐ[K] K ⊗[F] L := MulSemiringAction.toAlgEquiv K (K ⊗[F] L) g
  exact ⟨⟨σ, fun _ _ => 1, fun _ => rfl, fun g h d => by simp [σ, mul_smul], fun _ _ _ => by simp⟩,
    fun g x l => by simp [σ]⟩

end Algebra

end TauCeti.CrossedSystem

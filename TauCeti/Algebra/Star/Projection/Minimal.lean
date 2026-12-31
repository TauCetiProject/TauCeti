/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Star.PartialIsometry
import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Minimal and minimal central projections in `⋆`-subalgebras

In any `⋆`-subalgebra `𝒜` of a `⋆`-algebra `A` over a commutative star semiring `R`:

* a nonzero star projection `f ∈ 𝒜` is *minimal* (`StarSubalgebra.IsMinimalProjection`) when its
  only star subprojections in `𝒜` are `0` and `f`;
* a nonzero central star projection `e ∈ 𝒜` is *minimal central*
  (`StarSubalgebra.IsMinimalCentralProjection`) when its only central star subprojections in `𝒜`
  are `0` and `e`.

## Main definitions

* `StarSubalgebra.IsMinimalProjection`: minimal nonzero star projection in a `⋆`-subalgebra.
* `StarSubalgebra.IsMinimalCentralProjection`: minimal nonzero central star projection in a
  `⋆`-subalgebra.

## Main results

* `StarSubalgebra.exists_isMinimalCentralProjection_sum_eq_one`: in a finite-dimensional
  `⋆`-algebra with proper star over a star field, the identity of any `⋆`-subalgebra decomposes
  as a finite sum of pairwise orthogonal minimal central star projections.
-/

public section

namespace StarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
  [Algebra R A] [StarModule R A]

/-- A nonzero star projection `f ∈ 𝒜` is **minimal** if its only star subprojections in `𝒜` are
`0` and `f`. -/
structure IsMinimalProjection (𝒜 : StarSubalgebra R A) (f : A) : Prop where
  /-- `f` belongs to `𝒜`. -/
  mem : f ∈ 𝒜
  /-- `f` is a star projection. -/
  isStarProjection : IsStarProjection f
  /-- `f` is nonzero. -/
  ne_zero : f ≠ 0
  /-- Every star subprojection of `f` in `𝒜` is `0` or `f`. -/
  eq_zero_or_eq : ∀ q ∈ 𝒜, IsStarProjection q → q * f = q → q = 0 ∨ q = f

/-- A nonzero central star projection `e ∈ 𝒜` is **minimal central** if its only central star
subprojections in `𝒜` are `0` and `e`. -/
structure IsMinimalCentralProjection (𝒜 : StarSubalgebra R A) (e : A) : Prop where
  /-- `e` belongs to `𝒜`. -/
  mem : e ∈ 𝒜
  /-- `e` is a star projection. -/
  isStarProjection : IsStarProjection e
  /-- `e` is nonzero. -/
  ne_zero : e ≠ 0
  /-- `e` commutes with every element of `𝒜`. -/
  commute : ∀ a ∈ 𝒜, Commute e a
  /-- Every central star subprojection of `e` in `𝒜` is `0` or `e`. -/
  eq_zero_or_eq :
    ∀ q ∈ 𝒜, IsStarProjection q → (∀ a ∈ 𝒜, Commute q a) → q * e = q → q = 0 ∨ q = e

/-- The identity of a `⋆`-subalgebra of a finite-dimensional `⋆`-algebra with proper star over a
star field decomposes as a finite sum of pairwise orthogonal minimal central star projections. -/
theorem exists_isMinimalCentralProjection_sum_eq_one {K A : Type*} [Field K] [StarRing K]
    [Ring A] [StarRing A] [Algebra K A] [StarModule K A] [IsProperStar A]
    [Module.Finite K A] (𝒜 : StarSubalgebra K A) :
    ∃ (r : ℕ) (e : Fin r → A),
      (∀ i, 𝒜.IsMinimalCentralProjection (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      ∑ i, e i = 1 := by
  let Z := Subalgebra.center K 𝒜
  have : Module.Finite K 𝒜 :=
    Module.Finite.of_injective 𝒜.toSubalgebra.val.toLinearMap Subtype.val_injective
  have : Module.Finite K Z :=
    Module.Finite.of_injective Z.val.toLinearMap Subtype.val_injective
  have : IsArtinianRing Z := IsArtinianRing.of_finite K Z
  obtain ⟨r, e, he_comp, he_prim⟩ :=
    TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent Z
  let φ : Z →ₐ[K] A := 𝒜.toSubalgebra.val.comp Z.val
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp Subtype.val_injective
  refine ⟨r, fun i => φ (e i), fun i => ?_, fun i j hij => ?_, ?_⟩
  · have hmem : φ (e i) ∈ 𝒜 := (e i).val.property
    have hcent : ∀ a ∈ 𝒜, Commute (φ (e i)) a := fun a ha =>
      (congrArg Subtype.val (Subalgebra.mem_center_iff.1 (e i).property ⟨a, ha⟩)).symm
    have hnorm : IsStarNormal (φ (e i)) := ⟨(hcent _ (𝒜.star_mem' hmem)).symm⟩
    have hproj : IsStarProjection (φ (e i)) :=
      isStarProjection_iff_isIdempotentElem_and_isStarNormal.2 ⟨(he_comp.idem i).map φ, hnorm⟩
    refine ⟨hmem, hproj, fun h0 => (he_prim i).ne_zero (hφ_inj (h0.trans (map_zero φ).symm)),
      hcent, fun q hq_mem hq hq_cent hqe => ?_⟩
    let qZ : Z := ⟨⟨q, hq_mem⟩, Subalgebra.mem_center_iff.2 fun a =>
      Subtype.ext (hq_cent a.val a.property).symm.eq⟩
    have hqZ_idem : IsIdempotentElem qZ := hφ_inj (by rw [map_mul]; exact hq.isIdempotentElem.eq)
    have hqZe : qZ * e i = qZ := hφ_inj (by rw [map_mul]; exact hqe)
    have heqZ : e i * qZ = qZ := by rw [mul_comm]; exact hqZe
    rcases (he_prim i).eq_zero_or_eq hqZ_idem heqZ hqZe with h | h
    · exact Or.inl (congrArg (fun x : Z => x.val.val) h)
    · exact Or.inr (congrArg (fun x : Z => x.val.val) h)
  · rw [← map_mul, he_comp.ortho hij, map_zero]
  · rw [← map_sum, he_comp.complete, map_one]

end StarSubalgebra

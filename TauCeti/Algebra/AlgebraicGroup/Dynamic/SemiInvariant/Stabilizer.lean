/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FieldPoints
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The stabilizer of a parabolic semi-invariant function

Let `f` be a parabolic semi-invariant function for a cocharacter `λ` of a smooth affine group `G`,
and let `k` be an algebraically closed field over which `G` is connected. If right translation by
`q ∈ G(k)` multiplies `f` by a constant, then `q ∈ P(λ)`
(`TauCeti.Cocharacter.IsParabolicSemiInvariant.mem_parabolic_of_forall_apply_mul_eq`).

A generic point `y` of `G` and its translate `y q` both lie in the big cell, say `y = u₁ p₁` and
`y q = u₂ p₂` with `uᵢ ∈ U(-λ)` and `pᵢ ∈ P(λ)`. The hypothesis says that `u₁⁻¹ u₂` multiplies `f`
by a constant, which is `1` since `f = 1` on `U(-λ)`. By the definition of a semi-invariant function
`u₁ = u₂`, and `q = p₁⁻¹ p₂`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 17.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra

universe u

namespace TauCeti.Cocharacter.IsParabolicSemiInvariant

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R} {f : H}

/-- If right translation by `q ∈ G(k)` multiplies the values of `f` at the `k`-valued points by `d`,
then it does so at the points with values in every `k`-algebra. -/
private theorem apply_mul_mapValue_eq [Algebra.FiniteType R H] {k : Type u} [Field k] [Algebra R k]
    [IsAlgClosed k] [IsReduced (k ⊗[R] H)] {q : WithConv (H →ₐ[R] k)} (d : k)
    (h : ∀ x : WithConv (H →ₐ[R] k), (x * q).ofConv f = d * x.ofConv f)
    {A : Type u} [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower R k A]
    (x : WithConv (H →ₐ[R] A)) :
    (x * AlgHom.mapValue (IsScalarTower.toAlgHom R k A) q).ofConv f =
      algebraMap k A d * x.ofConv f := by
  have : rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := k) q) (1 ⊗ₜ f) =
      d • (1 ⊗ₜ[R] f) := by
    refine eq_of_forall_algHom_apply_eq (k := k) (K := k) fun x ↦ ?_
    obtain ⟨y, hy⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := k)).surjective (toConv x)
    have h1 := ofConv_mul_mapValue_apply y q f
    rw [hy, ofConv_toConv, IsScalarTower.toAlgHom_self, AlgHom.mapValue_id, MonoidHom.id_apply,
      h] at h1
    have h2 : x (1 ⊗ₜ f) = y.ofConv f := by
      simpa using (congrArg (fun z : WithConv (k ⊗[R] H →ₐ[k] k) ↦ z.ofConv (1 ⊗ₜ f)) hy).symm
    rw [map_smul, ← h1, h2, smul_eq_mul]
  rw [ofConv_mul_mapValue_apply, this, map_smul]
  simp [Algebra.smul_def]

/-- **The stabilizer of a semi-invariant function is the parabolic subgroup.** Let `f` be a
parabolic semi-invariant function for the cocharacter `λ` of a smooth affine group `G`, connected
over the algebraically closed field `k`. A point `q ∈ G(k)` such that right translation by `q`
multiplies `f` by a constant `d` lies in `P(λ)(k)`. -/
theorem mem_parabolic_of_forall_apply_mul_eq [Algebra.Smooth R H]
    (hf : IsParabolicSemiInvariant l f) {k : Type u} [Field k] [Algebra R k] [IsAlgClosed k]
    [ConnectedSpace (PrimeSpectrum (k ⊗[R] H))] {q : WithConv (H →ₐ[R] k)} (d : k)
    (h : ∀ x : WithConv (H →ₐ[R] k), (x * q).ofConv f = d * x.ofConv f) :
    q ∈ parabolic k l := by
  have : IsReduced (k ⊗[R] H) := isReduced_of_smooth k _
  have : IsDomain (k ⊗[R] H) :=
    CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k (.of k (k ⊗[R] H))
  -- A generic point `y` and its translate `y q` are both in the big cell.
  let L := AlgebraicClosure (FractionRing (k ⊗[R] H))
  let y₀ : k ⊗[R] H →ₐ[k] L := IsScalarTower.toAlgHom k _ L
  obtain ⟨y, hy⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := k)).surjective (toConv y₀)
  have hyinj : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := k) y).ofConv := by
    rw [hy]
    exact (algebraMap (FractionRing (k ⊗[R] H)) L).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨u₁, hu₁, p₁, hp₁, h₁⟩ :=
    l.oppositeCocharacter.exists_unipotent_mul_parabolic_eq_mul_mapValue hyinj 1
  obtain ⟨u₂, hu₂, p₂, hp₂, h₂⟩ :=
    l.oppositeCocharacter.exists_unipotent_mul_parabolic_eq_mul_mapValue hyinj q
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hp₁ hp₂
  rw [map_one, mul_one] at h₁
  have hw : u₁⁻¹ * u₂ ∈ unipotent L l.oppositeCocharacter := mul_mem (inv_mem hu₁) hu₂
  have key (z : WithConv (H →ₐ[R] L)) : (z * (u₁⁻¹ * u₂)).ofConv f * p₂.ofConv f =
      algebraMap k L d * (z.ofConv f * p₁.ofConv f) := by
    rw [← hf.apply_mul_of_mem_parabolic _ hp₂, ← hf.apply_mul_of_mem_parabolic _ hp₁,
      ← apply_mul_mapValue_eq d h, mul_assoc, mul_assoc, h₂, ← h₁]
    group
  have key1 : p₂.ofConv f = algebraMap k L d * p₁.ofConv f := by
    simpa only [one_mul, hf.apply_eq_one_of_mem_unipotent hw, hf.apply_one] using key 1
  have h1 := hf.eq_one_of_forall_apply_mul_eq hw fun z ↦ by
    refine (hf.isUnit_apply hp₂).mul_right_cancel ?_
    rw [key, key1]
    ring
  rw [← mapValue_mem_parabolic_iff (algebraMap k L).injective
    (φ := IsScalarTower.toAlgHom R k L)]
  have : AlgHom.mapValue (IsScalarTower.toAlgHom R k L) q = p₁⁻¹ * (u₁⁻¹ * u₂) * p₂ := by
    rw [eq_comm, mul_assoc, mul_assoc, h₂, ← h₁]
    group
  rw [this, h1, mul_one]
  exact mul_mem (inv_mem hp₁) hp₂

end TauCeti.Cocharacter.IsParabolicSemiInvariant

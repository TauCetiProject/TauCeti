/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.AdZeroDual
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# The local cohomology of `ad⁰` at a Taylor–Wiles place

Let `K` be a nonarchimedean local field, `k` a field of characteristic `p` prime to the residue
characteristic of `K`, and `ρ : G_K → GL₂(k)` a representation which is unramified up to scalars
(inertia acts through the centre, for instance trivially), and whose image of an arithmetic
Frobenius lift `φ` has two distinct characteristic roots, that is `disc ρ(φ) ≠ 0`. These are the
conditions at a place of a Taylor–Wiles datum (`TauCeti.GaloisRep.TaylorWilesDatum`; there the
characteristic polynomial of a Frobenius is separable by
`TauCeti.GaloisRep.TaylorWilesDatum.separable_charpoly_apply`, which is `disc ≠ 0` by
`Matrix.discr_ne_zero_iff`). Let `M` be a discrete `G_K`-module identified with the
trace-zero adjoint `ad⁰ ρ` by an equivariant additive isomorphism `ψ`.

This file computes the local cohomology of `M`, the term contributed by a Taylor–Wiles place to the
Greenberg–Wiles formula for the tangent space of a global deformation ring which is unrestricted,
with fixed determinant, at that place.

* The `G_K`-invariants of `ad⁰ ρ` are the line spanned by `2 ρ(φ) - tr ρ(φ)`, over any commutative
  coefficient ring in which `disc ρ(φ)` is a unit: inertia acts trivially, and the trace-zero
  matrices commuting with `ρ(φ)` form that line
  (`IsUnit.commute_fin_two_iff_exists_eq_smul_of_trace_eq_zero`). A matrix fixed by inertia and
  by `φ` is fixed by `G_K` once its stabilizer is closed, which holds when `ρ` is locally constant
  and also, through `ψ`, when `G_K` acts continuously on `M`. So `h⁰ = 1`, and when `k` is finite
  the unramified subgroup `H¹_ur(K, M)` has `#k` elements as well.
* When `k` is a finite field of odd characteristic `p` and `K` contains the `p`-th roots of unity,
  as it does when `q ≡ 1 mod p` for `q = #𝓀[K]`, the trace form identifies `M` with its Kummer
  dual `Hom(M, μ_p)` (`TauCeti.adZeroKummerDual`), so local duality gives
  `h² = h⁰(Hom(M, μ_p)) = 1` (`TauCeti.natCard_H2_eq_natCard_H0_of_adZeroRepresentation`). (In
  characteristic two the trace form is degenerate on `ad⁰`: the identity matrix is trace-zero and
  pairs to zero with every trace-zero matrix.) If moreover `K` is a finite extension of `ℚ_ℓ`,
  Tate's local Euler characteristic formula gives
  `h¹ = h⁰ + h² = 2` (`TauCeti.natCard_H1_eq_natCard_H0_sq_of_adZeroRepresentation`).

Hence `dim H¹(K, M) - h⁰(K, M) = 1` at a Taylor–Wiles place, where the local condition is all of
`H¹(K, M)`; at a place where the residual representation is protected the local condition is the
unramified line, of size `#H⁰(K, M)`
(`MonoidHom.IsProtectedAt.natCard_unramifiedH1_eq_natCard_of_hasEnoughRootsOfUnity`), and the
corresponding difference is `0`. The counts also show that `H¹(K, M)` has a single ramified
direction: its quotient by the unramified line has `#k` elements.

The computation follows the one at protected places. The invariants are computed as in
`MonoidHom.IsProtectedAt.forall_adZeroRepresentation_apply_eq_self_iff`
(`TauCeti/NumberTheory/GaloisRepresentation/Protected/Tangent.lean`), from inertia and a Frobenius
lift, and `H⁰` is counted as in `MonoidHom.IsProtectedAt.natCard_H0_eq` there. The counts of `H²`
and `H¹` from `H⁰` were first proved at protected places
(`TauCeti/NumberTheory/GaloisRepresentation/Protected/Duality.lean`) and are now shared through
`TauCeti.natCard_H2_eq_natCard_H0_of_adZeroRepresentation` and
`TauCeti.natCard_H1_eq_natCard_H0_sq_of_adZeroRepresentation`.

## Main results

* `TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul`: the invariants of
  `ad⁰ ρ` are the multiples of `2 ρ(φ) - tr ρ(φ)`.
* `TauCeti.natCard_H0_eq_natCard_of_isUnit_discr`: `H⁰(K, M)` has `#k` elements, and
  `TauCeti.natCard_unramifiedH1_eq_natCard_of_isUnit_discr`: so does `H¹_ur(K, M)` when `k` is
  finite.
* `TauCeti.natCard_H2_eq_natCard_of_discr_ne_zero` and
  `TauCeti.natCard_H1_eq_natCard_sq_of_discr_ne_zero`: when `k` is a finite field of odd
  characteristic `p` and `μ_p ⊂ K`, `H²(K, M)` has `#k` elements, and when moreover `K` is a finite
  extension of `ℚ_ℓ`, `H¹(K, M)` has `(#k) ^ 2`.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.32 and §5.
* J. S. Milne, *Arithmetic Duality Theorems*, second edition, Theorems I.2.6 and I.2.8.
-/

public section

open Matrix TauCeti.ContCohomology
open scoped ValuativeRel

namespace TauCeti

section Continuity

variable {K : Type*} [Field K] {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]
  {ρ : Field.absoluteGaloisGroup K →* GL n k}
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap n k k)}

/-- For a discrete `G_K`-module `M ≅ ad⁰ ρ` with continuous action, the elements of `G_K` fixing a
trace-zero matrix form a closed set, the preimage of the stabilizer of a point of `M`. -/
private theorem isClosed_setOf_adZeroRepresentation_apply_eq_self
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
    (X : LinearMap.ker (traceLinearMap n k k)) :
    IsClosed {σ | adZeroRepresentation ρ σ X = X} := by
  obtain ⟨m, rfl⟩ := ψ.surjective X
  have h : {σ | adZeroRepresentation ρ σ (ψ m) = ψ m} =
      {σ | absoluteGaloisGroupRestrictEquiv K σ • m = m} :=
    Set.ext fun σ ↦ by rw [Set.mem_ofPred_eq, ← hψ, ψ.injective.eq_iff, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_eq ((absoluteGaloisGroupRestrictEquiv K).continuous.smul continuous_const)
    continuous_const

end Continuity

section Invariants

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {k : Type*} [CommRing k] {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (hI : ∀ g ∈ inertiaSubgroup K, ρ g ∈ Subgroup.center (GL (Fin 2) k))
  {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
  (hd : IsUnit (ρ φ : Matrix (Fin 2) (Fin 2) k).discr)

include hI hφ hd

/-- **The invariants of `ad⁰` at a Taylor–Wiles place.** Let `ρ : G_K → GL₂(k)` have inertia acting
through the centre, and let `φ` be an arithmetic Frobenius lift such that the discriminant of
`ρ(φ)` is a unit, for instance nonzero over a field. A trace-zero matrix `X` whose stabilizer is
closed, for instance because `ρ` is locally constant, is fixed by all of `G_K` exactly when it is a
multiple of `2 ρ(φ) - tr ρ(φ)`. -/
theorem forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul
    (X : LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hX : IsClosed {σ | adZeroRepresentation ρ σ X = X}) :
    (∀ σ, adZeroRepresentation ρ σ X = X) ↔
      ∃ c : k, (X : Matrix (Fin 2) (Fin 2) k) =
        c • ((2 : k) • (ρ φ : Matrix (Fin 2) (Fin 2) k) -
          Matrix.scalar (Fin 2) (ρ φ : Matrix (Fin 2) (Fin 2) k).trace) := by
  rw [← hd.commute_fin_two_iff_exists_eq_smul_of_trace_eq_zero (LinearMap.mem_ker.1 X.property),
    ← adZeroRepresentation_apply_eq_self_iff]
  -- Inertia acts through the centre, hence trivially on `ad⁰ ρ`; the Frobenius lift fixes `X`.
  refine ⟨fun hX' ↦ hX' φ, hφ.apply_eq_self_of_forall_mem_inertiaSubgroup hX fun g hg ↦ ?_⟩
  rw [adZeroRepresentation_eq_one_of_mem_center ρ (hI g hg), one_apply_eq_self]

variable {M : Type*} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

include hψ

/-- **`H⁰` at a Taylor–Wiles place.** For `ρ` and `φ` as in
`TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul` such that every trace-zero
matrix has closed stabilizer, for instance because `ρ` is locally constant, and a `G_K`-module
`M ≅ ad⁰ ρ`, the group `H⁰(K, M)` has as many elements as `k`: it is the line spanned by
`2 ρ(φ) - tr ρ(φ)`. -/
theorem natCard_H0_eq_natCard_of_isUnit_discr
    (hcl : ∀ X : LinearMap.ker (traceLinearMap (Fin 2) k k),
      IsClosed {σ | adZeroRepresentation ρ σ X = X}) :
    Nat.card (H0 (AbsoluteGaloisGroup K) M) = Nat.card k := by
  have hmem (m : M) : m ∈ H0 (AbsoluteGaloisGroup K) M ↔
      ∀ σ, adZeroRepresentation ρ σ (ψ m) = ψ m := by
    rw [FixedPoints.mem_addSubgroup, (absoluteGaloisGroupRestrictEquiv K).surjective.forall]
    exact forall_congr' fun σ ↦ by rw [← hψ, ψ.injective.eq_iff]
  have hinv (X : LinearMap.ker (traceLinearMap (Fin 2) k k)) :=
    forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul hI hφ hd X (hcl X)
  set X₀ : Matrix (Fin 2) (Fin 2) k := (2 : k) • (ρ φ : Matrix (Fin 2) (Fin 2) k) -
    Matrix.scalar (Fin 2) (ρ φ : Matrix (Fin 2) (Fin 2) k).trace
  have htr (c : k) : c • X₀ ∈ LinearMap.ker (traceLinearMap (Fin 2) k k) := by
    simp [X₀, trace_fin_two]
    ring
  -- `c ↦ c • X₀` is a bijection from `k` onto the invariants.
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : k ↦ (⟨ψ.symm ⟨_, htr c⟩, (hmem _).2 <| by
      rw [ψ.apply_symm_apply]; exact (hinv _).2 ⟨c, rfl⟩⟩ : H0 (AbsoluteGaloisGroup K) M))
    ⟨fun c c' h ↦ hd.isRegular.right.smul_two_smul_sub_scalar_trace_injective ?_,
      fun m ↦ ?_⟩)).symm
  · simpa only [AddEquiv.apply_symm_apply] using congrArg (fun m : H0 (AbsoluteGaloisGroup K) M ↦
      ((ψ m : LinearMap.ker (traceLinearMap (Fin 2) k k)) : Matrix (Fin 2) (Fin 2) k)) h
  · obtain ⟨c, hc⟩ := (hinv _).1 ((hmem m).1 m.property)
    exact ⟨c, Subtype.ext (ψ.injective (Subtype.ext (by simp [← hc])))⟩

/-- **The unramified line at a Taylor–Wiles place.** For `ρ` and `φ` as in
`TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul` over a finite ring `k` and a
discrete `G_K`-module `M ≅ ad⁰ ρ` with continuous action, the unramified subgroup `H¹_ur(K, M)` has
as many elements as `k`. -/
theorem natCard_unramifiedH1_eq_natCard_of_isUnit_discr [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] [Finite k] :
    Nat.card (unramifiedH1 K M) = Nat.card k := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  rw [natCard_unramifiedH1_eq_natCard_H0, natCard_H0_eq_natCard_of_isUnit_discr hI hφ hd hψ
    (isClosed_setOf_adZeroRepresentation_apply_eq_self hψ)]

end Invariants

section Duality

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (hI : ∀ g ∈ inertiaSubgroup K, ρ g ∈ Subgroup.center (GL (Fin 2) k))
  {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
  (hd : (ρ φ : Matrix (Fin 2) (Fin 2) k).discr ≠ 0) (h2 : (2 : k) ≠ 0)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

include hI hφ hd h2 hψ

/-- **`H²` at a Taylor–Wiles place.** For `K` a nonarchimedean local field containing the `p`-th
roots of unity, `ρ` and `φ` as in
`TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul` over a finite field `k` of
characteristic `p` with `2 ≠ 0`, and a discrete `G_K`-module `M ≅ ad⁰ ρ` with continuous action, the
group `H²(K, M)` has as many elements as `k`. -/
theorem natCard_H2_eq_natCard_of_discr_ne_zero [HasEnoughRootsOfUnity K p] :
    Nat.card (H2 (AbsoluteGaloisGroup K) M) = Nat.card k := by
  rw [natCard_H2_eq_natCard_H0_of_adZeroRepresentation hψ (by simpa using h2),
    natCard_H0_eq_natCard_of_isUnit_discr hI hφ (Ne.isUnit hd) hψ
      (isClosed_setOf_adZeroRepresentation_apply_eq_self hψ)]

/-- **`H¹` at a Taylor–Wiles place.** For `K` a finite extension of `ℚ_ℓ` containing the `p`-th
roots of unity, `ρ` and `φ` as in
`TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul` over a finite field `k` of
characteristic `p ≠ ℓ` with `2 ≠ 0`, and a discrete `G_K`-module `M ≅ ad⁰ ρ` with continuous action,
the group `H¹(K, M)` has `(#k) ^ 2` elements. With `#H⁰(K, M) = #k`, this is `dim H¹ - h⁰ = 1`. -/
theorem natCard_H1_eq_natCard_sq_of_discr_ne_zero (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] (hp : p.Coprime (ringChar 𝓀[K])) [HasEnoughRootsOfUnity K p] :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) = Nat.card k ^ 2 := by
  rw [natCard_H1_eq_natCard_H0_sq_of_adZeroRepresentation hψ (by simpa using h2) ℓ hp,
    natCard_H0_eq_natCard_of_isUnit_discr hI hφ (Ne.isUnit hd) hψ
      (isClosed_setOf_adZeroRepresentation_apply_eq_self hψ)]

end Duality

end TauCeti

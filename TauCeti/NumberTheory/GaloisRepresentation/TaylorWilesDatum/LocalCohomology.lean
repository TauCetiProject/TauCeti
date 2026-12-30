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
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem

/-!
# The local cohomology of `ad⁰` at a Taylor–Wiles place

Let `K` be a nonarchimedean local field, `k` a field of characteristic `p` prime to the residue
characteristic of `K`, and `ρ : G_K → GL₂(k)` a locally constant representation which is
unramified up to scalars (inertia acts through the centre, for instance trivially), and whose
image of an arithmetic Frobenius lift `φ` has two distinct characteristic roots, that is
`disc ρ(φ) ≠ 0`. These are the conditions at a place of a Taylor–Wiles datum
(`TauCeti.GaloisRep.TaylorWilesDatum`; there the characteristic polynomial of a Frobenius is
separable by `TauCeti.GaloisRep.TaylorWilesDatum.separable_charpoly_apply`, which is
`disc ≠ 0` by `Matrix.discr_ne_zero_iff`). Let `M` be a discrete `G_K`-module identified with the
trace-zero adjoint `ad⁰ ρ` by an equivariant additive isomorphism `ψ`.

This file computes the local cohomology of `M`, the term contributed by a Taylor–Wiles place to the
Greenberg–Wiles formula for the tangent space of a global deformation ring which is unrestricted,
with fixed determinant, at that place.

* The `G_K`-invariants of `ad⁰ ρ` are the line spanned by `2 ρ(φ) - tr ρ(φ)`, over any commutative
  coefficient ring in which `disc ρ(φ)` is a unit: inertia acts trivially, and the trace-zero
  matrices commuting with `ρ(φ)` form that line
  (`TauCeti.commute_fin_two_iff_exists_eq_smul_of_trace_eq_zero`). So `h⁰ = 1`, and the unramified
  subgroup `H¹_ur(K, M)` has `#k` elements as well.
* When `k` is a finite field of odd characteristic `p` and `K` contains the `p`-th roots of unity,
  as it does when `q ≡ 1 mod p` for `q = #𝓀[K]`, the trace form identifies `M` with its Kummer
  dual `Hom(M, μ_p)` (`TauCeti.adZeroKummerDual`), so local duality gives
  `h² = h⁰(Hom(M, μ_p)) = 1`. (In characteristic two the trace form is degenerate on `ad⁰`: the
  identity matrix is trace-zero and pairs to zero with every trace-zero matrix.) If moreover `K` is
  a finite extension of `ℚ_ℓ`, Tate's local Euler characteristic formula gives
  `h¹ = h⁰ + h² = 2`.

Hence `dim H¹(K, M) - h⁰(K, M) = 1` at a Taylor–Wiles place, where the local condition is all of
`H¹(K, M)`; at a place where the residual representation is protected the local condition is the
unramified line, of size `#H⁰(K, M)`
(`MonoidHom.IsProtectedAt.natCard_unramifiedH1_eq_natCard_of_hasEnoughRootsOfUnity`), and the
corresponding difference is `0`. The counts also show that `H¹(K, M)` has a single ramified
direction: its quotient by the unramified line has `#k` elements.

## Main results

* `TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul`: the invariants of
  `ad⁰ ρ` are the multiples of `2 ρ(φ) - tr ρ(φ)`.
* `TauCeti.natCard_H0_eq_natCard_of_isUnit_discr` and
  `TauCeti.natCard_unramifiedH1_eq_natCard_of_isUnit_discr`: `H⁰(K, M)` and `H¹_ur(K, M)` have `#k`
  elements.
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

section Invariants

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {k : Type*} [CommRing k] {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (hc : IsLocallyConstant ρ)
  (hI : ∀ g ∈ inertiaSubgroup K, ρ g ∈ Subgroup.center (GL (Fin 2) k))
  {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
  (hd : IsUnit (ρ φ : Matrix (Fin 2) (Fin 2) k).discr)

include hc hI hφ hd

/-- **The invariants of `ad⁰` at a Taylor–Wiles place.** Let `ρ : G_K → GL₂(k)` be locally
constant, with inertia acting through the centre, and let `φ` be an arithmetic Frobenius lift such
that the discriminant of `ρ(φ)` is a unit, for instance nonzero over a field. A trace-zero matrix is
fixed by all of `G_K` exactly when it is a multiple of `2 ρ(φ) - tr ρ(φ)`. -/
theorem forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul
    (X : LinearMap.ker (traceLinearMap (Fin 2) k k)) :
    (∀ σ, adZeroRepresentation ρ σ X = X) ↔
      ∃ c : k, (X : Matrix (Fin 2) (Fin 2) k) =
        c • ((2 : k) • (ρ φ : Matrix (Fin 2) (Fin 2) k) -
          Matrix.scalar (Fin 2) (ρ φ : Matrix (Fin 2) (Fin 2) k).trace) := by
  rw [← commute_fin_two_iff_exists_eq_smul_of_trace_eq_zero hd (LinearMap.mem_ker.1 X.property),
    ← adZeroRepresentation_apply_eq_self_iff]
  refine ⟨fun hX ↦ hX φ, fun hX ↦ ?_⟩
  let : MulAction (Field.absoluteGaloisGroup K) (LinearMap.ker (traceLinearMap (Fin 2) k k)) :=
    MulAction.compHom _ (adZeroRepresentation ρ)
  have hs (σ : Field.absoluteGaloisGroup K) (Y : LinearMap.ker (traceLinearMap (Fin 2) k k)) :
      σ • Y = adZeroRepresentation ρ σ Y := by
    rw [MulAction.compHom_smul_def, Module.End.smul_def]
  -- The stabilizer of `X` contains the open subgroup `ρ.ker`, so it is open and hence closed.
  have hker : ρ.ker ≤ MulAction.stabilizer _ X := fun σ hσ ↦ MulAction.mem_stabilizer_iff.2 <|
    smul_eq_self_of_mem_ker_of_adZeroRepresentation Function.injective_id hs hσ X
  have hX' := Subgroup.isClosed_of_isOpen _ <|
    Subgroup.isOpen_mono hker (by rw [MonoidHom.coe_ker]; exact hc {1})
  simp only [← hs] at hX ⊢
  -- Inertia acts through the centre, hence trivially on `ad⁰ ρ`; the Frobenius lift fixes `X`.
  refine hφ.smul_eq_self_of_forall_mem_inertiaSubgroup hX' (fun g hg ↦ ?_) hX
  rw [hs, adZeroRepresentation_eq_one_of_mem_center ρ (hI g hg), one_apply_eq_self]

variable {M : Type*} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

include hψ

/-- **`H⁰` at a Taylor–Wiles place.** For `ρ` as in
`TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul` and a `G_K`-module
`M ≅ ad⁰ ρ`, the group `H⁰(K, M)` has as many elements as `k`: it is the line spanned by
`2 ρ(φ) - tr ρ(φ)`. -/
theorem natCard_H0_eq_natCard_of_isUnit_discr :
    Nat.card (H0 (AbsoluteGaloisGroup K) M) = Nat.card k := by
  have hmem (m : M) : m ∈ H0 (AbsoluteGaloisGroup K) M ↔
      ∀ σ, adZeroRepresentation ρ σ (ψ m) = ψ m := by
    rw [FixedPoints.mem_addSubgroup, (absoluteGaloisGroupRestrictEquiv K).surjective.forall]
    exact forall_congr' fun σ ↦ by rw [← hψ, ψ.injective.eq_iff]
  have hinv := forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul hc hI hφ hd
  set X₀ : Matrix (Fin 2) (Fin 2) k := (2 : k) • (ρ φ : Matrix (Fin 2) (Fin 2) k) -
    Matrix.scalar (Fin 2) (ρ φ : Matrix (Fin 2) (Fin 2) k).trace
  have htr (c : k) : c • X₀ ∈ LinearMap.ker (traceLinearMap (Fin 2) k k) := by
    simp [X₀, trace_fin_two]
    ring
  -- `c ↦ c • X₀` is a bijection from `k` onto the invariants.
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : k ↦ (⟨ψ.symm ⟨_, htr c⟩, (hmem _).2 <| by
      rw [ψ.apply_symm_apply]; exact (hinv _).2 ⟨c, rfl⟩⟩ : H0 (AbsoluteGaloisGroup K) M))
    ⟨fun c c' h ↦ smul_two_smul_sub_scalar_trace_injective hd ?_, fun m ↦ ?_⟩)).symm
  · simpa only [AddEquiv.apply_symm_apply] using congrArg (fun m : H0 (AbsoluteGaloisGroup K) M ↦
      ((ψ m : LinearMap.ker (traceLinearMap (Fin 2) k k)) : Matrix (Fin 2) (Fin 2) k)) h
  · obtain ⟨c, hc⟩ := (hinv _).1 ((hmem m).1 m.property)
    exact ⟨c, Subtype.ext (ψ.injective (Subtype.ext (by simp [← hc])))⟩

/-- **The unramified line at a Taylor–Wiles place.** For `ρ` as in
`TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul` over a finite ring `k` and a
discrete `G_K`-module `M ≅ ad⁰ ρ`, the unramified subgroup `H¹_ur(K, M)` has as many elements as
`k`. -/
theorem natCard_unramifiedH1_eq_natCard_of_isUnit_discr [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] [Finite k] :
    Nat.card (unramifiedH1 K M) = Nat.card k := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  rw [natCard_unramifiedH1_eq_natCard_H0, natCard_H0_eq_natCard_of_isUnit_discr hc hI hφ hd hψ]

end Invariants

section Duality

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k} (hc : IsLocallyConstant ρ)
  (hI : ∀ g ∈ inertiaSubgroup K, ρ g ∈ Subgroup.center (GL (Fin 2) k))
  {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
  (hd : (ρ φ : Matrix (Fin 2) (Fin 2) k).discr ≠ 0) (h2 : (2 : k) ≠ 0)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

omit [Fact p.Prime] [Finite k] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- `M ≅ ad⁰ ρ` is killed by the characteristic `p` of `k`. -/
private theorem nsmul_eq_zero (e : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)) (m : M) :
    p • m = 0 := by
  rw [← e.map_eq_zero_iff, map_nsmul]
  exact Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero k p) _

include hc hI hφ hd h2 hψ

/-- **`H²` at a Taylor–Wiles place.** For `K` a nonarchimedean local field containing the `p`-th
roots of unity, `ρ` as in `TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul`
over a finite field `k` of characteristic `p` with `2 ≠ 0`, and `M ≅ ad⁰ ρ`, the group `H²(K, M)`
has as many elements as `k`. -/
theorem natCard_H2_eq_natCard_of_discr_ne_zero [HasEnoughRootsOfUnity K p] :
    Nat.card (H2 (AbsoluteGaloisGroup K) M) = Nat.card k := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have := hζ.neZero'
  let := ZMod.algebra k p
  -- Local duality gives `#H²(K, M) = #H⁰(K, Hom(M, μ_p))`, and the trace form gives
  -- `M ≅ Hom(M, μ_p)`.
  have hdual := adZeroKummerDual_bijective hψ hζ (by simpa using h2)
  rw [ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (p : K)).isUnit M
      (nsmul_eq_zero ψ),
    ← Nat.card_congr (Equiv.ofBijective _ (explicitCoeff0_bijective _ _ hdual)),
    natCard_H0_eq_natCard_of_isUnit_discr hc hI hφ (Ne.isUnit hd) hψ]

/-- **`H¹` at a Taylor–Wiles place.** For `K` a finite extension of `ℚ_ℓ` containing the `p`-th
roots of unity, `ρ` as in `TauCeti.forall_adZeroRepresentation_apply_eq_self_iff_exists_eq_smul`
over a finite field `k` of characteristic `p ≠ ℓ` with `2 ≠ 0`, and `M ≅ ad⁰ ρ`, the group
`H¹(K, M)` has `(#k) ^ 2` elements. With `#H⁰(K, M) = #k`, this is `dim H¹ - h⁰ = 1`. -/
theorem natCard_H1_eq_natCard_sq_of_discr_ne_zero (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] (hp : p.Coprime (ringChar 𝓀[K])) [HasEnoughRootsOfUnity K p] :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) = Nat.card k ^ 2 := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  have := charP_residueField K ℓ
  have hℓp : ¬ ℓ ∣ p := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 (ringChar.eq 𝓀[K] ℓ ▸ hp.symm)
  rw [ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd_of_nsmul_eq_zero ℓ hℓp M
      (nsmul_eq_zero ψ),
    natCard_H0_eq_natCard_of_isUnit_discr hc hI hφ (Ne.isUnit hd) hψ,
    natCard_H2_eq_natCard_of_discr_ne_zero hc hI hφ hd h2 hψ, sq]

end Duality

end TauCeti

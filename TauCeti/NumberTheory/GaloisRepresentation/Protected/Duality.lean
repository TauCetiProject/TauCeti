/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.AdZeroDual
public import TauCeti.NumberTheory.GaloisRepresentation.Protected.Tangent
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem

/-!
# Local duality at a protected place containing the `p`-th roots of unity

Let `K` be a nonarchimedean local field of residue characteristic `ℓ` (a finite extension of `ℚ_ℓ`
where exact annihilation and the Euler characteristic formula are used), let `k` be a finite field
of characteristic `p ≠ ℓ` in which `2 ≠ 0`, and let `ρ : G_K → GL₂(k)` be locally constant and
protected, that is, with nontrivial unipotent inertia image. Let `M` be a discrete `G_K`-module
identified with the trace-zero adjoint `ad⁰ ρ` by an equivariant additive isomorphism `ψ`, and let
`L_v ⊆ H¹(K, M)` be the tangent line of the unipotent-inertia condition: the classes of the cocycles
`c` whose first-order lift `(1 + ε c(τ)) ρ(τ)` still satisfies `(ρ(τ) - 1) ^ 2 = 0`, for a tame
generator `τ` of inertia.

When `K` contains the `p`-th roots of unity, `M` is isomorphic to its Kummer dual
`Hom(M, μ_p) = M^∨(1)`, through the trace form (`TauCeti.adZeroKummerDual`). This file proves:

* under any such identification the line `L_v` is its own annihilator for local Tate duality.
  Since `L_v = H¹_ur(K, M)` and an equivariant isomorphism preserves unramified classes, this is
  the exact annihilation of the unramified subgroups under local Tate duality.
* the local cohomology of `M` has `#H⁰(K, M) = #H²(K, M) = #k` and `#H¹(K, M) = (#k) ^ 2`, that is
  `h⁰ = h² = 1` and `h¹ = 2` over `k`. The invariants are counted in
  `MonoidHom.IsProtectedAt.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity`; local duality and the
  self-duality of `M` give `#H²(K, M) = #H⁰(K, Hom(M, μ_p)) = #H⁰(K, M)`, and Tate's local Euler
  characteristic formula gives `#H¹ = #H⁰ · #H²`.

## Main results

* `MonoidHom.IsProtectedAt.firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero`:
  `L_v` is its own annihilator under `M ≅ Hom(M, μ_p)`.
* `MonoidHom.IsProtectedAt.natCard_H2_eq_natCard` and
  `MonoidHom.IsProtectedAt.natCard_H1_eq_natCard_sq`: the sizes of `H²` and `H¹`; the size of `H⁰`
  is `MonoidHom.IsProtectedAt.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemmas 3.1 and 3.2.
* J. S. Milne, *Arithmetic Duality Theorems*, second edition, Theorems I.2.6 and I.2.8.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.ContCohomology
open scoped DualNumber ValuativeRel

namespace MonoidHom.IsProtectedAt

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
  (hp : p.Coprime (ringChar 𝓀[K])) (h2 : (2 : k) ≠ 0)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

omit [Fact p.Prime] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- `M ≅ ad⁰ ρ` is killed by the characteristic `p` of `k`. -/
private theorem nsmul_eq_zero (e : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)) (m : M) :
    p • m = 0 := by
  rw [← e.map_eq_zero_iff, map_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]

omit [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- The residue characteristic `ℓ` of a finite extension of `ℚ_ℓ` does not divide the order of
`M ≅ ad⁰ ρ`, since `M` is killed by `p ≠ ℓ`. -/
private theorem not_dvd_natCard (hp : p.Coprime (ringChar 𝓀[K]))
    (e : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)) (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] [Finite M] : ¬ ℓ ∣ Nat.card M := by
  have := charP_residueField K ℓ
  rw [ringChar.eq 𝓀[K] ℓ] at hp
  intro hdvd
  obtain ⟨m, hm⟩ := exists_prime_addOrderOf_dvd_card' ℓ hdvd
  have hℓp : ℓ ∣ p := hm ▸ addOrderOf_dvd_of_nsmul_eq_zero (nsmul_eq_zero e m)
  rw [(Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).1 hℓp,
    Nat.coprime_self] at hp
  exact (Fact.out : p.Prime).one_lt.ne' hp

include h hc hp h2 hψ

/-- **The tangent line at a protected place is its own annihilator** when `μ_p ⊂ K`. Let `K` be a
finite extension of `ℚ_ℓ`, let `ρ` be locally constant and protected over a field of
characteristic `p` prime to `ℓ` with `2 ≠ 0`, let `τ` be a tame generator and `M ≅ ad⁰ ρ`. For an
equivariant isomorphism `d : M ≅ Hom(M, μ_p)`, such as the trace-form duality
`TauCeti.adZeroKummerDual`, a cocycle `c` lies in the tangent line `L_v`, that is the first-order
lift `(1 + ε c(τ)) ρ(τ)` satisfies `(ρ(τ) - 1) ^ 2 = 0`, exactly when its image under `d` pairs to
zero under local Tate duality with every cocycle in `L_v`. -/
theorem firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero
    (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ] [Finite M] {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (d : M →+[AbsoluteGaloisGroup K] InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p))
    (hd : Function.Bijective d) (c : Z1 (AbsoluteGaloisGroup K) M) :
    ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
          Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 ↔
      ∀ c' : Z1 (AbsoluteGaloisGroup K) M,
        ((firstOrderMatrix (ρ τ) (ψ ((c' : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
            Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 →
          dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K p) c'
            (explicitCoeff1 (AbsoluteGaloisGroup K) M d continuous_of_discreteTopology c) = 0 := by
  have hLv := h.mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hc hp h2 hτ hψ
  rw [← hLv, ← d.explicitCoeff1_mem_unramifiedH1_iff hd,
    ClassFieldTheory.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero ℓ
      (not_dvd_natCard hp ψ ℓ) (nsmul_eq_zero ψ)]
  refine ⟨fun H c' hc' ↦ H _ ((hLv c').2 hc'), fun H x hx ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H c' => exact H c' ((hLv c').1 hx)

/-- **`H²` at a protected place when `μ_p ⊂ K`.** For `K` a nonarchimedean local field containing
the `p`-th roots of unity, `ρ` locally constant and protected over a finite field `k` of
characteristic `p` prime to the residue characteristic with `2 ≠ 0`, and `M ≅ ad⁰ ρ`, the group
`H²(K, M)` has `#k` elements. -/
theorem natCard_H2_eq_natCard [Finite k] [HasEnoughRootsOfUnity K p] :
    Nat.card (H2 (AbsoluteGaloisGroup K) M) = Nat.card k := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have := hζ.neZero'
  let := ZMod.algebra k p
  -- Local duality gives `#H²(K, M) = #H⁰(K, Hom(M, μ_p))`, and `M ≅ Hom(M, μ_p)`.
  have hd := adZeroKummerDual_bijective hψ hζ (by simpa using h2)
  rw [ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (p : K)).isUnit M
      (nsmul_eq_zero ψ),
    ← Nat.card_congr (Equiv.ofBijective _ (explicitCoeff0_bijective _ _ hd)),
    h.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity hc hp h2 hψ]

/-- **`H¹` at a protected place when `μ_p ⊂ K`.** For `K` a finite extension of `ℚ_ℓ` containing
the `p`-th roots of unity, `ρ` locally constant and protected over a finite field `k` of
characteristic `p` prime to `ℓ` with `2 ≠ 0`, and `M ≅ ad⁰ ρ`, the group `H¹(K, M)` has `(#k) ^ 2`
elements. -/
theorem natCard_H1_eq_natCard_sq (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ] [Finite k]
    [HasEnoughRootsOfUnity K p] :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) = Nat.card k ^ 2 := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  rw [ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd ℓ M
      (not_dvd_natCard hp ψ ℓ),
    h.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity hc hp h2 hψ,
    h.natCard_H2_eq_natCard hc hp h2 hψ, sq]

end MonoidHom.IsProtectedAt

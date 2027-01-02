/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.OfGL.TraceDual
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem

/-!
# The Kummer self-duality of `ad⁰ ρ` when `μ_p ⊂ K`

Let `K` be a field containing a primitive `p`-th root of unity `ζ`, let `k` be a finite field of
characteristic `p`, and let `ρ : G_K → GL_n(k)` be a representation with `n` nonzero in `k`. Let `M`
be a `G_K`-module identified with the trace-zero adjoint `ad⁰ ρ` by an equivariant additive
isomorphism `ψ`. Local and global Tate duality pair `M` with its Kummer dual
`Hom(M, μ_p) = M^∨(1)`. Since `G_K` acts trivially on `μ_p`, the trace form
`⟨X, Y⟩ = Tr_{k/𝔽_p} (tr (X Y))` followed by `i ↦ ζ ^ i` gives an equivariant isomorphism

```text
M ≅ Hom(M, μ_p),   m ↦ (m' ↦ ζ ^ ⟨ψ m, ψ m'⟩),
```

the identification `M(1) ≅ M` under which the cohomology of `ad⁰ ρ` is self-dual.

Over a nonarchimedean local field `K`, with `M` discrete, local duality and this self-duality give
`#H²(K, M) = #H⁰(K, Hom(M, μ_p)) = #H⁰(K, M)`, and when moreover `K` is a finite extension of `ℚ_ℓ`
with `ℓ ≠ p`, Tate's local Euler characteristic formula gives `#H¹(K, M) = #H⁰(K, M) ^ 2`. Only the
computation of `H⁰` then depends on `ρ`. Over any field `K` and any commutative ring `k`, `H⁰(K, M)`
consists of the `m` for which `ψ m` is invariant under `ad⁰ ρ`.

## Main definitions

* `TauCeti.adZeroKummerDual hψ hζ`: the equivariant map `M → Hom(M, μ_p)` above, defined for any
  commutative `ZMod p`-algebra `k`.

## Main results

* `TauCeti.adZeroKummerDual_smul`: it carries a scalar of `k` to the precomposition with that
  scalar.
* `TauCeti.adZeroKummerDual_bijective`: it is bijective when `k` is finite and `n` is nonzero in
  `k`.
* `TauCeti.mem_H0_iff_forall_adZeroRepresentation_apply_eq_self`: `m` lies in `H⁰(K, M)` exactly
  when `ad⁰ ρ` fixes `ψ m`.
* `TauCeti.isClosed_setOf_adZeroRepresentation_apply_eq_self`: when `G_K` acts
  continuously on `M`, for instance discrete, the elements of `G_K` fixing a given trace-zero matrix
  form a closed set.
* `TauCeti.natCard_H2_eq_natCard_H0_of_adZeroRepresentation`: `#H²(K, M) = #H⁰(K, M)` when `K` is a
  nonarchimedean local field containing the `p`-th roots of unity, `k` is finite of characteristic
  `p` and `n` is nonzero in `k`.
* `TauCeti.natCard_H1_eq_natCard_H0_sq_of_adZeroRepresentation`: `#H¹(K, M) = #H⁰(K, M) ^ 2` when
  moreover `K` is a finite extension of `ℚ_ℓ` with `ℓ ≠ p`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, second edition, Corollary I.2.3 and
  Theorem I.2.8.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] {p : ℕ} [NeZero p] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]

section Invariants

variable {k : Type*} [CommRing k] {ρ : Field.absoluteGaloisGroup K →* GL n k}
  {ψ : M ≃+ LinearMap.ker (traceLinearMap n k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

include hψ

/-- **`H⁰` of `ad⁰ ρ`.** For a `G_K`-module `M` identified with `ad⁰ ρ` by `ψ`, an element `m` lies
in `H⁰(K, M)` exactly when the trace-zero matrix `ψ m` is invariant under `ad⁰ ρ`. -/
theorem mem_H0_iff_forall_adZeroRepresentation_apply_eq_self (m : M) :
    m ∈ ContCohomology.H0 (AbsoluteGaloisGroup K) M ↔
      ∀ σ, adZeroRepresentation ρ σ (ψ m) = ψ m := by
  rw [FixedPoints.mem_addSubgroup, (absoluteGaloisGroupRestrictEquiv K).surjective.forall]
  exact forall_congr' fun σ ↦ by rw [← hψ, ψ.injective.eq_iff]

/-- For a `G_K`-module `M ≅ ad⁰ ρ` with continuous action on a `T₁` topology, for instance a
discrete one, the elements of `G_K` fixing a trace-zero matrix form a closed set, the preimage of
the stabilizer of a point of `M`. -/
theorem isClosed_setOf_adZeroRepresentation_apply_eq_self [TopologicalSpace M] [T1Space M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] (X : LinearMap.ker (traceLinearMap n k k)) :
    IsClosed {σ | adZeroRepresentation ρ σ X = X} := by
  obtain ⟨m, rfl⟩ := ψ.surjective X
  simp_rw [← hψ, ψ.injective.eq_iff]
  exact isClosed_singleton.preimage
    ((absoluteGaloisGroupRestrictEquiv K).continuous.smul (continuous_const (y := m)))

end Invariants

section CommRing

variable {k : Type*} [CommRing k] [Algebra (ZMod p) k] {ρ : Field.absoluteGaloisGroup K →* GL n k}
  {ψ : M ≃+ LinearMap.ker (traceLinearMap n k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
  {ζ : K} (hζ : IsPrimitiveRoot ζ p)

/-- **The trace-form Kummer duality of `ad⁰ ρ`.** For `K` containing a primitive `p`-th root of
unity `ζ` and a `G_K`-module `M` identified with `ad⁰ ρ` by `ψ`, the equivariant map
`M → Hom(M, μ_p)` sending `m` to `m' ↦ ζ ^ Tr_{k/𝔽_p} (tr (ψ m ψ m'))`. -/
def adZeroKummerDual :
    M →+[AbsoluteGaloisGroup K] InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p) where
  toFun m := InternalHom.of _ <| (hζ.kummerCoeffTrivialization.toAddEquiv.toAddMonoidHom.comp
    (adZeroTraceDual p (ψ m))).comp ψ.toAddMonoidHom
  map_zero' := by ext; simp
  map_add' m m' := by ext; simp
  map_smul' σ m := by
    obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv K).surjective σ
    ext m'
    -- `G_K` acts trivially on `μ_p`, and the trace form is invariant under `ad⁰ ρ`.
    have hinv : ψ ((absoluteGaloisGroupRestrictEquiv K σ)⁻¹ • m') =
        adZeroRepresentation ρ σ⁻¹ (ψ m') := by rw [← map_inv, hψ]
    rw [InternalHom.toAddMonoidHom_smul, homAction_apply, smul_kummerCoeff_eq_self hζ]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      MonoidHom.id_apply, hψ, hinv,
      adZeroTraceDual_adZeroRepresentation_eq_adZeroTraceDual_adZeroRepresentation_inv]

@[simp]
theorem adZeroKummerDual_apply (m m' : M) :
    (adZeroKummerDual hψ hζ m).toAddMonoidHom m' =
      hζ.kummerCoeffTrivialization (adZeroTraceDual p (ψ m) (ψ m')) :=
  (rfl)

/-- **The Kummer duality carries scalars to their transposes.** When `M` is a `k`-module identified
with `ad⁰ ρ` by a `k`-linear `ψ`, the image of `a • m` in `Hom(M, μ_p)` is the image of `m`
precomposed with multiplication by `a`, since `tr (a X Y) = tr (X a Y)`. -/
@[simp]
theorem adZeroKummerDual_smul [Module k M] [SMulCommClass k (AbsoluteGaloisGroup K) M]
    {ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap n k k)}
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ.toAddEquiv (absoluteGaloisGroupRestrictEquiv K σ • m) =
        adZeroRepresentation ρ σ (ψ.toAddEquiv m)) (a : k) (m : M) :
    adZeroKummerDual hψ hζ (a • m) = InternalHom.precomp (AbsoluteGaloisGroup K)
      (SMulCommClass.toDistribMulActionHom (AbsoluteGaloisGroup K) M a)
        (adZeroKummerDual hψ hζ m) := by
  ext m'
  simp [InternalHom.toAddMonoidHom_precomp]

end CommRing

section Field

variable {k : Type*} [Field k] [Algebra (ZMod p) k] {ρ : Field.absoluteGaloisGroup K →* GL n k}
  {ψ : M ≃+ LinearMap.ker (traceLinearMap n k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
  {ζ : K} (hζ : IsPrimitiveRoot ζ p)

/-- **`ad⁰ ρ` is Kummer self-dual when `μ_p ⊂ K`.** For a finite field `k` of characteristic `p`
and a matrix size `n` nonzero in `k`, the trace-form Kummer duality `M → Hom(M, μ_p)` is
bijective. -/
theorem adZeroKummerDual_bijective [Fact p.Prime] [Finite k] (hn : (Fintype.card n : k) ≠ 0) :
    Function.Bijective (adZeroKummerDual hψ hζ) := by
  -- Read through `ψ` and `ZMod p ≃ μ_p`, the pairing is the perfect trace form on `ad⁰`.
  have h : Function.Bijective ((InternalHom.toAddMonoidHomAddEquiv (AbsoluteGaloisGroup K) M
      (KummerCoeff K p)).toAddMonoidHom.comp (adZeroKummerDual hψ hζ).toAddMonoidHom) :=
    AddMonoidHom.bijective_of_bijective_pairing (adZeroTraceDual p) _ ψ.toAddMonoidHom
      ψ.toAddMonoidHom hζ.kummerCoeffTrivialization.toAddEquiv.toAddMonoidHom ψ.bijective
      ψ.bijective hζ.kummerCoeffTrivialization.bijective (adZeroTraceDual_bijective p hn)
      fun m m' ↦ by simp
  exact (Function.Bijective.of_comp_iff' (InternalHom.toAddMonoidHomAddEquiv _ _ _).bijective _).1 h

end Field

end TauCeti

/-! ### The local cohomology of `ad⁰ ρ` -/

open scoped ValuativeRel

namespace TauCeti

open ContCohomology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {n : Type*} [Fintype n] [DecidableEq n]
  {k : Type*} [Field k] [Finite k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL n k}
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap n k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
  (hn : (Fintype.card n : k) ≠ 0)

include hψ hn

/-- **`H²` of `ad⁰ ρ` over a local field containing `μ_p`.** For `K` a nonarchimedean local field
containing the `p`-th roots of unity, a finite field `k` of characteristic `p`, a matrix size `n`
nonzero in `k` and a discrete `G_K`-module `M ≅ ad⁰ ρ`, the groups `H²(K, M)` and `H⁰(K, M)` have
the same size: local duality gives `#H²(K, M) = #H⁰(K, Hom(M, μ_p))`, and the trace form gives
`M ≅ Hom(M, μ_p)`. -/
theorem natCard_H2_eq_natCard_H0_of_adZeroRepresentation [HasEnoughRootsOfUnity K p] :
    Nat.card (H2 (AbsoluteGaloisGroup K) M) = Nat.card (H0 (AbsoluteGaloisGroup K) M) := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have := hζ.neZero'
  let := ZMod.algebra k p
  rw [ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (p : K)).isUnit M
      (Module.nsmul_eq_zero_of_natCast_eq_zero_of_injective (CharP.cast_eq_zero k p)
        (f := ψ.toAddMonoidHom) ψ.injective),
    ← Nat.card_congr (Equiv.ofBijective _
      (explicitCoeff0_bijective _ _ (adZeroKummerDual_bijective hψ hζ hn)))]

/-- **`H¹` of `ad⁰ ρ` over a finite extension of `ℚ_ℓ` containing `μ_p`.** For `K` a finite
extension of `ℚ_ℓ` containing the `p`-th roots of unity, a finite field `k` of characteristic `p`
prime to `ℓ`, a matrix size `n` nonzero in `k` and a discrete `G_K`-module `M ≅ ad⁰ ρ`, the group
`H¹(K, M)` has `#H⁰(K, M) ^ 2` elements, by Tate's local Euler characteristic formula and
`TauCeti.natCard_H2_eq_natCard_H0_of_adZeroRepresentation`. -/
theorem natCard_H1_eq_natCard_H0_sq_of_adZeroRepresentation (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] (hp : p.Coprime (ringChar 𝓀[K])) [HasEnoughRootsOfUnity K p] :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) = Nat.card (H0 (AbsoluteGaloisGroup K) M) ^ 2 := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  have := charP_residueField K ℓ
  have hℓp : ¬ ℓ ∣ p := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 (ringChar.eq 𝓀[K] ℓ ▸ hp.symm)
  rw [ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd_of_nsmul_eq_zero ℓ hℓp M
      (Module.nsmul_eq_zero_of_natCast_eq_zero_of_injective (CharP.cast_eq_zero k p)
        (f := ψ.toAddMonoidHom) ψ.injective),
    natCard_H2_eq_natCard_H0_of_adZeroRepresentation hψ hn, sq]

end TauCeti

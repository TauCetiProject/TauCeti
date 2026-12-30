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
import TauCeti.Algebra.Group.Hom.Instances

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

## Main definitions

* `TauCeti.adZeroKummerDual hψ hζ`: the equivariant map `M → Hom(M, μ_p)` above, defined for any
  commutative `ZMod p`-algebra `k`.

## Main results

* `TauCeti.adZeroKummerDual_smul`: it carries a scalar of `k` to the precomposition with that
  scalar.
* `TauCeti.adZeroKummerDual_bijective`: it is bijective when `k` is finite and `n` is nonzero in
  `k`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] {p : ℕ} [NeZero p] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]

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

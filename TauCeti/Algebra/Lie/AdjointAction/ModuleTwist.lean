/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Twisting a module by an inner automorphism

Let `M` be a module over a Lie algebra `L` and `g` an automorphism of `L`. The twist `M^g` of `M`
is the same vector space with the action `x · m = ⁅g x, m⁆`. A linear isomorphism `T : M ≃ M` is an
isomorphism of Lie modules `M → M^g` exactly when it intertwines the two actions,

`T ⁅x, m⁆ = ⁅g x, T m⁆` for all `x ∈ L` and `m ∈ M`.

This file proves that such an intertwiner exists for every inner automorphism `g ∈ Int(L)`
(`TauCeti.intLieAlgebra`), provided every ad-nilpotent element of `L` acts nilpotently on `M`: so
twisting by an inner automorphism does not change the isomorphism class of the module. For a
generator `g = exp (ad x)` the intertwiner is the exponential `exp ρ(x)` of the action of `x`,
because conjugation by `exp ρ(x)` in `End(M)` is `exp (ad ρ(x))` and a representation carries
`exp (ad x)` to `exp (ad ρ(x))`; products and inverses of generators are handled by composing and
inverting intertwiners.

The nilpotence hypothesis holds on every finite-dimensional module over a Lie algebra with
nondegenerate Killing form in characteristic zero
(`TauCeti.isNilpotent_toEnd_of_isNilpotent_ad`). It is not automatic: for an abelian `L` every
element is ad-nilpotent, while it may act on `M` invertibly; there `Int(L)` is trivial, and the
conclusion holds for that reason.

Inner invariance is what makes data read off from modules, such as the dimensions of weight
filtrations of `sl₂` triples, invariant under `Int(L)`-conjugacy.

## Main results

* `TauCeti.toEnd_expAd_apply`: the action of `exp (ad x) y` on `M` is the action of `y` conjugated
  by `exp ρ(x)`.
* `TauCeti.exp_toEnd_apply_lie`: `exp ρ(x)` intertwines `exp (ad x)` with the identity of `M`.
* `TauCeti.exists_intertwiner_of_mem_intLieAlgebra`: an inner automorphism `g` of `L` is
  intertwined with the identity of `M` by some linear automorphism `T` of `M`, that is,
  `T ⁅x, m⁆ = ⁅g x, T m⁆`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Appendix, Lemma 10.9, where the inner invariance of modules is used to
  compare filtrations attached to conjugate `sl₂` triples.
* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §2.3,
  where `exp (ad x)` is identified with conjugation by `exp x` in an associative algebra.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable {K L M : Type*} [CommRing K] [Algebra ℚ K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

-- Endomorphism algebras carry the associative commutator bracket locally.
attribute [local instance 100] LieRing.ofAssociativeRing

section Generator

-- The exponential series in `End(M)` uses `ℚ`-scalars on `M`. An additive group carries at most one
-- `ℚ`-module structure, and over a `ℚ`-algebra `K` one is `Module.compHom M (algebraMap ℚ K)`.
variable [Module ℚ M]

/-- **A representation carries `exp (ad x)` to conjugation by `exp ρ(x)`.** If `x` is ad-nilpotent
and acts nilpotently on `M`, then the action of `exp (ad x) y` on `M` is the action of `y`
conjugated by the exponential of the action of `x`. -/
theorem toEnd_expAd_apply {x : L} (hx : IsNilpotent (ad K L x))
    (hxM : IsNilpotent (toEnd K L M x)) (y : L) :
    toEnd K L M (expAd x hx.exists_pow_apply_eq_zero y) =
      IsNilpotent.exp (toEnd K L M x) * toEnd K L M y * IsNilpotent.exp (-toEnd K L M x) := by
  -- `ρ (exp (ad x) y) = exp (ad ρ(x)) ρ(y)`, which is conjugation by `exp ρ(x)` in `End(M)`
  rw [(toEnd K L M).map_expAd hx.exists_pow_apply_eq_zero
    (ad_nilpotent_of_nilpotent (R := K) hxM).exists_pow_apply_eq_zero,
    expAd_apply_eq_exp_mul_exp_neg (K := K) hxM]

/-- **The exponential of the action of `x` intertwines `exp (ad x)`.** If `x` is ad-nilpotent and
acts nilpotently on `M`, then `exp ρ(x) ⁅y, m⁆ = ⁅exp (ad x) y, exp ρ(x) m⁆`, so `exp ρ(x)` is an
isomorphism of Lie modules from `M` to its twist by `exp (ad x)`. -/
theorem exp_toEnd_apply_lie {x : L} (hx : IsNilpotent (ad K L x))
    (hxM : IsNilpotent (toEnd K L M x)) (y : L) (m : M) :
    IsNilpotent.exp (toEnd K L M x) ⁅y, m⁆ =
      ⁅expAd x hx.exists_pow_apply_eq_zero y, IsNilpotent.exp (toEnd K L M x) m⁆ := by
  -- apply `toEnd_expAd_apply` to `exp ρ(x) m` and cancel `exp (-ρ(x)) * exp ρ(x) = 1`
  have key := congrArg (fun A : Module.End K M ↦ A (IsNilpotent.exp (toEnd K L M x) m))
    (toEnd_expAd_apply hx hxM y)
  simp only [toEnd_apply_apply, mul_apply_eq_comp] at key
  rw [← mul_apply_eq_comp (IsNilpotent.exp _), ← coe_inv_nilpotentExpUnit hxM,
    ← coe_nilpotentExpUnit hxM, Units.inv_mul, one_apply_eq_self, coe_nilpotentExpUnit] at key
  exact key.symm

end Generator

/-- **Inner automorphisms are realised on modules.** If every ad-nilpotent element of `L` acts
nilpotently on `M`, then for every `g ∈ Int(L)` some linear automorphism `T` of `M` intertwines `g`
with the identity: `T ⁅x, m⁆ = ⁅g x, T m⁆`. Equivalently, `T` is an isomorphism of Lie modules from
`M` to its twist by `g`, on which `x` acts as `g x` does on `M`.

On a finite-dimensional module over a Lie algebra with nondegenerate Killing form in
characteristic zero, the hypothesis is `TauCeti.isNilpotent_toEnd_of_isNilpotent_ad`. -/
theorem exists_intertwiner_of_mem_intLieAlgebra
    (hM : ∀ x : L, IsNilpotent (ad K L x) → IsNilpotent (toEnd K L M x))
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ intLieAlgebra K L) :
    ∃ T : M ≃ₗ[K] M, ∀ (x : L) (m : M), T ⁅x, m⁆ = ⁅g • x, T m⁆ := by
  -- the elements of `GL(L)` intertwined with the identity of `M` form a subgroup
  let G : Subgroup (LinearMap.GeneralLinearGroup K L) :=
    { carrier := {g | ∃ T : M ≃ₗ[K] M, ∀ (x : L) (m : M), T ⁅x, m⁆ = ⁅g • x, T m⁆}
      one_mem' := ⟨LinearEquiv.refl K M, fun x m ↦ by simp⟩
      mul_mem' := fun ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ ↦
        ⟨T₂.trans T₁, fun x m ↦ by simp [hT₁, hT₂, mul_smul]⟩
      inv_mem' := fun {g} ⟨T, hT⟩ ↦ ⟨T.symm, fun x m ↦ by
        rw [LinearEquiv.symm_apply_eq, hT, smul_inv_smul, LinearEquiv.apply_symm_apply]⟩ }
  -- and it contains every generator `exp (ad x)` of `Int(L)`
  refine (intLieAlgebra_le_iff (G := G)).mpr (fun x hx ↦ ?_) hg
  -- for a generator the intertwiner is the unit `exp ρ(x)`, which needs `ℚ`-scalars on `M`
  let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv (nilpotentExpUnit (hM x hx)),
    fun y m ↦ by simpa using exp_toEnd_apply_lie hx (hM x hx) y m⟩

end TauCeti

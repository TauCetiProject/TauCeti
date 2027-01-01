/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Coordinate
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Cocharacter.Norm
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.RingTheory.TotallySplit

/-!
# Rational points of a torus are Zariski dense

Let `T` be a torus over an infinite field `k`. Then `T(k)` is Zariski dense in `T`: a function on
`T` that vanishes at every `k`-point is zero. The torus need not be split, and `k` need not be
perfect.

The torus splits over a finite Galois extension `E / k`. The norm of a cocharacter
`μ : 𝔾ₘ → T_E` is a homomorphism `Res_{E/k} 𝔾ₘ → T` over `k`, and `μ` factors over `E` through its
base change. The torus `Res_{E/k} 𝔾ₘ` is an open subscheme of an affine space, so its rational
points are dense because `k` is infinite. Hence a function `x` on `T` that vanishes on `T(k)`
vanishes on the image of the norm, and therefore on the image of every `μ`. The cocharacters of the
split torus `T_E` together detect all functions on it, so `x = 0`.

As in `TauCeti.HopfIdeal.vanishingIdeal_eq_bot_iff`, density is expressed by
`vanishingIdeal ⊤ = ⊥`.

## Main results

* `TauCeti.torusCommHopfAlgProperty.vanishingIdeal_top_eq_bot`: the rational points of a torus over
  an infinite field are Zariski dense.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Corollary 18.3 (density for reductive
  groups).
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), §2.1.
-/

public section

open CategoryTheory WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti

universe u

/-- **The rational points of a torus are Zariski dense**, over every infinite field. -/
theorem torusCommHopfAlgProperty.vanishingIdeal_top_eq_bot {k : Type u} [Field k] [Infinite k]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T) :
    HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (T →ₐ[k] k))) = ⊥ := by
  rw [HopfIdeal.vanishingIdeal_top_eq_bot_iff]
  intro x hx
  have := hT.isCocomm k T
  obtain ⟨E, hE⟩ := hT.exists_finiteGalois_split
  rw [splitTorusCommHopfAlgProperty_iff] at hE
  obtain ⟨n, ⟨i⟩⟩ := hE
  -- Every cocharacter `μ` of `T_E` factors through the norm `ν : Res_{E/k} 𝔾ₘ → T` of `μ`, whose
  -- pullback kills `x` because the rational points of `Res_{E/k} 𝔾ₘ` are dense.
  have key (μ : E ⊗[k] T →ₐc[E] E[T;T⁻¹]) : μ (1 ⊗ₜ x) = 0 := by
    have : Algebra.IsInvariant k E (E ≃ₐ[k] E) := (IsGaloisGroup.of_isGalois k E).isInvariant
    have := Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits k E E
      fun x ↦ IsGalois.splits k x
    have hμ (σ : E ≃ₐ[k] E) (hσ : σ • AlgHom.id k E = AlgHom.id k E) :
        μ.scalarConjCocharacter σ = μ := by
      obtain rfl : σ = 1 := AlgEquiv.ext fun y ↦ by simpa using DFunLike.congr_fun hσ y
      exact BialgHom.scalarConjCocharacter_one μ
    let ν := Algebra.WeilRestriction.cocharacterNorm (AlgHom.id k E) μ hμ
    have hν : ν x = 0 := Algebra.WeilRestriction.eq_of_forall_algHom_apply_eq fun g ↦ by
      simpa using hx (g.comp ν.toAlgHom)
    have h := DFunLike.congr_fun
      (Algebra.WeilRestriction.multiplicativeGroupCocharacter_comp_map_cocharacterNorm
        (AlgHom.id k E) μ hμ) (1 ⊗ₜ x)
    rw [← h, BialgHom.comp_apply, Bialgebra.TensorProduct.map_tmul, hν, TensorProduct.tmul_zero,
      map_zero]
  let e := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i)
  let π : E ⊗[k] T →ₐc[E] MonoidAlgebra E (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :=
    e.symm.toBialgHom
  have hπ : Function.Injective π := by
    rw [BialgEquiv.coe_toBialgHom]
    exact e.symm.injective
  refine Algebra.TensorProduct.includeRight_injective (R := k) (A := E) (B := T)
    (algebraMap k E).injective ?_
  rw [map_zero, Algebra.TensorProduct.includeRight_apply]
  refine hπ ?_
  refine BialgHom.eq_of_forall_cocharacter_id_apply_eq
    (X := Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) (fun χ hχ ↦ ?_) fun ψ ↦ ?_
  · exact Multiplicative.toAdd.injective
      (SplitTorus.eq_zero_of_forall_pairing_eq_zero (m := χ.toAdd) (by simpa using hχ))
  · rw [← BialgHom.comp_apply, BialgHom.cocharacter_id_comp, key, map_zero, map_zero]

end TauCeti

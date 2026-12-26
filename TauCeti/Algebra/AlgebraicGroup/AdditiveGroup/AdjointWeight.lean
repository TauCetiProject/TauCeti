/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential

/-!
# The weight of the differential of a homomorphism from the additive group

Let `G` be an affine group scheme over a commutative ring `R` whose cotangent space at the identity
is finite projective. Let `π : D(X) → G` be a homomorphism from a diagonalizable group, let `α` be
a character of `D(X)`, and let `x : 𝔾ₐ → G` be a homomorphism with `π(t) x(a) π(t)⁻¹ = x(α(t) a)`.
Then the differential of `x` maps `Lie 𝔾ₐ` into the weight space of `α` on `Lie G`. If `x` is a
closed immersion and the weight space is an invertible `R`-module, then the image is the whole
weight space.

For a root `α` of a split reductive group the weight space is the root space, which is invertible.
So the Lie algebra of a root group parametrized by `x` is the root space. The hypotheses together
force the weight space to be free of rank one, since the differential of `x` is then an isomorphism
from `Lie 𝔾ₐ` onto it. A root group whose root space is a nontrivial line bundle has such a
parametrization only locally on the base.

The proof uses dual numbers: the point `x(ε c)` represents `c` times the image of the unit tangent
vector, and `t x(ε c) t⁻¹ = x(ε α(t) c)` for the universal point `t` of `D(X)`.

## Main results

* `BialgHom.HasConjugationWeight.range_dualCotangentMap_le`: **the differential of a homomorphism
  `𝔾ₐ → G` of weight `α` has its image in the weight space of `α`**.
* `BialgHom.HasConjugationWeight.range_dualCotangentMap_eq`: the image is the whole weight space if
  this is invertible and `x` induces a surjection on cotangent spaces.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 4.1.1 and Theorem 4.1.4 (root spaces and
  root groups).
-/

public section

open TauCeti TauCeti.AdditiveGroup WithConv

universe u v w

namespace BialgHom.HasConjugationWeight

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R X} {x : H →ₐc[R] SymmetricAlgebra R R} {α : X}

/-- If a diagonalizable group acts on a homomorphism `x : 𝔾ₐ → G` through the character `α`, then
the image of the differential of `x` lies in the weight space of `α` on `Lie G`. -/
theorem range_dualCotangentMap_le (hx : x.HasConjugationWeight π α) :
    LinearMap.range (Derivation.dualCotangentMap x) ≤ Derivation.adjointWeightSpace π α := by
  rintro _ ⟨y, rfl⟩
  let K := MonoidAlgebra R X
  let s : K := MonoidAlgebra.single α 1
  let e := gaTangentLinearEquiv (R := R) (B := K)
  obtain ⟨c, hc⟩ := e.symm.surjective
    (Derivation.mapValue (Algebra.ofId R K) (Derivation.cotangentLinearEquiv (B := R) y))
  have hs : s • derivationComp (B := K) x (e.symm c) =
      derivationComp (B := K) x (e.symm (s * c)) := by
    rw [derivationComp_eq_smul, derivationComp_eq_smul x (e.symm (s * c)),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, smul_smul]
  rw [Derivation.mem_adjointWeightSpace_iff_adDerivation,
    Derivation.cotangentLinearEquiv_dualCotangentMap, Derivation.mapValue_derivationComp, ← hc, hs]
  -- Compare the dual-number points of the two tangent vectors. For the universal point `t` of
  -- `D(X)` these are `t x(ε c) t⁻¹` and `x(ε α(t) c)`.
  apply Derivation.dualNumberPoint_injective
  have hπ : AlgHom.mapValue (TrivSqZeroExt.inlAlgHom R K K) (toConv π.toAlgHom) =
      π.mapDomain (toConv (TrivSqZeroExt.inlAlgHom R K K)) := by
    rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv]
  have hx' := hx.mapDomain_mul_mapDomain (toConv (TrivSqZeroExt.inlAlgHom R K K))
    (TrivSqZeroExt.inr c)
  rw [ofConv_toConv, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.inl_mul_inr, smul_eq_mul] at hx'
  simp only [← dualNumberPoint_gaTangentLinearEquiv_symm, Derivation.mapDomain_dualNumberPoint,
    ← hπ] at hx'
  rw [Derivation.mapValue_inlAlgHom_mul_dualNumberPoint,
    ← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm] at hx'
  exact (Group.isUnit _).mul_right_cancel hx'

/-- Let a diagonalizable group act on a homomorphism `x : 𝔾ₐ → G` through the character `α`, and
suppose that `x` induces a surjection on cotangent spaces, for instance that `x` is a closed
immersion. If the weight space of `α` on `Lie G` is an invertible module, then it is the image of
the differential of `x`. -/
theorem range_dualCotangentMap_eq [Module.Invertible R (Derivation.adjointWeightSpace π α)]
    (hx : x.HasConjugationWeight π α)
    (hxs : Function.Surjective (Bialgebra.cotangentSpaceMap x)) :
    LinearMap.range (Derivation.dualCotangentMap x) = Derivation.adjointWeightSpace π α := by
  have hmem (y) : Derivation.dualCotangentMap x y ∈ Derivation.adjointWeightSpace π α :=
    hx.range_dualCotangentMap_le (LinearMap.mem_range_self _ y)
  -- Evaluate tangent vectors of `G` at a cotangent vector `ξ` that restricts to the coordinate of
  -- `𝔾ₐ`. This maps the image of `Lie 𝔾ₐ`, and hence the weight space, onto `R`.
  obtain ⟨ξ, hξ⟩ := hxs (Bialgebra.cotangentMap R _ (SymmetricAlgebra.ι R R 1))
  have hex (c : R) : ∃ y, Derivation.dualCotangentMap x y ξ = c :=
    ⟨(Derivation.cotangentLinearEquiv (B := R)).symm (gaTangentLinearEquiv.symm c), by
      rw [Derivation.dualCotangentMap_eq_dualMap, LinearMap.dualMap_apply, hξ,
        ← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply,
        ← gaTangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]⟩
  let f := Module.Dual.eval R _ ξ ∘ₗ (Derivation.adjointWeightSpace π α).subtype
  have hf (w) : f w = w.val ξ := by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Dual.eval_apply]
  have hsurj : Function.Surjective f := fun c ↦
    (hex c).imp' (fun y ↦ ⟨_, hmem y⟩) fun _ hy ↦ (hf _).trans hy
  refine hx.range_dualCotangentMap_le.antisymm fun w hw ↦ ?_
  obtain ⟨y, hy⟩ := hex (w ξ)
  -- An invertible module maps onto `R` only by isomorphisms.
  exact ⟨y, congrArg Subtype.val <| (Module.Invertible.bijective_of_surjective hsurj).injective
    (a₁ := ⟨_, hmem y⟩) (a₂ := ⟨w, hw⟩) (by rw [hf, hf, hy])⟩

end BialgHom.HasConjugationWeight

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
import TauCeti.Algebra.AlgebraicGroup.Distribution.FirstOrder
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic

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

In characteristic `p` a homomorphism `x : 𝔾ₐ → G` is in general not determined by its differential:
for `G = 𝔾ₐ` the Frobenius has differential zero. If `x` and `x'` have the same weight `α` and the
same differential, let `n ≥ 2` be the smallest degree in which their coefficients `γₙ ∘ x` and
`γₙ ∘ x'` differ. The difference of these two functionals is a tangent vector of `G` of weight `αⁿ`.
Hence `x = x'` if no `αⁿ` with `n ≥ 2` is a weight of `D(X)` on `Lie G`, for instance if `α` is a
root of a split reductive group over a base with connected spectrum.

## Main results

* `BialgHom.HasConjugationWeight.range_dualCotangentMap_le`: **the differential of a homomorphism
  `𝔾ₐ → G` of weight `α` has its image in the weight space of `α`**.
* `BialgHom.HasConjugationWeight.range_dualCotangentMap_eq`: the image is the whole weight space if
  this is invertible and `x` induces a surjection on cotangent spaces.
* `BialgHom.mem_adjointWeightSpace_of_convPrecomp`: a criterion for a tangent vector to have weight
  `β`, in the convolution algebra of linear functionals on the coordinate ring.
* `BialgHom.exists_dual_cotangentMap_eq_coeff_sub`: the first difference of the coefficients of two
  homomorphisms `𝔾ₐ → G` is a tangent vector.
* `BialgHom.HasConjugationWeight.eq_of_coeff_one`: **two homomorphisms `𝔾ₐ → G` of weight `α` with
  the same differential are equal if no `αⁿ` with `n ≥ 2` is a weight on `Lie G`**.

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
  rw [BialgHom.mem_adjointWeightSpace_iff_adDerivation,
    Derivation.cotangentLinearEquiv_dualCotangentMap, Derivation.mapValue_derivationComp, ← hc, hs]
  -- Compare the dual-number points of the two tangent vectors. For the universal point `t` of
  -- `D(X)` these are `t x(ε c) t⁻¹` and `x(ε α(t) c)`.
  apply Derivation.dualNumberPoint_injective
  have hx' := hx.mapDomain_mul_mapDomain (toConv (TrivSqZeroExt.inlAlgHom R K K))
    (TrivSqZeroExt.inr c)
  rw [ofConv_toConv, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.inl_mul_inr, smul_eq_mul] at hx'
  simp only [← dualNumberPoint_gaTangentLinearEquiv_symm, Derivation.mapDomain_dualNumberPoint,
    BialgHom.mapDomain_toConv π] at hx'
  rw [WithConv.mapValue_inlAlgHom_mul_dualNumberPoint,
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
        cotangentLinearEquiv_symm_gaTangentLinearEquiv_symm_apply_cotangentMap]
      rw [← pow_one (SymmetricAlgebra.ι R R 1), coeff_pow, ite_eq_left rfl, one_smul]⟩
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

namespace BialgHom

section Weight

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R X}

/-- **Weights of tangent vectors in the convolution algebra.** Regard a tangent vector `D` of `G` as
a linear functional on the coordinate ring. If `φ * D = D * (β · φ)` for all linear functionals `φ`
on `R[X]`, pulled back to the coordinate ring of `G`, then `D` has weight `β`. Here `β · φ` is `φ`
precomposed with multiplication by `β`. -/
theorem mem_adjointWeightSpace_of_convPrecomp (β : X)
    (D : Module.Dual R (Bialgebra.CotangentSpace R H))
    (h : ∀ φ : MonoidAlgebra R X →ₗ[R] R,
      π.toCoalgHom.convPrecomp (toConv φ) * toConv (D ∘ₗ Bialgebra.cotangentMap R H) =
        toConv (D ∘ₗ Bialgebra.cotangentMap R H) * π.toCoalgHom.convPrecomp
          (toConv (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single β (1 : R))))) :
    D ∈ Derivation.adjointWeightSpace π β := by
  -- The values of the tangent vector `D`, extended to `R[X]`.
  have hE (a : H) : Bialgebra.CounitAlgebra.algEquivSelf R H (MonoidAlgebra R X)
      (Derivation.mapValue (Algebra.ofId R _) (Derivation.cotangentLinearEquiv D) a) =
        algebraMap R _ (D (Bialgebra.cotangentMap R H a)) := by
    rw [Derivation.mapValue_cotangentLinearEquiv,
      Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Algebra.ofId_apply]
  rw [BialgHom.mem_adjointWeightSpace_iff_adDerivation,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, ← Derivation.zero_pointGauge,
    Derivation.pointGauge_eq_iff]
  rw [Derivation.coe_zero_linearMap, LinearMap.zero_comp, toConv_zero, eq_comm, sub_eq_zero]
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  let r := Coalgebra.Repr.arbitrary R a
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, ← r.eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    BialgHom.coe_toAlgHom, algEquivSelf_derivation_smul_apply]
  simp only [hE, mul_comm (π _) (algebraMap R _ _), mul_comm (MonoidAlgebra.single _ _)
    (algebraMap R _ _), ← Algebra.smul_def, smul_mul_assoc]
  -- Compare the coefficients of every character `m`.
  ext m
  have h := LinearMap.congr_fun (congrArg WithConv.ofConv (h (Comodule.monoidCoeff R X m))) a
  simp only [LinearMap.convMul_apply, ← r.eq, map_sum, TensorProduct.map_tmul,
    LinearMap.mul'_apply, CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
    LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom, LinearMap.mulLeft_apply] at h
  simpa only [← Comodule.monoidCoeff_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using h

end Weight

section Coefficients

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {x x' : H →ₐc[R] SymmetricAlgebra R R}

/-- **The first difference of two homomorphisms `𝔾ₐ → G` is a tangent vector.** If the coefficients
of `x` and `x'` agree in all degrees less than `n`, then the difference of their coefficients in
degree `n` comes from a linear functional on the cotangent space of `G`. -/
theorem exists_dual_cotangentMap_eq_coeff_sub {n : ℕ}
    (h : ∀ m < n, ∀ a, coeff R m (x a) = coeff R m (x' a)) :
    ∃ D : Module.Dual R (Bialgebra.CotangentSpace R H), D ∘ₗ Bialgebra.cotangentMap R H =
      coeff R n ∘ₗ x.toCoalgHom.toLinearMap - coeff R n ∘ₗ x'.toCoalgHom.toLinearMap := by
  set δ : H →ₗ[R] R :=
    coeff R n ∘ₗ x.toCoalgHom.toLinearMap - coeff R n ∘ₗ x'.toCoalgHom.toLinearMap
  have hδ (a : H) : δ a = coeff R n (x a) - coeff R n (x' a) := rfl
  have h₀ (z : H →ₐc[R] SymmetricAlgebra R R) (a : H) :
      coeff R 0 (z a) = Coalgebra.counit (R := R) a := by
    rw [coeff_zero_eq_counit, CoalgHomClass.counit_comp_apply]
  obtain rfl | hn := eq_or_ne n 0
  · -- In degree zero both coefficients are the counit.
    exact ⟨0, LinearMap.ext fun a ↦ by rw [LinearMap.zero_comp, hδ, h₀, h₀, sub_self]; rfl⟩
  -- Only the two extreme terms of the product rule for coefficients differ.
  have hmul (a b : H) : δ (a * b) =
      Coalgebra.counit (R := R) a * δ b + Coalgebra.counit (R := R) b * δ a := by
    rw [hδ, hδ, hδ, map_mul x, map_mul x', coeff_mul, coeff_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (s₁ := {(0, n), (n, 0)}), Finset.sum_pair (by simp [hn.symm])]
    · simp only [h₀]
      ring
    · simp [Finset.insert_subset_iff]
    · rintro ⟨i, j⟩ hij hne
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, not_or, not_and] at hij hne
      rw [h i (by lia), h j (by lia), sub_self]
  have h₁ : δ 1 = 0 := by rw [hδ, map_one x, map_one x', sub_self]
  have hmem : toConv δ ∈ Bialgebra.distributions R H 1 :=
    Bialgebra.mem_distributions_one_iff.mpr fun a b ↦ by
      simp only [h₁, hmul]
      ring
  exact ⟨(Bialgebra.distributionsOneEquiv R H ⟨_, hmem⟩).snd, LinearMap.ext fun a ↦ by
    rw [LinearMap.comp_apply, Bialgebra.snd_distributionsOneEquiv_cotangentMap, ofConv_toConv, h₁,
      mul_zero, sub_zero]⟩

/-- **A homomorphism from `𝔾ₐ` is determined by its weight and its differential**, if the higher
powers of the weight do not occur in `Lie G`. Let `x` and `x'` be homomorphisms `𝔾ₐ → G` of weight
`α` for a homomorphism `D(X) → G`, such that `αⁿ` is not a weight on `Lie G` for `n ≥ 2`. If the
linear coefficients of `x` and `x'` agree, that is, if they have the same differential, then
`x = x'`. This holds in every characteristic. -/
theorem HasConjugationWeight.eq_of_coeff_one {X : Type*} [CommGroup X]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
    (hx : x.HasConjugationWeight π α) (hx' : x'.HasConjugationWeight π α)
    (hα : ∀ n ≥ 2, Derivation.adjointWeightSpace π (α ^ n) = ⊥)
    (h : ∀ a, coeff R 1 (x a) = coeff R 1 (x' a)) : x = x' := by
  suffices ∀ n a, coeff R n (x a) = coeff R n (x' a) by
    ext a
    exact (monomialBasis R).ext_elem fun n ↦ by
      simpa only [coeff_eq_coord, Module.Basis.coord_apply] using this n a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by lia
  · intro a
    rw [coeff_zero_eq_counit, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
  · exact h
  · obtain ⟨D, hD⟩ := exists_dual_cotangentMap_eq_coeff_sub ih
    have hmem : D ∈ Derivation.adjointWeightSpace π (α ^ n) := by
      refine mem_adjointWeightSpace_of_convPrecomp _ _ fun φ ↦ ?_
      have hδ : toConv (coeff R n ∘ₗ x.toCoalgHom.toLinearMap -
          coeff R n ∘ₗ x'.toCoalgHom.toLinearMap) = x.toCoalgHom.convPrecomp (toConv (coeff R n)) -
            x'.toCoalgHom.convPrecomp (toConv (coeff R n)) := rfl
      rw [hD, hδ, mul_sub, sub_mul, hx.convPrecomp_mul_convPrecomp_coeff φ n,
        hx'.convPrecomp_mul_convPrecomp_coeff φ n]
    rw [hα n hn, Submodule.mem_bot] at hmem
    intro a
    have hDa := LinearMap.congr_fun hD a
    rw [hmem, LinearMap.zero_comp] at hDa
    exact sub_eq_zero.mp (hDa.symm.trans (LinearMap.zero_apply _))

end Coefficients

end BialgHom

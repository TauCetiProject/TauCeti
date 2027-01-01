/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Distribution
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Convolution
import TauCeti.Algebra.WithConv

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

More generally, let `n ≥ 1` be the lowest positive degree in which some function `a ∘ x` on `𝔾ₐ` has
a nonzero coefficient. Then `a ↦ (coefficient of a ∘ x in degree n)` is a tangent vector of `G`, and
its weight is `α ^ n`. In characteristic `p` the degree can be a power of `p`, as for the Frobenius
endomorphism of `𝔾ₐ`. If no `α ^ n` with `n ≥ 2` is a weight of `Lie G`, the degree is `1`. Over a
domain, a nontrivial `x` then has an injective differential.

In characteristic `p` a homomorphism `x : 𝔾ₐ → G` is in general not determined by its differential:
for `G = 𝔾ₐ` the Frobenius has differential zero. If `x` and `x'` have the same weight `α` and the
same differential, let `n ≥ 2` be the smallest degree in which their coefficients `γₙ ∘ x` and
`γₙ ∘ x'` differ. The difference of these two functionals is a tangent vector of `G`
(`BialgHom.exists_comp_cotangentMap_eq_coeff_sub`), of weight `αⁿ`.
Hence `x = x'` if no `αⁿ` with `n ≥ 2` is a weight of `D(X)` on `Lie G`, for instance if `α` is a
root of a split reductive group over a base with connected spectrum.

If the additive group of `R` has no torsion, then `n! (γₙ ∘ x) = (γ₁ ∘ x) ^ n` in the convolution
algebra of the coordinate ring of `G` shows that `x` is determined by its tangent vector, the image
of the unit tangent vector of `𝔾ₐ`, and that properties of `x` can be read off from it. In
particular `x` has weight `α` as soon as its tangent vector does.

## Main results

* `BialgHom.HasConjugationWeight.range_dualCotangentMap_le`: **the differential of a homomorphism
  `𝔾ₐ → G` of weight `α` has its image in the weight space of `α`**.
* `BialgHom.HasConjugationWeight.range_dualCotangentMap_eq`: the image is the whole weight space if
  this is invertible and `x` induces a surjection on cotangent spaces.
* `BialgHom.HasConjugationWeight.mem_adjointWeightSpace_pow`: the coefficient of `x` in degree `n`
  has weight `α ^ n` if it is a tangent vector, as for the lowest positive degree
  (`BialgHom.exists_dual_cotangentSpace_eq_coeff`).
* `BialgHom.HasConjugationWeight.dualCotangentMap_injective`: over a domain, a nontrivial
  `x : 𝔾ₐ → G` of weight `α` has an injective differential if no `α ^ n` with `n ≥ 2` is a weight of
  `Lie G`.
* `BialgHom.HasConjugationWeight.eq_of_coeff_one`: **two homomorphisms `𝔾ₐ → G` of weight `α` with
  the same differential are equal if no `αⁿ` with `n ≥ 2` is a weight on `Lie G`**.
* `BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one`: a homomorphism `𝔾ₐ → G` is
  determined by its tangent vector, over a base ring without additive torsion.
* `BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace`: over such a ring, a diagonalizable
  group acts on `x : 𝔾ₐ → G` through the character `α` exactly when the tangent vector of `x` has
  weight `α`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 4.1.1 and Theorem 4.1.4 (root spaces and
  root groups).
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.7.8 (the distributions of
  `𝔾ₐ`).
-/

public section

open TauCeti TauCeti.AdditiveGroup WithConv

universe u v w

namespace BialgHom.HasConjugationWeight

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R X} {x : H →ₐc[R] SymmetricAlgebra R R} {α : X}

/-- Let a diagonalizable group act on a homomorphism `x : 𝔾ₐ → G` through the character `α`. If
the coefficient of `a ∘ x` in degree `n` depends only on the class of `a` in the cotangent space,
then as a tangent vector it has weight `α ^ n`. -/
theorem mem_adjointWeightSpace_pow (hx : x.HasConjugationWeight π α) {n : ℕ}
    {D : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hD : ∀ a, D (Bialgebra.cotangentMap R H a) = coeff R n (x a)) :
    D ∈ Derivation.adjointWeightSpace π (α ^ n) := by
  refine (π.mem_adjointWeightSpace_iff_forall_convPrecomp _ _).mpr fun φ ↦ ?_
  have hx' : toConv (D ∘ₗ Bialgebra.cotangentMap R H) =
      x.toCoalgHom.convPrecomp (toConv (coeff R n)) := by
    ext a
    exact hD a
  rw [hx', hx.convPrecomp_mul_convPrecomp_coeff φ n]

/-- If a diagonalizable group acts on a homomorphism `x : 𝔾ₐ → G` through the character `α`, then
the image of the differential of `x` lies in the weight space of `α` on `Lie G`. -/
theorem range_dualCotangentMap_le (hx : x.HasConjugationWeight π α) :
    LinearMap.range (Derivation.dualCotangentMap x) ≤ Derivation.adjointWeightSpace π α := by
  rw [range_dualCotangentMap_eq_span, Submodule.span_singleton_le_iff_mem]
  exact pow_one α ▸ hx.mem_adjointWeightSpace_pow
    (cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap x)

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

/-- Over a domain, let a diagonalizable group act on a homomorphism `x : 𝔾ₐ → G` through the
character `α`. If `x` is nontrivial and no power `α ^ n` with `n ≥ 2` is a weight of `Lie G`, then
the differential of `x` is injective. Without the condition on weights this fails in positive
characteristic, for instance for the Frobenius endomorphism of `𝔾ₐ`. -/
theorem dualCotangentMap_injective [IsDomain R] (hx : x.HasConjugationWeight π α)
    (h : ∀ n ≥ 2, Derivation.adjointWeightSpace π (α ^ n) = ⊥)
    (hne : x ≠ (Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H)) :
    Function.Injective (Derivation.dualCotangentMap x) := by
  classical
  have hex : ∃ n ≠ 0, ∃ a, coeff R n (x a) ≠ 0 := by
    simpa only [ne_eq, BialgHom.eq_unitBialgHom_comp_counitBialgHom_iff_coeff_eq_zero, not_forall,
      exists_prop] using hne
  obtain ⟨hn, a, ha⟩ := Nat.find_spec hex
  obtain ⟨D, hD⟩ := x.exists_dual_cotangentSpace_eq_coeff hn fun m hm hlt a ↦ by
    by_contra hc
    exact Nat.find_min hex hlt ⟨hm, a, hc⟩
  have hn1 : Nat.find hex = 1 := by
    by_contra hn1
    have := hx.mem_adjointWeightSpace_pow hD
    rw [h _ (by lia), Submodule.mem_bot] at this
    exact ha (by rw [← hD, this, LinearMap.zero_apply])
  rw [hn1] at ha
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  obtain ⟨c, rfl⟩ := (Derivation.cotangentLinearEquiv (B := R)).symm.surjective.comp
    gaTangentLinearEquiv.symm.surjective y
  have hc := congrArg (fun D ↦ D (Bialgebra.cotangentMap R H a)) hy
  simp only [Function.comp_apply, Derivation.dualCotangentMap_apply_cotangentMap,
    cotangentLinearEquiv_symm_gaTangentLinearEquiv_symm_apply_cotangentMap,
    LinearMap.zero_apply, smul_eq_mul, mul_eq_zero, ha, false_or] at hc
  simp [hc]

end BialgHom.HasConjugationWeight

namespace BialgHom

/-- **A homomorphism from `𝔾ₐ` is determined by its weight and its differential**, if the higher
powers of the weight do not occur in `Lie G`. Let `x` and `x'` be homomorphisms `𝔾ₐ → G` of weight
`α` for a homomorphism `D(X) → G`, such that `αⁿ` is not a weight on `Lie G` for `n ≥ 2`. If the
linear coefficients of `x` and `x'` agree, that is, if they have the same differential, then
`x = x'`. This holds in every characteristic. -/
theorem HasConjugationWeight.eq_of_coeff_one {R H X : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommGroup X] {x x' : H →ₐc[R] SymmetricAlgebra R R}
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
  · obtain ⟨D, hD⟩ := exists_comp_cotangentMap_eq_coeff_sub ih
    have hmem : D ∈ Derivation.adjointWeightSpace π (α ^ n) := by
      refine (π.mem_adjointWeightSpace_iff_forall_convPrecomp _ _).mpr fun φ ↦ ?_
      have hδ : toConv (coeff R n ∘ₗ x.toCoalgHom.toLinearMap -
          coeff R n ∘ₗ x'.toCoalgHom.toLinearMap) = x.toCoalgHom.convPrecomp (toConv (coeff R n)) -
            x'.toCoalgHom.convPrecomp (toConv (coeff R n)) := by
        rw [toConv_sub]
        ext a
        simp only [ofConv_sub, LinearMap.sub_apply, CoalgHom.convPrecomp_apply_ofConv,
          LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass]
      rw [hD, hδ, mul_sub, sub_mul, hx.convPrecomp_mul_convPrecomp_coeff φ n,
        hx'.convPrecomp_mul_convPrecomp_coeff φ n]
    rw [hα n hn, Submodule.mem_bot] at hmem
    intro a
    have hDa := LinearMap.congr_fun hD a
    rw [hmem, LinearMap.zero_comp] at hDa
    exact sub_eq_zero.mp (hDa.symm.trans (LinearMap.zero_apply _))

/-- **A homomorphism from `𝔾ₐ` is determined by its tangent vector**, the image of the unit tangent
vector of `𝔾ₐ`, if the additive group of the base ring has no torsion. -/
theorem eq_iff_derivationComp_gaTangentLinearEquiv_symm_one {R H : Type*} [CommSemiring R]
    [HasUniqueDiv R] [CommSemiring H] [Bialgebra R H] {x y : H →ₐc[R] SymmetricAlgebra R R} :
    x = y ↔ derivationComp (B := R) x (gaTangentLinearEquiv.symm 1) =
      derivationComp (B := R) y (gaTangentLinearEquiv.symm 1) := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ eq_iff_forall_coeff_one_eq.mpr fun a ↦ ?_⟩
  simpa only [algEquivSelf_derivationComp_apply, algEquivSelf_gaTangentLinearEquiv_symm_apply,
    smul_eq_mul, mul_one, BialgHom.coe_toAlgHom] using
    congrArg (fun d ↦ Bialgebra.CounitAlgebra.algEquivSelf R H R (d a)) h

/-- **The weight of a homomorphism from `𝔾ₐ` is the weight of its tangent vector**, if the additive
group of the base ring has no torsion. Let `D(X) → G` be a homomorphism from a diagonalizable
group. Then `t x(a) t⁻¹ = x(α(t) a)` for the points `t` of `D(X)` and `a` of `𝔾ₐ` exactly when the
image of the unit tangent vector of `𝔾ₐ` under the differential of `x` has weight `α`. -/
theorem hasConjugationWeight_iff_mem_adjointWeightSpace {R H X : Type*} [CommRing R]
    [HasUniqueDiv R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X} :
    x.HasConjugationWeight π α ↔ Derivation.cotangentLinearEquiv.symm
      (derivationComp (B := R) x (gaTangentLinearEquiv.symm 1)) ∈
        Derivation.adjointWeightSpace π α := by
  set D := Derivation.cotangentLinearEquiv.symm
    (derivationComp (B := R) x (gaTangentLinearEquiv.symm 1))
  have hD : toConv (D ∘ₗ Bialgebra.cotangentMap R H) =
      x.toCoalgHom.convPrecomp (toConv (coeff R 1)) := by
    ext a
    simp [D]
  refine ⟨fun h ↦ pow_one α ▸ h.mem_adjointWeightSpace_pow
    (cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap x), fun h ↦ ?_⟩
  rw [π.mem_adjointWeightSpace_iff_forall_convPrecomp, hD] at h
  -- Iterate the commutation relation of `γ₁ ∘ x`, and divide by `n!`.
  have hpow (n : ℕ) (φ : MonoidAlgebra R X →ₗ[R] R) :
      π.toCoalgHom.convPrecomp (toConv φ) * x.toCoalgHom.convPrecomp (toConv (coeff R 1)) ^ n =
        x.toCoalgHom.convPrecomp (toConv (coeff R 1)) ^ n * π.toCoalgHom.convPrecomp
          (toConv (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R)))) := by
    induction n generalizing φ with
    | zero => simp [← MonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc, LinearMap.comp_assoc,
        ← LinearMap.mulLeft_mul, MonoidAlgebra.single_mul_single, one_mul, ← pow_succ', ← pow_succ']
  refine hasConjugationWeight_iff_forall_convPrecomp_coeff.mpr fun φ n ↦
    smul_right_injective _ n.factorial_ne_zero ?_
  simpa only [← factorial_smul_convPrecomp_coeff, mul_smul_comm, smul_mul_assoc] using hpow n φ

end BialgHom

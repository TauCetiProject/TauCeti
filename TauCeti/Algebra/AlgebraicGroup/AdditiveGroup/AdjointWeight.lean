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

More generally, let `n ≥ 1` be the lowest positive degree in which some function `a ∘ x` on `𝔾ₐ` has
a nonzero coefficient. Then `a ↦ (coefficient of a ∘ x in degree n)` is a tangent vector of `G`, and
its weight is `α ^ n`. In characteristic `p` the degree can be a power of `p`, as for the Frobenius
endomorphism of `𝔾ₐ`. If no `α ^ n` with `n ≥ 2` is a weight of `Lie G`, the degree is `1`, and a
nontrivial `x` has an injective differential.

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

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 4.1.1 and Theorem 4.1.4 (root spaces and
  root groups).
-/

public section

open TauCeti TauCeti.AdditiveGroup WithConv

universe u v w

namespace BialgHom

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [Bialgebra R H]

/-- **The lowest coefficient of a homomorphism `x : 𝔾ₐ → G` is a tangent vector.** If the
coefficients of `a ∘ x` in the positive degrees below `n` vanish for every function `a` on `G`, then
the coefficient in degree `n` is a linear functional on the cotangent space of `G` at the
identity. For `n = 1` there is no condition, and the functional is the differential of `x` at the
unit tangent vector. -/
theorem exists_dual_cotangentSpace_eq_coeff (x : H →ₐc[R] SymmetricAlgebra R R) {n : ℕ}
    (hn : n ≠ 0) (h : ∀ m ≠ 0, m < n → ∀ a, coeff R m (x a) = 0) :
    ∃ D : Module.Dual R (Bialgebra.CotangentSpace R H),
      ∀ a, D (Bialgebra.cotangentMap R H a) = coeff R n (x a) := by
  let e := Bialgebra.CounitAlgebra.algEquivSelf R H R
  have h0 (a : H) : coeff R 0 (x a) = Coalgebra.counit (R := R) a := by
    rw [coeff_zero_eq_counit, CoalgHomClass.counit_comp_apply]
  have hmul (a b : H) : coeff R n (x (a * b)) =
      Coalgebra.counit (R := R) a * coeff R n (x b) +
        Coalgebra.counit (R := R) b * coeff R n (x a) := by
    rw [map_mul, coeff_mul, ← h0, ← h0, mul_comm (coeff R 0 (x b)),
      ← Finset.sum_pair (f := fun ij : ℕ × ℕ ↦ coeff R ij.1 (x a) * coeff R ij.2 (x b))
        (a := (0, n)) (b := (n, 0)) (by simp [hn.symm])]
    refine (Finset.sum_subset (by simp [Finset.insert_subset_iff]) ?_).symm
    rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      not_or, not_and] at hij hne
    rw [h i (by grind) (by grind), zero_mul]
  let d : Derivation R H (Bialgebra.CounitAlgebra R H R) :=
    .mk' (e.symm.toLinearMap ∘ₗ coeff R n ∘ₗ (x : H →ₐ[R] SymmetricAlgebra R R).toLinearMap)
      fun a b ↦ e.injective (by
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
          coe_toAlgHom, AlgEquiv.apply_symm_apply, map_add, hmul, e,
          Bialgebra.CounitAlgebra.algEquivSelf_smul, Algebra.algebraMap_self,
          RingHom.id_apply])
  refine ⟨Derivation.cotangentLinearEquiv.symm d, fun a ↦ ?_⟩
  rw [← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]
  simp only [d, e, Derivation.coe_mk', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply, coe_toAlgHom, AlgEquiv.apply_symm_apply]

namespace HasConjugationWeight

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
  let K := MonoidAlgebra R X
  rw [BialgHom.mem_adjointWeightSpace_iff_adDerivation]
  apply Derivation.dualNumberPoint_injective
  rw [Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm]
  refine (Group.isUnit (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom R K K)
    (toConv π.toAlgHom))).mul_right_cancel ?_
  rw [← WithConv.mapValue_inlAlgHom_mul_dualNumberPoint, Derivation.mapValue_cotangentLinearEquiv,
    ← map_smul]
  refine ofConv_injective (AlgHom.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_)
  · -- Both classical parts are the universal point of `D(X)`.
    have h (g : WithConv (H →ₐ[R] TrivSqZeroExt K K)) :
        (g.ofConv a).fst = (AlgHom.mapValue (TrivSqZeroExt.fstHom R K K) g).ofConv a := by
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply]
    rw [h, h]
    simp only [K, map_mul, Derivation.mapValue_fstHom_dualNumberPoint, mul_one, one_mul]
  let r := Coalgebra.Repr.arbitrary R a
  have key : ∑ i ∈ r.index, π (r.left i) * algebraMap R K (coeff R n (x (r.right i))) =
      ∑ i ∈ r.index, MonoidAlgebra.single (α ^ n) 1 * algebraMap R K (coeff R n (x (r.left i))) *
        π (r.right i) := by
    ext m
    have h := LinearMap.congr_fun (congrArg WithConv.ofConv
      (hx.convPrecomp_mul_convPrecomp_coeff (Comodule.monoidCoeff R X m) n)) a
    simp only [LinearMap.convMul_apply, ← r.eq] at h
    simpa [MonoidAlgebra.coeff_sum, mul_comm, mul_assoc, mul_left_comm, K] using h
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply, ← r.eq]
  simp only [map_sum, TrivSqZeroExt.snd_sum]
  simpa [-Bialgebra.CounitAlgebra.algEquivSelf_apply, -map_smul, hD, K] using key

/-- If a diagonalizable group acts on a homomorphism `x : 𝔾ₐ → G` through the character `α`, then
the image of the differential of `x` lies in the weight space of `α` on `Lie G`. -/
theorem range_dualCotangentMap_le (hx : x.HasConjugationWeight π α) :
    LinearMap.range (Derivation.dualCotangentMap x) ≤ Derivation.adjointWeightSpace π α := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨c, rfl⟩ := ((Derivation.cotangentLinearEquiv (B := R)).symm.surjective.comp
    gaTangentLinearEquiv.symm.surjective) y
  -- The tangent vector with coordinate `c` is `c` times the unit tangent vector.
  rw [Function.comp_apply, ← mul_one c, ← smul_eq_mul, map_smul, map_smul, map_smul]
  refine Submodule.smul_mem _ c (pow_one α ▸ hx.mem_adjointWeightSpace_pow fun a ↦ ?_)
  rw [Derivation.dualCotangentMap_apply_cotangentMap,
    cotangentLinearEquiv_symm_gaTangentLinearEquiv_symm_apply_cotangentMap, smul_eq_mul, mul_one]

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
  have h0 (a : H) : coeff R 0 (x a) = Coalgebra.counit (R := R) a := by
    rw [coeff_zero_eq_counit, CoalgHomClass.counit_comp_apply]
  have hex : ∃ n ≠ 0, ∃ a, coeff R n (x a) ≠ 0 := by
    by_contra! hc
    refine hne (BialgHom.ext fun a ↦ (monomialBasis R).ext_elem fun n ↦ ?_)
    rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, ← coeff_eq_coord,
      BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, Bialgebra.unitBialgHom_apply]
    by_cases hn : n = 0
    · subst hn
      rw [h0, coeff_zero_eq_counit, Bialgebra.counit_algebraMap]
    · rw [hc n hn, Algebra.algebraMap_eq_smul_one, map_smul, ← pow_zero (SymmetricAlgebra.ι R R 1),
        coeff_pow, ite_eq_right (Ne.symm hn), smul_zero]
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

end HasConjugationWeight

end BialgHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.DividedPower
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Distribution.FirstOrder
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Comodule
import TauCeti.LinearAlgebra.SymmetricAlgebra.Translation

/-!
# Differentials of additive one-parameter subgroups

The differential of a morphism from the additive group has image spanned by the image of its
unit tangent vector, and coefficient change preserves that image. When the target's cotangent
space is finite projective, scalar extension gives the differential with the same parameter.
These statements
allow a root-space trivialization to be compared with its root-subgroup parametrization without
repeating matrix calculations after scalar extension.

More generally, let `φ` be a homomorphism from a vector group to an affine group `G`. The
differential of `φ` takes values in tangent vectors that act nilpotently on every finitely generated
representation of `G`, over any commutative ring
(`TauCeti.AdditiveGroup.isNilpotent_comoduleDifferential_derivationComp`). If `φ` is a homomorphism
from `𝔾ₐ`, then the image of the unit tangent vector acts by the first divided-power operator of `φ`
(`TauCeti.AdditiveGroup.dividedPower_one_eq_differential`).

The linear coefficients of a homomorphism `𝔾ₐ → G` give its differential. If all coefficients in the
positive degrees below `n` vanish, then those of degree `n ≥ 1` also define a tangent vector of `G`
(`BialgHom.exists_dual_cotangentSpace_eq_coeff`).

The tangent normalization is `TauCeti.AdditiveGroup.gaTangentLinearEquiv`. The application to
root subgroups follows `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Adjoint`. The
coefficient-change calculation follows
`TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Differential`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a.
* B. Conrad, *Reductive Group Schemes* (2014), §5.1.
-/

public section

namespace TauCeti.AdditiveGroup

open scoped TensorProduct

universe u v w

noncomputable section

section Semiring

variable {R : Type u} [CommSemiring R] {B : Type v} [CommSemiring B] [Algebra R B]

/-- The additive tangent vector with parameter `c` is coefficient change of the unit tangent
vector, multiplied by `c`. -/
theorem gaTangentLinearEquiv_symm_eq_smul_mapValue (c : B) :
    (gaTangentLinearEquiv (R := R) (B := B)).symm c =
      c • Derivation.mapValue (Algebra.ofId R B)
        ((gaTangentLinearEquiv (R := R) (B := R)).symm 1) := by
  apply (gaTangentLinearEquiv (R := R) (B := B)).injective
  rw [LinearEquiv.apply_symm_apply, gaTangentLinearEquiv_apply,
    algEquivSelf_derivation_smul_apply, Derivation.mapValue_apply,
    gaTangentLinearEquiv_symm_apply_ι]
  -- The unit is stored in the coefficient synonym, whose semiring is inherited from `B`.
  simp only [map_one]
  erw [Bialgebra.CounitAlgebra.algEquivSelf_apply, mul_one]

/-- The additive tangent vector with parameter `c` is `c` times the unit tangent vector. -/
theorem gaTangentLinearEquiv_symm_eq_smul_symm_one (c : B) :
    (gaTangentLinearEquiv (R := R) (B := B)).symm c =
      c • (gaTangentLinearEquiv (R := R) (B := B)).symm 1 := by
  rw [gaTangentLinearEquiv_symm_eq_smul_mapValue,
    gaTangentLinearEquiv_symm_eq_smul_mapValue (1 : B), one_smul]

end Semiring

/-- The tangent vector with parameter `c` takes a coordinate function of `𝔾ₐ` to its linear
coefficient times `c`. -/
theorem algEquivSelf_gaTangentLinearEquiv_symm_apply {R : Type u} [CommSemiring R]
    {B : Type v} [Semiring B] [Algebra R B] (c : B) (a : SymmetricAlgebra R R) :
    Bialgebra.CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) B
      ((gaTangentLinearEquiv (R := R) (B := B)).symm c a) = coeff R 1 a • c := by
  suffices h : (Bialgebra.CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) B).toLinearMap ∘ₗ
      ((gaTangentLinearEquiv (R := R) (B := B)).symm c).toLinearMap =
        (coeff R 1).smulRight c from LinearMap.congr_fun h a
  refine (monomialBasis R).ext fun n ↦ ?_
  rw [LinearMap.comp_apply, Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply, monomialBasis_apply,
    LinearMap.smulRight_apply, coeff_pow]
  obtain rfl | hn := eq_or_ne n 1
  · rw [pow_one, ite_eq_left rfl, one_smul, ← gaTangentLinearEquiv_apply,
      LinearEquiv.apply_symm_apply]
  · rw [tangent_ι_pow_eq_zero _ _ hn, map_zero, ite_eq_right hn, zero_smul]

/-- Under cotangent duality the additive tangent vector with parameter `c` takes the class of
`a` to its linear coefficient times `c`. -/
@[simp]
theorem cotangentLinearEquiv_symm_gaTangentLinearEquiv_symm_apply_cotangentMap
    {R : Type u} [CommRing R] {B : Type v} [Ring B] [Algebra R B]
    (c : B) (a : SymmetricAlgebra R R) :
    (Derivation.cotangentLinearEquiv (B := B)).symm (gaTangentLinearEquiv.symm c)
        (Bialgebra.cotangentMap R _ a) = coeff R 1 a • c := by
  rw [← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    algEquivSelf_gaTangentLinearEquiv_symm_apply]

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
  {H : Type w} [CommRing H] [Bialgebra R H]

/-- The differential of an additive one-parameter subgroup sends a tangent vector to its
parameter times the image of the unit tangent vector. -/
theorem derivationComp_eq_smul (φ : H →ₐc[R] SymmetricAlgebra R R)
    (d : Derivation R (SymmetricAlgebra R R)
      (Bialgebra.CounitAlgebra R (SymmetricAlgebra R R) B)) :
    derivationComp (B := B) φ d =
      gaTangentLinearEquiv d • derivationComp (B := B) φ
        ((gaTangentLinearEquiv (R := R) (B := B)).symm 1) := by
  conv_lhs =>
    rw [← (gaTangentLinearEquiv (R := R) (B := B)).symm_apply_apply d,
      gaTangentLinearEquiv_symm_eq_smul_symm_one]
  simpa only [LieHom.coe_toLinearMap, derivationCompLieHom_apply] using
    (derivationCompLieHom (B := B) φ).map_smul (gaTangentLinearEquiv d)
      ((gaTangentLinearEquiv (R := R) (B := B)).symm 1)

/-- **The lowest positive coefficient of a homomorphism `x : 𝔾ₐ → G` is a tangent vector.** Let
`n ≥ 1`. If the coefficients of `a ∘ x` in the positive degrees below `n` vanish for every function
`a` on `G`, then the coefficient in degree `n` is a linear functional on the cotangent space of `G`
at the identity. For `n = 1` there is no condition on the coefficients, and the functional is the
differential of `x` at the unit tangent vector. -/
theorem _root_.BialgHom.exists_dual_cotangentSpace_eq_coeff (x : H →ₐc[R] SymmetricAlgebra R R)
    {n : ℕ} (hn : n ≠ 0) (h : ∀ m ≠ 0, m < n → ∀ a, coeff R m (x a) = 0) :
    ∃ D : Module.Dual R (Bialgebra.CotangentSpace R H),
      ∀ a, D (Bialgebra.cotangentMap R H a) = coeff R n (x a) := by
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
  have h1 : coeff R n (x 1) = 0 := by
    rw [map_one, ← pow_zero (SymmetricAlgebra.ι R R 1), coeff_pow, ite_eq_right hn.symm]
  -- The coefficient is a distribution of order at most one that vanishes on constants.
  let μ : ConvolutionDual R H :=
    WithConv.toConv (coeff R n ∘ₗ (x : H →ₐ[R] SymmetricAlgebra R R).toLinearMap)
  have hμ (a : H) : μ.ofConv a = coeff R n (x a) := by
    rw [WithConv.ofConv_toConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      BialgHom.coe_toAlgHom]
  have hmem : μ ∈ Bialgebra.distributions R H 1 :=
    Bialgebra.mem_distributions_one_iff.mpr fun a b ↦ by rw [hμ, hμ, hμ, hμ, h1, hmul]; ring
  exact ⟨(Bialgebra.distributionsOneEquiv R H ⟨μ, hmem⟩).snd, fun a ↦ by
    rw [Bialgebra.snd_distributionsOneEquiv_cotangentMap, hμ, hμ, h1, mul_zero, sub_zero]⟩

/-- An injective additive one-parameter subgroup differential sends the unit tangent vector
to a nonzero vector over every nontrivial coefficient algebra. -/
theorem derivationComp_gaTangentLinearEquiv_symm_one_ne_zero [Nontrivial B]
    (φ : H →ₐc[R] SymmetricAlgebra R R)
    (hφ : Function.Injective (derivationComp (B := B) φ)) :
    derivationComp (B := B) φ ((gaTangentLinearEquiv (R := R) (B := B)).symm 1) ≠ 0 := by
  intro h
  have hd := hφ (h.trans (map_zero _).symm)
  have hu := congrArg (gaTangentLinearEquiv (R := R) (B := B)) hd
  exact one_ne_zero (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using hu)

/-- Coefficient change preserves the image of the additive unit tangent vector under the
differential of any additive one-parameter subgroup. -/
theorem mapValue_derivationComp_gaTangentLinearEquiv_symm_one
    {C : Type*} [CommRing C] [Algebra R C]
    (ψ : B →ₐ[R] C) (φ : H →ₐc[R] SymmetricAlgebra R R) :
    Derivation.mapValue ψ (derivationComp (B := B) φ
      ((gaTangentLinearEquiv (R := R) (B := B)).symm 1)) =
      derivationComp (B := C) φ ((gaTangentLinearEquiv (R := R) (B := C)).symm 1) := by
  have hga : Derivation.mapValue ψ
      ((gaTangentLinearEquiv (R := R) (B := B)).symm 1) =
        (gaTangentLinearEquiv (R := R) (B := C)).symm 1 := by
    apply (gaTangentLinearEquiv (R := R) (B := C)).injective
    simp only [gaTangentLinearEquiv_apply, Derivation.mapValue_apply,
      gaTangentLinearEquiv_symm_apply_ι, map_one]
  rw [Derivation.mapValue_derivationComp, hga]

/-- The image of the differential of an additive one-parameter subgroup is the line spanned by
its unit tangent vector, over every commutative coefficient algebra. -/
theorem range_derivationCompLieHom_eq_span (B : Type v) [CommRing B] [Algebra R B]
    (φ : H →ₐc[R] SymmetricAlgebra R R) :
    (derivationCompLieHom (B := B) φ).range.toSubmodule =
      B ∙ derivationComp (B := B) φ
        ((gaTangentLinearEquiv (R := R) (B := B)).symm 1) := by
  ext d
  rw [LieSubalgebra.mem_toSubmodule, LieHom.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨gaTangentLinearEquiv e, ?_⟩
    rw [derivationCompLieHom_apply]
    exact (derivationComp_eq_smul φ e).symm
  · rintro ⟨c, rfl⟩
    exact ⟨(gaTangentLinearEquiv (R := R) (B := B)).symm c,
      by rw [gaTangentLinearEquiv_symm_eq_smul_symm_one, map_smul,
        derivationCompLieHom_apply]⟩

/-- **The first divided-power operator of an additive one-parameter subgroup** is the action of its
derivative, the image of the unit tangent vector under the differential. -/
theorem dividedPower_one_eq_differential (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]
    (φ : H →ₐc[R] SymmetricAlgebra R R) :
    dividedPower V φ.toCoalgHom 1 = Comodule.differential (R := R) (H := H) (M := V)
      (derivationComp (B := R) φ ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)) := by
  ext v
  rw [dividedPower_apply, Comodule.differential_apply]
  refine congrArg (fun f ↦ LinearMap.tensorComponent f _) (LinearMap.ext fun h ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply,
    algEquivSelf_derivationComp_apply, algEquivSelf_gaTangentLinearEquiv_symm_apply]
  -- Both sides are the linear coefficient of `φ h`, for two coercions of `φ`.
  simp only [CoalgHom.toLinearMap_eq_ofClass, LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom,
    BialgHom.coe_toAlgHom, smul_eq_mul, mul_one]

/-- The image of a tangent vector under the differential of a homomorphism from a vector group acts
nilpotently on every representation on a finitely generated module. -/
theorem isNilpotent_comoduleDifferential_derivationComp {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : H →ₐc[R] SymmetricAlgebra R M) (d : Derivation R (SymmetricAlgebra R M)
      (Bialgebra.CounitAlgebra R (SymmetricAlgebra R M) R))
    (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V] [Module.Finite R V] :
    IsNilpotent (Comodule.differential (R := R) (H := H) (M := V)
      (derivationComp (B := R) φ d)) := by
  let _ : Comodule R (SymmetricAlgebra R M) V := Comodule.Corestrict φ.toCoalgHom
  rw [← LinearMap.ext (Comodule.differential_corestrict V φ d)]
  open Comodule in
  exact isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
    fun p ↦ leftInvariantDerivation_eq_pderiv d ▸
      SymmetricAlgebra.exists_iterate_pderiv_eq_zero _ p

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- Scalar extension of the unit tangent vector of an additive one-parameter subgroup is its
coefficient-valued differential with the prescribed parameter. This identity is for explicit
rewriting; the general pure-tensor simp rule is `Derivation.tangentScalarExtensionEquiv_tmul`. -/
theorem tangentScalarExtensionEquiv_tmul_derivationComp (c : B)
    (φ : H →ₐc[R] SymmetricAlgebra R R) :
    Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := B)
        (c ⊗ₜ[R] (Derivation.cotangentLinearEquiv (B := R)).symm
          (derivationComp (B := R) φ ((gaTangentLinearEquiv (R := R) (B := R)).symm 1))) =
      derivationComp (B := B) φ ((gaTangentLinearEquiv (R := R) (B := B)).symm c) := by
  rw [Derivation.tangentScalarExtensionEquiv_tmul, LinearEquiv.apply_symm_apply,
    gaTangentLinearEquiv_symm_eq_smul_mapValue (R := R) (B := B) c]
  ext a
  simp only [derivationComp_apply, Derivation.mapValue_apply, _root_.smul_apply]
  -- Both counit coefficient modules inherit multiplication from the same value algebra.
  rfl

end

end TauCeti.AdditiveGroup

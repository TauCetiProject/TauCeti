/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Translation
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv

/-!
# The tangent Lie algebra of the additive group

The vector group represented by `SymmetricAlgebra R M` has `B`-valued tangent module
`M →ₗ[R] B`. Concretely, a counit-valued derivation is determined by its values on the
generators `SymmetricAlgebra.ι R M x`, and every linear assignment of generator values extends
uniquely to such a derivation. `AdditiveGroup.tangentLinearEquiv` packages this as an `R`-linear
equivalence. Specializing to `M = R` gives
`AdditiveGroup.gaTangentLinearEquiv`, the identification of the tangent module of `𝔾ₐ` with
`B`.

Over commutative coefficient rings, the convolution bracket of two tangent derivations is zero:
the symmetric-algebra coproduct is cocommutative, so the general abelianity instance for
counit-valued derivations applies. Thus the tangent Lie algebra of every additive vector group
is abelian.

The tangent equivalence specializes `SymmetricAlgebra.mkDerivationEquiv` and transports the
coefficient synonym back to `B`. No choice of basis or finiteness hypothesis on `M` is needed,
and the linear equivalence allows a noncommutative coefficient semiring `B`.

## Main declarations

* `TauCeti.AdditiveGroup.tangentLinearEquiv`: tangent derivations of a vector group are linear
  maps from its coordinate module.
* `TauCeti.AdditiveGroup.gaTangentLinearEquiv`: the tangent module of `𝔾ₐ` is the coefficient
  algebra `B`.
* `TauCeti.AdditiveGroup.dualNumberPoint_gaTangentLinearEquiv_symm`: the dual-number point of the
  tangent vector with parameter `b` is the point `ε b` of `𝔾ₐ`.
* `TauCeti.AdditiveGroup.tangent_bracket_eq_zero`: the tangent Lie bracket is zero.
* `TauCeti.AdditiveGroup.cotangentSpaceEquiv`: the cotangent space at the identity of the vector
  group of `M` is `M`, by the classes of the generators; so it has the rank of `M`
  (`TauCeti.AdditiveGroup.finrank_cotangentSpace`), which is one for `𝔾ₐ`
  (`TauCeti.AdditiveGroup.finrank_gaCotangentSpace`).
* `TauCeti.AdditiveGroup.leftInvariantDerivation_eq_pderiv`: the left-invariant derivations are the
  directional derivatives.
* `TauCeti.AdditiveGroup.exists_iterate_leftInvariantDerivation_eq_zero`: they are locally
  nilpotent.
* `BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_symmetricAlgebra_eq_zero`:
  so are those of the images of tangent vectors under homomorphisms from a vector group.
-/

public section

namespace TauCeti

namespace AdditiveGroup

open TauCeti.Bialgebra

universe u v w

section Tangent

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {B : Type w} [Semiring B] [Algebra R B]

/-- The tangent module of the additive vector group represented by `SymmetricAlgebra R M` is
the module `M →ₗ[R] B` of possible generator values.

The equivalence sends a derivation `d` to `x ↦ d (SymmetricAlgebra.ι R M x)`, transported from
the counit coefficient synonym back to `B`. Its inverse sends `f : M →ₗ[R] B` to the unique
derivation taking each generator to `f x`. -/
noncomputable def tangentLinearEquiv :
    Derivation R (SymmetricAlgebra R M)
        (CounitAlgebra R (SymmetricAlgebra R M) B) ≃ₗ[R] (M →ₗ[R] B) :=
  SymmetricAlgebra.mkDerivationEquiv.symm.trans <|
    LinearEquiv.congrRight
      (CounitAlgebra.algEquivSelf R (SymmetricAlgebra R M) B).toLinearEquiv

/-- The vector-group tangent equivalence evaluates a derivation on the symmetric-algebra
generator. -/
@[simp]
theorem tangentLinearEquiv_apply (d : Derivation R (SymmetricAlgebra R M)
    (CounitAlgebra R (SymmetricAlgebra R M) B)) (x : M) :
    tangentLinearEquiv d x =
      CounitAlgebra.algEquivSelf R (SymmetricAlgebra R M) B
        (d (SymmetricAlgebra.ι R M x)) := by
  simp only [tangentLinearEquiv, LinearEquiv.trans_apply,
    SymmetricAlgebra.mkDerivationEquiv_symm_apply, LinearEquiv.congrRight_apply_apply,
    AlgEquiv.toLinearEquiv_apply, LinearMap.comp_apply, Derivation.coeFn_coe]

/-- The inverse vector-group tangent equivalence has the prescribed value on every generator. -/
@[simp]
theorem tangentLinearEquiv_symm_apply_ι (f : M →ₗ[R] B) (x : M) :
    (tangentLinearEquiv (R := R) (M := M) (B := B)).symm f
        (SymmetricAlgebra.ι R M x) = f x := by
  simp only [tangentLinearEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    SymmetricAlgebra.mkDerivationEquiv_apply, SymmetricAlgebra.mkDerivation_ι,
    LinearEquiv.congrRight_symm_apply_apply, ← AlgEquiv.toLinearEquiv_symm,
    AlgEquiv.toLinearEquiv_apply]
  exact CounitAlgebra.algEquivSelf_symm_apply R (SymmetricAlgebra R M) B (f x)

/-- The tangent module of the one-dimensional additive group `𝔾ₐ` is the value algebra `B`.

This is the specialization of `tangentLinearEquiv` to the rank-one coordinate module `M = R`;
it sends a derivation to its value on the coordinate `SymmetricAlgebra.ι R R 1`. -/
noncomputable def gaTangentLinearEquiv :
    Derivation R (SymmetricAlgebra R R)
        (CounitAlgebra R (SymmetricAlgebra R R) B) ≃ₗ[R] B :=
  (tangentLinearEquiv (R := R) (M := R) (B := B)).trans
    (LinearMap.ringLmapEquivSelf R R B)

/-- The `𝔾ₐ` tangent equivalence reads a derivation on the coordinate `ι(1)`. -/
@[simp]
theorem gaTangentLinearEquiv_apply
    (d : Derivation R (SymmetricAlgebra R R)
      (CounitAlgebra R (SymmetricAlgebra R R) B)) :
    gaTangentLinearEquiv d =
      CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) B
        (d (SymmetricAlgebra.ι R R 1)) := by
  simp only [gaTangentLinearEquiv, LinearEquiv.trans_apply,
    LinearMap.ringLmapEquivSelf_apply, tangentLinearEquiv_apply]

/-- A tangent derivation annihilates every power other than the first of a coordinate
generator.

The generator of a vector group is primitive, so its counit vanishes; the Leibniz rule then
leaves the factor `ι(x) ^ (k - 1)`, which acts on the counit coefficient algebra through that
vanishing counit. Only the linear term of a coordinate function survives differentiation at
the identity, which is what makes a differential read off a linear coefficient. -/
theorem tangent_ι_pow_eq_zero
    (d : Derivation R (SymmetricAlgebra R M)
      (CounitAlgebra R (SymmetricAlgebra R M) B)) (x : M) {k : ℕ} (hk : k ≠ 1) :
    d (SymmetricAlgebra.ι R M x ^ k) = 0 := by
  rcases k with _ | k
  · rw [pow_zero, d.map_one_eq_zero]
  · apply (CounitAlgebra.algEquivSelf R (SymmetricAlgebra R M) B).injective
    rw [d.leibniz_pow, map_nsmul, CounitAlgebra.algEquivSelf_smul]
    have hc : Coalgebra.counit (R := R) (SymmetricAlgebra.ι R M x ^ k) = 0 := by
      rw [← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply,
        SymmetricAlgebra.counit_ι, zero_pow (by omega)]
    simp only [Nat.add_sub_cancel, hc, map_zero, zero_mul, nsmul_zero]

/-- The derivation corresponding to `b : B` under the `𝔾ₐ` tangent equivalence takes the
coordinate `ι(1)` to `b`. -/
@[simp]
theorem gaTangentLinearEquiv_symm_apply_ι (b : B) :
    (gaTangentLinearEquiv (R := R) (B := B)).symm b
        (SymmetricAlgebra.ι R R 1) = b := by
  have h : CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) B
      ((gaTangentLinearEquiv (R := R) (B := B)).symm b
        (SymmetricAlgebra.ι R R 1)) = b := by
    simpa only [gaTangentLinearEquiv_apply] using
      (gaTangentLinearEquiv (R := R) (B := B)).apply_symm_apply b
  have h' := congrArg (CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) B).symm h
  simpa only [AlgEquiv.symm_apply_apply, CounitAlgebra.algEquivSelf_symm_apply] using h'

end Tangent

section DualNumber

variable {R : Type u} [CommRing R] {B : Type w} [CommRing B] [Algebra R B]

/-- The dual-number point of the tangent vector of `𝔾ₐ` with parameter `b` is `ε b`. -/
@[simp]
theorem dualNumberPoint_gaTangentLinearEquiv_symm (b : B) :
    ((gaTangentLinearEquiv (R := R) (B := B)).symm b).dualNumberPoint =
      gaPointsMulEquiv.symm (.ofAdd (TrivSqZeroExt.inr b)) := by
  -- Both points are determined by their value at the coordinate `ι(1)`, whose counit is zero.
  rw [MulEquiv.eq_symm_apply, ← ofAdd_ofConv_ι_one, Derivation.dualNumberPoint_apply]
  rw [SymmetricAlgebra.counit_ι, map_zero, TrivSqZeroExt.inl_zero, zero_add,
    ← gaTangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

end DualNumber

section Lie

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {B : Type w} [CommRing B] [Algebra R B]

/-- The convolution Lie bracket on the tangent space of an additive vector group is zero.

This is the cocommutative-bialgebra abelianity theorem specialized to the symmetric algebra. -/
@[simp]
theorem tangent_bracket_eq_zero
    (d e : Derivation R (SymmetricAlgebra R M)
      (CounitAlgebra R (SymmetricAlgebra R M) B)) : ⁅d, e⁆ = 0 :=
  trivial_lie_zero _ _ d e

end Lie

section Cotangent

variable (R : Type u) [CommRing R]

/-- The cotangent classes of the generators `ι(x)`, for `x ∈ M`, span the cotangent space at the
identity of the vector group of `M`. -/
theorem span_range_cotangentMap_ι_eq_top (M : Type v) [AddCommMonoid M] [Module R M] :
    Submodule.span R (Set.range fun x : M ↦
      cotangentMap R (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M x)) = ⊤ := by
  rw [eq_top_iff]
  rintro c -
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R (SymmetricAlgebra R M) c
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | ι x => exact Submodule.subset_span ⟨x, rfl⟩
  | mul a b ha hb =>
    rw [cotangentMap_mul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ‹_›) (Submodule.smul_mem _ _ ‹_›)
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb

variable (M : Type v) [AddCommGroup M] [Module R M]

/-- The **cotangent space of a vector group**: `x ↦ [ι(x)]` is a linear equivalence of `M` with the
cotangent space at the identity of the vector group of `M`. -/
noncomputable def cotangentSpaceEquiv : M ≃ₗ[R] CotangentSpace R (SymmetricAlgebra R M) :=
  LinearEquiv.ofBijective (cotangentMap R (SymmetricAlgebra R M) ∘ₗ SymmetricAlgebra.ι R M) <| by
    refine ⟨?_, LinearMap.range_eq_top.1 ?_⟩
    · -- the functional with values in `R ⊕ M` of the tangent vector `x ↦ (0, x)` is a left inverse
      let _ : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
      have : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
      let φ : CotangentSpace R (SymmetricAlgebra R M) →ₗ[R] TrivSqZeroExt R M :=
        Derivation.cotangentLinearEquiv.symm (tangentLinearEquiv.symm (TrivSqZeroExt.inrHom R M))
      have hφ (x : M) : φ (cotangentMap R _ (SymmetricAlgebra.ι R M x)) = TrivSqZeroExt.inr x := by
        rw [← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply,
          ← tangentLinearEquiv_apply, LinearEquiv.apply_symm_apply, TrivSqZeroExt.inrHom_apply]
      exact fun x y hxy ↦ TrivSqZeroExt.inr_injective <| by
        rw [← hφ, ← hφ]
        exact congrArg φ hxy
    · rw [← Submodule.span_eq (LinearMap.range _), LinearMap.coe_range]
      exact span_range_cotangentMap_ι_eq_top R M

/-- The equivalence sends `x` to the cotangent class of the generator `ι(x)`. -/
@[simp]
theorem cotangentSpaceEquiv_apply (x : M) :
    cotangentSpaceEquiv R M x =
      cotangentMap R (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M x) :=
  (rfl)

/-- The inverse equivalence sends the cotangent class of the generator `ι(x)` to `x`. -/
@[simp]
theorem cotangentSpaceEquiv_symm_cotangentMap_ι (x : M) :
    (cotangentSpaceEquiv R M).symm
      (cotangentMap R (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M x)) = x := by
  rw [← cotangentSpaceEquiv_apply, LinearEquiv.symm_apply_apply]

variable {M} in
/-- The cotangent class of a generator `ι(x)` is zero only for `x = 0`. -/
@[simp]
theorem cotangentMap_ι_eq_zero_iff {x : M} :
    cotangentMap R (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M x) = 0 ↔ x = 0 := by
  rw [← cotangentSpaceEquiv_apply, LinearEquiv.map_eq_zero_iff]

/-- The cotangent space at the identity of the vector group of `M` has the rank of `M`. -/
@[simp]
theorem finrank_cotangentSpace :
    Module.finrank R (CotangentSpace R (SymmetricAlgebra R M)) = Module.finrank R M :=
  (cotangentSpaceEquiv R M).finrank_eq.symm

/-- The cotangent space of `𝔾ₐ` at the identity has rank one. -/
theorem finrank_gaCotangentSpace [Nontrivial R] :
    Module.finrank R (CotangentSpace R (SymmetricAlgebra R R)) = 1 := by
  rw [finrank_cotangentSpace, Module.finrank_self]

end Cotangent

section InvariantDerivation

variable {R : Type u} [CommRing R] {M : Type v} [AddCommMonoid M] [Module R M]

/-- The left-invariant derivation of a tangent vector `d` of a vector group is the directional
derivative along the linear form that corresponds to `d`. This is not a simp lemma, because it would
rewrite the left sides of the simp lemmas on `leftInvariantDerivation`. -/
theorem leftInvariantDerivation_eq_pderiv (d : Derivation R (SymmetricAlgebra R M)
    (CounitAlgebra R (SymmetricAlgebra R M) R)) :
    leftInvariantDerivation d = SymmetricAlgebra.pderiv (tangentLinearEquiv d) := by
  refine SymmetricAlgebra.derivation_ext fun x ↦ ?_
  -- Unfolding `algEquivSelf` would leave a scalar in the counit-coefficient synonym.
  simp [leftInvariantDerivation_apply, Algebra.algebraMap_eq_smul_one,
    -CounitAlgebra.algEquivSelf_apply]

/-- **The left-invariant derivations of a vector group are locally nilpotent**, over every
commutative ring. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero (d : Derivation R (SymmetricAlgebra R M)
    (CounitAlgebra R (SymmetricAlgebra R M) R)) (x : SymmetricAlgebra R M) :
    ∃ n, (leftInvariantDerivation d)^[n] x = 0 := by
  rw [leftInvariantDerivation_eq_pderiv]
  exact SymmetricAlgebra.exists_iterate_pderiv_eq_zero _ x

end InvariantDerivation

end AdditiveGroup

end TauCeti

namespace BialgHom

open TauCeti TauCeti.Bialgebra

variable {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] [Module R M]
  {H : Type*} [CommRing H] [Bialgebra R H]

/-- **Homomorphisms from a vector group have locally nilpotent derivatives**: the left-invariant
derivation of the image of a tangent vector `d` under the differential of a homomorphism `φ` from a
vector group to an affine monoid is locally nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_derivationComp_symmetricAlgebra_eq_zero
    (φ : H →ₐc[R] SymmetricAlgebra R M)
    (d : Derivation R (SymmetricAlgebra R M) (CounitAlgebra R (SymmetricAlgebra R M) R)) (x : H) :
    ∃ n, (leftInvariantDerivation (derivationComp φ d))^[n] x = 0 :=
  φ.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero d
    (AdditiveGroup.exists_iterate_leftInvariantDerivation_eq_zero d) x

end BialgHom

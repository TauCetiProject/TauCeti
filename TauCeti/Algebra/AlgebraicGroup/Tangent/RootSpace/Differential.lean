/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential

/-!
# Adjoint weight vectors shift the weights of a representation

Let `G = Spec H` be an affine group scheme whose augmentation cotangent space is finite
projective, `π : H →ₐc[R] R[M]` the coordinate morphism of a homomorphism `D(M) → G` from a
diagonalizable group, and `V` a representation of `G`. A vector `x` of the adjoint weight space
`𝔤_α` acts through the differentiated representation by a map sending the weight space `V_μ`
into `V_{μα}` (characters written multiplicatively). This is the weight shift by which root
vectors raise and lower weights in highest weight theory.

It follows from the equivariance of the differentiated action, a morphism of comodules
`𝔤 ⊗ V → V` (`TauCeti.Comodule.differentialHom`), because weights multiply on tensor products and
morphisms of comodules preserve weight spaces. The base ring `R` is any commutative ring, `M` any
commutative group, and `V` any comodule, of any rank.

## Main results

* `Derivation.differential_mem_weightSpace_mul`: a vector of `𝔤_α` sends a vector of weight `μ`
  to one of weight `μ * α`.
* `Derivation.map_differential_weightSpace_le`: the same statement for the weight submodules.
* `Derivation.differential_mem_weightSpace_of_mem_adjointWeightSpace_one`: a vector of the
  trivial adjoint weight space preserves every weight space.
* `Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace` and
  `Derivation.lie_derivationComp_cotangentLinearEquiv_of_mem_adjointWeightSpace`: a tangent vector
  of a diagonalizable group acts on an adjoint weight space through the differential of its weight.
* `Derivation.exists_forall_lie_eq_apply_smul`: for every additive function `c` on the characters,
  some vector of `𝔤` acts on the weight space of each character `χ` by the scalar `c χ`.
* `Derivation.killingForm_eq_zero_of_mem_adjointWeightSpace`: for a homomorphism from a split torus,
  adjoint weight spaces of weights that are not opposite are orthogonal for the Killing form.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §20.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

namespace Derivation

open TauCeti

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {M : Type*} [CommGroup M]
variable {V : Type*} [AddCommGroup V] [Module R V] [Comodule R H V]

/-- **Adjoint weight vectors shift weights.** A vector `x` of the adjoint weight space `𝔤_α`
acts through the differentiated representation by sending a vector of weight `μ` to a vector of
weight `μ * α`. -/
theorem differential_mem_weightSpace_mul {π : H →ₐc[R] MonoidAlgebra R M} {α μ : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α)
    {v : V} (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom μ) :
    Comodule.differential (R := R) (H := H) (M := V)
        (cotangentLinearEquiv (R := R) (A := H) (B := R) x) v ∈
      DiagonalizableGroup.weightSpace V π.toCoalgHom (μ * α) := by
  let := adjointComodule (R := R) (H := H)
  let := Comodule.tensor (R := R) (C := H) (M := Module.Dual R (Bialgebra.CotangentSpace R H))
    (N := V)
  rw [adjointWeightSpace_eq_weightSpace] at hx
  rw [mul_comm, ← Comodule.differentialHom_tmul]
  exact DiagonalizableGroup.map_mem_weightSpace π.toCoalgHom Comodule.differentialHom
    (DiagonalizableGroup.tmul_mem_weightSpace_tensor π hx hv)

/-- A vector `x` of the adjoint weight space `𝔤_α` maps the weight submodule `V_μ` into
`V_{μα}` under the differentiated representation. -/
theorem map_differential_weightSpace_le {π : H →ₐc[R] MonoidAlgebra R M} {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α)
    (μ : M) :
    (DiagonalizableGroup.weightSpace V π.toCoalgHom μ).map
        (Comodule.differential (R := R) (H := H) (M := V)
          (cotangentLinearEquiv (R := R) (A := H) (B := R) x)) ≤
      DiagonalizableGroup.weightSpace V π.toCoalgHom (μ * α) := by
  rintro _ ⟨v, hv, rfl⟩
  exact differential_mem_weightSpace_mul hx hv

/-- A vector of the trivial adjoint weight space `𝔤_1`, on which the diagonalizable group acts
trivially, preserves every weight space under the differentiated representation. -/
theorem differential_mem_weightSpace_of_mem_adjointWeightSpace_one
    {π : H →ₐc[R] MonoidAlgebra R M} {μ : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π 1)
    {v : V} (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom μ) :
    Comodule.differential (R := R) (H := H) (M := V)
        (cotangentLinearEquiv (R := R) (A := H) (B := R) x) v ∈
      DiagonalizableGroup.weightSpace V π.toCoalgHom μ := by
  simpa only [mul_one] using differential_mem_weightSpace_mul hx hv

section Bracket

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {M : Type*} [CommGroup M]

attribute [local instance] adjointComodule

/-- A tangent vector coming from a diagonalizable group brackets with an adjoint weight vector
through the differential of its weight. -/
theorem lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace
    {π : H →ₐc[R] MonoidAlgebra R M}
    (e : Derivation R (MonoidAlgebra R M) (Bialgebra.CounitAlgebra R (MonoidAlgebra R M) R))
    {α : M} {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    ⁅cotangentDualLieEquiv.symm (derivationComp (B := R) π e), x⁆ =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R M) R
        (e (MonoidAlgebra.single α 1)) • x := by
  rw [← differential_adjointComodule]
  exact DiagonalizableGroup.differential_of_mem_weightSpace _ π e
    ((adjointWeightSpace_eq_weightSpace π α).le hx)

/-- The bracket formula `[dπ(e), x] = α(e) • x` for an adjoint weight vector `x` of weight `α`, in
the derivation model of the Lie algebra. -/
theorem lie_derivationComp_cotangentLinearEquiv_of_mem_adjointWeightSpace
    {π : H →ₐc[R] MonoidAlgebra R M}
    (e : Derivation R (MonoidAlgebra R M) (Bialgebra.CounitAlgebra R (MonoidAlgebra R M) R))
    {α : M} {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    ⁅derivationComp (B := R) π e, cotangentLinearEquiv (B := R) x⁆ =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R M) R
        (e (MonoidAlgebra.single α 1)) • cotangentLinearEquiv (B := R) x := by
  have h := congrArg (cotangentDualLieEquiv (R := R) (H := H))
    (lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace e hx)
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, cotangentDualLieEquiv_apply,
    cotangentDualLieEquiv_apply] at h
  exact h.trans ((cotangentLinearEquiv (R := R) (A := H) (B := R)).map_smul _ x)

/-- **Every additive function on the character group of a diagonalizable group is the action of a
vector of the Lie algebra.** Let `π` be the coordinate morphism of a homomorphism `D(A) → G`, with
the character group `A` written additively, and let `c` be a homomorphism from `A` to the additive
group of `R`. Some vector of the Lie algebra of `G` acts on the adjoint weight space of each
character `χ` by the scalar `c χ`. -/
theorem exists_forall_lie_eq_apply_smul {A : Type*} [AddCommGroup A]
    (π : H →ₐc[R] MonoidAlgebra R (Multiplicative A)) (c : A →+ R) :
    ∃ h : Module.Dual R (Bialgebra.CotangentSpace R H),
      ∀ χ, ∀ x ∈ adjointWeightSpace π (Multiplicative.ofAdd χ), ⁅h, x⁆ = c χ • x := by
  -- The cotangent space of `D(A)` is `R ⊗[ℤ] A`, so `c` extends to a linear functional on it.
  let f : Module.Dual R (Bialgebra.CotangentSpace R (MonoidAlgebra R (Multiplicative A))) :=
    c.toMultiplicative.toAdditiveLeft.toIntLinearMap.liftBaseChange R ∘ₗ
      (DiagonalizableGroup.cotangentSpaceEquiv R (Multiplicative A)).symm.toLinearMap
  refine ⟨cotangentDualLieEquiv.symm (derivationComp (B := R) π (cotangentLinearEquiv f)),
    fun χ x hx ↦ ?_⟩
  rw [lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace _ hx,
    algEquivSelf_cotangentLinearEquiv_apply]
  simp [f]

/-- **Adjoint weight spaces are orthogonal for the Killing form** unless their weights are
opposite. Let `π` be the coordinate morphism of a homomorphism from a split torus to `G`, over a
domain of characteristic zero. The Killing form of the Lie algebra of `G` pairs the weight spaces of
the characters `α` and `β` to zero when `α + β ≠ 0`. -/
theorem killingForm_eq_zero_of_mem_adjointWeightSpace [IsDomain R] [CharZero R] {σ : Type*}
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative (σ →₀ ℤ))} {α β : σ →₀ ℤ} (hαβ : α + β ≠ 0)
    {x y : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ adjointWeightSpace π (Multiplicative.ofAdd α))
    (hy : y ∈ adjointWeightSpace π (Multiplicative.ofAdd β)) :
    killingForm R (Module.Dual R (Bialgebra.CotangentSpace R H)) x y = 0 := by
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hαβ
  -- Some vector `t` acts on the weight space of each character by its `j`-th exponent.
  obtain ⟨t, ht⟩ := exists_forall_lie_eq_apply_smul π
    ((Int.castAddHom R).comp (FunLike.evalAddMonoidHom (σ →₀ ℤ) j))
  let κ := killingForm R (Module.Dual R (Bialgebra.CotangentSpace R H))
  -- Invariance under the torus gives `(α j + β j) κ(x, y) = 0`.
  have h : κ ⁅x, t⁆ y = κ x ⁅t, y⁆ := LieModule.traceForm_apply_lie_apply _ _ _ x t y
  rw [← lie_skew, ht α x hx, ht β y hy] at h
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_neg, LinearMap.neg_apply,
    LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at h
  simp only [FunLike.evalAddMonoidHom_apply, Int.coe_castAddHom] at h
  have hmul : ((α j + β j : ℤ) : R) * κ x y = 0 := by
    push_cast
    linear_combination -h
  exact (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hj)

end Bracket

end Derivation

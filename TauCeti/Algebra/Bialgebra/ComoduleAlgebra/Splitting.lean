/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Adjoint
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct

import TauCeti.Algebra.HopfAlgebra.HopfModule.Basic

/-!
# Split comodule algebras and Radford's projection theorem

Let `K` be a Hopf algebra with antipode `S`, `A` a right `K`-comodule algebra and `γ : K → A` a
homomorphism of algebras that commutes with the coactions, `ρ(γ k) = γ(k₁) ⊗ k₂`. Then the
coinvariants `A^{co K}` are stable under the adjoint action `k · r = γ(k₁) r γ(S k₂)`, and
`r # k ↦ r γ(k)` is an isomorphism of algebras `A^{co K} # K ≃ A`, with inverse
`a ↦ a₀ γ(S a₁) # a₂`.

If `π : H → K` and `γ : K → H` are homomorphisms of bialgebras with `π ∘ γ = id`, this applies to
the coaction `h ↦ h₁ ⊗ π(h₂)` on `H`. The result is the algebra part of Radford's projection
theorem: `H^{co π} # K ≃ H`, with inverse `h ↦ h₁ γ(S π(h₂)) # π(h₃)`.

The map `γ` makes `A` a right `K`-Hopf module. So the statement on the underlying modules is the
fundamental theorem of Hopf modules, `TauCeti.RightHopfModule.coinvariantTensorEquiv`. The new part
is the action on the coinvariants and the compatibility with the products.

## Main definitions and results

* `TauCeti.ComoduleAlgebra.adjointCoinvariants`: the adjoint action on the coinvariants.
* `TauCeti.ComoduleAlgebra.coinvariantsProj`: the projection `a ↦ a₀ γ(S a₁)` onto the coinvariants.
* `TauCeti.ComoduleAlgebra.smashProductEquiv`: the isomorphism of algebras `A^{co K} # K ≃ A`.
* `BialgHom.smashProductEquivOfRightInverse`: Radford's isomorphism of algebras `H^{co π} # K ≃ H`.

## References

* D. E. Radford, *The structure of Hopf algebras with a projection*, J. Algebra 92 (1985),
  Theorem 3.
* N. Andruskiewitsch, H.-J. Schneider, *Pointed Hopf algebras*, §1.5.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, §7.2.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra HopfAlgebra

namespace TauCeti.ComoduleAlgebra

open LeftModuleAlgebra

universe u v w

variable {R : Type u} {K : Type v} {A : Type w} [CommSemiring R] [Semiring K] [HopfAlgebra R K]
  [Semiring A] [Algebra R A]

/-! ### The Hopf module of a colinear algebra map -/

/-- The right `K`-module structure `a · k = a γ(k)` on `A`. -/
@[implicit_reducible]
private def rightModule (γ : K →ₐ[R] A) : Module Kᵐᵒᵖ A :=
  Module.compHom A (AlgHom.op γ).toRingHom

private theorem rightModule_op_smul (γ : K →ₐ[R] A) (k : K) (a : A) :
    letI := rightModule γ
    MulOpposite.op k • a = a * γ k :=
  rfl

private theorem rightModule_isScalarTower (γ : K →ₐ[R] A) :
    letI := rightModule γ
    IsScalarTower R Kᵐᵒᵖ A :=
  letI := rightModule γ
  ⟨fun c k a => by
    induction k with
    | h k => rw [← MulOpposite.op_smul, rightModule_op_smul, rightModule_op_smul, map_smul,
        mul_smul_comm]⟩

variable [ComoduleAlgebra R K A]

private theorem isRightHopfModule {γ : K →ₐ[R] A}
    (hγ : ∀ k, Comodule.coact (R := R) (C := K) (γ k) =
      Algebra.TensorProduct.map γ (AlgHom.id R K) (comul k)) :
    letI := rightModule γ
    haveI := rightModule_isScalarTower γ
    IsRightHopfModule R K A :=
  letI := rightModule γ
  haveI := rightModule_isScalarTower γ
  ⟨fun k a => by
    rw [rightModule_op_smul, coact_mul, hγ, ← (ℛ R k).eq]
    induction Comodule.coact (R := R) (C := K) a using TensorProduct.inductionOn with
    | add x y hx hy => simp only [add_mul, TensorProduct.add_tmul, map_add, hx, hy]
    | tmul b l =>
      simp [Finset.mul_sum, TensorProduct.tmul_sum, rightModule_op_smul]⟩

/-! ### The projection and the action on the coinvariants -/

variable (γ : K →ₐ[R] A)
  (hγ : ∀ k, Comodule.coact (R := R) (C := K) (γ k) =
    Algebra.TensorProduct.map γ (AlgHom.id R K) (comul k))

/-- The projection `a ↦ a₀ γ(S a₁)` of a comodule algebra onto its coinvariants, for a colinear
algebra map `γ : K → A`. -/
noncomputable def coinvariantsProj : A →ₗ[R] coinvariants R K A :=
  letI := rightModule γ
  haveI := rightModule_isScalarTower γ
  haveI := isRightHopfModule hγ
  (Subalgebra.toSubmoduleEquiv _).toLinearMap ∘ₗ
    (RightHopfModule.coinvariantProj R K A).codRestrict
      (Subalgebra.toSubmodule (coinvariants R K A))
      fun a => mem_coinvariants.mpr (RightHopfModule.coact_coinvariantProj a)

/-- The projection `a ↦ a₀ γ(S a₁)` for any finite sum presentation of the coaction. -/
theorem coe_coinvariantsProj_eq_sum {a : A} {ι : Type*} (s : Finset ι) (a₀ : ι → A) (a₁ : ι → K)
    (ha : ∑ i ∈ s, a₀ i ⊗ₜ[R] a₁ i = Comodule.coact (R := R) (C := K) a) :
    (coinvariantsProj γ hγ a : A) = ∑ i ∈ s, a₀ i * γ (antipode R (a₁ i)) :=
  letI := rightModule γ
  haveI := rightModule_isScalarTower γ
  RightHopfModule.coinvariantProj_eq_sum s a₀ a₁ ha

/-- The projection onto the coinvariants is the identity on the coinvariants. -/
@[simp]
theorem coinvariantsProj_coe (r : coinvariants R K A) : coinvariantsProj γ hγ r = r :=
  Subtype.ext <| by
    rw [coe_coinvariantsProj_eq_sum γ hγ {()} (fun _ => r) (fun _ => 1)
      (by simpa using (mem_coinvariants.mp r.property).symm)]
    simp

/-- On coinvariants the adjoint action along `γ` is `k · r = coinvariantsProj (γ(k) r)`. -/
theorem coe_coinvariantsProj_mul (k : K) (r : coinvariants R K A) :
    (coinvariantsProj γ hγ (γ k * r) : A) = (adjoint γ).action k r := by
  rw [adjoint_action_eq_sum γ (ℛ R k)]
  refine coe_coinvariantsProj_eq_sum γ hγ _ (fun i => γ ((ℛ R k).left i) * r) _ ?_
  rw [coact_mul, hγ, mem_coinvariants.mp r.property, ← (ℛ R k).eq]
  simp [Finset.sum_mul]

/-- The adjoint action `k · r = γ(k₁) r γ(S k₂)` on the coinvariants of a comodule algebra, for a
colinear algebra map `γ : K → A`. -/
noncomputable def adjointCoinvariants : LeftModuleAlgebra R K (coinvariants R K A) :=
  (adjoint γ).restrictSubalgebra _ fun k r hr =>
    coe_coinvariantsProj_mul γ hγ k ⟨r, hr⟩ ▸ (coinvariantsProj γ hγ (γ k * r)).property

@[simp]
theorem coe_adjointCoinvariants_action (k : K) (r : coinvariants R K A) :
    ((adjointCoinvariants γ hγ).action k r : A) = (adjoint γ).action k r :=
  coe_restrictSubalgebra_action _ _ _ k r

/-! ### The isomorphism with the smash product -/

/-- The inclusion of the coinvariants and `γ` satisfy the covariance relation of the smash
product. -/
theorem smashCompatible_adjointCoinvariants :
    (adjointCoinvariants γ hγ).SmashCompatible (coinvariants R K A).val γ :=
  (smashCompatible_iff (ℛ R)).mpr fun k r => by
    simpa using (smashCompatible_adjoint γ).mul_eq_sum (ℛ R k) (r : A)

/-- The linear equivalence `r ⊗ k ↦ r γ(k)` of the fundamental theorem of Hopf modules. -/
private noncomputable def tensorEquiv : coinvariants R K A ⊗[R] K ≃ₗ[R] A :=
  letI := rightModule γ
  haveI := rightModule_isScalarTower γ
  haveI := isRightHopfModule hγ
  (TensorProduct.congr ((Subalgebra.toSubmoduleEquiv _).symm ≪≫ₗ
    LinearEquiv.ofEq _ _ toSubmodule_coinvariants) (LinearEquiv.refl R K)) ≪≫ₗ
      RightHopfModule.coinvariantTensorEquiv R K A

private theorem tensorEquiv_tmul (r : coinvariants R K A) (k : K) :
    tensorEquiv γ hγ (r ⊗ₜ[R] k) = r * γ k :=
  letI := rightModule γ
  haveI := rightModule_isScalarTower γ
  haveI := isRightHopfModule hγ
  RightHopfModule.coinvariantTensorEquiv_tmul (LinearEquiv.ofEq _ _ toSubmodule_coinvariants
    ((Subalgebra.toSubmoduleEquiv (coinvariants R K A)).symm r)) k

private theorem tensorEquiv_symm_apply (a : A) :
    (tensorEquiv γ hγ).symm a =
      (coinvariantsProj γ hγ).rTensor K (Comodule.coact (R := R) (C := K) a) := by
  let := rightModule γ
  have := rightModule_isScalarTower γ
  have := isRightHopfModule hγ
  rw [LinearEquiv.symm_apply_eq]
  refine ((RightHopfModule.coinvariantTensorEquiv R K A).apply_symm_apply a).symm.trans ?_
  rw [RightHopfModule.coinvariantTensorEquiv_symm_apply]
  induction Comodule.coact (R := R) (C := K) a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b k =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, tensorEquiv_tmul,
      RightHopfModule.coinvariantTensorEquiv_tmul, RightHopfModule.coe_toFixedSubcomodule,
      rightModule_op_smul]
    -- Both projections are defined by `RightHopfModule.coinvariantProj`.
    rfl

/-- **Split comodule algebras are smash products.** For a colinear algebra map `γ : K → A` from a
Hopf algebra to a `K`-comodule algebra, `r # k ↦ r γ(k)` is an isomorphism of algebras from the
smash product of the coinvariants with `K` to `A`. -/
noncomputable def smashProductEquiv : SmashProduct (adjointCoinvariants γ hγ) ≃ₐ[R] A :=
  AlgEquiv.ofBijective (SmashProduct.lift _ γ (smashCompatible_adjointCoinvariants γ hγ)) <| by
    have h : ⇑(SmashProduct.lift _ γ (smashCompatible_adjointCoinvariants γ hγ)) =
        ⇑(SmashProduct.linearEquivTensor _ ≪≫ₗ tensorEquiv γ hγ) :=
      congrArg DFunLike.coe (SmashProduct.lhom_ext
        (f := (SmashProduct.lift _ γ (smashCompatible_adjointCoinvariants γ hγ)).toLinearMap)
        (g := (SmashProduct.linearEquivTensor _ ≪≫ₗ tensorEquiv γ hγ).toLinearMap)
        fun r k => by simp [tensorEquiv_tmul])
    rw [h]
    exact LinearEquiv.bijective _

@[simp]
theorem smashProductEquiv_pure (r : coinvariants R K A) (k : K) :
    smashProductEquiv γ hγ (SmashProduct.pure r k) = r * γ k :=
  SmashProduct.lift_pure _ r k

/-- The inverse of `smashProductEquiv` is `a ↦ a₀ γ(S a₁) # a₂`: it applies `coinvariantsProj` to
the left leg of the coaction. -/
theorem smashProductEquiv_symm_apply (a : A) :
    (smashProductEquiv γ hγ).symm a = (SmashProduct.linearEquivTensor _).symm
      ((coinvariantsProj γ hγ).rTensor K (Comodule.coact (R := R) (C := K) a)) := by
  rw [AlgEquiv.symm_apply_eq, ← tensorEquiv_symm_apply]
  obtain ⟨x, rfl⟩ := (tensorEquiv γ hγ).surjective a
  rw [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, ← hx, ← hy]
  | tmul r k => simp [tensorEquiv_tmul]

end TauCeti.ComoduleAlgebra

/-! ### Radford's projection theorem -/

namespace BialgHom

open TauCeti TauCeti.LeftModuleAlgebra

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [HopfAlgebra R K] (π : H →ₐc[R] K) (γ : K →ₐc[R] H)
  (h : π.comp γ = BialgHom.id R K)

include h in
/-- A bialgebra section `γ` of `π` is colinear for the coaction `h ↦ h₁ ⊗ π(h₂)`. -/
theorem corestrict_coact_apply_of_rightInverse (k : K) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    Comodule.coact (R := R) (C := K) ((γ : K →ₐ[R] H) k) =
      Algebra.TensorProduct.map (γ : K →ₐ[R] H) (AlgHom.id R K) (comul k) := by
  rw [ComoduleAlgebra.corestrict_coact_apply]
  have hγ : comul (R := R) (γ k) = TensorProduct.map (γ : K →ₗ[R] H) (γ : K →ₗ[R] H) (comul k) :=
    (CoalgHomClass.map_comp_comul_apply γ k).symm
  have hπ (x : K) : π (γ x) = x := DFunLike.congr_fun h x
  refine (congrArg _ hγ).trans ?_
  rw [← (ℛ R k).eq]
  simp [hπ]

/-- **Radford's projection theorem, algebra part.** Let `π : H → K` be a homomorphism from a
bialgebra to a Hopf algebra and `γ` a homomorphism of bialgebras with `π ∘ γ = id`. Then
`r # k ↦ r γ(k)` is an isomorphism of algebras from the smash product of the coinvariants
`{r | r₁ ⊗ π(r₂) = r ⊗ 1}` with `K`, for the adjoint action along `γ`, to `H`. -/
noncomputable def smashProductEquivOfRightInverse :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    SmashProduct (ComoduleAlgebra.adjointCoinvariants (γ : K →ₐ[R] H)
      (corestrict_coact_apply_of_rightInverse π γ h)) ≃ₐ[R] H :=
  letI := ComoduleAlgebra.Corestrict (A := H) π
  ComoduleAlgebra.smashProductEquiv (γ : K →ₐ[R] H) (corestrict_coact_apply_of_rightInverse π γ h)

@[simp]
theorem smashProductEquivOfRightInverse_pure :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    ∀ (r : ComoduleAlgebra.coinvariants R K H) (k : K),
      smashProductEquivOfRightInverse π γ h (SmashProduct.pure r k) = r * γ k :=
  letI := ComoduleAlgebra.Corestrict (A := H) π
  ComoduleAlgebra.smashProductEquiv_pure (γ : K →ₐ[R] H) _

/-- The inverse of Radford's isomorphism is `x ↦ x₁ γ(S π(x₂)) # π(x₃)`. Here the first factor is
the projection onto the coinvariants, applied to the left leg of the coproduct; its formula is
`coe_coinvariantsProj_of_rightInverse`. -/
theorem smashProductEquivOfRightInverse_symm_apply {x : H} {ι : Type*} (r : Repr R x ι) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    (smashProductEquivOfRightInverse π γ h).symm x =
      ∑ i ∈ r.index, SmashProduct.pure (ComoduleAlgebra.coinvariantsProj (γ : K →ₐ[R] H)
        (corestrict_coact_apply_of_rightInverse π γ h) (r.left i)) (π (r.right i)) := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  refine (ComoduleAlgebra.smashProductEquiv_symm_apply (γ : K →ₐ[R] H) _ x).trans ?_
  rw [ComoduleAlgebra.corestrict_coact_apply]
  refine (congrArg (fun z => (SmashProduct.linearEquivTensor _).symm (LinearMap.rTensor K _
    (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom z))) r.eq.symm).trans ?_
  simp

/-- The projection of Radford's theorem is `x ↦ x₁ γ(S π(x₂))`. -/
theorem coe_coinvariantsProj_of_rightInverse {x : H} {ι : Type*} (r : Repr R x ι) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    (ComoduleAlgebra.coinvariantsProj (γ : K →ₐ[R] H)
      (corestrict_coact_apply_of_rightInverse π γ h) x : H) =
        ∑ i ∈ r.index, r.left i * γ (antipode R (π (r.right i))) := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  refine ComoduleAlgebra.coe_coinvariantsProj_eq_sum (γ : K →ₐ[R] H) _ r.index r.left
    (fun i => π (r.right i)) ?_
  rw [ComoduleAlgebra.corestrict_coact_apply]
  refine Eq.trans ?_ (congrArg (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom) r.eq)
  simp

end BialgHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Adjoint
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct

public import TauCeti.Algebra.HopfAlgebra.HopfModule.Basic
public import TauCeti.Algebra.Algebra.Tower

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

* `AlgHom.adjointActionCoinvariants`: the adjoint action on the coinvariants.
* `AlgHom.coinvariantsProj`: the projection `a ↦ a₀ γ(S a₁)` onto the coinvariants.
* `AlgHom.smashProductEquiv`: the isomorphism of algebras `A^{co K} # K ≃ A`.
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

namespace AlgHom

open TauCeti TauCeti.ComoduleAlgebra TauCeti.LeftModuleAlgebra

universe u v w

/-! ### The Hopf module of a colinear algebra map -/

section

variable {R : Type u} {K : Type v} {A : Type w} [CommSemiring R] [Semiring K] [Bialgebra R K]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R K A]

/-- A colinear algebra map makes the comodule algebra a right Hopf module. -/
theorem isRightHopfModule (γ : K →ₐ[R] A)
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
      simp [Finset.mul_sum, TensorProduct.tmul_sum]⟩

end

variable {R : Type u} {K : Type v} {A : Type w} [CommSemiring R] [Semiring K] [HopfAlgebra R K]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R K A]

/-! ### The projection and the action on the coinvariants -/

variable (γ : K →ₐ[R] A)
  (hγ : ∀ k, Comodule.coact (R := R) (C := K) (γ k) =
    Algebra.TensorProduct.map γ (AlgHom.id R K) (comul k))

/-- The projection `a ↦ a₀ γ(S a₁)` of a comodule algebra onto its coinvariants, for a colinear
algebra map `γ : K → A`. -/
noncomputable def coinvariantsProj : A →ₗ[R] coinvariants R K A :=
  letI := rightModule γ
  haveI : IsScalarTower R Kᵐᵒᵖ A := rightModule_isScalarTower γ
  haveI : IsRightHopfModule R K A := isRightHopfModule γ hγ
  (coinvariantsEquivFixedSubcomodule R K A).symm.toLinearMap ∘ₗ
    RightHopfModule.toFixedSubcomodule R K A

/-- The projection `a ↦ a₀ γ(S a₁)` for any finite sum presentation of the coaction. -/
theorem coe_coinvariantsProj_eq_sum {a : A} {ι : Type*} (s : Finset ι) (a₀ : ι → A) (a₁ : ι → K)
    (ha : ∑ i ∈ s, a₀ i ⊗ₜ[R] a₁ i = Comodule.coact (R := R) (C := K) a) :
    (coinvariantsProj γ hγ a : A) = ∑ i ∈ s, a₀ i * γ (antipode R (a₁ i)) := by
  let _ := rightModule γ
  let _ : IsScalarTower R Kᵐᵒᵖ A := rightModule_isScalarTower γ
  let _ : IsRightHopfModule R K A := isRightHopfModule γ hγ
  simp only [coinvariantsProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coe_coinvariantsEquivFixedSubcomodule_symm_apply, RightHopfModule.coe_toFixedSubcomodule]
  rw [RightHopfModule.coinvariantProj_eq_sum s a₀ a₁ ha]
  simp

/-- The projection onto the coinvariants is the identity on the coinvariants. -/
@[simp]
theorem coinvariantsProj_coe (r : coinvariants R K A) : coinvariantsProj γ hγ r = r := by
  let _ := rightModule γ
  let _ : IsScalarTower R Kᵐᵒᵖ A := rightModule_isScalarTower γ
  let _ : IsRightHopfModule R K A := isRightHopfModule γ hγ
  simp only [coinvariantsProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← coe_coinvariantsEquivFixedSubcomodule_apply r,
    RightHopfModule.toFixedSubcomodule_coe, LinearEquiv.symm_apply_apply]

/-- Right multiplication by `γ k` acts on the projection by the counit of `k`. -/
@[simp]
theorem coinvariantsProj_mul_right (a : A) (k : K) :
    coinvariantsProj γ hγ (a * γ k) = counit (R := R) k • coinvariantsProj γ hγ a := by
  let _ := rightModule γ
  let _ : IsScalarTower R Kᵐᵒᵖ A := rightModule_isScalarTower γ
  let _ : IsRightHopfModule R K A := isRightHopfModule γ hγ
  rw [← rightModule_op_smul γ k a]
  simp only [coinvariantsProj, LinearMap.comp_apply,
    RightHopfModule.toFixedSubcomodule_op_smul, map_smul]

/-- On coinvariants the adjoint action along `γ` is `k · r = coinvariantsProj (γ(k) r)`. -/
theorem coe_coinvariantsProj_mul (k : K) (r : coinvariants R K A) :
    (coinvariantsProj γ hγ (γ k * r) : A) = (adjointAction γ).action k r := by
  rw [adjointAction_action_eq_sum γ (ℛ R k)]
  refine coe_coinvariantsProj_eq_sum γ hγ _ (fun i => γ ((ℛ R k).left i) * r) _ ?_
  rw [coact_mul, hγ, mem_coinvariants.mp r.property, ← (ℛ R k).eq]
  simp [Finset.sum_mul]

/-- The adjoint action `k · r = γ(k₁) r γ(S k₂)` on the coinvariants of a comodule algebra, for a
colinear algebra map `γ : K → A`. -/
noncomputable def adjointActionCoinvariants : LeftModuleAlgebra R K (coinvariants R K A) :=
  (adjointAction γ).restrictSubalgebra _ fun k r hr =>
    coe_coinvariantsProj_mul γ hγ k ⟨r, hr⟩ ▸ (coinvariantsProj γ hγ (γ k * r)).property

/-- The restricted action agrees with the adjoint action after inclusion. -/
@[simp]
theorem coe_adjointActionCoinvariants_action (k : K) (r : coinvariants R K A) :
    ((adjointActionCoinvariants γ hγ).action k r : A) = (adjointAction γ).action k r :=
  coe_restrictSubalgebra_action _ _ _ k r

/-! ### The isomorphism with the smash product -/

/-- The inclusion of the coinvariants and `γ` satisfy the covariance relation of the smash
product. -/
theorem smashCompatible_adjointActionCoinvariants :
    (adjointActionCoinvariants γ hγ).SmashCompatible (coinvariants R K A).val γ :=
  (smashCompatible_iff (ℛ R)).mpr fun k r => by
    simpa using (smashCompatible_adjointAction γ).mul_eq_sum (ℛ R k) (r : A)

/-- The linear equivalence `r ⊗ k ↦ r γ(k)` of the fundamental theorem of Hopf modules. -/
private noncomputable def tensorEquiv : coinvariants R K A ⊗[R] K ≃ₗ[R] A :=
  letI := rightModule γ
  haveI : IsScalarTower R Kᵐᵒᵖ A := rightModule_isScalarTower γ
  haveI : IsRightHopfModule R K A := isRightHopfModule γ hγ
  TensorProduct.congr (coinvariantsEquivFixedSubcomodule R K A) (LinearEquiv.refl R K) ≪≫ₗ
    RightHopfModule.coinvariantTensorEquiv R K A

/-- The linear equivalence sends a pure tensor to the product. -/
private theorem tensorEquiv_tmul (r : coinvariants R K A) (k : K) :
    tensorEquiv γ hγ (r ⊗ₜ[R] k) = r * γ k := by
  let _ := rightModule γ
  let _ : IsScalarTower R Kᵐᵒᵖ A := rightModule_isScalarTower γ
  let _ : IsRightHopfModule R K A := isRightHopfModule γ hγ
  simp [tensorEquiv, RightHopfModule.coinvariantTensorEquiv_tmul]

/-- The inverse applies the projection to the first leg of the coaction. -/
private theorem tensorEquiv_symm_apply (a : A) :
    (tensorEquiv γ hγ).symm a =
      (coinvariantsProj γ hγ).rTensor K (Comodule.coact (R := R) (C := K) a) := by
  let _ := rightModule γ
  let _ : IsScalarTower R Kᵐᵒᵖ A := rightModule_isScalarTower γ
  let _ : IsRightHopfModule R K A := isRightHopfModule γ hγ
  rw [coinvariantsProj, LinearMap.rTensor_comp_apply]
  exact congrArg ((coinvariantsEquivFixedSubcomodule R K A).symm.toLinearMap.rTensor K)
    (RightHopfModule.coinvariantTensorEquiv_symm_apply a)

/-- **Split comodule algebras are smash products.** For a colinear algebra map `γ : K → A` from a
Hopf algebra to a `K`-comodule algebra, `r # k ↦ r γ(k)` is an isomorphism of algebras from the
smash product of the coinvariants with `K` to `A`. -/
noncomputable def smashProductEquiv : SmashProduct (adjointActionCoinvariants γ hγ) ≃ₐ[R] A :=
  AlgEquiv.ofLinearEquiv (SmashProduct.linearEquivTensor _ ≪≫ₗ tensorEquiv γ hγ) <| by
    have h : ⇑(SmashProduct.lift _ γ (smashCompatible_adjointActionCoinvariants γ hγ)) =
        ⇑(SmashProduct.linearEquivTensor _ ≪≫ₗ tensorEquiv γ hγ) :=
      congrArg DFunLike.coe (SmashProduct.lhom_ext
        (f := (SmashProduct.lift _ γ (smashCompatible_adjointActionCoinvariants γ hγ)).toLinearMap)
        (g := (SmashProduct.linearEquivTensor _ ≪≫ₗ tensorEquiv γ hγ).toLinearMap)
        fun r k => by simp [tensorEquiv_tmul])
    rw [← h]
    exact map_mul _

/-- The smash product equivalence sends a pure element to the product. -/
@[simp]
theorem smashProductEquiv_pure (r : coinvariants R K A) (k : K) :
    smashProductEquiv γ hγ (SmashProduct.pure r k) = r * γ k :=
  (congrArg (tensorEquiv γ hγ)
    (SmashProduct.linearEquivTensor_pure (μ := adjointActionCoinvariants γ hγ) r k)).trans
      (tensorEquiv_tmul γ hγ r k)

/-- The inverse of `smashProductEquiv` is `a ↦ a₀ γ(S a₁) # a₂`: it applies `coinvariantsProj` to
the left leg of the coaction. -/
theorem smashProductEquiv_symm_apply (a : A) :
    (smashProductEquiv γ hγ).symm a = (SmashProduct.linearEquivTensor _).symm
      ((coinvariantsProj γ hγ).rTensor K (Comodule.coact (R := R) (C := K) a)) :=
  congrArg (SmashProduct.linearEquivTensor (adjointActionCoinvariants γ hγ)).symm
    (tensorEquiv_symm_apply γ hγ a)

end AlgHom

/-! ### Radford's projection theorem -/

namespace BialgHom

open TauCeti TauCeti.LeftModuleAlgebra

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [HopfAlgebra R K] (π : H →ₐc[R] K) (γ : K →ₐc[R] H)
  (h : π.comp γ = BialgHom.id R K)

/-- **Radford's projection theorem, algebra part.** Let `π : H → K` be a homomorphism from a
bialgebra to a Hopf algebra and `γ` a homomorphism of bialgebras with `π ∘ γ = id`. Then
`r # k ↦ r γ(k)` is an isomorphism of algebras from the smash product of the coinvariants
`{r | r₁ ⊗ π(r₂) = r ⊗ 1}` with `K`, for the adjoint action along `γ`, to `H`. -/
noncomputable def smashProductEquivOfRightInverse :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    SmashProduct (AlgHom.adjointActionCoinvariants (γ : K →ₐ[R] H)
      (corestrict_coact_apply_of_rightInverse π γ h)) ≃ₐ[R] H :=
  letI := ComoduleAlgebra.Corestrict (A := H) π
  AlgHom.smashProductEquiv (γ : K →ₐ[R] H) (corestrict_coact_apply_of_rightInverse π γ h)

/-- The Radford isomorphism sends a pure element to the product. -/
@[simp]
theorem smashProductEquivOfRightInverse_pure :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    ∀ (r : ComoduleAlgebra.coinvariants R K H) (k : K),
      smashProductEquivOfRightInverse π γ h (SmashProduct.pure r k) = r * γ k :=
  letI := ComoduleAlgebra.Corestrict (A := H) π
  AlgHom.smashProductEquiv_pure (γ : K →ₐ[R] H) _

/-- The inverse of Radford's isomorphism is `x ↦ x₁ γ(S π(x₂)) # π(x₃)`. Here the first factor is
the projection onto the coinvariants, applied to the left leg of the coproduct; its formula is
`coe_coinvariantsProj_of_rightInverse`. -/
theorem smashProductEquivOfRightInverse_symm_apply {x : H} {ι : Type*} (r : Repr R x ι) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    (smashProductEquivOfRightInverse π γ h).symm x =
      ∑ i ∈ r.index, SmashProduct.pure (AlgHom.coinvariantsProj (γ : K →ₐ[R] H)
        (corestrict_coact_apply_of_rightInverse π γ h) (r.left i)) (π (r.right i)) := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  refine (AlgHom.smashProductEquiv_symm_apply (γ : K →ₐ[R] H) _ x).trans ?_
  rw [ComoduleAlgebra.corestrict_coact_apply]
  refine (congrArg (fun z => (SmashProduct.linearEquivTensor _).symm (LinearMap.rTensor K _
    (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom z))) r.eq.symm).trans ?_
  simp

/-- The projection of Radford's theorem is `x ↦ x₁ γ(S π(x₂))`. -/
theorem coe_coinvariantsProj_of_rightInverse {x : H} {ι : Type*} (r : Repr R x ι) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    (AlgHom.coinvariantsProj (γ : K →ₐ[R] H)
      (corestrict_coact_apply_of_rightInverse π γ h) x : H) =
        ∑ i ∈ r.index, r.left i * γ (antipode R (π (r.right i))) := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  refine AlgHom.coe_coinvariantsProj_eq_sum (γ : K →ₐ[R] H) _ r.index r.left
    (fun i => π (r.right i)) ?_
  rw [ComoduleAlgebra.corestrict_coact_apply]
  refine Eq.trans ?_ (congrArg (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom) r.eq)
  simp

end BialgHom

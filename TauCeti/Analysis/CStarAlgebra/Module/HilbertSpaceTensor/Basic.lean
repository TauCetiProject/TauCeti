/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.MulOpposite
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Standard
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced

/-!
# The Hilbert module `H ⊗ A`

For a complex inner product space `H` and a C⋆-algebra `A`, the Hilbert `A`-module `H ⊗ A` is the
completion of the algebraic tensor product `H ⊗[ℂ] A` for
`⟨ξ ⊗ a, η ⊗ b⟩_A = ⟪ξ, η⟫ • (star a * b)`. It is the interior tensor product of `H`, viewed as a
right Hilbert `ℂ`-module, with the right self-module of `A`, on which `ℂ` acts by scalars.

A Hilbert basis of `H` indexed by `ι` identifies `H ⊗ A` with the Hilbert direct sum of `ι` copies
of `A`. In particular `ℓ²(ℕ) ⊗ A` is the standard module `H_A`, through `ξ ⊗ a ↦ (ξ n • a)ₙ`.

## Main declarations

* `TauCeti.HilbertSpaceTensor H A`: the Hilbert `A`-module `H ⊗ A`, with elementary tensors
  `TauCeti.HilbertSpaceTensor.tmul` and the dense linear map
  `TauCeti.HilbertSpaceTensor.ofTensor` from `H ⊗[ℂ] A`.
* `TauCeti.HilbertSpaceTensor.liftCLM`: extension of a bounded linear map from `H ⊗[ℂ] A`.
* `TauCeti.HilbertSpaceTensor.unitaryHilbertSum`: `H ⊗ A ≅ ⊕_ι A` for a Hilbert basis of `H`.
* `TauCeti.HilbertSpaceTensor.unitaryStandardModule`: `ℓ²(ℕ) ⊗ A ≅ H_A`.
* `TauCeti.HilbertSpaceTensor.unitaryPi`: `H ⊗ A ≅ A^n` for a finite orthonormal basis of `H`.
* `TauCeti.HilbertSpaceTensor.congr`: the module unitary `H ⊗ A ≅ H' ⊗ A` induced by a unitary of
  Hilbert spaces.
* `TauCeti.HilbertSpaceTensor.mapCoeff`: the map `H ⊗ A → H ⊗ A'` induced by a `⋆`-homomorphism
  of coefficients.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct
open scoped ComplexOrder InnerProductSpace TauCeti.ComplexRightModule WithCStarModule

namespace TauCeti

section ScalarAction

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The action of `ℂ` by scalars on the right self-module of `A`. -/
noncomputable def HilbertSpaceTensor.scalarAction : ℂ →⋆ₙₐ[ℂ] AdjointableMap Aᵐᵒᵖ A A where
  toFun c := c • 1
  map_smul' c d := by rw [MonoidHom.id_apply, smul_eq_mul, mul_smul]
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _
  map_mul' c d := by rw [smul_mul_smul_comm, mul_one]
  map_star' c := by rw [star_smul, star_one]

@[simp]
theorem HilbertSpaceTensor.scalarAction_apply_apply (c : ℂ) (a : A) :
    HilbertSpaceTensor.scalarAction A c a = c • a := by
  change (c • (1 : AdjointableMap Aᵐᵒᵖ A A)) a = c • a
  rw [smul_apply, IsOneApplyEqSelf.one_apply_eq_self]

end ScalarAction

variable (H A : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The Hilbert `A`-module `H ⊗ A`: the completion of the algebraic tensor product `H ⊗[ℂ] A` for
`⟨ξ ⊗ a, η ⊗ b⟩_A = ⟪ξ, η⟫ • (star a * b)`. -/
noncomputable def HilbertSpaceTensor : Type _ :=
  InteriorTensorProduct H (HilbertSpaceTensor.scalarAction A)

namespace HilbertSpaceTensor

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (NormedAddCommGroup (InteriorTensorProduct H (HilbertSpaceTensor.scalarAction A)))

noncomputable instance instNormedSpace : NormedSpace ℂ (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (NormedSpace ℂ (InteriorTensorProduct H (HilbertSpaceTensor.scalarAction A)))

instance instCompleteSpace : CompleteSpace (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (CompleteSpace (InteriorTensorProduct H (HilbertSpaceTensor.scalarAction A)))

noncomputable instance instSMul : SMul Aᵐᵒᵖ (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (SMul Aᵐᵒᵖ (InteriorTensorProduct H (HilbertSpaceTensor.scalarAction A)))

noncomputable instance instCStarModule : CStarModule Aᵐᵒᵖ (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (CStarModule Aᵐᵒᵖ (InteriorTensorProduct H (HilbertSpaceTensor.scalarAction A)))

/-- The algebraic tensor product `H ⊗[ℂ] A` mapped into `H ⊗ A`. -/
noncomputable def ofTensor : H ⊗[ℂ] A →ₗ[ℂ] HilbertSpaceTensor H A :=
  InteriorTensorProduct.ofTensor H (scalarAction A)

variable {H A}

/-- The elementary tensor `ξ ⊗ a` of `H ⊗ A`. -/
noncomputable def tmul (ξ : H) (a : A) : HilbertSpaceTensor H A :=
  InteriorTensorProduct.tmul H (scalarAction A) ξ a

@[simp]
theorem ofTensor_tmul (ξ : H) (a : A) : ofTensor H A (ξ ⊗ₜ a) = tmul ξ a :=
  InteriorTensorProduct.ofTensor_tmul (φ := scalarAction A) ξ a

variable (H A) in
/-- The algebraic tensor product is dense in `H ⊗ A`. -/
theorem denseRange_ofTensor : DenseRange (ofTensor H A) :=
  InteriorTensorProduct.denseRange_ofTensor H (scalarAction A)

theorem inner_ofTensor_ofTensor (s t : H ⊗[ℂ] A) :
    inner Aᵐᵒᵖ (ofTensor H A s) (ofTensor H A t) =
      InteriorTensor.innerForm (scalarAction A) s t :=
  InteriorTensorProduct.inner_ofTensor_ofTensor (φ := scalarAction A) s t

section Lift

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  (f : H ⊗[ℂ] A →ₗ[ℂ] G) {C : ℝ} (hf : ∀ t, ‖f t‖ ≤ C * ‖ofTensor H A t‖)

/-- A linear map out of `H ⊗[ℂ] A` that is bounded for the norm of `H ⊗ A`, extended to
`H ⊗ A`. -/
noncomputable def liftCLM : HilbertSpaceTensor H A →L[ℂ] G :=
  InteriorTensorProduct.liftCLM <| LinearMap.mkContinuous
    (f ∘ₗ (InteriorTensor.Pre.linearEquivTensor H (scalarAction A)).toLinearMap) C fun t ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        InteriorTensor.Pre.linearEquivTensor_apply]
      exact (hf t.toTensor).trans_eq <| congrArg (C * ·) <|
        InteriorTensorProduct.norm_ofTensor (φ := scalarAction A) t.toTensor

@[simp]
theorem liftCLM_ofTensor (t : H ⊗[ℂ] A) : liftCLM f hf (ofTensor H A t) = f t :=
  (InteriorTensorProduct.liftCLM_ofTensor (φ := scalarAction A) _ t).trans <| by
    rw [LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      InteriorTensor.Pre.linearEquivTensor_apply]

end Lift

@[simp]
theorem inner_tmul_tmul (ξ η : H) (a b : A) :
    inner Aᵐᵒᵖ (tmul ξ a) (tmul η b) = op (⟪ξ, η⟫_ℂ • (star a * b)) := by
  refine (InteriorTensorProduct.inner_tmul_tmul (φ := scalarAction A) ξ η a b).trans ?_
  rw [ComplexRightModule.unop_inner, scalarAction_apply_apply, CStarModule.inner_mulOpposite,
    mul_smul_comm]

@[simp]
theorem zero_tmul (a : A) : tmul (0 : H) a = 0 :=
  InteriorTensorProduct.zero_tmul (φ := scalarAction A) a

@[simp]
theorem tmul_zero (ξ : H) : tmul ξ (0 : A) = 0 :=
  InteriorTensorProduct.tmul_zero (φ := scalarAction A) ξ

theorem add_tmul (ξ η : H) (a : A) : tmul (ξ + η) a = tmul ξ a + tmul η a :=
  InteriorTensorProduct.add_tmul (φ := scalarAction A) ξ η a

theorem tmul_add (ξ : H) (a b : A) : tmul ξ (a + b) = tmul ξ a + tmul ξ b :=
  InteriorTensorProduct.tmul_add (φ := scalarAction A) ξ a b

theorem smul_tmul' (c : ℂ) (ξ : H) (a : A) : c • tmul ξ a = tmul (c • ξ) a :=
  InteriorTensorProduct.smul_tmul' (φ := scalarAction A) c ξ a

@[simp]
theorem tmul_smul (c : ℂ) (ξ : H) (a : A) : tmul ξ (c • a) = c • tmul ξ a :=
  InteriorTensorProduct.tmul_smul (φ := scalarAction A) c ξ a

/-- The right action on elementary tensors: `(ξ ⊗ a) b = ξ ⊗ a b`. -/
@[simp]
theorem op_smul_tmul (b : A) (ξ : H) (a : A) : op b • tmul ξ a = tmul ξ (a * b) :=
  InteriorTensorProduct.coeff_smul_tmul (φ := scalarAction A) (op b) ξ a

/-- `‖ξ ⊗ a‖ = ‖ξ‖ ‖a‖`. -/
@[simp]
theorem norm_tmul (ξ : H) (a : A) : ‖tmul ξ a‖ = ‖ξ‖ * ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [CStarModule.norm_sq_eq Aᵐᵒᵖ, inner_tmul_tmul, MulOpposite.norm_op, norm_smul,
    CStarRing.norm_star_mul_self, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm]
  ring

@[fun_prop]
theorem continuous_tmul : Continuous fun p : H × A ↦ tmul p.1 p.2 :=
  (LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (tmul (H := H) (A := A)) add_tmul (fun c ξ a ↦ (smul_tmul' c ξ a).symm)
      tmul_add fun c ξ a ↦ tmul_smul c ξ a)
    1 fun ξ a ↦ by rw [one_mul]; exact (norm_tmul ξ a).le).continuous₂

variable (H A) in
/-- The elementary tensors span a dense subspace of `H ⊗ A`. -/
theorem topologicalClosure_span_range_tmul :
    (Submodule.span ℂ (Set.range fun p : H × A ↦ tmul p.1 p.2)).topologicalClosure = ⊤ :=
  InteriorTensorProduct.topologicalClosure_span_range_tmul H (scalarAction A)

/-- Continuous linear maps out of `H ⊗ A` that agree on elementary tensors are equal. -/
theorem ext_tmul {G : Type*} [TopologicalSpace G] [AddCommGroup G] [Module ℂ G] [T2Space G]
    {f g : HilbertSpaceTensor H A →L[ℂ] G} (h : ∀ ξ a, f (tmul ξ a) = g (tmul ξ a)) : f = g :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (topologicalClosure_span_range_tmul H A)) (by rintro _ ⟨⟨ξ, a⟩, rfl⟩; exact h ξ a)

/-! ### Hilbert bases -/

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℂ H)

private theorem hasSum_inner_coeff (ξ η : H) (a c : A) :
    HasSum (fun i ↦ inner Aᵐᵒᵖ (b.repr ξ i • a) (b.repr η i • c))
      (op (⟪ξ, η⟫_ℂ • (star a * c))) := by
  have h : (fun i ↦ inner Aᵐᵒᵖ (b.repr ξ i • a) (b.repr η i • c)) =
      fun i ↦ op ((⟪ξ, b i⟫_ℂ * ⟪b i, η⟫_ℂ) • (star a * c)) := by
    funext i
    rw [CStarModule.inner_mulOpposite, star_smul, smul_mul_smul_comm, b.repr_apply_apply,
      b.repr_apply_apply, ← starRingEnd_apply, inner_conj_symm]
  rw [h]
  exact ((b.hasSum_inner_mul_inner ξ η).smul_const (star a * c)).op

private theorem coeff_mem (ξ : H) (a : A) :
    (fun i ↦ b.repr ξ i • a : HilbertSumCarrier fun _ : ι ↦ A) ∈
      hilbertSum Aᵐᵒᵖ fun _ : ι ↦ A :=
  mem_hilbertSum_iff.mpr (hasSum_inner_coeff b ξ ξ a a).summable

private noncomputable def coeffBilinear :
    H →ₗ[ℂ] A →ₗ[ℂ] hilbertSum Aᵐᵒᵖ fun _ : ι ↦ A :=
  LinearMap.mk₂ ℂ (fun ξ a ↦ ⟨fun i ↦ b.repr ξ i • a, coeff_mem b ξ a⟩)
    (fun ξ η a ↦ Subtype.ext <| funext fun i ↦ by
      change b.repr (ξ + η) i • a = b.repr ξ i • a + b.repr η i • a
      rw [map_add, FunLike.coe_add, Pi.add_apply, add_smul])
    (fun c ξ a ↦ Subtype.ext <| funext fun i ↦ by
      change b.repr (c • ξ) i • a = c • b.repr ξ i • a
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_assoc])
    (fun ξ a a' ↦ Subtype.ext <| funext fun i ↦ smul_add (b.repr ξ i) a a')
    fun c ξ a ↦ Subtype.ext <| funext fun i ↦ smul_comm (b.repr ξ i) c a

private noncomputable def coeffMap :
    InteriorTensor.Pre H (scalarAction A) →ₗ[ℂ] hilbertSum Aᵐᵒᵖ fun _ : ι ↦ A :=
  TensorProduct.lift (coeffBilinear b) ∘ₗ
    (InteriorTensor.Pre.linearEquivTensor H (scalarAction A)).toLinearMap

private theorem coeffMap_apply (t : InteriorTensor.Pre H (scalarAction A)) :
    coeffMap b t = TensorProduct.lift (coeffBilinear b) t.toTensor := by
  rw [coeffMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    InteriorTensor.Pre.linearEquivTensor_apply]

private theorem coeffMap_ofTensor_tmul (ξ : H) (a : A) (i : ι) :
    coeffMap b (InteriorTensor.Pre.ofTensor (ξ ⊗ₜ a)) i = b.repr ξ i • a := by
  rw [coeffMap_apply, TensorProduct.lift.tmul]
  rfl

private theorem inner_coeffMap (t t' : InteriorTensor.Pre H (scalarAction A)) :
    inner Aᵐᵒᵖ (coeffMap b t) (coeffMap b t') = inner Aᵐᵒᵖ t t' := by
  have key (u v : H ⊗[ℂ] A) : inner Aᵐᵒᵖ (TensorProduct.lift (coeffBilinear b) u)
      (TensorProduct.lift (coeffBilinear b) v) =
        InteriorTensor.innerForm (scalarAction A) u v := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, map_add, LinearMap.add_apply, ← h₁, ← h₂]
      exact CStarModule.inner_add_left (A := Aᵐᵒᵖ) (E := hilbertSum Aᵐᵒᵖ fun _ : ι ↦ A)
    | tmul ξ a =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        rw [map_add, map_add, ← h₁, ← h₂]
        exact CStarModule.inner_add_right (A := Aᵐᵒᵖ) (E := hilbertSum Aᵐᵒᵖ fun _ : ι ↦ A)
      | tmul η c =>
        rw [InteriorTensor.innerForm_tmul_tmul, ComplexRightModule.unop_inner,
          scalarAction_apply_apply, CStarModule.inner_mulOpposite, mul_smul_comm,
          hilbertSum.inner_def]
        exact (hasSum_inner_coeff b ξ η a c).tsum_eq
  rw [coeffMap_apply, coeffMap_apply, InteriorTensor.Pre.inner_def]
  exact key _ _

private theorem denseRange_coeffMap :
    DenseRange (coeffMap (A := A) b) := by
  classical
  have h : (LinearMap.range (coeffMap (A := A) b)).topologicalClosure = ⊤ := by
    refine hilbertSum.eq_top_of_isClosed_of_single_mem (Submodule.isClosed_topologicalClosure _)
      fun i a ↦ Submodule.le_topologicalClosure _
        ⟨InteriorTensor.Pre.ofTensor (b i ⊗ₜ a), hilbertSum.ext fun j ↦ ?_⟩
    refine (coeffMap_ofTensor_tmul b (b i) a j).trans ?_
    rw [b.repr_self]
    rcases eq_or_ne j i with rfl | hj
    · rw [hilbertSum.single_apply_self, lp.single_apply_self, one_smul]
    · rw [hilbertSum.single_apply_ne hj, lp.single_apply_ne _ _ _ hj, zero_smul]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h

/-- For a Hilbert basis `b` of `H` indexed by `ι`, the module unitary from `H ⊗ A` onto the Hilbert
direct sum of `ι` copies of `A`, sending `ξ ⊗ a` to `(⟪b i, ξ⟫ • a)ᵢ`. -/
noncomputable def unitaryHilbertSum (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (b : HilbertBasis ι ℂ H) :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor H A) (hilbertSum Aᵐᵒᵖ fun _ : ι ↦ A) := by
  classical
  exact InteriorTensorProduct.unitaryOfInner (coeffMap b) (inner_coeffMap b)
    (denseRange_coeffMap b)

@[simp]
theorem unitaryHilbertSum_tmul_apply (ξ : H) (a : A) (i : ι) :
    unitaryHilbertSum A b (tmul ξ a) i = b.repr ξ i • a := by
  have h : unitaryHilbertSum A b (tmul ξ a) =
      coeffMap b (InteriorTensor.Pre.ofTensor (ξ ⊗ₜ a)) :=
    InteriorTensorProduct.unitaryOfInner_tmul (φ := scalarAction A) _ _ _ ξ a
  rw [h]
  exact coeffMap_ofTensor_tmul b ξ a i

/-- The inverse of `unitaryHilbertSum` sends the `i`-th coordinate inclusion of `a` to
`b i ⊗ a`. -/
@[simp]
theorem unitaryHilbertSum_symm_single [DecidableEq ι] (i : ι) (a : A) :
    (unitaryHilbertSum A b).symm (hilbertSum.single Aᵐᵒᵖ (fun _ : ι ↦ A) i a) = tmul (b i) a := by
  rw [CStarModuleUnitary.symm_apply_eq]
  refine hilbertSum.ext fun j ↦ ?_
  rw [unitaryHilbertSum_tmul_apply, b.repr_self]
  rcases eq_or_ne j i with rfl | hj
  · rw [hilbertSum.single_apply_self, lp.single_apply_self, one_smul]
  · rw [hilbertSum.single_apply_ne hj, lp.single_apply_ne _ _ _ hj, zero_smul]

end Basis

variable (A) in
/-- The module unitary `ℓ²(ℕ) ⊗ A ≅ H_A` onto the standard module, sending `ξ ⊗ a` to
`(ξ n • a)ₙ`. -/
noncomputable def unitaryStandardModule :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor (lp (fun _ : ℕ ↦ ℂ) 2) A) (standardModule A) :=
  unitaryHilbertSum A ⟨LinearIsometryEquiv.refl ℂ _⟩

@[simp]
theorem unitaryStandardModule_tmul_apply (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (a : A) (n : ℕ) :
    unitaryStandardModule A (tmul ξ a) n = ξ n • a :=
  unitaryHilbertSum_tmul_apply _ ξ a n

@[simp]
theorem unitaryStandardModule_symm_single (n : ℕ) (a : A) :
    (unitaryStandardModule A).symm (hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) n a) =
      tmul (lp.single 2 n 1) a := by
  rw [unitaryStandardModule, unitaryHilbertSum_symm_single, ← HilbertBasis.repr_symm_single]
  rfl

/-- For a finite orthonormal basis `b` of `H` indexed by `ι`, the module unitary from `H ⊗ A` onto
the finite orthogonal sum `A^ι`. -/
noncomputable def unitaryPi (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor H A) C⋆ᵐᵒᵈ(Aᵐᵒᵖ, ι → A) :=
  haveI := Module.Finite.of_basis b.toBasis
  haveI := FiniteDimensional.completeSpace ℂ H
  (unitaryHilbertSum A b.toHilbertBasis).trans (hilbertSum.piUnitary Aᵐᵒᵖ fun _ : ι ↦ A)

/-! ### Unitaries of Hilbert spaces -/

section Congr

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (U : H ≃ₗᵢ[ℂ] H')

private noncomputable def congrMap :
    InteriorTensor.Pre H (scalarAction A) →ₗ[ℂ] HilbertSpaceTensor H' A :=
  ofTensor H' A ∘ₗ
    U.toLinearEquiv.toLinearMap.rTensor A ∘ₗ
      (InteriorTensor.Pre.linearEquivTensor H (scalarAction A)).toLinearMap

private theorem congrMap_apply (t : InteriorTensor.Pre H (scalarAction A)) :
    congrMap U t = ofTensor H' A
      (U.toLinearEquiv.toLinearMap.rTensor A t.toTensor) := by
  simp only [congrMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    InteriorTensor.Pre.linearEquivTensor_apply]

private theorem congrMap_ofTensor_tmul (ξ : H) (a : A) :
    congrMap U (InteriorTensor.Pre.ofTensor (ξ ⊗ₜ a)) = tmul (U ξ) a := by
  rw [congrMap_apply]
  simp

private theorem inner_congrMap (t t' : InteriorTensor.Pre H (scalarAction A)) :
    inner Aᵐᵒᵖ (congrMap U t) (congrMap U t') = inner Aᵐᵒᵖ t t' := by
  have key (u v : H ⊗[ℂ] A) : InteriorTensor.innerForm (scalarAction A)
      (U.toLinearEquiv.toLinearMap.rTensor A u) (U.toLinearEquiv.toLinearMap.rTensor A v) =
        InteriorTensor.innerForm (scalarAction A) u v := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul ξ a =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul η c => simp [ComplexRightModule.inner_eq_op]
  rw [congrMap_apply, congrMap_apply, inner_ofTensor_ofTensor, InteriorTensor.Pre.inner_def]
  exact key _ _

private theorem denseRange_congrMap : DenseRange (congrMap (A := A) U) := by
  have h : (LinearMap.range (congrMap (A := A) U)).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← topologicalClosure_span_range_tmul H' A]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨η, a⟩, rfl⟩
    exact ⟨InteriorTensor.Pre.ofTensor (U.symm η ⊗ₜ a), by
      rw [congrMap_ofTensor_tmul, U.apply_symm_apply]⟩
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h

/-- The module unitary `H ⊗ A ≅ H' ⊗ A`, `ξ ⊗ a ↦ U ξ ⊗ a`, induced by a unitary `U : H ≅ H'` of
Hilbert spaces. -/
noncomputable def congr (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (U : H ≃ₗᵢ[ℂ] H') :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor H A) (HilbertSpaceTensor H' A) :=
  InteriorTensorProduct.unitaryOfInner (congrMap U) (inner_congrMap U) (denseRange_congrMap U)

@[simp]
theorem congr_tmul (ξ : H) (a : A) : congr A U (tmul ξ a) = tmul (U ξ) a := by
  have h : congr A U (tmul ξ a) = congrMap U (InteriorTensor.Pre.ofTensor (ξ ⊗ₜ a)) :=
    InteriorTensorProduct.unitaryOfInner_tmul (φ := scalarAction A) _ _ _ ξ a
  rw [h]
  exact congrMap_ofTensor_tmul U ξ a

end Congr

/-! ### Homomorphisms of coefficients -/

section MapCoeff

variable {A' : Type*} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  (φ : A →⋆ₙₐ[ℂ] A')

private theorem inner_lTensor (s t : H ⊗[ℂ] A) :
    inner A'ᵐᵒᵖ (ofTensor H A' ((LinearMap.ofClass φ).lTensor H s))
        (ofTensor H A' ((LinearMap.ofClass φ).lTensor H t)) =
      op (φ (unop (inner Aᵐᵒᵖ (ofTensor H A s) (ofTensor H A t)))) := by
  rw [inner_ofTensor_ofTensor, inner_ofTensor_ofTensor]
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, unop_add, op_add]
  | tmul ξ a =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, unop_add, op_add]
    | tmul η c =>
      simp [ComplexRightModule.inner_eq_op, CStarModule.inner_mulOpposite, map_star]

private theorem norm_ofTensor_lTensor_le (t : H ⊗[ℂ] A) :
    ‖(ofTensor H A' ∘ₗ (LinearMap.ofClass φ).lTensor H) t‖ ≤ 1 * ‖ofTensor H A t‖ := by
  rw [one_mul, LinearMap.comp_apply, CStarModule.norm_eq_sqrt_norm_inner_self (A := A'ᵐᵒᵖ),
    CStarModule.norm_eq_sqrt_norm_inner_self (A := Aᵐᵒᵖ) (ofTensor H A t), inner_lTensor,
    MulOpposite.norm_op]
  refine Real.sqrt_le_sqrt ((NonUnitalStarAlgHom.norm_apply_le φ _).trans ?_)
  rw [MulOpposite.norm_unop]

/-- The map `H ⊗ A → H ⊗ A'`, `ξ ⊗ a ↦ ξ ⊗ φ a`, induced by a `⋆`-homomorphism `φ : A → A'`. -/
noncomputable def mapCoeff : HilbertSpaceTensor H A →L[ℂ] HilbertSpaceTensor H A' :=
  liftCLM (ofTensor H A' ∘ₗ (LinearMap.ofClass φ).lTensor H) (norm_ofTensor_lTensor_le φ)

private theorem mapCoeff_ofTensor (t : H ⊗[ℂ] A) :
    mapCoeff φ (ofTensor H A t) = ofTensor H A' ((LinearMap.ofClass φ).lTensor H t) :=
  liftCLM_ofTensor _ _ t

@[simp]
theorem mapCoeff_tmul (ξ : H) (a : A) : mapCoeff φ (tmul ξ a) = tmul ξ (φ a) := by
  rw [← ofTensor_tmul, mapCoeff_ofTensor]
  simp

/-- `⟨φ x, φ y⟩_{A'} = φ ⟨x, y⟩_A` for the map induced on `H ⊗ A` by `φ`. -/
theorem inner_mapCoeff (x y : HilbertSpaceTensor H A) :
    inner A'ᵐᵒᵖ (mapCoeff φ x) (mapCoeff φ y) = op (φ (unop (inner Aᵐᵒᵖ x y))) := by
  have hφ : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun a ↦ by
    simpa using NonUnitalStarAlgHom.norm_apply_le φ a
  have hpre (s t : H ⊗[ℂ] A) :
      inner A'ᵐᵒᵖ (mapCoeff φ (ofTensor H A s)) (mapCoeff φ (ofTensor H A t)) =
        op (φ (unop (inner Aᵐᵒᵖ (ofTensor H A s) (ofTensor H A t)))) := by
    rw [mapCoeff_ofTensor, mapCoeff_ofTensor, inner_lTensor]
  have hcont : Continuous fun p : HilbertSpaceTensor H A × HilbertSpaceTensor H A ↦
      op (φ (unop (inner Aᵐᵒᵖ p.1 p.2))) :=
    continuous_op.comp <| hφ.comp <| continuous_unop.comp CStarModule.continuous_inner
  have hcont' : Continuous fun p : HilbertSpaceTensor H A × HilbertSpaceTensor H A ↦
      inner A'ᵐᵒᵖ (mapCoeff φ p.1) (mapCoeff φ p.2) :=
    CStarModule.continuous_inner.comp
      (((mapCoeff φ).continuous.comp continuous_fst).prodMk
        ((mapCoeff φ).continuous.comp continuous_snd))
  exact congrFun (((denseRange_ofTensor H A).prodMap (denseRange_ofTensor H A)).equalizer
    hcont' hcont (funext fun p ↦ hpre p.1 p.2)) (x, y)

end MapCoeff

end HilbertSpaceTensor

end TauCeti

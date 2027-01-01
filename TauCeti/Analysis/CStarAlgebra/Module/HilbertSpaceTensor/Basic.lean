/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Complex
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Standard
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Orthogonal
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Lift
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import TauCeti.Analysis.CStarAlgebra.Module.Unitary.Complex

/-!
# The Hilbert module `H ⊗ A`

For a complex inner product space `H` and a C⋆-algebra `A`, the Hilbert `A`-module `H ⊗ A` is the
completion of the algebraic tensor product `H ⊗[ℂ] A` for
`⟨ξ ⊗ a, η ⊗ b⟩_A = ⟪ξ, η⟫ • (star a * b)`. It is the interior tensor product of `H`, viewed as a
right Hilbert `ℂ`-module, with the right self-module of `A`, on which `ℂ` acts by scalars
(`TauCeti.AdjointableMap.scalarAction`).

A Hilbert basis `b` of `H` indexed by `ι` identifies `H ⊗ A` with the Hilbert direct sum of `ι`
copies of `A`: the maps `a ↦ b i ⊗ a` are isometries with orthogonal ranges spanning a dense
subspace. In particular `ℓ²(ℕ) ⊗ A` is the standard module `H_A`, through `ξ ⊗ a ↦ (ξ n • a)ₙ`.

## Main declarations

* `TauCeti.HilbertSpaceTensor H A`: the Hilbert `A`-module `H ⊗ A`, with elementary tensors
  `TauCeti.HilbertSpaceTensor.tmul` and the dense linear map
  `TauCeti.HilbertSpaceTensor.ofTensor` from `H ⊗[ℂ] A`.
* `TauCeti.HilbertSpaceTensor.unitaryInteriorTensorProduct`: `H ⊗ A` as the interior tensor
  product, through which its API (such as the universal property `InteriorTensorProduct.lift`)
  applies to `H ⊗ A`.
* `TauCeti.HilbertSpaceTensor.unitaryHilbertSum`: `H ⊗ A ≅ ⊕_ι A` for a Hilbert basis of `H`.
* `TauCeti.HilbertSpaceTensor.unitaryStandardModule`: `ℓ²(ℕ) ⊗ A ≅ H_A`.
* `TauCeti.HilbertSpaceTensor.unitaryPi`: `H ⊗ A ≅ A^n` for a finite orthonormal basis of `H`.
* `TauCeti.HilbertSpaceTensor.congr`: the module unitary `H ⊗ A ≅ H' ⊗ A` induced by a unitary of
  Hilbert spaces, from `LinearIsometryEquiv.toCStarModuleUnitary`.
* `NonUnitalStarAlgHom.mapHilbertSpaceTensor`: the map `H ⊗ A → H ⊗ A'` induced by a
  `⋆`-homomorphism of coefficients.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct
open scoped ComplexOrder InnerProductSpace TauCeti.ComplexRightModule WithCStarModule

namespace TauCeti

open AdjointableMap (scalarAction scalarAction_apply_apply)

variable (H A : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The Hilbert `A`-module `H ⊗ A`: the completion of the algebraic tensor product `H ⊗[ℂ] A` for
`⟨ξ ⊗ a, η ⊗ b⟩_A = ⟪ξ, η⟫ • (star a * b)`. -/
noncomputable def HilbertSpaceTensor : Type _ :=
  InteriorTensorProduct H (scalarAction A)

namespace HilbertSpaceTensor

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (NormedAddCommGroup (InteriorTensorProduct H (scalarAction A)))

noncomputable instance instNormedSpace : NormedSpace ℂ (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (NormedSpace ℂ (InteriorTensorProduct H (scalarAction A)))

instance instCompleteSpace : CompleteSpace (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (CompleteSpace (InteriorTensorProduct H (scalarAction A)))

noncomputable instance instSMul : SMul Aᵐᵒᵖ (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (SMul Aᵐᵒᵖ (InteriorTensorProduct H (scalarAction A)))

noncomputable instance instCStarModule : CStarModule Aᵐᵒᵖ (HilbertSpaceTensor H A) :=
  inferInstanceAs
    (CStarModule Aᵐᵒᵖ (InteriorTensorProduct H (scalarAction A)))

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

@[simp]
theorem inner_ofTensor_ofTensor (s t : H ⊗[ℂ] A) :
    inner Aᵐᵒᵖ (ofTensor H A s) (ofTensor H A t) =
      InteriorTensor.innerForm (scalarAction A) s t :=
  InteriorTensorProduct.inner_ofTensor_ofTensor (φ := scalarAction A) s t

@[simp]
theorem inner_tmul_tmul (ξ η : H) (a b : A) :
    inner Aᵐᵒᵖ (tmul ξ a) (tmul η b) = op (⟪ξ, η⟫_ℂ • (star a * b)) := by
  refine (InteriorTensorProduct.inner_tmul_tmul (φ := scalarAction A) ξ η a b).trans ?_
  rw [ComplexRightModule.unop_inner, scalarAction_apply_apply,
    CStarModule.inner_mulOpposite, mul_smul_comm]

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

/-- The right action on the algebraic tensor product. -/
@[simp]
theorem op_smul_ofTensor (b : A) (t : H ⊗[ℂ] A) :
    op b • ofTensor H A t = ofTensor H A (InteriorTensor.coeffAction H (op b) t) :=
  InteriorTensorProduct.smul_ofTensor (φ := scalarAction A) (op b) t

/-- The right action on elementary tensors: `(ξ ⊗ a) b = ξ ⊗ a b`. -/
@[simp]
theorem op_smul_tmul (b : A) (ξ : H) (a : A) : op b • tmul ξ a = tmul ξ (a * b) :=
  InteriorTensorProduct.coeff_smul_tmul (φ := scalarAction A) (op b) ξ a

/-- `‖ξ ⊗ a‖ = ‖ξ‖ ‖a‖`. -/
@[simp]
theorem norm_tmul (ξ : H) (a : A) : ‖tmul ξ a‖ = ‖ξ‖ * ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [CStarModule.norm_sq_eq Aᵐᵒᵖ, inner_tmul_tmul]
  simp [norm_smul, CStarRing.norm_self_mul_star, MulOpposite.norm_op, inner_self_eq_norm_sq_to_K]
  ring

@[fun_prop]
theorem continuous_tmul : Continuous fun p : H × A ↦ tmul p.1 p.2 :=
  InteriorTensorProduct.continuous_tmul (E := H) (φ := scalarAction A)

variable (H A) in
/-- The elementary tensors span a dense subspace of `H ⊗ A`. -/
theorem topologicalClosure_span_range_tmul :
    (Submodule.span ℂ (Set.range fun p : H × A ↦ tmul p.1 p.2)).topologicalClosure = ⊤ :=
  InteriorTensorProduct.topologicalClosure_span_range_tmul H (scalarAction A)

variable (H A) in
/-- `H ⊗ A` is the interior tensor product of `H` with the right self-module of `A`, on which `ℂ`
acts by scalars. Through this unitary the interior tensor product API, such as the universal
property `InteriorTensorProduct.lift`, applies to `H ⊗ A`. -/
noncomputable def unitaryInteriorTensorProduct :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor H A) (InteriorTensorProduct H (scalarAction A)) :=
  .refl Aᵐᵒᵖ (HilbertSpaceTensor H A)

@[simp]
theorem unitaryInteriorTensorProduct_ofTensor (t : H ⊗[ℂ] A) :
    unitaryInteriorTensorProduct H A (ofTensor H A t) =
      InteriorTensorProduct.ofTensor H (scalarAction A) t :=
  CStarModuleUnitary.refl_apply (ofTensor H A t)

@[simp]
theorem unitaryInteriorTensorProduct_tmul (ξ : H) (a : A) :
    unitaryInteriorTensorProduct H A (tmul ξ a) =
      InteriorTensorProduct.tmul H (scalarAction A) ξ a :=
  CStarModuleUnitary.refl_apply (tmul ξ a)

@[simp]
theorem unitaryInteriorTensorProduct_symm_ofTensor (t : H ⊗[ℂ] A) :
    (unitaryInteriorTensorProduct H A).symm (InteriorTensorProduct.ofTensor H (scalarAction A) t) =
      ofTensor H A t :=
  (unitaryInteriorTensorProduct H A).symm_apply_eq.2 (unitaryInteriorTensorProduct_ofTensor t).symm

@[simp]
theorem unitaryInteriorTensorProduct_symm_tmul (ξ : H) (a : A) :
    (unitaryInteriorTensorProduct H A).symm (InteriorTensorProduct.tmul H (scalarAction A) ξ a) =
      tmul ξ a :=
  (unitaryInteriorTensorProduct H A).symm_apply_eq.2 (unitaryInteriorTensorProduct_tmul ξ a).symm

/-- Continuous semilinear maps out of `H ⊗ A` that agree on elementary tensors are equal. -/
theorem ext_tmul {R G : Type*} [Semiring R] {σ : ℂ →+* R} [TopologicalSpace G] [AddCommMonoid G]
    [Module R G] [T2Space G] {f g : HilbertSpaceTensor H A →SL[σ] G}
    (h : ∀ ξ a, f (tmul ξ a) = g (tmul ξ a)) : f = g :=
  InteriorTensorProduct.ext h

/-! ### Hilbert bases -/

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℂ H)

/-- The maps `a ↦ b i ⊗ a` are isometries. -/
private theorem adjoint_tmulLeft_comp_tmulLeft_self (i : ι) :
    (InteriorTensorProduct.tmulLeft (scalarAction A) (b i)).adjoint.comp
      (InteriorTensorProduct.tmulLeft (scalarAction A) (b i)) =
        .id Aᵐᵒᵖ A := by
  ext a
  simp [b.orthonormal.1 i]

/-- The maps `a ↦ b i ⊗ a` have pairwise orthogonal ranges. -/
private theorem adjoint_tmulLeft_comp_tmulLeft_of_ne {i j : ι} (hij : i ≠ j) :
    (InteriorTensorProduct.tmulLeft (scalarAction A) (b i)).adjoint.comp
      (InteriorTensorProduct.tmulLeft (scalarAction A) (b j)) = 0 := by
  ext a
  simp [b.orthonormal.2 hij]

/-- The ranges of the maps `a ↦ b i ⊗ a` span a dense subspace: every `ξ ⊗ a` is the sum of the
`b.repr ξ i • (b i ⊗ a)`. -/
private theorem dense_span_range_tmulLeft :
    Dense (Submodule.span ℂ
      (⋃ i, Set.range (InteriorTensorProduct.tmulLeft (scalarAction A) (b i))) :
        Set (InteriorTensorProduct H (scalarAction A))) := by
  set S := Submodule.span ℂ
    (⋃ i, Set.range (InteriorTensorProduct.tmulLeft (scalarAction A) (b i)))
  refine Submodule.dense_iff_topologicalClosure_eq_top.2 (eq_top_iff.2 ?_)
  rw [← InteriorTensorProduct.topologicalClosure_span_range_tmul H (scalarAction A)]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    S.isClosed_topologicalClosure
  rintro _ ⟨⟨ξ, a⟩, rfl⟩
  dsimp only
  rw [← InteriorTensorProduct.tmulRight_apply]
  refine S.isClosed_topologicalClosure.mem_of_tendsto
    ((b.hasSum_repr ξ).mapL (InteriorTensorProduct.tmulRight H _ a)) (.of_forall fun s ↦ ?_)
  refine sum_mem fun i _ ↦ S.le_topologicalClosure ?_
  rw [map_smul]
  refine S.smul_mem _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, a, ?_⟩))
  rw [InteriorTensorProduct.tmulLeft_apply, InteriorTensorProduct.tmulRight_apply]

/-- For a Hilbert basis `b` of `H` indexed by `ι`, the module unitary from `H ⊗ A` onto the Hilbert
direct sum of `ι` copies of `A`, sending `ξ ⊗ a` to `(⟪b i, ξ⟫ • a)ᵢ`. -/
noncomputable def unitaryHilbertSum (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (b : HilbertBasis ι ℂ H) :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor H A) (hilbertSum Aᵐᵒᵖ fun _ : ι ↦ A) :=
  (hilbertSum.unitaryOfOrthogonal (adjoint_tmulLeft_comp_tmulLeft_self b)
    (fun _ _ hij ↦ adjoint_tmulLeft_comp_tmulLeft_of_ne b hij) (dense_span_range_tmulLeft b) :
      CStarModuleUnitary Aᵐᵒᵖ (InteriorTensorProduct H (scalarAction A)) _)

@[simp]
theorem unitaryHilbertSum_tmul_apply (ξ : H) (a : A) (i : ι) :
    unitaryHilbertSum A b (tmul ξ a) i = b.repr ξ i • a := by
  have h := hilbertSum.unitaryOfOrthogonal_apply (adjoint_tmulLeft_comp_tmulLeft_self b)
    (fun _ _ hij ↦ adjoint_tmulLeft_comp_tmulLeft_of_ne b hij) (dense_span_range_tmulLeft b)
    (InteriorTensorProduct.tmul H (scalarAction A) ξ a) i
  rw [InteriorTensorProduct.adjoint_tmulLeft_tmul, scalarAction_apply_apply,
    ComplexRightModule.unop_inner, ← b.repr_apply_apply] at h
  -- `unitaryHilbertSum` and `tmul` unfold to the interior tensor product versions in `h`.
  exact h

/-- The inverse of `unitaryHilbertSum` sends the `i`-th coordinate inclusion of `a` to
`b i ⊗ a`. -/
@[simp]
theorem unitaryHilbertSum_symm_single [DecidableEq ι] (i : ι) (a : A) :
    (unitaryHilbertSum A b).symm (hilbertSum.single Aᵐᵒᵖ (fun _ : ι ↦ A) i a) = tmul (b i) a := by
  have h := hilbertSum.unitaryOfOrthogonal_symm_single (adjoint_tmulLeft_comp_tmulLeft_self b)
    (fun _ _ hij ↦ adjoint_tmulLeft_comp_tmulLeft_of_ne b hij) (dense_span_range_tmulLeft b) i a
  rw [InteriorTensorProduct.tmulLeft_apply] at h
  -- `unitaryHilbertSum` and `tmul` unfold to the interior tensor product versions in `h`.
  exact h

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

section Pi

variable {ι : Type*} [Fintype ι]

/-- For a finite orthonormal basis `b` of `H` indexed by `ι`, the module unitary from `H ⊗ A` onto
the finite orthogonal sum `A^ι`. -/
noncomputable def unitaryPi (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (b : OrthonormalBasis ι ℂ H) :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor H A) C⋆ᵐᵒᵈ(Aᵐᵒᵖ, ι → A) :=
  haveI := Module.Finite.of_basis b.toBasis
  haveI := FiniteDimensional.completeSpace ℂ H
  (unitaryHilbertSum A b.toHilbertBasis).trans (hilbertSum.piUnitary Aᵐᵒᵖ fun _ : ι ↦ A)

variable (b : OrthonormalBasis ι ℂ H)

@[simp]
theorem unitaryPi_tmul_apply (ξ : H) (a : A) (i : ι) :
    unitaryPi A b (tmul ξ a) i = b.repr ξ i • a := by
  simp [unitaryPi, HilbertBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]

/-- The inverse of `unitaryPi` sends the `i`-th coordinate inclusion of `a` to `b i ⊗ a`. -/
@[simp]
theorem unitaryPi_symm_single [DecidableEq ι] (i : ι) (a : A) :
    (unitaryPi A b).symm ((WithCStarModule.equiv Aᵐᵒᵖ (ι → A)).symm (Pi.single i a)) =
      tmul (b i) a := by
  have h : (hilbertSum.piUnitary Aᵐᵒᵖ fun _ : ι ↦ A).symm
      ((WithCStarModule.equiv Aᵐᵒᵖ (ι → A)).symm (Pi.single i a)) =
        hilbertSum.single Aᵐᵒᵖ (fun _ : ι ↦ A) i a :=
    hilbertSum.ext fun j ↦ by
      rw [hilbertSum.piUnitary_symm_apply, WithCStarModule.equiv_symm_pi_apply,
        hilbertSum.single_apply_apply]
  simp only [unitaryPi, CStarModuleUnitary.symm_trans, CStarModuleUnitary.trans_apply, h,
    unitaryHilbertSum_symm_single, OrthonormalBasis.coe_toHilbertBasis]

end Pi

/-! ### Unitaries of Hilbert spaces -/

section Congr

variable {H' H'' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H'']
  [InnerProductSpace ℂ H''] (U : H ≃ₗᵢ[ℂ] H')

/-- The module unitary `H ⊗ A ≅ H' ⊗ A`, `ξ ⊗ a ↦ U ξ ⊗ a`, induced by a unitary `U : H ≅ H'` of
Hilbert spaces: the induced unitary `U ⊗ 1` of interior tensor products. -/
noncomputable def congr (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (U : H ≃ₗᵢ[ℂ] H') :
    CStarModuleUnitary Aᵐᵒᵖ (HilbertSpaceTensor H A) (HilbertSpaceTensor H' A) :=
  InteriorTensorProduct.rTensorUnitary (scalarAction A) U.toCStarModuleUnitary

@[simp]
theorem congr_tmul (ξ : H) (a : A) : congr A U (tmul ξ a) = tmul (U ξ) a := by
  have h := InteriorTensorProduct.rTensorUnitary_tmul (φ := scalarAction A)
    U.toCStarModuleUnitary ξ a
  rw [LinearIsometryEquiv.toCStarModuleUnitary_apply] at h
  exact h

@[simp]
theorem congr_ofTensor (t : H ⊗[ℂ] A) :
    congr A U (ofTensor H A t) = ofTensor H' A (U.toLinearEquiv.toLinearMap.rTensor A t) := by
  refine (InteriorTensorProduct.rTensorUnitary_ofTensor U.toCStarModuleUnitary t).trans
    (congrArg (ofTensor H' A) ?_)
  induction t using TensorProduct.inductionOn with
  | tmul ξ a => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht]

@[simp]
theorem congr_refl : congr A (.refl ℂ H) = .refl Aᵐᵒᵖ (HilbertSpaceTensor H A) :=
  (congrArg (InteriorTensorProduct.rTensorUnitary (scalarAction A))
    LinearIsometryEquiv.toCStarModuleUnitary_refl).trans InteriorTensorProduct.rTensorUnitary_refl

@[simp]
theorem congr_symm : (congr A U).symm = congr A U.symm :=
  (InteriorTensorProduct.rTensorUnitary_symm _).trans
    (congrArg (InteriorTensorProduct.rTensorUnitary (scalarAction A))
      U.toCStarModuleUnitary_symm)

theorem congr_trans (V : H' ≃ₗᵢ[ℂ] H'') :
    congr A (U.trans V) = (congr A U).trans (congr A V) :=
  (congrArg (InteriorTensorProduct.rTensorUnitary (scalarAction A))
    (U.toCStarModuleUnitary_trans V)).trans (InteriorTensorProduct.rTensorUnitary_trans _ _)

end Congr

/-! ### Homomorphisms of coefficients -/

section MapCoeff

variable {A' A'' : Type*} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] (φ : A →⋆ₙₐ[ℂ] A')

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

variable (H) in
/-- The map `H ⊗ A → H ⊗ A'`, `ξ ⊗ a ↦ ξ ⊗ φ a`, induced by a `⋆`-homomorphism `φ : A → A'`. -/
noncomputable def _root_.NonUnitalStarAlgHom.mapHilbertSpaceTensor :
    HilbertSpaceTensor H A →L[ℂ] HilbertSpaceTensor H A' :=
  InteriorTensorProduct.lift
    ((TensorProduct.mk ℂ H A).compr₂ (ofTensor H A' ∘ₗ (LinearMap.ofClass φ).lTensor H)) 1
    fun t ↦ by
      rw [TensorProduct.lift_mk_compr₂]
      exact norm_ofTensor_lTensor_le φ t

@[simp]
theorem _root_.NonUnitalStarAlgHom.mapHilbertSpaceTensor_ofTensor (t : H ⊗[ℂ] A) :
    φ.mapHilbertSpaceTensor H (ofTensor H A t) =
      ofTensor H A' ((LinearMap.ofClass φ).lTensor H t) :=
  (InteriorTensorProduct.lift_ofTensor _ _ t).trans <| by
    rw [TensorProduct.lift_mk_compr₂, LinearMap.comp_apply]

@[simp]
theorem _root_.NonUnitalStarAlgHom.mapHilbertSpaceTensor_tmul (ξ : H) (a : A) :
    φ.mapHilbertSpaceTensor H (tmul ξ a) = tmul ξ (φ a) := by
  rw [← ofTensor_tmul, NonUnitalStarAlgHom.mapHilbertSpaceTensor_ofTensor]
  simp

/-- The induced map is compatible with the right actions: `φ (x a) = φ x φ a`. -/
@[simp]
theorem _root_.NonUnitalStarAlgHom.mapHilbertSpaceTensor_op_smul (a : A)
    (x : HilbertSpaceTensor H A) :
    φ.mapHilbertSpaceTensor H (op a • x) = op (φ a) • φ.mapHilbertSpaceTensor H x := by
  have h : (φ.mapHilbertSpaceTensor H).comp (CStarModule.smulCLM (op a)) =
      (CStarModule.smulCLM (op (φ a))).comp (φ.mapHilbertSpaceTensor H) :=
    ext_tmul fun ξ c ↦ by simp [CStarModule.smulCLM_apply]
  simpa [CStarModule.smulCLM_apply] using DFunLike.congr_fun h x

/-- `⟨φ x, φ y⟩_{A'} = φ ⟨x, y⟩_A` for the map induced on `H ⊗ A` by `φ`. -/
@[simp]
theorem _root_.NonUnitalStarAlgHom.inner_mapHilbertSpaceTensor (x y : HilbertSpaceTensor H A) :
    inner A'ᵐᵒᵖ (φ.mapHilbertSpaceTensor H x) (φ.mapHilbertSpaceTensor H y) =
      op (φ (unop (inner Aᵐᵒᵖ x y))) := by
  have hφ : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun a ↦ by
    simpa using NonUnitalStarAlgHom.norm_apply_le φ a
  have hpre (s t : H ⊗[ℂ] A) :
      inner A'ᵐᵒᵖ (φ.mapHilbertSpaceTensor H (ofTensor H A s))
          (φ.mapHilbertSpaceTensor H (ofTensor H A t)) =
        op (φ (unop (inner Aᵐᵒᵖ (ofTensor H A s) (ofTensor H A t)))) := by
    rw [NonUnitalStarAlgHom.mapHilbertSpaceTensor_ofTensor,
      NonUnitalStarAlgHom.mapHilbertSpaceTensor_ofTensor, inner_lTensor]
  have hcont : Continuous fun p : HilbertSpaceTensor H A × HilbertSpaceTensor H A ↦
      op (φ (unop (inner Aᵐᵒᵖ p.1 p.2))) :=
    continuous_op.comp <| hφ.comp <| continuous_unop.comp CStarModule.continuous_inner
  have hcont' : Continuous fun p : HilbertSpaceTensor H A × HilbertSpaceTensor H A ↦
      inner A'ᵐᵒᵖ (φ.mapHilbertSpaceTensor H p.1) (φ.mapHilbertSpaceTensor H p.2) :=
    CStarModule.continuous_inner.comp
      (((φ.mapHilbertSpaceTensor H).continuous.comp continuous_fst).prodMk
        ((φ.mapHilbertSpaceTensor H).continuous.comp continuous_snd))
  exact congrFun (((denseRange_ofTensor H A).prodMap (denseRange_ofTensor H A)).equalizer
    hcont' hcont (funext fun p ↦ hpre p.1 p.2)) (x, y)

@[simp]
theorem _root_.NonUnitalStarAlgHom.mapHilbertSpaceTensor_id :
    (NonUnitalStarAlgHom.id ℂ A).mapHilbertSpaceTensor H = .id ℂ (HilbertSpaceTensor H A) :=
  ext_tmul fun ξ a ↦ by simp

theorem _root_.NonUnitalStarAlgHom.mapHilbertSpaceTensor_comp (ψ : A' →⋆ₙₐ[ℂ] A'') :
    (ψ.comp φ).mapHilbertSpaceTensor H =
      (ψ.mapHilbertSpaceTensor H).comp (φ.mapHilbertSpaceTensor H) :=
  ext_tmul fun ξ a ↦ by simp

end MapCoeff

end HilbertSpaceTensor

end TauCeti

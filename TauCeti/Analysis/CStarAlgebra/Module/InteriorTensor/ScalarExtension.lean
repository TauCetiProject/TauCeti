/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Frame
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.LeftUnit

/-!
# Extension of scalars for Hilbert C⋆-modules

Let `f : B → C` be a unital `⋆`-homomorphism of unital C⋆-algebras. It makes the right Hilbert
`C`-module `C` a `B`–`C` correspondence, on which `b : B` acts by left multiplication by `f b`
(`StarAlgHom.leftAction`). For a right Hilbert `B`-module `E`, the interior tensor product `E ⊗_B C`
for this action is the extension of scalars of `E` along `f`, as a Hilbert C⋆-module.

It is defined as a completion. When `E` is finitely generated no completion is needed: the
comparison map from the algebraic extension of scalars, `c ⊗ x ↦ x ⊗ c`, is an isomorphism of
`C`-modules (`TauCeti.InteriorTensorProduct.balancedExtensionEquiv`). In a Parseval frame
`x₁, …, xₙ` of `E` the inverse is `z ↦ ∑ᵢ (xᵢ ⊗ -)* z ⊗ xᵢ`.

Right modules over `B` are left modules over `Bᵐᵒᵖ`, so the algebraic extension of scalars of `E` is
`TauCeti.BalancedExtension` along `fᵐᵒᵖ : Bᵐᵒᵖ → Cᵐᵒᵖ`.

For the restriction `f : C(X) → C(S)` to a closed subset and the module `E` of sections of a
Hermitian vector bundle over `X`, this is the module of sections of the restricted bundle.

## Main declarations

* `StarAlgHom.leftAction`: the left action of `B` on the right Hilbert `C`-module `C` through
  `f : B → C`.
* `TauCeti.InteriorTensorProduct.balancedExtensionMap`: the comparison map from the algebraic
  extension of scalars to the interior tensor product.
* `TauCeti.InteriorTensorProduct.balancedExtensionEquiv`: it is an isomorphism for finitely
  generated `E`.
* `TauCeti.InteriorTensorProduct.balancedExtensionEquiv_comp_map`: it is natural in `E`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
-/

public section

noncomputable section

open MulOpposite CStarModule TauCeti

namespace StarAlgHom

variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (f : B →⋆ₐ[ℂ] C)

/-- The left action of `B` on the right Hilbert `C`-module `C` through a unital `⋆`-homomorphism
`f : B → C`: the element `b` acts by left multiplication by `f b`. -/
abbrev leftAction : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ C C :=
  (AdjointableMap.mulLeftStarHom C).comp f.toNonUnitalStarAlgHom

/-- The left action through a unital `⋆`-homomorphism is nondegenerate. -/
theorem isNondegenerateAction_leftAction : f.leftAction.IsNondegenerateAction := by
  rw [NonUnitalStarAlgHom.isNondegenerateAction_iff_dense]
  exact dense_univ.mono fun c _ ↦ Submodule.subset_span ⟨(1, c), by simp⟩

end StarAlgHom

namespace TauCeti.InteriorTensorProduct

variable {B C E : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

variable (f : B →⋆ₐ[ℂ] C)

variable (E) in
/-- The comparison map `c ⊗ x ↦ x ⊗ c` from the algebraic extension of scalars of `E` along `f` to
the interior tensor product `E ⊗_B C`. -/
def balancedExtensionMap :
    BalancedExtension (RingHom.op (f : B →+* C)) E →ₗ[Cᵐᵒᵖ]
      InteriorTensorProduct E f.leftAction :=
  BalancedExtension.lift
    { toFun x := tmul E f.leftAction x 1
      map_add' x y := add_tmul x y 1
      map_smul' b x := by
        obtain ⟨b, rfl⟩ := op_surjective b
        simp [op_smul_tmul] }

@[simp]
theorem balancedExtensionMap_tmul (c : Cᵐᵒᵖ) (x : E) :
    balancedExtensionMap E f (BalancedExtension.tmul _ c x) = tmul E f.leftAction x (unop c) := by
  simp [balancedExtensionMap]

section CompleteSpace

variable [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Module Bᵐᵒᵖ F]
  [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]

/-- The comparison map from the algebraic extension of scalars to the interior tensor product is
natural for adjointable operators. -/
theorem balancedExtensionMap_comp_map (T : AdjointableMap Bᵐᵒᵖ E F) :
    balancedExtensionMap F f ∘ₗ BalancedExtension.map _ T.toCoeffLinearMap =
      (rTensor f.leftAction T).toCoeffLinearMap ∘ₗ balancedExtensionMap E f :=
  BalancedExtension.hom_ext fun x ↦ by simp

/-- The map `c ↦ x ⊗ c`, as an adjointable map. -/
private def tmulLeft (x : E) : AdjointableMap Cᵐᵒᵖ C (InteriorTensorProduct E f.leftAction) :=
  (rTensor f.leftAction (AdjointableMap.toSpanSingleton B x)).comp
    (leftUnitor f.leftAction f.isNondegenerateAction_leftAction).symm.toAdjointableMap

private theorem tmulLeft_apply (x : E) (c : C) : tmulLeft f x c = tmul E f.leftAction x c := by
  have h : (leftUnitor f.leftAction f.isNondegenerateAction_leftAction).symm c =
      tmul B f.leftAction 1 c := by
    simpa using leftUnitor_symm_apply f.leftAction f.isNondegenerateAction_leftAction 1 c
  simp [tmulLeft, h]

private theorem adjoint_tmulLeft_tmul (x y : E) (c : C) :
    (tmulLeft f x).adjoint (tmul E f.leftAction y c) = f (unop (inner Bᵐᵒᵖ x y)) * c := by
  simp [tmulLeft]

/-- For a finitely generated Hilbert C⋆-module `E`, the comparison map from the algebraic extension
of scalars to the interior tensor product `E ⊗_B C` is bijective. -/
theorem bijective_balancedExtensionMap [Module.Finite Bᵐᵒᵖ E] :
    Function.Bijective (balancedExtensionMap E f) := by
  obtain ⟨n, x, hx⟩ := AdjointableMap.exists_isParsevalFrame_of_finite (A := Bᵐᵒᵖ) (E := E)
  -- The inverse is `z ↦ ∑ i, (x i ⊗ -)* z ⊗ x i`.
  let g (z : InteriorTensorProduct E f.leftAction) :
      BalancedExtension (RingHom.op (f : B →+* C)) E :=
    ∑ i, BalancedExtension.tmul _ (op ((tmulLeft f (x i)).adjoint z)) (x i)
  have hg (z : BalancedExtension (RingHom.op (f : B →+* C)) E) :
      g (balancedExtensionMap E f z) = z := by
    induction z using BalancedExtension.induction_on with
    | tmul c y =>
      have hy : ∑ i, inner Bᵐᵒᵖ (x i) y • x i = y := by
        simpa using hx.sum_inner_smul_map LinearMap.id y
      conv_rhs => rw [← hy, BalancedExtension.tmul_def, BalancedTensorProduct.tmul_sum]
      simp [g, adjoint_tmulLeft_tmul, ← BalancedExtension.tmul_def, BalancedExtension.tmul_smul]
    | add z w hz hw =>
      conv_rhs => rw [← hz, ← hw]
      simp only [g, map_add, op_add, BalancedExtension.add_tmul, Finset.sum_add_distrib]
  -- The other composite is a continuous linear map that is the identity on elementary tensors.
  let T := ∑ i, (tmulLeft f (x i)).comp (tmulLeft f (x i)).adjoint
  have hT (z : InteriorTensorProduct E f.leftAction) : balancedExtensionMap E f (g z) = T z := by
    simp [g, T, tmulLeft_apply]
  have hT' : T = .id _ _ := AdjointableMap.toContinuousLinearMap_injective <| ext fun y c ↦ by
    have h := hT (balancedExtensionMap E f (BalancedExtension.tmul _ (op c) y))
    rw [hg] at h
    simpa using h.symm
  exact Function.bijective_iff_has_inverse.2 ⟨g, hg, fun z ↦ by rw [hT, hT']; simp⟩

variable (E) in
/-- **Algebraic extension of scalars is the interior tensor product.** For a finitely generated
right Hilbert `B`-module `E` and a unital `⋆`-homomorphism `f : B → C`, the algebraic extension of
scalars of `E` along `f` is isomorphic to the Hilbert C⋆-module `E ⊗_B C`, by `c ⊗ x ↦ x ⊗ c`. -/
def balancedExtensionEquiv [Module.Finite Bᵐᵒᵖ E] :
    BalancedExtension (RingHom.op (f : B →+* C)) E ≃ₗ[Cᵐᵒᵖ]
      InteriorTensorProduct E f.leftAction :=
  .ofBijective (balancedExtensionMap E f) (bijective_balancedExtensionMap f)

@[simp]
theorem balancedExtensionEquiv_apply [Module.Finite Bᵐᵒᵖ E]
    (z : BalancedExtension (RingHom.op (f : B →+* C)) E) :
    balancedExtensionEquiv E f z = balancedExtensionMap E f z :=
  (rfl)

/-- The linear map underlying the isomorphism is the comparison map. -/
@[simp]
theorem toLinearMap_balancedExtensionEquiv [Module.Finite Bᵐᵒᵖ E] :
    (balancedExtensionEquiv E f).toLinearMap = balancedExtensionMap E f :=
  (rfl)

@[simp]
theorem balancedExtensionEquiv_symm_tmul [Module.Finite Bᵐᵒᵖ E] (x : E) (c : C) :
    (balancedExtensionEquiv E f).symm (tmul E f.leftAction x c) =
      BalancedExtension.tmul _ (op c) x := by
  simp [LinearEquiv.symm_apply_eq]

/-- The isomorphism between the algebraic extension of scalars and the interior tensor product is
natural for adjointable operators. -/
theorem balancedExtensionEquiv_comp_map [Module.Finite Bᵐᵒᵖ E] [Module.Finite Bᵐᵒᵖ F]
    (T : AdjointableMap Bᵐᵒᵖ E F) :
    (balancedExtensionEquiv F f).toLinearMap ∘ₗ BalancedExtension.map _ T.toCoeffLinearMap =
      (rTensor f.leftAction T).toCoeffLinearMap ∘ₗ (balancedExtensionEquiv E f).toLinearMap := by
  simpa using balancedExtensionMap_comp_map f T

/-- The Hilbert C⋆-module `E ⊗_B C` is finitely generated when `E` is. -/
instance finite_leftAction [Module.Finite Bᵐᵒᵖ E] :
    Module.Finite Cᵐᵒᵖ (InteriorTensorProduct E f.leftAction) :=
  .equiv (balancedExtensionEquiv E f)

end CompleteSpace

end TauCeti.InteriorTensorProduct

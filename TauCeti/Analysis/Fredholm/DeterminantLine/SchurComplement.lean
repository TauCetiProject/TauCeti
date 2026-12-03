/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Naturality
public import TauCeti.Analysis.Fredholm.SchurComplement
public import TauCeti.Analysis.Normed.Operator.SchurComplement
import TauCeti.Analysis.Fredholm.DeterminantLine.DirectSum
import TauCeti.LinearAlgebra.Determinant.DirectSum.Bijective
import TauCeti.Analysis.Normed.Module.ContinuousInverse

/-!
# Determinant lines of block operators and of their Schur complements

Let `M = (A B; C D) : E₁ × E₂ → F₁ × F₂` be a block operator whose upper left block
`A : E₁ ≃L F₁` is invertible, with Schur complement `S = D - C A⁻¹ B`. The kernel of `M` is the
kernel of `S`, through `x ↦ x₂` (`ContinuousLinearEquiv.kerCoprodProdCoprodEquiv`), and the
cokernel of `M` is the cokernel of `S`, through `[y] ↦ [y₂ - C A⁻¹ y₁]`
(`ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv`). These induce the isomorphism of determinant
lines

`det M = det (ker M) ⊗ (det (coker M))^* ≃ det (ker S) ⊗ (det (coker S))^* = det S`

(`ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv`). When `S`, hence `M`, is bijective, it
respects the trivializations given by bijectivity
(`ContinuousLinearEquiv.detLineEquivOfBijective_detLineCoprodProdCoprodEquiv`).

This is how the orientations of an operator with an invertible *fast* block are compared with the
orientations of its *slow* Schur complement, as in the reduction of the linearized
Seiberg–Witten operator near a concentrating vortex to the normal Cauchy–Riemann operator of the
limiting curve. For the comparison to be usable along families, it must carry continuous
orientations to continuous orientations, although kernels and cokernels jump. This file proves
that it does: for continuous families of blocks with invertible `A` and Fredholm `S`, the inverse
isomorphism carries a family coherent for `S` to a family coherent for `M`
(`TauCeti.IsDetLineCoherentOn.detLineCoprodProdCoprodEquiv_symm`). Consequently orientation
transport along `M` is orientation transport along `S`, read through the isomorphism at the two
ends (`TauCeti.detLineOrientationTransport_map_detLineCoprodProdCoprodEquiv_symm`).

The proof uses the LDU factorization `M = L ∘ (A ⊕ S) ∘ U` with unitriangular `L` and `U`
(`ContinuousLinearEquiv.coprod_prod_coprod_eq_comp`), which depend continuously on the blocks.
Transport along the squares `M ∘ U⁻¹ = L ∘ (A ⊕ S)` preserves coherence
(`TauCeti.IsDetLineCoherentOn.detLineCongr`), and so does the direct sum with the coherent family
of `A` given by invertibility (`TauCeti.IsDetLineCoherentOn.prodMap`). Since `A` is bijective,
that direct sum drops `A` without a sign
(`LinearMap.detLineProdMapEquiv_symm_detLineEquivOfBijective_symm_one_tmul`), and the composite
of the identifications of kernels and cokernels so obtained is the one defining the isomorphism.

## Main definitions and results

* `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv`: `det M ≃ det S`, with its value
  `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv_tmul`.
* `ContinuousLinearEquiv.detLineEquivOfBijective_detLineCoprodProdCoprodEquiv`,
  `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv_detLineEquivOfBijective_symm_one`: for
  bijective `S` the isomorphism respects the trivializations given by bijectivity.
* `TauCeti.IsDetLineCoherentOn.detLineCoprodProdCoprodEquiv_symm`: the isomorphism carries
  continuous orientations of the Schur complements to continuous orientations of the block
  operators.
* `TauCeti.detLineOrientationTransport_map_detLineCoprodProdCoprodEquiv_symm`: orientation
  transport commutes with the isomorphism.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant line bundles).
* F. Zhang (ed.), *The Schur Complement and Its Applications*, Numerical Methods and
  Algorithms 4, Springer, 2005, Chapter 1.
-/

public section

open Module TensorProduct ContinuousLinearMap

namespace ContinuousLinearEquiv

section Algebraic

variable {R E₁ E₂ F₁ F₂ : Type*} [CommRing R]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module R E₁]
  [TopologicalSpace E₂] [AddCommGroup E₂] [Module R E₂]
  [TopologicalSpace F₁] [AddCommGroup F₁] [Module R F₁] [ContinuousAdd F₁]
  [TopologicalSpace F₂] [AddCommGroup F₂] [Module R F₂] [IsTopologicalAddGroup F₂]

variable (A : E₁ ≃L[R] F₁) (B : E₂ →L[R] F₁) (C : E₁ →L[R] F₂) (D : E₂ →L[R] F₂)

/-- The **determinant line of a block operator** `M = (A B; C D)` whose upper left block `A` is
invertible **is the determinant line of its Schur complement** `S = D - C A⁻¹ B`. The isomorphism
is induced by the identifications `ker M ≃ ker S`, `x ↦ x₂`, and `coker M ≃ coker S`,
`[y] ↦ [y₂ - C A⁻¹ y₁]`. -/
noncomputable def detLineCoprodProdCoprodEquiv :
    ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[R] F₁ × F₂) :
        E₁ × E₂ →ₗ[R] F₁ × F₂).detLine ≃ₗ[R]
      ((A.schurComplement B C D : E₂ →L[R] F₂) : E₂ →ₗ[R] F₂).detLine :=
  LinearMap.detLineCongrKerCoker (A.kerCoprodProdCoprodEquiv B C D)
    (A.cokerCoprodProdCoprodEquiv B C D)

theorem detLineCoprodProdCoprodEquiv_def :
    A.detLineCoprodProdCoprodEquiv B C D = LinearMap.detLineCongrKerCoker
      (A.kerCoprodProdCoprodEquiv B C D) (A.cokerCoprodProdCoprodEquiv B C D) :=
  (rfl)

/-- `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv` on pure tensors: the kernel factor is
transported along `x ↦ x₂`, and the functional on the cokernel line along the inverse of
`[y] ↦ [y₂ - C A⁻¹ y₁]`. -/
theorem detLineCoprodProdCoprodEquiv_tmul
    (x : TauCeti.detLine R (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).ker)
    (φ : Dual R (TauCeti.detLine R
      ((F₁ × F₂) ⧸ (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).range))) :
    A.detLineCoprodProdCoprodEquiv B C D (x ⊗ₜ φ) =
      (A.kerCoprodProdCoprodEquiv B C D).detLineCongr x ⊗ₜ
        (φ ∘ₗ (A.cokerCoprodProdCoprodEquiv B C D).detLineCongr.symm.toLinearMap) :=
  LinearMap.detLineCongrKerCoker_tmul _ _ x φ

/-- **Bijective trivializations.** When the Schur complement `S`, and so the block operator `M`,
is bijective, the isomorphism `det M ≃ det S` commutes with the identifications of both
determinant lines with the scalars given by bijectivity. -/
theorem detLineEquivOfBijective_detLineCoprodProdCoprodEquiv [Nontrivial R]
    (hS : Function.Bijective (A.schurComplement B C D))
    (x : ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[R] F₁ × F₂) :
      E₁ × E₂ →ₗ[R] F₁ × F₂).detLine) :
    LinearMap.detLineEquivOfBijective (f := ((A.schurComplement B C D : E₂ →L[R] F₂) :
        E₂ →ₗ[R] F₂)) hS (A.detLineCoprodProdCoprodEquiv B C D x) =
      LinearMap.detLineEquivOfBijective (f := ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) :
        E₁ × E₂ →L[R] F₁ × F₂) : E₁ × E₂ →ₗ[R] F₁ × F₂))
        ((A.bijective_coprod_prod_coprod_iff B C D).2 hS) x :=
  LinearMap.detLineEquivOfBijective_detLineCongrKerCoker _ hS _ _ x

/-- When the Schur complement `S`, and so the block operator `M`, is bijective, the isomorphism
`det M ≃ det S` sends the generator of `det M` given by bijectivity to that of `det S`. -/
theorem detLineCoprodProdCoprodEquiv_detLineEquivOfBijective_symm_one [Nontrivial R]
    (hS : Function.Bijective (A.schurComplement B C D)) :
    A.detLineCoprodProdCoprodEquiv B C D ((LinearMap.detLineEquivOfBijective
        (f := ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[R] F₁ × F₂) :
          E₁ × E₂ →ₗ[R] F₁ × F₂)) ((A.bijective_coprod_prod_coprod_iff B C D).2 hS)).symm 1) =
      (LinearMap.detLineEquivOfBijective (f := ((A.schurComplement B C D : E₂ →L[R] F₂) :
        E₂ →ₗ[R] F₂)) hS).symm 1 := by
  rw [LinearEquiv.eq_symm_apply, detLineEquivOfBijective_detLineCoprodProdCoprodEquiv A B C D hS,
    LinearEquiv.apply_symm_apply]

end Algebraic

end ContinuousLinearEquiv

namespace TauCeti

open Filter Set Topology

variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

section LDU

variable (A : E₁ ≃L[ℝ] F₁) (B : E₂ →L[ℝ] F₁) (C : E₁ →L[ℝ] F₂) (D : E₂ →L[ℝ] F₂)

/-- `ContinuousLinearEquiv.bijective` for the underlying linear map of the underlying continuous
linear map, the form in which determinant lines of operators are stated. -/
private theorem bijective_coe_coe : Function.Bijective ((A : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁) :=
  A.bijective

/-- The upper unitriangular automorphism `(x₁, x₂) ↦ (x₁ - A⁻¹ B x₂, x₂)` of `E₁ × E₂`. -/
private noncomputable def upperEquiv : (E₁ × E₂) ≃L[ℝ] E₁ × E₂ :=
  .ofContinuousLinearMap
    (.id ℝ _ - inl ℝ E₁ E₂ ∘L ((A.symm : F₁ →L[ℝ] E₁) ∘L B) ∘L snd ℝ E₁ E₂)
    (.id ℝ _ + inl ℝ E₁ E₂ ∘L ((A.symm : F₁ →L[ℝ] E₁) ∘L B) ∘L snd ℝ E₁ E₂)
    (by ext x <;> simp) (by ext x <;> simp)

/-- The lower unitriangular automorphism `(y₁, y₂) ↦ (y₁, y₂ + C A⁻¹ y₁)` of `F₁ × F₂`. -/
private noncomputable def lowerEquiv : (F₁ × F₂) ≃L[ℝ] F₁ × F₂ :=
  .ofContinuousLinearMap
    (.id ℝ _ + inr ℝ F₁ F₂ ∘L (C ∘L (A.symm : F₁ →L[ℝ] E₁)) ∘L fst ℝ F₁ F₂)
    (.id ℝ _ - inr ℝ F₁ F₂ ∘L (C ∘L (A.symm : F₁ →L[ℝ] E₁)) ∘L fst ℝ F₁ F₂)
    (by ext x <;> simp) (by ext x <;> simp)

/-- The square `M ∘ U⁻¹ = L ∘ (A ⊕ S)` of the LDU factorization of the block operator `M`. -/
private theorem coprod_prod_coprod_comp_upperEquiv :
    ((((A : E₁ →L[ℝ] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[ℝ] F₁ × F₂) :
        E₁ × E₂ →ₗ[ℝ] F₁ × F₂) ∘ₗ (upperEquiv A B).toLinearEquiv.toLinearMap =
      (lowerEquiv A C).toLinearEquiv.toLinearMap ∘ₗ
        ((A : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁).prodMap
          ((A.schurComplement B C D : E₂ →L[ℝ] F₂) : E₂ →ₗ[ℝ] F₂) := by
  ext x <;> simp [upperEquiv, lowerEquiv]
  abel

/-- **The isomorphism through the LDU factorization.** The inverse of `det M ≃ det S` is the
transport of determinant lines along the square `M ∘ U⁻¹ = L ∘ (A ⊕ S)`, after the identification
of `det S` with `det (A ⊕ S)` through the kernel and cokernel of `S`. -/
private theorem detLineCoprodProdCoprodEquiv_symm_eq_detLineCongr
    (y : ((A.schurComplement B C D : E₂ →L[ℝ] F₂) : E₂ →ₗ[ℝ] F₂).detLine) :
    (A.detLineCoprodProdCoprodEquiv B C D).symm y =
      (((A : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁).prodMap
          ((A.schurComplement B C D : E₂ →L[ℝ] F₂) : E₂ →ₗ[ℝ] F₂)).detLineCongr
        (upperEquiv A B).toLinearEquiv
        (lowerEquiv A C).toLinearEquiv (coprod_prod_coprod_comp_upperEquiv A B C D)
        (LinearMap.detLineCongrKerCoker
          (LinearMap.kerProdMapEquivOfInjective (f := ((A : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁))
            ((A.schurComplement B C D : E₂ →L[ℝ] F₂) : E₂ →ₗ[ℝ] F₂)
            (bijective_coe_coe A).injective).symm
          (LinearMap.cokerProdMapEquivOfSurjective (f := ((A : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁))
            ((A.schurComplement B C D : E₂ →L[ℝ] F₂) : E₂ →ₗ[ℝ] F₂)
            (bijective_coe_coe A).surjective).symm
          y) := by
  rw [LinearMap.detLineCongr_eq_detLineCongrKerCoker, ← LinearEquiv.trans_apply,
    ← LinearMap.detLineCongrKerCoker_trans,
    ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv_def, LinearMap.detLineCongrKerCoker_symm]
  congr 2
  · refine LinearEquiv.ext fun z ↦ Subtype.ext ?_
    rw [LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply,
      LinearMap.coe_kerProdMapEquivOfInjective_symm_apply,
      ContinuousLinearEquiv.coe_kerCoprodProdCoprodEquiv_symm_apply]
    simp [upperEquiv]
  · refine LinearEquiv.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on
    rw [LinearEquiv.trans_apply, LinearMap.cokerProdMapEquivOfSurjective_symm_mk,
      Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
      ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv_symm_mk]
    simp [lowerEquiv]

end LDU

variable [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F₁] [CompleteSpace F₂]

section Coherent

variable {X : Type*} [TopologicalSpace X] {A : X → E₁ ≃L[ℝ] F₁} {B : X → E₂ →L[ℝ] F₁}
  {C : X → E₁ →L[ℝ] F₂} {D : X → E₂ →L[ℝ] F₂} {s : Set X}

/-- **Coherence through the Schur complement.** Let `A`, `B`, `C` and `D` be families of blocks,
continuous on `s`, with invertible upper left blocks `A x` and Fredholm Schur complements
`S x = D x - C x (A x)⁻¹ B x`. If `v` is a continuous orientation of the determinant lines of the
Schur complements over `s`, its image under the inverse of
`ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv` is a continuous orientation of the
determinant lines of the block operators `M x = (A x B x; C x D x)`, although kernels and
cokernels jump. -/
theorem IsDetLineCoherentOn.detLineCoprodProdCoprodEquiv_symm
    {v : ∀ x, ((A x).schurComplement (B x) (C x) (D x) : E₂ →ₗ[ℝ] F₂).detLine}
    (hv : IsDetLineCoherentOn (fun x ↦ (A x).schurComplement (B x) (C x) (D x)) v s)
    (hA : ContinuousOn (fun x ↦ (A x : E₁ →L[ℝ] F₁)) s) (hB : ContinuousOn B s)
    (hC : ContinuousOn C s) (hD : ContinuousOn D s)
    (hF : ∀ x ∈ s, IsFredholm ((A x).schurComplement (B x) (C x) (D x))) :
    IsDetLineCoherentOn (fun x ↦ ((A x : E₁ →L[ℝ] F₁).coprod (B x)).prod ((C x).coprod (D x)))
      (fun x ↦ ((A x).detLineCoprodProdCoprodEquiv (B x) (C x) (D x)).symm (v x)) s := by
  have hA' : ContinuousOn (fun x ↦ ((A x).symm : F₁ →L[ℝ] E₁)) s :=
    fun x hx ↦ (hA x hx).continuousLinearEquiv_symm
  have hS := hA.continuousLinearEquiv_schurComplement hB hC hD
  have hFA (x : X) : IsFredholm (A x : E₁ →L[ℝ] F₁) := IsInvertible.isFredholm ⟨A x, rfl⟩
  -- The orientations of the upper left blocks given by invertibility are coherent.
  have ha := isDetLineCoherentOn_of_isInvertible (s := s)
    (v := fun x ↦ (LinearMap.detLineEquivOfBijective
      (f := ((A x : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁)) (bijective_coe_coe (A x))).symm 1)
    (fun x _ ↦ ⟨A x, rfl⟩) fun x _ ↦ by
      convert one_pos (α := ℝ)
      exact LinearEquiv.apply_symm_apply _ 1
  -- Their direct sums with `v` are coherent for the block-diagonal operators `A ⊕ S`, and,
  -- since `A` is bijective, they are `v` read through the kernels and cokernels of `S`.
  have hw := IsDetLineCoherentOn.prodMap hA hS (fun x _ ↦ hFA x) hF ha hv
    (w := fun x ↦ LinearMap.detLineCongrKerCoker
      (LinearMap.kerProdMapEquivOfInjective (f := ((A x : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁))
        (((A x).schurComplement (B x) (C x) (D x) : E₂ →L[ℝ] F₂) : E₂ →ₗ[ℝ] F₂)
        (bijective_coe_coe (A x)).injective).symm
      (LinearMap.cokerProdMapEquivOfSurjective (f := ((A x : E₁ →L[ℝ] F₁) : E₁ →ₗ[ℝ] F₁))
        (((A x).schurComplement (B x) (C x) (D x) : E₂ →L[ℝ] F₂) : E₂ →ₗ[ℝ] F₂)
        (bijective_coe_coe (A x)).surjective).symm (v x)) fun x _ _ _ _ _ ↦ by
    rw [LinearMap.detLineProdMapEquiv_symm_detLineEquivOfBijective_symm_one_tmul,
      LinearMap.finrank_quotient_range_eq_zero_of_surjective (bijective_coe_coe (A x)).surjective,
      zero_mul, pow_zero, one_smul]
  -- Transport along the squares `M ∘ U⁻¹ = L ∘ (A ⊕ S)` gives the inverse isomorphism.
  have hU : ContinuousOn (fun x ↦ (upperEquiv (A x) (B x) : E₁ × E₂ →L[ℝ] E₁ × E₂)) s := by
    simp only [upperEquiv, ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]
    exact continuousOn_const.sub (continuousOn_const.clm_comp
      ((hA'.clm_comp hB).clm_comp continuousOn_const))
  have hL : ContinuousOn (fun x ↦ (lowerEquiv (A x) (C x) : F₁ × F₂ →L[ℝ] F₁ × F₂)) s := by
    simp only [lowerEquiv, ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]
    exact continuousOn_const.add (continuousOn_const.clm_comp
      ((hC.clm_comp hA').clm_comp continuousOn_const))
  have key := hw.detLineCongr (hA.prod_mapL ℝ hS) (fun x hx ↦ (hFA x).prodMap (hF x hx)) hU hL
    fun x ↦ coprod_prod_coprod_comp_upperEquiv (A x) (B x) (C x) (D x)
  convert key using 1
  exact funext fun x ↦
    detLineCoprodProdCoprodEquiv_symm_eq_detLineCongr (A x) (B x) (C x) (D x) (v x)

/-- **Orientation transport through the Schur complement.** Along paths of blocks continuous
between `a` and `b`, with invertible upper left blocks and Fredholm Schur complements `S t`,
transporting an orientation along the block operators `M t` from `a` to `b` is transporting it
along the Schur complements, read through `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv` at
the two ends. -/
theorem detLineOrientationTransport_map_detLineCoprodProdCoprodEquiv_symm
    {A : ℝ → E₁ ≃L[ℝ] F₁} {B : ℝ → E₂ →L[ℝ] F₁} {C : ℝ → E₁ →L[ℝ] F₂} {D : ℝ → E₂ →L[ℝ] F₂}
    {a b : ℝ} (hA : ContinuousOn (fun t ↦ (A t : E₁ →L[ℝ] F₁)) (uIcc a b))
    (hB : ContinuousOn B (uIcc a b)) (hC : ContinuousOn C (uIcc a b))
    (hD : ContinuousOn D (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, IsFredholm ((A t).schurComplement (B t) (C t) (D t)))
    (o : Module.Ray ℝ (((A a).schurComplement (B a) (C a) (D a) : E₂ →L[ℝ] F₂) :
      E₂ →ₗ[ℝ] F₂).detLine) :
    detLineOrientationTransport
        (T := fun t ↦ ((A t : E₁ →L[ℝ] F₁).coprod (B t)).prod ((C t).coprod (D t))) a b
        (hA.clm_coprod_prod_coprod hB hC hD)
        (fun t ht ↦ ((A t).isFredholm_coprod_prod_coprod_iff (B t) (C t) (D t)).2 (hF t ht))
        (Module.Ray.map ((A a).detLineCoprodProdCoprodEquiv (B a) (C a) (D a)).symm o) =
      Module.Ray.map ((A b).detLineCoprodProdCoprodEquiv (B b) (C b) (D b)).symm
        (detLineOrientationTransport (T := fun t ↦ (A t).schurComplement (B t) (C t) (D t)) a b
          (hA.continuousLinearEquiv_schurComplement hB hC hD) hF o) := by
  induction o using Module.Ray.ind with | h v₀ hv₀ => ?_
  obtain ⟨v, rfl, hv⟩ := exists_isDetLineCoherentOn_Icc
    (hA.continuousLinearEquiv_schurComplement hB hC hD) hF left_mem_uIcc hv₀
  rw [Module.Ray.map_apply, detLineOrientationTransport_rayOfNeZero _ hF hv, Module.Ray.map_apply]
  exact detLineOrientationTransport_rayOfNeZero _ _
    (hv.detLineCoprodProdCoprodEquiv_symm hA hB hC hD hF)

end Coherent

end TauCeti

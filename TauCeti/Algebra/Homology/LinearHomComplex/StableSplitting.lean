/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Sewing

/-!
# The stable complex `U∨ ⊗ V` and the stable/unstable splitting

Let `U` and `V` be cochain complexes of modules over a commutative ring `R`, and `U∨ = Hom(U, R[0])`
the dual complex. In the orientation conventions of Morse and Floer theory, `U` is an oriented
Morse complex, its generator `u` of homological degree `k` placed in cochain degree `-k`, and `V` is
an oriented line concentrated in one even degree, such as the determinant line of the tangent space
of a symplectic manifold of dimension `2n`. The generators `s = u* ⊗ v` of the **stable complex**
`U∨ ⊗ V` then orient the stable manifolds when the generators `u` orient the unstable ones. This
file records the two formal identities of this complex, with the Koszul signs of Mathlib's
totalized tensor product.

**The basis differential.** For a form `f` on `Uᵖ`, of degree `-p` in `U∨`, and a cocycle `v` of
`V`, the differential of `U∨ ⊗ V` sends `f ⊗ v` to `(-1)^(-p + 1) ∑ⱼ f(d bⱼ) bⱼ* ⊗ v`, for a finite
basis `(bⱼ)` of `Uᵖ⁻¹` (`TauCeti.d_ιTensorObj_linearDual_tmul`). In homological degrees `k = -p`:
when `d u_(k+1),ⱼ = ∑ᵢ aⱼᵢ u_k,ᵢ`, the generators `s_k,ᵢ = u_k,ᵢ* ⊗ v` satisfy
`d s_k,ᵢ = (-1)^(k + 1) ∑ⱼ aⱼᵢ s_(k+1),ⱼ`.

**The stable/unstable splitting.** When `U` has a coevaluation, for instance when it is a finite
complex of finitely generated projective modules, the **stable/unstable splitting**
`TauCeti.linearHomComplexStableSplitting U V : V ⟶ (U∨ ⊗ V) ⊗ U` inserts the coevaluation
`R[0] ⟶ U∨ ⊗ U` of the braided pairing `(U∨, U)` around `V`:

`V ≅ R[0] ⊗ V ⟶ (U∨ ⊗ U) ⊗ V ≅ U∨ ⊗ (U ⊗ V) ⟶ U∨ ⊗ (V ⊗ U) ≅ (U∨ ⊗ V) ⊗ U`,

the middle arrow being the Koszul interchange of `U` and `V`. It is a morphism of complexes by
construction, as a composite of the coevaluation, unitors, associators and braiding. On bases
(`TauCeti.linearHomComplexStableSplitting_f_apply`) it sends `v` of degree `r` to
`∑ₚ ∑ᵢ (-1)^(p + p r) (b p i* ⊗ v) ⊗ b p i`: the coevaluation of the braided pairing contributes
`(-1)^p` (`TauCeti.linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply`) and the
interchange of `b p i` past `v` contributes `(-1)^(p r)`. When `r` is even, as for the determinant
line, the coefficient of `s_k ⊗ u_k` is `(-1)^k`
(`TauCeti.linearHomComplexStableSplitting_f_apply_of_even`).

**The split coevaluation.** Applied to the coevaluation `R[0] ⟶ V ⊗ V∨` of `V`, the splitting gives
`TauCeti.linearHomComplexSplitCoevaluation U V : R[0] ⟶ ((U∨ ⊗ V) ⊗ V∨) ⊗ U`, the factor `U`
interchanged past `V∨` to the end. It pairs the stable complex with its constraint `V∨` against
`U`. When the right evaluation of `V` is a left inverse of its coevaluation, as for a line of even
degree, contracting `V ⊗ V∨` by the right evaluation recovers the coevaluation of the braided
pairing `(U∨, U)` (`TauCeti.linearHomComplexSplitCoevaluation_comp_whiskerRight`): the line `V`
inserted and split is invisible after the contraction. In Floer theory `V` is the orientation line
of a negative-gradient graph, oriented by its first projection, and the split coevaluation glues a
positive plane, whose kernel carries `U∨ ⊗ V` and a constraint `V∨`, to a negative plane carrying
`U` through a broken gradient line.

## Main definitions

* `TauCeti.linearHomComplexStableSplitting`: the stable/unstable splitting
  `V ⟶ (U∨ ⊗ V) ⊗ U`.
* `TauCeti.linearHomComplexSplitCoevaluation`: the split coevaluation
  `R[0] ⟶ ((U∨ ⊗ V) ⊗ V∨) ⊗ U`.

## Main results

* `TauCeti.d_ιTensorObj_linearDual_tmul`: the differential of the stable complex on bases.
* `TauCeti.linearHomComplexStableSplitting_f_apply`: the stable/unstable splitting on bases.
* `TauCeti.linearHomComplexStableSplitting_f_apply_of_even`: its coefficient `(-1)^k` on a line of
  even degree.
* `TauCeti.linearHomComplexSplitCoevaluation_comp_whiskerRight`: contracting `V ⊗ V∨` in the split
  coevaluation gives the coevaluation of the braided pairing `(U∨, U)`.

## References

* C. A. Weibel, *An introduction to homological algebra*, Section 2.7, on the Hom and tensor
  complexes and their sign conventions.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and their coevaluations.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable {R : Type v} [CommRing R]

section Stable

variable {U V : CochainComplex (ModuleCat.{v} R) ℤ}

/-- **The differential of the stable complex on bases.** For a form `f` on `Uᵖ`, of degree `-p` in
the dual complex `U∨`, and a cocycle `v` of `V` of degree `r`, the differential of `U∨ ⊗ V` sends
`f ⊗ v` to `(-1)^(-p + 1) ∑ⱼ f(d bⱼ) • bⱼ* ⊗ v`, where `(bⱼ)` is a finite basis of `Uᵖ⁻¹` with dual
basis `(bⱼ*)`. In homological degrees `k = -p`, this is `d s_k = (-1)^(k + 1) ∑ a s_(k+1)` for the
generators `s = u* ⊗ v` of the stable complex. -/
theorem d_ιTensorObj_linearDual_tmul {p r : ℤ} {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R (U.X (p - 1))) (f : Module.Dual R (U.X p)) (v : V.X r)
    (hv : (V.d r (r + 1)).hom v = 0) :
    ((linearDual R U ⊗ V).d (-p + r) (-p + r + 1)).hom
        ((HomologicalComplex.ιTensorObj (linearDual R U) V (-p) r (-p + r) rfl).hom
          ((linearDualXEquiv U (add_neg_cancel p)).symm f ⊗ₜ v)) =
      (-p + 1).negOnePow • ∑ j, f ((U.d (p - 1) p).hom (b j)) •
        (HomologicalComplex.ιTensorObj (linearDual R U) V (-p + 1) r (-p + r + 1) (by omega)).hom
          ((linearDualXEquiv U (show p - 1 + (-p + 1) = 0 by omega)).symm (b.coord j) ⊗ₜ v) := by
  refine (HomologicalComplex.d_ιTensorObj_tmul (linearDual R U) V (p' := -p + 1) (q' := r + 1)
    rfl (by simp) (by simp) (by omega) (by omega) _ v).trans ?_
  rw [hv, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero,
    linearDual_d_linearDualXEquiv_symm_eq_sum b f, Units.smul_def, ← TensorProduct.smul_tmul',
    TensorProduct.sum_tmul]
  simp only [Units.smul_def, map_zsmul, map_sum, ← TensorProduct.smul_tmul', map_smul]

variable (U V) [IsIso (linearHomComplexDualTensor R U U)]

/-- The **stable/unstable splitting** `V ⟶ (U∨ ⊗ V) ⊗ U` of a cochain complex of modules `U` with
a coevaluation, such as a finite complex of finitely generated projective modules: the
coevaluation `R[0] ⟶ U∨ ⊗ U` of the braided pairing `(U∨, U)` inserted around `V`,
`V ≅ R[0] ⊗ V ⟶ (U∨ ⊗ U) ⊗ V ≅ U∨ ⊗ (U ⊗ V) ⟶ U∨ ⊗ (V ⊗ U) ≅ (U∨ ⊗ V) ⊗ U`, through the Koszul
interchange of `U` and `V`. On bases it is `v ↦ ∑ (-1)^(p + p r) (b* ⊗ v) ⊗ b` for `v` of degree
`r` (`TauCeti.linearHomComplexStableSplitting_f_apply`). -/
noncomputable def linearHomComplexStableSplitting : V ⟶ (linearDual R U ⊗ V) ⊗ U :=
  (λ_ V).inv ≫ (linearHomComplexCoevaluation R U ≫ (β_ (linearDual R U) U).inv) ▷ V ≫
    (α_ _ _ _).hom ≫ linearDual R U ◁ (β_ U V).hom ≫ (α_ _ _ _).inv

/-- The stable/unstable splitting is the coevaluation of the braided pairing `(U∨, U)` inserted
around `V`. -/
lemma linearHomComplexStableSplitting_def :
    linearHomComplexStableSplitting U V =
      (λ_ V).inv ≫ (linearHomComplexCoevaluation R U ≫ (β_ (linearDual R U) U).inv) ▷ V ≫
        (α_ _ _ _).hom ≫ linearDual R U ◁ (β_ U V).hom ≫ (α_ _ _ _).inv :=
  (rfl)

variable {U V} {ι : ℤ → Type*} [∀ p, Fintype (ι p)]

/-- **The stable/unstable splitting on bases.** Let `U` have a finite basis `b p` of each term
`Uᵖ`, and vanish outside the finite set of degrees `S`. Then the stable/unstable splitting sends
`v` of degree `r` to `∑ₚ ∑ᵢ (-1)^(p + p r) ((b p i)* ⊗ v) ⊗ b p i`, summed over `p ∈ S`, where
`(b p i)*` is the dual basis vector `(b p).coord i`. The sign `(-1)^p` comes from the coevaluation
of the braided pairing `(U∨, U)` and the sign `(-1)^(p r)` from the interchange of `b p i` and
`v`. -/
theorem linearHomComplexStableSplitting_f_apply (b : ∀ p, Module.Basis (ι p) R (U.X p))
    (S : Finset ℤ) (hS : ∀ p ∉ S, IsZero (U.X p)) (r : ℤ) (v : V.X r) :
    ((linearHomComplexStableSplitting U V).f r).hom v =
      ∑ p ∈ S, ∑ i, (p + p * r).negOnePow •
        (HomologicalComplex.ιTensorObj (linearDual R U ⊗ V) U (-p + r) p r (by omega)).hom
          ((HomologicalComplex.ιTensorObj (linearDual R U) V (-p) r (-p + r) rfl).hom
            ((linearDualXEquiv U (add_neg_cancel p)).symm ((b p).coord i) ⊗ₜ v) ⊗ₜ b p i) := by
  simp only [linearHomComplexStableSplitting_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [HomologicalComplex.leftUnitor_inv_f_apply,
    HomologicalComplex.whiskerRight_f_ιTensorObj_tmul,
    linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply b S hS]
  simp only [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Units.smul_def, ← TensorProduct.smul_tmul', map_zsmul]
  rw [HomologicalComplex.associator_hom_f_ιTensorObj_tmul (linearDual R U) U V (-p) p r 0 (p + r) r
      (neg_add_cancel p) rfl (zero_add r) (by omega),
    HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  -- The Koszul sign of interchanging `b p i` of degree `p` with `v` of degree `r` is `(-1)^(p r)`.
  rw [braiding_eq_tensorBraiding, HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul]
  simp only [Units.smul_def, TensorProduct.tmul_smul, map_zsmul]
  rw [HomologicalComplex.associator_inv_f_ιTensorObj_tmul (linearDual R U) V U (-p) r p (-p + r)
      (p + r) r rfl (by omega) (by omega) (by omega)]
  simp [smul_smul, Int.negOnePow_add]

/-- **The coefficient of the stable/unstable splitting on a line of even degree.** When `v` has even
degree `r`, the stable/unstable splitting sends it to `∑ₚ ∑ᵢ (-1)^p ((b p i)* ⊗ v) ⊗ b p i`. In
homological degrees `k = -p`, it has coefficient `(-1)^k` on `s_k ⊗ u_k`, where `s_k = u_k* ⊗ v`. -/
theorem linearHomComplexStableSplitting_f_apply_of_even (b : ∀ p, Module.Basis (ι p) R (U.X p))
    (S : Finset ℤ) (hS : ∀ p ∉ S, IsZero (U.X p)) {r : ℤ} (hr : Even r) (v : V.X r) :
    ((linearHomComplexStableSplitting U V).f r).hom v =
      ∑ p ∈ S, ∑ i, p.negOnePow •
        (HomologicalComplex.ιTensorObj (linearDual R U ⊗ V) U (-p + r) p r (by omega)).hom
          ((HomologicalComplex.ιTensorObj (linearDual R U) V (-p) r (-p + r) rfl).hom
            ((linearDualXEquiv U (add_neg_cancel p)).symm ((b p).coord i) ⊗ₜ v) ⊗ₜ b p i) := by
  rw [linearHomComplexStableSplitting_f_apply b S hS]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Int.negOnePow_add, Int.negOnePow_even _ (hr.mul_left p), mul_one]

end Stable


section SplitCoevaluation

variable (U V : CochainComplex (ModuleCat.{v} R) ℤ) [IsIso (linearHomComplexDualTensor R U U)]
  [IsIso (linearHomComplexDualTensor R V V)]

/-- The **split coevaluation** `R[0] ⟶ ((U∨ ⊗ V) ⊗ V∨) ⊗ U`: the coevaluation `R[0] ⟶ V ⊗ V∨` of
`V`, followed by the stable/unstable splitting of `V` and the Koszul interchange of `U` past
`V∨`. -/
noncomputable def linearHomComplexSplitCoevaluation :
    𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) ⟶ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⊗ U :=
  linearHomComplexCoevaluation R V ≫ linearHomComplexStableSplitting U V ▷ linearDual R V ≫
    (α_ _ U _).hom ≫ _ ◁ (β_ U (linearDual R V)).hom ≫ (α_ _ _ U).inv

/-- The split coevaluation is the coevaluation of `V`, split, with `U` interchanged past `V∨`. -/
lemma linearHomComplexSplitCoevaluation_def :
    linearHomComplexSplitCoevaluation U V =
      linearHomComplexCoevaluation R V ≫ linearHomComplexStableSplitting U V ▷ linearDual R V ≫
        (α_ _ U _).hom ≫ _ ◁ (β_ U (linearDual R V)).hom ≫ (α_ _ _ U).inv :=
  (rfl)

/-- **Contracting the split coevaluation.** If the right evaluation of `V` is a left inverse of its
coevaluation, as for a line of even degree, then contracting `V ⊗ V∨` in the split coevaluation by
the right evaluation gives the coevaluation `R[0] ⟶ U∨ ⊗ U` of the braided pairing `(U∨, U)`. -/
@[reassoc]
theorem linearHomComplexSplitCoevaluation_comp_whiskerRight
    (hV : linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _) :
    linearHomComplexSplitCoevaluation U V ≫ ((α_ _ V _).hom ≫
        linearDual R U ◁ linearHomComplexRightEvaluation R V ≫ (ρ_ _).hom) ▷ U =
      linearHomComplexCoevaluation R U ≫ (β_ (linearDual R U) U).inv := by
  set cU := linearHomComplexCoevaluation R U ≫ (β_ (linearDual R U) U).inv
  set cV := linearHomComplexCoevaluation R V with hcV
  -- Insert the coevaluation of `(U∨, U)` before that of `V`; `U` then crosses `V ⊗ V∨`, which the
  -- right evaluation contracts to the tensor unit.
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ _ ◁ cV ≫ cU ▷ _) ⊗≫
          linearDual R U ◁ (β_ U V).hom ▷ linearDual R V ⊗≫
            linearDual R U ◁ V ◁ (β_ U (linearDual R V)).hom ⊗≫
              linearDual R U ◁ linearHomComplexRightEvaluation R V ▷ U ⊗≫ 𝟙 _ := by
      rw [linearHomComplexSplitCoevaluation_def, linearHomComplexStableSplitting_def]
      monoidal
    _ = 𝟙 _ ⊗≫ cU ⊗≫ linearDual R U ◁ ((U ◁ cV ≫
          (β_ U (V ⊗ linearHomComplex R V (𝟙_ _))).hom) ⊗≫
            linearHomComplexRightEvaluation R V ▷ U) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, braiding_tensor_right_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ cU ⊗≫ linearDual R U ◁ ((β_ U (𝟙_ _)).hom ⊗≫
          (cV ≫ linearHomComplexRightEvaluation R V) ▷ U) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right]
      monoidal
    _ = cU := by
      rw [hcV, hV, braiding_tensorUnit_right]
      monoidal

end SplitCoevaluation

end TauCeti

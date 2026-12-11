/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Induction from a conjugate subgroup

Let `q : H →ₐc[R] K` be a morphism of Hopf algebras over a commutative ring `R`, with `H`
commutative and flat, so that `B = Spec K` acts on `G = Spec H` by translations through `q`, and
let `g` be a point of `G` with values in `R`. Composing `q` with the coordinate automorphism of
the inner automorphism `x ↦ g x g⁻¹` gives the morphism `b ↦ g b g⁻¹` from `B` to `G`, whose image
is the conjugate subgroup `g B g⁻¹`, parametrized by `B`.

For a character `χ` of `B`, right translation by `g`, `(ρ_g f)(x) = f(x g)`, carries the functions
`f` on `G` with

```text
f(x b) = χ(b) f(x)
```

onto the functions `F` with `F(x (g b g⁻¹)) = χ(b) F(x)`: indeed
`(ρ_g f)(x g b g⁻¹) = f(x g b) = χ(b) (ρ_g f)(x)`. Right translations commute with left
translations, so this is an isomorphism of comodules for the left regular coaction
`(a • f)(x) = f(a⁻¹ x)`. In the language of induced comodules, the comodule induced from a
character of `B` along `q` is isomorphic to the one induced from the same character along the
conjugate morphism: the module induced from a subgroup depends only on the conjugacy class of the
subgroup, the character being transported along the conjugation.

This is how statements about modules induced from a Borel subgroup are moved to the opposite Borel
subgroup, which is its conjugate by a representative of the longest element of the Weyl group.

## Main declarations

* `TauCeti.HopfAlgebra.map_id_pointConjugationAlgHom_comp_comulAlgHom_comp_rightTranslationAlgHom`:
  the identity `(ρ_g f)(x (g y g⁻¹)) = f((x g) y)` on the coordinate algebra.
* `TauCeti.Comodule.rightTranslationHom`: right translation by a point, as an endomorphism of the
  left regular comodule.
* `GroupLike.rightTranslationAlgHom_mem_rightWeightSubcomodule_iff`: `ρ_g f` has right weight `χ`
  for the conjugate morphism exactly when `f` has right weight `χ` for `q`; the inverse direction
  is `GroupLike.rightTranslationAlgHom_inv_mem_rightWeightSubcomodule_iff`.
* `TauCeti.Comodule.rightWeightPointConjugationHom`, with
  `TauCeti.Comodule.rightWeightPointConjugationHom_bijective`: right translation by `g`, as an
  isomorphism of comodules between the functions of right weight `χ` for `q` and for its conjugate.
* `TauCeti.Comodule.inducedPointConjugationHom`, with
  `TauCeti.Comodule.inducedPointConjugationHom_bijective`: the resulting isomorphism between the
  comodules induced from `χ` along `q` and along its conjugate.
* `TauCeti.Comodule.inducedEval_inducedPointConjugationHom`: it turns evaluation at the identity
  into evaluation at `g`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.5 and II.2.1.
* J. S. Milne, *Algebraic Groups* (2017), Definition 22.21 and Proposition 22.27.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

universe u v w

variable {R : Type u} {H : Type v} {K : Type w}
variable [CommRing R] [CommSemiring H] [HopfAlgebra R H]

namespace TauCeti.HopfAlgebra

open WithConv

/-- **Right translation and conjugation by the same point.** For a point `g`, the right translate
`ρ_g f` of a function satisfies `(ρ_g f)(x (g y g⁻¹)) = f((x g) y)`: conjugating the second
variable of the comultiplication of `ρ_g f` gives the right translate, in the first variable, of
the comultiplication of `f`. -/
theorem map_id_pointConjugationAlgHom_comp_comulAlgHom_comp_rightTranslationAlgHom
    (g : WithConv (H →ₐ[R] R)) :
    (Algebra.TensorProduct.map (AlgHom.id R H) (pointConjugationAlgHom g)).comp
        ((_root_.Bialgebra.comulAlgHom R H).comp (rightTranslationAlgHom g)) =
      (Algebra.TensorProduct.map (rightTranslationAlgHom g) (AlgHom.id R H)).comp
        (_root_.Bialgebra.comulAlgHom R H) := by
  apply toConv_injective
  rw [← AlgHom.comp_assoc, comp_rightTranslationAlgHom
      (x := toConv ((Algebra.TensorProduct.map (AlgHom.id R H) (pointConjugationAlgHom g)).comp
        (_root_.Bialgebra.comulAlgHom R H))),
    _root_.AlgHom.toConv_comp_comulAlgHom, _root_.AlgHom.toConv_comp_comulAlgHom,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id, AlgHom.comp_id,
    comp_pointConjugationAlgHom
      (x := toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)),
    comp_rightTranslationAlgHom
      (x := toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H))]
  -- Both sides are now `x g y` in the convolution group of `H ⊗[R] H`-valued points.
  simp only [mul_assoc, inv_mul_cancel, mul_one]

end TauCeti.HopfAlgebra

namespace TauCeti.Comodule

open TauCeti.HopfAlgebra

/-- **Right translation is an endomorphism of the left regular comodule.** Right translation by
a point `g`, `(ρ_g f)(x) = f(x g)`, commutes with the left regular coaction
`(a • f)(x) = f(a⁻¹ x)`. -/
noncomputable def rightTranslationHom (g : WithConv (H →ₐ[R] R)) :
    letI := leftRegular R H
    Hom R H H H :=
  letI := leftRegular R H
  { toLinearMap := (rightTranslationAlgHom g).toLinearMap
    map_coact := by
      ext f
      have h := AlgHom.congr_fun (map_id_rightTranslationAlgHom_comp_comulAlgHom g) f
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply] at h
      rw [LinearMap.comp_apply, LinearMap.comp_apply, leftRegular_coact,
        AlgHom.toLinearMap_apply, leftRegularCoact_apply, leftRegularCoact_apply, ← h]
      induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, hx, hy] }

/-- The endomorphism `rightTranslationHom g` is right translation by `g`. -/
@[simp]
theorem rightTranslationHom_apply (g : WithConv (H →ₐ[R] R)) (f : H) :
    rightTranslationHom g f = rightTranslationAlgHom g f :=
  (rfl)

end TauCeti.Comodule

variable [Module.Flat R H] [Semiring K] [HopfAlgebra R K]

namespace GroupLike

open TauCeti TauCeti.Comodule TauCeti.HopfAlgebra

/-- **Weight functions for a conjugate subgroup.** The right translate `ρ_g f` satisfies
`(ρ_g f)(x (g b g⁻¹)) = χ(b) (ρ_g f)(x)` exactly when `f(x b) = χ(b) f(x)`: right translation by
`g` exchanges the functions of right weight `χ` for `q` and for the composite of `q` with
conjugation by `g`. -/
theorem rightTranslationAlgHom_mem_rightWeightSubcomodule_iff {χ : GroupLike R K}
    {q : H →ₐc[R] K} {g : WithConv (H →ₐ[R] R)} {f : H} :
    rightTranslationAlgHom g f ∈
        χ.rightWeightSubcomodule (q.comp (pointConjugationBialgEquiv g).toBialgHom) ↔
      f ∈ χ.rightWeightSubcomodule q := by
  -- `(id ⊗ q c_g) Δ (ρ_g f) = (ρ_g ⊗ id) ((id ⊗ q) Δ f)`, by the identity on `H ⊗ H`.
  have key : ((q.comp (pointConjugationBialgEquiv g).toBialgHom).toCoalgHom : H →ₗ[R] K).lTensor H
      (Coalgebra.comul (rightTranslationAlgHom g f)) =
      (rightTranslationAlgHom g).toLinearMap.rTensor K
        ((q.toCoalgHom : H →ₗ[R] K).lTensor H (Coalgebra.comul f)) := by
    have h := AlgHom.congr_fun
      (map_id_pointConjugationAlgHom_comp_comulAlgHom_comp_rightTranslationAlgHom g) f
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply] at h
    have h' := congrArg ((q.toCoalgHom : H →ₗ[R] K).lTensor H) h
    have hl (t : H ⊗[R] H) :
        ((q.comp (pointConjugationBialgEquiv g).toBialgHom).toCoalgHom : H →ₗ[R] K).lTensor H t =
          (q.toCoalgHom : H →ₗ[R] K).lTensor H
            (Algebra.TensorProduct.map (AlgHom.id R H) (pointConjugationAlgHom g) t) := by
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp [← pointConjugationBialgEquiv_toAlgHom]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hr (t : H ⊗[R] H) :
        (q.toCoalgHom : H →ₗ[R] K).lTensor H
            (Algebra.TensorProduct.map (rightTranslationAlgHom g) (AlgHom.id R H) t) =
          (rightTranslationAlgHom g).toLinearMap.rTensor K
            ((q.toCoalgHom : H →ₗ[R] K).lTensor H t) := by
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hl, h', hr]
  -- Right translation by `g⁻¹` is a left inverse of `ρ_g ⊗ id`.
  have hinj : Function.Injective ((rightTranslationAlgHom g).toLinearMap.rTensor K) :=
    Function.LeftInverse.injective (g := (rightTranslationAlgHom g⁻¹).toLinearMap.rTensor K)
      fun t ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap]
        have h : (rightTranslationAlgHom g⁻¹).comp (rightTranslationAlgHom g) = AlgHom.id R H :=
          AlgHom.ext (rightTranslationAlgHom_inv_rightTranslationAlgHom g)
        rw [h, AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply]
  have hf : rightTranslationAlgHom g f ⊗ₜ[R] (χ : K) =
      (rightTranslationAlgHom g).toLinearMap.rTensor K (f ⊗ₜ[R] (χ : K)) := by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
  rw [mem_rightWeightSubcomodule, mem_rightWeightSubcomodule, key, hf, hinj.eq_iff]

/-- A function `F` satisfies `F(x (g b g⁻¹)) = χ(b) F(x)` exactly when its right translate by
`g⁻¹` satisfies `f(x b) = χ(b) f(x)`. -/
theorem rightTranslationAlgHom_inv_mem_rightWeightSubcomodule_iff {χ : GroupLike R K}
    {q : H →ₐc[R] K} {g : WithConv (H →ₐ[R] R)} {F : H} :
    rightTranslationAlgHom g⁻¹ F ∈ χ.rightWeightSubcomodule q ↔
      F ∈ χ.rightWeightSubcomodule (q.comp (pointConjugationBialgEquiv g).toBialgHom) := by
  rw [← rightTranslationAlgHom_mem_rightWeightSubcomodule_iff (g := g),
    rightTranslationAlgHom_rightTranslationAlgHom_inv]

end GroupLike

namespace TauCeti.Comodule

open TauCeti.HopfAlgebra

variable (χ : GroupLike R K) (q : H →ₐc[R] K) (g : WithConv (H →ₐ[R] R))

/-- **Right translation between weight functions of conjugate subgroups.** Right translation by
`g`, as a morphism of comodules from the functions with `f(x b) = χ(b) f(x)` to the functions with
`F(x (g b g⁻¹)) = χ(b) F(x)`, both under left translation. It is bijective
(`rightWeightPointConjugationHom_bijective`). -/
noncomputable def rightWeightPointConjugationHom :
    Hom R H (χ.rightWeightSubcomodule q)
      (χ.rightWeightSubcomodule (q.comp (pointConjugationBialgEquiv g).toBialgHom)) :=
  letI := leftRegular R H
  ((rightTranslationHom g).comp (Subcomodule.subtype (χ.rightWeightSubcomodule q))).codRestrict _
    fun f ↦ by
      rw [Hom.comp_apply, Subcomodule.subtype_apply, rightTranslationHom_apply,
        GroupLike.rightTranslationAlgHom_mem_rightWeightSubcomodule_iff]
      exact f.property

/-- The comparison `rightWeightPointConjugationHom` is right translation by `g`. -/
@[simp]
theorem coe_rightWeightPointConjugationHom_apply (f : χ.rightWeightSubcomodule q) :
    (rightWeightPointConjugationHom χ q g f : H) = rightTranslationAlgHom g (f : H) := by
  let _ := leftRegular R H
  rw [rightWeightPointConjugationHom, Hom.codRestrict_apply, Hom.comp_apply,
    Subcomodule.subtype_apply, rightTranslationHom_apply]

/-- **Conjugate subgroups have isomorphic weight functions.** Right translation by `g` is a
bijection from the functions of right weight `χ` for `q` onto those for the composite of `q` with
conjugation by `g`. -/
theorem rightWeightPointConjugationHom_bijective :
    Function.Bijective (rightWeightPointConjugationHom χ q g) := by
  refine ⟨fun f f' h ↦ Subtype.ext (rightTranslationAlgHom_injective g ?_), fun F ↦ ?_⟩
  · have h1 := congrArg Subtype.val h
    rwa [coe_rightWeightPointConjugationHom_apply, coe_rightWeightPointConjugationHom_apply] at h1
  · -- The preimage of `F` is its right translate by `g⁻¹`.
    exact ⟨⟨rightTranslationAlgHom g⁻¹ (F : H),
      GroupLike.rightTranslationAlgHom_inv_mem_rightWeightSubcomodule_iff.mpr F.property⟩,
      Subtype.ext (by rw [coe_rightWeightPointConjugationHom_apply,
        rightTranslationAlgHom_rightTranslationAlgHom_inv])⟩

/-- **Induction from a conjugate subgroup.** The morphism of comodules from the comodule induced
from the character `χ` along `q` to the one induced from `χ` along the composite of `q` with
conjugation by `g`: on the attached functions with `f(x b) = χ(b)⁻¹ f(x)` it is right translation
by `g`. It is bijective (`inducedPointConjugationHom_bijective`). -/
noncomputable def inducedPointConjugationHom :
    letI := groupLike (R := R) (C := K) (M := R) χ
    Hom R H (induced q.toCoalgHom R)
      (induced (q.comp (pointConjugationBialgEquiv g).toBialgHom).toCoalgHom R) :=
  (inducedGroupLikeLeftRegularInv χ (q.comp (pointConjugationBialgEquiv g).toBialgHom)).comp
    ((rightWeightPointConjugationHom χ⁻¹ q g).comp (inducedGroupLikeLeftRegularHom χ q))

/-- The comparison `inducedPointConjugationHom` sends `r ⊗ h` to `1 ⊗ S (ρ_g (r • S h))`, where
`S` is the antipode and `ρ_g` right translation by `g`. -/
theorem coe_inducedPointConjugationHom_apply
    (t : letI := groupLike (R := R) (C := K) (M := R) χ; induced q.toCoalgHom R) :
    letI := groupLike (R := R) (C := K) (M := R) χ
    (inducedPointConjugationHom χ q g t : R ⊗[R] H) =
      (1 : R) ⊗ₜ[R] HopfAlgebra.antipode R (rightTranslationAlgHom g
        (HopfAlgebra.antipode R (TensorProduct.lid R H (t : R ⊗[R] H)))) := by
  rw [inducedPointConjugationHom, Hom.comp_apply, coe_inducedGroupLikeLeftRegularInv_apply,
    Hom.comp_apply, coe_rightWeightPointConjugationHom_apply,
    coe_inducedGroupLikeLeftRegularHom_apply]

/-- The function attached to the image of `t` under `inducedPointConjugationHom` is the right
translate by `g` of the function attached to `t`. -/
theorem coe_inducedGroupLikeLeftRegularHom_inducedPointConjugationHom
    (t : letI := groupLike (R := R) (C := K) (M := R) χ; induced q.toCoalgHom R) :
    letI := groupLike (R := R) (C := K) (M := R) χ
    (inducedGroupLikeLeftRegularHom χ (q.comp (pointConjugationBialgEquiv g).toBialgHom)
        (inducedPointConjugationHom χ q g t) : H) =
      rightTranslationAlgHom g (inducedGroupLikeLeftRegularHom χ q t : H) := by
  rw [inducedPointConjugationHom, Hom.comp_apply,
    inducedGroupLikeLeftRegularHom_inducedGroupLikeLeftRegularInv, Hom.comp_apply,
    coe_rightWeightPointConjugationHom_apply]

/-- **Conjugate subgroups induce isomorphic comodules.** The comparison
`inducedPointConjugationHom` is bijective. -/
theorem inducedPointConjugationHom_bijective :
    letI := groupLike (R := R) (C := K) (M := R) χ
    Function.Bijective (inducedPointConjugationHom χ q g) :=
  (inducedGroupLikeLeftRegularInv_bijective χ _).comp
    ((rightWeightPointConjugationHom_bijective χ⁻¹ q g).comp
      (inducedGroupLikeLeftRegularHom_bijective χ q))

/-- **Evaluation at the identity becomes evaluation at `g`.** Under
`inducedPointConjugationHom`, the counit of Frobenius reciprocity `inducedEval` for the conjugate
subgroup is the value at `g` of the function attached to an element of the comodule induced along
`q`. -/
theorem inducedEval_inducedPointConjugationHom
    (t : letI := groupLike (R := R) (C := K) (M := R) χ; induced q.toCoalgHom R) :
    letI := groupLike (R := R) (C := K) (M := R) χ
    letI := Corestrict
      (M := induced (q.comp (pointConjugationBialgEquiv g).toBialgHom).toCoalgHom R)
      (q.comp (pointConjugationBialgEquiv g).toBialgHom).toCoalgHom
    inducedEval (q.comp (pointConjugationBialgEquiv g).toBialgHom).toCoalgHom
        (inducedPointConjugationHom χ q g t) =
      g.ofConv (inducedGroupLikeLeftRegularHom χ q t : H) := by
  rw [← counit_inducedGroupLikeLeftRegularHom,
    coe_inducedGroupLikeLeftRegularHom_inducedPointConjugationHom, ← Bialgebra.counitAlgHom_apply,
    ← AlgHom.comp_apply, counitAlgHom_comp_rightTranslationAlgHom]

end TauCeti.Comodule

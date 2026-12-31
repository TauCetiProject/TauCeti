/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.WeylModule.Universal
public import TauCeti.Algebra.Coalgebra.Subcomodule.Head
import TauCeti.Algebra.Coalgebra.Comodule.Inverse

/-!
# The contravariant form on a Weyl module of GLₙ

For a dominant weight over any commutative ring, the normalized map from the Weyl module
`Δ(d)` to the induced module `∇(d)` gives a pairing on `Δ(d)`. We use the transpose
anti-involution, so contravariance means `(g x, y) = (x, gᵀ y)`. Bundling the form as a
comodule morphism expresses this identity scheme-theoretically.

Evaluation identifies `∇(d)` with the contravariant dual of `Δ(d)`. Consequently every
contravariant form is determined by its value on the canonical generator paired with itself,
and is symmetric, even in characteristic two. Over a field the radical of the normalized
form is the greatest proper subrepresentation, and the quotient is the simple module of
highest weight `d`.

## References

* Fang–Lim–Tan, arXiv:1904.13040v2, §2.1, for the normalized integral form.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part II, §§2.12–2.14.
-/

public section

namespace TauCeti.GeneralLinear.WeylModule

universe u

variable (R : Type u) [CommRing R] {n : ℕ}

section Evaluation

variable (d : Fin n → ℤ)

private theorem exists_evaluation :
    letI := contravariantDual (R := R) (n := n) (WeylModule R d)
    ∃ e : Comodule.Hom R (coordinateHopfAlgebra R n) (lowerInduced R d)
      (Module.Dual R (WeylModule R d)), ∀ F x, e F x = equivDual R d x F := by
  -- Transpose the defining pairing Δ × ∇ → R using the involution on coordinates.
  have h : letI := contravariantDual (R := R) (n := n) (lowerInduced R d)
    ∃ f : Comodule.Hom R (coordinateHopfAlgebra R n) (WeylModule R d)
      (Module.Dual R (lowerInduced R d)), ∀ x, f x = equivDual R d x := by
    let _ := contravariantDual (R := R) (n := n) (lowerInduced R d)
    refine ⟨Comodule.transportInvHom (equivDual R d).symm, fun x ↦ ?_⟩
    rw [Comodule.transportInvHom_apply, LinearEquiv.symm_symm]
  revert h
  rw [contravariantDual_def, contravariantDual_def]
  rintro ⟨f, hf⟩
  refine ⟨f.contravariantDualFlip inverseTransposeCoordinateIso_hom_antipode_apply_apply,
    fun F x ↦ ?_⟩
  rw [Comodule.Hom.contravariantDualFlip_apply, hf]

/-- Evaluation from the induced module to the contravariant dual of the Weyl module. -/
noncomputable def evaluation :
    letI := contravariantDual (R := R) (n := n) (WeylModule R d)
    Comodule.Hom R (coordinateHopfAlgebra R n) (lowerInduced R d)
      (Module.Dual R (WeylModule R d)) :=
  (exists_evaluation R d).choose

@[simp]
theorem evaluation_apply (F : lowerInduced R d) (x : WeylModule R d) :
    evaluation R d F x = equivDual R d x F :=
  (exists_evaluation R d).choose_spec F x

/-- The evaluation pairing between the induced and Weyl modules is perfect. -/
theorem evaluation_bijective : Function.Bijective (evaluation R d) := by
  let e := (Module.evalEquiv R (lowerInduced R d)).trans (equivDual R d).dualMap
  have h : ⇑(evaluation R d) = ⇑e := by
    funext F
    exact LinearMap.ext fun x ↦ by
      rw [evaluation_apply, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
        Module.evalEquiv_apply, Module.Dual.eval_apply]
  rw [h]
  exact e.bijective

end Evaluation

variable (d : DominantWeight n)

/-- The contravariant form on the Weyl module normalized to take value one on the
canonical generator paired with itself. -/
noncomputable def contravariantForm :
    letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
    Comodule.Hom R (coordinateHopfAlgebra R n) (WeylModule R d.val)
      (Module.Dual R (WeylModule R d.val)) :=
  letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
  (evaluation R d.val).comp (toLowerInduced R d)

/-- The pairing evaluates the second argument on the image of the first in the induced module. -/
theorem contravariantForm_apply (x y : WeylModule R d.val) :
    contravariantForm R d x y = equivDual R d.val y (toLowerInduced R d x) := by
  let _ := contravariantDual (R := R) (n := n) (WeylModule R d.val)
  rw [contravariantForm, Comodule.Hom.comp_apply, evaluation_apply]

@[simp]
theorem contravariantForm_generator_generator :
    contravariantForm R d (generator R d.val) (generator R d.val) = 1 := by
  rw [contravariantForm_apply, equivDual_generator, toLowerInduced_generator,
    LinearMap.comp_apply, SMulMemClass.subtype_apply, lowerInduced.counit_highestWeightVector]

/-- Every contravariant form on a Weyl module is the normalized form multiplied by its
value on the canonical generator paired with itself. -/
theorem eq_smul_contravariantForm
    (f : letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
      Comodule.Hom R (coordinateHopfAlgebra R n) (WeylModule R d.val)
        (Module.Dual R (WeylModule R d.val))) :
    letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
    f = f (generator R d.val) (generator R d.val) • contravariantForm R d := by
  let _ := contravariantDual (R := R) (n := n) (WeylModule R d.val)
  let g := ((evaluation R d.val).inverse (evaluation_bijective R d.val)).comp f
  have hg (x : WeylModule R d.val) : evaluation R d.val (g x) = f x := by
    rw [Comodule.Hom.comp_apply, Comodule.Hom.apply_inverse_apply]
  have hc : homLowerInducedEquiv R d g = f (generator R d.val) (generator R d.val) := by
    rw [homLowerInducedEquiv_apply, ← hg, evaluation_apply, equivDual_generator,
      LinearMap.comp_apply, SMulMemClass.subtype_apply]
  have he := (homLowerInducedEquiv R d).symm_apply_apply g
  rw [hc, homLowerInducedEquiv_symm_apply] at he
  refine Comodule.Hom.ext fun x ↦ ?_
  rw [← hg x, ← he, Comodule.Hom.smul_apply, map_smul, Comodule.Hom.smul_apply,
    contravariantForm, Comodule.Hom.comp_apply]

/-- Every contravariant form on a Weyl module is symmetric. -/
theorem isSymm_hom_contravariantDual
    (f : letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
      Comodule.Hom R (coordinateHopfAlgebra R n) (WeylModule R d.val)
        (Module.Dual R (WeylModule R d.val))) :
    letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
    LinearMap.IsSymm (f.toLinearMap : LinearMap.BilinForm R (WeylModule R d.val)) := by
  have unique : letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
    ∀ g : Comodule.Hom R (coordinateHopfAlgebra R n) (WeylModule R d.val)
      (Module.Dual R (WeylModule R d.val)), (∀ x y, g x y = f y x) → g = f := by
    intro g hg
    exact (eq_smul_contravariantForm R d g).trans
      (by rw [hg, ← eq_smul_contravariantForm R d f])
  -- Express both morphisms using the same coalgebra twist before transposing.
  revert f
  rw [contravariantDual_def]
  intro f unique
  let _ := Comodule.contravariantDual (WeylModule R d.val)
    (inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom
  refine LinearMap.isSymm_def.mpr fun x y ↦ ?_
  rw [RingHom.id_apply, Comodule.Hom.coe_toLinearMap]
  have h := Comodule.Hom.contravariantDualFlip_apply
    inverseTransposeCoordinateIso_hom_antipode_apply_apply f
  have he := h x y
  rwa [unique _ h] at he

/-- The identity `(g x, y) = (x, gᵀ y)` in the coordinate ring, so it holds on points
over every commutative base algebra. -/
theorem matrixCoefficient_contravariantForm (x y : WeylModule R d.val) :
    Comodule.matrixCoefficient (R := R) (C := coordinateHopfAlgebra R n)
        (contravariantForm R d y) x =
      transposeCoordinateAlgEquiv R n
        (Comodule.matrixCoefficient (R := R) (C := coordinateHopfAlgebra R n)
          (contravariantForm R d x) y) := by
  let _ := contravariantDual (R := R) (n := n) (WeylModule R d.val)
  have hs := LinearMap.isSymm_def.mp (isSymm_hom_contravariantDual R d (contravariantForm R d))
  have h : contravariantForm R d y =
      (Module.Dual.eval R _ y).comp (contravariantForm R d).toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.comp_apply, Module.Dual.eval_apply, Comodule.Hom.coe_toLinearMap]
    exact hs y z
  rw [h, ← Comodule.matrixCoefficient_map, matrixCoefficient_contravariantDual_eval]

/-- The radical of the form is the kernel of the normalized map to the induced module. -/
theorem ker_contravariantForm :
    letI := contravariantDual (R := R) (n := n) (WeylModule R d.val)
    (contravariantForm R d).ker = (toLowerInduced R d).ker := by
  let _ := contravariantDual (R := R) (n := n) (WeylModule R d.val)
  refine SetLike.ext fun x ↦ ?_
  rw [Comodule.Hom.mem_ker, Comodule.Hom.mem_ker, contravariantForm, Comodule.Hom.comp_apply,
    map_eq_zero_iff _ (evaluation_bijective R d.val).injective]

/-- Over any field the radical is the greatest proper subrepresentation of the Weyl module. -/
theorem isGreatest_ker_contravariantForm (k : Type u) [Field k] :
    letI := contravariantDual (R := k) (n := n) (WeylModule k d.val)
    IsGreatest {W : Subcomodule k (coordinateHopfAlgebra k n) (WeylModule k d.val) | W ≠ ⊤}
      (contravariantForm k d).ker := by
  rw [ker_contravariantForm]
  exact isGreatest_ker_toLowerInduced d

/-- The normalized map identifies the quotient by the radical with the simple representation
`L(d)` inside the regular representation, compatibly with the inclusion of `∇(d)`. -/
theorem exists_bijective_quotient_ker_contravariantForm (k : Type u) [Field k] :
    letI := contravariantDual (R := k) (n := n) (WeylModule k d.val)
    let K := (contravariantForm k d).ker
    ∃ e : Comodule.Hom k (coordinateHopfAlgebra k n)
        (WeylModule k d.val ⧸ K.toSubmodule) (simpleSubcomodule k d),
      Function.Bijective e ∧ ∀ x, (e (K.mkQ x) : coordinateHopfAlgebra k n) =
        (toLowerInduced k d x : coordinateHopfAlgebra k n) := by
  let _ := contravariantDual (R := k) (n := n) (WeylModule k d.val)
  let K := (contravariantForm k d).ker
  let a := (lowerInduced k d.val).subtype.comp (toLowerInduced k d)
  have ha (x) : a x ∈ simpleSubcomodule k d := by
    rw [← range_subtype_comp_toLowerInduced]
    exact Comodule.Hom.mem_range.mpr ⟨x, rfl⟩
  let f := a.codRestrict (simpleSubcomodule k d) ha
  have hf (x) : (f x : coordinateHopfAlgebra k n) = (toLowerInduced k d x : _) := by
    rw [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
  have hne : f ≠ 0 := by
    intro h
    have he := hf (generator k d.val)
    rw [h, Comodule.Hom.zero_apply, ← Subcomodule.subtype_apply, map_zero,
      toLowerInduced_generator] at he
    apply_fun Coalgebra.counit (R := k) at he
    rw [map_zero, lowerInduced.counit_highestWeightVector] at he
    exact zero_ne_one he
  have hK := isGreatest_ker_contravariantForm d k
  have hle : K.toSubmodule ≤ LinearMap.ker f.toLinearMap := by
    rw [← Comodule.Hom.ker_toSubmodule, Subcomodule.ker_eq_of_isGreatest hK hne]
  refine ⟨K.liftQ f hle, Subcomodule.liftQ_bijective_of_isGreatest hK hne hle, fun x ↦ ?_⟩
  rw [Subcomodule.mkQ_apply, Subcomodule.liftQ_apply, hf]

end TauCeti.GeneralLinear.WeylModule

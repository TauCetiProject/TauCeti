/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Stability

/-!
# Flat base change of cotensor induction

For a coalgebra map `f : C → D` with `C` flat, cotensor induction commutes with
flat extension of the coefficient ring. In particular induction of rational
representations commutes with every extension of the base field. No finiteness
or flatness hypothesis is imposed on the coefficient comodule, and the map
`f` need not be surjective.

The comparison is the restriction of tensor distribution to the cotensor
equalizer. It is natural in the coefficient comodule and preserves counit
evaluation.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.5.
-/

public section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

namespace TauCeti.Comodule

universe u v w x y z

variable {R : Type u} [CommRing R] (A : Type v) [CommRing A] [Algebra R A]
variable {C : Type w} [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable {D : Type x} [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable (f : C →ₗc[R] D)
variable {M : Type y} [AddCommMonoid M] [Module R M] [Comodule R D M]

attribute [local instance] cofree baseChange

private noncomputable def targetDistrib :
    A ⊗[R] ((M ⊗[R] D) ⊗[R] C) ≃ₗ[A]
      ((A ⊗[R] M) ⊗[A] (A ⊗[R] D)) ⊗[A] (A ⊗[R] C) :=
  distribBaseChange R A (M ⊗[R] D) C ≪≫ₗ
    TensorProduct.congr (distribBaseChange R A M D) (LinearEquiv.refl A _)

omit [Module.Flat R C] in
private theorem coact_rTensor_distrib (t : A ⊗[R] (M ⊗[R] C)) :
    (coact (R := A) (C := A ⊗[R] D) (M := A ⊗[R] M)).rTensor (A ⊗[R] C)
        (distribBaseChange R A M C t) =
      targetDistrib (M := M) A
        (((coact (R := R) (C := D) (M := M)).rTensor C).baseChange A t) := by
  have hc : coact (R := A) (C := A ⊗[R] D) (M := A ⊗[R] M) =
      (distribBaseChange R A M D).toLinearMap ∘ₗ
        (coact (R := R) (C := D) (M := M)).baseChange A := by
    apply LinearMap.ext
    intro x
    rw [baseChange_coact, baseChangeCoact_apply]
    rfl
  have h := cofreeBaseChangeHom_cofreeMap (C := C) A
    (coact (R := R) (C := D) (M := M)) t
  apply_fun (distribBaseChange R A M D).toLinearMap.rTensor (A ⊗[R] C) at h
  simpa only [cofreeBaseChangeHom_apply, ← Hom.coe_toLinearMap,
    Hom.baseChange_toLinearMap, Hom.cofreeMap_toLinearMap, targetDistrib,
    LinearEquiv.trans_apply, ← LinearEquiv.coe_toLinearMap,
    TensorProduct.toLinearMap_congr, LinearEquiv.refl_toLinearMap,
    ← LinearMap.rTensor_def, hc, LinearMap.rTensor_comp,
    LinearMap.comp_apply] using h.symm

omit [Module.Flat R C] [Comodule R D M] in
private theorem cofreeLift_distrib (t : A ⊗[R] (M ⊗[R] C)) :
    Hom.cofreeLift (C := A ⊗[R] C)
        ((Coalgebra.TensorProduct.map (CoalgHom.id A A) f :
          A ⊗[R] C →ₗ[A] A ⊗[R] D).lTensor (A ⊗[R] M))
        (distribBaseChange R A M C t) =
      targetDistrib (M := M) A
        ((Hom.cofreeLift (C := C) ((f : C →ₗ[R] D).lTensor M)).toLinearMap.baseChange A t) := by
  let g := (Coalgebra.TensorProduct.map (CoalgHom.id A A) f :
    A ⊗[R] C →ₗ[A] A ⊗[R] D).lTensor (A ⊗[R] M)
  have hg : (distribBaseChange R A M D).toLinearMap ∘ₗ
      ((f : C →ₗ[R] D).lTensor M).baseChange A =
      g ∘ₗ (distribBaseChange R A M C).toLinearMap := by
    apply LinearMap.ext
    intro s
    apply (distribBaseChange R A M D).symm.injective
    have h := LinearMap.congr_fun
      (distribBaseChange_symm_comp_map_baseChange (A := A)
        (LinearMap.id : M →ₗ[R] M) (f : C →ₗ[R] D))
      (distribBaseChange R A M C s)
    simpa [g, LinearMap.lTensor_def, LinearMap.baseChange] using h.symm
  have h := congrArg
    (fun k ↦ ((Hom.cofreeMap (C := A ⊗[R] C)
      (distribBaseChange R A M D).toLinearMap).comp k) t)
    (cofreeBaseChangeHom_comp_baseChange_cofreeLift A ((f : C →ₗ[R] D).lTensor M))
  rw [Hom.cofreeMap_comp_cofreeLift, hg,
    ← cofreeBaseChangeHom_toLinearMap (C := C) (M := M) A] at h
  rw [← Hom.cofreeLift_comp] at h
  simpa only [Hom.comp_apply, cofreeBaseChangeHom_apply, Hom.cofreeMap_apply,
    ← Hom.coe_toLinearMap, Hom.baseChange_toLinearMap, targetDistrib, LinearEquiv.trans_apply,
    ← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr,
    LinearEquiv.refl_toLinearMap, ← LinearMap.rTensor_def] using h.symm

private theorem mem_induced_distribBaseChange_iff (t : A ⊗[R] (M ⊗[R] C)) :
    distribBaseChange R A M C t ∈
        induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M) ↔
      ((coact (R := R) (C := D) (M := M)).rTensor C).baseChange A t =
        (Hom.cofreeLift (C := C) ((f : C →ₗ[R] D).lTensor M)).toLinearMap.baseChange A t := by
  rw [mem_induced_iff, ← Hom.cofreeLift_lTensor_apply
    (Coalgebra.TensorProduct.map (CoalgHom.id A A) f :
      A ⊗[R] C →ₗ[A] A ⊗[R] D),
    coact_rTensor_distrib, cofreeLift_distrib]
  exact (targetDistrib (M := M) A).injective.eq_iff

private theorem baseChange_subtype_mem_induced (t : A ⊗[R] induced f M) :
    distribBaseChange R A M C ((SMulMemClass.subtype (induced f M)).baseChange A t) ∈
      induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M) := by
  rw [mem_induced_distribBaseChange_iff]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a t =>
    simpa only [LinearMap.baseChange_tmul, SMulMemClass.subtype_apply,
      Hom.coe_toLinearMap, Hom.cofreeLift_lTensor_apply] using
      congrArg (fun s ↦ a ⊗ₜ[R] s) ((mem_induced_iff f).mp t.property)

private theorem induced_toSubmodule_eq_eqLocus :
    (induced f M).toSubmodule = LinearMap.eqLocus
      ((coact (R := R) (C := D) (M := M)).rTensor C)
      (Hom.cofreeLift (C := C) ((f : C →ₗ[R] D).lTensor M)).toLinearMap := by
  ext s
  rw [Subcomodule.mem_toSubmodule, mem_induced_iff, LinearMap.mem_eqLocus,
    Hom.coe_toLinearMap, Hom.cofreeLift_lTensor_apply]

/-- Tensor distribution identifies the base-changed cotensor equalizer with the
cotensor equalizer for the base-changed coalgebra map. -/
theorem mem_induced_baseChange_iff [Module.Flat R A] {t : A ⊗[R] (M ⊗[R] C)} :
    distribBaseChange R A M C t ∈
        induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M) ↔
      t ∈ (induced f M).toSubmodule.baseChange A := by
  let l := (coact (R := R) (C := D) (M := M)).rTensor C
  let r := (Hom.cofreeLift (C := C) ((f : C →ₗ[R] D).lTensor M)).toLinearMap
  -- Mathlib's flat equalizer lemmas are stated for additive groups; over a ring every module
  -- is one, so the group structure is derived from the scalars.
  let : AddCommGroup (M ⊗[R] C) := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup ((M ⊗[R] D) ⊗[R] C) := Module.addCommMonoidToAddCommGroup R
  have h := Module.Flat.eqLocus_lTensor_eq A A l r
  rw [lTensor_eq_baseChange, lTensor_eq_baseChange, lTensor_eq_baseChange] at h
  rw [induced_toSubmodule_eq_eqLocus, Submodule.baseChange, ← h, LinearMap.mem_eqLocus]
  exact mem_induced_distribBaseChange_iff A f t

/-- The canonical comodule morphism from base change of an induced comodule to
induction of the base-changed comodule. Its ambient map distributes scalars. -/
noncomputable def inducedBaseChangeHom :
    Hom A (A ⊗[R] C) (A ⊗[R] induced f M)
      (induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M)) :=
  ((cofreeBaseChangeHom A).comp (Hom.baseChange A (Subcomodule.subtype (induced f M)))).codRestrict
    (induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M))
    (fun t ↦ by
      simpa only [Hom.comp_apply, cofreeBaseChangeHom_apply, ← Hom.coe_toLinearMap,
        Hom.baseChange_toLinearMap, Subcomodule.subtype_toLinearMap] using
        baseChange_subtype_mem_induced A f t)

/-- In the ambient tensor product the induction comparison is tensor distribution
following the base change of the equalizer inclusion. -/
@[simp]
theorem coe_inducedBaseChangeHom_apply (t : A ⊗[R] induced f M) :
    (inducedBaseChangeHom A f t : (A ⊗[R] M) ⊗[A] (A ⊗[R] C)) =
      distribBaseChange R A M C
        ((SMulMemClass.subtype (induced f M)).baseChange A t) := by
  rw [inducedBaseChangeHom, Hom.codRestrict_apply, Hom.comp_apply]
  simp only [cofreeBaseChangeHom_apply, ← Hom.coe_toLinearMap,
    Hom.baseChange_toLinearMap, Subcomodule.subtype_toLinearMap]

variable [Module.Flat R A]

/-- The induction comparison is bijective for flat scalar extensions. -/
theorem inducedBaseChangeHom_bijective :
    Function.Bijective (inducedBaseChangeHom (M := M) A f) := by
  let l := (coact (R := R) (C := D) (M := M)).rTensor C
  let r := (Hom.cofreeLift (C := C) ((f : C →ₗ[R] D).lTensor M)).toLinearMap
  -- As in the membership comparison, these group structures are derived from the scalars.
  let : AddCommGroup (M ⊗[R] C) := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup ((M ⊗[R] D) ⊗[R] C) := Module.addCommMonoidToAddCommGroup R
  let source := LinearEquiv.ofEq _ _ (induced_toSubmodule_eq_eqLocus (M := M) f)
  have target : LinearMap.eqLocus (lTensor A A l) (lTensor A A r) =
      (induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f)
        (A ⊗[R] M)).toSubmodule.comap (distribBaseChange R A M C).toLinearMap := by
    ext t
    rw [lTensor_eq_baseChange, lTensor_eq_baseChange]
    exact (mem_induced_distribBaseChange_iff A f t).symm
  let e := (congr (LinearEquiv.refl A A) source) ≪≫ₗ
    LinearMap.tensorEqLocusEquiv A A l r ≪≫ₗ
    LinearEquiv.ofEq _ _ target ≪≫ₗ (distribBaseChange R A M C).ofSubmodule'
      (induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M)).toSubmodule
  have he : e.toLinearMap = (inducedBaseChangeHom A f).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a t
    apply Subtype.ext
    calc
      _ = distribBaseChange R A M C (a ⊗ₜ[R] t.val) := by
        simp only [e, source, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
          LinearEquiv.ofSubmodule'_apply, LinearEquiv.coe_ofEq_apply, congr_tmul,
          LinearEquiv.refl_apply, LinearMap.tensorEqLocusEquiv_apply,
          LinearMap.tensorEqLocus_tmul]
      _ = _ := (coe_inducedBaseChangeHom_apply A f (a ⊗ₜ[R] t)).symm
  have hb : Function.Bijective e.toLinearMap := e.bijective
  rw [he] at hb
  exact hb

/-- **Flat base change of cotensor induction.** This is the linear equivalence
underlying the canonical comodule comparison. It applies in particular to every
field extension, without any finiteness assumption on the comodule. -/
noncomputable def inducedBaseChangeEquiv :
    A ⊗[R] induced f M ≃ₗ[A]
      induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M) :=
  LinearEquiv.ofBijective (inducedBaseChangeHom A f).toLinearMap
    (inducedBaseChangeHom_bijective A f)

/-- The flat base-change equivalence acts by the canonical comodule morphism. -/
@[simp]
theorem inducedBaseChangeEquiv_apply (t : A ⊗[R] induced f M) :
    inducedBaseChangeEquiv A f t = inducedBaseChangeHom A f t := (rfl)

/-- The inverse comparison recovers the original ambient tensor after distribution. -/
@[simp]
theorem distribBaseChange_baseChange_inducedBaseChangeEquiv_symm_apply
    (t : induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M)) :
    distribBaseChange R A M C
        ((SMulMemClass.subtype (induced f M)).baseChange A
          ((inducedBaseChangeEquiv A f).symm t)) = t.val := by
  rw [← coe_inducedBaseChangeHom_apply, ← inducedBaseChangeEquiv_apply,
    LinearEquiv.apply_symm_apply]

omit [Module.Flat R A] in
/-- The induction comparison preserves evaluation at the identity. -/
theorem inducedEval_inducedBaseChangeHom (t : A ⊗[R] induced f M) :
    letI := Corestrict (M := induced f M) f
    letI := Corestrict
      (M := induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M))
      (Coalgebra.TensorProduct.map (CoalgHom.id A A) f)
    inducedEval (Coalgebra.TensorProduct.map (CoalgHom.id A A) f)
        (inducedBaseChangeHom A f t) =
      (inducedEval f).toLinearMap.baseChange A t := by
  let := Corestrict (M := induced f M) f
  let := Corestrict
    (M := induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M))
    (Coalgebra.TensorProduct.map (CoalgHom.id A A) f)
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a t =>
    rw [inducedEval_apply, coe_inducedBaseChangeHom_apply, LinearMap.baseChange_tmul,
      SMulMemClass.subtype_apply]
    have h := cofreeCounit_cofreeBaseChangeHom (C := C) (M := M) A (a ⊗ₜ[R] t.val)
    rw [cofreeBaseChangeHom_apply] at h
    simpa only [LinearMap.baseChange_tmul, Hom.coe_toLinearMap, inducedEval_apply] using h

variable {N : Type z} [AddCommMonoid N] [Module R N] [Comodule R D N]

omit [Module.Flat R A] in
/-- Base change of induction is natural in the coefficient comodule. -/
theorem inducedBaseChangeHom_inducedMap (g : Hom R D M N) (t : A ⊗[R] induced f M) :
    inducedBaseChangeHom A f (Hom.baseChange A (inducedMap f g) t) =
      inducedMap (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (Hom.baseChange A g)
        (inducedBaseChangeHom A f t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a t =>
    apply Subtype.ext
    simp only [Hom.baseChange_tmul, coe_inducedBaseChangeHom_apply, LinearMap.baseChange_tmul,
      SMulMemClass.subtype_apply, coe_inducedMap_apply,
      Hom.baseChange_toLinearMap]
    have h := cofreeBaseChangeHom_cofreeMap (C := C) A g.toLinearMap (a ⊗ₜ[R] t.val)
    simpa only [cofreeBaseChangeHom_apply, Hom.baseChange_tmul, Hom.cofreeMap_apply] using h

variable (M) in
/-- Flat base change of cotensor induction as an isomorphism of comodules. -/
noncomputable def inducedBaseChangeIso :
    ComoduleCat.of A (A ⊗[R] C) (A ⊗[R] induced f M) ≅
      ComoduleCat.of A (A ⊗[R] C)
        (induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M)) :=
  ComoduleCat.isoOfLinearEquiv (R := A) (C := A ⊗[R] C) (inducedBaseChangeEquiv A f)
    (inducedBaseChangeHom A f).map_coact

/-- The forward map of the bundled comparison is the canonical comodule morphism. -/
@[simp]
theorem inducedBaseChangeIso_hom :
    (inducedBaseChangeIso A f M).hom = inducedBaseChangeHom A f := (rfl)

/-- The inverse of the bundled comparison acts by the inverse linear equivalence. -/
@[simp]
theorem inducedBaseChangeIso_inv_apply
    (t : induced (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) (A ⊗[R] M)) :
    dsimp% (inducedBaseChangeIso A f M).inv t = (inducedBaseChangeEquiv A f).symm t := (rfl)

end TauCeti.Comodule

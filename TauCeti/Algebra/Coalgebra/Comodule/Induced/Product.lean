/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
-- Only for the instance that the forgetful functor to modules preserves finite colimits, hence
-- epimorphisms; the proof of `preservesEpimorphisms_inducedFunctor_of_bijective` uses it.
import TauCeti.Algebra.Coalgebra.Comodule.Abelian

/-!
# Induction along a product decomposition

Let `f : C → D` be a coalgebra morphism over a commutative ring `R`, with `C` flat over `R`.
If `g : C → W` gives a bijection `(f ⊗ g) ∘ Δ : C → D ⊗ W`, induction is naturally
isomorphic on underlying modules to `V ↦ V ⊗ W`. It preserves epimorphisms and, when `W` is
finite (or projective), comodules with finite (or projective) underlying module.

## Main definitions

* `TauCeti.Comodule.inducedEquivTensorProduct`: the isomorphism `Ind_f V ≃ V ⊗ W`.

## Main results

* `TauCeti.Comodule.inducedEquivTensorProduct_inducedMap`: the isomorphism is natural.
* `TauCeti.Comodule.inducedMap_surjective_of_bijective`: induction preserves surjections.
* `TauCeti.Comodule.finite_induced_of_bijective`: induction preserves finite comodules if `W` is
  finite.
* `TauCeti.Comodule.projective_induced_of_bijective`: induction preserves comodules with projective
  underlying module if `W` is projective.
* `TauCeti.ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective`: preservation of
  epimorphisms.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3, I.5.13 and I.8.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {R C D V V' W : Type*} [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid V] [Module R V] [Comodule R D V]
variable [AddCommMonoid V'] [Module R V'] [Comodule R D V']
variable [AddCommMonoid W] [Module R W]

variable {f : C →ₗc[R] D} {g : C →ₗ[R] W}

/-- The two maps whose equalizer is `Ind_f V`, followed by `id ⊗ k`: they agree on `t` exactly when
the coaction of `V` on `(id ⊗ k) t` is `(id ⊗ ((f ⊗ k) ∘ Δ)) t`, up to the associator. -/
private theorem lTensor_equalizer_iff {X : Type*} [AddCommMonoid X] [Module R X] (k : C →ₗ[R] X)
    (t : V ⊗[R] C) :
    k.lTensor (V ⊗[R] D) ((coact (R := R) (C := D) (M := V)).rTensor C t) =
        k.lTensor (V ⊗[R] D) ((TensorProduct.assoc R V D C).symm
          (((f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul).lTensor V t)) ↔
      TensorProduct.assoc R V D X
          ((coact (R := R) (C := D) (M := V)).rTensor X (k.lTensor V t)) =
        (TensorProduct.map (f : C →ₗ[R] D) k ∘ₗ Coalgebra.comul).lTensor V t := by
  have hk : k.lTensor D ∘ₗ (f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul =
      TensorProduct.map (f : C →ₗ[R] D) k ∘ₗ Coalgebra.comul := by
    rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor]
  rw [LinearMap.lTensor_rTensor_comm, LinearMap.lTensor_tensor, ← hk,
    LinearMap.lTensor_comp_apply V (k.lTensor D)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact LinearEquiv.eq_symm_apply _

/-- If `id ⊗ ((f ⊗ g) ∘ Δ)` sends `t` to the coaction of `V` applied to `x`, up to the associator,
then `(id ⊗ g) t = x`. -/
private theorem lTensor_eq_of_lTensor_map_comp_comul {t : V ⊗[R] C} {x : V ⊗[R] W}
    (ht : (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul).lTensor V t =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) :
    g.lTensor V t = x := by
  -- The counit law for `Δ`, with `f` a coalgebra morphism.
  have hg : g = ((TensorProduct.lid R W).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := D)).rTensor W) ∘ₗ
        TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul := by
    ext c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.rTensor_map, CoalgHomClass.counit_comp, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul,
      TensorProduct.lid_tmul, one_smul]
  -- `coactComponent` does not unfold outside its file, so `coactComponent_apply` rewrites it.
  have hc : LinearMap.tensorComponent (Coalgebra.counit (R := R) (A := D)) ∘ₗ
      coact (R := R) (C := D) (M := V) = LinearMap.id :=
    LinearMap.ext fun v ↦ (coactComponent_apply _ v).symm.trans
      (LinearMap.congr_fun (coactComponent_counit (R := R) (C := D) (M := V)) v)
  rw [hg, LinearMap.lTensor_comp_apply, ht, ← LinearMap.rTensor_tensorComponent_assoc_symm,
    LinearEquiv.symm_apply_apply, ← LinearMap.rTensor_comp_apply, hc, LinearMap.rTensor_id,
    LinearMap.id_apply]

variable [Module.Flat R C]

/-- For `t` in the induced comodule, the coaction of `V` applied to `(id ⊗ g) t` is
`(id ⊗ ((f ⊗ g) ∘ Δ)) t`, up to the associator. -/
private theorem assoc_rTensor_coact_lTensor_of_mem_induced {t : V ⊗[R] C}
    (ht : t ∈ induced f V) :
    TensorProduct.assoc R V D W
        ((coact (R := R) (C := D) (M := V)).rTensor W (g.lTensor V t)) =
      (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul).lTensor V t :=
  (lTensor_equalizer_iff g t).1 (congrArg _ ((mem_induced_iff f).1 ht))

/-- If `(f ⊗ g) ∘ Δ` is bijective and `id ⊗ ((f ⊗ g) ∘ Δ)` sends `t` to the coaction of `V` on some
`x : V ⊗ W`, up to the associator, then `t` is in the induced comodule. -/
private theorem mem_induced_of_lTensor_map_comp_comul
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul))
    {t : V ⊗[R] C} {x : V ⊗[R] W}
    (ht : (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul).lTensor V t =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) :
    t ∈ induced f V := by
  -- Coassociativity for the regular comodule `C`, with `f` a coalgebra morphism.
  have hfg : TensorProduct.map (f : C →ₗ[R] D)
      (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul) ∘ₗ Coalgebra.comul =
      ((TensorProduct.assoc R D D W).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := D)).rTensor W) ∘ₗ
          TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul := by
    ext c
    have h := lTensor_map_comp_comul_rTensor_coact (M := C) (f : C →ₗ[R] D) (f : C →ₗ[R] D) g c
    rw [instSelf_coact, CoalgHomClass.map_comp_comul, LinearMap.rTensor_comp_apply,
      ← LinearMap.comp_apply (g := g.lTensor C), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.comp_apply (g := (f : C →ₗ[R] D).rTensor C), LinearMap.lTensor_comp_rTensor] at h
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h
  refine (mem_induced_iff f).2 ((TensorProduct.map_bijective Function.bijective_id hg).injective
    ((lTensor_equalizer_iff _ t).2 ?_))
  rw [ht, rTensor_coact_coassoc_apply, LinearEquiv.apply_symm_apply, ← ht,
    ← LinearMap.lTensor_comp_apply, hfg]

/-- If `C` is flat over `R` and `(f ⊗ g) ∘ Δ` is bijective, then the restriction of
`id_V ⊗ g` to `Ind_f V` is bijective. -/
private theorem bijective_lTensor_comp_subtype_induced
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul)) :
    Function.Bijective (g.lTensor V ∘ₗ SMulMemClass.subtype (induced f V)) := by
  have hb : Function.Bijective
      ((TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul).lTensor V) := by
    rw [LinearMap.lTensor_def]
    exact TensorProduct.map_bijective Function.bijective_id hg
  refine ⟨fun s t hst ↦ Subtype.ext (hb.injective ?_), fun x ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, SMulMemClass.subtype_apply,
      SMulMemClass.subtype_apply] at hst
    rw [← assoc_rTensor_coact_lTensor_of_mem_induced s.property,
      ← assoc_rTensor_coact_lTensor_of_mem_induced t.property, hst]
  · obtain ⟨t, ht⟩ := hb.surjective
      (TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x))
    refine ⟨⟨t, mem_induced_of_lTensor_map_comp_comul hg ht⟩, ?_⟩
    rw [LinearMap.comp_apply, SMulMemClass.subtype_apply]
    exact lTensor_eq_of_lTensor_map_comp_comul ht

/-- **Induction along a product decomposition.** Let `C` be flat over `R`, let `f : C → D` be a
morphism of coalgebras and let `g : C → W` be a linear map such that `(f ⊗ g) ∘ Δ : C → D ⊗ W` is
bijective. Then the restriction of `id_V ⊗ g` to `Ind_f V` is a linear equivalence
`Ind_f V ≃ V ⊗ W`. -/
noncomputable def inducedEquivTensorProduct
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul)) :
    induced f V ≃ₗ[R] V ⊗[R] W :=
  LinearEquiv.ofBijective _ (bijective_lTensor_comp_subtype_induced hg)

/-- The equivalence sends `t ∈ Ind_f V` to `(id_V ⊗ g) t`. -/
@[simp]
theorem inducedEquivTensorProduct_apply
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul))
    (t : induced f V) :
    inducedEquivTensorProduct hg t = g.lTensor V (t : V ⊗[R] C) := by
  rw [inducedEquivTensorProduct, LinearEquiv.ofBijective_apply, LinearMap.comp_apply,
    SMulMemClass.subtype_apply]

/-- The map `id ⊗ ((f ⊗ g) ∘ Δ)` sends the inverse image of `x` to the coaction of `V` applied to
`x`, up to the associator. -/
@[simp]
theorem lTensor_map_comp_comul_inducedEquivTensorProduct_symm_apply
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul))
    (x : V ⊗[R] W) :
    (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul).lTensor V
        ((inducedEquivTensorProduct hg).symm x : V ⊗[R] C) =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x) := by
  rw [← assoc_rTensor_coact_lTensor_of_mem_induced
      ((inducedEquivTensorProduct hg).symm x).property,
    ← inducedEquivTensorProduct_apply hg, LinearEquiv.apply_symm_apply]

/-- The inverse image of `x` in `V ⊗ C`: apply the coaction of `V` and the associator, and then
the inverse of `(f ⊗ g) ∘ Δ` on the second factor. -/
theorem coe_inducedEquivTensorProduct_symm_apply
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul))
    (x : V ⊗[R] W) :
    ((inducedEquivTensorProduct hg).symm x : V ⊗[R] C) =
      (LinearEquiv.ofBijective
        (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul) hg).symm.lTensor V
        (TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) := by
  have hcomp : ((LinearEquiv.ofBijective
      (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul) hg).symm :
      D ⊗[R] W →ₗ[R] C) ∘ₗ TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul = LinearMap.id :=
    LinearMap.ext fun c ↦ LinearEquiv.ofBijective_symm_apply_apply (h := hg) _ c
  rw [← lTensor_map_comp_comul_inducedEquivTensorProduct_symm_apply hg,
    ← LinearEquiv.coe_toLinearMap (LinearEquiv.lTensor _ _), LinearEquiv.coe_lTensor,
    ← LinearMap.lTensor_comp_apply, hcomp, LinearMap.lTensor_id, LinearMap.id_apply]

/-- The equivalence `Ind_f V ≃ V ⊗ W` is natural in `V`. -/
theorem inducedEquivTensorProduct_inducedMap
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul))
    (h : Hom R D V V') (t : induced f V) :
    inducedEquivTensorProduct hg (inducedMap f h t) =
      h.toLinearMap.rTensor W (inducedEquivTensorProduct hg t) := by
  rw [inducedEquivTensorProduct_apply, inducedEquivTensorProduct_apply, coe_inducedMap_apply,
    LinearMap.lTensor_rTensor_comm]

/-- If `C` is flat over `R` and `(f ⊗ g) ∘ Δ` is bijective, then induction along `f` preserves
surjective morphisms. -/
theorem inducedMap_surjective_of_bijective
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul))
    {h : Hom R D V V'} (hh : Function.Surjective h) : Function.Surjective (inducedMap f h) := by
  intro t
  obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective W (g := h.toLinearMap) hh
    (inducedEquivTensorProduct hg t)
  refine ⟨(inducedEquivTensorProduct hg).symm x, (inducedEquivTensorProduct hg).injective ?_⟩
  rw [inducedEquivTensorProduct_inducedMap, LinearEquiv.apply_symm_apply, hx]

/-- If `C` is flat over `R`, `(f ⊗ g) ∘ Δ : C → D ⊗ W` is bijective and `W` is finite, then
induction along `f` preserves finite comodules. -/
theorem finite_induced_of_bijective [Module.Finite R V] [Module.Finite R W]
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul)) :
    Module.Finite R (induced f V) :=
  Module.Finite.equiv (inducedEquivTensorProduct (V := V) hg).symm

/-- If `C` is flat over `R`, `(f ⊗ g) ∘ Δ : C → D ⊗ W` is bijective and `W` is projective, then
induction along `f` preserves comodules with projective underlying module. -/
theorem projective_induced_of_bijective [Module.Projective R V] [Module.Projective R W]
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul)) :
    Module.Projective R (induced f V) :=
  Module.Projective.of_equiv (inducedEquivTensorProduct (V := V) hg).symm

end Comodule

universe u v w y

/-- If `C` is flat over `R` and `(f ⊗ g) ∘ Δ` is bijective, then induction along `f` preserves
epimorphisms. -/
theorem ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective {R : Type u} [CommRing R]
    {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
    {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    {W : Type*} [AddCommMonoid W] [Module R W] {f : C →ₗc[R] D} {g : C →ₗ[R] W}
    (hg : Function.Bijective (TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul)) :
    (inducedFunctor.{u, v, w, y} f).PreservesEpimorphisms where
  preserves {X Y} h _ := by
    -- The forgetful functor to modules does not change the underlying function of `h`.
    have hfun : ⇑((forget₂ (ComoduleCat.{u, w, y} R D) (ModuleCat.{y} R)).map h) = ⇑h := rfl
    have hh : Function.Surjective h := by
      rw [← hfun]
      exact (ModuleCat.epi_iff_surjective _).1 inferInstance
    rw [inducedFunctor_map]
    exact ConcreteCategory.epi_of_surjective _ (Comodule.inducedMap_surjective_of_bijective hg hh)

end TauCeti

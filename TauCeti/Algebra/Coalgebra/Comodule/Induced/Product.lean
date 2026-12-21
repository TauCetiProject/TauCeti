/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic

/-!
# Induction along a product decomposition

Let `f : C → D` be a coalgebra morphism over a commutative ring `R`, with `C` flat over `R`.
If `g : C → W` gives a bijection `(f ⊗ g) ∘ Δ : C → D ⊗ W`, induction is naturally
isomorphic on underlying modules to `V ↦ V ⊗ W`. It preserves epimorphisms and, when `W` is
finite, finite comodules. In the universes where induction is right adjoint to restriction,
it also preserves limits, giving exactness.

## Main definitions

* `CoalgHom.mapComul`: the map `(f ⊗ g) ∘ Δ`.
* `TauCeti.Comodule.inducedEquivOfBijective`: the isomorphism `Ind_f V ≃ V ⊗ W`.

## Main results

* `TauCeti.Comodule.inducedEquivOfBijective_inducedMap`: the isomorphism is natural.
* `TauCeti.Comodule.inducedMap_surjective_of_bijective`: induction preserves surjections.
* `TauCeti.Comodule.finite_induced_of_bijective`: induction preserves finite comodules if `W` is
  finite.
* `TauCeti.ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective`: preservation of
  epimorphisms.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3, I.5.13 and I.8.
-/

public section

open scoped TensorProduct

namespace CoalgHom

section

variable {R C D W : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
variable [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
variable [AddCommMonoid W] [Module R W]

/-- The map `(f ⊗ g) ∘ Δ : C → D ⊗ W`, `c ↦ ∑ f c₁ ⊗ g c₂`, for a morphism of coalgebras
`f : C → D` and a linear map `g : C → W`. -/
noncomputable def mapComul (f : C →ₗc[R] D) (g : C →ₗ[R] W) : C →ₗ[R] D ⊗[R] W :=
  TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul

/-- The linear map defining the product coordinates. -/
theorem mapComul_def (f : C →ₗc[R] D) (g : C →ₗ[R] W) :
    mapComul f g = TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul := (rfl)

/-- The value of `(f ⊗ g) ∘ Δ`. -/
theorem mapComul_apply (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    mapComul f g c = TensorProduct.map (f : C →ₗ[R] D) g (Coalgebra.comul (R := R) c) :=
  (rfl)

/-- The map `(f ⊗ g) ∘ Δ` commutes with the two coaction maps. When `D` is a
coalgebra, this makes it a morphism of left `D`-comodules. -/
theorem lTensor_mapComul {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    (mapComul f g).lTensor D ((f : C →ₗ[R] D).rTensor C (Coalgebra.comul c)) =
      TensorProduct.assoc R D D W
        ((Coalgebra.comul (R := R) (A := D)).rTensor W (mapComul f g c)) := by
  have h := TauCeti.Comodule.lTensor_map_comp_comul_rTensor_coact
    (C := C) (f : C →ₗ[R] D) (f : C →ₗ[R] D) g c
  rw [TauCeti.Comodule.instSelf_coact, CoalgHomClass.map_comp_comul,
    LinearMap.rTensor_comp_apply, ← LinearMap.comp_apply (g := g.lTensor C),
    LinearMap.rTensor_comp_lTensor] at h
  exact h

end

section

variable {R C D W : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
variable [AddCommMonoid W] [Module R W]

/-- The counit of `D` recovers `g` from `(f ⊗ g) ∘ Δ`. -/
@[simp]
theorem lid_rTensor_counit_mapComul (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    TensorProduct.lid R W ((Coalgebra.counit (R := R) (A := D)).rTensor W (mapComul f g c)) =
      g c := by
  rw [mapComul_apply, LinearMap.rTensor_map, CoalgHomClass.counit_comp,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

end

end CoalgHom

open CategoryTheory

namespace TauCeti

namespace Comodule

variable {R C D V V' W : Type*} [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid V] [Module R V] [Comodule R D V]
variable [AddCommMonoid V'] [Module R V'] [Comodule R D V']
variable [AddCommMonoid W] [Module R W]

open CoalgHom

variable {f : C →ₗc[R] D} {g : C →ₗ[R] W}

private theorem bijective_lTensor_mapComul (hg : Function.Bijective (mapComul f g))
    (X : Type*) [AddCommMonoid X] [Module R X] :
    Function.Bijective ((mapComul f g).lTensor X) := by
  exact TensorProduct.map_bijective
    (Function.bijective_id : Function.Bijective (LinearMap.id : X →ₗ[R] X)) hg

variable [Module.Flat R C]

/-- On the induced comodule, `id ⊗ (f ⊗ g) ∘ Δ` is the coaction applied to `id ⊗ g`. -/
private theorem lTensor_mapComul_of_mem {t : V ⊗[R] C} (ht : t ∈ induced f V) :
    (mapComul f g).lTensor V t = TensorProduct.assoc R V D W
      ((coact (R := R) (C := D) (M := V)).rTensor W (g.lTensor V t)) := by
  have h := congrArg (g.lTensor (V ⊗[R] D)) ((mem_induced_iff f).mp ht)
  rw [LinearMap.lTensor_rTensor_comm, LinearMap.lTensor_tensor] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at h
  rw [← LinearMap.lTensor_comp_apply] at h
  rw [h, LinearEquiv.apply_symm_apply]
  refine congrArg (fun e : C →ₗ[R] D ⊗[R] W ↦ e.lTensor V t) ?_
  rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor, mapComul_def]

private theorem mem_induced_of_lTensor_mapComul (hg : Function.Bijective (mapComul f g))
    {t : V ⊗[R] C} {x : V ⊗[R] W}
    (ht : (mapComul f g).lTensor V t =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) :
    t ∈ induced f V := by
  rw [mem_induced_iff]
  apply (bijective_lTensor_mapComul hg (V ⊗[R] D)).injective
  rw [LinearMap.lTensor_rTensor_comm, LinearMap.lTensor_tensor]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.lTensor_comp_apply, ht, TensorProduct.rTensor_coact_assoc, ← ht,
    ← LinearMap.lTensor_comp_apply]
  refine congrArg (fun e : C →ₗ[R] D ⊗[R] (D ⊗[R] W) ↦
    (TensorProduct.assoc R V D (D ⊗[R] W)).symm (e.lTensor V t)) ?_
  exact LinearMap.ext fun c ↦ (lTensor_mapComul f g c).symm

omit [Module.Flat R C] in
private theorem lTensor_eq_of_lTensor_mapComul {t : V ⊗[R] C} {x : V ⊗[R] W}
    (ht : (mapComul f g).lTensor V t =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) :
    g.lTensor V t = x := by
  have hg : g = ((TensorProduct.lid R W).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := D)).rTensor W) ∘ₗ mapComul f g :=
    LinearMap.ext fun c ↦ (lid_rTensor_counit_mapComul f g c).symm
  rw [hg, LinearMap.lTensor_comp_apply, ht]
  have hc : LinearMap.tensorComponent (Coalgebra.counit (R := R) (A := D)) ∘ₗ
      coact (R := R) (C := D) (M := V) = LinearMap.id := by
    ext v
    rw [LinearMap.comp_apply, ← coactComponent_apply, coactComponent_counit]
  have hh := congrArg (fun e : V →ₗ[R] V ↦ e.rTensor W x) hc
  simp only [LinearMap.rTensor_id, LinearMap.id_apply] at hh
  rw [← LinearMap.rTensor_tensorComponent_assoc_symm, LinearEquiv.symm_apply_apply,
    ← LinearMap.rTensor_comp_apply]
  exact hh

/-- **Induction along a product decomposition.** Let `f : C → D` be a morphism of coalgebras and
let `g : C → W` be a linear map such that `(f ⊗ g) ∘ Δ : C → D ⊗ W` is bijective. Then
`v ⊗ c ↦ v ⊗ g c` is an isomorphism `Ind_f V ≃ V ⊗ W`. -/
noncomputable def inducedEquivOfBijective (hg : Function.Bijective (mapComul f g)) :
    induced f V ≃ₗ[R] V ⊗[R] W :=
  LinearEquiv.ofBijective (g.lTensor V ∘ₗ SMulMemClass.subtype (induced f V)) <| by
    have hinj : Function.Injective ((mapComul f g).lTensor V) :=
      (bijective_lTensor_mapComul hg V).injective
    refine ⟨fun s t hst ↦ Subtype.ext (hinj ?_), fun x ↦ ?_⟩
    · have he : g.lTensor V (s : V ⊗[R] C) = g.lTensor V (t : V ⊗[R] C) := by
        simp only [LinearMap.comp_apply, SMulMemClass.subtype_apply] at hst
        exact hst
      rw [lTensor_mapComul_of_mem s.property, lTensor_mapComul_of_mem t.property, he]
    · obtain ⟨t, ht⟩ := (bijective_lTensor_mapComul hg V).surjective
        (TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x))
      refine ⟨⟨t, mem_induced_of_lTensor_mapComul hg ht⟩, ?_⟩
      exact lTensor_eq_of_lTensor_mapComul ht

/-- The equivalence is `v ⊗ c ↦ v ⊗ g c`. -/
@[simp]
theorem inducedEquivOfBijective_apply (hg : Function.Bijective (mapComul f g)) (t : induced f V) :
    inducedEquivOfBijective hg t = g.lTensor V (t : V ⊗[R] C) :=
  (rfl)

/-- The inverse is characterized by its image under the product coordinates. -/
@[simp]
theorem lTensor_mapComul_inducedEquivOfBijective_symm_apply
    (hg : Function.Bijective (mapComul f g)) (x : V ⊗[R] W) :
    (mapComul f g).lTensor V ((inducedEquivOfBijective hg).symm x : V ⊗[R] C) =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x) := by
  rw [lTensor_mapComul_of_mem ((inducedEquivOfBijective hg).symm x).property,
    ← inducedEquivOfBijective_apply hg, LinearEquiv.apply_symm_apply]

/-- The equivalence `Ind_f V ≃ V ⊗ W` is natural in `V`. -/
theorem inducedEquivOfBijective_inducedMap (hg : Function.Bijective (mapComul f g))
    (h : Hom R D V V') (t : induced f V) :
    inducedEquivOfBijective hg (inducedMap f h t) =
      h.toLinearMap.rTensor W (inducedEquivOfBijective hg t) := by
  rw [inducedEquivOfBijective_apply, inducedEquivOfBijective_apply, coe_inducedMap_apply,
    LinearMap.lTensor_rTensor_comm]

/-- If `(f ⊗ g) ∘ Δ` is bijective, then induction along `f` preserves surjective morphisms. -/
theorem inducedMap_surjective_of_bijective (hg : Function.Bijective (mapComul f g))
    {h : Hom R D V V'} (hh : Function.Surjective h) : Function.Surjective (inducedMap f h) := by
  intro t
  obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective W (g := h.toLinearMap) hh
    (inducedEquivOfBijective hg t)
  refine ⟨(inducedEquivOfBijective hg).symm x, (inducedEquivOfBijective hg).injective ?_⟩
  rw [inducedEquivOfBijective_inducedMap, LinearEquiv.apply_symm_apply, hx]

/-- If `(f ⊗ g) ∘ Δ : C → D ⊗ W` is bijective and `W` is finite, then induction along `f`
preserves finite comodules. -/
theorem finite_induced_of_bijective [Module.Finite R V] [Module.Finite R W]
    (hg : Function.Bijective (mapComul f g)) : Module.Finite R (induced f V) :=
  Module.Finite.equiv (inducedEquivOfBijective (V := V) hg).symm

end Comodule

universe u v w y

/-- If `(f ⊗ g) ∘ Δ` is bijective, then induction along `f` preserves epimorphisms. -/
theorem ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective {R : Type u} [CommRing R]
    {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
    {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    {W : Type*} [AddCommMonoid W] [Module R W] {f : C →ₗc[R] D} {g : C →ₗ[R] W}
    (hg : Function.Bijective (CoalgHom.mapComul f g)) :
    (inducedFunctor.{u, v, w, y} f).PreservesEpimorphisms where
  preserves {X Y} h _ := by
    have hh : Function.Surjective h :=
      (ModuleCat.epi_iff_surjective _).1 ((forget₂ _ (ModuleCat.{y} R)).map_epi h)
    exact ConcreteCategory.epi_of_surjective _ (Comodule.inducedMap_surjective_of_bijective hg hh)

end TauCeti

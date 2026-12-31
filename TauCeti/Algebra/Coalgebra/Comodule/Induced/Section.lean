/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Hom
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Colinear sections of evaluation on induced comodules

Let `f : C → D` be a morphism of coalgebras over a commutative ring `R`, with `C` flat. For a right
`D`-comodule `M`, evaluation is a `D`-colinear map `Ind_f M → M` from the induced comodule
(`TauCeti.Comodule.inducedEval`). This file gives a condition under which evaluation has a
`D`-colinear section: there is a linear map `j : D → C` that commutes with the left and the right
coaction of `D` and with the counits.

## Main declarations

* `TauCeti.Comodule.inducedSection`: the section `M → Ind_f M` of evaluation that `j` defines.
* `TauCeti.Comodule.inducedMap_inducedSection`: the section is natural in `M`.
* `TauCeti.Comodule.lTensor_coact_mem_induced`: a `j` that is only left colinear still gives a
  linear map `M → Ind_f M`.
* `TauCeti.Comodule.Hom.rTensor_comp_comul_comp_antipode`: for a morphism of Hopf
  algebras `C → D` with `D` commutative, conjugation with the antipodes makes a right colinear map
  `D → C` left colinear.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, AMS (2003), Part I, 3.3–3.4.
-/

public section

open TensorProduct TauCeti

universe u v w x

namespace TauCeti.Comodule

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {f : C →ₗc[R] D} {j : D →ₗ[R] C} {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R D M]

attribute [local instance] cofree

section Section

variable (hl : (f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul ∘ₗ j =
    j.lTensor D ∘ₗ Coalgebra.comul)
  (hr : (f : C →ₗ[R] D).lTensor C ∘ₗ Coalgebra.comul ∘ₗ j = j.rTensor D ∘ₗ Coalgebra.comul)
  (hc : Coalgebra.counit ∘ₗ j = Coalgebra.counit (R := R) (A := D))

include hl in
/-- If a linear map `j : D → C` commutes with the left coactions of `D`, then `∑ m₀ ⊗ j m₁` lies in
the induced comodule. This needs neither the right coaction nor the counit. -/
theorem lTensor_coact_mem_induced [Module.Flat R C] (m : M) :
    j.lTensor M (coact (R := R) (C := D) m) ∈ induced f M := by
  rw [mem_induced_iff]
  -- Coassociativity of `M`, with `j` applied to the last factor.
  have h := lTensor_map_comp_comul_rTensor_coact (.id : M →ₗ[R] M) (.id : D →ₗ[R] D) j m
  simp only [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.rTensor_id_apply,
    ← LinearMap.lTensor_def] at h
  rw [← hl, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_apply] at h
  exact (LinearEquiv.eq_symm_apply _).2 h.symm

include hr in
private theorem rTensor_lTensor_comp_coact (m : M) :
    (j.lTensor M ∘ₗ coact (R := R) (C := D)).rTensor D (coact (R := R) (C := D) m) =
      (f : C →ₗ[R] D).lTensor (M ⊗[R] C)
        ((TensorProduct.assoc R M C C).symm
          (Coalgebra.comul.lTensor M (j.lTensor M (coact (R := R) (C := D) m)))) := by
  -- Coassociativity of `M`, with `j` applied to the middle factor.
  have h := lTensor_map_comp_comul_rTensor_coact (.id : M →ₗ[R] M) j (.id : D →ₗ[R] D) m
  simp only [LinearMap.rTensor_id_apply, LinearMap.lTensor_id_apply, ← LinearMap.lTensor_def,
    ← LinearMap.rTensor_def] at h
  rw [← hr] at h
  simp only [LinearMap.lTensor_comp_apply] at h
  simp only [LinearMap.lTensor_tensor, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  exact (LinearEquiv.eq_symm_apply _).2 h.symm

/-- Auxiliary. The map `m ↦ ∑ m₀ ⊗ j m₁` into the corestricted cofree comodule. -/
private noncomputable def lTensorCoactHom :
    letI := Corestrict (M := M ⊗[R] C) f
    Hom R D M (M ⊗[R] C) :=
  letI := Corestrict (M := M ⊗[R] C) f
  { toLinearMap := j.lTensor M ∘ₗ coact (R := R) (C := D)
    map_coact := LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, corestrict_coact_apply, cofree_coact]
      exact rTensor_lTensor_comp_coact hr m }

variable [Module.Flat R C]

/-- Auxiliary. The inclusion of `Ind_f M` into `M ⊗ C`, corestricted along `f`, is injective. -/
private theorem injective_corestrictHom_subtype_induced :
    letI := Corestrict (M := induced f M) f
    letI := Corestrict (M := M ⊗[R] C) f
    Function.Injective (corestrictHom f (Subcomodule.subtype (induced f M))) := by
  let _ := Corestrict (M := induced f M) f
  let _ := Corestrict (M := M ⊗[R] C) f
  intro a b h
  simp only [corestrictHom_apply] at h
  exact Subcomodule.subtype_injective (induced f M) h

omit [Module.Flat R C] in
/-- Auxiliary. The formula for `lTensorCoactHom`. -/
private theorem lTensorCoactHom_apply (m : M) :
    letI := Corestrict (M := M ⊗[R] C) f
    lTensorCoactHom hr m = j.lTensor M (coact (R := R) (C := D) m) :=
  -- `lTensorCoactHom` is built from this linear map.
  rfl

include hl in
/-- Auxiliary. The map `m ↦ ∑ m₀ ⊗ j m₁` takes its values in the image of that inclusion. -/
private theorem lTensorCoactHom_mem_range (m : M) :
    letI := Corestrict (M := induced f M) f
    letI := Corestrict (M := M ⊗[R] C) f
    lTensorCoactHom hr m ∈ LinearMap.range
      (corestrictHom f (Subcomodule.subtype (induced f M))).toLinearMap :=
  letI := Corestrict (M := induced f M) f
  letI := Corestrict (M := M ⊗[R] C) f
  ⟨⟨_, lTensor_coact_mem_induced hl m⟩,
    ((corestrictHom_apply ..).trans (Subcomodule.subtype_apply ..)).trans
      (lTensorCoactHom_apply hr m).symm⟩

/-- **The section of evaluation.** Let `j : D → C` be a linear map that commutes with the left and
the right coaction of `D` and with the counits. Then `m ↦ ∑ m₀ ⊗ j m₁` is a morphism of
`D`-comodules from `M` to the induced comodule `Ind_f M`. -/
noncomputable def inducedSection :
    letI := Corestrict (M := induced f M) f
    Hom R D M (induced f M) :=
  letI := Corestrict (M := induced f M) f
  letI := Corestrict (M := M ⊗[R] C) f
  -- `D` is flat, because it is a retract of `C`.
  haveI : Module.Flat R D :=
    .of_retract j f (CoalgHom.comp_eq_id_of_rTensor_comp_comul_comp_eq hl hc)
  (lTensorCoactHom hr).codRestrictOfInjective (corestrictHom f (Subcomodule.subtype (induced f M)))
    injective_corestrictHom_subtype_induced (lTensorCoactHom_mem_range hl hr)

@[simp]
theorem coe_inducedSection_apply (m : M) :
    letI := Corestrict (M := induced f M) f
    (inducedSection hl hr hc m : M ⊗[R] C) = j.lTensor M (coact (R := R) (C := D) m) := by
  let _ := Corestrict (M := induced f M) f
  let _ := Corestrict (M := M ⊗[R] C) f
  have : Module.Flat R D :=
    .of_retract j f (CoalgHom.comp_eq_id_of_rTensor_comp_comul_comp_eq hl hc)
  rw [inducedSection, ← Subcomodule.subtype_apply, ← corestrictHom_apply f,
    Hom.codRestrictOfInjective_comp_apply, lTensorCoactHom_apply]

/-- **Naturality of the section in the coefficient comodule.** For a morphism of `D`-comodules
`h : M → M'`, the section of `M` followed by `Ind_f h` is `h` followed by the section of `M'`. -/
theorem inducedMap_inducedSection {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']
    (h : Hom R D M M') (m : M) :
    letI := Corestrict (M := induced f M) f
    letI := Corestrict (M := induced f M') f
    inducedMap f h (inducedSection hl hr hc m) = inducedSection hl hr hc (h m) :=
  Subtype.ext <| by
    rw [coe_inducedMap_apply, coe_inducedSection_apply, coe_inducedSection_apply,
      ← Hom.map_coact_apply, ← LinearMap.rTensor_def]
    exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor ..).trans
      (LinearMap.lTensor_comp_rTensor ..).symm) _

/-- Evaluation of the section is the identity. -/
-- The priority is high, because `inducedEval_apply` also rewrites the left side.
@[simp high]
theorem inducedEval_inducedSection (m : M) :
    letI := Corestrict (M := induced f M) f
    inducedEval f (inducedSection hl hr hc m) = m := by
  rw [inducedEval_apply, coe_inducedSection_apply, cofreeCounit_def, LinearMap.comp_apply,
    ← LinearMap.lTensor_comp_apply, hc]
  exact rid_lTensor_counit_coact m

/-- The section followed by evaluation is the identity morphism of `D`-comodules. -/
@[simp]
theorem inducedEval_comp_inducedSection :
    letI := Corestrict (M := induced f M) f
    (inducedEval f).comp (inducedSection hl hr hc) = Hom.id R D M :=
  letI := Corestrict (M := induced f M) f
  Hom.ext fun m ↦ (Hom.comp_apply ..).trans (inducedEval_inducedSection hl hr hc m)

end Section

/-- **Conjugation with the antipodes exchanges right and left colinearity.** Let `f : H → K` be a
morphism of Hopf algebras with `K` commutative. If `γ : K → H` commutes with the right coactions of
`K`, then `S ∘ γ ∘ S` commutes with the left coactions of `K`. -/
theorem Hom.rTensor_comp_comul_comp_antipode {R H K : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [CommSemiring K] [HopfAlgebra R K] {f : H →ₐc[R] K}
    (γ : letI : Comodule R K H := Corestrict f.toCoalgHom; Hom R K K H) :
    letI : Comodule R K H := Corestrict f.toCoalgHom
    (f.toCoalgHom : H →ₗ[R] K).rTensor H ∘ₗ Coalgebra.comul ∘ₗ
        (HopfAlgebra.antipode R ∘ₗ γ.toLinearMap ∘ₗ HopfAlgebra.antipode R) =
      (HopfAlgebra.antipode R ∘ₗ γ.toLinearMap ∘ₗ HopfAlgebra.antipode R).lTensor K ∘ₗ
        Coalgebra.comul := by
  let _ : Comodule R K H := Corestrict f.toCoalgHom
  have hf : (f.toCoalgHom : H →ₗ[R] K) ∘ₗ HopfAlgebra.antipode R =
      HopfAlgebra.antipode R ∘ₗ (f.toCoalgHom : H →ₗ[R] K) := LinearMap.ext fun _ ↦ by simp
  have hS : HopfAlgebra.antipode R ∘ₗ HopfAlgebra.antipode R = (.id : K →ₗ[R] K) :=
    LinearMap.ext fun _ ↦ by simp
  ext x
  have hx := γ.map_coact_apply (HopfAlgebra.antipode R x)
  rw [corestrict_coact_apply, instSelf_coact, instSelf_coact,
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply] at hx
  -- The antipode exchanges the left and the right coaction of `K`.
  have hx' := congr(TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
    (TensorProduct.comm R H K $hx))
  simp only [← TensorProduct.map_comm, TensorProduct.comm_comm, TensorProduct.map_map,
    LinearMap.id_comp, hS, CoalgHom.toLinearMap_eq_ofClass] at hx'
  simp only [LinearMap.comp_apply, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
    LinearMap.rTensor_def, LinearMap.lTensor_def, TensorProduct.map_map, hf, LinearMap.id_comp,
    Hom.coe_toLinearMap]
  exact hx'.symm

end TauCeti.Comodule

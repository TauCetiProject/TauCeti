/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.IdempotentKernel
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Cover
import TauCeti.Algebra.Coalgebra.Hom.Section

/-!
# Retracts of corestricted comodules

Let `f : C → D` be a morphism of coalgebras over a commutative ring `R`, with `C` flat. For a right
`D`-comodule `M`, evaluation is a `D`-colinear map `Ind_f M → M` from the induced comodule
(`TauCeti.Comodule.inducedEval`). This file gives a condition under which evaluation has a
`D`-colinear section: there is a linear map `j : D → C` that commutes with the left and the right
coaction of `D` and with the counits. Then every finite `D`-comodule is a retract of the
corestriction of a finite `C`-comodule, if `C` is projective over `R`.

The condition holds if `C` and `D` are the functions on affine group schemes `G` and `H`, and `H` is
an open and closed subgroup of `G`: then `j` is extension by zero, `AlgHom.extendByZero`. So every
finite representation of `H` is a direct summand of the restriction of a finite representation of
`G`. There is no condition on the index of `H` or on the characteristic. An example is the subgroup
`H` of a semidirect product `H ⋊ Q` with a finite group `Q`.

For a surjective `f` over a field, without the condition, every finite `D`-comodule is only a
subquotient of a corestricted one (`CoalgHom.exists_mono_epi_of_surjective`).

## Main declarations

* `TauCeti.Comodule.inducedSection`: the section `M → Ind_f M` of evaluation that `j` defines.
* `TauCeti.Comodule.inducedMap_inducedSection`: the section is natural in `M`.
* `CoalgHom.exists_retract_corestrict`: finite comodules are retracts of corestricted ones, given
  `j`.
* `BialgHom.exists_retract_corestrict_of_ker_eq_span`: the case of an open and closed subgroup.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, AMS (2003), Part I, 3.3–3.4.
-/

public section

open CategoryTheory TensorProduct TauCeti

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
private theorem lTensor_coact_mem_induced [Module.Flat R C] (m : M) :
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

end TauCeti.Comodule

namespace CoalgHom

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]

attribute [local instance] Comodule.cofree in
/-- Let `f : C → D` be a morphism of coalgebras with `C` projective over `R`. If there is a linear
map `j : D → C` that commutes with the left and the right coaction of `D` and with the counits, then
every finite `D`-comodule is a retract of the corestriction along `f` of a finite `C`-comodule. -/
theorem exists_retract_corestrict [Module.Projective R C] (f : C →ₗc[R] D) (j : D →ₗ[R] C)
    (hl : (f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul ∘ₗ j = j.lTensor D ∘ₗ Coalgebra.comul)
    (hr : (f : C →ₗ[R] D).lTensor C ∘ₗ Coalgebra.comul ∘ₗ j = j.rTensor D ∘ₗ Coalgebra.comul)
    (hc : Coalgebra.counit ∘ₗ j = Coalgebra.counit (R := R) (A := D))
    (M : FGComoduleCat.{u, w, max u x} R D) :
    ∃ Y : FGComoduleCat.{u, v, max u x} R C,
      Nonempty (Retract M ((FGComoduleCat.corestrict f).obj Y)) := by
  let I := Comodule.induced f M
  let _ : Comodule R D I := Comodule.Corestrict f
  let s : Comodule.Hom R D M I := Comodule.inducedSection hl hr hc
  -- A finite comodule that covers the image of the section in the induced comodule.
  obtain ⟨Y, k, hk, hsk⟩ := Comodule.exists_fgComoduleCat_injective_hom.{u, v, _, x} (C := C)
    (LinearMap.range s.toLinearMap) (Submodule.fg_range s.toLinearMap)
  let _ : Comodule R D Y := Comodule.Corestrict (M := Y) f
  have : Module.Flat R D := .of_retract j f (comp_eq_id_of_rTensor_comp_comul_comp_eq hl hc)
  -- The section factors through `Y`.
  have hs (m : M) : s m ∈ LinearMap.range (Comodule.corestrictHom (M := Y) f k).toLinearMap := by
    obtain ⟨y, hy⟩ := hsk (LinearMap.mem_range_self s.toLinearMap m)
    exact ⟨y, by rw [Comodule.corestrictHom_toLinearMap, hy, Comodule.Hom.coe_toLinearMap]⟩
  have hk' : Function.Injective (Comodule.corestrictHom (M := Y) f k) := fun a b h ↦ by
    simp only [Comodule.corestrictHom_apply] at h
    exact hk h
  let i : Comodule.Hom R D M Y :=
    s.codRestrictOfInjective (Comodule.corestrictHom (M := Y) f k) hk' hs
  let p : Comodule.Hom R D Y M :=
    (Comodule.inducedEval f).comp (Comodule.corestrictHom (M := Y) f k)
  have hpi (m : M) : p (i m) = m := by
    have hi : Comodule.corestrictHom (M := Y) f k (i m) = s m :=
      s.codRestrictOfInjective_comp_apply (Comodule.corestrictHom (M := Y) f k) hk' hs m
    rw [Comodule.Hom.comp_apply, hi]
    exact Comodule.inducedEval_inducedSection hl hr hc m
  refine ⟨Y, ⟨⟨ObjectProperty.homMk i, ObjectProperty.homMk p, ?_⟩⟩⟩
  refine ObjectProperty.hom_ext _ (ComoduleCat.hom_ext _ _ fun m ↦ ?_)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    ComoduleCat.comp_apply, ComoduleCat.id_apply]
  -- `ObjectProperty.homMk_hom` does not rewrite here: `i` and `p` are typed as `Comodule.Hom`s,
  -- which are morphisms of `ComoduleCat` only after unfolding its category structure.
  exact hpi m

end CoalgHom

namespace BialgHom

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
  [CommRing C] [Bialgebra R C] [CommRing D] [HopfAlgebra R D]

/-- **Representations of an open and closed subgroup.** Let `f : C → D` be a surjective morphism of
commutative bialgebras whose kernel is generated by `1 - e` for an idempotent `e`, where `D` is a
Hopf algebra and `C` is projective over `R`. Then every finite `D`-comodule is a retract of the
corestriction along `f` of a finite `C`-comodule. For affine group schemes, `H = Spec D` is an open
and closed subgroup of `G = Spec C`, and every finite representation of `H` is a direct summand of
the restriction of a finite representation of `G`. -/
theorem exists_retract_corestrict_of_ker_eq_span [Module.Projective R C] (f : C →ₐc[R] D)
    (hf : Function.Surjective f) {e : C} (he : IsIdempotentElem e)
    (hker : RingHom.ker (f : C →+* D) = Ideal.span {1 - e})
    (M : FGComoduleCat.{u, w, max u x} R D) :
    ∃ Y : FGComoduleCat.{u, v, max u x} R C,
      Nonempty (Retract M ((FGComoduleCat.corestrict f.toCoalgHom).obj Y)) :=
  f.toCoalgHom.exists_retract_corestrict (AlgHom.extendByZero (R := R) f hf he hker)
    (rTensor_comp_comul_comp_extendByZero f hf he hker)
    (lTensor_comp_comul_comp_extendByZero f hf he hker) (counit_comp_extendByZero f hf he hker) M

end BialgHom

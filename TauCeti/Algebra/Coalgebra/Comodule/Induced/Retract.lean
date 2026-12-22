/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.IdempotentKernel
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# Retracts of corestricted comodules

Let `f : C → D` be a morphism of coalgebras over a commutative ring `R`, with `C` flat. For a right
`D`-comodule `M`, evaluation is a `D`-colinear map `Ind_f M → M` from the induced comodule
(`TauCeti.Comodule.inducedEval`). This file gives a condition under which evaluation has a
`D`-colinear section: there is a linear map `j : D → C` that commutes with the left and the right
coaction of `D` and with the counits. Then every finite `D`-comodule is a retract of the
corestriction of a finite `C`-comodule, if `C` is projective over `R`.

The condition holds if `C` and `D` are the functions on affine group schemes `G` and `H`, and `H` is
an open and closed subgroup of `G`: then `j` is extension by zero, `BialgHom.extendByZero`. So every
finite representation of `H` is a direct summand of the restriction of a finite representation of
`G`. There is no condition on the index of `H` or on the characteristic. An example is the subgroup
`H` of a semidirect product `H ⋊ Q` with a finite group `Q`.

For a surjective `f` over a field, without the condition, every finite `D`-comodule is only a
subquotient of a corestricted one (`CoalgHom.exists_mono_epi_of_surjective`).

## Main declarations

* `TauCeti.Comodule.inducedSection`: the section `M → Ind_f M` of evaluation that `j` defines.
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

/-- Auxiliary. Let `N` be a `C`-subcomodule of `K`. A linear map `M → N` is `D`-colinear if its
composite with the inclusion into `K` is `D`-colinear. -/
private theorem rTensor_coact_of_subtype [Module.Flat R C] [Module.Flat R D] {K : Type*}
    [AddCommMonoid K] [Module R K] [Comodule R C K] (N : Subcomodule R C K) (g : M →ₗ[R] N) (m : M)
    (h : (SMulMemClass.subtype N ∘ₗ g).rTensor D (coact (R := R) (C := D) m) =
      (f : C →ₗ[R] D).lTensor K (coact (R := R) (C := C) (g m : K))) :
    g.rTensor D (coact (R := R) (C := D) m) =
      (f : C →ₗ[R] D).lTensor N (coact (R := R) (C := C) (g m)) := by
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := D)
    (SMulMemClass.subtype N) Subtype.val_injective
  rw [← LinearMap.comp_apply (LinearMap.rTensor D _) (LinearMap.rTensor D _),
    ← LinearMap.rTensor_comp, h, ← Subcomodule.subtype_rTensor_coact,
    ← LinearMap.comp_apply (LinearMap.lTensor K _), LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]

attribute [local instance] cofree

section Section

variable (hl : (f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul ∘ₗ j =
    j.lTensor D ∘ₗ Coalgebra.comul)
  (hr : (f : C →ₗ[R] D).lTensor C ∘ₗ Coalgebra.comul ∘ₗ j = j.rTensor D ∘ₗ Coalgebra.comul)
  (hc : Coalgebra.counit ∘ₗ j = Coalgebra.counit (R := R) (A := D))
include hl

private theorem lTensor_coact_mem_induced [Module.Flat R C] (m : M) :
    j.lTensor M (coact (R := R) (C := D) m) ∈ induced f M := by
  rw [mem_induced_iff, ← LinearMap.comp_apply (LinearMap.lTensor M _) (j.lTensor M),
    ← LinearMap.lTensor_comp, LinearMap.comp_assoc, hl, LinearMap.lTensor_comp,
    LinearMap.comp_apply, LinearMap.lTensor_def M (j.lTensor D), LinearMap.lTensor_def D j,
    ← TensorProduct.map_map_assoc_symm, coassoc_symm_apply, TensorProduct.map_id,
    ← LinearMap.lTensor_def, ← LinearMap.comp_apply (j.lTensor (M ⊗[R] D)),
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]

include hc in
/-- A left colinear map `j : D → C` that commutes with the counits is a section of `f`. -/
private theorem comp_eq_id_of_counit : (f : C →ₗ[R] D) ∘ₗ j = LinearMap.id := by
  ext d
  have h := congrArg (fun t ↦ TensorProduct.rid R D ((Coalgebra.counit (R := R)).lTensor D t))
    (LinearMap.congr_fun hl d)
  simp only [LinearMap.comp_apply] at h
  rw [← LinearMap.comp_apply (LinearMap.lTensor D _) (LinearMap.rTensor C _),
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
    Coalgebra.lTensor_counit_comul, ← LinearMap.comp_apply (LinearMap.lTensor D _),
    ← LinearMap.lTensor_comp, hc, Coalgebra.lTensor_counit_comul] at h
  simpa using h

variable [Module.Flat R C]

include hr hc in
private theorem inducedSection_map_coact (s : M →ₗ[R] induced f M)
    (hs : ∀ m, (s m : M ⊗[R] C) = j.lTensor M (coact (R := R) (C := D) m)) (m : M) :
    s.rTensor D (coact (R := R) (C := D) m) =
      (f : C →ₗ[R] D).lTensor _ (coact (R := R) (C := C) (s m)) := by
  -- `D` is flat, because it is a retract of `C`.
  have : Module.Flat R D := .of_retract j f (comp_eq_id_of_counit hl hc)
  have hs' : SMulMemClass.subtype (induced f M) ∘ₗ s =
      j.lTensor M ∘ₗ coact (R := R) (C := D) (M := M) := LinearMap.ext hs
  apply rTensor_coact_of_subtype
  rw [hs', LinearMap.rTensor_comp, LinearMap.comp_apply, ← coassoc_symm_apply, hs, cofree_coact]
  -- Move both associators to the left; the rest is right colinearity of `j`.
  have h₁ := TensorProduct.map_map_assoc_symm (LinearMap.id (R := R) (M := M)) j
    (LinearMap.id (R := R) (M := D))
    (Coalgebra.comul.lTensor M (coact (R := R) (C := D) m))
  have h₂ := TensorProduct.map_map_assoc_symm (LinearMap.id (R := R) (M := M))
    (LinearMap.id (R := R) (M := C)) (f : C →ₗ[R] D)
    (Coalgebra.comul.lTensor M (j.lTensor M (coact (R := R) (C := D) m)))
  rw [TensorProduct.map_id] at h₂
  simp only [LinearMap.lTensor_def, LinearMap.rTensor_def, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] at h₁ h₂ hr ⊢
  rw [h₁, h₂]
  simp only [TensorProduct.map_map, LinearMap.id_comp, hr]

/-- **The section of evaluation.** Let `j : D → C` be a linear map that commutes with the left and
the right coaction of `D` and with the counits. Then `m ↦ ∑ m₀ ⊗ j m₁` is a morphism of
`D`-comodules from `M` to the induced comodule `Ind_f M`. -/
noncomputable def inducedSection :
    letI := Corestrict (M := induced f M) f
    Hom R D M (induced f M) :=
  letI := Corestrict (M := induced f M) f
  let s : M →ₗ[R] induced f M :=
    (j.lTensor M ∘ₗ coact (R := R) (C := D) (M := M)).codRestrict (induced f M).toSubmodule
      (lTensor_coact_mem_induced hl)
  { toLinearMap := s
    map_coact := LinearMap.ext fun m ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, corestrict_coact_apply]
      exact inducedSection_map_coact hl hr hc s (fun _ ↦ rfl) m }

@[simp]
theorem coe_inducedSection_apply (m : M) :
    letI := Corestrict (M := induced f M) f
    (inducedSection hl hr hc m : M ⊗[R] C) = j.lTensor M (coact (R := R) (C := D) m) :=
  (rfl)

/-- Evaluation of the section is the identity. -/
theorem inducedEval_inducedSection (m : M) :
    letI := Corestrict (M := induced f M) f
    inducedEval f (inducedSection hl hr hc m) = m := by
  rw [inducedEval_apply, coe_inducedSection_apply, cofreeCounit_def, LinearMap.comp_apply,
    ← LinearMap.comp_apply (LinearMap.lTensor M _) (j.lTensor M), ← LinearMap.lTensor_comp, hc]
  exact rid_lTensor_counit_coact m

end Section

end TauCeti.Comodule

namespace CoalgHom

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C] [AddCommGroup D] [Module R D] [Coalgebra R D]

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
  -- A finite subcomodule of the induced comodule that contains the image of the section.
  obtain ⟨N, hN, hMN⟩ := Subcomodule.exists_finite_subcomodule_of_fg (R := R) (C := C)
    (LinearMap.range s.toLinearMap)
    (by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _)
  have : Module.Finite R N := hN
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  -- Transport it to the universe of `M`.
  have : Small.{max u x} R := small_max.{x} R
  have : Small.{max u x} N := Module.Finite.small R N
  let t : N ≃ₗ[R] Shrink.{max u x} N := (Shrink.linearEquiv R N).symm
  let _ := Comodule.Transport (C := C) t
  let Y : FGComoduleCat.{u, v, max u x} R C := ⟨ComoduleCat.transport R C t, Module.Finite.equiv t⟩
  let _ : Comodule R D N := Comodule.Corestrict f
  let _ : Comodule R D Y := Comodule.Corestrict (M := Y) f
  have : Module.Flat R D := .of_retract j f (Comodule.comp_eq_id_of_counit hl hc)
  let i₀ : M →ₗ[R] N := s.toLinearMap.codRestrict N.toSubmodule fun m ↦ hMN ⟨m, rfl⟩
  let i : Comodule.Hom R D M N :=
    { toLinearMap := i₀
      map_coact := LinearMap.ext fun m ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Comodule.corestrict_coact_apply]
        refine Comodule.rTensor_coact_of_subtype N i₀ m ?_
        -- The composite of `i₀` with the inclusion is the section, a morphism of `D`-comodules.
        exact (LinearMap.congr_fun s.map_coact m).trans (Comodule.corestrict_coact_apply f _) }
  let p : Comodule.Hom R D N M :=
    (Comodule.inducedEval f).comp (Comodule.corestrictHom f (Subcomodule.subtype N))
  refine ⟨Y, ⟨⟨ObjectProperty.homMk
      ((Comodule.corestrictHom (N := Y) f (Comodule.transportToHom t)).comp i),
    ObjectProperty.homMk
      (p.comp (Comodule.corestrictHom (M := Y) f (Comodule.transportInvHom t))), ?_⟩⟩⟩
  refine ObjectProperty.hom_ext _ (Comodule.Hom.ext fun m ↦ ?_)
  -- Forget the wrappers of the categories. The composite is evaluation after the section.
  change Comodule.inducedEval f (Subcomodule.subtype N
    (Comodule.transportInvHom t (Comodule.transportToHom t (i₀ m)))) = m
  rw [Comodule.transportToHom_apply, Comodule.transportInvHom_apply, t.symm_apply_apply,
    Subcomodule.subtype_apply]
  exact Comodule.inducedEval_inducedSection hl hr hc m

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
      Nonempty (Retract M ((FGComoduleCat.corestrict f.toCoalgHom).obj Y)) := by
  refine f.toCoalgHom.exists_retract_corestrict (extendByZero f hf he hker)
    (rTensor_comp_comul_comp_extendByZero f hf he hker)
    (lTensor_comp_comul_comp_extendByZero f hf he hker) (LinearMap.ext fun d ↦ ?_) M
  rw [LinearMap.comp_apply, ← CoalgHomClass.counit_comp_apply f, apply_extendByZero]

end BialgHom

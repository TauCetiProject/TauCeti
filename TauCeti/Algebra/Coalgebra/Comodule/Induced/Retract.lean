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
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Coalgebra.Hom.Section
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
an open and closed subgroup of `G`: then `j` is extension by zero, `AlgHom.extendByZero`. So every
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

/-- Auxiliary. A map on the last factor commutes with the associator. -/
private theorem lTensor_assoc_symm {N P Q : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] (g : P →ₗ[R] Q)
    (x : M ⊗[R] (N ⊗[R] P)) :
    g.lTensor (M ⊗[R] N) ((TensorProduct.assoc R M N P).symm x) =
      (TensorProduct.assoc R M N Q).symm ((g.lTensor N).lTensor M x) := by
  simp [LinearMap.lTensor_tensor]

/-- Auxiliary. A map on the middle factor commutes with the associator. -/
private theorem rTensor_assoc_symm {N P Q : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] (g : N →ₗ[R] P)
    (x : M ⊗[R] (N ⊗[R] Q)) :
    (g.lTensor M).rTensor Q ((TensorProduct.assoc R M N Q).symm x) =
      (TensorProduct.assoc R M P Q).symm ((g.rTensor Q).lTensor M x) :=
  TensorProduct.map_map_assoc_symm .id g .id x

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
  calc (coact (R := R) (C := D) (M := M)).rTensor C (j.lTensor M (coact m))
      = j.lTensor (M ⊗[R] D) ((coact (R := R) (C := D) (M := M)).rTensor D (coact m)) :=
        LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor ..).trans
          (LinearMap.lTensor_comp_rTensor ..).symm) (coact m)
    _ = (TensorProduct.assoc R M D C).symm
          ((j.lTensor D ∘ₗ Coalgebra.comul).lTensor M (coact m)) := by
        rw [← coassoc_symm_apply, lTensor_assoc_symm, LinearMap.lTensor_comp_apply]
    _ = _ := by rw [← hl, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_apply]

include hr in
private theorem rTensor_lTensor_comp_coact (m : M) :
    (j.lTensor M ∘ₗ coact (R := R) (C := D)).rTensor D (coact (R := R) (C := D) m) =
      (f : C →ₗ[R] D).lTensor (M ⊗[R] C)
        ((TensorProduct.assoc R M C C).symm
          (Coalgebra.comul.lTensor M (j.lTensor M (coact (R := R) (C := D) m)))) :=
  calc (j.lTensor M ∘ₗ coact (R := R) (C := D)).rTensor D (coact (R := R) (C := D) m)
      = (TensorProduct.assoc R M C D).symm
          ((j.rTensor D ∘ₗ Coalgebra.comul).lTensor M (coact m)) := by
        rw [LinearMap.rTensor_comp_apply, ← coassoc_symm_apply, rTensor_assoc_symm,
          LinearMap.lTensor_comp_apply]
    _ = (TensorProduct.assoc R M C D).symm (((f : C →ₗ[R] D).lTensor C).lTensor M
          (Coalgebra.comul.lTensor M (j.lTensor M (coact m)))) := by
        rw [← hr, LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply]
    _ = _ := (lTensor_assoc_symm ..).symm

/-- Auxiliary. The map `m ↦ ∑ m₀ ⊗ j m₁` into the corestricted cofree comodule. -/
private noncomputable def lTensorCoactHom :
    letI := Corestrict (M := M ⊗[R] C) f
    Hom R D M (M ⊗[R] C) :=
  letI := Corestrict (M := M ⊗[R] C) f
  { toLinearMap := j.lTensor M ∘ₗ coact (R := R) (C := D)
    map_coact := LinearMap.ext fun m ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, corestrict_coact_apply,
        cofree_coact]
      exact rTensor_lTensor_comp_coact hr m }

variable [Module.Flat R C]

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
    (Subcomodule.subtype_injective _) fun m ↦
      ⟨⟨_, lTensor_coact_mem_induced hl m⟩, Subcomodule.subtype_apply ..⟩

@[simp]
theorem coe_inducedSection_apply (m : M) :
    letI := Corestrict (M := induced f M) f
    (inducedSection hl hr hc m : M ⊗[R] C) = j.lTensor M (coact (R := R) (C := D) m) := by
  let _ := Corestrict (M := induced f M) f
  let _ := Corestrict (M := M ⊗[R] C) f
  have : Module.Flat R D :=
    .of_retract j f (CoalgHom.comp_eq_id_of_rTensor_comp_comul_comp_eq hl hc)
  exact (Subcomodule.subtype_apply _ _).symm.trans <|
    (lTensorCoactHom hr).codRestrictOfInjective_comp_apply
      (corestrictHom f (Subcomodule.subtype (induced f M))) (Subcomodule.subtype_injective _)
      (fun m ↦ ⟨⟨_, lTensor_coact_mem_induced hl m⟩, Subcomodule.subtype_apply ..⟩) m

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
  -- The type of elements of `N` is by definition that of the underlying submodule.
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
  have : Module.Flat R D := .of_retract j f (comp_eq_id_of_rTensor_comp_comul_comp_eq hl hc)
  -- The section factors through `N`.
  have hs (m : M) : s m ∈ LinearMap.range
      (Comodule.corestrictHom f (Subcomodule.subtype N)).toLinearMap :=
    ⟨⟨_, hMN ⟨m, rfl⟩⟩, Subcomodule.subtype_apply ..⟩
  let i : Comodule.Hom R D M N :=
    s.codRestrictOfInjective (Comodule.corestrictHom f (Subcomodule.subtype N))
      (Subcomodule.subtype_injective _) hs
  have hi (m : M) : Subcomodule.subtype N (i m) = s m :=
    s.codRestrictOfInjective_comp_apply (Comodule.corestrictHom f (Subcomodule.subtype N))
      (Subcomodule.subtype_injective _) hs m
  let p : Comodule.Hom R D N M :=
    (Comodule.inducedEval f).comp (Comodule.corestrictHom f (Subcomodule.subtype N))
  refine ⟨Y, ⟨⟨ObjectProperty.homMk
      ((Comodule.corestrictHom (N := Y) f (Comodule.transportToHom t)).comp i),
    ObjectProperty.homMk
      (p.comp (Comodule.corestrictHom (M := Y) f (Comodule.transportInvHom t))), ?_⟩⟩⟩
  refine ObjectProperty.hom_ext _ (Comodule.Hom.ext fun m ↦ ?_)
  -- Forget the wrappers of the categories. The composite is evaluation after the section.
  change Comodule.inducedEval f (Subcomodule.subtype N
    (Comodule.transportInvHom t (Comodule.transportToHom t (i m)))) = m
  rw [Comodule.transportToHom_apply, Comodule.transportInvHom_apply, t.symm_apply_apply, hi]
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
    (hf : Function.Surjective (f : C →ₐ[R] D)) {e : C} (he : IsIdempotentElem e)
    (hker : RingHom.ker ((f : C →ₐ[R] D) : C →+* D) = Ideal.span {1 - e})
    (M : FGComoduleCat.{u, w, max u x} R D) :
    ∃ Y : FGComoduleCat.{u, v, max u x} R C,
      Nonempty (Retract M ((FGComoduleCat.corestrict f.toCoalgHom).obj Y)) :=
  f.toCoalgHom.exists_retract_corestrict ((f : C →ₐ[R] D).extendByZero hf he hker)
    (rTensor_comp_comul_comp_extendByZero f hf he hker)
    (lTensor_comp_comul_comp_extendByZero f hf he hker) (counit_comp_extendByZero f hf he hker) M

end BialgHom

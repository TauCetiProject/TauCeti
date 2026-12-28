/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.IdempotentKernel
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Cover
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Section
import TauCeti.Algebra.Coalgebra.Hom

/-!
# Retracts of corestricted comodules

Let `f : C → D` be a morphism of coalgebras over a commutative ring `R`, with `C` projective, and
let `j : D → C` be a linear map that commutes with the left and the right coaction of `D` and with
the counits. Then every finite `D`-comodule is a retract of the corestriction of a finite
`C`-comodule. The proof uses the section of evaluation on the induced comodule
(`TauCeti.Comodule.inducedSection`).

The condition holds if `C` and `D` are the functions on affine group schemes `G` and `H`, and `H` is
an open and closed subgroup of `G`: then `j` is extension by zero, `AlgHom.extendByZero`. So every
finite representation of `H` is a direct summand of the restriction of a finite representation of
`G`. There is no condition on the index of `H` or on the characteristic. An example is the subgroup
`H` of a semidirect product `H ⋊ Q` with a finite group `Q`.

For a surjective `f` over a field, without the condition, every finite `D`-comodule is only a
subquotient of a corestricted one (`CoalgHom.exists_mono_epi_of_surjective`).

## Main declarations

* `CoalgHom.exists_retract_corestrict`: finite comodules are retracts of corestricted ones, given
  `j`.
* `BialgHom.exists_retract_corestrict_of_ker_eq_span`: the case of an open and closed subgroup.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, AMS (2003), Part I, 3.3–3.4.
-/

public section

open CategoryTheory TensorProduct TauCeti

universe u v w x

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

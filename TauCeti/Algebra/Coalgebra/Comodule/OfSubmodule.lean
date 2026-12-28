/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.OfInjective

/-!
# Stable submodules as comodules

Let `M` be a right comodule over a coalgebra `C`, and `N` a submodule of `M` whose elements have
their coaction in the image of `N ⊗ C` in `M ⊗ C`. If the inclusion of `N` stays injective after the
tensor product with `C ⊗ C`, then `N` is a comodule in its own right and its inclusion into `M` is a
morphism of comodules. The inclusion then also stays injective after the tensor product with `C`,
since the comultiplication `C → C ⊗ C` has a linear retraction. If `N` is a direct summand of `M`,
then the injectivity holds for every `C`, flat or not.

The examples are the homogeneous components of a comodule with a grading which the coaction
preserves, see `TauCeti.Comodule.exteriorPower` and `TauCeti.Comodule.symmetricPower`, and the
kernels of split surjections, see
`TauCeti.FGComoduleCat.exists_isProjective_exact_of_surjective`.

## Main declarations

* `TauCeti.Comodule.ofSubmodule`: the comodule structure on a stable submodule, with coaction
  `TauCeti.Comodule.ofSubmoduleCoact`.
* `TauCeti.Comodule.Hom.ofSubmoduleSubtype`: the inclusion as a morphism of comodules.
* `TauCeti.Comodule.ofSubmoduleCoact_of_le_one`: the coaction on scalars in an algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section Module

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] (N : Submodule R M)
  (hC : Function.Injective (N.subtype.rTensor C))
  (hCC : Function.Injective (N.subtype.rTensor (C ⊗[R] C)))
  (h : ∀ x ∈ N, coact (R := R) (C := C) x ∈ LinearMap.range (N.subtype.rTensor C))

/-- The restriction of the coaction of `M` to a stable submodule. -/
noncomputable def ofSubmoduleCoact : N →ₗ[R] N ⊗[R] C :=
  LinearMap.codRestrictOfInjective (coact (R := R) (C := C) ∘ₗ N.subtype) (N.subtype.rTensor C) hC
    fun x ↦ h x x.property

/-- Including the coaction of a stable submodule recovers the coaction of `M`. -/
@[simp]
theorem subtype_rTensor_ofSubmoduleCoact (x : N) :
    N.subtype.rTensor C (ofSubmoduleCoact N hC h x) = coact (R := R) (C := C) (x : M) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

/-- A stable submodule of a comodule, as a comodule. This is not an instance, since the stability
`h` is data to be given. No flatness hypothesis on `C` is needed. -/
@[implicit_reducible]
noncomputable def ofSubmodule : Comodule R C N :=
  -- The comultiplication of `C` has a linear retraction, so `N ⊗ C → N ⊗ (C ⊗ C)` is injective.
  have hC : Function.Injective (N.subtype.rTensor C) := by
    have hN : Function.Injective ((Coalgebra.comul (R := R) (A := C)).lTensor N) :=
      LinearMap.injective_of_comp_eq_id _
        (((TensorProduct.lid R C).toLinearMap ∘ₗ Coalgebra.counit.rTensor C).lTensor N) <| by
          rw [← LinearMap.lTensor_comp, LinearMap.comp_assoc, Coalgebra.rTensor_counit_comp_comul]
          ext
          simp
    refine .of_comp (f := Coalgebra.comul.lTensor M) ?_
    rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    exact hCC.comp hN
  ofInjective (ofSubmoduleCoact N hC h) N.subtype Subtype.val_injective hCC
    (LinearMap.ext (subtype_rTensor_ofSubmoduleCoact N hC h))

-- Not `@[simp]`: it would rewrite the coactions of the comodules defined by `ofSubmodule` past
-- their own normal forms, for example `exteriorPowerCoact`.
/-- The coaction of a stable submodule is the restricted coaction. Here `hC` follows from `hCC`, and
is only needed to write down the restricted coaction. -/
theorem ofSubmodule_coact :
    letI := ofSubmodule N hCC h
    coact (R := R) (C := C) (M := N) = ofSubmoduleCoact N hC h :=
  ofInjective_coact ..

/-- The inclusion of a stable submodule, as a morphism of comodules. -/
noncomputable def Hom.ofSubmoduleSubtype :
    letI := ofSubmodule N hCC h
    Hom R C N M :=
  letI := ofSubmodule N hCC h
  { toLinearMap := N.subtype
    map_coact := by
      have hc : coact (R := R) (C := C) (M := N) = ofSubmoduleCoact N _ h := ofInjective_coact ..
      rw [hc, ← LinearMap.rTensor_def]
      exact LinearMap.ext (subtype_rTensor_ofSubmoduleCoact N _ h) }

@[simp]
theorem Hom.ofSubmoduleSubtype_toLinearMap :
    letI := ofSubmodule N hCC h
    (ofSubmoduleSubtype N hCC h).toLinearMap = N.subtype :=
  (rfl)

@[simp]
theorem Hom.ofSubmoduleSubtype_apply (x : N) :
    letI := ofSubmodule N hCC h
    ofSubmoduleSubtype N hCC h x = (x : M) :=
  (rfl)

end Module

/-- Let `A` be an algebra with a coaction which sends `1` to `1 ⊗ c`. On a stable submodule which
consists of scalars, the coaction is `x ↦ x ⊗ c`. -/
theorem ofSubmoduleCoact_of_le_one {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [Semiring A] [Algebra R A] [Comodule R C A] {N : Submodule R A} (hN : N ≤ 1)
    (hC : Function.Injective (N.subtype.rTensor C))
    (h : ∀ x ∈ N, coact (R := R) (C := C) x ∈ LinearMap.range (N.subtype.rTensor C)) {c : C}
    (hc : coact (R := R) (C := C) (1 : A) = 1 ⊗ₜ c) (x : N) :
    ofSubmoduleCoact N hC h x = x ⊗ₜ c := by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (hN x.property)
  apply hC
  rw [subtype_rTensor_ofSubmoduleCoact, LinearMap.rTensor_tmul, Submodule.subtype_apply, ← hr,
    Algebra.algebraMap_eq_smul_one, map_smul, hc, TensorProduct.smul_tmul']

end TauCeti.Comodule

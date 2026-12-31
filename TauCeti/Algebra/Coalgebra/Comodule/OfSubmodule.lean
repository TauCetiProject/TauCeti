/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.OfInjective
import TauCeti.Algebra.Coalgebra.Basic

/-!
# Stable submodules as comodules

Let `M` be a right comodule over a coalgebra `C`, and `N` a submodule of `M` whose elements have
their coaction in the image of `N ⊗ C` in `M ⊗ C`. If the inclusion of `N` stays injective after the
tensor product with `C ⊗ C`, then `N` is a comodule in its own right and its inclusion into `M` is a
morphism of comodules. The inclusion then also stays injective after the tensor product with `C`
(`TauCeti.Coalgebra.injective_rTensor_of_injective_rTensor_tensorProduct`). If `N` is a direct
summand of `M`, then the injectivity holds for every `C`, flat or not.

The examples are the homogeneous components of a comodule with a grading which the coaction
preserves, see `TauCeti.Comodule.exteriorPower` and `TauCeti.Comodule.symmetricPower`, and the
kernels of split surjections, see
`TauCeti.FGComoduleCat.exists_isProjective_exact_of_surjective`.

## Main declarations

* `Submodule.toComodule`: the comodule structure on a stable submodule, with coaction
  `Submodule.inducedCoact`.
* `Submodule.comoduleSubtype`: the inclusion as a morphism of comodules.
* `Submodule.inducedCoact_of_le_span_singleton`: the coaction on multiples of an element `m` with
  coaction `m ⊗ c`.
* `Submodule.toComoduleOfTower`, `Submodule.comoduleSubtypeOfTower`: the same for a stable
  submodule over an `R`-algebra `A` that acts on the comodule.

## Main results

* `Submodule.injective_rTensor_subtype_restrictScalars_iff`: the inclusion of an `A`-submodule `P`
  stays injective after a tensor product over `R` if and only if that of `P.restrictScalars R` does.
-/

public section

open scoped TensorProduct

namespace Submodule

open TauCeti TauCeti.Comodule

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] (N : Submodule R M)
  (hC : Function.Injective (N.subtype.rTensor C))
  (hCC : Function.Injective (N.subtype.rTensor (C ⊗[R] C)))
  (h : ∀ x ∈ N, coact (R := R) (C := C) x ∈ LinearMap.range (N.subtype.rTensor C))

/-- The restriction of the coaction of `M` to a stable submodule. -/
noncomputable def inducedCoact : N →ₗ[R] N ⊗[R] C :=
  LinearMap.codRestrictOfInjective (coact (R := R) (C := C) ∘ₗ N.subtype) (N.subtype.rTensor C) hC
    fun x ↦ h x x.property

/-- Including the coaction of a stable submodule recovers the coaction of `M`. -/
@[simp]
theorem subtype_rTensor_inducedCoact (x : N) :
    N.subtype.rTensor C (N.inducedCoact hC h x) = coact (R := R) (C := C) (x : M) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

/-- A stable submodule of a comodule, as a comodule. This is not an instance, since the stability
`h` is data to be given. No flatness hypothesis on `C` is needed. -/
@[implicit_reducible]
noncomputable def toComodule : Comodule R C N :=
  have hC : Function.Injective (N.subtype.rTensor C) :=
    Coalgebra.injective_rTensor_of_injective_rTensor_tensorProduct hCC
  ofInjective (N.inducedCoact hC h) N.subtype Subtype.val_injective hCC
    (LinearMap.ext (subtype_rTensor_inducedCoact N hC h))

-- Not `@[simp]`: it would rewrite the coactions of the comodules defined by `toComodule` past
-- their own normal forms, for example `exteriorPowerCoact`.
/-- The coaction of a stable submodule is the restricted coaction. Here `hC` follows from `hCC`, and
is only needed to write down the restricted coaction. -/
theorem toComodule_coact :
    letI := N.toComodule hCC h
    coact (R := R) (C := C) (M := N) = N.inducedCoact hC h :=
  ofInjective_coact ..

/-- The inclusion of a stable submodule, as a morphism of comodules. -/
noncomputable def comoduleSubtype :
    letI := N.toComodule hCC h
    Hom R C N M :=
  letI := N.toComodule hCC h
  { toLinearMap := N.subtype
    map_coact := by
      have hc : coact (R := R) (C := C) (M := N) = N.inducedCoact _ h := ofInjective_coact ..
      rw [hc, ← LinearMap.rTensor_def]
      exact LinearMap.ext (subtype_rTensor_inducedCoact N _ h) }

@[simp]
theorem comoduleSubtype_toLinearMap :
    letI := N.toComodule hCC h
    (N.comoduleSubtype hCC h).toLinearMap = N.subtype :=
  (rfl)

@[simp]
theorem comoduleSubtype_apply (x : N) :
    letI := N.toComodule hCC h
    N.comoduleSubtype hCC h x = (x : M) :=
  (rfl)

variable {N} in
/-- Let `m` be an element of a comodule with coaction `m ⊗ c`. On a stable submodule which consists
of multiples of `m`, the coaction is `x ↦ x ⊗ c`. -/
theorem inducedCoact_of_le_span_singleton {m : M} {c : C} (hN : N ≤ R ∙ m)
    (hc : coact (R := R) (C := C) m = m ⊗ₜ c) (x : N) :
    N.inducedCoact hC h x = x ⊗ₜ c := by
  obtain ⟨r, hr⟩ := mem_span_singleton.mp (hN x.property)
  apply hC
  rw [subtype_rTensor_inducedCoact, LinearMap.rTensor_tmul, subtype_apply, ← hr, map_smul, hc,
    TensorProduct.smul_tmul']

section Tower

/-- For an `A`-submodule `P` and an `R`-algebra `A`, the inclusions of `P.restrictScalars R` and of
`P`, as `R`-linear maps, stay injective after the tensor product with the same modules `Q`. -/
theorem injective_rTensor_subtype_restrictScalars_iff {R A N : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (P : Submodule A N) (Q : Type*) [AddCommMonoid Q] [Module R Q] :
    Function.Injective ((P.restrictScalars R).subtype.rTensor Q) ↔
      Function.Injective ((P.subtype.restrictScalars R).rTensor Q) := by
  let e : P.restrictScalars R ≃ₗ[R] P := (P.restrictScalarsEquiv R A N).restrictScalars R
  -- By definition `P.restrictScalars R` has the same elements as `P`, and `e` is the identity.
  have he : (P.restrictScalars R).subtype = P.subtype.restrictScalars R ∘ₗ e.toLinearMap := rfl
  rw [he, LinearMap.rTensor_comp, LinearMap.coe_comp]
  exact Function.Injective.of_comp_iff' _ (e.rTensor Q).bijective

variable {R H A N : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]
  [Semiring A] [Algebra R A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  (P : Submodule A N)
  (hP : ∀ n ∈ P, coact (R := R) (C := H) n ∈
    LinearMap.range ((P.restrictScalars R).subtype.rTensor H))

/-- The coaction on a stable `A`-submodule `P` of a comodule `N` with an action of `A`, if the
inclusion of `P` stays injective after the tensor product with `H ⊗ H`. This holds if `H` is flat,
or if `P` is a direct summand. It is not an instance, since the stability `hP` is data to be given.
-/
@[implicit_reducible]
noncomputable def toComoduleOfTower
    (hinj : Function.Injective ((P.restrictScalars R).subtype.rTensor (H ⊗[R] H))) :
    Comodule R H P :=
  (P.restrictScalars R).toComodule hinj hP

/-- The inclusion of a stable submodule `P` into `N`, as a morphism of comodules. -/
noncomputable def comoduleSubtypeOfTower
    (hinj : Function.Injective ((P.restrictScalars R).subtype.rTensor (H ⊗[R] H))) :
    letI := P.toComoduleOfTower hP hinj
    Comodule.Hom R H P N :=
  -- By definition `P.toComoduleOfTower hP hinj` is `Submodule.toComodule`.
  (P.restrictScalars R).comoduleSubtype hinj hP

/-- The linear map of `comoduleSubtypeOfTower` is the inclusion. -/
@[simp]
theorem comoduleSubtypeOfTower_toLinearMap
    (hinj : Function.Injective ((P.restrictScalars R).subtype.rTensor (H ⊗[R] H))) :
    letI := P.toComoduleOfTower hP hinj
    (P.comoduleSubtypeOfTower hP hinj).toLinearMap = P.subtype.restrictScalars R :=
  -- By definition `P.restrictScalars R` has the same elements and the same `R`-module structure as
  -- `P`, so its inclusion is that of `P`.
  (P.restrictScalars R).comoduleSubtype_toLinearMap hinj hP

/-- The values of `comoduleSubtypeOfTower` are those of the inclusion. -/
@[simp]
theorem comoduleSubtypeOfTower_apply
    (hinj : Function.Injective ((P.restrictScalars R).subtype.rTensor (H ⊗[R] H))) (x : P) :
    letI := P.toComoduleOfTower hP hinj
    P.comoduleSubtypeOfTower hP hinj x = (x : N) :=
  LinearMap.congr_fun (P.comoduleSubtypeOfTower_toLinearMap hP hinj) x

end Tower

end Submodule

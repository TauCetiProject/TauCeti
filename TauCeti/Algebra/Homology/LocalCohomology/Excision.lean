/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LocalCohomology.BaseChange
public import TauCeti.RingTheory.FormalGlueing.Torsion
import TauCeti.Algebra.Homology.LocalCohomology.Basic

/-!
# Flat excision for local cohomology

Let `R → S` be a flat homomorphism of commutative rings with `R` Noetherian, and `J` an ideal of
`R` such that `R ⧸ J → S ⧸ J S` is bijective; the typical example is the `J`-adic completion
of `R`. Then local cohomology does not see the passage from `R` to `S`: for every `R`-module `M`
and every degree `i`, the canonical map

`H^i_J(M) → H^i_{J S}(S ⊗[R] M)`

is an isomorphism of `R`-modules (`localCohomology.excisionIso`). Here
`H^i_J(M) = (localCohomology J i).obj M` is Mathlib's colimit over `n` of `Extⁱ_R(R ⧸ Jⁿ, M)`,
and the canonical map sends the class of `e ∈ Extⁱ_R(R ⧸ Jⁿ, M)` to the class of its base change
`S ⊗[R] e ∈ Extⁱ_S(S ⧸ (J S)ⁿ, S ⊗[R] M)` (`localCohomology.excisionIso_hom_ιApp`). It is natural
in `M` (`localCohomology.excisionIso_hom_naturality`).

The canonical map is `x ↦ 1 ⊗ x` followed by the flat base change isomorphism
`S ⊗[R] H^i_J(M) ≅ H^i_{J S}(S ⊗[R] M)` (`localCohomology.baseChangeIso`). The first map is
bijective because `H^i_J(M)` is `J`-power torsion (`localCohomology.primaryComponent_obj_eq_top`)
and `J`-power torsion modules are unchanged by such a base change
(`TauCeti.tensorProduct_mk_bijective_of_primaryComponent_eq_top`).

Only `R` needs to be Noetherian, through the flat base change isomorphism; `S` is an arbitrary
flat `R`-algebra.

## References

* Stacks Project, Lemmas 47.10.3 and 47.9.7 (flat base change and excision of local cohomology,
  through the derived torsion functor).
* [Stacks Project, Lemma 15.91.2](https://stacks.math.columbia.edu/tag/05E9), for `J`-power
  torsion modules.
* M. Brodmann and R. Sharp, *Local cohomology: an algebraic introduction with geometric
  applications*, Chapter 4 (flat base change).
-/

public section

universe u

open CategoryTheory Abelian
open scoped TensorProduct

namespace localCohomology

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [IsNoetherianRing R] {J : Ideal R}
  (hJ : Function.Bijective
    (Ideal.quotientMap (J.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
  (i : ℕ) (M : ModuleCat.{u} R)

/-- **Flat excision for local cohomology.** For a flat algebra `S` over a Noetherian ring `R`
and an ideal `J` of `R` with `R ⧸ J → S ⧸ J S` bijective, the `R`-linear isomorphism
`H^i_J(M) ≅ H^i_{J S}(S ⊗[R] M)` for every `R`-module `M`. It sends `x` to the image of `1 ⊗ x`
under `localCohomology.baseChangeIso` (`localCohomology.excisionIso_hom_apply`), and the class of
`e ∈ Extⁱ_R(R ⧸ Jⁿ, M)` to the class of `S ⊗[R] e` (`localCohomology.excisionIso_hom_ιApp`). -/
noncomputable def excisionIso : (localCohomology J i).obj M ≅
    (ModuleCat.restrictScalars (algebraMap R S)).obj
      ((localCohomology (J.map (algebraMap R S)) i).obj (ModuleCat.of S (S ⊗[R] M))) :=
  (LinearEquiv.ofBijective (TensorProduct.mk R S ((localCohomology J i).obj M) 1)
      (TauCeti.tensorProduct_mk_bijective_of_primaryComponent_eq_top hJ
        (primaryComponent_obj_eq_top J i M))).toModuleIso ≪≫
    (ModuleCat.restrictScalarsAlgebraMapIso (S ⊗[R] (localCohomology J i).obj M)).symm ≪≫
    (ModuleCat.restrictScalars (algebraMap R S)).mapIso (baseChangeIso J i M)

/-- `localCohomology.excisionIso` sends `x` to the image of `1 ⊗ x` under the flat base change
isomorphism `localCohomology.baseChangeIso`. -/
@[simp]
theorem excisionIso_hom_apply (x : (localCohomology J i).obj M) :
    (excisionIso hJ i M).hom x = (baseChangeIso J i M).hom ((1 : S) ⊗ₜ x) := by
  simp only [excisionIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply, TensorProduct.mk_apply]
  exact congrArg (baseChangeIso J i M).hom
    (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (S := S) _ _)

/-- `localCohomology.excisionIso` sends the class of `e ∈ Extⁱ_R(R ⧸ Jⁿ, M)` to the class of its
base change `S ⊗[R] e` in `Extⁱ_S(S ⧸ (J S)ⁿ, S ⊗[R] M)`, through `S ⊗[R] R ⧸ Jⁿ ≅ S ⧸ (J S)ⁿ`
and `S ⊗[R] M`. -/
theorem excisionIso_hom_ιApp (t : ℕᵒᵖᵒᵖ)
    (e : Ext ((ringModIdeals (idealPowersDiagram J)).obj t.unop) M i) :
    (excisionIso hJ i M).hom (ιApp J i t M e) =
      ιApp (J.map (algebraMap R S)) i t (ModuleCat.of S (S ⊗[R] M))
        ((Ext.mk₀ ((extendScalarsRingModIdealsIso J).inv.app t.unop)).comp
          ((e.mapExactFunctor (ModuleCat.extendScalars (algebraMap R S))).comp
            (Ext.mk₀ (ModuleCat.extendScalarsAlgebraMapIso M).hom) (add_zero i)) (zero_add i)) := by
  rw [excisionIso_hom_apply, baseChangeIso_hom_tmul, one_smul]

/-- `localCohomology.excisionIso` is natural in the module: for an `R`-linear map `f : M → M'`, it
carries `H^i_J(f)` to `H^i_{J S}(S ⊗[R] f)`. -/
@[reassoc]
theorem excisionIso_hom_naturality {M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (localCohomology J i).map f ≫ (excisionIso hJ i M').hom =
      (excisionIso hJ i M).hom ≫ (ModuleCat.restrictScalars (algebraMap R S)).map
        ((localCohomology (J.map (algebraMap R S)) i).map
          (ModuleCat.ofHom (f.hom.baseChange S))) := by
  ext x
  -- Both sides are the flat base change isomorphism applied to `1 ⊗ H^i_J(f)(x)`.
  have h := ConcreteCategory.congr_hom (baseChangeIso_hom_naturality J i M f) ((1 : S) ⊗ₜ x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.baseChange_tmul] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, excisionIso_hom_apply]
  -- The goal is `h` read in the restriction of scalars along `algebraMap R S`, whose carrier and
  -- action on morphisms are those of the `S`-modules by definition.
  exact h

end localCohomology

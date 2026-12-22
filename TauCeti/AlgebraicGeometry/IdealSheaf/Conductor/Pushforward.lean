/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Subscheme
public import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction

/-!
# The conductor ideal as a direct image

Let `f : X ⟶ Y` be a finite scheme-theoretically dominant morphism, `I = f.conductor` its
conductor ideal sheaf on `Y` and `J = I.comap f` its inverse image on `X`. Over an affine open
`U` of `Y`, with `A = Γ(Y, U)` and `B = Γ(X, f⁻¹ U)`, the ideal `I(U)` is the conductor
`{a ∈ A | a B ⊆ A}`, and `J(f⁻¹ U)` is the ambient conductor of the image of `A`. The
injective map `A → B` carries the first bijectively onto the second
(`TauCeti.Algebra.image_conductor`): the conductor is an ideal of both rings at once. Hence `I`,
as an `𝒪_Y`-module, is the direct image `f_* J`
(`AlgebraicGeometry.Scheme.Hom.conductorSheafIso`).

Let `C = V(I)` and `D = V(J)` be the two conductor subschemes. Since `I ≅ f_* J` and `f` is
affine, `I` and `J` have the same cohomology, and comparing the ideal sequences
`0 ⟶ I ⟶ 𝒪_Y ⟶ 𝒪_C ⟶ 0` and `0 ⟶ J ⟶ 𝒪_X ⟶ 𝒪_D ⟶ 0` with the sequence
`0 ⟶ 𝒪_Y ⟶ f_* 𝒪_X ⟶ Q ⟶ 0` computes the global sections of `Q = coker(𝒪_Y ⟶ f_* 𝒪_X)`. For a finite
modification `f` of a Noetherian scheme of dimension at most one over a field `k`, with
`H⁰(X, 𝒪_X)` and `H¹(X, 𝒪_X)` finite-dimensional,

  `dim_k Γ(Y, Q) + dim_k Γ(C, 𝒪_C) = dim_k Γ(D, 𝒪_D)`

(`AlgebraicGeometry.Scheme.Hom.finrank_globalSections_cokernel_add_finrank_conductor`). For the
normalization of a curve this is the classical computation of the `δ`-invariant from the
conductor: `δ = dim_k (Õ ⧸ 𝔠) - dim_k (𝒪 ⧸ 𝔠)`, summed over the singular points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.conductorSheafIso`: the conductor ideal sheaf of `f` is the direct
  image of its inverse image, compatibly with the inclusions into `𝒪_Y` and `f_* 𝒪_X`
  (`AlgebraicGeometry.Scheme.Hom.conductorSheafIso_hom_comp`).
* `AlgebraicGeometry.Scheme.Hom.finrank_globalSections_cokernel_add_finrank_conductor`: the
  dimension count above.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, GTM 117, Chapter IV, §1.
* [The Stacks Project, Section 53.19, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46):
  nodal curves, and [Lemma 53.19.3, Tag 0CE4](https://stacks.math.columbia.edu/tag/0CE4).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

namespace Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]

/-- The map `I ⟶ f_* J` from the conductor ideal sheaf `I` of `f` to the direct image of its
inverse image `J`: the adjoint of the comparison `f^* I ⟶ J`
(`AlgebraicGeometry.Scheme.IdealSheafData.pullbackSheafHom`). -/
private def conductorSheafToPushforward :
    f.conductor.sheaf ⟶ (Scheme.Modules.pushforward f).obj (f.conductor.comap f).sheaf :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app f.conductor.sheaf ≫
    (Scheme.Modules.pushforward f).map (f.conductor.pullbackSheafHom f)

/-- On sections over `U`, the map `I ⟶ f_* J` sends a section of the conductor to its pullback
along `f`. -/
private theorem sheafι_app_conductorSheafToPushforward_app (U : Y.Opens)
    (t : Γ(f.conductor.sheaf, U)) :
    Scheme.Modules.Hom.app (f.conductor.comap f).sheafι (f ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app (conductorSheafToPushforward f) U t) =
      f.app U (Scheme.Modules.Hom.app f.conductor.sheafι U t) := by
  -- On sections over `U`, the map is `pullbackSheafHom` applied to the image of `t` under the
  -- unit of the adjunction.
  simp only [conductorSheafToPushforward, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app]
  -- The sections of `f_* M` over `U` are those of `M` over `f⁻¹ U` only by `rfl`
  -- (`Scheme.Modules.pushforward_obj_obj`), so `rw` cannot match `ConcreteCategory.comp_apply`
  -- or `pullbackSheafHom_app_unit_app` here; they are applied by unification instead.
  refine (congrArg _ (ConcreteCategory.comp_apply _ _ t)).trans ?_
  exact (congrArg _ (f.conductor.pullbackSheafHom_app_unit_app f U t)).trans
    ((f.conductor.comap f).sheafι_app_sectionMk _ _)

/-- Over an affine open `U`, the map `I ⟶ f_* J` is bijective on sections: `f.app U` is
injective, and carries the conductor `I(U)` onto the ambient conductor `J(f⁻¹ U)` of its
image. -/
private theorem bijective_conductorSheafToPushforward_app [IsSchemeTheoreticallyDominant f]
    (U : Y.affineOpens) :
    Function.Bijective (Scheme.Modules.Hom.app (conductorSheafToPushforward f) U) := by
  have key := sheafι_app_conductorSheafToPushforward_app f U
  refine ⟨fun t₁ t₂ h ↦ ?_, fun u ↦ ?_⟩
  · have h' := congrArg (Scheme.Modules.Hom.app (f.conductor.comap f).sheafι (f ⁻¹ᵁ U)) h
    rw [key, key] at h'
    exact f.conductor.sheafι_app_injective U (f.app_injective U h')
  · -- The section `u` is a function in the ambient conductor of the image of `Γ(Y, U)`.
    have hu : Scheme.Modules.Hom.app (f.conductor.comap f).sheafι (f ⁻¹ᵁ U) u ∈
        (f.app U).hom.range.conductor := by
      rw [← f.ideal_comap_conductor U,
        ← (f.conductor.comap f).sections_eq_ideal ⟨f ⁻¹ᵁ U, U.property.preimage f⟩]
      exact (f.conductor.comap f).sheafι_app_mem _ u
    obtain ⟨a, ha, ha'⟩ := (f.image_conductor_ideal U).symm.subset hu
    have haI : a ∈ f.conductor.sections U := by rwa [f.conductor.sections_eq_ideal U]
    refine ⟨f.conductor.sectionMk a haI, (f.conductor.comap f).sheafι_app_injective (f ⁻¹ᵁ U) ?_⟩
    rw [key, IdealSheafData.sheafι_app_sectionMk]
    exact ha'

/-- **The conductor ideal is a direct image.** For a finite scheme-theoretically dominant
morphism `f : X ⟶ Y`, the conductor ideal sheaf `I = f.conductor` of `Y`, as an `𝒪_Y`-module, is
isomorphic to the direct image `f_* J` of its inverse image `J = I.comap f`, by pulling back
functions along `f` (`AlgebraicGeometry.Scheme.Hom.conductorSheafIso_hom_comp`). -/
def conductorSheafIso [IsSchemeTheoreticallyDominant f] :
    f.conductor.sheaf ≅ (Scheme.Modules.pushforward f).obj (f.conductor.comap f).sheaf :=
  have : IsIso (conductorSheafToPushforward f) :=
    Scheme.Modules.Hom.isIso_of_bijective_app _ (U := fun U : Y.affineOpens ↦ (U : Y.Opens))
      (fun U ↦ U.property) (iSup_affineOpens_eq_top Y)
      (bijective_conductorSheafToPushforward_app f)
  asIso (conductorSheafToPushforward f)

/-- `conductorSheafIso` is compatible with the inclusions of the two conductor ideals into `𝒪_Y`
and `f_* 𝒪_X`, and pulling back functions along `f`. Since `f_*` of the inclusion of `J` is a
monomorphism, this characterizes it. -/
@[reassoc]
theorem conductorSheafIso_hom_comp [IsSchemeTheoreticallyDominant f] :
    f.conductorSheafIso.hom ≫
        (Scheme.Modules.pushforward f).map (f.conductor.comap f).sheafι =
      f.conductor.sheafι ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ by
    simp only [conductorSheafIso, asIso_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
    -- The left side is `sheafι_app_conductorSheafToPushforward_app` up to the `rfl` lemma
    -- `Scheme.Modules.pushforward_map_app`, which `simp` cannot use for the same reason as above.
    -- The right side is a composite in `SheafOfModules`, not in `Y.Modules`, so
    -- `Scheme.Modules.Hom.comp_app` does not apply; its sections map is `f.app U` after the
    -- inclusion, by `SheafOfModules.unitToPushforwardObjUnit_val_app_apply`.
    refine (sheafι_app_conductorSheafToPushforward_app f U t).trans ?_
    exact (SheafOfModules.unitToPushforwardObjUnit_val_app_apply f.toRingCatSheafHom _).symm

end Hom

namespace Hom

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  (f : Y ⟶ X) [IsFinite f] [IsModification f] [IsSchemeTheoreticallyDominant f]
  [f.IsOver (Spec (.of k))]

/-- **The global sections of the conductor cokernel.** Let `f : Y ⟶ X` be a finite
scheme-theoretically dominant modification over a field `k` of a Noetherian scheme `X` of
dimension at most one, locally of finite type over `k`, with `H⁰(Y, 𝒪_Y)` and `H¹(Y, 𝒪_Y)`
finite-dimensional. Let `C = V(f.conductor)` and `D = V(f.conductor.comap f)` be its conductor
subschemes, both finite over `k`, and `Q = coker(𝒪_X ⟶ f_* 𝒪_Y)`. Then
`dim_k Γ(X, Q) + dim_k Γ(C, 𝒪_C) = dim_k Γ(D, 𝒪_D)`, the dimensions of `Γ(C, 𝒪_C)` and
`Γ(D, 𝒪_D)` written as the ranks of `C` and `D` over `Spec k` at its point `s`. -/
theorem finrank_globalSections_cokernel_add_finrank_conductor (hX : topologicalKrullDim X ≤ 1)
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Y).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Y).obj 1)] (s : Spec (.of k)) :
    Module.finrank k
        Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules),
          ⊤) + (f.conductor.subschemeι ≫ X ↘ Spec (.of k)).finrank s =
      ((f.conductor.comap f).subschemeι ≫ Y ↘ Spec (.of k)).finrank s := by
  have := finiteDimensional_cohomology_trivial_of_isModification k hX f 0
  have := finiteDimensional_cohomology_trivial_of_isModification k hX f 1
  have := f.isFinite_conductor_subschemeι_comp hX (X ↘ Spec (.of k))
  have : IsFinite ((f.conductor.comap f).subschemeι ≫ Y ↘ Spec (.of k)) := by
    rw [← comp_over f (Spec (.of k))]
    exact f.isFinite_conductor_comap_subschemeι_comp hX (X ↘ Spec (.of k))
  -- `χ(Y, 𝒪_Y) = χ(X, 𝒪_X) + dim_k Γ(X, Q)`, `χ(X, I) = χ(X, 𝒪_X) - dim_k Γ(C, 𝒪_C)` and
  -- `χ(Y, J) = χ(Y, 𝒪_Y) - dim_k Γ(D, 𝒪_D)`.
  have hQ := eulerCharBelow_trivial_eq_add_of_isModification k hX f
  have hI := IdealSheafData.eulerCharBelow_sheaf k f.conductor s
  have hJ := IdealSheafData.eulerCharBelow_sheaf k (f.conductor.comap f) s
  -- `χ(X, I) = χ(X, f_* J) = χ(Y, J)`, since `I ≅ f_* J` and `f` is affine.
  have hIJ : eulerCharBelow k X f.conductor.sheaf 2 =
      eulerCharBelow k Y (f.conductor.comap f).sheaf 2 := by
    rw [eulerCharBelow_congr k f.conductorSheafIso 2, eulerCharBelow_two, eulerCharBelow_two,
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k (f.conductor.comap f).sheaf
        0).finrank_eq,
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k (f.conductor.comap f).sheaf
        1).finrank_eq]
  omega

end Hom

end AlgebraicGeometry.Scheme

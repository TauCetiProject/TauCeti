/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Pushforward
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.Pullback.Map

/-!
# The comparison for an acyclic direct image and connecting maps

For a morphism of schemes `f : X ⟶ Y` and a sheaf of modules `M` on `X` whose positive higher direct
images vanish, the isomorphism `Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` obtained from an injective resolution is
pullback along `f` followed by the counit `f^* f_* M ⟶ M`. So it commutes with the connecting maps
of a short exact sequence whose end terms also have this property, as quasi-coherent ones do if `f`
is affine (`Scheme.Hom.cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_cohomologyδ`).

## References

* R. Hartshorne, *Algebraic Geometry*, III, Exercises 4.1 and 8.1, for the isomorphism only.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If the positive higher direct images of `M` vanish, the comparison isomorphism
`Hⁿ(U, f_* M) ≅ Hⁿ(f⁻¹ U, M)` over an open `U` of `Y` is `f.cohomologyOnPushforwardMap M n U`. -/
theorem cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage_hom_app_apply (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) {n : ℕ} (U : Y.Opens)
    (x : cohomologyOn ((pushforward f).obj M) n U) :
    (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage f M hM n).hom.app (.op U) x =
      f.cohomologyOnPushforwardMap M n U x := by
  -- Both sides send the class of a section `s` of `f_* Pⁿ` over `U` to its class over `f⁻¹ U`.
  let P := injectiveResolution M
  let G := pushforward f ⋙ toSheaf Y
  let R := (G.mapHomologicalComplex _).obj P.cocomplex
  let R' := ((toSheaf X).mapHomologicalComplex _).obj P.cocomplex
  let adj := (Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  have hι := CochainComplex.map_augmentation_comp_d G P.ι_f_zero_comp_complex_d
  have hι' := P.exact₀.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have hR (q : ℕ) : R.ExactAt (q + 1) := (P.exactAt_map_of_rightAcyclic (pushforward f)
    ((Functor.rightAcyclic_iff _ _).2 hM) q).map (toSheaf Y)
  obtain ⟨s, hs, rfl⟩ := Sheaf.H'.resolutionClass_surjective (K := R) (G.map (P.ι.f 0)) hι hι' hR U
    (fun _ k ↦ subsingleton_cohomologyOn_succ_of_isFlasque ((pushforward f).obj _) k U) x
  refine (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage_hom_app_resolutionClass
    f M hM U s hs).trans (Eq.trans ?_
      (f.cohomologyOnPushforwardMap_eq_sheafAdjunctionContinuous_counit M n U _).symm)
  -- The triangle identity over `U`: `f_*` of the counit is by definition the counit over `f⁻¹ U`.
  exact ((Opens.map f.base).cohomologyPresheafFunctor_map_app_pullback_resolutionClass (R := R)
    ((NatTrans.mapHomologicalComplex adj.counit (.up ℕ)).app R') (𝟙 _) s hs
    ((congrArg _ (Functor.map_id_apply _ _ _)).trans ((Sheaf.comp_hom_app_apply _ _ s).symm.trans
      congr($(adj.right_triangle_components (R'.X n)).hom.app (op U) s)))
    (G.map (P.ι.f 0)) hι hι' hR _ _ _ _ (adj.counit.naturality ((toSheaf X).map (P.ι.f 0)))).symm

/-- If the positive higher direct images of `M` vanish, the comparison isomorphism
`Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` is the Leray edge map `f.lerayEdge M n`. -/
theorem cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_apply (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) {n : ℕ}
    (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIsoOfIsZeroHigherDirectImage f M hM n).hom x =
      f.lerayEdge M n x := by
  rw [cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom, ConcreteCategory.comp_apply]
  refine ((ConcreteCategory.comp_apply _ _ _).trans (congrArg (cohomologyOnTopIso M n).hom
    (f.cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage_hom_app_apply M hM ⊤ _))).trans ?_
  refine (f.cohomologyOnTopIso_hom_cohomologyOnPushforwardMap M n _).trans (congrArg _ ?_)
  exact Iso.inv_hom_id_apply (cohomologyOnTopIso ((pushforward f).obj M) n) x

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))] {S : ShortComplex X.Modules} (hS : S.ShortExact)
  (h₁ : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj S.X₁))
  (h₃ : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj S.X₃)) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)

/-- **The acyclic comparison commutes with connecting maps.** Let `S` be a short exact sequence of
modules on `X` such that the positive higher direct images of `S.X₁` and `S.X₃` vanish. Then `f_* S`
is short exact, and in every degree the isomorphisms `Hⁿ(Y, f_* S.Xᵢ) ≅ Hⁿ(X, S.Xᵢ)` for `i = 3, 1`
commute with the connecting maps of `f_* S` and `S`. -/
theorem cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_cohomologyδ
    (x : Cohomology ((pushforward f).obj S.X₃) n₀) :
    (f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage S.X₁ h₁ n₁).hom
        (cohomologyδ (hS.map_of_rightAcyclic ((Functor.rightAcyclic_iff _ _).2 h₁)) n₀ n₁ h x) =
      cohomologyδ hS n₀ n₁ h
        ((f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage S.X₃ h₃ n₀).hom x) := by
  rw [cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_apply,
    cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_apply]
  exact f.lerayEdge_cohomologyδ hS _ h x

variable [IsAffineHom f] [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent]

/-- For an affine morphism `f` and a quasi-coherent module `M`, the comparison isomorphism
`Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` is the Leray edge map `f.lerayEdge M n`. -/
theorem cohomologyPushforwardIsoOfIsAffineHom_hom_apply (M : X.Modules) [M.IsQuasicoherent]
    {n : ℕ} (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIsoOfIsAffineHom f M n).hom x = f.lerayEdge M n x := by
  rw [cohomologyPushforwardIsoOfIsAffineHom_eq,
    cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_apply]

/-- **The affine comparison commutes with connecting maps.** Let `f : X ⟶ Y` be an affine morphism
over `R` and `S` a short exact sequence of modules on `X` with `S.X₁` and `S.X₃` quasi-coherent.
Then `f_* S` is short exact, and in every degree the `R`-linear isomorphisms
`Hⁿ(Y, f_* S.Xᵢ) ≃ Hⁿ(X, S.Xᵢ)`, `i = 3, 1`, commute with the connecting maps of `f_* S` and `S`. -/
theorem cohomologyPushforwardBaseLinearEquivOfIsAffineHom_cohomologyδBaseLinear
    (x : Cohomology ((pushforward f).obj S.X₃) n₀) :
    haveI : S.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
    f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom R S.X₁ n₁
        (cohomologyδBaseLinear R Y (f.shortExact_pushforward_of_isAffineHom hS) n₀ n₁ h x) =
      cohomologyδBaseLinear R X hS n₀ n₁ h
        (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom R S.X₃ n₀ x) := by
  simpa only [cohomologyδBaseLinear_apply, cohomologyPushforwardIsoOfIsAffineHom_eq,
    cohomologyPushforwardBaseLinearEquivOfIsAffineHom_apply] using
      f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_cohomologyδ hS _ _ h x

/-- The inverse of the affine comparison commutes with connecting maps, under the hypotheses of
`cohomologyPushforwardBaseLinearEquivOfIsAffineHom_cohomologyδBaseLinear`. -/
theorem cohomologyPushforwardBaseLinearEquivOfIsAffineHom_symm_cohomologyδBaseLinear
    (x : Cohomology S.X₃ n₀) :
    haveI : S.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
    (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom R S.X₁ n₁).symm
        (cohomologyδBaseLinear R X hS n₀ n₁ h x) =
      cohomologyδBaseLinear R Y (f.shortExact_pushforward_of_isAffineHom hS) n₀ n₁ h
        ((f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom R S.X₃ n₀).symm x) := by
  refine (LinearEquiv.symm_apply_eq _).mpr (Eq.trans ?_
    (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom_cohomologyδBaseLinear R hS h _).symm)
  rw [LinearEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Hom

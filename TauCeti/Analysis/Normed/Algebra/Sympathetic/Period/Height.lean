/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Constant
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Period.Basic

/-!
# The period-valued height functor

Let `C` be a normed extension of `ℚ_p` whose closed unit ball is `p`-adically complete. For a
sympathetic Vector Space `W`, the *period-valued height* of `W` is the `B_dR(C)`-module
`h(W) = Hom_VS(W, B_dR)` of maps of Vector Spaces into `B_dR`
(`TauCeti.SympatheticVectorSpace.heightFunctor`), where `B_dR(C)` acts by multiplication on the
target (`TauCeti.SympatheticVectorSpace.bDeRhamLocalizedAction`). Precomposition makes `h` a
contravariant additive functor to `B_dR(C)`-modules. The maps are only `ℚ_p`-linear at each
sympathetic algebra; no `B_dR⁺`-linearity is imposed on them.

Composition with the inclusion `B_dR⁺ ⟶ B_dR` compares `h(W)` with the `B_dR⁺(C)`-module
`Hom_VS(W, B_dR⁺)` (`TauCeti.SympatheticVectorSpace.heightPlusToHeight`). The comparison is
injective, and it identifies `h(W)` with the localization of `Hom_VS(W, B_dR⁺)` at the elements
inverted in `B_dR(C)`, which is the base change `Hom_VS(W, B_dR⁺) ⊗_{B_dR⁺(C)} B_dR(C)`
(`isLocalizedModule_iff_isBaseChange`), exactly when every map `W ⟶ B_dR` lands in `B_dR⁺` after
multiplication by such an element, that is, has bounded target
(`TauCeti.SympatheticVectorSpace.isLocalizedModule_heightPlusToHeight_app_iff`).

When `C` is complete and algebraically closed, maps out of a constant Vector Space `V` are
determined at the point `C`, so `h(V) ≅ Hom_ℚ_p(V, B_dR(C))` as `B_dR(C)`-modules, naturally in `V`
(`TauCeti.SympatheticVectorSpace.heightConstLinearEquiv`), and `h(ℚ_p) ≅ B_dR(C)`
(`TauCeti.SympatheticVectorSpace.heightConstUnitLinearEquiv`). If `V` is finite-dimensional, every
map from `V` into `B_dR` has bounded target, so `h(V)` is the localization of `Hom_VS(V, B_dR⁺)`
(`TauCeti.SympatheticVectorSpace.isLocalizedModule_heightPlusToHeight_app_const`).

## Main definitions

* `TauCeti.SympatheticVectorSpace.heightFunctor`: `h(W) = Hom_VS(W, B_dR)` as a contravariant
  functor to `B_dR(C)`-modules.
* `TauCeti.SympatheticVectorSpace.heightPlusFunctor`: `Hom_VS(W, B_dR⁺)` as a contravariant functor
  to `B_dR⁺(C)`-modules.
* `TauCeti.SympatheticVectorSpace.heightPlusToHeight`: the natural `B_dR⁺(C)`-linear comparison
  `Hom_VS(W, B_dR⁺) → h(W)`.
* `TauCeti.SympatheticVectorSpace.heightConstLinearEquiv`: `h(V) ≃ Hom_ℚ_p(V, B_dR(C))` for a
  constant Vector Space `V`.
* `TauCeti.SympatheticVectorSpace.heightConstUnitLinearEquiv`: `h(ℚ_p) ≃ B_dR(C)`.

## Main results

* `TauCeti.SympatheticVectorSpace.isZero_heightFunctor_obj`: `h(0) = 0`.
* `TauCeti.SympatheticVectorSpace.heightPlusToHeight_app_injective`: the comparison
  `Hom_VS(W, B_dR⁺) → h(W)` is injective.
* `TauCeti.SympatheticVectorSpace.isLocalizedModule_heightPlusToHeight_app_iff`: the comparison is a
  localization exactly when every map `W ⟶ B_dR` has bounded target.
* `TauCeti.SympatheticVectorSpace.heightConstLinearEquiv_heightFunctor_map`: the identification
  `h(V) ≃ Hom_ℚ_p(V, B_dR(C))` is natural in `V`.
* `TauCeti.SympatheticVectorSpace.isLocalizedModule_heightPlusToHeight_app_const`: for a
  finite-dimensional constant `V`, the comparison is a localization.

## References

* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.3 and Corollary 3.18.
-/

public section

universe u v

open CategoryTheory Opposite TauCeti.Huber TauCeti.Perfectoid

namespace TauCeti.SympatheticVectorSpace

open SympatheticAlgebra

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (Ideal.span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)]

section Height

-- The body is exposed: the elements of `h(W)` are the maps `W ⟶ B_dR` themselves.
variable (p C) in
/-- **The period-valued height functor** `h(W) = Hom_VS(W, B_dR)`: the maps of sympathetic Vector
Spaces from `W` into `B_dR`, a `B_dR(C)`-module by multiplication on the target, contravariant in
`W` by precomposition. -/
@[expose] noncomputable def heightFunctor :
    (SympatheticVectorSpace.{u, v} p C)ᵒᵖ ⥤ ModuleCat (BDeRham (powerBoundedSubring C) p) :=
  preadditiveYonedaObj (bDeRham p C) ⋙ ModuleCat.restrictScalars (bDeRhamLocalizedAction p C)

/-- `h` acts on morphisms by precomposition. -/
@[simp]
theorem heightFunctor_map_hom_apply {W W' : SympatheticVectorSpace.{u, v} p C} (f : W' ⟶ W)
    (g : (heightFunctor p C).obj (op W)) :
    ((heightFunctor p C).map f.op).hom g = f ≫ g :=
  (rfl)

/-- `B_dR(C)` acts on `h(W)` by multiplication on the target. -/
theorem heightFunctor_smul_def {W : SympatheticVectorSpace.{u, v} p C}
    (b : BDeRham (powerBoundedSubring C) p) (g : (heightFunctor p C).obj (op W)) :
    b • g = g ≫ (bDeRhamLocalizedAction p C b).asHom :=
  (rfl)

instance : (heightFunctor.{u, v} p C).Additive := by
  dsimp only [heightFunctor]
  infer_instance

/-- `h(W) = 0` for zero `W`. -/
theorem isZero_heightFunctor_obj {W : SympatheticVectorSpace.{u, v} p C} (hW : Limits.IsZero W) :
    Limits.IsZero ((heightFunctor p C).obj (op W)) :=
  (heightFunctor p C).map_isZero hW.op

end Height

section Plus

-- The body is exposed: the elements of `Hom_VS(W, B_dR⁺)` are the maps `W ⟶ B_dR⁺` themselves.
variable (p C) in
/-- **Maps into `B_dR⁺`**: `Hom_VS(W, B_dR⁺)`, a `B_dR⁺(C)`-module by multiplication on the target,
contravariant in `W` by precomposition. -/
@[expose] noncomputable def heightPlusFunctor :
    (SympatheticVectorSpace.{u, v} p C)ᵒᵖ ⥤ ModuleCat (BDeRhamPlus (powerBoundedSubring C) p) :=
  preadditiveYonedaObj (bDeRhamPlus p C) ⋙ ModuleCat.restrictScalars (bDeRhamPlusAction p C)

/-- `Hom_VS(-, B_dR⁺)` acts on morphisms by precomposition. -/
@[simp]
theorem heightPlusFunctor_map_hom_apply {W W' : SympatheticVectorSpace.{u, v} p C} (f : W' ⟶ W)
    (g : (heightPlusFunctor p C).obj (op W)) :
    ((heightPlusFunctor p C).map f.op).hom g = f ≫ g :=
  (rfl)

/-- `B_dR⁺(C)` acts on `Hom_VS(W, B_dR⁺)` by multiplication on the target. -/
theorem heightPlusFunctor_smul_def {W : SympatheticVectorSpace.{u, v} p C}
    (b : BDeRhamPlus (powerBoundedSubring C) p) (g : (heightPlusFunctor p C).obj (op W)) :
    b • g = g ≫ (bDeRhamPlusAction p C b).asHom :=
  (rfl)

instance : (heightPlusFunctor.{u, v} p C).Additive := by
  dsimp only [heightPlusFunctor]
  infer_instance

variable (p C) in
/-- **The positive-target comparison** `Hom_VS(W, B_dR⁺) → h(W)`: composition with the inclusion
`B_dR⁺ ⟶ B_dR`, a natural `B_dR⁺(C)`-linear map. -/
noncomputable def heightPlusToHeight :
    heightPlusFunctor.{u, v} p C ⟶ heightFunctor p C ⋙ ModuleCat.restrictScalars
      (algebraMap (BDeRhamPlus (powerBoundedSubring C) p) (BDeRham (powerBoundedSubring C) p)) where
  app W := ModuleCat.ofHom (X := (heightPlusFunctor p C).obj W)
    (Y := (heightFunctor p C ⋙ ModuleCat.restrictScalars (algebraMap
      (BDeRhamPlus (powerBoundedSubring C) p) (BDeRham (powerBoundedSubring C) p))).obj W)
    { toFun g := (g : W.unop ⟶ bDeRhamPlus p C) ≫ bDeRhamPlusToBDeRham p C
      map_add' g g' := Preadditive.add_comp _ _ _ g g' _
      map_smul' b g := by
        have key (g' : W.unop ⟶ bDeRhamPlus p C) :
            (g' ≫ (bDeRhamPlusAction p C b).asHom) ≫ bDeRhamPlusToBDeRham p C =
              (g' ≫ bDeRhamPlusToBDeRham p C) ≫
                (bDeRhamLocalizedAction p C (algebraMap _ _ b)).asHom := by
          rw [bDeRhamLocalizedAction_algebraMap, Category.assoc, Category.assoc,
            bDeRhamPlusAction_comp_toBDeRham]
        -- `key g` is the goal after unfolding both scalar actions: `b • g` by
        -- `heightPlusFunctor_smul_def`, and `b • (g ≫ _)` by `ModuleCat.restrictScalars.smul_def`
        -- followed by `heightFunctor_smul_def`. All three hold by `rfl`, but they cannot be used
        -- with `rw`/`simp`: this structure-field goal is not type-correct at instance
        -- transparency, so their patterns do not match it.
        exact key g }
  naturality W W' f := ModuleCat.hom_ext <| LinearMap.ext fun g ↦
    (Category.assoc f.unop (g : W.unop ⟶ bDeRhamPlus p C) (bDeRhamPlusToBDeRham p C)).symm

/-- The positive-target comparison is composition with `B_dR⁺ ⟶ B_dR`. -/
@[simp]
theorem heightPlusToHeight_app_hom_apply {W : SympatheticVectorSpace.{u, v} p C}
    (g : (heightPlusFunctor p C).obj (op W)) :
    dsimp% ((heightPlusToHeight p C).app (op W)).hom g = g ≫ bDeRhamPlusToBDeRham p C :=
  (rfl)

/-- The positive-target comparison `Hom_VS(W, B_dR⁺) → h(W)` is injective. -/
theorem heightPlusToHeight_app_injective (W : (SympatheticVectorSpace.{u, v} p C)ᵒᵖ) :
    Function.Injective ((heightPlusToHeight p C).app W).hom := fun _ _ h ↦
  (cancel_mono (bDeRhamPlusToBDeRham p C)).mp h

/-- **`h(W)` is the localization of `Hom_VS(W, B_dR⁺)` exactly when every map into `B_dR` has
bounded target**: the comparison `Hom_VS(W, B_dR⁺) → h(W)` exhibits `h(W)` as the localization of
`Hom_VS(W, B_dR⁺)` at the elements inverted in `B_dR(C)` if and only if every map `f : W ⟶ B_dR`
becomes a map into `B_dR⁺` after multiplication by one of these elements. -/
theorem isLocalizedModule_heightPlusToHeight_app_iff {W : SympatheticVectorSpace.{u, v} p C} :
    IsLocalizedModule (bDeRhamSubmonoid (powerBoundedSubring C) p)
        ((heightPlusToHeight p C).app (op W)).hom ↔
      ∀ f : W ⟶ bDeRham p C, ∃ s ∈ bDeRhamSubmonoid (powerBoundedSubring C) p,
        ∃ g : W ⟶ bDeRhamPlus p C,
          g ≫ bDeRhamPlusToBDeRham p C = f ≫ (bDeRhamAction p C s).asHom := by
  -- `s ∈ B_dR⁺(C)` acts on `h(W)` through its image in `B_dR(C)`.
  have hsmul (s : BDeRhamPlus (powerBoundedSubring C) p)
      (f : (heightFunctor p C ⋙ ModuleCat.restrictScalars (algebraMap
        (BDeRhamPlus (powerBoundedSubring C) p) (BDeRham (powerBoundedSubring C) p))).obj (op W)) :
      s • f = f ≫ (bDeRhamAction p C s).asHom := by
    rw [ModuleCat.restrictScalars.smul_def, heightFunctor_smul_def,
      bDeRhamLocalizedAction_algebraMap]
  refine ⟨fun h f ↦ ?_, fun h ↦ ⟨fun s ↦ ?_, fun f ↦ ?_, fun {g g'} e ↦
    ⟨1, by rw [heightPlusToHeight_app_injective _ e]⟩⟩⟩
  · obtain ⟨⟨g, s⟩, hs⟩ := IsLocalizedModule.surj (bDeRhamSubmonoid (powerBoundedSubring C) p)
      ((heightPlusToHeight p C).app (op W)).hom f
    exact ⟨s, s.property, g, hs.symm.trans (hsmul s f)⟩
  · rw [Module.End.isUnit_iff]
    -- `s` acts on `h(W)` through its image in `B_dR(C)`, which is a unit.
    exact (IsLocalization.map_units (BDeRham (powerBoundedSubring C) p) s).smul_bijective
      (β := (heightFunctor p C).obj (op W))
  · obtain ⟨s, hs, g, hg⟩ := h f
    exact ⟨(g, ⟨s, hs⟩), (hsmul s f).trans hg.symm⟩

end Plus

section Constant

variable [CompleteSpace C] [IsAlgClosed C]

variable (p C) in
/-- **`h(V) = Hom_ℚ_p(V, B_dR(C))` for a constant Vector Space `V`**: restriction to the point `C`
identifies maps of Vector Spaces from the constant `V` into `B_dR` with `ℚ_p`-linear maps
`V → B_dR(C)`, compatibly with the action of `B_dR(C)`. -/
noncomputable def heightConstLinearEquiv (V : ModuleCat.{u} ℚ_[p]) :
    (heightFunctor.{u, u} p C).obj (op ((Functor.const _).obj V)) ≃ₗ[
      BDeRham (powerBoundedSubring C) p] (V →ₗ[ℚ_[p]] BDeRham (powerBoundedSubring C) p) where
  __ := constHomLinearEquiv p C V (bDeRham p C)
  map_smul' b f := by
    have key (g : (Functor.const _).obj V ⟶ bDeRham p C) :
        constHomLinearEquiv p C V _ (g ≫ (bDeRhamLocalizedAction p C b).asHom) =
          b • constHomLinearEquiv p C V _ g := by
      ext x
      rw [constHomLinearEquiv_apply, constHomLinearEquiv_apply]
      simp
    -- `key f` is the goal after unfolding `b • f` by `heightFunctor_smul_def`, which holds by
    -- `rfl`. Rewriting this structure-field goal with it leaves a term that is not type-correct
    -- at instance transparency, on which `constHomLinearEquiv_apply` then fails to match.
    exact key f

/-- `TauCeti.SympatheticVectorSpace.heightConstLinearEquiv` takes a map to its component over the
point. -/
@[simp]
theorem heightConstLinearEquiv_apply {V : ModuleCat.{u} ℚ_[p]}
    (f : (heightFunctor.{u, u} p C).obj (op ((Functor.const _).obj V))) :
    heightConstLinearEquiv p C V f =
      (NatTrans.app (F := (Functor.const _).obj V) (G := bDeRham p C) f (point p C)).hom :=
  constHomLinearEquiv_apply f

/-- The inverse of `TauCeti.SympatheticVectorSpace.heightConstLinearEquiv` transports
`g : V → B_dR(C)` to `Λ` along `B_dR(C) → B_dR(Λ)`. -/
@[simp]
theorem heightConstLinearEquiv_symm_apply_app_hom_apply {V : ModuleCat.{u} ℚ_[p]}
    (g : V →ₗ[ℚ_[p]] BDeRham (powerBoundedSubring C) p) (Λ : SympatheticAlgebra.{u, u} p C)
    (x : V) :
    dsimp% (NatTrans.app (F := (Functor.const _).obj V) (G := bDeRham p C)
        ((heightConstLinearEquiv p C V).symm g) Λ).hom x =
      bDeRhamMap p (powerBoundedAlgebraMap Λ)
        (map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap Λ) (g x) := by
  -- Retype `g` with target `B_dR` over the point, as `constHomLinearEquiv` expects; unifying the
  -- two targets inside the lemma below is expensive.
  let g' : V →ₗ[ℚ_[p]] (bDeRham.{u, u} p C).obj (point p C) := g
  have h := congr(($(constHomLinearEquiv_symm_apply_app (F := bDeRham p C) g' Λ)).hom x)
  refine h.trans ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    AlgHom.toLinearMap_apply, bDeRhamMapₐ_apply]
  -- The map `C° → Λ°` out of the point is the structure map.
  congr 2
  -- Instance search sees through `point p C` to `C`, which carries no `IsTateRing` instance.
  let := isTateRing_of_normedAlgebra_padic (point p C)
  exact RingHom.ext fun y ↦ Subtype.ext <| (coe_powerBoundedMap _ y).trans <|
    (isInitialPoint_to_hom_apply Λ y).trans (coe_powerBoundedAlgebraMap Λ y).symm

/-- `TauCeti.SympatheticVectorSpace.heightConstLinearEquiv` is natural in the constant Vector Space:
under it, `h` of the constant map at `u : V ⟶ V'` is precomposition with `u`. -/
theorem heightConstLinearEquiv_heightFunctor_map {V V' : ModuleCat.{u} ℚ_[p]} (u : V ⟶ V')
    (g : (heightFunctor.{u, u} p C).obj (op ((Functor.const _).obj V'))) :
    heightConstLinearEquiv p C V
        (((heightFunctor p C).map ((Functor.const (SympatheticAlgebra.{u, u} p C)).map u).op).hom
          g) =
      heightConstLinearEquiv p C V' g ∘ₗ u.hom := by
  ext x
  rw [heightConstLinearEquiv_apply, heightConstLinearEquiv_apply, heightFunctor_map_hom_apply]
  rfl

variable (p C) in
/-- **`h(ℚ_p) = B_dR(C)`**: a map of Vector Spaces from the constant `ℚ_p` (lifted to the universe
of `B_dR`) into `B_dR` is determined by the image of `1` over the point, compatibly with the action
of `B_dR(C)`. -/
noncomputable def heightConstUnitLinearEquiv :
    (heightFunctor.{u, u} p C).obj
        (op ((Functor.const _).obj (ModuleCat.of ℚ_[p] (ULift.{u} ℚ_[p])))) ≃ₗ[
          BDeRham (powerBoundedSubring C) p] BDeRham (powerBoundedSubring C) p :=
  heightConstLinearEquiv p C _ ≪≫ₗ LinearEquiv.congrLeft _ _ ULift.moduleEquiv ≪≫ₗ
    LinearMap.ringLmapEquivSelf ℚ_[p] _ _

/-- `TauCeti.SympatheticVectorSpace.heightConstUnitLinearEquiv` evaluates the component over the
point at `1`. -/
@[simp]
theorem heightConstUnitLinearEquiv_apply
    (f : (heightFunctor.{u, u} p C).obj
      (op ((Functor.const _).obj (ModuleCat.of ℚ_[p] (ULift.{u} ℚ_[p]))))) :
    heightConstUnitLinearEquiv p C f =
      (NatTrans.app (F := (Functor.const _).obj (ModuleCat.of ℚ_[p] (ULift.{u} ℚ_[p])))
        (G := bDeRham p C) f (point p C)).hom (ULift.up 1) := by
  rw [heightConstUnitLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    heightConstLinearEquiv_apply]
  simp

/-- The inverse of `TauCeti.SympatheticVectorSpace.heightConstUnitLinearEquiv` sends `b : B_dR(C)`
to the map whose component over `Λ` sends `r` to `r` times the image of `b` in `B_dR(Λ)`. -/
@[simp]
theorem heightConstUnitLinearEquiv_symm_apply_app_hom_apply
    (b : BDeRham (powerBoundedSubring C) p) (Λ : SympatheticAlgebra.{u, u} p C)
    (r : ULift.{u} ℚ_[p]) :
    dsimp% (NatTrans.app (F := (Functor.const _).obj (ModuleCat.of ℚ_[p] (ULift.{u} ℚ_[p])))
        (G := bDeRham p C) ((heightConstUnitLinearEquiv p C).symm b) Λ).hom r =
      r.down • bDeRhamMap p (powerBoundedAlgebraMap Λ)
        (map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap Λ) b := by
  rw [heightConstUnitLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    heightConstLinearEquiv_symm_apply_app_hom_apply]
  simp

omit [CompleteSpace C] in
/-- **For a finite-dimensional constant Vector Space `V`, `h(V)` is the localization of
`Hom_VS(V, B_dR⁺)`**: every map from `V` into `B_dR` has bounded target, so
`TauCeti.SympatheticVectorSpace.isLocalizedModule_heightPlusToHeight_app_iff` applies. -/
theorem isLocalizedModule_heightPlusToHeight_app_const (V : ModuleCat.{u} ℚ_[p])
    [Module.Finite ℚ_[p] V] :
    IsLocalizedModule (bDeRhamSubmonoid (powerBoundedSubring C) p)
      ((heightPlusToHeight.{u, u} p C).app (op ((Functor.const _).obj V))).hom := by
  refine isLocalizedModule_heightPlusToHeight_app_iff.mpr fun f ↦ ?_
  -- With no sympathetic algebra there is nothing to check; with one, `C` is complete.
  obtain _ | hΛ := isEmpty_or_nonempty (SympatheticAlgebra.{u, u} p C)
  · exact ⟨1, one_mem _, 0, NatTrans.ext <| funext isEmptyElim⟩
  have := hΛ.some.completeSpace_base
  let b := Module.finBasis ℚ_[p] V
  -- Clear the denominators of the values of `f` over the point on a basis of `V`.
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples
    (bDeRhamSubmonoid (powerBoundedSubring C) p) Finset.univ
    fun i ↦ heightConstLinearEquiv p C V f (b i)
  choose a ha using fun i ↦ hs i (Finset.mem_univ i)
  -- Retype the numerators with target `B_dR⁺` over the point, as
  -- `TauCeti.SympatheticVectorSpace.constHomLinearEquiv` expects.
  let ψ : V →ₗ[ℚ_[p]] (bDeRhamPlus.{u, u} p C).obj (point p C) := b.constr ℚ_[p] a
  refine ⟨s, s.property, (constHomLinearEquiv p C V (bDeRhamPlus p C)).symm ψ, ?_⟩
  apply (constHomLinearEquiv p C V (bDeRham p C)).injective
  refine b.ext fun i ↦ ?_
  have hψ :
      (((constHomLinearEquiv p C V (bDeRhamPlus p C)).symm ψ).app (point p C)).hom = ψ := by
    rw [← constHomLinearEquiv_apply, LinearEquiv.apply_symm_apply]
  -- `heightConstLinearEquiv_apply` itself does not fire on `f`, which is typed as a morphism.
  have hf : heightConstLinearEquiv p C V f = (f.app (point p C)).hom :=
    constHomLinearEquiv_apply f
  rw [constHomLinearEquiv_apply, constHomLinearEquiv_apply]
  simp [hψ, ψ, ha, Algebra.smul_def, hf]

end Constant

end TauCeti.SympatheticVectorSpace

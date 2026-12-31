/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Cover
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.CategoryTheory.Monoidal.Limits
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Skyscraper
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor

/-!
# Pullback of K-flat complexes of sheaves of modules

Let `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` be a morphism of ringed spaces. The functor `f^*` on sheaves
of modules is only right exact, so in general it does not preserve acyclic complexes. It does send
acyclic K-flat complexes to acyclic complexes, without any flatness of `(f, φ)` or boundedness of
the complexes (`TauCeti.SheafOfModules.acyclic_mapHomologicalComplex_pullback_of_isKFlat`). Hence
it sends quasi-isomorphisms between K-flat complexes to quasi-isomorphisms
(`TauCeti.SheafOfModules.quasiIso_mapHomologicalComplex_pullback_of_isKFlat`), which is what allows
the left derived functor of `f^*` to be computed from K-flat resolutions.

The pullback of the canonical cover of a sheaf of modules by free module sheaves on opens is again
flat (`TauCeti.SheafOfModules.preservesFiniteLimits_tensorLeft_pullback_freeYonedaCover`), since
it is a coproduct of free module sheaves on opens. Hence `f^*` sends the cellular K-flat
resolution built from these covers to a K-flat complex: every complex has a K-flat resolution
whose pullback is K-flat
(`TauCeti.SheafOfModules.exists_quasiIso_isKFlat_mapHomologicalComplex_pullback`). This is what
makes derived pullbacks compose.

Exactness of `f^* K` is checked on the stalk at each point `y` of `Y`. For an `𝒪_X`-module `G`,
that stalk is `(f^* G)_y ≅ 𝒪_{Y,y} ⊗ G_{f(y)} ≅ (N ⊗ G)_{f(y)}`, naturally in `G`, where `N` is the
skyscraper sheaf on `X` at `f y` with value `𝒪_{Y,y}`. If `K` is acyclic and K-flat, then `N ⊗ K`
is acyclic, and so are its stalks.

An acyclic complex which is not K-flat can have a pullback which is not acyclic. The pullback of
the acyclic complex `0 → ℤ → ℤ → ℤ/2 → 0` on `Spec ℤ`, whose first map is multiplication by `2`, to
the closed point `Spec 𝔽₂` is `0 → 𝔽₂ → 𝔽₂ → 𝔽₂ → 0` with first map zero.

## References

* J. Lipman, *Notes on derived functors and Grothendieck duality*, in *Foundations of Grothendieck
  duality for diagrams of schemes*, Lecture Notes in Math. 1960, Springer (2009). §3.1 states that
  pullback takes exact q-flat (that is, K-flat) complexes to exact complexes.
* [Stacks Project, Lemma 20.27.1](https://stacks.math.columbia.edu/tag/06YJ). Its proof shows that
  pullback takes quasi-isomorphisms between K-flat complexes to quasi-isomorphisms.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace
open SheafOfModules (toSheaf)

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- The skyscraper sheaf on `X` at `f y` with value the stalk `𝒪_{Y,y}`. -/
private abbrev stalkSkyscraper (y : Y) : SheafOfModules.{u} (ringCatSheaf 𝒪X) :=
  letI := stalkAlgebra φ y
  skyscraper 𝒪X (f y) ↑(TopCat.Presheaf.stalk 𝒪Y.obj y)

/-- The identification `(N ⊗ G)_{f(y)} ≃ 𝒪_{Y,y} ⊗ G_{f(y)} ≃ (f^* G)_y`, where `N` is the
skyscraper sheaf at `f y` with value `𝒪_{Y,y}`. -/
private def stalkSkyscraperTensorEquiv (y : Y) (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) :
    ↑(TopCat.Presheaf.stalk (stalkSkyscraper φ y ⊗ G).val.presheaf (f y)) ≃+
      ↑(TopCat.Presheaf.stalk ((SheafOfModules.pullback φ).obj G).val.presheaf y) :=
  letI := stalkAlgebra φ y
  (tensorSkyscraperStalkEquiv (f y) _ G).toAddEquiv.trans (pullbackStalkEquiv φ G y).toAddEquiv

/-- The identification `(N ⊗ G)_{f(y)} ≃ (f^* G)_y` is natural in `G`. -/
private lemma stalkSkyscraperTensorEquiv_naturality (y : Y)
    {G G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)} (g : G ⟶ G')
    (s : ↑(TopCat.Presheaf.stalk (stalkSkyscraper φ y ⊗ G).val.presheaf (f y))) :
    stalkSkyscraperTensorEquiv φ y G' (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y)
        (stalkSkyscraper φ y ◁ g).val s) =
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y ((SheafOfModules.pullback φ).map g).val
        (stalkSkyscraperTensorEquiv φ y G s) := by
  let := stalkAlgebra φ y
  let e (G) := tensorSkyscraperStalkEquiv (R := 𝒪X) (f y) ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) G
  obtain ⟨t, rfl⟩ := (e G).symm.surjective s
  -- By definition, `stalkSkyscraperTensorEquiv` is `e` followed by `pullbackStalkEquiv`.
  have he (G) (t) : stalkSkyscraperTensorEquiv φ y G ((e G).symm t) = pullbackStalkEquiv φ G y t :=
    congrArg (pullbackStalkEquiv φ G y) ((e G).apply_symm_apply t)
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul a m =>
    rw [stalkMapCommRing_tensorSkyscraperStalkEquiv_symm_tmul, he, he]
    exact pullbackStalkEquiv_naturality_apply φ G y g a m

/-- The natural isomorphism `(N ⊗ G)_{f(y)} ≅ (f^* G)_y` of functors from `𝒪_X`-modules `G` to
abelian groups, where `N` is the skyscraper sheaf at `f y` with value `𝒪_{Y,y}`. -/
private def tensorLeftStalkIso (y : Y) :
    (tensorLeft (stalkSkyscraper φ y) ⋙ toSheaf _) ⋙
        TopCat.Sheaf.forget AddCommGrpCat X ⋙ TopCat.Presheaf.stalkFunctor _ (f y) ≅
      (SheafOfModules.pullback φ ⋙ toSheaf _) ⋙
        TopCat.Sheaf.forget AddCommGrpCat Y ⋙ TopCat.Presheaf.stalkFunctor _ y :=
  NatIso.ofComponents (fun G ↦ (stalkSkyscraperTensorEquiv φ y G).toAddCommGrpIso) fun g ↦ by
    ext s
    have h := stalkSkyscraperTensorEquiv_naturality φ y g s
    rw [PresheafOfModules.coe_stalkMapCommRing, PresheafOfModules.coe_stalkMapCommRing] at h
    -- By definition, `(toSheaf _).map g` has underlying presheaf map
    -- `(PresheafOfModules.toPresheaf _).map g.val`.
    exact h

/-- **Pullback of acyclic K-flat complexes.** For every morphism of ringed spaces `(f, φ)`, the
functor `f^*` sends acyclic K-flat complexes of sheaves of modules to acyclic complexes
(Lipman, *Notes on derived functors and Grothendieck duality*, §3.1). -/
theorem acyclic_mapHomologicalComplex_pullback_of_isKFlat
    {K : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ} [K.IsKFlat] (hK : K.Acyclic) :
    (((SheafOfModules.pullback φ).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  intro n
  rw [Functor.mapHomologicalComplex_obj_exactAt_iff,
    ← ShortComplex.exact_map_iff_of_faithful _ (toSheaf _),
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro y
  -- The complex `N ⊗ K` is acyclic, and its stalk at `f y` is the stalk of `f^* K` at `y`.
  have h := CochainComplex.acyclic_mapHomologicalComplex_tensorLeft_of_isKFlat
    (stalkSkyscraper φ y) hK n
  rw [Functor.mapHomologicalComplex_obj_exactAt_iff] at h
  exact ShortComplex.exact_of_iso ((K.sc n).mapNatIso (tensorLeftStalkIso φ y))
    ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).1 (h.map (toSheaf _)) (f y))

/-- **Pullback of quasi-isomorphisms between K-flat complexes.** For every morphism of ringed spaces
`(f, φ)`, the functor `f^*` sends quasi-isomorphisms between K-flat complexes of sheaves of modules
to quasi-isomorphisms (Stacks Project, Tag 06YJ, in the proof). -/
instance quasiIso_mapHomologicalComplex_pullback_of_isKFlat
    {K L : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ} [K.IsKFlat] [L.IsKFlat]
    (g : K ⟶ L) [QuasiIso g] :
    QuasiIso (((SheafOfModules.pullback φ).mapHomologicalComplex (.up ℤ)).map g) := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  exact fun n ↦ (acyclic_mapHomologicalComplex_pullback_of_isKFlat φ
    ((CochainComplex.quasiIso_iff_acyclic_mappingCone g).1 inferInstance) n).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso g _)

/-- The pullback of the free cover of a sheaf of modules is flat. -/
instance preservesFiniteLimits_tensorLeft_pullback_freeYonedaCover
    (M : SheafOfModules.{u} (ringCatSheaf 𝒪X)) :
    Limits.PreservesFiniteLimits
      (tensorLeft ((SheafOfModules.pullback φ).obj M.freeYonedaCover)) :=
  (Limits.isColimitOfPreserves (SheafOfModules.pullback φ)
    (Limits.coproductIsCoproduct _)).preservesFiniteLimits_tensorLeft
      fun s ↦ Limits.preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso
        (SheafOfModules.pullbackFreeYonedaIso φ s.as.1).symm)

/-- **K-flat resolutions with K-flat pullback.** For every morphism of ringed spaces `(f, φ)`, every
cochain complex `K` of sheaves of modules on `X` receives a quasi-isomorphism from a K-flat complex
`P` whose pullback `f^* P` is again K-flat. One may take for `P` the cellular K-flat resolution
built from the free covers `SheafOfModules.freeYonedaCover`, whose pullbacks are flat. -/
theorem exists_quasiIso_isKFlat_mapHomologicalComplex_pullback
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) :
    ∃ (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) (π : P ⟶ K) (_ : QuasiIso π)
      (_ : P.IsKFlat), CochainComplex.IsKFlat
        (((SheafOfModules.pullback φ).mapHomologicalComplex (.up ℤ)).obj P) :=
  ⟨_, CochainComplex.kFlatResolution.π _ SheafOfModules.freeYonedaCoverπ K, inferInstance,
    CochainComplex.isKFlat_kFlatResolution _ _ K,
    (SheafOfModules.pullback φ).isKFlat_map_kFlatResolution _ _ K⟩

end SheafOfModules

end

end TauCeti

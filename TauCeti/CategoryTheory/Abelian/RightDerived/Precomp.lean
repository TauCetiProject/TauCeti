/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.AcyclicResolution

/-!
# Right derived functors of a composite with an exact functor

Let `H : C ⥤ C'` be an exact functor between abelian categories and `G : C' ⥤ D` an additive
functor, and let `P` be a class of objects of `C'` adapted to `G` in the sense of
`CategoryTheory.Functor.rightDerivedObjIsoOfResolution`: it contains the injective objects, it is
closed under cokernels of monomorphisms between its objects, and `G` is exact on its short exact
sequences. If `H` sends injective objects into `P`, then `H` sends an injective resolution of `X`
to a `P`-resolution of `H.obj X`, which computes `RⁿG (H X)`. Hence for every additive `F` with
`F ≅ H ⋙ G`,

`RⁿF ≅ H ⋙ RⁿG`

(`CategoryTheory.Functor.rightDerivedPrecompIsoOfAdapted`). This is the degenerate case, for an
exact `H`, of the Grothendieck spectral sequence `RᵖG (RᵠH X) ⇒ R^{p+q}(H ⋙ G) X`. When `H` also
preserves injective objects, `CategoryTheory.Functor.rightDerivedPrecompIso` gives such an
isomorphism without an adapted class. The typical application is a functor `H` which does not
preserve injective objects but sends them to acyclic objects, such as the functor `M ↦ M~` from
modules over a Noetherian ring `A` to sheaves on `Spec A`, which sends injective modules to
flasque sheaves.

## Main declarations

* `CategoryTheory.Functor.rightDerivedPrecompIsoOfAdapted`: the natural isomorphism
  `RⁿF ≅ H ⋙ RⁿG`.
* `CategoryTheory.Functor.rightDerivedPrecompIsoOfAdapted_hom_app_comp`: its component at `X`,
  computed through any injective resolution `I` of `X`: followed by the computation of
  `RⁿG (H X)` by the resolution `H(I)`, it is the computation of `RⁿF X` by `I` followed by the
  map induced by `F ≅ H ⋙ G` on `F(I)`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, §5.8 (the Grothendieck spectral sequence).
-/

public section

noncomputable section

open CategoryTheory Limits CochainComplex

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {C' : Type u₂} [Category.{v₂} C'] [Abelian C']
  (H : C ⥤ C') [H.Additive]

variable [H.PreservesHomology]

variable [HasInjectiveResolutions C] [EnoughInjectives C']
  {D : Type u₃} [Category.{v₃} D] [Abelian D]
  (G : C' ⥤ D) [G.Additive] (P : ObjectProperty C') [P.IsClosedUnderIsomorphisms]
  (hinj : ∀ Y : C', Injective Y → P Y)
  (hP : ∀ S : ShortComplex C', S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
  (hG : ∀ S : ShortComplex C', S.ShortExact → P S.X₁ → P S.X₂ → (S.map G).ShortExact)
  (hH : ∀ Y : C, Injective Y → P (H.obj Y))
  (F : C ⥤ D) [F.Additive] (e : F ≅ H ⋙ G)

/-- The component at `X` of `rightDerivedPrecompIsoOfAdapted`, computed through the injective
resolution `I` of `X`. -/
private def rightDerivedPrecompObjIso {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (F.rightDerived n).obj X ≅ (G.rightDerived n).obj (H.obj X) :=
  I.isoRightDerivedObj F n ≪≫
    HomologicalComplex.homologyMapIso ((NatIso.mapHomologicalComplex e _).app I.cocomplex) n ≪≫
    (G.rightDerivedObjIsoOfResolution P hinj hP hG (H.mapResolutionι I)
      (fun n ↦ hH _ (I.injective n)) n).symm

/-- `rightDerivedPrecompObjIso` is natural with respect to any morphism of injective resolutions
`φ : I ⟶ J` lifting `f : X ⟶ Y`. -/
private lemma rightDerivedPrecompObjIso_hom_naturality {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    (F.rightDerived n).map f ≫ (rightDerivedPrecompObjIso H G P hinj hP hG hH F e J n).hom =
      (rightDerivedPrecompObjIso H G P hinj hP hG hH F e I n).hom ≫
        (G.rightDerived n).map (H.map f) := by
  have hc := rightDerivedObjIsoOfResolution_hom_naturality G P hinj hP hG (H.mapResolutionι I)
    (fun n ↦ hH _ (I.injective n)) (H.mapResolutionι J) (fun n ↦ hH _ (J.injective n))
    (H.map f) ((H.mapHomologicalComplex _).map φ) (H.mapResolutionι_comp_map f I J φ comm) n
  -- move the inverse of the computation of `RⁿG (H X)` across the naturality square
  replace hc : (G.rightDerivedObjIsoOfResolution P hinj hP hG (H.mapResolutionι I)
        (fun n ↦ hH _ (I.injective n)) n).inv ≫ (G.rightDerived n).map (H.map f) =
      (G.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map
          ((H.mapHomologicalComplex _).map φ) ≫
        (G.rightDerivedObjIsoOfResolution P hinj hP hG (H.mapResolutionι J)
          (fun n ↦ hH _ (J.injective n)) n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hc]
  dsimp only [rightDerivedPrecompObjIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f I J φ comm F n, hc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [comp_map, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyMapIso_hom, ← HomologicalComplex.homologyMap_comp]
  congr 1
  ext k
  exact e.hom.naturality (φ.f k)

include hinj hP hG hH in
/-- **Right derived functors of a composite with an exact functor.** Let `H` be an exact functor
sending injective objects into a class `P` adapted to `G` (see
`CategoryTheory.Functor.rightDerivedObjIsoOfResolution`). For every additive `F ≅ H ⋙ G`,
`RⁿF ≅ H ⋙ RⁿG`. Its component at `X` is computed through any injective resolution of `X` by
`CategoryTheory.Functor.rightDerivedPrecompIsoOfAdapted_hom_app_comp`. -/
def rightDerivedPrecompIsoOfAdapted (n : ℕ) : F.rightDerived n ≅ H ⋙ G.rightDerived n :=
  NatIso.ofComponents
    (fun X ↦ rightDerivedPrecompObjIso H G P hinj hP hG hH F e (injectiveResolution X) n)
    fun f ↦ rightDerivedPrecompObjIso_hom_naturality H G P hinj hP hG hH F e f _ _
      (InjectiveResolution.desc f _ _) (InjectiveResolution.desc_commutes_zero f _ _) n

/-- The component of `rightDerivedPrecompIsoOfAdapted` at `X`, computed through any injective
resolution `I` of `X`: followed by the computation of `RⁿG (H X)` by the resolution `H(I)`, it is
the computation of `RⁿF X` by `I` followed by the map induced by `F ≅ H ⋙ G` on `F(I)`. -/
@[reassoc]
lemma rightDerivedPrecompIsoOfAdapted_hom_app_comp {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (rightDerivedPrecompIsoOfAdapted H G P hinj hP hG hH F e n).hom.app X ≫
        (G.rightDerivedObjIsoOfResolution P hinj hP hG (H.mapResolutionι I)
          (fun n ↦ hH _ (I.injective n)) n).hom =
      (I.isoRightDerivedObj F n).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex e.hom _).app
          I.cocomplex) n := by
  -- the computation through the chosen resolution agrees with the one through `I`
  have h := rightDerivedPrecompObjIso_hom_naturality H G P hinj hP hG hH F e (𝟙 X)
    (injectiveResolution X) I (InjectiveResolution.desc (𝟙 X) I _)
    (InjectiveResolution.desc_commutes_zero _ _ _) n
  rw [Functor.map_id, H.map_id, Functor.map_id, Category.id_comp, Category.comp_id] at h
  simp only [rightDerivedPrecompIsoOfAdapted, NatIso.ofComponents_hom_app]
  rw [← h]
  dsimp only [rightDerivedPrecompObjIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [HomologicalComplex.homologyMapIso_hom, Iso.app_hom,
    NatIso.mapHomologicalComplex]

end CategoryTheory.Functor

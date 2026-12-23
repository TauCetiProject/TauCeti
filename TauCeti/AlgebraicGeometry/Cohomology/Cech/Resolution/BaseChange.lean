/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.CategoryTheory.Limits.Lattice
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

/-!
# Base change of the direct image of a Čech resolution

On each chart of the Čech complex, base change of its direct image is the
ordinary base change map for the chart over the base.
The chart maps assemble into `cechSheafComplexPushforwardBaseChange` via the product
comparisons. The assembled map is an isomorphism when pullback preserves the Čech products
and the individual chart maps are isomorphisms. In particular, for a finite cover, this applies
to a Cartesian square with quasi-coherent coefficients and relatively affine nonempty finite
intersections.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The base change map for the direct image of the restriction of `M` to a chart `V`. -/
def cechChartPushforwardBaseChange (H : CommSq g' f' f g) (M : X.Modules) (V : X.Opens) :
    (pullback g).obj ((pushforward f).obj ((Scheme.Opens.restrictPushforward V).obj M)) ⟶
      (pushforward f').obj ((g' ⁻¹ᵁ V).restrictPushforward.obj ((pullback g').obj M)) :=
  (pullback g).map ((pushforwardComp V.ι f).hom.app (M.restrict V.ι)) ≫
    (pushforwardBaseChange (H.restrictSource V)).app (M.restrict V.ι) ≫
    (pushforward ((g' ⁻¹ᵁ V).ι ≫ f')).map ((restrictPullbackIso g' V (g' ⁻¹ᵁ V) le_rfl).inv.app M) ≫
    (pushforwardComp (g' ⁻¹ᵁ V).ι f').inv.app (((pullback g').obj M).restrict (g' ⁻¹ᵁ V).ι)

private theorem cechChartPreimage_le (H : CommSq g' f' f g) (V : X.Opens) (T : S.Opens) :
    (g' ⁻¹ᵁ V).ι ⁻¹ᵁ (f' ⁻¹ᵁ (g ⁻¹ᵁ T)) ≤
      (g'.resLE V (g' ⁻¹ᵁ V) le_rfl) ⁻¹ᵁ (V.ι ⁻¹ᵁ (f ⁻¹ᵁ T)) := by
  have h := congrArg (fun k : (g' ⁻¹ᵁ V).toScheme ⟶ S ↦ k ⁻¹ᵁ T)
    (H.restrictSource V).w.symm
  simpa only [Scheme.Hom.comp_preimage] using h.le

/-- The intersection of a base-changed chart and a test open lies over the original intersection. -/
theorem cechChartImagePreimage_le (H : CommSq g' f' f g) (V : X.Opens) (T : S.Opens) :
    (g' ⁻¹ᵁ V).ι ''ᵁ (g' ⁻¹ᵁ V).ι ⁻¹ᵁ (f' ⁻¹ᵁ (g ⁻¹ᵁ T)) ≤
      g' ⁻¹ᵁ (V.ι ''ᵁ V.ι ⁻¹ᵁ (f ⁻¹ᵁ T)) :=
  (g'.le_resLE_preimage_iff le_rfl _ _).mp (cechChartPreimage_le H V T)

/-- On a pulled-back section the chart comparison pulls the original section back along `g'`
and restricts it to the intersection of the pulled-back chart and test open. -/
theorem cechChartPushforwardBaseChange_app_pullbackSections (H : CommSq g' f' f g)
    (M : X.Modules) (V : X.Opens) (T : S.Opens)
    (s : Γ((pushforward f).obj ((Scheme.Opens.restrictPushforward V).obj M), T)) :
    (cechChartPushforwardBaseChange H M V).app (g ⁻¹ᵁ T) (g.pullbackSections _ T s) =
      g'.pullbackSectionsLE M (V.ι ''ᵁ V.ι ⁻¹ᵁ (f ⁻¹ᵁ T))
        ((g' ⁻¹ᵁ V).ι ''ᵁ (g' ⁻¹ᵁ V).ι ⁻¹ᵁ (f' ⁻¹ᵁ (g ⁻¹ᵁ T)))
        (cechChartImagePreimage_le H V T) s := by
  let j := (g' ⁻¹ᵁ V).ι
  let k := g'.resLE V (g' ⁻¹ᵁ V) le_rfl
  let A := V.ι ⁻¹ᵁ (f ⁻¹ᵁ T)
  let B := j ⁻¹ᵁ (f' ⁻¹ᵁ (g ⁻¹ᵁ T))
  have h : B ≤ k ⁻¹ᵁ A := cechChartPreimage_le H V T
  simp only [cechChartPushforwardBaseChange, Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSections_naturality, pushforwardComp_hom_app_app,
    pushforwardComp_inv_app_app, pushforward_map_app]
  have hbc := pushforwardBaseChange_app_app_pullbackSectionsLE
    (H.restrictSource V) (M.restrict V.ι) T (g ⁻¹ᵁ T) le_rfl s
  -- The chartwise formula uses the same open with the restriction proof `le_rfl`.
  erw [Scheme.Hom.pullbackSectionsLE_self] at hbc
  refine (congrArg (((restrictPullbackIso g' V (g' ⁻¹ᵁ V) le_rfl).inv.app M).app B) hbc).trans ?_
  refine (restrictPullbackIso_inv_app_pullbackSectionsLE g' M V le_rfl h s).trans ?_
  refine (restrictAppIso_inv_apply j ((pullback g').obj M) B _).trans ?_
  exact congrArg (g'.pullbackSectionsLE M (V.ι ''ᵁ A) (j ''ᵁ B)
    (cechChartImagePreimage_le H V T)) (restrictAppIso_hom_apply V.ι M A s)

/-- The chart base change maps commute with restriction to a smaller chart. -/
theorem cechChartPushforwardBaseChange_naturality (H : CommSq g' f' f g)
    (M : X.Modules) {V W : X.Opens} (h : W ≤ V) :
    (pullback g).map ((pushforward f).map ((restrictPushforwardMap h).app M)) ≫
        cechChartPushforwardBaseChange H M W =
      cechChartPushforwardBaseChange H M V ≫ (pushforward f').map
        ((restrictPushforwardMap (g'.preimage_mono h)).app ((pullback g').obj M)) := by
  refine pullback_hom_ext fun T s ↦ ?_
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Hom.pullbackSections_naturality,
    pushforward_map_app, restrictPushforwardMap_app_app]
  -- The pulled-back section uses the carrier of the composite chart pushforward.
  erw [cechChartPushforwardBaseChange_app_pullbackSections]
  let i := homOfLE (Scheme.Opens.ι_image_preimage_mono h (f ⁻¹ᵁ T))
  let i' := homOfLE (Scheme.Opens.ι_image_preimage_mono (g'.preimage_mono h) (f' ⁻¹ᵁ g ⁻¹ᵁ T))
  let r := ((pullback g').obj M).presheaf.map i'.op
  have e := (g'.pullbackSectionsLE_map M _ _ (i'.le.trans (cechChartImagePreimage_le H V T))
    i (cechChartImagePreimage_le H W T) s).trans
    (g'.presheaf_map_pullbackSectionsLE M _ _ (cechChartImagePreimage_le H V T) i' s).symm
  refine e.trans ((congrArg (fun x ↦ r x)
    (cechChartPushforwardBaseChange_app_pullbackSections H M V T s)).symm.trans ?_)
  exact (ConcreteCategory.comp_apply _ _ _).symm

/-- For a Cartesian square, the chart comparison is an isomorphism when the chart is affine
over the base and the coefficient sheaf is quasi-coherent. -/
theorem isIso_cechChartPushforwardBaseChange (H : IsPullback g' f' f g)
    (M : X.Modules) [M.IsQuasicoherent] (V : X.Opens) [IsAffineHom (V.ι ≫ f)] :
    IsIso (cechChartPushforwardBaseChange H.toCommSq M V) := by
  have := isIso_pushforwardBaseChange_app_of_isAffineHom (H.restrictSource V)
    (M.restrict V.ι)
  unfold cechChartPushforwardBaseChange
  infer_instance

private def cechChartCoefficientsBaseChange (H : CommSq g' f' f g) (M : X.Modules) :
    X.restrictPushforwardPresheaf.flip.obj M ⋙ pushforward f ⋙ pullback g ⟶
      (Opens.map g'.base).op ⋙
        X'.restrictPushforwardPresheaf.flip.obj ((pullback g').obj M) ⋙ pushforward f' := by
  let F := pushforward f ⋙ pullback g
  let G := pushforward f'
  let N := (pullback g').obj M
  let β (V : X.Opensᵒᵖ) := G.mapIso (restrictPushforwardPresheafObjIso N (op (g' ⁻¹ᵁ V.unop)))
  let d (V : X.Opensᵒᵖ) := cechChartPushforwardBaseChange H M V.unop
  refine restrictPushforwardPresheafNatTrans M F _ (fun V ↦ d V ≫ (β V).inv) ?_
  intro V W i
  simp only [Functor.comp_map]
  rw [← cancel_mono (β W).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [β]
  have hβ : G.map ((X'.restrictPushforwardPresheaf.flip.obj N).map
      ((Opens.map g'.base).op.map i)) ≫
      (G.mapIso (restrictPushforwardPresheafObjIso N (op (g' ⁻¹ᵁ W.unop)))).hom =
    (G.mapIso (restrictPushforwardPresheafObjIso N (op (g' ⁻¹ᵁ V.unop)))).hom ≫
      G.map ((restrictPushforwardMap (Scheme.Hom.preimage_mono g' (leOfHom i.unop))).app N) :=
    map_restrictPushforwardPresheaf_map_comp_objIso N G ((Opens.map g'.base).op.map i)
  rw [hβ, Iso.inv_hom_id_assoc]
  exact cechChartPushforwardBaseChange_naturality H M (leOfHom i.unop)

private theorem cechChartCoefficientsBaseChange_app (H : CommSq g' f' f g)
    (M : X.Modules) (V : X.Opensᵒᵖ) :
    (cechChartCoefficientsBaseChange H M).app V =
      (pushforward f ⋙ pullback g).map (restrictPushforwardPresheafObjIso M V).hom ≫
        cechChartPushforwardBaseChange H M V.unop ≫
          (pushforward f').map
            (restrictPushforwardPresheafObjIso ((pullback g').obj M) (op (g' ⁻¹ᵁ V.unop))).inv := by
  unfold cechChartCoefficientsBaseChange
  rw [restrictPushforwardPresheafNatTrans_app, Functor.mapIso_inv]

/-- Map the pulled-back direct image complex to the Čech complex of the pulled-back
direct images of the chart restrictions. -/
private def cechSheafComplexPushforwardBaseChangeSource (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) (f : X ⟶ S) (g : S' ⟶ S) :
    ((pullback g).mapHomologicalComplex (.up ℕ)).obj
        (((pushforward f).mapHomologicalComplex (.up ℕ)).obj ((cechSheafComplexFunctor U).obj M)) ⟶
      (cechComplexFunctor U).obj
        (X.restrictPushforwardPresheaf.flip.obj M ⋙ pushforward f ⋙ pullback g) :=
  let F := pushforward f ⋙ pullback g
  ((Functor.mapHomologicalComplexCompIso (Iso.refl F) (.up ℕ)).app _).hom ≫
    (cechSheafComplexFunctorMap U F).app M

/-- Identify the direct image after base change with the Čech complex of its chart
direct images indexed by the products in the original family. -/
private def cechSheafComplexPushforwardBaseChangeTargetIso (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) (g' : X' ⟶ X) (f' : X' ⟶ S') :
    ((pushforward f').mapHomologicalComplex (.up ℕ)).obj
        ((cechSheafComplexFunctor (fun i ↦ g' ⁻¹ᵁ U i)).obj ((pullback g').obj M)) ≅
      (cechComplexFunctor U).obj ((Opens.map g'.base).op ⋙
        X'.restrictPushforwardPresheaf.flip.obj ((pullback g').obj M) ⋙ pushforward f') :=
  let Q := X'.restrictPushforwardPresheaf.flip.obj ((pullback g').obj M)
  let G := pushforward f'
  let T := Opens.map g'.base
  let hT (n : ℕ) (a : Fin (n + 1) → ι) : IsIso (piComparison T (fun j ↦ U (a j))) :=
    inferInstance
  (cechSheafComplexFunctorMapIso (fun i ↦ g' ⁻¹ᵁ U i) G).app ((pullback g').obj M) ≪≫
    CategoryTheory.Functor.cechComplexCompIso T U (Q ⋙ G) hT

/-- The map from pullback of the direct image of the Čech complex to direct image of
the Čech complex for the pulled-back family and module. -/
def cechSheafComplexPushforwardBaseChange (H : CommSq g' f' f g) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) :
    ((pullback g).mapHomologicalComplex (.up ℕ)).obj
        (((pushforward f).mapHomologicalComplex (.up ℕ)).obj ((cechSheafComplexFunctor U).obj M)) ⟶
      ((pushforward f').mapHomologicalComplex (.up ℕ)).obj
        ((cechSheafComplexFunctor (fun i ↦ g' ⁻¹ᵁ U i)).obj ((pullback g').obj M)) :=
  cechSheafComplexPushforwardBaseChangeSource M U f g ≫
    (cechComplexFunctor U).map (cechChartCoefficientsBaseChange H M) ≫
    (cechSheafComplexPushforwardBaseChangeTargetIso M U g' f').inv

/-- In each degree, projection onto a chart after base change is the projection onto the
same original chart followed by its base-change map under the chart identifications. -/
@[reassoc]
theorem cechSheafComplexPushforwardBaseChange_f_π (H : CommSq g' f' f g) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) (n : ℕ) (a : Fin (n + 1) → ι) :
    let V := ∏ᶜ fun j ↦ U (a j)
    let N := (pullback g').obj M
    (cechSheafComplexPushforwardBaseChange H M U).f n ≫
        (pushforward f').map (cechSheafComplexπ (fun i ↦ g' ⁻¹ᵁ U i) N n a ≫
          (X'.restrictPushforwardPresheaf.flip.obj N).map
            (piComparison (Opens.map g'.base) (fun j ↦ U (a j))).op) =
      (pushforward f ⋙ pullback g).map
          (cechSheafComplexπ U M n a ≫ (restrictPushforwardPresheafObjIso M (op V)).hom) ≫
        cechChartPushforwardBaseChange H M V ≫
          (pushforward f').map (restrictPushforwardPresheafObjIso N (op (g' ⁻¹ᵁ V))).inv := by
  dsimp only
  let F := pushforward f ⋙ pullback g
  let G := pushforward f'
  let N := (pullback g').obj M
  let T := Opens.map g'.base
  let Q := X'.restrictPushforwardPresheaf.flip.obj N
  let hT (m : ℕ) (b : Fin (m + 1) → ι) : IsIso (piComparison T (fun j ↦ U (b j))) :=
    inferInstance
  let e := cechSheafComplexPushforwardBaseChangeSource M U f g
  let E := cechSheafComplexPushforwardBaseChangeTargetIso M U g' f'
  let η := cechChartCoefficientsBaseChange H M
  have hE : E.hom.f n ≫ Pi.π (fun b : Fin (n + 1) → ι ↦
      (T.op ⋙ Q ⋙ G).obj (op (∏ᶜ fun j ↦ U (b j)))) a =
      G.map (cechSheafComplexπ (fun i ↦ g' ⁻¹ᵁ U i) N n a ≫
        Q.map (piComparison T (fun j ↦ U (a j))).op) := by
    -- The target comparison applies coefficient change and then the inverse-image comparison.
    change (((cechSheafComplexFunctorMapIso (fun i ↦ g' ⁻¹ᵁ U i) G).app N).hom ≫
      (CategoryTheory.Functor.cechComplexCompIso T U (Q ⋙ G) hT).hom).f n ≫ _ = _
    simp only [HomologicalComplex.comp_f, Iso.app_hom, cechSheafComplexFunctorMapIso_hom]
    refine (Category.assoc _ _ _).trans <|
      (_ ≫= CategoryTheory.Functor.cechComplexCompIso_hom_f_π T U (Q ⋙ G) hT n a).trans ?_
    exact (cechSheafComplexFunctorMap_app_f_π_assoc (fun i ↦ g' ⁻¹ᵁ U i) G N n a
      (G.map (Q.map (piComparison T (fun j ↦ U (a j))).op))).trans (G.map_comp _ _).symm
  have he : e.f n ≫ Pi.π (fun b : Fin (n + 1) → ι ↦
      (X.restrictPushforwardPresheaf.flip.obj M ⋙ F).obj (op (∏ᶜ fun j ↦ U (b j)))) a =
      F.map (cechSheafComplexπ U M n a) := by
    dsimp only [e, cechSheafComplexPushforwardBaseChangeSource]
    simp only [HomologicalComplex.comp_f, Iso.app_hom,
      Functor.mapHomologicalComplexCompIso_hom_app_f, Iso.refl_hom, NatTrans.id_app,
      Functor.comp_obj]
    exact (Category.id_comp _).trans (cechSheafComplexFunctorMap_app_f_π U F M n a)
  have h : cechSheafComplexPushforwardBaseChange H M U ≫ E.hom =
      e ≫ (cechComplexFunctor U).map η := by
    simp [cechSheafComplexPushforwardBaseChange, e, E, η]
  have hf := congrArg (fun d ↦ d.f n) h
  simp only [HomologicalComplex.comp_f] at hf
  rw [← hE]
  -- A degree of the Čech complex is the product of its chart coefficients. Unfold this
  -- identification and the local functor composites to match the two `Pi.π` projections.
  erw [reassoc_of% hf, cechComplexFunctor_map_f_π U _ η n a, reassoc_of% he,
    cechChartCoefficientsBaseChange_app]
  simp only [F, Functor.map_comp, Category.assoc]

/-- The Čech direct-image comparison is an isomorphism if pullback preserves the Čech products
and the comparison on each nonempty finite intersection is an isomorphism. -/
theorem isIso_cechSheafComplexPushforwardBaseChange_of_isIso_chart (H : CommSq g' f' f g)
    (M : X.Modules) {ι : Type u}
    [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι)) (pullback g)]
    (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsIso (cechChartPushforwardBaseChange H M (s.inf U))) :
    IsIso (cechSheafComplexPushforwardBaseChange H M U) := by
  let P := X.restrictPushforwardPresheaf.flip.obj M ⋙ pushforward f ⋙ pullback g
  let Q := (Opens.map g'.base).op ⋙
    X'.restrictPushforwardPresheaf.flip.obj ((pullback g').obj M) ⋙ pushforward f'
  let η : P ⟶ Q := cechChartCoefficientsBaseChange H M
  have (n : ℕ) : IsIso (((cechComplexFunctor U).map η).f n) := by
    let φ (a : Fin (n + 1) → ι) := η.app (op (∏ᶜ fun j ↦ U (a j)))
    have (a : Fin (n + 1) → ι) : IsIso (φ a) := by
      have : IsIso (cechChartPushforwardBaseChange H M (∏ᶜ fun j ↦ U (a j))) :=
        CompleteLattice.finite_product_of_forall_finset_inf
          (p := fun V ↦ IsIso (cechChartPushforwardBaseChange H M V)) U hU a
      dsimp only [φ, η]
      rw [cechChartCoefficientsBaseChange_app]
      infer_instance
    rw [cechComplexFunctor_map_f]
    exact Limits.Pi.map_isIso φ
  have : IsIso ((cechComplexFunctor U).map (cechChartCoefficientsBaseChange H M)) :=
    HomologicalComplex.Hom.isIso_of_components ((cechComplexFunctor U).map η)
  have : IsIso (cechSheafComplexPushforwardBaseChangeSource M U f g) := by
    have := isIso_cechSheafComplexFunctorMap_app U (pushforward f ⋙ pullback g) M
    unfold cechSheafComplexPushforwardBaseChangeSource
    infer_instance
  unfold cechSheafComplexPushforwardBaseChange
  infer_instance

/-- With relatively affine finite intersections and preservation of the Čech products,
the Čech direct-image complex of a quasi-coherent module commutes with Cartesian base change. -/
theorem isIso_cechSheafComplexPushforwardBaseChange (H : IsPullback g' f' f g)
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u}
    [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι)) (pullback g)]
    (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineHom ((s.inf U).ι ≫ f)) :
    IsIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U) := by
  apply isIso_cechSheafComplexPushforwardBaseChange_of_isIso_chart
  intro s hs
  have := hU s hs
  exact isIso_cechChartPushforwardBaseChange H M (s.inf U)

end AlgebraicGeometry.Scheme.Modules

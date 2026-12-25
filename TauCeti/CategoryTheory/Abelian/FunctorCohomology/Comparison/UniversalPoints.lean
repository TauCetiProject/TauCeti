/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Fibre and universal-point criteria for bijective Ext comparisons

Let `(φ, β)` be a comparison from `F : C ⥤ AddCommGrpCat` to `F' : C' ⥤ AddCommGrpCat`, and let
`u : Y' ⟶ φ ⋙ Y` be a natural transformation of `Type`-valued functors. This file establishes
the fibrewise and universal-point criteria for the comparison maps `extComparison φ β` on free
abelian functors to be bijective in every degree:

* `CategoryTheory.Functor.bijectiveUpTo_extComparison_free_of_witnessed`: Čech descent for
  `extComparison` along a relation with everywhere-existent witnesses, via
  `CategoryTheory.Witnessed`. In degree `0` the comparison of witnessed chains is the comparison
  along `v` (`CategoryTheory.Functor.whiskerRight_functorZeroIso_inv_comp_freeComparisonMap`).
* `CategoryTheory.Functor.isExtComparisonBijective_of_fibers`: if `v : E' ⟶ φ ⋙ E` is the
  pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y` and the comparison is bijective along the fibre
  projection of `u` over `t(x)` for every point `x` of `E`, then the comparison is bijective along
  `v` in all degrees.
* `CategoryTheory.Functor.HasUniversalPoints`: over every point `y ∈ Y(A)`, the fibre of `u` is
  corepresented by a universal point `(B, x, s)` at which `F(A) → F(φ B) → F'(B)` is bijective.
  Under this condition, the comparison is bijective along every pullback of `u`
  (`HasUniversalPoints.isExtComparisonBijective_of_isPullback`), along `u` itself
  (`HasUniversalPoints.isExtComparisonBijective`), and along the restriction of `u` over every
  subfunctor of `Y` (`HasUniversalPoints.isExtComparisonBijective_subfunctor`).

The Čech descent uses maps `v : E' ⟶ φ ⋙ E` and `v₁ : L' ⟶ φ ⋙ L` carrying a witness relation
`R' ⊆ E' ⊗ L'` into `R ⊆ E ⊗ L`. They induce comparisons of witnessed points, which commute with
reindexing the witnesses (`CategoryTheory.Functor.witnessedComparison_reindex`). On points
without witnesses they are `CategoryTheory.Functor.freeComparisonMap φ v`
(`CategoryTheory.Functor.whiskerRight_functorZeroIso_hom_comp_freeComparisonMap`). For `φ = 𝟭 C`,
after the quotient projections and `CategoryTheory.Witnessed.fromRelative`, the comparison of
points without witnesses agrees with the map `ℤ[E'] / ℤ[U'] ⟶ ℤ[E] / ℤ[U]` of relative free
functors induced by `v` (`CategoryTheory.Functor.cokernel_π_relativeFreeMap_comp_fromRelative`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, commit
  `36697131637956fc4f72f8b0c0155fdcc8b604e5`, file
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (declarations
  `isCohomComparisonBijective_of_fibers`, `IsUnivPoint`, `HasUniversalPoints`,
  `HasUniversalPoints.isCohomComparisonBijective_of_pullback`,
  `HasUniversalPoints.isCohomComparisonBijective`,
  `HasUniversalPoints.isCohomComparisonBijective_subfunctor`); Apache 2.0, Copyright 2026
  Anthropic, PBC. Adapted to general functor categories and `TauCeti`'s `extComparison` and
  `Witnessed` API.
-/

public section

open CategoryTheory Abelian Limits TauCeti MonoidalCategory

universe t t' w v u v' u'

namespace CategoryTheory.Functor

section WitnessedComparison

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The free-functor comparison on witnessed chains commutes with witness reindexing. -/
@[reassoc]
lemma witnessedComparison_reindex (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D))
    {m n : ℕ} (g : Fin m → Fin n) :
    Functor.whiskerRight (Witnessed.reindex R' g) AddCommGrpCat.free ≫
        freeComparisonMap φ (witnessedComparison φ R R' v v₁ hrel m) =
      freeComparisonMap φ (witnessedComparison φ R R' v v₁ hrel n) ≫
        ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).map
          (Functor.whiskerRight (Witnessed.reindex R g) AddCommGrpCat.free) :=
  whiskerRight_comp_freeComparisonMap_of_app φ fun D t ↦ Subtype.ext (Prod.ext
    (by
      rw [witnessedComparison_app_val_fst, Witnessed.reindex_app_fst,
        Witnessed.reindex_app_fst, witnessedComparison_app_val_fst])
    (funext fun i ↦ by
      rw [witnessedComparison_app_val_snd, Witnessed.reindex_app_snd,
        Witnessed.reindex_app_snd, witnessedComparison_app_val_snd]))

/-- In degree `0`, the comparison of witnessed points along `(v, v₁)` is
`freeComparisonMap φ v` on the points without witnesses, through `Witnessed.functorZeroIso`. -/
@[reassoc]
lemma whiskerRight_functorZeroIso_hom_comp_freeComparisonMap (φ : C' ⥤ C) {E L : C ⥤ Type w}
    {E' L' : C' ⥤ Type w} (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D)) :
    Functor.whiskerRight (Witnessed.functorZeroIso R').hom AddCommGrpCat.free ≫
        freeComparisonMap φ v =
      freeComparisonMap φ (witnessedComparison φ R R' v v₁ hrel 0) ≫
        φ.whiskerLeft (Functor.whiskerRight (Witnessed.functorZeroIso R).hom AddCommGrpCat.free) :=
  whiskerRight_comp_freeComparisonMap_of_app φ fun D t ↦ by
    rw [Witnessed.functorZeroIso_hom_app, Witnessed.functorZeroIso_hom_app,
      witnessedComparison_app_val_fst]

/-- In degree `0` and for `φ = 𝟭 C`, the comparison of witnessed points along `(v, v₁)` agrees,
after the quotient projections and `Witnessed.fromRelative`, with the map
`ℤ[E'] / ℤ[U'] ⟶ ℤ[E] / ℤ[U]` induced by `v`. -/
lemma cokernel_π_relativeFreeMap_comp_fromRelative {E L E' L' : C ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ 𝟭 C ⋙ E) (v₁ : L' ⟶ 𝟭 C ⋙ L)
    (hrel : ∀ (D : C) (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj ((𝟭 C).obj D))
    {U' : Subfunctor E'} {U : Subfunctor E} (hv : U' ≤ U.preimage v)
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ U'.relativeFreeMap U v hv ≫
        (𝟭 _).map (Witnessed.fromRelative hU) =
      Functor.whiskerRight (Witnessed.functorZeroIso R').inv AddCommGrpCat.free ≫
        Functor.whiskerRight (witnessedComparison (𝟭 C) R R' v v₁ hrel 0) AddCommGrpCat.free ≫
          (𝟭 _).map (cokernel.π (Witnessed.boundary R 0)) := by
  -- For `φ = 𝟭 C`, `freeComparisonMap` is `Functor.whiskerRight · AddCommGrpCat.free`; pass to
  -- the inverses of the isomorphisms `Witnessed.functorZeroIso`.
  have h : Functor.whiskerRight v AddCommGrpCat.free ≫
      Functor.whiskerRight (Witnessed.functorZeroIso R).inv AddCommGrpCat.free =
      Functor.whiskerRight (Witnessed.functorZeroIso R').inv AddCommGrpCat.free ≫
        Functor.whiskerRight (witnessedComparison (𝟭 C) R R' v v₁ hrel 0) AddCommGrpCat.free := by
    rw [← Functor.isoWhiskerRight_inv, ← Functor.isoWhiskerRight_inv, Iso.comp_inv_eq,
      Category.assoc, Iso.eq_inv_comp]
    exact whiskerRight_functorZeroIso_hom_comp_freeComparisonMap (𝟭 C) R R' v v₁ hrel
  simp only [Functor.id_map, Subfunctor.π_comp_relativeFreeMap_assoc,
    Witnessed.cokernel_π_fromRelative, reassoc_of% h]

/-- In degree `0`, the free-functor comparison on witnessed chains is the comparison along `v`,
transported along `Witnessed.functorZeroIso`. -/
@[reassoc]
lemma whiskerRight_functorZeroIso_inv_comp_freeComparisonMap (φ : C' ⥤ C) {E L : C ⥤ Type w}
    {E' L' : C' ⥤ Type w} (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D)) :
    Functor.whiskerRight (Witnessed.functorZeroIso R').inv AddCommGrpCat.free ≫
        freeComparisonMap φ (witnessedComparison φ R R' v v₁ hrel 0) =
      freeComparisonMap φ v ≫
        φ.whiskerLeft (Functor.whiskerRight (Witnessed.functorZeroIso R).inv AddCommGrpCat.free) :=
  whiskerRight_comp_freeComparisonMap_of_app φ fun _ _ ↦ Subtype.ext (Prod.ext
    (by rw [witnessedComparison_app_val_fst, Witnessed.functorZeroIso_inv_app_fst,
      Witnessed.functorZeroIso_inv_app_fst])
    (funext fun i : Fin 0 ↦ i.elim0))

/-- **Witnessed Čech descent for `extComparison`.** Given relations `R ⊆ E ⊗ L` and `R' ⊆ E' ⊗ L'`
with everywhere-existent witnesses and maps `(v, v₁)` preserving the relation, if the comparison on
`1`-witnessed points satisfies `BijectiveUpTo · (r + 1)` and on all `(m + 1)`-witnessed points
satisfies `BijectiveUpTo · r`, then the comparison along `v` satisfies `BijectiveUpTo · (r + 1)`. -/
theorem bijectiveUpTo_extComparison_free_of_witnessed
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (hR : ∀ (A : C) (e : E.obj A), ∃ l : L.obj A, (e, l) ∈ R.obj A)
    (hR' : ∀ (D : C') (e' : E'.obj D), ∃ l' : L'.obj D, (e', l') ∈ R'.obj D)
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D))
    {r : ℕ}
    (h0 : BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β
      (freeComparisonMap φ (witnessedComparison φ R R' v v₁ hrel 1)) n : _ → _)) (r + 1))
    (hm : ∀ m : ℕ, BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β
      (freeComparisonMap φ (witnessedComparison φ R R' v v₁ hrel (m + 1))) n : _ → _)) r) :
    BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β (freeComparisonMap φ v) n : _ → _))
      (r + 1) := by
  let Φ := (whiskeringLeft C' C AddCommGrpCat.{w}).obj φ
  let α m := freeComparisonMap φ (witnessedComparison φ R R' v v₁ hrel m)
  let h_re := fun {m n : ℕ} (g : Fin m → Fin n) ↦ witnessedComparison_reindex φ R R' v v₁ hrel g
  let c m := Witnessed.cokernelMap Φ α h_re m
  have hc_π m : cokernel.π (Witnessed.boundary R' m) ≫ c m =
      α m ≫ φ.whiskerLeft (cokernel.π (Witnessed.boundary R m)) :=
    Witnessed.cokernel_π_cokernelMap Φ α h_re m
  have hc_bd m : Witnessed.boundaryFromCoker R' m ≫ α m =
      c (m + 1) ≫ φ.whiskerLeft (Witnessed.boundaryFromCoker R m) := by
    rw [← cancel_epi (cokernel.π (Witnessed.boundary R' (m + 1))), ← Category.assoc,
      Witnessed.cokernel_π_boundaryFromCoker, Witnessed.boundary_comp_of_reindex Φ α h_re m,
      ← Category.assoc, hc_π (m + 1), Category.assoc]
    exact congrArg (α (m + 1) ≫ ·)
      ((congrArg (φ.whiskerLeft ·) (Witnessed.cokernel_π_boundaryFromCoker R m)).symm.trans
        (Functor.whiskerLeft_comp φ _ _))
  have hcok (k : ℕ) : k ≤ r → ∀ m : ℕ,
      BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β (c (m + 1)) n : _ → _)) k := by
    induction k with
    | zero => exact fun _ _ ↦ bijectiveUpTo_zero _
    | succ k ih =>
      exact fun hk m ↦ bijectiveUpTo_extComparison_X₃_of_shortExact φ β
        (Witnessed.shortExact_boundaryFromCoker (R := R) (m + 1))
        (Witnessed.shortExact_boundaryFromCoker (R := R') (m + 1))
        (hc_bd (m + 1)) (hc_π (m + 1)) ((hm m).mono hk) (ih (Nat.le_of_succ_le hk) (m + 1))
  have hc1 := bijectiveUpTo_extComparison_X₃_of_shortExact φ β
    (Witnessed.shortExact_boundaryFromCoker (R := R) 1)
    (Witnessed.shortExact_boundaryFromCoker (R := R') 1) (hc_bd 1) (hc_π 1) h0 (hcok r le_rfl 1)
  have := Witnessed.isIso_boundaryFromCoker_zero R hR
  have := Witnessed.isIso_boundaryFromCoker_zero R' hR'
  refine (bijectiveUpTo_extComparison_iff_of_iso φ β
    (asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free)
    (asIso (Witnessed.boundaryFromCoker R' 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R') AddCommGrpCat.free) ?_).mp hc1
  have h0_eq : Functor.whiskerRight (Witnessed.functorZeroIso R').hom AddCommGrpCat.free ≫
      freeComparisonMap φ v =
      α 0 ≫ φ.whiskerLeft
        (Functor.whiskerRight (Witnessed.functorZeroIso R).hom AddCommGrpCat.free) :=
    whiskerRight_functorZeroIso_hom_comp_freeComparisonMap φ R R' v v₁ hrel
  simp only [Iso.trans_hom, asIso_hom, Functor.isoWhiskerRight_hom, Category.assoc]
  rw [h0_eq, ← Category.assoc, hc_bd 0, Category.assoc, Functor.whiskerLeft_comp]

end WitnessedComparison

section FiberAndUniversalPointCriteria

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}} {F' : C' ⥤ AddCommGrpCat.{max u v w}}

/-- If `v : E' ⟶ φ ⋙ E` is the pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y` and the
comparison is bijective along `fiberOverProj φ u (t.app A x)`, then it is bijective along
`fiberOverProj φ v x`. -/
lemma isExtComparisonBijective_fiberOverProj_of_isPullback (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'} {t : E ⟶ Y}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A)
    (hfib : IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ (fiberOverProj φ u
      (t.app A x)))) :
    IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ (fiberOverProj φ v x)) := by
  have hsq : (Functor.isoWhiskerRight (fiberOverIsoOfIsPullback φ hpb x) AddCommGrpCat.free).hom ≫
      freeComparisonMap φ (fiberOverProj φ u (t.app A x)) =
      freeComparisonMap φ (fiberOverProj φ v x) ≫ φ.whiskerLeft (Iso.refl _).hom := by
    simpa only [Functor.isoWhiskerRight_hom, Iso.refl_hom, Functor.whiskerLeft_id',
      Functor.whiskerRight_id', Category.comp_id] using
      whiskerRight_comp_freeComparisonMap φ (f := 𝟙 _)
        (by simpa only [Functor.whiskerLeft_id', Category.comp_id] using
          fiberOverIsoOfIsPullback_hom_comp_fiberOverProj φ hpb x)
  rw [isExtComparisonBijective_iff, forall_bijective_iff_forall_bijectiveUpTo]
  intro r
  exact (bijectiveUpTo_extComparison_iff_of_iso φ β (Iso.refl _)
    (Functor.isoWhiskerRight (fiberOverIsoOfIsPullback φ hpb x) AddCommGrpCat.free) hsq).mpr
    (forall_bijective_iff_forall_bijectiveUpTo.mp hfib.bijective r)

/-- **Fibre criterion for bijective Ext comparisons.** If `v : E' ⟶ φ ⋙ E` is the
pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y` and the Ext comparison is bijective along the
fibre projection `fiberOverProj φ u (t.app A x)` for every point `x : E.obj A`, then the Ext
comparison is bijective along `v` in every degree. -/
theorem isExtComparisonBijective_of_fibers
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
    [EnoughInjectives (C' ⥤ AddCommGrpCat.{max u v w})]
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'} (t : E ⟶ Y)
    (hpb : IsPullback v p' (φ.whiskerLeft t) u)
    (hfib : ∀ (A : C) (x : E.obj A),
      IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ (fiberOverProj φ u (t.app A x)))) :
    IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ v) := by
  rw [isExtComparisonBijective_iff, forall_bijective_iff_forall_bijectiveUpTo]
  intro r
  induction r generalizing Y Y' E E' with
  | zero => exact bijectiveUpTo_zero _
  | succ r ih =>
    have hpbL := isPullback_fiberCover φ v
    have hrel := Subfunctor.mem_graph_of_comm φ hpbL.w
    have hv₁_bij := isExtComparisonBijective_of_coproduct φ β
      (FunctorToTypes.isColimitCofanSigma _) (FunctorToTypes.isColimitCofanSigma _)
      (fiberCoverComparison φ v) (fun x ↦ fiberOverProj φ v x.val)
      (sigma_ι_comp_fiberCoverComparison φ v)
      (fun x ↦ isExtComparisonBijective_fiberOverProj_of_isPullback φ β hpb x.val
        (hfib x.obj x.val))
    have h0 := (bijectiveUpTo_extComparison_iff_of_iso φ β
      (Functor.isoWhiskerRight (Witnessed.functorOneGraphIso (FunctorToTypes.elementsCoverMap E))
        AddCommGrpCat.free)
      (Functor.isoWhiskerRight (Witnessed.functorOneGraphIso (fiberCoverMap φ v))
        AddCommGrpCat.free)
      (whiskerRight_comp_freeComparisonMap_of_app φ
        (v := witnessedComparison φ _ _ v _ hrel 1) fun D s ↦ by
          rw [Witnessed.functorOneGraphIso_hom_app, Witnessed.functorOneGraphIso_hom_app,
            witnessedComparison_app_val_snd])).mpr
      (forall_bijective_iff_forall_bijectiveUpTo.mp hv₁_bij.bijective (r + 1))
    exact bijectiveUpTo_extComparison_free_of_witnessed φ β
      (Subfunctor.graph (FunctorToTypes.elementsCoverMap E)) (Subfunctor.graph (fiberCoverMap φ v))
      (fun A e ↦ let ⟨l, hl⟩ := FunctorToTypes.elementsCoverMap_surjective E A e
        ⟨l, (Subfunctor.mem_graph_obj _ _).mpr hl⟩)
      (fun D e' ↦ let ⟨l', hl'⟩ := fiberCoverMap_surjective φ v D e'
        ⟨l', (Subfunctor.mem_graph_obj _ _).mpr hl'⟩)
      v (fiberCoverComparison φ v) hrel h0 fun m ↦
      ih (Witnessed.fst _ (m + 1) ≫ t)
        ((isPullback_witnessedComparison_graph φ hpbL (m + 1)).paste_vert hpb)
        fun A s ↦ by
          rw [NatTrans.comp_app, types_comp_apply, Witnessed.fst_app]
          exact hfib A s.val.fst

end FiberAndUniversalPointCriteria

section UniversalPoints

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ AddCommGrpCat.{max u v w}} {F' : C' ⥤ AddCommGrpCat.{max u v w}}

/-- A universal point over `y : Y.obj A` for `u : Y' ⟶ φ ⋙ Y`: a point `x : Y'.obj B` and a map
`s : A ⟶ φ.obj B` with `u.app B x = Y.map s y`, universal among all such pairs `(z, f)` over `y`,
such that `F.obj A → F.obj (φ.obj B) → F'.obj B` is bijective. -/
structure IsUniversalPoint (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {Y : C ⥤ Type (max u v w)}
    {Y' : C' ⥤ Type (max u v w)} (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A)
    {B : C'} (x : Y'.obj B) (s : A ⟶ φ.obj B) : Prop where
  /-- The pair `(x, s)` lies over `y`. -/
  apply_eq_map : u.app B x = Y.map s y
  /-- Every pair `(z, f)` lying over `y` factors through `(x, s)` via a unique `g : B ⟶ D`. -/
  existsUnique_hom (D : C') (z : Y'.obj D) (f : A ⟶ φ.obj D) (hz : u.app D z = Y.map f y) :
    ∃! g : B ⟶ D, Y'.map g x = z ∧ s ≫ φ.map g = f
  /-- The coefficient map `F.obj A → F.obj (φ.obj B) → F'.obj B` is bijective. -/
  coeff_bijective : Function.Bijective fun a : F.obj A ↦ β.app B (F.map s a)

/-- A universal point `(B, x, s)` over `y : Y.obj A` exhibits `B` as corepresenting
`fiberOver φ u y`. -/
noncomputable def IsUniversalPoint.corepresentableBy {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) :
    (fiberOver φ u y).CorepresentableBy B where
  homEquiv {D} :=
    have hmap : ∀ g : B ⟶ D, u.app D (Y'.map g x) = Y.map (s ≫ φ.map g) y := fun g ↦ by
      rw [NatTrans.naturality_apply u g x, huniv.apply_eq_map, Functor.comp_map,
        Functor.map_comp_apply]
    { toFun := fun g ↦ fiberOver.mk (Y'.map g x) (s ≫ φ.map g) (hmap g)
      invFun := fun q ↦
        (huniv.existsUnique_hom D (fiberOver.pt q) (fiberOver.hom q) (fiberOver.app_pt q)).choose
      left_inv := fun g ↦ by
        dsimp only
        have hspec := (huniv.existsUnique_hom D (fiberOver.pt (fiberOver.mk (Y'.map g x)
          (s ≫ φ.map g) (hmap g))) (fiberOver.hom (fiberOver.mk (Y'.map g x) (s ≫ φ.map g)
            (hmap g))) (fiberOver.app_pt _)).choose_spec.left
        exact (huniv.existsUnique_hom D (Y'.map g x) (s ≫ φ.map g) (hmap g)).unique
          ⟨hspec.left.trans (fiberOver.pt_mk _ _ _), hspec.right.trans (fiberOver.hom_mk _ _ _)⟩
          ⟨rfl, rfl⟩
      right_inv := fun q ↦ by
        dsimp only
        have hspec := (huniv.existsUnique_hom D (fiberOver.pt q) (fiberOver.hom q)
          (fiberOver.app_pt q)).choose_spec.left
        exact fiberOver.ext ((fiberOver.pt_mk _ _ _).trans hspec.left)
          ((fiberOver.hom_mk _ _ _).trans hspec.right) }
  homEquiv_comp g h := fiberOver.ext (by simp) (by simp [Category.assoc])

/-- Under `IsUniversalPoint.corepresentableBy`, the `Y'`-point of `homEquiv g` is `Y'.map g x`. -/
@[simp]
lemma IsUniversalPoint.fiberOverPt_corepresentableBy_homEquiv {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B D : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) (g : B ⟶ D) :
    fiberOver.pt (huniv.corepresentableBy.homEquiv g) = Y'.map g x :=
  fiberOver.pt_mk _ _ _

/-- Under `IsUniversalPoint.corepresentableBy`, the morphism of `homEquiv g` is `s ≫ φ.map g`. -/
@[simp]
lemma IsUniversalPoint.fiberOverHom_corepresentableBy_homEquiv {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B D : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) (g : B ⟶ D) :
    fiberOver.hom (huniv.corepresentableBy.homEquiv g) = s ≫ φ.map g :=
  fiberOver.hom_mk _ _ _

/-- The map `u : Y' ⟶ φ ⋙ Y` *has universal points* for `(φ, β)` if every point of `Y` admits a
universal point (`IsUniversalPoint`) at which the coefficient map `F(A) → F'(B)` is bijective. -/
def HasUniversalPoints (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {Y : C ⥤ Type (max u v w)}
    {Y' : C' ⥤ Type (max u v w)} (u : Y' ⟶ φ ⋙ Y) : Prop :=
  ∀ (A : C) (y : Y.obj A), ∃ (B : C') (x : Y'.obj B) (s : A ⟶ φ.obj B),
    IsUniversalPoint φ β u y x s

/-- Unfolding characterisation of `HasUniversalPoints`. -/
theorem hasUniversalPoints_iff (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {Y : C ⥤ Type (max u v w)}
    {Y' : C' ⥤ Type (max u v w)} (u : Y' ⟶ φ ⋙ Y) :
    HasUniversalPoints φ β u ↔
      ∀ (A : C) (y : Y.obj A), ∃ (B : C') (x : Y'.obj B) (s : A ⟶ φ.obj B),
        IsUniversalPoint φ β u y x s :=
  Iff.rfl

namespace HasUniversalPoints

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v w})]
  [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
  [EnoughInjectives (C' ⥤ AddCommGrpCat.{max u v w})]
  {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
  {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}

/-- If `u : Y' ⟶ φ ⋙ Y` has universal points for `(φ, β)`, then the comparison is bijective in all
degrees along every pullback `v : E' ⟶ φ ⋙ E` of `u` along `t : E ⟶ Y`. -/
theorem isExtComparisonBijective_of_isPullback (hu : HasUniversalPoints φ β u)
    {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    {v : E' ⟶ φ ⋙ E} (p' : E' ⟶ Y') (t : E ⟶ Y)
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) :
    IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ v) := by
  refine isExtComparisonBijective_of_fibers φ β t hpb fun A x ↦ ?_
  obtain ⟨B, z, s, huniv⟩ := hu A (t.app A x)
  let eA : (uliftCoyoneda.{max u w}.obj (Opposite.op A)).CorepresentableBy A :=
    Functor.CorepresentableBy.uliftCoyoneda (Opposite.op A)
  rw [eA.isExtComparisonBijective_iff_of_corepresentable huniv.corepresentableBy φ β
    (fiberOverProj φ u (t.app A x))]
  have h2 : eA.homEquiv.symm ((fiberOverProj φ u (t.app A x)).app B
      (huniv.corepresentableBy.homEquiv (𝟙 B))) = s := by
    refine (Functor.CorepresentableBy.uliftCoyoneda_homEquiv_symm_apply _ _).trans ?_
    rw [fiberOverProj_app_apply]
    simp
  simpa only [h2] using huniv.coeff_bijective

/-- If `u : Y' ⟶ φ ⋙ Y` has universal points for `(φ, β)`, then the comparison is bijective in all
degrees along `u`. -/
theorem isExtComparisonBijective (hu : HasUniversalPoints φ β u) :
    IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ u) :=
  hu.isExtComparisonBijective_of_isPullback (𝟙 Y') (𝟙 Y) (IsPullback.of_id_snd (f := u))

/-- If `u : Y' ⟶ φ ⋙ Y` has universal points for `(φ, β)`, then for every subfunctor `U` of `Y`
the comparison is bijective in all degrees along the restricted map `u⁻¹(φ ⋙ U) ⟶ φ ⋙ U`. -/
theorem isExtComparisonBijective_subfunctor (hu : HasUniversalPoints φ β u)
    (U : Subfunctor Y) :
    IsExtComparisonBijective.{t, t'} φ β
      (freeComparisonMap φ ((U.whiskerLeft φ).fromPreimage u ≫
        (U.whiskerLeftToFunctorIso φ).inv)) :=
  hu.isExtComparisonBijective_of_isPullback ((U.whiskerLeft φ).preimage u).ι U.ι
    (((U.whiskerLeft φ).isPullback_fromPreimage u).flip.of_iso
      (Iso.refl _) (U.whiskerLeftToFunctorIso φ).symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by ext D x; simp [Subfunctor.whiskerLeftToFunctorIso_inv_app_val])
      (by simp))

end HasUniversalPoints

end UniversalPoints

end CategoryTheory.Functor

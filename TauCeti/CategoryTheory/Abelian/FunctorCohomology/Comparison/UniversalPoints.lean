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
  `CategoryTheory.Witnessed`.
* `CategoryTheory.Functor.isExtComparisonBijective_of_fibers`: if `v : E' ⟶ φ ⋙ E` is the
  pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y` and the comparison is bijective along the fibre
  projection over every point `t(x)`, then it is bijective along `v`.
* `CategoryTheory.Functor.IsUniversalPoint` and `CategoryTheory.Functor.HasUniversalPoints`: if
  over every point `y ∈ Y(A)` the fibre of `u` is corepresented by a universal point `(B, x, s)`
  (`IsUniversalPoint.corepresentableBy`) at which `F(A) → F(φ B) → F'(B)` is bijective, then the
  comparison is bijective along `u` (`HasUniversalPoints.isExtComparisonBijective`), along every
  pullback of `u` (`HasUniversalPoints.isExtComparisonBijective_of_isPullback`), and along the
  restriction of `u` over every subfunctor of `Y`
  (`HasUniversalPoints.isExtComparisonBijective_subfunctor`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC, file
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean`
  (`New.Variety.Comparison.isBijective_of_fibers`, `New.Variety.Comparison.IsUnivPoint`,
  `New.Variety.Comparison.HasUniversalPoints`,
  `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback`,
  `New.Variety.Comparison.HasUniversalPoints.isBijective`,
  `New.Variety.Comparison.HasUniversalPoints.isBijective_subfunctor`).
-/

public section

open CategoryTheory Abelian Limits MonoidalCategory Opposite TauCeti

universe t t' w v u v' u'

namespace CategoryTheory.Functor

section WitnessedComparison

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- Functorial map on `m`-witnessed points `Witnessed.functor R' m ⟶ φ ⋙ Witnessed.functor R m`
induced by maps `v : E' ⟶ φ ⋙ E` and `v₁ : L' ⟶ φ ⋙ L` preserving the witness relation. -/
def witnessedComparison (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D)) (m : ℕ) :
    Witnessed.functor R' m ⟶ φ ⋙ Witnessed.functor R m where
  app D := TypeCat.ofHom fun t ↦
    ⟨(v.app D t.val.fst, fun i ↦ v₁.app D (t.val.snd i)),
      fun i ↦ hrel D t.val.fst (t.val.snd i) (t.property i)⟩
  naturality D₁ D₂ g := by
    ext t
    refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
    · exact NatTrans.naturality_apply v g t.val.fst
    · exact NatTrans.naturality_apply v₁ g (t.val.snd i)

/-- Evaluating `witnessedComparison` on a witnessed point maps the base point by `v`. -/
lemma witnessedComparison_app_val_fst (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D))
    (m : ℕ) (D : C') (s : (Witnessed.functor R' m).obj D) :
    ((witnessedComparison φ R R' v v₁ hrel m).app D s).val.fst = v.app D s.val.fst :=
  (rfl)

/-- Evaluating `witnessedComparison` on a witnessed point maps the `i`-th witness by `v₁`. -/
lemma witnessedComparison_app_val_snd (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D))
    (m : ℕ) (D : C') (s : (Witnessed.functor R' m).obj D) (i : Fin m) :
    ((witnessedComparison φ R R' v v₁ hrel m).app D s).val.snd i = v₁.app D (s.val.snd i) :=
  (rfl)

/-- The free-functor comparison on witnessed chains commutes with witness reindexing. -/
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

/-- A commuting square `v₁ ≫ φ.whiskerLeft q = q' ≫ v` sends sections of `Subfunctor.graph q'`
into `Subfunctor.graph q`. -/
lemma mem_graph_of_comm (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    {v : E' ⟶ φ ⋙ E} {q : L ⟶ E} {q' : L' ⟶ E'} {v₁ : L' ⟶ φ ⋙ L}
    (hw : v₁ ≫ φ.whiskerLeft q = q' ≫ v) (D : C') (e' : E'.obj D) (l' : L'.obj D)
    (hl' : (e', l') ∈ (Subfunctor.graph q').obj D) :
    (v.app D e', v₁.app D l') ∈ (Subfunctor.graph q).obj (φ.obj D) :=
  (Subfunctor.mem_graph_obj q _).mpr <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app hw D) l').trans
      (congrArg (v.app D) ((Subfunctor.mem_graph_obj q' _).mp hl'))

/-- If `v₁ : L' ⟶ φ ⋙ L` is the pullback of `v : E' ⟶ φ ⋙ E` along `q : L ⟶ E` with
projection `q' : L' ⟶ E'`, then for every `m` the comparison on `(m + 1)`-witnessed points for
`Subfunctor.graph q` and `Subfunctor.graph q'` is the pullback of `v` along the base-point
projections `Witnessed.fst`. -/
lemma isPullback_witnessedComparison_graph (φ : C' ⥤ C)
    {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w} {v : E' ⟶ φ ⋙ E}
    {q : L ⟶ E} {q' : L' ⟶ E'} {v₁ : L' ⟶ φ ⋙ L}
    (hpbL : IsPullback v₁ q' (φ.whiskerLeft q) v) (m : ℕ) :
    IsPullback (witnessedComparison φ (Subfunctor.graph q) (Subfunctor.graph q') v v₁
        (mem_graph_of_comm φ hpbL.w) (m + 1))
      (Witnessed.fst (Subfunctor.graph q') (m + 1))
      (φ.whiskerLeft (Witnessed.fst (Subfunctor.graph q) (m + 1))) v := by
  refine IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨ConcreteCategory.hom_ext _ _ fun s ↦ by
      simp only [types_comp_apply, Functor.whiskerLeft_app]
      rw [Witnessed.fst_app, Witnessed.fst_app, witnessedComparison_app_val_fst],
    fun s₁ s₂ ⟨h₁, h₂⟩ ↦ ?_, fun s e' hse' ↦ ?_⟩
  · simp only [Witnessed.fst_app] at h₂
    refine Subtype.ext (Prod.ext h₂ (funext fun i ↦ ?_))
    have hi : v₁.app D (s₁.val.snd i) = v₁.app D (s₂.val.snd i) := by
      have := congrArg (fun x : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj
        (φ.obj D) ↦ x.val.snd i) h₁
      simpa only [witnessedComparison_app_val_snd] using this
    exact Types.ext_of_isPullback (hpbL.app D) hi
      (((Subfunctor.mem_graph_obj q' _).mp (s₁.property i)).trans
        (h₂.trans ((Subfunctor.mem_graph_obj q' _).mp (s₂.property i)).symm))
  · have hse : s.val.fst = v.app D e' :=
      (Witnessed.fst_app (Subfunctor.graph q) (m + 1) (φ.obj D) s).symm.trans hse'
    choose l' hl'1 hl'2 using fun i : Fin (m + 1) ↦
      Types.exists_of_isPullback (hpbL.app D) (s.val.snd i) e'
        (((Subfunctor.mem_graph_obj q _).mp (s.property i)).trans hse)
    refine ⟨⟨(e', l'), fun i ↦ (Subfunctor.mem_graph_obj q' _).mpr (hl'2 i)⟩, ?_,
      Witnessed.fst_app _ _ _ _⟩
    exact Subtype.ext (Prod.ext hse.symm (funext hl'1))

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
    whiskerRight_comp_freeComparisonMap_of_app φ fun D t ↦ by
      rw [Witnessed.functorZeroIso_hom_app, Witnessed.functorZeroIso_hom_app,
        witnessedComparison_app_val_fst]
  simp only [Iso.trans_hom, asIso_hom, Functor.isoWhiskerRight_hom, Category.assoc]
  rw [h0_eq, ← Category.assoc, hc_bd 0, Category.assoc, Functor.whiskerLeft_comp]

end WitnessedComparison

section Fibers

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The fibre of `u : Y' ⟶ φ ⋙ Y` over a point `y : Y.obj A`, as a functor
`C' ⥤ Type (max u v w)` whose sections over `D` are pairs `(z, f)` with `z : Y'.obj D`,
`f : A ⟶ φ.obj D`, and `u.app D z = Y.map f y`. -/
def fiberOver (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) : C' ⥤ Type (max u v w) where
  obj D := { p : Y'.obj D × ULift.{max u w} (A ⟶ φ.obj D) // u.app D p.fst = Y.map p.snd.down y }
  map g := TypeCat.ofHom fun p ↦ ⟨(Y'.map g p.val.fst, ⟨p.val.snd.down ≫ φ.map g⟩), by
    rw [NatTrans.naturality_apply u g p.val.fst, p.property, Functor.comp_map,
      Functor.map_comp_apply]⟩

namespace fiberOver

/-- Construct a section of `fiberOver φ u y` over `D` from `z : Y'.obj D`, `f : A ⟶ φ.obj D`,
and `h : u.app D z = Y.map f y`. -/
noncomputable def mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    (fiberOver φ u y).obj D :=
  ⟨(z, ⟨f⟩), h⟩

/-- The underlying point of `Y'.obj D` of a section of `fiberOver φ u y`. -/
noncomputable def pt {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) : Y'.obj D :=
  p.val.fst

/-- The underlying morphism `A ⟶ φ.obj D` of a section of `fiberOver φ u y`. -/
noncomputable def hom {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    A ⟶ φ.obj D :=
  p.val.snd.down

/-- Applying `u.app D` to `fiberOver.pt p` equals `Y.map (fiberOver.hom p) y`. -/
lemma app_pt {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    u.app D (pt p) = Y.map (hom p) y :=
  p.property

/-- Extensionality for sections of `fiberOver φ u y`. -/
@[ext]
lemma ext {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} {p q : (fiberOver φ u y).obj D}
    (hpt : pt p = pt q) (hhom : hom p = hom q) :
    p = q :=
  Subtype.ext (Prod.ext hpt (congrArg ULift.up hhom))

/-- `fiberOver.pt` of `fiberOver.mk z f h` is `z`. -/
@[simp]
lemma pt_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    pt (mk (φ := φ) (u := u) (y := y) z f h) = z :=
  (rfl)

/-- `fiberOver.hom` of `fiberOver.mk z f h` is `f`. -/
@[simp]
lemma hom_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    hom (mk (φ := φ) (u := u) (y := y) z f h) = f :=
  (rfl)

/-- Applying `(fiberOver φ u y).map g` maps the `Y'`-point via `Y'.map g`. -/
@[simp]
lemma pt_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    pt ((fiberOver φ u y).map g p) = Y'.map g (pt p) :=
  (rfl)

/-- Applying `(fiberOver φ u y).map g` postcomposes the morphism with `φ.map g`. -/
@[simp]
lemma hom_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    hom ((fiberOver φ u y).map g p) = hom p ≫ φ.map g :=
  (rfl)

end fiberOver

/-- The projection `fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.obj (op A)` forgetting the point of `Y'`. -/
noncomputable def fiberOverProj (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) :
    fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A) where
  app _ := TypeCat.ofHom fun p ↦ ULift.up (fiberOver.hom p)

/-- Evaluating `fiberOverProj φ u y` on `p` gives `ULift.up (fiberOver.hom p)`. -/
lemma fiberOverProj_app_apply (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) (D : C') (p : (fiberOver φ u y).obj D) :
    (fiberOverProj φ u y).app D p = ULift.up (fiberOver.hom p) :=
  (rfl)

/-- If `v : E' ⟶ φ ⋙ E` is the pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y`, then the fibre
of `v` over `x : E.obj A` is isomorphic to the fibre of `u` over `t.app A x`, compatibly with the
projections to `φ ⋙ uliftCoyoneda.obj (op A)`. -/
noncomputable def fiberOverIsoOfIsPullback (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    fiberOver φ v x ≅ fiberOver φ u (t.app A x) :=
  NatIso.ofComponents (fun D ↦
    let lift (q : (fiberOver φ u (t.app A x)).obj D) :=
      Types.exists_of_isPullback (hpb.app D) (E.map (fiberOver.hom q) x) (fiberOver.pt q)
        ((NatTrans.naturality_apply t (fiberOver.hom q) x).trans (fiberOver.app_pt q).symm)
    Equiv.toIso
      { toFun := fun (q : (fiberOver φ v x).obj D) ↦
          fiberOver.mk (p'.app D (fiberOver.pt q)) (fiberOver.hom q) <| by
            have h1 : u.app D (p'.app D (fiberOver.pt q)) =
                t.app (φ.obj D) (v.app D (fiberOver.pt q)) :=
              (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D)
                (fiberOver.pt q : E'.obj D)).symm
            rw [h1, fiberOver.app_pt q, NatTrans.naturality_apply]
        invFun := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦
          fiberOver.mk (lift q).choose (fiberOver.hom q) (lift q).choose_spec.left
        left_inv := fun (q : (fiberOver φ v x).obj D) ↦ by
          dsimp only
          have hex := (lift (fiberOver.mk (p'.app D (fiberOver.pt q)) (fiberOver.hom q) (by
            have h1 : u.app D (p'.app D (fiberOver.pt q)) =
                t.app (φ.obj D) (v.app D (fiberOver.pt q)) :=
              (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D)
                (fiberOver.pt q : E'.obj D)).symm
            rw [h1, fiberOver.app_pt q, NatTrans.naturality_apply]))).choose_spec
          exact fiberOver.ext
            (Types.ext_of_isPullback (hpb.app D) (hex.left.trans (fiberOver.app_pt q).symm)
              hex.right) rfl
        right_inv := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦
          fiberOver.ext (lift q).choose_spec.right rfl })
    fun {D₁ D₂} g ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
      refine fiberOver.ext ?_ rfl
      exact ConcreteCategory.congr_hom (p'.naturality g) (fiberOver.pt (u := v) q)

/-- The `Y'`-point of `(fiberOverIsoOfIsPullback φ hpb x).hom.app D q` is
`p'.app D (fiberOver.pt q)`. -/
@[simp]
lemma fiberOverIsoOfIsPullback_hom_app_pt (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) (D : C')
    (q : (fiberOver φ v x).obj D) :
    fiberOver.pt ((fiberOverIsoOfIsPullback φ hpb x).hom.app D q) = p'.app D (fiberOver.pt q) :=
  (rfl)

/-- The morphism component of `(fiberOverIsoOfIsPullback φ hpb x).hom.app D q` is
`fiberOver.hom q`. -/
@[simp]
lemma fiberOverIsoOfIsPullback_hom_app_hom (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) (D : C')
    (q : (fiberOver φ v x).obj D) :
    fiberOver.hom ((fiberOverIsoOfIsPullback φ hpb x).hom.app D q) = fiberOver.hom q :=
  (rfl)

/-- The isomorphism `fiberOverIsoOfIsPullback` commutes with the fibre projections. -/
lemma fiberOverIsoOfIsPullback_hom_comp_fiberOverProj (φ : C' ⥤ C)
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    (fiberOverIsoOfIsPullback φ hpb x).hom ≫ fiberOverProj φ u (t.app A x) =
      fiberOverProj φ v x :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [fiberOverProj_app_apply, fiberOverProj_app_apply, fiberOverIsoOfIsPullback_hom_app_hom]

/-- The cover of `E'` by the fibres of `v : E' ⟶ φ ⋙ E` over all elements of `E`. -/
abbrev fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : C' ⥤ Type (max u v w) :=
  FunctorToTypes.sigmaFunctor fun x : E.Elements ↦ fiberOver φ v x.val

/-- The projection `fiberCover φ v ⟶ E'` forgetting the element of `E` and the morphism. -/
noncomputable def fiberCoverMap (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : fiberCover φ v ⟶ E' where
  app _ := TypeCat.ofHom fun p ↦ fiberOver.pt p.snd

/-- Evaluating `fiberCoverMap φ v` on `p` yields `fiberOver.pt p.snd`. -/
@[simp]
lemma fiberCoverMap_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverMap φ v).app D p = fiberOver.pt p.snd :=
  (rfl)

/-- The comparison map `fiberCover φ v ⟶ φ ⋙ FunctorToTypes.elementsCover E` acting by
`fiberOverProj` on each summand. -/
noncomputable def fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) :
    fiberCover φ v ⟶ φ ⋙ FunctorToTypes.elementsCover E where
  app _ := TypeCat.ofHom fun p ↦ ⟨p.fst, ULift.up (fiberOver.hom p.snd)⟩

/-- Evaluating `fiberCoverComparison φ v` on `p` yields `⟨p.fst, ⟨fiberOver.hom p.snd⟩⟩`. -/
lemma fiberCoverComparison_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverComparison φ v).app D p = ⟨p.fst, ULift.up (fiberOver.hom p.snd)⟩ :=
  (rfl)

/-- On each summand `x : E.Elements`, `fiberCoverComparison φ v` restricts to
`fiberOverProj φ v x.val`. -/
lemma sigmaFunctorι_comp_fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (x : E.Elements) :
    FunctorToTypes.sigmaFunctorι (fun y : E.Elements ↦ fiberOver φ v y.val) x ≫
        fiberCoverComparison φ v =
      fiberOverProj φ v x.val ≫
        φ.whiskerLeft (FunctorToTypes.sigmaFunctorι
          (fun y : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op y.obj)) x) :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
      types_comp_apply, fiberCoverComparison_app, FunctorToTypes.sigmaFunctorι_app,
      fiberOverProj_app_apply, FunctorToTypes.sigmaFunctorι_app]

/-- The fibre cover `fiberCover φ v` is the pullback of `v : E' ⟶ φ ⋙ E` along
`FunctorToTypes.elementsCoverMap E`. -/
lemma isPullback_fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) :
    IsPullback (fiberCoverComparison φ v) (fiberCoverMap φ v)
      (φ.whiskerLeft (FunctorToTypes.elementsCoverMap E)) v := by
  refine IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨ConcreteCategory.hom_ext _ _ fun p ↦ by
      rw [types_comp_apply, types_comp_apply, Functor.whiskerLeft_app,
        FunctorToTypes.elementsCoverMap_app, fiberCoverComparison_app, fiberCoverMap_app]
      exact (fiberOver.app_pt p.snd).symm,
    fun ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ ⟨h₁, h₂⟩ ↦ ?_,
    fun l e' hle' ↦ ⟨⟨l.fst, fiberOver.mk e' l.snd.down
      (hle'.symm.trans (FunctorToTypes.elementsCoverMap_app E (φ.obj D) l))⟩, rfl, rfl⟩⟩
  have hfst : x₁ = x₂ := congrArg Sigma.fst h₁
  subst hfst
  have hhom : fiberOver.hom q₁ = fiberOver.hom q₂ :=
    congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.mp h₁).right)
  exact congrArg (Sigma.mk x₁) (fiberOver.ext h₂ hhom)

end Fibers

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
    (hfib : IsExtComparisonBijective.{t, t'} φ β
      (freeComparisonMap φ (fiberOverProj φ u (t.app A x)))) :
    IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ (fiberOverProj φ v x)) := by
  rw [isExtComparisonBijective_iff, forall_bijective_iff_forall_bijectiveUpTo]
  intro k
  have hcomp : (fiberOverIsoOfIsPullback φ hpb x).hom ≫ fiberOverProj φ u (t.app A x) =
      fiberOverProj φ v x ≫ φ.whiskerLeft (𝟙 _) := by
    simpa using fiberOverIsoOfIsPullback_hom_comp_fiberOverProj φ hpb x
  exact (bijectiveUpTo_extComparison_iff_of_iso φ β (Iso.refl _)
    (Functor.isoWhiskerRight (fiberOverIsoOfIsPullback φ hpb x) AddCommGrpCat.free)
    (by simpa using whiskerRight_comp_freeComparisonMap φ hcomp)).mpr
    (forall_bijective_iff_forall_bijectiveUpTo.mp hfib.bijective k)

/-- **Fibre criterion for bijective Ext comparisons.** Let `u : Y' ⟶ φ ⋙ Y`, `t : E ⟶ Y`, and
let `v : E' ⟶ φ ⋙ E` with `p' : E' ⟶ Y'` be the pullback of `u` along `t`. If for every
`x : E.obj A` the comparison is bijective along the fibre projection of `u` over `t.app A x`, then
it is bijective along `v`. -/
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
    have hrel := mem_graph_of_comm φ hpbL.w
    have hv₁_bij := isExtComparisonBijective_of_coproduct φ β
      (FunctorToTypes.isColimitCofanSigma _) (FunctorToTypes.isColimitCofanSigma _)
      (fiberCoverComparison φ v) (fun x ↦ fiberOverProj φ v x.val)
      (sigmaFunctorι_comp_fiberCoverComparison φ v)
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
      (fun A e ↦ ⟨⟨Functor.elementsMk E A e, ⟨𝟙 A⟩⟩,
        (Subfunctor.mem_graph_obj _ _).mpr
          ((FunctorToTypes.elementsCoverMap_app E A ⟨Functor.elementsMk E A e, ⟨𝟙 A⟩⟩).trans
            (E.map_id_apply A e))⟩)
      (fun D e' ↦ ⟨⟨Functor.elementsMk E (φ.obj D) (v.app D e'),
        fiberOver.mk e' (𝟙 (φ.obj D)) (by simp)⟩,
        (Subfunctor.mem_graph_obj _ _).mpr rfl⟩)
      v (fiberCoverComparison φ v) hrel h0 fun m ↦
      ih (Witnessed.fst _ (m + 1) ≫ t)
        ((isPullback_witnessedComparison_graph φ hpbL m).paste_vert hpb)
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
        exact (huniv.existsUnique_hom D (Y'.map g x) (s ≫ φ.map g) (hmap g)).unique
          (huniv.existsUnique_hom D (Y'.map g x) (s ≫ φ.map g) (hmap g)).choose_spec.left
          ⟨rfl, rfl⟩
      right_inv := fun q ↦ by
        have hspec := (huniv.existsUnique_hom D (fiberOver.pt q) (fiberOver.hom q)
          (fiberOver.app_pt q)).choose_spec.left
        exact fiberOver.ext hspec.left hspec.right }
  homEquiv_comp g h := fiberOver.ext (Y'.map_comp_apply h g x)
    ((congrArg (s ≫ ·) (φ.map_comp h g)).trans (Category.assoc s (φ.map h) (φ.map g)).symm)

/-- Under `IsUniversalPoint.corepresentableBy`, the `Y'`-point of `homEquiv g` is `Y'.map g x`. -/
@[simp]
lemma IsUniversalPoint.fiberOverPt_corepresentableBy_homEquiv {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B D : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) (g : B ⟶ D) :
    fiberOver.pt (huniv.corepresentableBy.homEquiv g) = Y'.map g x :=
  (rfl)

/-- Under `IsUniversalPoint.corepresentableBy`, the morphism of `homEquiv g` is `s ≫ φ.map g`. -/
@[simp]
lemma IsUniversalPoint.fiberOverHom_corepresentableBy_homEquiv {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B D : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) (g : B ⟶ D) :
    fiberOver.hom (huniv.corepresentableBy.homEquiv g) = s ≫ φ.map g :=
  (rfl)

/-- Under `IsUniversalPoint.corepresentableBy`, the morphism of `homEquiv (𝟙 B)` is `s`. -/
lemma IsUniversalPoint.fiberOverHom_corepresentableBy_homEquiv_id {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) :
    fiberOver.hom (huniv.corepresentableBy.homEquiv (𝟙 B)) = s := by
  simp

/-- Under `IsUniversalPoint.corepresentableBy`, the `Y'`-point of `homEquiv (𝟙 B)` is `x`. -/
lemma IsUniversalPoint.fiberOverPt_corepresentableBy_homEquiv_id {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) :
    fiberOver.pt (huniv.corepresentableBy.homEquiv (𝟙 B)) = x := by
  simp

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
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op A))
  rw [eA.isExtComparisonBijective_iff_of_corepresentable huniv.corepresentableBy φ β
    (fiberOverProj φ u (t.app A x))]
  have h2 : eA.homEquiv.symm ((fiberOverProj φ u (t.app A x)).app B
      (huniv.corepresentableBy.homEquiv (𝟙 B))) = s := by
    rw [fiberOverProj_app_apply, huniv.fiberOverHom_corepresentableBy_homEquiv_id]
    simp [eA]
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

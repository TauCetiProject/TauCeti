/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Limits.Types.Coproducts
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
  whiskerRight_comp_freeComparisonMap φ <| NatTrans.ext <| funext fun D ↦
    ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (Prod.ext
      (by
        rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
          types_comp_apply, witnessedComparison_app_val_fst, Witnessed.reindex_app_fst,
          Witnessed.reindex_app_fst, witnessedComparison_app_val_fst])
      (funext fun i ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
          types_comp_apply, witnessedComparison_app_val_snd, Witnessed.reindex_app_snd,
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

/-- Componentwise injectivity for a pullback square of `Type`-valued functors. -/
lemma isPullback_app_inj {X Y Z W : C' ⥤ Type w} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ W} {k : Z ⟶ W}
    (hpb : IsPullback f g h k) (D : C') {x₁ x₂ : X.obj D}
    (hf : f.app D x₁ = f.app D x₂) (hg : g.app D x₁ = g.app D x₂) : x₁ = x₂ :=
  ((Types.isPullback_iff _ _ _ _).mp (hpb.map ((evaluation C' _).obj D))).right.left x₁ x₂ ⟨hf, hg⟩

/-- Componentwise existence for a pullback square of `Type`-valued functors. -/
lemma isPullback_app_exists {X Y Z W : C' ⥤ Type w} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ W} {k : Z ⟶ W}
    (hpb : IsPullback f g h k) (D : C') (y : Y.obj D) (z : Z.obj D)
    (hyz : h.app D y = k.app D z) : ∃ x : X.obj D, f.app D x = y ∧ g.app D x = z :=
  ((Types.isPullback_iff _ _ _ _).mp (hpb.map ((evaluation C' _).obj D))).right.right y z hyz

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
      rw [types_comp_apply, types_comp_apply, Functor.whiskerLeft_app, Witnessed.fst_app,
        Witnessed.fst_app, witnessedComparison_app_val_fst],
    fun s₁ s₂ ⟨h₁, h₂⟩ ↦ ?_, fun s e' hse' ↦ ?_⟩
  · simp only [Witnessed.fst_app] at h₂
    refine Subtype.ext (Prod.ext h₂ (funext fun i ↦ ?_))
    have hi : v₁.app D (s₁.val.snd i) = v₁.app D (s₂.val.snd i) := by
      have := congrArg (fun x : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj
        (φ.obj D) ↦ x.val.snd i) h₁
      simpa only [witnessedComparison_app_val_snd] using this
    exact isPullback_app_inj hpbL D hi
      (((Subfunctor.mem_graph_obj q' _).mp (s₁.property i)).trans
        (h₂.trans ((Subfunctor.mem_graph_obj q' _).mp (s₂.property i)).symm))
  · have hse : s.val.fst = v.app D e' :=
      (Witnessed.fst_app (Subfunctor.graph q) (m + 1) (φ.obj D) s).symm.trans hse'
    choose l' hl'1 hl'2 using fun i : Fin (m + 1) ↦
      isPullback_app_exists hpbL D (s.val.snd i) e'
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
    whiskerRight_comp_freeComparisonMap φ <| NatTrans.ext <| funext fun D ↦
      ConcreteCategory.hom_ext _ _ fun t ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
          types_comp_apply, Witnessed.functorZeroIso_hom_app, Witnessed.functorZeroIso_hom_app,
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

/-- Construct a section of `fiberOver φ u y` over `D` from `z : Y'.obj D`, `f : A ⟶ φ.obj D`,
and `h : u.app D z = Y.map f y`. -/
noncomputable def fiberOverMk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    (fiberOver φ u y).obj D :=
  ⟨(z, ⟨f⟩), h⟩

/-- The underlying point of `Y'.obj D` of a section of `fiberOver φ u y`. -/
noncomputable def fiberOverPt {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) : Y'.obj D :=
  p.val.fst

/-- The underlying morphism `A ⟶ φ.obj D` of a section of `fiberOver φ u y`. -/
noncomputable def fiberOverHom {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    A ⟶ φ.obj D :=
  p.val.snd.down

/-- The defining compatibility equation of a section of `fiberOver φ u y`. -/
lemma fiberOver_eq {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    u.app D (fiberOverPt p) = Y.map (fiberOverHom p) y :=
  p.property

/-- Extensionality for sections of `fiberOver φ u y`. -/
@[ext]
lemma fiberOver_ext {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} {p q : (fiberOver φ u y).obj D}
    (hpt : fiberOverPt p = fiberOverPt q) (hhom : fiberOverHom p = fiberOverHom q) :
    p = q :=
  Subtype.ext (Prod.ext hpt (congrArg ULift.up hhom))

/-- `fiberOverPt` of `fiberOverMk z f h` is `z`. -/
@[simp]
lemma fiberOverPt_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    fiberOverPt (fiberOverMk (φ := φ) (u := u) (y := y) z f h) = z :=
  (rfl)

/-- `fiberOverHom` of `fiberOverMk z f h` is `f`. -/
@[simp]
lemma fiberOverHom_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    fiberOverHom (fiberOverMk (φ := φ) (u := u) (y := y) z f h) = f :=
  (rfl)

/-- Applying `(fiberOver φ u y).map g` maps the `Y'`-point via `Y'.map g`. -/
@[simp]
lemma fiberOverPt_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    fiberOverPt ((fiberOver φ u y).map g p) = Y'.map g (fiberOverPt p) :=
  (rfl)

/-- Applying `(fiberOver φ u y).map g` postcomposes the morphism with `φ.map g`. -/
@[simp]
lemma fiberOverHom_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    fiberOverHom ((fiberOver φ u y).map g p) = fiberOverHom p ≫ φ.map g :=
  (rfl)

/-- The projection `fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.obj (op A)` forgetting the point of `Y'`. -/
noncomputable def fiberOverProj (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) :
    fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A) where
  app _ := TypeCat.ofHom fun p ↦ ULift.up (fiberOverHom p)

/-- Evaluating `fiberOverProj φ u y` on `p` gives `ULift.up (fiberOverHom p)`. -/
lemma fiberOverProj_app_apply (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) (D : C') (p : (fiberOver φ u y).obj D) :
    (fiberOverProj φ u y).app D p = ULift.up (fiberOverHom p) :=
  (rfl)

/-- If `v : E' ⟶ φ ⋙ E` is the pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y`, then the fibre
of `v` over `x : E.obj A` is isomorphic to the fibre of `u` over `t.app A x`, compatibly with the
projections to `φ ⋙ uliftCoyoneda.obj (op A)`. -/
noncomputable def fiberOverIsoOfIsPullback (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    fiberOver φ v x ≅ fiberOver φ u (t.app A x) :=
  NatIso.ofComponents (fun D ↦
    Equiv.toIso
      { toFun := fun (q : (fiberOver φ v x).obj D) ↦
          fiberOverMk (p'.app D (fiberOverPt q)) (fiberOverHom q) <| by
            have h1 : u.app D (p'.app D (fiberOverPt q)) =
                t.app (φ.obj D) (v.app D (fiberOverPt q)) :=
              (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D)
                (fiberOverPt q : E'.obj D)).symm
            rw [h1, fiberOver_eq q, NatTrans.naturality_apply]
        invFun := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦
          let hex := isPullback_app_exists hpb D (E.map (fiberOverHom q) x) (fiberOverPt q)
            ((NatTrans.naturality_apply t (fiberOverHom q) x).trans (fiberOver_eq q).symm)
          fiberOverMk hex.choose (fiberOverHom q) hex.choose_spec.left
        left_inv := fun (q : (fiberOver φ v x).obj D) ↦ by
          dsimp only
          have hq : t.app (φ.obj D) (E.map (fiberOverHom q) x) =
              u.app D (p'.app D (fiberOverPt q)) := by
            rw [← fiberOver_eq q]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D)
              (fiberOverPt q : E'.obj D)
          have hex := (isPullback_app_exists hpb D (E.map (fiberOverHom q) x)
            (p'.app D (fiberOverPt q)) hq).choose_spec
          exact fiberOver_ext
            (isPullback_app_inj hpb D (hex.left.trans (fiberOver_eq q).symm) hex.right) rfl
        right_inv := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦ by
          dsimp only
          have hex := (isPullback_app_exists hpb D (E.map (fiberOverHom q) x) (fiberOverPt q)
            ((NatTrans.naturality_apply t (fiberOverHom q) x).trans
              (fiberOver_eq q).symm)).choose_spec
          exact fiberOver_ext hex.right rfl })
    fun {D₁ D₂} g ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
      refine fiberOver_ext ?_ rfl
      exact ConcreteCategory.congr_hom (p'.naturality g) (fiberOverPt (u := v) q)

/-- The isomorphism `fiberOverIsoOfIsPullback` commutes with the fibre projections. -/
lemma fiberOverIsoOfIsPullback_hom_comp_fiberOverProj (φ : C' ⥤ C)
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    (fiberOverIsoOfIsPullback φ hpb x).hom ≫ fiberOverProj φ u (t.app A x) =
      fiberOverProj φ v x :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    rw [NatTrans.comp_app, types_comp_apply, fiberOverProj_app_apply, fiberOverProj_app_apply]
    dsimp [fiberOverIsoOfIsPullback]
    exact congrArg ULift.up (fiberOverHom_mk _ _ _)

/-- The canonical cover of `E : C ⥤ Type (max u v w)` by the corepresentable functors of all its
elements, as `TauCeti.Types.sigmaFunctor`. -/
abbrev elementsCover (E : C ⥤ Type (max u v w)) : C ⥤ Type (max u v w) :=
  TauCeti.Types.sigmaFunctor fun x : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op x.obj)

/-- The canonical pointwise-surjective map `elementsCover E ⟶ E` sending `(x, f)` to `E.map f x`. -/
def elementsCoverMap (E : C ⥤ Type (max u v w)) : elementsCover E ⟶ E where
  app _ := TypeCat.ofHom fun p ↦ E.map p.snd.down p.fst.val
  naturality _ _ g := by ext p; exact E.map_comp_apply p.snd.down g p.fst.val

/-- Evaluating `elementsCoverMap E` on `⟨x, f⟩` applies `E.map f.down` to `x.val`. -/
@[simp]
lemma elementsCoverMap_app (E : C ⥤ Type (max u v w)) (B : C) (p : (elementsCover E).obj B) :
    (elementsCoverMap E).app B p = E.map p.snd.down p.fst.val :=
  (rfl)

/-- The cover of `E'` by the fibres of `v : E' ⟶ φ ⋙ E` over all elements of `E`. -/
abbrev fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : C' ⥤ Type (max u v w) :=
  TauCeti.Types.sigmaFunctor fun x : E.Elements ↦ fiberOver φ v x.val

/-- The projection `fiberCover φ v ⟶ E'` forgetting the element of `E` and the morphism. -/
noncomputable def fiberCoverMap (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : fiberCover φ v ⟶ E' where
  app _ := TypeCat.ofHom fun p ↦ fiberOverPt p.snd

/-- Evaluating `fiberCoverMap φ v` on `p` yields `fiberOverPt p.snd`. -/
@[simp]
lemma fiberCoverMap_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverMap φ v).app D p = fiberOverPt p.snd :=
  (rfl)

/-- The comparison map `fiberCover φ v ⟶ φ ⋙ elementsCover E` acting by `fiberOverProj` on each
summand. -/
noncomputable def fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) : fiberCover φ v ⟶ φ ⋙ elementsCover E where
  app _ := TypeCat.ofHom fun p ↦ ⟨p.fst, ULift.up (fiberOverHom p.snd)⟩

/-- Evaluating `fiberCoverComparison φ v` on `p` yields `⟨p.fst, ⟨fiberOverHom p.snd⟩⟩`. -/
lemma fiberCoverComparison_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverComparison φ v).app D p = ⟨p.fst, ULift.up (fiberOverHom p.snd)⟩ :=
  (rfl)

/-- On each summand `x : E.Elements`, `fiberCoverComparison φ v` restricts to
`fiberOverProj φ v x.val`. -/
lemma sigmaFunctorInl_comp_fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (x : E.Elements) :
    TauCeti.Types.sigmaFunctorInl (fun y : E.Elements ↦ fiberOver φ v y.val) x ≫
        fiberCoverComparison φ v =
      fiberOverProj φ v x.val ≫
        φ.whiskerLeft (TauCeti.Types.sigmaFunctorInl
          (fun y : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op y.obj)) x) :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
      types_comp_apply, fiberCoverComparison_app, TauCeti.Types.sigmaFunctorInl_app,
      fiberOverProj_app_apply, TauCeti.Types.sigmaFunctorInl_app]

/-- The fibre cover `fiberCover φ v` is the pullback of `v : E' ⟶ φ ⋙ E` along
`elementsCoverMap E`. -/
lemma isPullback_fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) :
    IsPullback (fiberCoverComparison φ v) (fiberCoverMap φ v)
      (φ.whiskerLeft (elementsCoverMap E)) v := by
  refine IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨by ext p; exact (fiberOver_eq p.snd).symm, fun ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ ⟨h₁, h₂⟩ ↦ ?_,
    fun l e' hle' ↦ ⟨⟨l.fst, fiberOverMk e' l.snd.down hle'.symm⟩, rfl, rfl⟩⟩
  have hfst : x₁ = x₂ := congrArg Sigma.fst h₁
  subst hfst
  have hhom : fiberOverHom q₁ = fiberOverHom q₂ :=
    congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.mp h₁).right)
  exact congrArg (Sigma.mk x₁) (fiberOver_ext h₂ hhom)

end Fibers

section CoproductCriterion

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}

/-- If `cL` and `cL'` are coproduct cocones for families `X` and `X'` indexed by `J`, and a map
`v₁ : cL'.pt ⟶ φ ⋙ cL.pt` restricts on each summand `j` to `v_j : X' j ⟶ φ ⋙ X j` along which
the Ext comparison is bijective, then the Ext comparison is bijective along `v₁`. -/
lemma isExtComparisonBijective_of_coproduct
    [EnoughInjectives (C ⥤ AddCommGrpCat.{w})]
    [EnoughInjectives (C' ⥤ AddCommGrpCat.{w})]
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {J : Type*} {X : J → C ⥤ Type w} {X' : J → C' ⥤ Type w}
    {cL : Cofan X} {cL' : Cofan X'} (hcL : IsColimit cL) (hcL' : IsColimit cL')
    (v₁ : cL'.pt ⟶ φ ⋙ cL.pt) (vj : ∀ j, X' j ⟶ φ ⋙ X j)
    (hsq : ∀ j, cL'.inj j ≫ v₁ = vj j ≫ φ.whiskerLeft (cL.inj j))
    (hj : ∀ j, IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ (vj j))) :
    IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ v₁) := by
  rw [isExtComparisonBijective_iff]
  intro n
  have hcomm : ∀ z : Ext.{t} (cL.pt ⋙ AddCommGrpCat.free) F n,
      extFreeCoproductAddEquiv hcL' F' n (extComparison.{t, t'} φ β (freeComparisonMap φ v₁) n z) =
        fun j ↦ extComparison.{t, t'} φ β (freeComparisonMap φ (vj j)) n
          (extFreeCoproductAddEquiv hcL F n z j) := fun z ↦ funext fun j ↦ by
    simp only [extFreeCoproductAddEquiv_apply]
    exact mk₀_comp_extComparison.{t, t'} φ β (whiskerRight_comp_freeComparisonMap φ (hsq j)) z
  have hpi := Function.Bijective.piMap fun j ↦ (hj j).bijective n
  have heq : ⇑(extFreeCoproductAddEquiv hcL' F' n) ∘
      ⇑(extComparison.{t, t'} φ β (freeComparisonMap φ v₁) n) =
      (fun f j ↦ extComparison.{t, t'} φ β (freeComparisonMap φ (vj j)) n (f j)) ∘
        ⇑(extFreeCoproductAddEquiv hcL F n) := funext hcomm
  exact ((extFreeCoproductAddEquiv hcL' F' n).bijective.of_comp_iff' _).mp
    (heq ▸ hpi.comp (extFreeCoproductAddEquiv hcL F n).bijective)

end CoproductCriterion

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
      (TauCeti.Types.isColimitCofanSigma _) (TauCeti.Types.isColimitCofanSigma _)
      (fiberCoverComparison φ v) (fun x ↦ fiberOverProj φ v x.val)
      (sigmaFunctorInl_comp_fiberCoverComparison φ v)
      (fun x ↦ isExtComparisonBijective_fiberOverProj_of_isPullback φ β hpb x.val
        (hfib x.obj x.val))
    have h0 := (bijectiveUpTo_extComparison_iff_of_iso φ β
      (Functor.isoWhiskerRight (Witnessed.functorOneGraphIso (elementsCoverMap E))
        AddCommGrpCat.free)
      (Functor.isoWhiskerRight (Witnessed.functorOneGraphIso (fiberCoverMap φ v))
        AddCommGrpCat.free)
      (whiskerRight_comp_freeComparisonMap φ (v := witnessedComparison φ _ _ v _ hrel 1) <|
        NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
          rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
            types_comp_apply, Witnessed.functorOneGraphIso_hom_app,
            Witnessed.functorOneGraphIso_hom_app, witnessedComparison_app_val_snd])).mpr
      (forall_bijective_iff_forall_bijectiveUpTo.mp hv₁_bij.bijective (r + 1))
    exact bijectiveUpTo_extComparison_free_of_witnessed φ β
      (Subfunctor.graph (elementsCoverMap E)) (Subfunctor.graph (fiberCoverMap φ v))
      (fun A e ↦ ⟨⟨Functor.elementsMk E A e, ⟨𝟙 A⟩⟩,
        (Subfunctor.mem_graph_obj _ _).mpr
          ((elementsCoverMap_app E A ⟨Functor.elementsMk E A e, ⟨𝟙 A⟩⟩).trans
            (E.map_id_apply A e))⟩)
      (fun D e' ↦ ⟨⟨Functor.elementsMk E (φ.obj D) (v.app D e'),
        fiberOverMk e' (𝟙 (φ.obj D)) (by simp)⟩,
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
    { toFun := fun g ↦ fiberOverMk (Y'.map g x) (s ≫ φ.map g) (hmap g)
      invFun := fun q ↦
        (huniv.existsUnique_hom D (fiberOverPt q) (fiberOverHom q) (fiberOver_eq q)).choose
      left_inv := fun g ↦ by
        exact (huniv.existsUnique_hom D (Y'.map g x) (s ≫ φ.map g) (hmap g)).unique
          (huniv.existsUnique_hom D (Y'.map g x) (s ≫ φ.map g) (hmap g)).choose_spec.left
          ⟨rfl, rfl⟩
      right_inv := fun q ↦ by
        have hspec := (huniv.existsUnique_hom D (fiberOverPt q) (fiberOverHom q)
          (fiberOver_eq q)).choose_spec.left
        exact fiberOver_ext hspec.left hspec.right }
  homEquiv_comp g h := fiberOver_ext (Y'.map_comp_apply h g x)
    ((congrArg (s ≫ ·) (φ.map_comp h g)).trans (Category.assoc s (φ.map h) (φ.map g)).symm)

/-- Under `IsUniversalPoint.corepresentableBy`, `𝟙 B` maps to the universal point `(x, s)`. -/
@[simp]
lemma IsUniversalPoint.corepresentableBy_homEquiv_id {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) :
    fiberOverHom (huniv.corepresentableBy.homEquiv (𝟙 B)) = s := by
  dsimp [IsUniversalPoint.corepresentableBy]
  simp

/-- Under `IsUniversalPoint.corepresentableBy`, the `Y'`-point of `homEquiv (𝟙 B)` is `x`. -/
@[simp]
lemma IsUniversalPoint.fiberOverPt_corepresentableBy_homEquiv_id {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y}
    {A : C} {y : Y.obj A} {B : C'} {x : Y'.obj B} {s : A ⟶ φ.obj B}
    (huniv : IsUniversalPoint φ β u y x s) :
    fiberOverPt (huniv.corepresentableBy.homEquiv (𝟙 B)) = x := by
  dsimp [IsUniversalPoint.corepresentableBy]
  simp

/-- The map `u : Y' ⟶ φ ⋙ Y` *has universal points* for `(φ, β)` if every point of `Y` admits a
universal point (`IsUniversalPoint`) at which the coefficients agree. -/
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
    rw [fiberOverProj_app_apply, huniv.corepresentableBy_homEquiv_id]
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

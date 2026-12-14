/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Subfunctor.Basic
public import TauCeti.Logic.Function.BijectiveUpTo
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import TauCeti.Algebra.Exact.LongSequence
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Fibre and universal-point criteria for bijective Ext comparisons

Let `(φ, β)` be a comparison from `F : C ⥤ AddCommGrpCat` to `F' : C' ⥤ AddCommGrpCat`, and let
`u : Y' ⟶ φ ⋙ Y` be a natural transformation of `Type`-valued functors. This file establishes
the fibrewise and universal-point criteria for the comparison maps `extComparison φ β` on free
abelian functors to be bijective in every degree:

* `CategoryTheory.Functor.bijectiveUpTo_extComparison_X₃_of_shortExact`: the stepwise four-lemma
  for `extComparison` along a morphism of short exact sequences.
* `CategoryTheory.Functor.bijectiveUpTo_extComparison_free_of_witnessed`: Čech descent for
  `extComparison` along a relation with everywhere-existent witnesses, via
  `CategoryTheory.Witnessed`.
* `CategoryTheory.Functor.isExtComparisonBijective_of_fibres`: if `v : E' ⟶ φ ⋙ E` is the
  pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y` and the comparison is bijective along the fibre
  projection over every point `t(x)`, then it is bijective along `v`.
* `CategoryTheory.Functor.IsUnivPoint` and `CategoryTheory.Functor.HasUniversalPoints`: if over
  every point `y ∈ Y(A)` the fibre of `u` is corepresented by a universal point `(B, x, s)` at
  which `F(A) → F(φ B) → F'(B)` is bijective, then the comparison is bijective along `u`
  (`HasUniversalPoints.isExtComparisonBijective`), along every pullback of `u`
  (`HasUniversalPoints.isExtComparisonBijective_of_isPullback`), and along the restriction of `u`
  over every subfunctor of `Y` (`HasUniversalPoints.isExtComparisonBijective_subfunctor`).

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

section FreeComparisonMap

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The free-functor comparison morphism `ℤ[Y'] ⟶ φ ⋙ ℤ[Y]` induced by `u : Y' ⟶ φ ⋙ Y`. -/
abbrev freeComparisonMap (φ : C' ⥤ C) {Y : C ⥤ Type w} {Y' : C' ⥤ Type w} (u : Y' ⟶ φ ⋙ Y) :
    Y' ⋙ AddCommGrpCat.free ⟶ φ ⋙ (Y ⋙ AddCommGrpCat.free) :=
  Functor.whiskerRight u AddCommGrpCat.free ≫ (Functor.associator φ Y AddCommGrpCat.free).hom

/-- Naturality of `freeComparisonMap`: a commuting square `f' ≫ u = v ≫ φ.whiskerLeft f` of
`Type`-valued functors induces a commuting square on free abelian functors. -/
lemma whiskerRight_comp_freeComparisonMap (φ : C' ⥤ C) {X Y : C ⥤ Type w} {X' Y' : C' ⥤ Type w}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : X' ⟶ φ ⋙ X}
    (h : f' ≫ u = v ≫ φ.whiskerLeft f) :
    Functor.whiskerRight f' AddCommGrpCat.free ≫ freeComparisonMap φ u =
      freeComparisonMap φ v ≫ φ.whiskerLeft (Functor.whiskerRight f AddCommGrpCat.free) := by
  rw [freeComparisonMap, freeComparisonMap, ← Category.assoc, ← Functor.whiskerRight_comp, h,
    Functor.whiskerRight_comp, Category.assoc]
  rfl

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
  whiskerRight_comp_freeComparisonMap φ (by
    ext D t
    refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
    · exact (congrArg (v.app D) (Witnessed.reindex_app_fst R' g D t)).trans
        (Witnessed.reindex_app_fst R g (φ.obj D)
          ((witnessedComparison φ R R' v v₁ hrel n).app D t)).symm
    · exact (congrArg (v₁.app D) (Witnessed.reindex_app_snd R' g D t i)).trans
        (Witnessed.reindex_app_snd R g (φ.obj D)
          ((witnessedComparison φ R R' v v₁ hrel n).app D t) i).symm)

/-- When every point of `E` admits a witness in `R`, `Witnessed.boundaryFromCoker R 0` is an
isomorphism. -/
lemma isIso_witnessed_boundaryFromCoker_zero {E L : C ⥤ Type w} (R : Subfunctor (E ⊗ L))
    (hR : ∀ (A : C) (e : E.obj A), ∃ l : L.obj A, (e, l) ∈ R.obj A) :
    IsIso (Witnessed.boundaryFromCoker R 0) :=
  (Witnessed.shortExact_boundaryFromCoker (R := R) 0).isIso_f_iff.mpr
    (IsZero.of_epi_eq_zero (cokernel.π (Witnessed.boundary R 0)) (by
      ext A : 2; apply AddCommGrpCat.hom_ext; refine FreeAddCommGroup.lift_ext _ _ fun t ↦ ?_
      simp only [NatTrans.app_zero, AddCommGrpCat.hom_zero]
      exact Witnessed.cokernel_π_boundary_zero_of_exists (R := R) (hR A t.val.fst)))

/-- The fibre of `u : Y' ⟶ φ ⋙ Y` over a point `y : Y.obj A`, as a functor `C' ⥤ Type (max u v w)`
whose sections over `D` are pairs `(z, f)` with `z : Y'.obj D`, `f : A ⟶ φ.obj D`, and
`u.app D z = Y.map f y`. -/
@[expose] def fiberOver (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) : C' ⥤ Type (max u v w) where
  obj D := { p : Y'.obj D × ULift.{max u w} (A ⟶ φ.obj D) // u.app D p.fst = Y.map p.snd.down y }
  map g := TypeCat.ofHom fun p ↦ ⟨(Y'.map g p.val.fst, ⟨p.val.snd.down ≫ φ.map g⟩), by
    rw [NatTrans.naturality_apply u g p.val.fst, p.property, Functor.comp_map,
      Functor.map_comp_apply]⟩

/-- The projection `fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.obj (op A)` forgetting the point of `Y'`. -/
def fiberOverProj (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) :
    fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A) where
  app _ := TypeCat.ofHom fun p ↦ p.val.snd

/-- If `v : E' ⟶ φ ⋙ E` is the pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y`, then the fibre
of `v` over `x : E.obj A` is isomorphic to the fibre of `u` over `t.app A x`, compatibly with the
projections to `φ ⋙ uliftCoyoneda.obj (op A)`. -/
noncomputable def fiberOverIsoOfIsPullback (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    fiberOver φ v x ≅ fiberOver φ u (t.app A x) :=
  NatIso.ofComponents (fun D ↦
    let h := (Types.isPullback_iff _ _ _ _).mp (hpb.map ((evaluation C' _).obj D))
    Equiv.toIso
      { toFun := fun q ↦ ⟨(p'.app D q.val.fst, q.val.snd), by
          have h1 : u.app D (p'.app D q.val.fst) = t.app (φ.obj D) (v.app D q.val.fst) :=
            (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D) q.val.fst).symm
          rw [h1, q.property, NatTrans.naturality_apply]⟩
        invFun := fun q ↦
          let hex := h.right.right (E.map q.val.snd.down x) q.val.fst
            ((NatTrans.naturality_apply t q.val.snd.down x).trans q.property.symm)
          ⟨(hex.choose, q.val.snd), hex.choose_spec.left⟩
        left_inv := fun q ↦ by
          dsimp only
          have hq : t.app (φ.obj D) (E.map q.val.snd.down x) = u.app D (p'.app D q.val.fst) := by
            rw [← q.property]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D) q.val.fst
          have hex := (h.right.right (E.map q.val.snd.down x) (p'.app D q.val.fst) hq).choose_spec
          exact Subtype.ext (Prod.ext (h.right.left _ _ ⟨hex.left.trans q.property.symm, hex.right⟩)
            rfl)
        right_inv := fun q ↦ by
          dsimp only
          have hex := (h.right.right (E.map q.val.snd.down x) q.val.fst
            ((NatTrans.naturality_apply t q.val.snd.down x).trans q.property.symm)).choose_spec
          exact Subtype.ext (Prod.ext hex.right rfl) })
    fun {D₁ D₂} g ↦ by
      ext q
      exact Subtype.ext (Prod.ext
        (by dsimp [fiberOver]; exact NatTrans.naturality_apply p' g q.val.fst) rfl)

/-- The isomorphism `fiberOverIsoOfIsPullback` commutes with the fibre projections. -/
lemma fiberOverIsoOfIsPullback_hom_comp_fiberOverProj (φ : C' ⥤ C)
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    (fiberOverIsoOfIsPullback φ hpb x).hom ≫ fiberOverProj φ u (t.app A x) =
      fiberOverProj φ v x := by
  ext D q
  rfl

/-- For a map `v : E' ⟶ φ ⋙ E`, the comparison on `(m + 1)`-witnessed points over the canonical
cover of `E` by its elements is the pullback of `v` along the base projection. -/
lemma isPullback_witnessedComparison_elements (φ : C' ⥤ C)
    {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E)
    (L : C ⥤ Type (max u v w)) (q : L ⟶ E) (L' : C' ⥤ Type (max u v w)) (q' : L' ⟶ E')
    (v₁ : L' ⟶ φ ⋙ L)
    (hpbL : IsPullback v₁ q' (φ.whiskerLeft q) v)
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (hR : ∀ B p, p ∈ R.obj B ↔ q.app B p.snd = p.fst)
    (hR' : ∀ D p, p ∈ R'.obj D ↔ q'.app D p.snd = p.fst)
    (hrel : ∀ D e' l', (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D))
    (m : ℕ) :
    IsPullback (witnessedComparison φ R R' v v₁ hrel (m + 1))
      ({ app := fun _ ↦ TypeCat.ofHom fun s ↦ s.val.fst } : Witnessed.functor R' (m + 1) ⟶ E')
      (φ.whiskerLeft ({ app := fun _ ↦ TypeCat.ofHom fun s ↦ s.val.fst } :
        Witnessed.functor R (m + 1) ⟶ E)) v := by
  refine IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  have hL := (Types.isPullback_iff _ _ _ _).mp (hpbL.map ((evaluation C' _).obj D))
  refine ⟨by ext s; rfl, fun s₁ s₂ ⟨h₁, h₂⟩ ↦ Subtype.ext (Prod.ext h₂ (funext fun i ↦ ?_)),
    fun s e' hse' ↦ ?_⟩
  · have hi := congrFun (congrArg (fun x ↦ x.val.snd) h₁) i
    exact hL.right.left _ _ ⟨hi, ((hR' D _).mp (s₁.property i)).trans
      (h₂.trans ((hR' D _).mp (s₂.property i)).symm)⟩
  · choose l' hl'1 hl'2 using fun i : Fin (m + 1) ↦
      hL.right.right (s.val.snd i) e' (((hR (φ.obj D) _).mp (s.property i)).trans hse')
    refine ⟨⟨(e', l'), fun i ↦ (hR' D _).mpr (hl'2 i)⟩, ?_, rfl⟩
    exact Subtype.ext (Prod.ext hse'.symm (funext hl'1))

/-- The graph subfunctor of `q : L ⟶ E` inside `E ⊗ L`, consisting of pairs `(e, l)` with
`q(l) = e`. -/
@[expose] def graphSubfunctor {E L : C ⥤ Type w} (q : L ⟶ E) : Subfunctor (E ⊗ L) where
  obj B := { p : E.obj B × L.obj B | q.app B p.snd = p.fst }
  map g p hp := by
    simp only [Set.mem_preimage] at hp ⊢
    exact (NatTrans.naturality_apply q g p.snd).trans (congrArg (E.map g) hp)

/-- For any morphism `q : L ⟶ E`, `L` is isomorphic to the `1`-witnessed functor of
`graphSubfunctor q`. -/
def witnessedOneIsoGraph {E L : C ⥤ Type w} (q : L ⟶ E) :
    L ≅ Witnessed.functor (graphSubfunctor q) 1 :=
  NatIso.ofComponents (fun B ↦ Equiv.toIso
    { toFun := fun l ↦ ⟨(q.app B l, fun _ ↦ l), fun _ ↦ rfl⟩
      invFun := fun s ↦ s.val.snd 0
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ Subtype.ext (Prod.ext (s.property 0)
        (funext fun i ↦ by fin_cases i; rfl)) }) fun g ↦ by
    ext l
    exact Subtype.ext (Prod.ext (by dsimp; exact NatTrans.naturality_apply q g l) rfl)

/-- The pointwise sigma functor `B ↦ Σ j, X j B` is a coproduct of the family `X` in
`C ⥤ Type w`. -/
noncomputable def isColimitCofanSigma {J : Type w} (X : J → C ⥤ Type w) :
    IsColimit (Cofan.mk (f := X)
      ({ obj := fun B ↦ Σ j : J, (X j).obj B
         map := fun g ↦ TypeCat.ofHom fun p ↦ ⟨p.fst, (X p.fst).map g p.snd⟩ } : C ⥤ Type w)
      (fun j ↦ { app := fun _ ↦ TypeCat.ofHom fun x ↦ ⟨j, x⟩ })) := by
  refine evaluationJointlyReflectsColimits _ fun B ↦
    (isColimitMapCoconeCofanMkEquiv ((evaluation C _).obj B) _ _).symm
      ((Cofan.isColimit_cofanTypes_iff _).mp (CofanTypes.isColimit_mk _ ?_ ?_ ?_)).some
  · exact fun p ↦ ⟨p.fst, p.snd, rfl⟩
  · exact fun _ _ _ h ↦ by cases h; rfl
  · exact fun _ _ _ _ h ↦ by cases h; rfl

end FreeComparisonMap

section ShortExactAndWitnessed

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}

/-- Precomposition with an isomorphism `e : M ≅ N` is a bijection on `Extⁿ(-, F)`. -/
lemma bijective_precomp_mk₀_iso {M N : C ⥤ AddCommGrpCat.{w}} (e : M ≅ N) (n : ℕ) :
    Function.Bijective (fun x : Ext.{t} N F n ↦ (Ext.mk₀ e.hom).comp x (zero_add n)) :=
  ⟨fun x y h ↦ by
    have := congrArg (fun z ↦ (Ext.mk₀ e.inv).comp z (zero_add n)) h
    simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp] using this,
   fun y ↦ ⟨(Ext.mk₀ e.inv).comp y (zero_add n), by
    simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]⟩⟩

/-- Transporting `BijectiveUpTo` for `extComparison` across isomorphisms `e : M ≅ N` and
`e' : M' ≅ N'` commuting with the comparison maps `α` and `α'`. -/
lemma bijectiveUpTo_extComparison_of_iso (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {M N : C ⥤ AddCommGrpCat.{w}} {M' N' : C' ⥤ AddCommGrpCat.{w}}
    (e : M ≅ N) (e' : M' ≅ N') {α : M' ⟶ φ ⋙ M} {α' : N' ⟶ φ ⋙ N}
    (hsq : e'.hom ≫ α' = α ≫ φ.whiskerLeft e.hom) {r : ℕ}
    (h : BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α n : _ → _)) r) :
    BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α' n : _ → _)) r := by
  rw [bijectiveUpTo_def]
  intro n
  have hcomp : ∀ x, (Ext.mk₀ e'.hom).comp (extComparison.{t, t'} φ β α' n x) (zero_add n) =
      extComparison.{t, t'} φ β α n ((Ext.mk₀ e.hom).comp x (zero_add n)) :=
    fun x ↦ mk₀_comp_extComparison.{t, t'} φ β hsq x
  have hL := bijective_precomp_mk₀_iso (F := F) e n
  have hR := bijective_precomp_mk₀_iso (F := F') e' n
  refine ⟨fun hn x₁ x₂ hx ↦ hL.injective (h.injective hn (by rw [← hcomp, ← hcomp, hx])),
    fun hn y ↦ ?_⟩
  obtain ⟨x, hx⟩ := ((h.surjective hn).comp hL.surjective) ((Ext.mk₀ e'.hom).comp y (zero_add n))
  exact ⟨x, hR.injective ((hcomp x).trans hx)⟩

/-- `BijectiveUpTo` for `extComparison` is invariant across commuting isomorphisms `e : M ≅ N`
and `e' : M' ≅ N'`. -/
lemma bijectiveUpTo_extComparison_iff_of_iso (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {M N : C ⥤ AddCommGrpCat.{w}} {M' N' : C' ⥤ AddCommGrpCat.{w}}
    (e : M ≅ N) (e' : M' ≅ N') {α : M' ⟶ φ ⋙ M} {α' : N' ⟶ φ ⋙ N}
    (hsq : e'.hom ≫ α' = α ≫ φ.whiskerLeft e.hom) {r : ℕ} :
    BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α n : _ → _)) r ↔
      BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α' n : _ → _)) r :=
  ⟨bijectiveUpTo_extComparison_of_iso φ β e e' hsq,
   bijectiveUpTo_extComparison_of_iso φ β e.symm e'.symm (by
     rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, hsq,
       Category.assoc, ← Functor.whiskerLeft_comp, Iso.hom_inv_id]
     simp)⟩

/-- Stepwise four-lemma for `extComparison` along a morphism of short exact sequences:
`r + 1` conditions of `BijectiveUpTo` on the middle terms and `r` on the left terms yield `r + 1`
conditions on the right terms. -/
theorem bijectiveUpTo_extComparison_X₃_of_shortExact (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    {α₁ : S'.X₁ ⟶ φ ⋙ S.X₁} {α₂ : S'.X₂ ⟶ φ ⋙ S.X₂} {α₃ : S'.X₃ ⟶ φ ⋙ S.X₃}
    (h₁₂ : S'.f ≫ α₂ = α₁ ≫ φ.whiskerLeft S.f) (h₂₃ : S'.g ≫ α₃ = α₂ ≫ φ.whiskerLeft S.g)
    {r : ℕ}
    (h₂ : BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α₂ n : _ → _)) (r + 1))
    (h₁ : BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α₁ n : _ → _)) r) :
    BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α₃ n : _ → _)) (r + 1) := by
  let L : LongExactSeq :=
    { A := fun n ↦ Ext.{t} S.X₃ F n, B := fun n ↦ Ext.{t} S.X₂ F n, C := fun n ↦ Ext.{t} S.X₁ F n
      f := fun n ↦ (Ext.mk₀ S.g).precomp F (zero_add n)
      g := fun n ↦ (Ext.mk₀ S.f).precomp F (zero_add n)
      δ := fun n ↦ hS.extClass.precomp F (add_comm 1 n)
      exact_f_g := fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₂' hS F n)
      exact_g_delta := fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₁' hS F n (n + 1) (add_comm 1 n))
      exact_delta_f := fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₃' hS F n (n + 1) (add_comm 1 n))
      injective_f := have := hS.epi_g; Ext.precomp_mk₀_injective_of_epi F S.g }
  let L' : LongExactSeq :=
    { A := fun n ↦ Ext.{t'} S'.X₃ F' n, B := fun n ↦ Ext.{t'} S'.X₂ F' n
      C := fun n ↦ Ext.{t'} S'.X₁ F' n
      f := fun n ↦ (Ext.mk₀ S'.g).precomp F' (zero_add n)
      g := fun n ↦ (Ext.mk₀ S'.f).precomp F' (zero_add n)
      δ := fun n ↦ hS'.extClass.precomp F' (add_comm 1 n)
      exact_f_g := fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₂' hS' F' n)
      exact_g_delta := fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₁' hS' F' n (n + 1) (add_comm 1 n))
      exact_delta_f := fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₃' hS' F' n (n + 1) (add_comm 1 n))
      injective_f := have := hS'.epi_g; Ext.precomp_mk₀_injective_of_epi F' S'.g }
  refine LongExactSeq.IsHom.four_lemma (L := L) (L' := L')
    { comm_f_apply := fun n x ↦ (mk₀_comp_extComparison φ β h₂₃ x).symm
      comm_g_apply := fun n x ↦ (mk₀_comp_extComparison φ β h₁₂ x).symm
      comm_delta_apply := fun n x ↦ by
        let Φ := (whiskeringLeft C' C AddCommGrpCat.{w}).obj φ
        have hnat := hS'.extClass_naturality (hS.map_of_exact Φ) ⟨α₁, α₂, α₃, h₁₂.symm, h₂₃.symm⟩
        simp only [L, L', Ext.precomp, Ext.bilinearComp_apply_apply, extComparison_apply,
          Ext.mapExactFunctor_comp]
        rw [Ext.mapExactFunctor_extClass Φ hS,
          Ext.comp_assoc _ _ _ (add_comm 1 n) (add_zero n) (add_comm 1 n),
          ← Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 n) (add_comm 1 n), ← hnat,
          Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (add_comm 1 n)] }
    (r := r + 1) h₂ h₁

/-- **Witnessed Čech descent for `extComparison`.** Given relations `R ⊆ E × L` and `R' ⊆ E' × L'`
with everywhere-existent witnesses and maps `(v, v₁)` preserving the relation, if the comparison on
`1`-witnessed points satisfies `BijectiveUpTo · (r + 1)` and on all `(m + 1)`-witnessed points
satisfies `BijectiveUpTo · r`, then the comparison along `v` satisfies `BijectiveUpTo · (r + 1)`. -/
theorem bijectiveUpTo_extComparison_free_of_witnessed (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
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
  have := isIso_witnessed_boundaryFromCoker_zero R hR
  have := isIso_witnessed_boundaryFromCoker_zero R' hR'
  refine (bijectiveUpTo_extComparison_iff_of_iso φ β
    (asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free)
    (asIso (Witnessed.boundaryFromCoker R' 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R') AddCommGrpCat.free) ?_).mp hc1
  have h0_eq : Functor.whiskerRight (Witnessed.functorZeroIso R').hom AddCommGrpCat.free ≫
      freeComparisonMap φ v =
      α 0 ≫ φ.whiskerLeft
        (Functor.whiskerRight (Witnessed.functorZeroIso R).hom AddCommGrpCat.free) :=
    whiskerRight_comp_freeComparisonMap φ (by
      ext D t
      exact (congrArg (v.app D) (Witnessed.functorZeroIso_hom_app R' D t)).trans
        (Witnessed.functorZeroIso_hom_app R (φ.obj D)
          ((witnessedComparison φ R R' v v₁ hrel 0).app D t)).symm)
  simp only [Iso.trans_hom, asIso_hom, Functor.isoWhiskerRight_hom, Category.assoc]
  rw [h0_eq, ← Category.assoc, hc_bd 0, Category.assoc, Functor.whiskerLeft_comp]

end ShortExactAndWitnessed

section FibresAndUniversalPoints

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}} {F' : C' ⥤ AddCommGrpCat.{max u v w}}

/-- If `cL` and `cL'` are coproduct cocones for families `X` and `X'` indexed by `J`, and a map
`v₁ : cL'.pt ⟶ φ ⋙ cL.pt` restricts on each summand `j` to `v_j : X' j ⟶ φ ⋙ X j` along which
the Ext comparison is bijective, then the Ext comparison is bijective along `v₁`. -/
lemma isExtComparisonBijective_of_coproduct
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
    [EnoughInjectives (C' ⥤ AddCommGrpCat.{max u v w})]
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {J : Type*} {X : J → C ⥤ Type (max u v w)} {X' : J → C' ⥤ Type (max u v w)}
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

/-- If `v : E' ⟶ φ ⋙ E` is the pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y` and the
comparison is bijective along the fibre projection of `u` over `t.app A x`, then it is bijective
along the fibre projection of `v` over `x`. -/
lemma isExtComparisonBijective_fiberOver_of_isPullback (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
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
theorem isExtComparisonBijective_of_fibres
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
    let L : C ⥤ Type (max u v w) :=
      { obj := fun B ↦ Σ x : E.Elements, (uliftCoyoneda.{max u w}.obj (Opposite.op x.obj)).obj B
        map := fun g ↦ TypeCat.ofHom fun p ↦ ⟨p.fst, ⟨p.snd.down ≫ g⟩⟩ }
    let q : L ⟶ E :=
      { app := fun _ ↦ TypeCat.ofHom fun p ↦ E.map p.snd.down p.fst.val
        naturality := fun _ _ g ↦ by ext p; exact E.map_comp_apply p.snd.down g p.fst.val }
    let L' : C' ⥤ Type (max u v w) :=
      { obj := fun D ↦ Σ x : E.Elements, (fiberOver φ v x.val).obj D
        map := fun g ↦ TypeCat.ofHom fun p ↦ ⟨p.fst, (fiberOver φ v p.fst.val).map g p.snd⟩ }
    let q' : L' ⟶ E' := { app := fun _ ↦ TypeCat.ofHom fun p ↦ p.snd.val.fst }
    let v₁ : L' ⟶ φ ⋙ L := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨p.fst, p.snd.val.snd⟩ }
    have hrel D e' l' (hl' : (e', l') ∈ (graphSubfunctor q').obj D) :
        (v.app D e', v₁.app D l') ∈ (graphSubfunctor q).obj (φ.obj D) :=
      l'.snd.property.symm.trans (congrArg (v.app D) hl')
    have hv₁_bij := isExtComparisonBijective_of_coproduct φ β
      (isColimitCofanSigma (fun x : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op x.obj)))
      (isColimitCofanSigma (fun x : E.Elements ↦ fiberOver φ v x.val)) v₁
      (fun x ↦ fiberOverProj φ v x.val) (fun _ ↦ rfl)
      (fun x ↦ isExtComparisonBijective_fiberOver_of_isPullback φ β hpb x.val (hfib x.obj x.val))
    have h0 := (bijectiveUpTo_extComparison_iff_of_iso φ β
      (Functor.isoWhiskerRight (witnessedOneIsoGraph q) AddCommGrpCat.free)
      (Functor.isoWhiskerRight (witnessedOneIsoGraph q') AddCommGrpCat.free)
      (whiskerRight_comp_freeComparisonMap φ (u := witnessedComparison φ _ _ v v₁ hrel 1)
        (by ext D l; exact Subtype.ext (Prod.ext l.snd.property rfl)))).mp
      (forall_bijective_iff_forall_bijectiveUpTo.mp hv₁_bij.bijective (r + 1))
    have hpbL : IsPullback v₁ q' (φ.whiskerLeft q) v :=
      IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr
        ⟨by ext p; exact p.snd.property.symm, fun ⟨x₁, ⟨⟨e₁, f₁⟩, _⟩⟩ ⟨x₂, ⟨⟨e₂, f₂⟩, _⟩⟩
            ⟨h₁, h₂⟩ ↦ by
          obtain rfl : x₁ = x₂ := congrArg Sigma.fst h₁
          injection h₁ with _ hf₂; obtain rfl : f₁ = f₂ := hf₂; obtain rfl : e₁ = e₂ := h₂; rfl,
         fun l e' hle' ↦ ⟨⟨l.fst, ⟨(e', l.snd), hle'.symm⟩⟩, rfl, rfl⟩⟩
    exact bijectiveUpTo_extComparison_free_of_witnessed φ β (graphSubfunctor q)
      (graphSubfunctor q')
      (fun A e ↦ ⟨⟨Functor.elementsMk E A e, ⟨𝟙 A⟩⟩, by simp [graphSubfunctor, q]⟩)
      (fun D e' ↦ ⟨⟨Functor.elementsMk E (φ.obj D) (v.app D e'),
        ⟨(e', ⟨𝟙 (φ.obj D)⟩), by simp⟩⟩, rfl⟩) v v₁ hrel h0 fun m ↦
      ih ({ app := fun _ ↦ TypeCat.ofHom fun s ↦ s.val.fst } ≫ t)
        ((isPullback_witnessedComparison_elements φ v L q L' q' v₁ hpbL _ _
          (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) hrel m).paste_vert hpb) fun A s ↦ hfib A s.val.fst

/-- A universal point over `y : Y.obj A` for `u : Y' ⟶ φ ⋙ Y`: a point `x : Y'.obj B` and a map
`s : A ⟶ φ.obj B` with `u.app B x = Y.map s y`, universal among all such pairs `(z, f)` over `y`,
such that `F.obj A → F.obj (φ.obj B) → F'.obj B` is bijective. -/
structure IsUnivPoint (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {Y : C ⥤ Type (max u v w)}
    {Y' : C' ⥤ Type (max u v w)} (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A)
    {B : C'} (x : Y'.obj B) (s : A ⟶ φ.obj B) : Prop where
  /-- The pair `(x, s)` lies over `y`. -/
  apply_eq_map : u.app B x = Y.map s y
  /-- Every pair `(z, f)` lying over `y` factors through `(x, s)` via a unique `g : B ⟶ D`. -/
  existsUnique_hom (D : C') (z : Y'.obj D) (f : A ⟶ φ.obj D) (hz : u.app D z = Y.map f y) :
    ∃! g : B ⟶ D, Y'.map g x = z ∧ s ≫ φ.map g = f
  /-- The coefficient map `F.obj A → F.obj (φ.obj B) → F'.obj B` is bijective. -/
  coeff_bijective : Function.Bijective fun a : F.obj A ↦ β.app B (F.map s a)

/-- The map `u : Y' ⟶ φ ⋙ Y` *has universal points* for `(φ, β)` if every point of `Y` admits a
universal point (`IsUnivPoint`) at which the coefficients agree. -/
def HasUniversalPoints (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {Y : C ⥤ Type (max u v w)}
    {Y' : C' ⥤ Type (max u v w)} (u : Y' ⟶ φ ⋙ Y) : Prop :=
  ∀ (A : C) (y : Y.obj A), ∃ (B : C') (x : Y'.obj B) (s : A ⟶ φ.obj B),
    IsUnivPoint φ β u y x s

namespace HasUniversalPoints

variable [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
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
  refine isExtComparisonBijective_of_fibres φ β t hpb fun A x ↦ ?_
  obtain ⟨B, z, s, huniv⟩ := hu A (t.app A x)
  let evalF : ∀ {D : C'}, (B ⟶ D) → (fiberOver φ u (t.app A x)).obj D :=
    fun g ↦ ⟨(Y'.map g z, ⟨s ≫ φ.map g⟩), by
      rw [NatTrans.naturality_apply u g z, huniv.apply_eq_map, Functor.comp_map,
        Functor.map_comp_apply]⟩
  let e' : (fiberOver φ u (t.app A x)).CorepresentableBy B :=
    { homEquiv := fun {D} ↦
        { toFun := evalF
          invFun := fun q ↦ (huniv.existsUnique_hom D q.val.fst q.val.snd.down q.property).choose
          left_inv := fun g ↦ ((huniv.existsUnique_hom D (Y'.map g z) (s ≫ φ.map g)
            (evalF g).property).unique
            (huniv.existsUnique_hom D (Y'.map g z) (s ≫ φ.map g)
              (evalF g).property).choose_spec.left
            ⟨rfl, rfl⟩)
          right_inv := fun q ↦ by
            have hspec :=
              (huniv.existsUnique_hom D q.val.fst q.val.snd.down q.property).choose_spec.left
            exact Subtype.ext (Prod.ext hspec.left (congrArg ULift.up hspec.right)) }
      homEquiv_comp := fun g h ↦ Subtype.ext (Prod.ext (Y'.map_comp_apply h g z)
        (congrArg ULift.up ((congrArg (s ≫ ·) (φ.map_comp h g)).trans
          (Category.assoc s (φ.map h) (φ.map g)).symm))) }
  let eA : (uliftCoyoneda.{max u w}.obj (Opposite.op A)).CorepresentableBy A :=
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op A))
  rw [eA.isExtComparisonBijective_iff_of_corepresentable e' φ β (fiberOverProj φ u (t.app A x))]
  have h2 : eA.homEquiv.symm ((fiberOverProj φ u (t.app A x)).app B (e'.homEquiv (𝟙 B))) = s :=
    (congrArg (s ≫ ·) (φ.map_id B)).trans (Category.comp_id s)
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

end FibresAndUniversalPoints

end CategoryTheory.Functor

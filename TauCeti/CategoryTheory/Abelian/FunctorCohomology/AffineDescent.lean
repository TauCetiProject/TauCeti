/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.CoveringPoints
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.AffineCover
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.ShortExact
import TauCeti.CategoryTheory.Yoneda

/-!
# Degree induction over affine covers

Let `ι` be a fully faithful functor from tests to `R`-algebras with covering points
(`CategoryTheory.Functor.HasCoveringPoints`). A graded family of maps on functors on tests that
is bijective on zero functors, satisfies the four-lemma step on short exact sequences and is
bijective on represented functors is bijective on the free abelian functor of every affinely
covered point functor. The proof is Čech descent along the covering point, by induction on the
degree, using that the witnessed tuples are again represented. Applied to `Ext` base change, it
shows that the free abelian functors of affinely covered point functors have flat base change.

* `CategoryTheory.Functor.IsAffinelyCovered.bijective_free`: the degree induction.
* `CategoryTheory.Functor.IsAffinelyCovered.hasFlatBaseChange`: flat base change for affinely
  covered points.

## Provenance

Adapted from `New.Variety.IsAffinelyCovered.devissage_bijective` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v a b t

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.Abelian ZeroObject

namespace CategoryTheory.Functor

variable {C : Type v} [Category.{u} C] {R : Type u} [CommRing R] (ι : C ⥤ CommAlgCat.{u} R)

/-- If `x` covers the points of `Y` and `y` covers the points of `A` in the image of `ι`, every
point of `Y` in the image of `ι` has a witness in the graph of the Yoneda map classified by
`Y.map y x`. -/
private theorem exists_mem_graph_coyonedaEquiv_symm {Y : CommAlgCat.{u} R ⥤ Type u}
    {A : CommAlgCat.{u} R} {x : Y.obj A}
    (hx : ∀ c : C, Function.Surjective (fun f : A ⟶ ι.obj c ↦ Y.map f x))
    {c : C} {y : A ⟶ ι.obj c} (hy : ∀ d : C, Function.Surjective (fun f : c ⟶ d ↦ y ≫ ι.map f))
    (d : C) (w : (ι ⋙ Y).obj d) :
    ∃ l : (ι ⋙ coyoneda.obj (Opposite.op (ι.obj c))).obj d,
      (w, l) ∈ (Subfunctor.graph (ι.whiskerLeft (coyonedaEquiv.symm (Y.map y x)))).obj d := by
  obtain ⟨η, hη⟩ := hx d w
  obtain ⟨g, hg⟩ := hy d η
  refine ⟨ι.map g, (Subfunctor.mem_graph_obj _ _).2 ?_⟩
  dsimp only at hg hη
  rw [whiskerLeft_app, coyonedaEquiv_symm_app_apply, ← Functor.map_comp_apply, hg, hη]

/-- A family that is bijective on zero functors and satisfies the four-lemma step transports
`BijectiveUpTo` along isomorphisms: apply the step to `0 ⟶ K ⟶ L`. -/
private theorem bijectiveUpTo_of_iso
    {X : (C ⥤ AddCommGrpCat.{u}) → ℕ → Type a} {Z : (C ⥤ AddCommGrpCat.{u}) → ℕ → Type b}
    {f : ∀ K n, X K n → Z K n}
    (hzero : ∀ {K}, IsZero K → ∀ n, Function.Bijective (f K n))
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{u})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    {K L : C ⥤ AddCommGrpCat.{u}} (e : K ≅ L) :
    ∀ r, BijectiveUpTo (f K) r → BijectiveUpTo (f L) r
  | 0, _ => bijectiveUpTo_zero _
  | r + 1, h =>
    have hS : (ShortComplex.mk (0 : 0 ⟶ K) e.hom zero_comp).ShortExact :=
      { exact := (ShortComplex.exact_iff_mono _ rfl).2 inferInstance
        mono_f := (isZero_zero _).mono _ }
    hstep hS h (forall_bijective_iff_forall_bijectiveUpTo.mp (hzero (isZero_zero _)) r)

variable [ι.Full] [ι.Faithful]

/-- If `ι` is fully faithful and has covering points, a family that is bijective on zero
functors (`hzero`), satisfies the degreewise four-lemma step on short exact sequences (`hstep`)
and is bijective on represented functors (`hrep`) is bijective on the free abelian functor on
the restriction to tests of every affinely covered `Y`. -/
theorem IsAffinelyCovered.bijective_free (hι : ι.HasCoveringPoints)
    {X : (C ⥤ AddCommGrpCat.{u}) → ℕ → Type a} {Z : (C ⥤ AddCommGrpCat.{u}) → ℕ → Type b}
    {f : ∀ K n, X K n → Z K n}
    (hzero : ∀ {K}, IsZero K → ∀ n, Function.Bijective (f K n))
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{u})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hrep : ∀ c : C, ∀ n,
      Function.Bijective (f (coyoneda.obj (Opposite.op c) ⋙ AddCommGrpCat.free) n))
    {Y : CommAlgCat.{u} R ⥤ Type u} (hY : Y.IsAffinelyCovered ι) :
    ∀ n : ℕ, Function.Bijective (f ((ι ⋙ Y) ⋙ AddCommGrpCat.free) n) := by
  refine forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  induction r generalizing Y with
  | zero => exact bijectiveUpTo_zero _
  | succ r ih =>
    by_cases hpoint : ∃ c : C, Nonempty (Y.obj (ι.obj c))
    · obtain ⟨d, ⟨w⟩⟩ := hpoint
      obtain ⟨A, x, hx⟩ := hY.exists_cover
      obtain ⟨c, y, hy⟩ := (hasCoveringPoints_iff ι).1 hι A ⟨d, ⟨(hx d w).choose⟩⟩
      let q := coyonedaEquiv.symm (Y.map y x)
      apply (Subfunctor.graph (ι.whiskerLeft q)).bijectiveUpTo_free_of_witnessed
        (exists_mem_graph_coyonedaEquiv_symm ι hx hy) hstep
      · -- the represented functor of `c` on tests is the restriction of that of `ι.obj c`
        let e := corepresentableByEquiv
          ((corepresentableByEquiv.symm (Iso.refl _)).whiskerLeft (.ofFullyFaithful ι)) ≪≫
            (Witnessed.functorOneGraphIso (ι.whiskerLeft q)).symm
        exact bijectiveUpTo_of_iso hzero hstep (isoWhiskerRight e AddCommGrpCat.free) _
          (forall_bijective_iff_forall_bijectiveUpTo.mp (hrep c) _)
      · intro m
        let U := Witnessed.functor (Subfunctor.graph q) (m + 2)
        have : U.IsCorepresentable := hY.isSeparated.isCorepresentable_witnessed_graph q (m + 1)
        have hU := (isAffinelyCovered_coyoneda ι U.coreprX).of_iso
          (corepresentableByEquiv U.corepresentableBy)
        -- restricting witnessed tuples along `ι` is the comparison map, a pullback of `𝟙`
        have hpb : IsPullback (𝟙 (ι ⋙ coyoneda.obj (Opposite.op (ι.obj c)))) (ι.whiskerLeft q)
            (ι.whiskerLeft q) (𝟙 (ι ⋙ Y)) := IsPullback.of_id_fst
        let κ := witnessedComparison ι (Subfunctor.graph q) (Subfunctor.graph (ι.whiskerLeft q))
          (𝟙 (ι ⋙ Y)) _ (Subfunctor.mem_graph_of_comm ι hpb.w) (m + 2)
        have : IsIso κ := (isPullback_witnessedComparison_graph ι hpb (m + 2)).isIso_fst_of_isIso
        exact bijectiveUpTo_of_iso hzero hstep (isoWhiskerRight (asIso κ).symm _) _ (ih hU)
    · have hZ : IsZero ((ι ⋙ Y) ⋙ AddCommGrpCat.free) := by
        apply IsZero.of_epi_eq_zero (𝟙 _)
        ext d : 2
        exact AddCommGrpCat.free_hom_ext fun x ↦ (hpoint ⟨d, ⟨x⟩⟩).elim
      exact forall_bijective_iff_forall_bijectiveUpTo.mp (hzero hZ) _

/-- If `ι` is fully faithful and has covering points, the free abelian functor on the
restriction to tests of an affinely covered `Y` has flat base change. -/
theorem IsAffinelyCovered.hasFlatBaseChange [HasExt.{t} (C ⥤ AddCommGrpCat.{u})]
    (hι : ι.HasCoveringPoints) {Y : CommAlgCat.{u} R ⥤ Type u} (hY : Y.IsAffinelyCovered ι) :
    HasFlatBaseChange.{t} ((ι ⋙ Y) ⋙ AddCommGrpCat.free) :=
  (hasFlatBaseChange_iff _).2 fun S _ M _ _ _ Φ ↦
    hY.bijective_free ι hι (f := fun K n ↦ (extBaseChange.{t} M K Φ n : _ → _))
      (fun hZ n ↦ bijective_extBaseChange_of_isZero hZ M Φ n)
      (fun hS ↦ bijectiveUpTo_extBaseChange_X₃_of_shortExact M Φ hS)
      (fun _ n ↦ hasFlatBaseChange_free.bijective S M Φ n)

end CategoryTheory.Functor

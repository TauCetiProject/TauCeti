/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.AffineCover
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.ShortExact

/-!
# Degree induction over affine covers

A functor `ι` from tests to `R`-algebras *has covering points* if every algebra with a point in
some test has one point through which all its points in tests factor
(`TauCeti.HasCoveringPoints`). For such a fully faithful `ι`, a graded family of maps on functors
on tests that satisfies the four-lemma step on short exact sequences and is bijective on
represented functors is bijective on the free abelian functor of every affinely covered point
functor. The proof is Čech descent along the covering point, by induction on the degree, using
that the witnessed tuples are again represented. Applied to `Ext` base change, it shows that
affinely covered point functors have flat base change.

* `TauCeti.HasCoveringPoints`: covering points of a functor of tests.
* `TauCeti.IsAffinelyCovered.bijective_free`: the degree induction.
* `TauCeti.IsAffinelyCovered.hasFlatBaseChange`: flat base change for affinely covered points.

## Provenance

Adapted from `New.Variety.IsAffinelyCovered.devissage_bijective` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v w a b t

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.MonoidalCategory TauCeti.Abelian TensorProduct

namespace TauCeti

variable {C : Type v} [Category.{u} C] {R : Type u} [CommRing R] (ι : C ⥤ CommAlgCat.{u} R)

/-- A functor of tests has covering points if a point of an algebra in any test gives rise to
one point through which every point of that algebra in a test factors. -/
def HasCoveringPoints : Prop :=
  ∀ (A : CommAlgCat.{u} R), (∃ c : C, Nonempty (A ⟶ ι.obj c)) →
    ∃ (c : C) (x : A ⟶ ι.obj c), ∀ d : C,
      Function.Surjective (fun f : c ⟶ d ↦ x ≫ ι.map f)

/-- A uniform factorization of all points of each algebra gives the covering-point property. -/
theorem hasCoveringPoints_iff :
    HasCoveringPoints ι ↔
      ∀ (A : CommAlgCat.{u} R), (∃ c : C, Nonempty (A ⟶ ι.obj c)) →
        ∃ (c : C) (x : A ⟶ ι.obj c), ∀ d : C,
          Function.Surjective (fun f : c ⟶ d ↦ x ≫ ι.map f) :=
  Iff.rfl

private def whiskerLeftWitnessedGraphIso {Y L : CommAlgCat.{u} R ⥤ Type u} (q : L ⟶ Y)
    (m : ℕ) :
    ι ⋙ Witnessed.functor (Subfunctor.graph q) m ≅
      Witnessed.functor (Subfunctor.graph (ι.whiskerLeft q)) m :=
  NatIso.ofComponents (fun c ↦
    ({ toFun := fun z ↦ ⟨z.val, fun i ↦ (Subfunctor.mem_graph_obj (ι.whiskerLeft q) _).2
          ((Subfunctor.mem_graph_obj q _).1 (z.property i))⟩
       invFun := fun z ↦ ⟨z.val, fun i ↦ (Subfunctor.mem_graph_obj q _).2
          ((Subfunctor.mem_graph_obj (ι.whiskerLeft q) _).1 (z.property i))⟩
       left_inv := fun _ ↦ Subtype.ext rfl
       right_inv := fun _ ↦ Subtype.ext rfl } :
        (ι ⋙ Witnessed.functor (Subfunctor.graph q) m).obj c ≃
          (Witnessed.functor (Subfunctor.graph (ι.whiskerLeft q)) m).obj c).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- The map from the points of `ι.obj c` to `Y` given by a covering point `x` of `Y` at `A`
and a point `y : A ⟶ ι.obj c`. -/
private def coverMap {Y : CommAlgCat.{u} R ⥤ Type u} {A : CommAlgCat.{u} R} (x : Y.obj A)
    {c : C} (y : A ⟶ ι.obj c) : coyoneda.obj (Opposite.op (ι.obj c)) ⟶ Y where
  app B := TypeCat.ofHom fun g ↦ Y.map (y ≫ g) x
  naturality B D g := by
    apply ConcreteCategory.hom_ext
    intro f
    exact ConcreteCategory.congr_hom (Y.map_comp (y ≫ f) g) x

/-- If `x` covers the points of `Y` and `y` covers the points of `A` in the image of `ι`, every
point of `Y` in the image of `ι` has a witness in the graph of `coverMap`. -/
private theorem exists_mem_graph_coverMap {Y : CommAlgCat.{u} R ⥤ Type u}
    {A : CommAlgCat.{u} R} {x : Y.obj A}
    (hx : ∀ c : C, Function.Surjective (fun f : A ⟶ ι.obj c ↦ Y.map f x))
    {c : C} {y : A ⟶ ι.obj c} (hy : ∀ d : C, Function.Surjective (fun f : c ⟶ d ↦ y ≫ ι.map f))
    (d : C) (w : (ι ⋙ Y).obj d) :
    ∃ l : (ι ⋙ coyoneda.obj (Opposite.op (ι.obj c))).obj d,
      (w, l) ∈ (Subfunctor.graph (ι.whiskerLeft (coverMap ι x y))).obj d := by
  obtain ⟨η, hη⟩ := hx d w
  obtain ⟨g, hg⟩ := hy d η
  refine ⟨ι.map g, (Subfunctor.mem_graph_obj _ _).2 ?_⟩
  change Y.map (y ≫ ι.map g) x = w
  change y ≫ ι.map g = η at hg
  rw [hg]
  exact hη

variable [ι.Full] [ι.Faithful]

private noncomputable def coyonedaIsoWhiskered (c : C) :
    coyoneda.obj (Opposite.op c) ≅ ι ⋙ coyoneda.obj (Opposite.op (ι.obj c)) :=
  NatIso.ofComponents (fun d ↦ ((Functor.FullyFaithful.ofFullyFaithful ι).homEquiv
    (X := c) (Y := d)).toIso) fun f ↦
      ConcreteCategory.hom_ext _ _ fun g ↦ ι.map_comp g f

/-- A family satisfying the degreewise four-lemma step is bijective on the free abelian functor
of the points of a relative affine cover, provided it is bijective on represented points. -/
theorem IsAffinelyCovered.bijective_free (hι : HasCoveringPoints ι)
    {X : (C ⥤ AddCommGrpCat.{u}) → ℕ → Type a} {Z : (C ⥤ AddCommGrpCat.{u}) → ℕ → Type b}
    {f : ∀ K n, X K n → Z K n}
    (hzero : ∀ {K}, IsZero K → ∀ n, Function.Bijective (f K n))
    (hiso : ∀ {K L}, (K ≅ L) → ∀ (r : ℕ), BijectiveUpTo (f K) r → BijectiveUpTo (f L) r)
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{u})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hrep : ∀ c : C, ∀ n,
      Function.Bijective (f (coyoneda.obj (Opposite.op c) ⋙ AddCommGrpCat.free) n))
    {Y : CommAlgCat.{u} R ⥤ Type u} (hY : IsAffinelyCovered ι Y) :
    ∀ n : ℕ, Function.Bijective (f ((ι ⋙ Y) ⋙ AddCommGrpCat.free) n) := by
  refine forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  induction r generalizing Y with
  | zero => exact bijectiveUpTo_zero _
  | succ r ih =>
    by_cases hpoint : ∃ c : C, Nonempty (Y.obj (ι.obj c))
    · obtain ⟨d, ⟨w⟩⟩ := hpoint
      obtain ⟨A, x, hx⟩ := hY.exists_cover
      obtain ⟨c, y, hy⟩ := hι A ⟨d, ⟨(hx d w).choose⟩⟩
      let q := coverMap ι x y
      let R := Subfunctor.graph (ι.whiskerLeft q)
      have hR := exists_mem_graph_coverMap ι hx hy
      apply R.bijectiveUpTo_free_of_witnessed hR hstep
      · let e := coyonedaIsoWhiskered ι c ≪≫ (Witnessed.functorOneGraphIso (ι.whiskerLeft q)).symm
        exact hiso (Functor.isoWhiskerRight e AddCommGrpCat.free) _
          (forall_bijective_iff_forall_bijectiveUpTo.mp (hrep c) _)
      · intro m
        let U := Witnessed.functor (Subfunctor.graph q) (m + 2)
        have : U.IsCorepresentable := isCorepresentable_witnessed_graph_of_separated hY.separated q
          (m + 1)
        let e := Functor.corepresentableByEquiv U.corepresentableBy
        have hU := (isAffinelyCovered_coyoneda ι U.coreprX).of_iso e
        exact hiso (Functor.isoWhiskerRight (whiskerLeftWitnessedGraphIso ι q _) _) _ (ih hU)
    · have hZ : IsZero ((ι ⋙ Y) ⋙ AddCommGrpCat.free) := by
        apply IsZero.of_epi_eq_zero (𝟙 _)
        ext d : 2
        exact AddCommGrpCat.free_hom_ext fun x ↦ (hpoint ⟨d, ⟨x⟩⟩).elim
      exact forall_bijective_iff_forall_bijectiveUpTo.mp (hzero hZ) _

/-- Affinely covered point functors on tests have flat base change. -/
theorem IsAffinelyCovered.hasFlatBaseChange [HasExt.{t} (C ⥤ AddCommGrpCat.{u})]
    (hι : HasCoveringPoints ι) {Y : CommAlgCat.{u} R ⥤ Type u} (hY : IsAffinelyCovered ι Y) :
    HasFlatBaseChange.{t} ((ι ⋙ Y) ⋙ AddCommGrpCat.free) := by
  refine (hasFlatBaseChange_iff _).2 fun S _ M _ _ _ Φ ↦
    hY.bijective_free ι hι (f := fun K n ↦ (extBaseChange.{t} M K Φ n : _ → _))
      (fun hZ n ↦ bijective_extBaseChange_of_isZero hZ M Φ n) ?_
      (fun hS ↦ bijectiveUpTo_extBaseChange_X₃_of_shortExact M Φ hS)
      (fun c n ↦ hasFlatBaseChange_free.bijective S M Φ n)
  intro K L e r h
  refine bijectiveUpTo_def.2 fun n ↦ ?_
  let e₁ := (ExtWithAction.precompLinearEquiv (moduleScalarAction Φ) e n).lTensor M
  let e₂ := ExtWithAction.precompLinearEquiv
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M))) e n
  have hcomp (x : M ⊗[S] ExtWithAction (moduleScalarAction Φ) L n) :
      e₂ (extBaseChange.{t} M L Φ n x) = extBaseChange.{t} M K Φ n (e₁ x) := by
    have hh : e₂.toLinearMap.comp (extBaseChange.{t} M L Φ n) =
        (extBaseChange.{t} M K Φ n).comp e₁.toLinearMap := by
      refine TensorProduct.ext' fun m y ↦ (ExtWithAction.toExt _).injective ?_
      simp only [e₁, e₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.lTensor_tmul, ExtWithAction.toExt_precompLinearEquiv, extBaseChange_tmul]
      exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
    exact LinearMap.congr_fun hh x
  refine ⟨fun hn x y hxy ↦ ?_, fun hn y ↦ ?_⟩
  · exact e₁.injective (h.injective hn ((hcomp x).symm.trans ((congrArg e₂ hxy).trans (hcomp y))))
  · obtain ⟨x, hx⟩ := h.surjective hn (e₂ y)
    exact ⟨e₁.symm x, e₂.injective ((hcomp _).trans (by simpa using hx))⟩


end TauCeti

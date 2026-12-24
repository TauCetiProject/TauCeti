/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Colimits
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle

/-!
# Affine covers and equality loci of witnesses

Let `ι` be a functor from a category of tests to `R`-algebras. A set-valued functor `Y` on
`R`-algebras is *affinely covered* relative to `ι` when it is separated
(`CategoryTheory.Functor.IsSeparated` for the underlying rings) and has one point whose images
exhaust its points over tests (`TauCeti.IsAffinelyCovered`). Represented functors are affinely
covered, and so is anything isomorphic to one. For a map `q` from the points of `D` into a
separated `Y`, the tuples of points of `D` with a common image under `q` are corepresented by a
quotient of a finite coproduct of copies of `D`; these are the Čech objects of the degree
induction for affine covers.

* `TauCeti.IsAffinelyCovered`: affine covers relative to a functor of test algebras.
* `TauCeti.isAffinelyCovered_coyoneda`, `TauCeti.IsAffinelyCovered.of_iso`: the represented case
  and transport along isomorphisms.
* `TauCeti.isCorepresentable_witnessed_graph_of_separated`: corepresentability of the witnessed
  tuples.

## Provenance

Adapted from `New.Variety.IsAffinelyCovered` and `New.Variety.isAffinelyCovered_cech` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- An affine cover relative to a functor of test algebras consists of separated points and one
point whose images exhaust all the points over tests. -/
structure IsAffinelyCovered {C : Type v} [Category.{w} C] (ι : C ⥤ CommAlgCat.{u} R)
    (Y : CommAlgCat.{u} R ⥤ Type u) : Prop where
  separated : Y.IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
  exists_cover : ∃ (A : CommAlgCat.{u} R) (x : Y.obj A),
    ∀ c : C, Function.Surjective (fun f : A ⟶ ι.obj c ↦ Y.map f x)

/-- The points of an algebra are affinely covered relative to any functor of test algebras. -/
theorem isAffinelyCovered_coyoneda {C : Type v} [Category.{w} C] (ι : C ⥤ CommAlgCat.{u} R)
    (A : CommAlgCat.{u} R) : IsAffinelyCovered ι (coyoneda.obj (Opposite.op A)) :=
  ⟨(Functor.corepresentableByEquiv.symm (Iso.refl _)).isSeparated, A, 𝟙 A,
    fun _ f ↦ ⟨f, Category.id_comp f⟩⟩

/-- An isomorphism carries the separating ideals and a covering point from one algebra
functor to another. -/
theorem IsAffinelyCovered.of_iso {C : Type v} [Category.{w} C] {ι : C ⥤ CommAlgCat.{u} R}
    {Y Z : CommAlgCat.{u} R ⥤ Type u} (hY : IsAffinelyCovered ι Y) (e : Y ≅ Z) :
    IsAffinelyCovered ι Z := by
  refine ⟨?_, ?_⟩
  · exact hY.separated.of_mono e.inv
  · obtain ⟨A, x, hx⟩ := hY.exists_cover
    refine ⟨A, e.hom.app A x, fun c z ↦ ?_⟩
    obtain ⟨f, hf⟩ := hx c (e.inv.app (ι.obj c) z)
    have hf' : Y.map f x = e.inv.app (ι.obj c) z := hf
    use f
    change Z.map f (e.hom.app A x) = z
    rw [← NatTrans.naturality_apply e.hom f x, hf']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (ι.obj c)) z

section Witnessed

variable {Y : CommAlgCat.{u} R ⥤ Type u}
  (hY : Y.IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}))
  {D : CommAlgCat.{u} R}
  (q : coyoneda.obj (Opposite.op D) ⟶ Y) (m : ℕ)

/-- The coproduct of `m + 1` copies of `D`, which carries the universal tuple of points. -/
private noncomputable abbrev witnessCoproduct : CommAlgCat.{u} R :=
  ∐ fun _ : Fin (m + 1) ↦ D

/-- The `i`-th inclusion into `witnessCoproduct`. -/
private noncomputable abbrev witnessInclusion (i : Fin (m + 1)) :
    D ⟶ witnessCoproduct m (D := D) :=
  Sigma.ι (fun _ : Fin (m + 1) ↦ D) i

/-- The ideal cutting out the equality of the `i + 1`-st and the zeroth universal points. -/
private noncomputable def witnessIdeal (i : Fin m) : Ideal (witnessCoproduct m (D := D)) :=
  (isSeparated_iff.1 hY (q.app _ (witnessInclusion m i.succ))
    (q.app _ (witnessInclusion m 0))).choose

/-- A map out of the coproduct identifies the two points exactly when it kills `witnessIdeal`. -/
private theorem witnessIdeal_spec (i : Fin m) {B : CommAlgCat.{u} R}
    (f : witnessCoproduct m (D := D) ⟶ B) :
    q.app B (witnessInclusion m i.succ ≫ f) = q.app B (witnessInclusion m 0 ≫ f) ↔
      witnessIdeal hY q m i ≤ RingHom.ker f.hom.toRingHom := by
  have natural (j : Fin (m + 1)) : q.app B (witnessInclusion m j ≫ f) =
      Y.map f (q.app _ (witnessInclusion m j)) :=
    NatTrans.naturality_apply q f (witnessInclusion m j)
  rw [natural, natural]
  exact (isSeparated_iff.1 hY (q.app _ (witnessInclusion m i.succ))
    (q.app _ (witnessInclusion m 0))).choose_spec f

/-- The quotient of the coproduct by all equality ideals. -/
private noncomputable abbrev witnessQuotient : CommAlgCat.{u} R :=
  CommAlgCat.of R (witnessCoproduct m (D := D) ⧸ ⨆ i, witnessIdeal hY q m i)

/-- The quotient map onto `witnessQuotient`. -/
private noncomputable abbrev witnessQuotientMap :
    witnessCoproduct m (D := D) ⟶ witnessQuotient hY q m :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R _)

/-- A witnessed tuple gives the map out of the coproduct. -/
private noncomputable abbrev witnessDesc {B : CommAlgCat.{u} R}
    (z : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B) :
    witnessCoproduct m (D := D) ⟶ B :=
  Sigma.desc z.val.snd

/-- The map of a witnessed tuple kills every equality ideal. -/
private theorem le_ker_witnessDesc {B : CommAlgCat.{u} R}
    (z : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B) :
    ⨆ i, witnessIdeal hY q m i ≤ RingHom.ker (witnessDesc q m z).hom.toRingHom := by
  apply iSup_le
  intro i
  apply (witnessIdeal_spec hY q m i (witnessDesc q m z)).1
  simpa only [witnessInclusion, witnessDesc, Sigma.ι_comp_desc] using
    ((Subfunctor.mem_graph_obj _ _).1 (z.property i.succ)).trans
      (((Subfunctor.mem_graph_obj _ _).1 (z.property 0)).symm)

/-- A witnessed tuple gives the map out of the quotient. -/
private noncomputable def witnessLift {B : CommAlgCat.{u} R}
    (z : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B) :
    witnessQuotient hY q m ⟶ B :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (witnessDesc q m z).hom (le_ker_witnessDesc hY q m z))

/-- `witnessLift` factors the map of a witnessed tuple through the quotient. -/
private theorem witnessQuotientMap_comp_witnessLift {B : CommAlgCat.{u} R}
    (z : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B) :
    witnessQuotientMap hY q m ≫ witnessLift hY q m z = witnessDesc q m z :=
  rfl

/-- The universal points in the quotient agree after `q`. -/
private theorem app_witnessInclusion_comp_witnessQuotientMap (i : Fin (m + 1)) :
    q.app _ (witnessInclusion m i ≫ witnessQuotientMap hY q m) =
      q.app _ (witnessInclusion m 0 ≫ witnessQuotientMap hY q m) := by
  have hk : ⨆ i, witnessIdeal hY q m i ≤ RingHom.ker (witnessQuotientMap hY q m).hom.toRingHom :=
    fun x hx ↦ (Ideal.Quotient.eq_zero_iff_mem).2 hx
  exact Fin.cases rfl (fun j ↦ (witnessIdeal_spec hY q m j _).2
    ((le_iSup (witnessIdeal hY q m) j).trans hk)) i

/-- A map out of the quotient gives a witnessed tuple. -/
private noncomputable def witnessOfHom {B : CommAlgCat.{u} R} (f : witnessQuotient hY q m ⟶ B) :
    (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B :=
  ⟨(q.app B ((witnessInclusion m 0 ≫ witnessQuotientMap hY q m) ≫ f),
      fun i ↦ (witnessInclusion m i ≫ witnessQuotientMap hY q m) ≫ f),
    fun i ↦ (Subfunctor.mem_graph_obj _ _).2 <| by
      change q.app B ((witnessInclusion m i ≫ witnessQuotientMap hY q m) ≫ f) =
        q.app B ((witnessInclusion m 0 ≫ witnessQuotientMap hY q m) ≫ f)
      have natural (g : D ⟶ witnessQuotient hY q m) : q.app B (g ≫ f) = Y.map f (q.app _ g) :=
        NatTrans.naturality_apply q f g
      rw [natural, natural, app_witnessInclusion_comp_witnessQuotientMap]⟩

/-- The witnessed tuples of `q` are corepresented by `witnessQuotient`. -/
private noncomputable def witnessedCorepresentableBy :
    (Witnessed.functor (Subfunctor.graph q) (m + 1)).CorepresentableBy
      (witnessQuotient hY q m) where
  homEquiv :=
    { toFun := witnessOfHom hY q m
      invFun := witnessLift hY q m
      left_inv f := by
        have hw : witnessDesc q m (witnessOfHom hY q m f) = witnessQuotientMap hY q m ≫ f :=
          Sigma.hom_ext _ _ fun i ↦ by
            rw [Sigma.ι_comp_desc]
            exact Category.assoc _ _ _
        apply CommAlgCat.hom_ext
        ext x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ConcreteCategory.congr_hom
          ((witnessQuotientMap_comp_witnessLift hY q m _).trans hw) x
      right_inv z := by
        have hw (i : Fin (m + 1)) :
            (witnessInclusion m i ≫ witnessQuotientMap hY q m) ≫ witnessLift hY q m z =
              z.val.snd i := by
          rw [Category.assoc, witnessQuotientMap_comp_witnessLift, Sigma.ι_comp_desc]
        exact Subtype.ext (Prod.ext
          ((congrArg (q.app _) (hw 0)).trans ((Subfunctor.mem_graph_obj _ _).1 (z.property 0)))
          (funext hw)) }
  homEquiv_comp {B B'} f g := by
    refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ (Category.assoc _ _ _).symm))
    change q.app B' ((witnessInclusion m 0 ≫ witnessQuotientMap hY q m) ≫ g ≫ f) =
      Y.map f (q.app B ((witnessInclusion m 0 ≫ witnessQuotientMap hY q m) ≫ g))
    rw [← Category.assoc]
    exact NatTrans.naturality_apply q f _

include hY in
/-- The witness functor of a map from represented points into a separated algebra functor is
corepresentable. The representing algebra is the quotient of the finite coproduct by all
comparison ideals. -/
theorem isCorepresentable_witnessed_graph_of_separated :
    (Witnessed.functor (Subfunctor.graph q) (m + 1)).IsCorepresentable :=
  ⟨_, ⟨witnessedCorepresentableBy hY q m⟩⟩

end Witnessed

end TauCeti

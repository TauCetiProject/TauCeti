/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle

/-!
# Affine covers and equality loci of witnesses

Let `ι` be a functor from a category of tests to `R`-algebras. A set-valued functor `Y` on
`R`-algebras is *affinely covered* relative to `ι` when it is separated
(`CategoryTheory.Functor.IsSeparated` for the underlying rings) and has one point whose images
exhaust its points over tests (`CategoryTheory.Functor.IsAffinelyCovered`). Represented
functors are affinely covered, and so is anything isomorphic to one. For a map `q` from the
points of `D` into a separated `Y`, the tuples of points of `D` with a common image under `q` are
corepresented by a quotient of a finite coproduct of copies of `D`; these are the Čech objects of
the degree induction for affine covers.

* `CategoryTheory.Functor.IsAffinelyCovered`: affine covers relative to a functor of test
  algebras.
* `CategoryTheory.Functor.isAffinelyCovered_coyoneda`,
  `CategoryTheory.Functor.IsAffinelyCovered.of_iso`: the represented case and transport along
  isomorphisms.
* `CategoryTheory.Functor.IsSeparated.isCorepresentable_witnessed_graph`: corepresentability of the
  witnessed tuples.

## Provenance

Adapted from `New.Variety.IsAffinelyCovered` and `New.Variety.isAffinelyCovered_cech` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {R : Type u} [CommRing R]

/-- A functor `Y` on `R`-algebras is affinely covered relative to a functor `ι` of test algebras
if it is separated and has one point whose images exhaust all its points over tests. -/
structure IsAffinelyCovered (Y : CommAlgCat.{u} R ⥤ Type u) {C : Type v} [Category.{w} C]
    (ι : C ⥤ CommAlgCat.{u} R) : Prop where
  isSeparated : Y.IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
  exists_cover : ∃ (A : CommAlgCat.{u} R) (x : Y.obj A),
    ∀ c : C, Function.Surjective (fun f : A ⟶ ι.obj c ↦ Y.map f x)

/-- The points of an algebra are affinely covered relative to any functor of test algebras. -/
theorem isAffinelyCovered_coyoneda {C : Type v} [Category.{w} C] (ι : C ⥤ CommAlgCat.{u} R)
    (A : CommAlgCat.{u} R) : (coyoneda.obj (Opposite.op A)).IsAffinelyCovered ι :=
  ⟨(CorepresentableBy.coyoneda (Opposite.op A)).isSeparated, A, 𝟙 A,
    fun _ f ↦ ⟨f, Category.id_comp f⟩⟩

/-- A functor isomorphic to an affinely covered functor is affinely covered. -/
theorem IsAffinelyCovered.of_iso {C : Type v} [Category.{w} C] {ι : C ⥤ CommAlgCat.{u} R}
    {Y Z : CommAlgCat.{u} R ⥤ Type u} (hY : Y.IsAffinelyCovered ι) (e : Y ≅ Z) :
    Z.IsAffinelyCovered ι := by
  refine ⟨?_, ?_⟩
  · exact hY.isSeparated.of_mono e.inv
  · obtain ⟨A, x, hx⟩ := hY.exists_cover
    refine ⟨A, e.hom.app A x, fun c z ↦ ?_⟩
    obtain ⟨f, hf⟩ := hx c (e.inv.app (ι.obj c) z)
    have hf' : Y.map f x = e.inv.app (ι.obj c) z := hf
    use f
    dsimp only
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

/-- The sum of all equality ideals. -/
private noncomputable abbrev witnessIdealSup : Ideal (witnessCoproduct m (D := D)) :=
  ⨆ i, witnessIdeal hY q m i

/-- A witnessed tuple gives the map out of the coproduct. -/
private noncomputable abbrev witnessDesc {B : CommAlgCat.{u} R}
    (z : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B) :
    witnessCoproduct m (D := D) ⟶ B :=
  Sigma.desc z.val.snd

/-- The map of a witnessed tuple kills every equality ideal. -/
private theorem witnessDesc_eq_zero {B : CommAlgCat.{u} R}
    (z : (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B) :
    ∀ a ∈ witnessIdealSup hY q m, (witnessDesc q m z).hom a = 0 := by
  suffices h : witnessIdealSup hY q m ≤ RingHom.ker (witnessDesc q m z).hom.toRingHom from
    fun a ha ↦ RingHom.mem_ker.1 (h ha)
  refine iSup_le fun i ↦ ?_
  apply (witnessIdeal_spec hY q m i (witnessDesc q m z)).1
  simpa only [witnessInclusion, witnessDesc, Sigma.ι_comp_desc] using
    ((Subfunctor.mem_graph_obj _ _).1 (z.property i.succ)).trans
      (((Subfunctor.mem_graph_obj _ _).1 (z.property 0)).symm)

/-- The universal points in the quotient agree after `q`. -/
private theorem app_witnessInclusion_comp_quotientMk (i : Fin (m + 1)) :
    q.app _ (witnessInclusion m i ≫ CommAlgCat.quotientMk (witnessIdealSup hY q m)) =
      q.app _ (witnessInclusion m 0 ≫ CommAlgCat.quotientMk (witnessIdealSup hY q m)) := by
  have hk : witnessIdealSup hY q m ≤
      RingHom.ker (CommAlgCat.quotientMk (witnessIdealSup hY q m)).hom.toRingHom :=
    fun x hx ↦ RingHom.mem_ker.2 ((CommAlgCat.quotientMk_apply _ x).trans
      (Ideal.Quotient.eq_zero_iff_mem.2 hx))
  exact Fin.cases rfl (fun j ↦ (witnessIdeal_spec hY q m j _).2
    ((le_iSup (witnessIdeal hY q m) j).trans hk)) i

/-- A map out of the quotient gives a witnessed tuple. -/
private noncomputable def witnessOfHom {B : CommAlgCat.{u} R}
    (f : CommAlgCat.of R (witnessCoproduct m (D := D) ⧸ witnessIdealSup hY q m) ⟶ B) :
    (Witnessed.functor (Subfunctor.graph q) (m + 1)).obj B :=
  ⟨(q.app B ((witnessInclusion m 0 ≫ CommAlgCat.quotientMk _) ≫ f),
      fun i ↦ (witnessInclusion m i ≫ CommAlgCat.quotientMk _) ≫ f),
    fun i ↦ (Subfunctor.mem_graph_obj _ _).2 <| by
      dsimp only
      have natural
          (g : D ⟶ CommAlgCat.of R (witnessCoproduct m (D := D) ⧸ witnessIdealSup hY q m)) :
          q.app B (g ≫ f) = Y.map f (q.app _ g) :=
        NatTrans.naturality_apply q f g
      rw [natural, natural, app_witnessInclusion_comp_quotientMk]⟩

/-- The base point of `witnessOfHom f`. -/
private lemma witnessOfHom_val_fst {B : CommAlgCat.{u} R}
    (f : CommAlgCat.of R (witnessCoproduct m (D := D) ⧸ witnessIdealSup hY q m) ⟶ B) :
    (witnessOfHom hY q m f).val.fst =
      q.app B ((witnessInclusion m 0 ≫ CommAlgCat.quotientMk _) ≫ f) :=
  rfl

/-- The witnesses of `witnessOfHom f`. -/
private lemma witnessOfHom_val_snd {B : CommAlgCat.{u} R}
    (f : CommAlgCat.of R (witnessCoproduct m (D := D) ⧸ witnessIdealSup hY q m) ⟶ B)
    (i : Fin (m + 1)) :
    (witnessOfHom hY q m f).val.snd i = (witnessInclusion m i ≫ CommAlgCat.quotientMk _) ≫ f :=
  rfl

/-- `witnessOfHom` is natural in the target. -/
private lemma witnessOfHom_comp {B B' : CommAlgCat.{u} R} (f : B ⟶ B')
    (g : CommAlgCat.of R (witnessCoproduct m (D := D) ⧸ witnessIdealSup hY q m) ⟶ B) :
    witnessOfHom hY q m (g ≫ f) =
      (Witnessed.functor (Subfunctor.graph q) (m + 1)).map f (witnessOfHom hY q m g) := by
  refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
  · rw [witnessOfHom_val_fst, Witnessed.functor_map_apply_fst, witnessOfHom_val_fst,
      ← Category.assoc]
    exact NatTrans.naturality_apply q f _
  · rw [witnessOfHom_val_snd, Witnessed.functor_map_apply_snd, witnessOfHom_val_snd]
    exact (Category.assoc _ _ _).symm

/-- The witnessed tuples of `q` are corepresented by the quotient of the coproduct by all
equality ideals. -/
private noncomputable def witnessedCorepresentableBy :
    (Witnessed.functor (Subfunctor.graph q) (m + 1)).CorepresentableBy
      (CommAlgCat.of R (witnessCoproduct m (D := D) ⧸ witnessIdealSup hY q m)) where
  homEquiv :=
    { toFun := witnessOfHom hY q m
      invFun z := CommAlgCat.quotientLift (witnessDesc q m z) (witnessDesc_eq_zero hY q m z)
      left_inv f := by
        have hw : witnessDesc q m (witnessOfHom hY q m f) = CommAlgCat.quotientMk _ ≫ f :=
          Sigma.hom_ext _ _ fun i ↦ by
            rw [Sigma.ι_comp_desc, witnessOfHom_val_snd, Category.assoc]
        exact (cancel_epi (CommAlgCat.quotientMk _)).1
          ((CommAlgCat.quotientMk_comp_quotientLift _ _).trans hw)
      right_inv z := by
        have hw (i : Fin (m + 1)) :
            (witnessInclusion m i ≫ CommAlgCat.quotientMk _) ≫
                CommAlgCat.quotientLift (witnessDesc q m z) (witnessDesc_eq_zero hY q m z) =
              z.val.snd i := by
          rw [Category.assoc, CommAlgCat.quotientMk_comp_quotientLift, Sigma.ι_comp_desc]
        exact Subtype.ext (Prod.ext
          ((congrArg (q.app _) (hw 0)).trans ((Subfunctor.mem_graph_obj _ _).1 (z.property 0)))
          (funext hw)) }
  homEquiv_comp f g := witnessOfHom_comp hY q m f g

include hY in
/-- The witness functor of a map from represented points into a separated algebra functor is
corepresentable. The representing algebra is the quotient of the finite coproduct by all
comparison ideals. -/
theorem IsSeparated.isCorepresentable_witnessed_graph :
    (Witnessed.functor (Subfunctor.graph q) (m + 1)).IsCorepresentable :=
  ⟨_, ⟨witnessedCorepresentableBy hY q m⟩⟩

end Witnessed

end CategoryTheory.Functor

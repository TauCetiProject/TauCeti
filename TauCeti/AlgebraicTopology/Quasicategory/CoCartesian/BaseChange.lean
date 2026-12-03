/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Change of base for coCartesian transports

In a pullback square of simplicial sets, a chosen coCartesian transport along the image of
an edge of the new base pulls back to a transport along that edge. Its functor is conjugated
by the canonical isomorphisms of fibres, and its homotopy is the pullback lift of the original
homotopy and the base edge. These formulas also compare families of transports into products
of target fibres, as used by Segal conditions on categories of operators.

## Main declarations

* `SSet.CoCartesianTransport.baseChange`: pullback of a chosen transport.
* `SSet.CoCartesianTransport.baseChange_id` and `baseChange_paste_horiz`: compatibility
  with identity and iterated change of base.
* `SSet.CoCartesianTransport.piFunctor_baseChange`: comparison of the product maps.

## References

* J. Lurie, *Higher Topos Theory*, Remark 2.4.1.9.
* J. Lurie, *Higher Algebra*, §§4.1.1 and 4.2.1.
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.CoCartesianTransport

variable {X S X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S}
  {b : S' ⟶ S}

/-- Pull back a chosen coCartesian transport along a pullback square. -/
noncomputable def baseChange {s r : S' _⦋0⦌} {e : Edge s r}
    (T : CoCartesianTransport p (e.map b)) (sq : IsPullback t p' p b) :
    CoCartesianTransport p' e where
  functor := (fiber.isoOfIsPullback sq s).hom ≫ T.functor ≫ (fiber.isoOfIsPullback sq r).inv
  homotopy := sq.lift ((fiber.isoOfIsPullback sq s).hom ▷ Δ[1] ≫ T.homotopy)
    (snd _ _ ≫ yonedaEquiv.symm e.edge) (by
      simp [← yonedaEquiv_symm_comp])
  ι₀_homotopy := by
    apply sq.hom_ext
    · simp
    · simp only [Category.assoc, sq.lift_snd, ι₀_snd_assoc, const_comp,
        Edge.yonedaEquiv_symm_edge_app_zero, fiber.ι_comp]
  ι₁_homotopy := by
    apply sq.hom_ext
    · simp
    · simp only [Category.assoc, sq.lift_snd, ι₁_snd_assoc, const_comp,
        Edge.yonedaEquiv_symm_edge_app_one, comp_const, fiber.ι_comp]
  homotopy_comp := by simp
  isCoCartesian x := by
    apply Edge.IsCoCartesian.of_isPullback sq
    apply (T.isCoCartesian ((fiber.isoOfIsPullback sq s).hom.app _ x)).of_edge_eq
    simp only [Edge.mk'_edge, Edge.map_edge, ← yonedaEquiv_comp, Category.assoc,
      IsPullback.lift_fst]
    rw [← Category.assoc, lift_whiskerRight]
    simp [const_comp]

/-- Change of base conjugates the functor by the fibre comparison isomorphisms. -/
lemma baseChange_functor {s r : S' _⦋0⦌} {e : Edge s r}
    (T : CoCartesianTransport p (e.map b)) (sq : IsPullback t p' p b) :
    (T.baseChange sq).functor =
      (fiber.isoOfIsPullback sq s).hom ≫ T.functor ≫ (fiber.isoOfIsPullback sq r).inv :=
  (rfl)

/-- The transported functor commutes with the fibre comparison isomorphisms. -/
@[reassoc (attr := simp)]
lemma baseChange_functor_hom {s r : S' _⦋0⦌} {e : Edge s r}
    (T : CoCartesianTransport p (e.map b)) (sq : IsPullback t p' p b) :
    (T.baseChange sq).functor ≫ (fiber.isoOfIsPullback sq r).hom =
      (fiber.isoOfIsPullback sq s).hom ≫ T.functor := by
  simp [baseChange_functor]

/-- Change of base lifts the original homotopy and the base edge through the pullback. -/
lemma baseChange_homotopy {s r : S' _⦋0⦌} {e : Edge s r}
    (T : CoCartesianTransport p (e.map b)) (sq : IsPullback t p' p b) :
    (T.baseChange sq).homotopy =
      sq.lift ((fiber.isoOfIsPullback sq s).hom ▷ Δ[1] ≫ T.homotopy)
        (snd _ _ ≫ yonedaEquiv.symm e.edge) (by simp [← yonedaEquiv_symm_comp]) :=
  (rfl)

/-- The homotopy after change of base projects to the original transport homotopy. -/
@[reassoc (attr := simp)]
lemma baseChange_homotopy_comp {s r : S' _⦋0⦌} {e : Edge s r}
    (T : CoCartesianTransport p (e.map b)) (sq : IsPullback t p' p b) :
    (T.baseChange sq).homotopy ≫ t =
      (fiber.isoOfIsPullback sq s).hom ▷ Δ[1] ≫ T.homotopy := by
  simp [baseChange_homotopy]

/-- Changing base along the identity square only reindexes a chosen transport along the
identity law for edges. -/
@[simp]
lemma baseChange_id {s r : S _⦋0⦌} {e : Edge s r} (T : CoCartesianTransport p (e.map (𝟙 S))) :
    T.baseChange (IsPullback.id_horiz p) = T.ofEdgeEq e.map_id_hom := by
  apply CoCartesianTransport.ext
  simpa using T.baseChange_homotopy_comp (IsPullback.id_horiz p)

/-- Changing base along a pasted pullback square agrees with changing base twice, after
reindexing along the composition law for edges. -/
lemma baseChange_paste_horiz {X'' S'' : SSet.{u}} {t' : X'' ⟶ X'} {p'' : X'' ⟶ S''}
    {b' : S'' ⟶ S'} {s r : S'' _⦋0⦌} {e : Edge s r}
    (T : CoCartesianTransport p (e.map (b' ≫ b)))
    (sq' : IsPullback t' p'' p' b') (sq : IsPullback t p' p b) :
    T.baseChange (sq'.paste_horiz sq) =
      ((T.ofEdgeEq (e.map_comp b' b)).baseChange sq).baseChange sq' := by
  apply CoCartesianTransport.ext
  apply sq'.hom_ext
  · apply sq.hom_ext
    · simp only [Category.assoc, baseChange_homotopy_comp_assoc]
      rw [baseChange_homotopy_comp T (sq'.paste_horiz sq),
        baseChange_homotopy_comp (e := e.map b') (T.ofEdgeEq (e.map_comp b' b)) sq,
        ofEdgeEq_homotopy, fiber.isoOfIsPullback_paste_horiz sq' sq s]
      simp [comp_whiskerRight]
    · simp only [Category.assoc, sq'.w, homotopy_comp_assoc]
  · simp

/-- The product of the pulled-back transports agrees with the original product map under
the source and target fibre comparisons. -/
@[reassoc (attr := simp)]
lemma piFunctor_baseChange_hom {ι : Type v} {s : S' _⦋0⦌} {r : ι → S' _⦋0⦌}
    {e : ∀ i, Edge s (r i)} (T : ∀ i, CoCartesianTransport p ((e i).map b))
    (sq : IsPullback t p' p b) [HasProduct fun i ↦ (fiber p' (r i) : SSet)]
    [HasProduct fun i ↦ (fiber p (b.app _ (r i)) : SSet)] :
    piFunctor (fun i ↦ (T i).baseChange sq) ≫
        Limits.Pi.map (fun i ↦ (fiber.isoOfIsPullback sq (r i)).hom) =
      (fiber.isoOfIsPullback sq s).hom ≫ piFunctor T := by
  apply Pi.hom_ext
  intro i
  simp

/-- Equivalently, the pulled-back product map is conjugation by the fibre isomorphisms. -/
lemma piFunctor_baseChange {ι : Type v} {s : S' _⦋0⦌} {r : ι → S' _⦋0⦌}
    {e : ∀ i, Edge s (r i)} (T : ∀ i, CoCartesianTransport p ((e i).map b))
    (sq : IsPullback t p' p b) [HasProduct fun i ↦ (fiber p' (r i) : SSet)]
    [HasProduct fun i ↦ (fiber p (b.app _ (r i)) : SSet)] :
    piFunctor (fun i ↦ (T i).baseChange sq) =
      (fiber.isoOfIsPullback sq s).hom ≫ piFunctor T ≫
        Limits.Pi.map (fun i ↦ (fiber.isoOfIsPullback sq (r i)).inv) := by
  apply Pi.hom_ext
  intro i
  simp [baseChange_functor]

end SSet.CoCartesianTransport

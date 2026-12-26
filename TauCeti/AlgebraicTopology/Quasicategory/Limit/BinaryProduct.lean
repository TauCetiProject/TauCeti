/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.TwoPoints

/-!
# Binary products and coproducts in the homotopy category of a quasicategory

Let `p : ∂Δ[1] ⟶ C` be a pair of vertices of a quasicategory `C`. A cone over `p` has two legs
(`SSet.slice.leg`), so it gives a binary fan in the homotopy category of `C`
(`SSet.slice.binaryFan`). We show that a limit cone over `p` gives a limit binary fan
(`SSet.slice.IsLimit.isLimitBinaryFan`): a product in a quasicategory is a product in its homotopy
category. Dually, a colimit cocone under `p` gives a colimit binary cofan
(`SSet.coslice.IsColimit.isColimitBinaryCofan`). In particular the cone point is isomorphic to the
chosen product or coproduct of the homotopy category (`SSet.slice.IsLimit.nonempty_prod_iso`,
`SSet.coslice.IsColimit.nonempty_coprod_iso`).

The proof rests on two descriptions of cones over two points, proved in
`TauCeti.AlgebraicTopology.Quasicategory.Limit.TwoPoints`: any two edges with a common source are
the legs of a cone (`SSet.slice.exists_leg_edge_eq`), and an edge between cone points lifts to the
slice as soon as it is compatible with the legs up to some `2`-simplices
(`SSet.Edge.exists_slice_edge_map_π_eq`). So every pair of
morphisms out of `w` in the homotopy category is the pair of legs of a cone with cone point `w`,
which has a morphism to a limit cone. Two edges `h, h' : w ⟶ x` into the cone point of a limit
cone `c` whose composites with the legs of `c` agree in the homotopy category both lift to edges
from one cone to `c`, and these agree in the homotopy category of the slice since `c` is terminal
there.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.13 and §4.4.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}}

namespace slice

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C}

/-! ### Products in the homotopy category -/

-- The body is exposed because `binaryFan_fst` and `binaryFan_snd` below only typecheck
-- when the cone point unfolds.
/-- The binary fan in the homotopy category of `C` given by the legs of a cone over two points. -/
@[expose] noncomputable def binaryFan (c : (slice p) _⦋0⦌) :
    BinaryFan (mk (p.app _ (yonedaEquiv (boundary.ι 1))))
      (mk (p.app _ (yonedaEquiv (boundary.ι 0)))) :=
  BinaryFan.mk (P := mk ((π p).app _ c)) (homMk (leg c _)) (homMk (leg c _))

/-- The cone point of `SSet.slice.binaryFan c` is the cone point of `c`. -/
@[simp]
lemma binaryFan_pt (c : (slice p) _⦋0⦌) : (binaryFan c).pt = mk ((π p).app _ c) :=
  (rfl)

/-- The first projection of `SSet.slice.binaryFan c` is the leg of `c` at the first point. -/
@[simp]
lemma binaryFan_fst (c : (slice p) _⦋0⦌) :
    (binaryFan c).fst = homMk (leg c (yonedaEquiv (boundary.ι 1))) :=
  (rfl)

/-- The second projection of `SSet.slice.binaryFan c` is the leg of `c` at the second point. -/
@[simp]
lemma binaryFan_snd (c : (slice p) _⦋0⦌) :
    (binaryFan c).snd = homMk (leg c (yonedaEquiv (boundary.ι 0))) :=
  (rfl)

namespace IsLimit

variable [Quasicategory C] {c : (slice p) _⦋0⦌} (hc : IsLimit p c)
include hc

/-- Morphisms in the homotopy category from `w` to the two points of `p` factor through the cone
point of a limit cone over `p`. -/
lemma exists_comp_homMk_leg_eq (w : C _⦋0⦌)
    (f : ∀ i : Fin 2, mk w ⟶ mk (p.app _ (yonedaEquiv (boundary.ι i)))) :
    ∃ φ : mk w ⟶ mk ((π p).app _ c),
      ∀ i : Fin 2, φ ≫ homMk (leg c (yonedaEquiv (boundary.ι i))) = f i := by
  choose e he using fun i ↦ homMk_surjective (f i)
  obtain ⟨x, hx, hleg⟩ := exists_leg_edge_eq w e
  subst hx
  obtain ⟨η⟩ := ((isLimit_iff c).1 hc).nonempty_edge x
  refine ⟨homMk (η.map (π p)), fun i ↦ ?_⟩
  rw [homMk_comp_homMk (legCompStruct η _), ← he, Edge.ext (hleg i)]

/-- Morphisms in the homotopy category into the cone point of a limit cone over two points are
equal when their composites with the two legs are equal. -/
lemma hom_ext {w : C _⦋0⦌} {φ ψ : mk w ⟶ mk ((π p).app _ c)}
    (h : ∀ i : Fin 2, φ ≫ homMk (leg c (yonedaEquiv (boundary.ι i))) =
      ψ ≫ homMk (leg c (yonedaEquiv (boundary.ι i)))) : φ = ψ := by
  obtain ⟨e, rfl⟩ := homMk_surjective φ
  obtain ⟨e', rfl⟩ := homMk_surjective ψ
  choose g hg using fun i ↦ Edge.exists_compStruct e (leg c (yonedaEquiv (boundary.ι i)))
  obtain ⟨x, hx, hleg⟩ := exists_leg_edge_eq w g
  subst hx
  have hgx (i : Fin 2) : leg x (yonedaEquiv (boundary.ι i)) = g i := Edge.ext (hleg i)
  have h₁ (i : Fin 2) : Edge.CompStruct e (leg c _) (leg x (yonedaEquiv (boundary.ι i))) :=
    hgx i ▸ (hg i).some
  have h₂ (i : Fin 2) : Edge.CompStruct e' (leg c _) (leg x (yonedaEquiv (boundary.ι i))) :=
    ((homMk_comp_homMk_eq_iff _ _ _).1 ((h i).symm.trans (homMk_comp_homMk (h₁ i)))).some
  obtain ⟨η, hη⟩ := e.exists_slice_edge_map_π_eq h₁
  obtain ⟨η', hη'⟩ := e'.exists_slice_edge_map_π_eq h₂
  have key := congrArg (mapHomotopyCategory (π p)).map
    ((IsTerminalVertex.isTerminalMk ((isLimit_iff c).1 hc)).hom_ext (homMk η) (homMk η'))
  rwa [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, hη, hη'] at key

/-- The two morphisms into the points of `p` factor through the cone point of a limit
cone. -/
private lemma exists_lift {T : C.HomotopyCategory}
    (f : T ⟶ mk (p.app _ (yonedaEquiv (boundary.ι 1))))
    (g : T ⟶ mk (p.app _ (yonedaEquiv (boundary.ι 0)))) :
    ∃ φ : T ⟶ (binaryFan c).pt,
      φ ≫ (binaryFan c).fst = f ∧ φ ≫ (binaryFan c).snd = g := by
  obtain ⟨φ, hφ⟩ := exists_comp_homMk_leg_eq hc (HomotopyCategory.objEquiv T)
    (Fin.cases (motive := fun i ↦ T ⟶ mk (p.app _ (yonedaEquiv (boundary.ι i)))) g
      (Fin.cases f finZeroElim))
  exact ⟨φ, hφ 1, hφ 0⟩

/-- **A limit cone over two points is a product in the homotopy category**: the binary fan given
by its legs is a limit binary fan. -/
noncomputable def isLimitBinaryFan : Limits.IsLimit (binaryFan c) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ (exists_lift hc f g).choose)
    (fun f g ↦ (exists_lift hc f g).choose_spec.1)
    (fun f g ↦ (exists_lift hc f g).choose_spec.2)
    (fun {T} f g m hf hg ↦ hom_ext hc (w := HomotopyCategory.objEquiv T) fun i ↦ by
      fin_cases i
      · exact hg.trans (exists_lift hc f g).choose_spec.2.symm
      · exact hf.trans (exists_lift hc f g).choose_spec.1.symm)

end IsLimit

/-- The cone point of a limit cone over two vertices is their product in the homotopy category. -/
lemma IsLimit.nonempty_prod_iso [Quasicategory C] {x y : C _⦋0⦌} [HasBinaryProduct (mk x) (mk y)]
    {c : (slice (boundary.descOne x y)) _⦋0⦌} (hc : IsLimit _ c) :
    Nonempty (mk x ⨯ mk y ≅ mk ((π _).app _ c)) := by
  have h : ∃ t : BinaryFan (mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 1))))
      (mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 0)))),
      t.pt = mk ((π _).app _ c) ∧ Nonempty (Limits.IsLimit t) :=
    ⟨binaryFan c, binaryFan_pt c, ⟨hc.isLimitBinaryFan⟩⟩
  rw [boundary.descOne_app_yonedaEquiv_ι_one, boundary.descOne_app_yonedaEquiv_ι_zero] at h
  obtain ⟨t, ht, ⟨h⟩⟩ := h
  exact ⟨(prodIsProd _ _).conePointUniqueUpToIso h ≪≫ eqToIso ht⟩

end slice

namespace coslice

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C}

/-! ### Coproducts in the homotopy category -/

-- The body is exposed because `binaryCofan_inl` and `binaryCofan_inr` below only typecheck
-- when the cone point unfolds.
/-- The binary cofan in the homotopy category of `C` given by the legs of a cocone under two
points. -/
@[expose] noncomputable def binaryCofan (c : (coslice p) _⦋0⦌) :
    BinaryCofan (mk (p.app _ (yonedaEquiv (boundary.ι 1))))
      (mk (p.app _ (yonedaEquiv (boundary.ι 0)))) :=
  BinaryCofan.mk (P := mk ((π p).app _ c)) (homMk (leg c _)) (homMk (leg c _))

/-- The cone point of `SSet.coslice.binaryCofan c` is the cone point of `c`. -/
@[simp]
lemma binaryCofan_pt (c : (coslice p) _⦋0⦌) : (binaryCofan c).pt = mk ((π p).app _ c) :=
  (rfl)

/-- The first inclusion of `SSet.coslice.binaryCofan c` is the leg of `c` at the first point. -/
@[simp]
lemma binaryCofan_inl (c : (coslice p) _⦋0⦌) :
    (binaryCofan c).inl = homMk (leg c (yonedaEquiv (boundary.ι 1))) :=
  (rfl)

/-- The second inclusion of `SSet.coslice.binaryCofan c` is the leg of `c` at the second point.
-/
@[simp]
lemma binaryCofan_inr (c : (coslice p) _⦋0⦌) :
    (binaryCofan c).inr = homMk (leg c (yonedaEquiv (boundary.ι 0))) :=
  (rfl)

namespace IsColimit

variable [Quasicategory C] {c : (coslice p) _⦋0⦌} (hc : IsColimit p c)
include hc

/-- Morphisms in the homotopy category from the two points of `p` to `w` factor through the cone
point of a colimit cocone under `p`. -/
lemma exists_homMk_leg_comp_eq (w : C _⦋0⦌)
    (f : ∀ i : Fin 2, mk (p.app _ (yonedaEquiv (boundary.ι i))) ⟶ mk w) :
    ∃ φ : mk ((π p).app _ c) ⟶ mk w,
      ∀ i : Fin 2, homMk (leg c (yonedaEquiv (boundary.ι i))) ≫ φ = f i := by
  choose e he using fun i ↦ homMk_surjective (f i)
  obtain ⟨x, hx, hleg⟩ := exists_leg_edge_eq w e
  subst hx
  obtain ⟨η⟩ := ((isColimit_iff c).1 hc).nonempty_edge x
  refine ⟨homMk (η.map (π p)), fun i ↦ ?_⟩
  rw [homMk_comp_homMk (legCompStruct η _), ← he, Edge.ext (hleg i)]

/-- Morphisms in the homotopy category out of the cone point of a colimit cocone under two points
are equal when their composites with the two legs are equal. -/
lemma hom_ext {w : C _⦋0⦌} {φ ψ : mk ((π p).app _ c) ⟶ mk w}
    (h : ∀ i : Fin 2, homMk (leg c (yonedaEquiv (boundary.ι i))) ≫ φ =
      homMk (leg c (yonedaEquiv (boundary.ι i))) ≫ ψ) : φ = ψ := by
  obtain ⟨e, rfl⟩ := homMk_surjective φ
  obtain ⟨e', rfl⟩ := homMk_surjective ψ
  choose g hg using fun i ↦ Edge.exists_compStruct (leg c (yonedaEquiv (boundary.ι i))) e
  obtain ⟨x, hx, hleg⟩ := exists_leg_edge_eq w g
  subst hx
  have hgx (i : Fin 2) : leg x (yonedaEquiv (boundary.ι i)) = g i := Edge.ext (hleg i)
  have h₁ (i : Fin 2) : Edge.CompStruct (leg c _) e (leg x (yonedaEquiv (boundary.ι i))) :=
    hgx i ▸ (hg i).some
  have h₂ (i : Fin 2) : Edge.CompStruct (leg c _) e' (leg x (yonedaEquiv (boundary.ι i))) :=
    ((homMk_comp_homMk_eq_iff _ _ _).1 ((h i).symm.trans (homMk_comp_homMk (h₁ i)))).some
  obtain ⟨η, hη⟩ := e.exists_coslice_edge_map_π_eq h₁
  obtain ⟨η', hη'⟩ := e'.exists_coslice_edge_map_π_eq h₂
  have key := congrArg (mapHomotopyCategory (π p)).map
    ((IsInitialVertex.isInitialMk ((isColimit_iff c).1 hc)).hom_ext (homMk η) (homMk η'))
  rwa [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, hη, hη'] at key

/-- The two morphisms out of the points of `p` factor through the cone point of a colimit
cocone. -/
private lemma exists_desc {T : C.HomotopyCategory}
    (f : mk (p.app _ (yonedaEquiv (boundary.ι 1))) ⟶ T)
    (g : mk (p.app _ (yonedaEquiv (boundary.ι 0))) ⟶ T) :
    ∃ φ : (binaryCofan c).pt ⟶ T,
      (binaryCofan c).inl ≫ φ = f ∧ (binaryCofan c).inr ≫ φ = g := by
  obtain ⟨φ, hφ⟩ := exists_homMk_leg_comp_eq hc (HomotopyCategory.objEquiv T)
    (Fin.cases (motive := fun i ↦ mk (p.app _ (yonedaEquiv (boundary.ι i))) ⟶ T) g
      (Fin.cases f finZeroElim))
  exact ⟨φ, hφ 1, hφ 0⟩

/-- **A colimit cocone under two points is a coproduct in the homotopy category**: the binary cofan
given by its legs is a colimit binary cofan. -/
noncomputable def isColimitBinaryCofan : Limits.IsColimit (binaryCofan c) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ (exists_desc hc f g).choose)
    (fun f g ↦ (exists_desc hc f g).choose_spec.1)
    (fun f g ↦ (exists_desc hc f g).choose_spec.2)
    (fun {T} f g m hf hg ↦ hom_ext hc (w := HomotopyCategory.objEquiv T) fun i ↦ by
      fin_cases i
      · exact hg.trans (exists_desc hc f g).choose_spec.2.symm
      · exact hf.trans (exists_desc hc f g).choose_spec.1.symm)

end IsColimit

/-- The cone point of a colimit cocone under two vertices is their coproduct in the homotopy
category. -/
lemma IsColimit.nonempty_coprod_iso [Quasicategory C] {x y : C _⦋0⦌}
    [HasBinaryCoproduct (mk x) (mk y)]
    {c : (coslice (boundary.descOne x y)) _⦋0⦌} (hc : IsColimit _ c) :
    Nonempty (mk x ⨿ mk y ≅ mk ((π _).app _ c)) := by
  have h : ∃ t : BinaryCofan (mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 1))))
      (mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 0)))),
      t.pt = mk ((π _).app _ c) ∧ Nonempty (Limits.IsColimit t) :=
    ⟨binaryCofan c, binaryCofan_pt c, ⟨hc.isColimitBinaryCofan⟩⟩
  rw [boundary.descOne_app_yonedaEquiv_ι_one, boundary.descOne_app_yonedaEquiv_ι_zero] at h
  obtain ⟨t, ht, ⟨h⟩⟩ := h
  exact ⟨(coprodIsCoprod _ _).coconePointUniqueUpToIso h ≪≫ eqToIso ht⟩

end coslice

namespace HomotopyCategory

variable [Quasicategory C]

/-- If every pair of vertices of a quasicategory has a limit cone, then its homotopy category has
binary products. -/
lemma hasBinaryProducts_of_forall_exists_isLimit
    (h : ∀ x y : C _⦋0⦌, ∃ c, slice.IsLimit (boundary.descOne x y) c) :
    HasBinaryProducts C.HomotopyCategory := by
  have {X Y : C.HomotopyCategory} : HasLimit (Limits.pair X Y) := by
    induction X with | mk x
    induction Y with | mk y
    obtain ⟨c, hc⟩ := h x y
    have := HasLimit.mk ⟨_, slice.IsLimit.isLimitBinaryFan hc⟩
    rwa [boundary.descOne_app_yonedaEquiv_ι_one, boundary.descOne_app_yonedaEquiv_ι_zero] at this
  exact hasBinaryProducts_of_hasLimit_pair _

/-- If every pair of vertices of a quasicategory has a colimit cocone, then its homotopy category
has binary coproducts. -/
lemma hasBinaryCoproducts_of_forall_exists_isColimit
    (h : ∀ x y : C _⦋0⦌, ∃ c, coslice.IsColimit (boundary.descOne x y) c) :
    HasBinaryCoproducts C.HomotopyCategory := by
  have {X Y : C.HomotopyCategory} : HasColimit (Limits.pair X Y) := by
    induction X with | mk x
    induction Y with | mk y
    obtain ⟨c, hc⟩ := h x y
    have := HasColimit.mk ⟨_, coslice.IsColimit.isColimitBinaryCofan hc⟩
    rwa [boundary.descOne_app_yonedaEquiv_ι_one, boundary.descOne_app_yonedaEquiv_ι_zero] at this
  exact hasBinaryCoproducts_of_hasColimit_pair _

end HomotopyCategory

end SSet

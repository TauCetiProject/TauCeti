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
(`SSet.coslice.IsColimit.isColimitBinaryCofan`).

The proof rests on two descriptions of cones over two points. Since `Y ⋆ ∂Δ[1]` is the union of
two copies of `Y ⋆ Δ[0]` along `Y`, a vertex of the slice is a pair of edges with a common source
(`SSet.slice.exists_leg_edge_eq`), and an edge of the slice is a pair of `2`-simplices with a common
first edge (`SSet.slice.exists_edge_map_π_eq`). So every pair of morphisms out of `w` in the
homotopy category is the pair of legs of a cone with cone point `w`, which has a morphism to a
limit cone. Two edges `h, h' : w ⟶ x` into the cone point of a limit cone `c` whose composites
with the legs of `c` agree in the homotopy category both lift to edges from one cone to `c`, and
these agree in the homotopy category of the slice since `c` is terminal there.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.13 and §4.4.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}}

namespace join

/-- Two maps `Y ⋆ Δ[0] ⟶ C` which agree on `Y` glue to a map `Y ⋆ ∂Δ[1] ⟶ C`. -/
lemma exists_map_id_boundary_ι_comp_eq (Y : SSet.{u}) (f₀ f₁ : join Y Δ[0] ⟶ C)
    (h : inl Y Δ[0] ≫ f₀ = inl Y Δ[0] ≫ f₁) :
    ∃ F : join Y ∂Δ[1] ⟶ C,
      map (𝟙 Y) (boundary.ι 0) ≫ F = f₀ ∧ map (𝟙 Y) (boundary.ι 1) ≫ F = f₁ := by
  have sq := isPushout_map_id_left Y (boundary.isPushout_ι_one_ι_zero.{u})
  have := isIso_inl (K := Y) (Subcomplex.not_nonempty_bot (X := Δ[0]))
  refine ⟨sq.desc f₁ f₀ ?_, sq.inr_desc _ _ _, sq.inl_desc _ _ _⟩
  rw [← cancel_epi (inl Y _)]
  simpa only [inl_map_assoc, Category.id_comp] using h.symm

/-- Two maps `Δ[0] ⋆ Y ⟶ C` which agree on `Y` glue to a map `∂Δ[1] ⋆ Y ⟶ C`. -/
lemma exists_map_boundary_ι_id_comp_eq (Y : SSet.{u}) (f₀ f₁ : join Δ[0] Y ⟶ C)
    (h : inr Δ[0] Y ≫ f₀ = inr Δ[0] Y ≫ f₁) :
    ∃ F : join ∂Δ[1] Y ⟶ C,
      map (boundary.ι 0) (𝟙 Y) ≫ F = f₀ ∧ map (boundary.ι 1) (𝟙 Y) ≫ F = f₁ := by
  have sq := isPushout_map_id_right Y (boundary.isPushout_ι_one_ι_zero.{u})
  have := isIso_inr (L := Y) (Subcomplex.not_nonempty_bot (X := Δ[0]))
  refine ⟨sq.desc f₁ f₀ ?_, sq.inr_desc _ _ _, sq.inl_desc _ _ _⟩
  rw [← cancel_epi (inr _ Y)]
  simpa only [inr_map_assoc, Category.id_comp] using h.symm

end join

namespace slice

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C}

/-- Two edges with a common source `w` to the two points of `p` are the legs of a cone over `p`
with cone point `w`. -/
lemma exists_leg_edge_eq (w : C _⦋0⦌)
    (f : ∀ i : Fin 2, C.Edge w (p.app _ (yonedaEquiv (boundary.ι i)))) :
    ∃ x : (slice p) _⦋0⦌, (π p).app _ x = w ∧
      ∀ i : Fin 2, (leg x (yonedaEquiv (boundary.ι i))).edge = (f i).edge := by
  let g (i : Fin 2) : join Δ[0] Δ[0] ⟶ C :=
    (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (f i).edge
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = yonedaEquiv.symm w := by
    rw [join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (f i).src_eq]
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = boundary.ι i ≫ p := by
    rw [join.inr_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (f i).tgt_eq, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
  obtain ⟨F, hF₀, hF₁⟩ :=
    join.exists_map_id_boundary_ι_comp_eq Δ[0] (g 0) (g 1) ((hinl 0).trans (hinl 1).symm)
  have hF (i : Fin 2) : join.map (𝟙 _) (boundary.ι i) ≫ F = g i := by
    fin_cases i
    exacts [hF₀, hF₁]
  have hp : join.inr _ _ ≫ F = p := boundary.hom_ext fun i ↦ by
    rw [← join.inr_map_assoc (𝟙 Δ[0]), hF, hinr]
  refine ⟨objEquiv.symm ⟨F, hp⟩, ?_, fun i ↦ ?_⟩
  · rw [π_app, Equiv.apply_symm_apply, ← Category.id_comp (join.inl _ _),
      ← join.inl_map (𝟙 Δ[0]) (boundary.ι 0), Category.assoc, hF, hinl,
      Equiv.apply_symm_apply]
  · rw [leg_edge, Equiv.symm_apply_apply, Equiv.apply_symm_apply, hF, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]

/-- Two `2`-simplices with a common first edge `e`, whose last vertices are the two points of `p`,
glue to a map `Δ[1] ⋆ ∂Δ[1] ⟶ C` extending `p`, with the given faces. -/
private lemma exists_join_map_of_compStruct {x x' : (slice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct e (leg x' (yonedaEquiv (boundary.ι i)))
      (leg x (yonedaEquiv (boundary.ι i)))) :
    ∃ F : join Δ[1] ∂Δ[1] ⟶ C, join.inr _ _ ≫ F = p ∧
      join.inl _ _ ≫ F = yonedaEquiv.symm e.edge ∧ ∀ i j : Fin 2,
        join.map (stdSimplex.δ j) (𝟙 Δ[0]) ≫ join.map (𝟙 Δ[1]) (boundary.ι i) ≫ F =
          (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ j.castSucc (h i).simplex) := by
  let g (i : Fin 2) : join Δ[1] Δ[0] ⟶ C :=
    (join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm (h i).simplex
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = yonedaEquiv.symm e.edge := by
    rw [← join.δ_last_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (h i).d₂
  -- The faces of the two `2`-simplices opposite to the vertices of `Δ[1]`.
  have hδ (i : Fin 2) (j : Fin 2) :
      join.map (stdSimplex.δ j) (𝟙 Δ[0]) ≫ g i = (join.stdSimplexIso 0 0).hom ≫
        yonedaEquiv.symm (C.δ j.castSucc (h i).simplex) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← Iso.inv_comp_eq,
      ← join.δ_castSucc_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc]
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = boundary.ι i ≫ p := by
    have key : join.inr Δ[1] Δ[0] =
        join.inr Δ[0] Δ[0] ≫ join.map (stdSimplex.δ 0) (𝟙 Δ[0]) := by
      rw [join.inr_map, Category.id_comp]
    rw [key, Category.assoc, hδ, join.inr_comp_stdSimplexIso_zero_zero_hom_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, Fin.castSucc_zero, (h i).d₀, Edge.tgt_eq,
      ← yonedaEquiv_comp, Equiv.symm_apply_apply]
  obtain ⟨F, hF₀, hF₁⟩ :=
    join.exists_map_id_boundary_ι_comp_eq Δ[1] (g 0) (g 1) ((hinl 0).trans (hinl 1).symm)
  have hF (i : Fin 2) : join.map (𝟙 _) (boundary.ι i) ≫ F = g i := by
    fin_cases i
    exacts [hF₀, hF₁]
  refine ⟨F, boundary.hom_ext fun i ↦ by rw [← join.inr_map_assoc (𝟙 Δ[1]), hF, hinr], ?_,
    fun i j ↦ by rw [hF, hδ]⟩
  rw [← Category.id_comp (join.inl _ _), ← join.inl_map (𝟙 Δ[1]) (boundary.ι 0),
    Category.assoc, hF, hinl]

/-- An edge `e` between the cone points of two cones `x` and `x'` over two points, together with
`2`-simplices exhibiting the legs of `x` as the composites of `e` with the legs of `x'`, is the
image of an edge from `x` to `x'` of the slice. -/
lemma exists_edge_map_π_eq {x x' : (slice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct e (leg x' (yonedaEquiv (boundary.ι i)))
      (leg x (yonedaEquiv (boundary.ι i)))) :
    ∃ η : (slice p).Edge x x', η.map (π p) = e := by
  obtain ⟨F, hp, hinl, hδ⟩ := exists_join_map_of_compStruct e h
  let σ : (slice p) _⦋1⦌ := objEquiv.symm ⟨F, hp⟩
  -- The faces of `σ` are the cones `x` and `x'`.
  have hface (j : Fin 2) (y : (slice p) _⦋0⦌)
      (hy : ∀ i : Fin 2,
        C.δ j.castSucc (h i).simplex = (leg y (yonedaEquiv (boundary.ι i))).edge) :
      (slice p).δ j σ = y := by
    refine objEquiv.injective (Subtype.ext ?_)
    have sq := join.isPushout_map_id_left Δ[0] (boundary.isPushout_ι_one_ι_zero.{u})
    have key (i : Fin 2) :
        join.map (𝟙 _) (boundary.ι i) ≫ (objEquiv ((slice p).δ j σ)).val =
          join.map (𝟙 _) (boundary.ι i) ≫ (objEquiv y).val := by
      have hy' := map_id_comp_objEquiv y (yonedaEquiv (boundary.ι i))
      rw [Equiv.symm_apply_apply] at hy'
      have hσ :
          (objEquiv ((slice p).δ j σ)).val = join.map (stdSimplex.δ j) (𝟙 _) ≫ F := by
        have h' := objEquiv_map_coe (SimplexCategory.δ j).op σ
        rw [show (objEquiv σ).val = F from congrArg Subtype.val (objEquiv.apply_symm_apply _)]
          at h'
        exact h'
      have hc : join.map (𝟙 Δ[0]) (boundary.ι i) ≫ join.map (stdSimplex.δ j) (𝟙 _) =
          join.map (stdSimplex.δ j) (𝟙 Δ[0]) ≫ join.map (𝟙 Δ[1]) (boundary.ι i) := by
        rw [← join.map_comp, ← join.map_comp, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
      rw [hy', ← hy, hσ, reassoc_of% hc, hδ]
    exact sq.hom_ext (key 1) (key 0)
  refine ⟨Edge.mk σ (hface 1 x fun i ↦ (h i).d₁) (hface 0 x' fun i ↦ (h i).d₀),
    Edge.ext ?_⟩
  -- `rw [Edge.mk_edge]` would elaborate the default arguments of `Edge.mk` as goals, so the
  -- underlying simplex of the edge is read off by `change`.
  rw [Edge.map_edge]
  change (π p).app _ σ = e.edge
  rw [π_app, Equiv.apply_symm_apply, hinl, Equiv.apply_symm_apply]

/-! ### Products in the homotopy category -/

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
  obtain ⟨η, hη⟩ := exists_edge_map_π_eq e h₁
  obtain ⟨η', hη'⟩ := exists_edge_map_π_eq e' h₂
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

end slice

namespace coslice

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C}

/-- Two edges with a common target `w` from the two points of `p` are the legs of a cocone under
`p` with cone point `w`. -/
lemma exists_leg_edge_eq (w : C _⦋0⦌)
    (f : ∀ i : Fin 2, C.Edge (p.app _ (yonedaEquiv (boundary.ι i))) w) :
    ∃ x : (coslice p) _⦋0⦌, (π p).app _ x = w ∧
      ∀ i : Fin 2, (leg x (yonedaEquiv (boundary.ι i))).edge = (f i).edge := by
  let g (i : Fin 2) : join Δ[0] Δ[0] ⟶ C :=
    (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (f i).edge
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = yonedaEquiv.symm w := by
    rw [join.inr_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (f i).tgt_eq]
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = boundary.ι i ≫ p := by
    rw [join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (f i).src_eq, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
  obtain ⟨F, hF₀, hF₁⟩ :=
    join.exists_map_boundary_ι_id_comp_eq Δ[0] (g 0) (g 1) ((hinr 0).trans (hinr 1).symm)
  have hF (i : Fin 2) : join.map (boundary.ι i) (𝟙 _) ≫ F = g i := by
    fin_cases i
    exacts [hF₀, hF₁]
  have hp : join.inl _ _ ≫ F = p := boundary.hom_ext fun i ↦ by
    rw [← join.inl_map_assoc (boundary.ι i) (𝟙 Δ[0]), hF, hinl]
  refine ⟨objEquiv.symm ⟨F, hp⟩, ?_, fun i ↦ ?_⟩
  · rw [π_app, Equiv.apply_symm_apply, ← Category.id_comp (join.inr _ _),
      ← join.inr_map (boundary.ι 0) (𝟙 Δ[0]), Category.assoc, hF, hinr,
      Equiv.apply_symm_apply]
  · rw [leg_edge, Equiv.symm_apply_apply, Equiv.apply_symm_apply, hF, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]

/-- Two `2`-simplices with a common last edge `e`, whose first vertices are the two points of `p`,
glue to a map `∂Δ[1] ⋆ Δ[1] ⟶ C` extending `p`, with the given faces. -/
private lemma exists_join_map_of_compStruct {x x' : (coslice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct (leg x (yonedaEquiv (boundary.ι i))) e
      (leg x' (yonedaEquiv (boundary.ι i)))) :
    ∃ F : join ∂Δ[1] Δ[1] ⟶ C, join.inl _ _ ≫ F = p ∧
      join.inr _ _ ≫ F = yonedaEquiv.symm e.edge ∧ ∀ i j : Fin 2,
        join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫ join.map (boundary.ι i) (𝟙 Δ[1]) ≫ F =
          (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ j.succ (h i).simplex) := by
  let g (i : Fin 2) : join Δ[0] Δ[1] ⟶ C :=
    (join.coneIso 1).hom ≫ yonedaEquiv.symm (h i).simplex
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = yonedaEquiv.symm e.edge := by
    rw [join.inr_comp_coneIso_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (h i).d₀
  -- The faces of the two `2`-simplices opposite to the vertices of `Δ[1]`.
  have hδ (i : Fin 2) (j : Fin 2) :
      join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫ g i = (join.stdSimplexIso 0 0).hom ≫
        yonedaEquiv.symm (C.δ j.succ (h i).simplex) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← join.coneIso_zero, ← Iso.inv_comp_eq,
      ← join.δ_succ_comp_coneIso_inv_assoc, Iso.inv_hom_id_assoc]
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = boundary.ι i ≫ p := by
    have key : join.inl Δ[0] Δ[1] =
        join.inl Δ[0] Δ[0] ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ 1) := by
      rw [join.inl_map, Category.id_comp]
    rw [key, Category.assoc, hδ, join.inl_comp_stdSimplexIso_zero_zero_hom_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, Fin.succ_one_eq_two', (h i).d₂, Edge.src_eq,
      ← yonedaEquiv_comp, Equiv.symm_apply_apply]
  obtain ⟨F, hF₀, hF₁⟩ :=
    join.exists_map_boundary_ι_id_comp_eq Δ[1] (g 0) (g 1) ((hinr 0).trans (hinr 1).symm)
  have hF (i : Fin 2) : join.map (boundary.ι i) (𝟙 _) ≫ F = g i := by
    fin_cases i
    exacts [hF₀, hF₁]
  refine ⟨F, boundary.hom_ext fun i ↦ by
      rw [← join.inl_map_assoc (boundary.ι i) (𝟙 Δ[1]), hF, hinl], ?_,
    fun i j ↦ by rw [hF, hδ]⟩
  rw [← Category.id_comp (join.inr _ _), ← join.inr_map (boundary.ι 0) (𝟙 Δ[1]),
    Category.assoc, hF, hinr]

/-- An edge `e` between the cone points of two cocones `x` and `x'` under two points, together with
`2`-simplices exhibiting the legs of `x'` as the composites of the legs of `x` with `e`, is the
image of an edge from `x` to `x'` of the coslice. -/
lemma exists_edge_map_π_eq {x x' : (coslice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct (leg x (yonedaEquiv (boundary.ι i))) e
      (leg x' (yonedaEquiv (boundary.ι i)))) :
    ∃ η : (coslice p).Edge x x', η.map (π p) = e := by
  obtain ⟨F, hp, hinr, hδ⟩ := exists_join_map_of_compStruct e h
  let σ : (coslice p) _⦋1⦌ := objEquiv.symm ⟨F, hp⟩
  -- The faces of `σ` are the cocones `x` and `x'`.
  have hface (j : Fin 2) (y : (coslice p) _⦋0⦌)
      (hy : ∀ i : Fin 2, C.δ j.succ (h i).simplex = (leg y (yonedaEquiv (boundary.ι i))).edge) :
      (coslice p).δ j σ = y := by
    refine objEquiv.injective (Subtype.ext ?_)
    have sq := join.isPushout_map_id_right Δ[0] (boundary.isPushout_ι_one_ι_zero.{u})
    have key (i : Fin 2) :
        join.map (boundary.ι i) (𝟙 _) ≫ (objEquiv ((coslice p).δ j σ)).val =
          join.map (boundary.ι i) (𝟙 _) ≫ (objEquiv y).val := by
      have hy' := map_id_comp_objEquiv y (yonedaEquiv (boundary.ι i))
      rw [Equiv.symm_apply_apply] at hy'
      have hσ :
          (objEquiv ((coslice p).δ j σ)).val = join.map (𝟙 _) (stdSimplex.δ j) ≫ F := by
        have h' := objEquiv_map_coe (SimplexCategory.δ j).op σ
        rw [show (objEquiv σ).val = F from congrArg Subtype.val (objEquiv.apply_symm_apply _)]
          at h'
        exact h'
      have hc : join.map (boundary.ι i) (𝟙 _) ≫ join.map (𝟙 _) (stdSimplex.δ j) =
          join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫ join.map (boundary.ι i) (𝟙 Δ[1]) := by
        rw [← join.map_comp, ← join.map_comp, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
      rw [hy', ← hy, hσ, reassoc_of% hc, hδ]
    exact sq.hom_ext (key 1) (key 0)
  refine ⟨Edge.mk σ (hface 1 x fun i ↦ (h i).d₂) (hface 0 x' fun i ↦ (h i).d₁),
    Edge.ext ?_⟩
  -- `rw [Edge.mk_edge]` would elaborate the default arguments of `Edge.mk` as goals, so the
  -- underlying simplex of the edge is read off by `change`.
  rw [Edge.map_edge]
  change (π p).app _ σ = e.edge
  rw [π_app, Equiv.apply_symm_apply, hinr, Equiv.apply_symm_apply]

/-! ### Coproducts in the homotopy category -/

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
  obtain ⟨η, hη⟩ := exists_edge_map_π_eq e h₁
  obtain ⟨η', hη'⟩ := exists_edge_map_π_eq e' h₂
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

end coslice

namespace HomotopyCategory

private lemma app_yonedaEquiv_ι_one_descOne (x y : C _⦋0⦌) :
    (boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 1)) = x := by
  rw [← yonedaEquiv_comp, boundary.ι_one_comp_descOne, Equiv.apply_symm_apply]

private lemma app_yonedaEquiv_ι_zero_descOne (x y : C _⦋0⦌) :
    (boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 0)) = y := by
  rw [← yonedaEquiv_comp, boundary.ι_zero_comp_descOne, Equiv.apply_symm_apply]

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
    rwa [app_yonedaEquiv_ι_one_descOne, app_yonedaEquiv_ι_zero_descOne] at this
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
    rwa [app_yonedaEquiv_ι_one_descOne, app_yonedaEquiv_ι_zero_descOne] at this
  exact hasBinaryCoproducts_of_hasColimit_pair _

end HomotopyCategory

end SSet

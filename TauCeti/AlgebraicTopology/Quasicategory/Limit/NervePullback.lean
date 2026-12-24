/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Pullback squares in the nerve of a category

A square in the nerve of a category `C` is a pullback square in the sense of quasicategories
(`SSet.IsPullbackSquare`) exactly when the square of its edges is a pullback square in `C`
(`CategoryTheory.nerve.isPullbackSquare_iff`). A cone over a cospan `p : Λ[2, 2] ⟶ nerve C` is a
limit cone exactly when its legs at the two sources of the cospan form a pullback square with the
two edges of `p` (`CategoryTheory.nerve.isLimit_horn₂₂_iff`).
-/

public section

universe v u
open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace SSet

/-- The leg of a cone at `k` and the image of an edge `k ⟶ k'` of the diagram compose to the leg at
`k'`. -/
noncomputable def slice.legMapCompStruct {K C : SSet.{u}} {p : K ⟶ C} (d : (slice p) _⦋0⦌)
    {k k' : K _⦋0⦌} (e : K.Edge k k') :
    Edge.CompStruct (slice.leg d k) (e.map p) (slice.leg d k') :=
  have key (i : Fin 2) : C.δ i.succ (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ (slice.objEquiv d).val)) =
      (slice.leg d (K.δ i e.edge)).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_succ_comp_coneIso_inv_assoc, slice.leg_edge,
      join.coneIso_zero, ← join.map_comp_assoc, Category.id_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm]
  Edge.CompStruct.mk (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ (slice.objEquiv d).val))
    ((key 1).trans (by rw [e.src_eq]))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_zero_comp_coneIso_inv_assoc,
        join.inr_map_assoc, (slice.objEquiv d).property, yonedaEquiv_comp, Equiv.apply_symm_apply,
        Edge.map_edge])
    ((key 0).trans (by rw [e.tgt_eq]))

namespace horn₂₂

/-- The edge of the cospan `Λ[2, 2]` from `0` to `2`. -/
noncomputable def edge₀₂ : (Λ[2, 2] : SSet.{u}).Edge
    ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₀₂)) ((Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₀₂)) :=
  Edge.mk (yonedaEquiv ι₀₂) rfl rfl

/-- The edge of the cospan `Λ[2, 2]` from `1` to `2`. -/
noncomputable def edge₁₂ : (Λ[2, 2] : SSet.{u}).Edge
    ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₁₂)) ((Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₀₂)) :=
  Edge.mk (yonedaEquiv ι₁₂) rfl (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, isPushout.w])

@[simp]
lemma edge₀₂_edge : edge₀₂.{u}.edge = yonedaEquiv ι₀₂ := (rfl)

@[simp]
lemma edge₁₂_edge : edge₁₂.{u}.edge = yonedaEquiv ι₁₂ := (rfl)

/-- The vertices of the cospan `Λ[2, 2]` are its two sources and its target. -/
lemma vertex_cases (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    k = (Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₀₂) ∨
      k = (Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₁₂) ∨
        k = (Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₀₂) := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective k.val
  fin_cases i
  · refine .inl (Subtype.ext (hi.symm.trans ?_))
    ext t; fin_cases t; rfl
  · refine .inr (.inl (Subtype.ext (hi.symm.trans ?_)))
    ext t; fin_cases t; rfl
  · refine .inr (.inr (Subtype.ext (hi.symm.trans ?_)))
    ext t; fin_cases t; rfl

end horn₂₂

namespace square

/-- The edge of `Δ[0] ⋆ Λ[2, 2]` from the cone point to the vertex `1` of the cospan is the edge
of the square from `(0, 0)` to `(0, 1)`. -/
private lemma coneIso_leg_one_aux :
    (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂) ≫
      coneIso.{u}.hom =
    CartesianMonoidalCategory.lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) := by
  refine hom_ext_stdSimplex_one ?_ ?_
  · rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc]
    simp [stdSimplex.const_const_eq_δ_rev]
  · rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc]
    simp [stdSimplex.const_const_eq_δ_rev]

variable {X : SSet.{u}} {p : (Λ[2, 2] : SSet.{u}) ⟶ X} {d : (slice p) _⦋0⦌} {τ : Δ[1] ⊗ Δ[1] ⟶ X}

/-- The leg at the vertex `0` of a cone given by a square. -/
private lemma leg_edge_eq_edgeFst (hd : (slice.objEquiv d).val = coneIso.hom ≫ τ) :
    (slice.leg d ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv horn₂₂.ι₀₂))).edge =
      (edgeFst τ 0).edge := by
  rw [slice.leg_edge, ← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hd,
    edgeFst_edge, ← stdSimplexIso_inv_comp_map_comp_coneIso_hom]
  simp only [Category.assoc]

/-- The leg at the vertex `1` of a cone given by a square. -/
private lemma leg_edge_eq_edgeSnd (hd : (slice.objEquiv d).val = coneIso.hom ≫ τ) :
    (slice.leg d ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv horn₂₂.ι₁₂))).edge =
      (edgeSnd τ 0).edge := by
  rw [slice.leg_edge, ← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hd,
    edgeSnd_edge, ← coneIso_leg_one_aux]
  simp only [Category.assoc]

end square
end SSet

namespace CategoryTheory.nerve
open SSet SSet.slice
variable {C : Type u} [Category.{v} C]

/-- Whether edges of a nerve form a pullback square only depends on their `1`-simplices. -/
lemma isPullback_homEquiv_congr {x y z t x' y' z' t' : (nerve C) _⦋0⦌}
    {a : (nerve C).Edge x y} {b : (nerve C).Edge x z} {f : (nerve C).Edge y t}
    {g : (nerve C).Edge z t} {a' : (nerve C).Edge x' y'} {b' : (nerve C).Edge x' z'}
    {f' : (nerve C).Edge y' t'} {g' : (nerve C).Edge z' t'} (ha : a.edge = a'.edge)
    (hb : b.edge = b'.edge) (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) :
    IsPullback (homEquiv a) (homEquiv b) (homEquiv f) (homEquiv g) ↔
      IsPullback (homEquiv a') (homEquiv b') (homEquiv f') (homEquiv g') := by
  obtain rfl : x = x' := by rw [← a.src_eq, ← a'.src_eq, ha]
  obtain rfl : y = y' := by rw [← a.tgt_eq, ← a'.tgt_eq, ha]
  obtain rfl : z = z' := by rw [← b.tgt_eq, ← b'.tgt_eq, hb]
  obtain rfl : t = t' := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  rw [Edge.ext ha, Edge.ext hb, Edge.ext hf, Edge.ext hg]

variable {p : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C}

/-- A commutative square on a cospan in a nerve is a cone. -/
lemma exists_cone_horn₂₂ {w : (nerve C) _⦋0⦌} (a : (nerve C).Edge w
      (p.app _ ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))))
    (b : (nerve C).Edge w
      (p.app _ ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))))
    (h : homEquiv a ≫ homEquiv (horn₂₂.edge₀₂.map p) =
      homEquiv b ≫ homEquiv (horn₂₂.edge₁₂.map p)) :
    ∃ d : (slice p) _⦋0⦌, 
      (leg d ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))).edge = a.edge ∧
        (leg d ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))).edge = b.edge := by
  obtain ⟨s⟩ := nonempty_compStruct_of_homEquiv_comp (e₀₁ := a) (e₁₂ := horn₂₂.edge₀₂.map p)
    (e₀₂ := homEquiv.symm (homEquiv a ≫ homEquiv (horn₂₂.edge₀₂.map p)))
    (Equiv.apply_symm_apply _ _).symm
  obtain ⟨s'⟩ := nonempty_compStruct_of_homEquiv_comp (e₀₁ := b) (e₁₂ := horn₂₂.edge₁₂.map p)
    (e₀₂ := homEquiv.symm (homEquiv a ≫ homEquiv (horn₂₂.edge₀₂.map p)))
    (h.symm.trans (Equiv.apply_symm_apply _ _).symm)
  obtain ⟨τ, -, -, h₁, h₂, h₃, h₄⟩ := s.exists_square s'
  have hp : square.cospan τ = p := by
    refine horn₂₂.isPushout.hom_ext (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv.injective ?_)
    · rw [square.ι_one_comp_cospan, ← square.edgeSnd_edge, h₂, SSet.yonedaEquiv_comp, Edge.map_edge,
        horn₂₂.edge₀₂_edge]
    · rw [square.ι_zero_comp_cospan, ← square.edgeFst_edge, h₄, SSet.yonedaEquiv_comp,
      Edge.map_edge,
        horn₂₂.edge₁₂_edge]
  let d : (slice p) _⦋0⦌ :=
    slice.objEquiv.symm ⟨square.coneIso.hom ≫ τ, by rw [← square.cospan_def, hp]⟩
  have hd : (slice.objEquiv d).val = square.coneIso.hom ≫ τ := by rw [Equiv.apply_symm_apply]
  exact ⟨d, (square.leg_edge_eq_edgeFst hd).trans h₁, (square.leg_edge_eq_edgeSnd hd).trans h₃⟩

/-- The legs of a cone over a cospan in a nerve form a commutative square. -/
lemma leg_horn₂₂_comm (d : (slice p) _⦋0⦌) :
    homEquiv (leg d _) ≫ homEquiv (horn₂₂.edge₀₂.map p) =
      homEquiv (leg d _) ≫ homEquiv (horn₂₂.edge₁₂.map p) :=
  (homEquiv_comp (legMapCompStruct d horn₂₂.edge₀₂)).trans
    (homEquiv_comp (legMapCompStruct d horn₂₂.edge₁₂)).symm

/-- Compatibility with the legs over a cospan is tested at its two sources. -/
lemma forall_comp_leg_horn₂₂_iff {c d : (slice p) _⦋0⦌}
    (f : nerveEquiv ((π p).app _ d) ⟶ nerveEquiv ((π p).app _ c)) :
    (∀ k, f ≫ homEquiv (leg c k) = homEquiv (leg d k)) ↔
      f ≫ homEquiv (leg c ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))) =
          homEquiv (leg d _) ∧
        f ≫ homEquiv (leg c ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))) =
          homEquiv (leg d _) := by
  refine ⟨fun h ↦ ⟨h _, h _⟩, fun ⟨h₀, h₁⟩ k ↦ ?_⟩
  obtain rfl | rfl | rfl := horn₂₂.vertex_cases k
  · exact h₀
  · exact h₁
  · rw [← homEquiv_comp (legMapCompStruct c horn₂₂.edge₀₂),
      ← homEquiv_comp (legMapCompStruct d horn₂₂.edge₀₂), ← Category.assoc, h₀]

/-- **Limit cones over a cospan in a nerve** are the pullback squares of the category. -/
theorem isLimit_horn₂₂_iff (c : (slice p) _⦋0⦌) : slice.IsLimit p c ↔
    IsPullback (homEquiv (leg c _)) (homEquiv (leg c _)) (homEquiv (horn₂₂.edge₀₂.map p))
      (homEquiv (horn₂₂.edge₁₂.map p)) := by
  rw [isLimit_iff]
  constructor
  · intro h
    have key (W : C)
        (a : W ⟶ nerveEquiv (p.app (op ⦋0⦌)
          ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))))
        (b : W ⟶ nerveEquiv (p.app (op ⦋0⦌)
          ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))))
        (hab : a ≫ homEquiv (horn₂₂.edge₀₂.map p) = b ≫ homEquiv (horn₂₂.edge₁₂.map p)) :
        ∃! l : W ⟶ nerveEquiv ((π p).app _ c),
          l ≫ homEquiv (leg c _) = a ∧ l ≫ homEquiv (leg c _) = b := by
      obtain ⟨w, rfl⟩ := nerveEquiv.surjective W
      obtain ⟨d, h₀, h₁⟩ := exists_cone_horn₂₂ (homEquiv.symm a) (homEquiv.symm b)
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hab])
      obtain rfl : (π p).app _ d = w :=
        (leg d _).src_eq.symm.trans ((congrArg _ h₀).trans (homEquiv.symm a).src_eq)
      have e₀ := (Equiv.eq_symm_apply _).1 (Edge.ext h₀)
      have e₁ := (Equiv.eq_symm_apply _).1 (Edge.ext h₁)
      obtain ⟨l, hl, hu⟩ := h d
      exact ⟨l, ⟨(hl _).trans e₀, (hl _).trans e₁⟩, fun l' hl' ↦ hu l'
        ((forall_comp_leg_horn₂₂_iff l').2 ⟨hl'.1.trans e₀.symm, hl'.2.trans e₁.symm⟩)⟩
    exact ⟨⟨leg_horn₂₂_comm c⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ (key s.pt s.fst s.snd s.condition).choose)
      (fun s ↦ (key s.pt s.fst s.snd s.condition).choose_spec.1.1)
      (fun s ↦ (key s.pt s.fst s.snd s.condition).choose_spec.1.2)
      fun s m h₁ h₂ ↦ (key s.pt s.fst s.snd s.condition).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩
  · intro h d
    refine ⟨h.lift _ _ (leg_horn₂₂_comm d), (forall_comp_leg_horn₂₂_iff _).2
      ⟨h.lift_fst _ _ _, h.lift_snd _ _ _⟩, fun l hl ↦ h.hom_ext ?_ ?_⟩
    · exact (hl _).trans (h.lift_fst _ _ _).symm
    · exact (hl _).trans (h.lift_snd _ _ _).symm

/-- **Pullback squares in a nerve.** A square in the nerve of a category is a pullback square
exactly when its edges form a pullback square in the category. -/
theorem isPullbackSquare_iff (σ : (Δ[1] ⊗ Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    IsPullbackSquare σ ↔ IsPullback (homEquiv (square.edgeFst σ 0)) (homEquiv (square.edgeSnd σ 0))
      (homEquiv (square.edgeSnd σ 1)) (homEquiv (square.edgeFst σ 1)) := by
  have hc : (slice.objEquiv (square.cone σ)).val = square.coneIso.hom ≫ σ := square.objEquiv_cone σ
  rw [SSet.isPullbackSquare_iff, isLimit_horn₂₂_iff]
  refine isPullback_homEquiv_congr (square.leg_edge_eq_edgeFst hc) (square.leg_edge_eq_edgeSnd hc)
    ?_ ?_
  · rw [Edge.map_edge, horn₂₂.edge₀₂_edge, ← SSet.yonedaEquiv_comp, square.ι_one_comp_cospan,
      square.edgeSnd_edge]
  · rw [Edge.map_edge, horn₂₂.edge₁₂_edge, ← SSet.yonedaEquiv_comp, square.ι_zero_comp_cospan,
      square.edgeFst_edge]

end CategoryTheory.nerve

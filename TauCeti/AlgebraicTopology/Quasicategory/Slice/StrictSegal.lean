/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Slices of strict Segal simplicial sets

Maps to a strict Segal simplicial set, such as the nerve of a category, are determined by their
values on edges (`SSet.IsStrictSegal.hom_ext`). So maps from a join `X ⋆ K` are determined by the
two factors and the edges between them (`SSet.join.hom_ext_of_edge`), a cone is determined by its
legs (`SSet.slice.ext_of_leg`), and an edge of a slice by its projection and its target
(`SSet.slice.eq_of_π_eq_of_δ_zero_eq`). Simplices lift along the projection of a slice with
prescribed last vertex (`SSet.slice.exists_lift_last`), because this projection is a right
fibration. Hence the slices of a strict Segal simplicial set are strict Segal
(`SSet.slice.isStrictSegal`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and Proposition 2.1.2.1.
-/

public section

universe u
open CategoryTheory Opposite Simplicial

namespace SSet
variable {X Y K C : SSet.{u}}

/-- Maps to a strict Segal simplicial set agree when they agree on edges. -/
lemma IsStrictSegal.hom_ext [Y.IsStrictSegal] {f g : X ⟶ Y}
    (h : ∀ x : X _⦋1⦌, f.app _ x = g.app _ x) : f = g := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  cases n with
  | zero =>
    change (f.app (op ⦋0⦌)) x = (g.app (op ⦋0⦌)) x
    have e : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = x := by
      rw [← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ _), op_id, X.map_id,
        id_apply]
    rw [← e, NatTrans.naturality_apply, h, ← NatTrans.naturality_apply]
  | succ n =>
    refine (IsStrictSegal.segal (X := Y) _).injective (Path.ext' fun i ↦ ?_)
    change (Y.spine _ ((f.app (op ⦋n + 1⦌)) x)).arrow i =
      (Y.spine _ ((g.app (op ⦋n + 1⦌)) x)).arrow i
    rw [spine_arrow, spine_arrow, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h _

private lemma yonedaEquiv_const_apply_eq (i t : Fin 2) :
    yonedaEquiv (const (stdSimplex.const 1 i _) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) t = i :=
  rfl

/-- An edge of a join from the first factor to the second is the join of its two end points. -/
private lemma join.exists_eq_map_const (y : Δ[1] ⟶ join X K)
    (h₀ : yonedaEquiv (y ≫ π X K) 0 = 0) (h₁ : yonedaEquiv (y ≫ π X K) 1 = 1) :
    ∃ (x : X _⦋0⦌) (k : K _⦋0⦌), y = (stdSimplexIso.{u} 0 0).inv ≫
      map (const x : Δ[0] ⟶ X) (const k : Δ[0] ⟶ K) := by
  let y' : join Δ[0] Δ[0] ⟶ join X K := (stdSimplexIso.{u} 0 0).hom ≫ y
  have hy : y' ≫ π X K = π _ _ := by
    have : y ≫ π X K = (stdSimplexIso.{u} 0 0).inv ≫ π _ _ := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      refine Eq.trans ?_ (yonedaEquiv_stdSimplexIso_inv_comp_π.{u} (n := 0) (m := 0) t).symm
      fin_cases t
      · simpa using h₀
      · simpa using h₁
    simp only [y', Category.assoc, this, Iso.hom_inv_id_assoc]
  obtain ⟨a, ha⟩ := exists_comp_inl_eq_iff.2 (show (inl _ _ ≫ y') ≫ π X K = _ by
    rw [Category.assoc, hy, inl_π])
  obtain ⟨b, hb⟩ := exists_comp_inr_eq_iff.2 (show (inr _ _ ≫ y') ≫ π X K = _ by
    rw [Category.assoc, hy, inr_π])
  refine ⟨yonedaEquiv a, yonedaEquiv b, ?_⟩
  rw [← yonedaEquiv_symm_zero, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, ← hom_ext_of_comp_π (G := map a b) hy (by rw [← ha, inl_map])
      (by rw [← hb, inr_map])]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- Maps from a join to a strict Segal simplicial set agree when they agree on the two factors and
on the edges between them. -/
lemma join.hom_ext_of_edge [C.IsStrictSegal] {f g : join X K ⟶ C}
    (hl : inl X K ≫ f = inl X K ≫ g) (hr : inr X K ≫ f = inr X K ≫ g)
    (h : ∀ (x : X _⦋0⦌) (k : K _⦋0⦌), map (const x : Δ[0] ⟶ X) (const k : Δ[0] ⟶ K) ≫ f =
      map (const x) (const k) ≫ g) : f = g := by
  refine IsStrictSegal.hom_ext fun y ↦ ?_
  obtain ⟨y, rfl⟩ := yonedaEquiv.surjective y
  rw [← yonedaEquiv_comp, ← yonedaEquiv_comp]
  congr 1
  have hm : yonedaEquiv (y ≫ π X K) 0 ≤ yonedaEquiv (y ≫ π X K) 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le _)
  -- The edge lies in the first factor, in the second factor, or goes from the first to the second.
  have hconst (i : Fin 2) (h₀ : yonedaEquiv (y ≫ π X K) 0 = i)
      (h₁ : yonedaEquiv (y ≫ π X K) 1 = i) : y ≫ π X K = const (stdSimplex.const 1 i _) := by
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ Eq.trans ?_ (yonedaEquiv_const_apply_eq.{u} i t).symm
    fin_cases t
    exacts [h₀, h₁]
  by_cases h₁ : yonedaEquiv (y ≫ π X K) 1 = 0
  · obtain ⟨a, rfl⟩ := exists_comp_inl_eq_iff.2 (hconst 0 (Fin.le_zero_iff.1 (hm.trans h₁.le)) h₁)
    rw [Category.assoc, Category.assoc, hl]
  replace h₁ := Fin.eq_one_of_ne_zero _ h₁
  by_cases h₀ : yonedaEquiv (y ≫ π X K) 0 = 0
  · obtain ⟨x, k, rfl⟩ := exists_eq_map_const y h₀ h₁
    rw [Category.assoc, Category.assoc, h]
  · obtain ⟨a, rfl⟩ := exists_comp_inr_eq_iff.2 (hconst 1 (Fin.eq_one_of_ne_zero _ h₀) h₁)
    rw [Category.assoc, Category.assoc, hr]

/-- In a strict Segal simplicial set, the long edges of two triangles agree when the other edges
do. -/
lemma IsStrictSegal.compStruct_edge_eq [C.IsStrictSegal] {x y z x' y' z' : C _⦋0⦌}
    {e₀₁ : C.Edge x y} {e₁₂ : C.Edge y z} {e₀₂ : C.Edge x z} {e₀₁' : C.Edge x' y'}
    {e₁₂' : C.Edge y' z'} {e₀₂' : C.Edge x' z'} (s : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (s' : Edge.CompStruct e₀₁' e₁₂' e₀₂') (h : e₀₁.edge = e₀₁'.edge) (h' : e₁₂.edge = e₁₂'.edge) :
    e₀₂.edge = e₀₂'.edge := by
  have : s.simplex = s'.simplex := by
    have h0 (t : C _⦋2⦌) : C.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op t = C.δ 2 t := by
      rw [SimplexCategory.mkOfSucc_zero_eq_δ]; rfl
    have h1 (t : C _⦋2⦌) : C.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op t = C.δ 0 t := by
      rw [SimplexCategory.mkOfSucc_one_eq_δ]; rfl
    refine (IsStrictSegal.segal (X := C) 2).injective (Path.ext' fun i ↦ ?_)
    rw [spine_arrow, spine_arrow]
    fin_cases i
    · exact (h0 _).trans ((s.d₂.trans (h.trans s'.d₂.symm)).trans (h0 _).symm)
    · exact (h1 _).trans ((s.d₀.trans (h'.trans s'.d₀.symm)).trans (h1 _).symm)
  rw [← s.d₁, ← s'.d₁, this]

namespace slice
variable {p : K ⟶ C}

/-- Maps to a slice of a strict Segal simplicial set agree when they agree on vertices and after
the projection. -/
lemma hom_ext_of_isStrictSegal [C.IsStrictSegal] {a b : X ⟶ slice p} (h : a ≫ π p = b ≫ π p)
    (h₀ : ∀ x : X _⦋0⦌, a.app _ x = b.app _ x) : a = b := by
  refine hom_ext (join.hom_ext_of_edge (by rw [← comp_π, ← comp_π, h])
    (by rw [(homEquiv a).property, (homEquiv b).property]) fun x k ↦ ?_)
  have key (c : X ⟶ slice p) : join.map (const x : Δ[0] ⟶ X) (const k : Δ[0] ⟶ K) ≫
      (homEquiv c).val = join.map (𝟙 _) (const k) ≫ (homEquiv (const (c.app _ x))).val := by
    rw [← const_comp, homEquiv_comp_coe, ← join.map_comp_assoc, Category.id_comp,
      Category.comp_id]
  rw [key a, key b, h₀]

/-- Cones in a strict Segal simplicial set agree when their legs do. -/
lemma ext_of_leg [C.IsStrictSegal] {c c' : (slice p) _⦋0⦌} (h : (π p).app _ c = (π p).app _ c')
    (he : ∀ k, (leg c k).edge = (leg c' k).edge) : c = c' := by
  rw [π_app, π_app] at h
  refine objEquiv.injective (Subtype.ext (join.hom_ext_of_edge (yonedaEquiv.injective h)
    (by rw [(objEquiv c).property, (objEquiv c').property]) fun x k ↦ ?_))
  have hx : (const x : Δ[0] ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have := he k
  rw [leg_edge, leg_edge, yonedaEquiv_symm_zero] at this
  have := (cancel_epi _).1 (yonedaEquiv.injective this)
  exact (congrArg (fun a ↦ join.map a (const k) ≫ (objEquiv c).val) hx).trans
    (this.trans (congrArg (fun a ↦ join.map a (const k) ≫ (objEquiv c').val) hx).symm)

/-- An edge of a slice of a strict Segal simplicial set is determined by its projection and its
target. -/
lemma eq_of_π_eq_of_δ_zero_eq [C.IsStrictSegal] {e e' : (slice p) _⦋1⦌}
    (h : (π p).app _ e = (π p).app _ e') (h₀ : (slice p).δ 0 e = (slice p).δ 0 e') : e = e' := by
  have h₁ : (slice p).δ 1 e = (slice p).δ 1 e' := by
    refine ext_of_leg ?_ fun k ↦ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, h]
    · exact IsStrictSegal.compStruct_edge_eq (legCompStruct (Edge.mk' e) k)
        (legCompStruct (Edge.mk' e') k) (by exact h) (by rw [h₀])
  refine yonedaEquiv.symm.injective (hom_ext_of_isStrictSegal ?_ fun x ↦ ?_)
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  · obtain ⟨g, rfl⟩ := yonedaEquiv.surjective x
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp]
    obtain ⟨i, rfl⟩ : ∃ i, g = stdSimplex.δ i := by
      refine ⟨(yonedaEquiv g 0).rev, ?_⟩
      rw [← stdSimplex.const_const_eq_δ_rev]
      refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · exact congrArg (fun a ↦ yonedaEquiv (yonedaEquiv.symm a)) h₀
    · exact congrArg (fun a ↦ yonedaEquiv (yonedaEquiv.symm a)) h₁

/-- Simplices of a strict Segal simplicial set lift to its slices with prescribed last vertex. -/
lemma exists_lift_last [C.IsStrictSegal] {n : ℕ} (s : C _⦋n⦌) (c : (slice p) _⦋0⦌)
    (h : C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s = (π p).app _ c) :
    ∃ t : (slice p) _⦋n⦌, (π p).app _ t = s ∧
      (slice p).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op t = c := by
  have : Quasicategory C := inferInstance
  have : RightFibration (π p) := rightFibration_π p
  have hv {Z : SSet.{u}} (l : Δ[n] ⟶ Z) :
      Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op (yonedaEquiv l) =
        l.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) :=
    (NatTrans.naturality_apply l _ _).symm.trans rfl
  have sq : CommSq (const c : Δ[0] ⟶ slice p)
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) (π p)
      (yonedaEquiv.symm s) := ⟨by
    rw [const_comp, const_comp, ← hv, Equiv.apply_symm_apply, h]⟩
  have hl : HasLiftingProperty
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) (π p) :=
    (rightAnodyneExtensions_const_last n).hasLiftingProperty _
  obtain ⟨l, h₁, h₂⟩ := (hl.sq_hasLift sq).exists_lift.some
  refine ⟨yonedaEquiv l, by rw [← yonedaEquiv_comp, h₂, Equiv.apply_symm_apply], ?_⟩
  rw [hv]
  have := congrArg yonedaEquiv h₁
  rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at this

/-- The slices of a strict Segal simplicial set are strict Segal. -/
instance isStrictSegal [C.IsStrictSegal] : (slice p).IsStrictSegal where
  segal n := by
    constructor
    · intro s s' h
      have hv (i : Fin (n + 1)) : (slice p).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s =
          (slice p).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s' := by
        rw [← spine_vertex, ← spine_vertex, h]
      have ha (i : Fin n) : (slice p).map (SimplexCategory.mkOfSucc i).op s =
          (slice p).map (SimplexCategory.mkOfSucc i).op s' := by
        rw [← spine_arrow, ← spine_arrow, h]
      have hπ : (π p).app _ s = (π p).app _ s' := by
        refine (IsStrictSegal.segal (X := C) n).injective
          (Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
        · rw [spine_vertex, spine_vertex, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, hv]
        · rw [spine_arrow, spine_arrow, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, ha]
      refine yonedaEquiv.symm.injective (hom_ext_of_isStrictSegal ?_ fun x ↦ ?_)
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hπ]
      · obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
        obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero g
        exact hv i
    · intro P
      obtain ⟨s, hs⟩ := (IsStrictSegal.segal (X := C) n).surjective (P.map (π p))
      obtain ⟨t, ht, ht'⟩ := exists_lift_last (p := p) s (P.vertex (Fin.last n)) (by
        rw [← spine_vertex, hs]; rfl)
      have hπ (i : Fin n) : (π p).app _ (((slice p).spine n t).arrow i) =
          (π p).app _ (P.arrow i) := by
        rw [spine_arrow, NatTrans.naturality_apply, ht, ← spine_arrow, hs]; rfl
      have hv (i : Fin (n + 1)) : ((slice p).spine n t).vertex i = P.vertex i := by
        induction i using Fin.reverseInduction with
        | last => rw [spine_vertex, ht']
        | cast i hi =>
          have := eq_of_π_eq_of_δ_zero_eq (hπ i) (by rw [Path.arrow_tgt, Path.arrow_tgt, hi])
          rw [← Path.arrow_src, ← Path.arrow_src, this]
      exact ⟨t, Path.ext (funext hv) (funext fun i ↦
        eq_of_π_eq_of_δ_zero_eq (hπ i) (by rw [Path.arrow_tgt, Path.arrow_tgt, hv]))⟩

end slice
end SSet

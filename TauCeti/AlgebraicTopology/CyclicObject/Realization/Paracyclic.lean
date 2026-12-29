/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Simplex
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.CyclicCategory.Relations
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Desc

/-!
# The action of the real line on the realization of a paracyclic set

A paracyclic set is a functor `X : Λ_∞ᵒᵖ ⥤ Type u`. The geometric realization of its underlying
simplicial set carries an action of the group `ℝ`. This file constructs this action on the point-set
realization and shows that it is continuous and natural in `X`.

A simplex `x` of `X` over `[n]` has a characteristic map `Δⁿ → |X|`. The topological simplex `Δⁿ`
maps injectively onto the set of points with `F 0 = 0` of the topological paracyclic simplex
`ParacyclicSimplex n`, whose points cut the real line into intervals. We extend the characteristic
map to a map `realize x` on all of `ParacyclicSimplex n`. Suppose that the interval with index `j`
contains the origin (`ParacyclicSimplex.CutsAt`). Splitting it at the origin gives `n + 2` intervals
which subdivide `[0, 1]`, that is, a point `F.cut j` of `Δⁿ⁺¹`. The morphism
`cutHom n j : [n + 1] ⟶ [n]` of `Λ_∞` glues the two parts back together, and `realize x F` is the
point `F.cut j` of the simplex `X(cutHom n j) x`.

If the origin is an end point of an interval, then there are several choices of `j`, but they give
the same point of `|X|`. The characteristic maps are natural in `Λ_∞`, not only in `Δ`. As `ℝ` acts
on `ParacyclicSimplex n` by maps commuting with the morphisms of `Λ_∞`, it therefore acts on `|X|`,
by `θ +ᵥ realize x F = realize x (θ +ᵥ F)`.

## Main definitions

* `TauCeti.ParacyclicCategory.realize`: the characteristic maps on the paracyclic simplices.
* The instance of `AddAction ℝ` on the realization of a paracyclic set, and its continuity.
* `TauCeti.ParacyclicCategory.realizeHomeomorph`: the realization of the paracyclic set
  `Λ_∞(-, [n])` is `ParacyclicSimplex n`.

## Main results

* `TauCeti.ParacyclicCategory.realize_map`: the characteristic maps are natural in `Λ_∞`.
* `TauCeti.ParacyclicCategory.continuous_realize`: they are continuous.
* `TauCeti.ParacyclicCategory.vadd_realize`: they commute with the actions of `ℝ`.
* `TauCeti.ParacyclicCategory.toTop_map_vadd`: morphisms of paracyclic sets realize to equivariant
  maps.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B, Construction B.9. There the realization of a paracyclic space is a coend against the
  topological paracyclic simplices. Here the space is the usual realization of the simplicial set,
  and the action is transported along the characteristic maps.
-/

public section

open CategoryTheory Convexity Opposite Simplicial SSet Set

universe u

namespace TauCeti

namespace ParacyclicCategory

open ParacyclicSimplex

/-! ### Characteristic maps -/

variable {m n : ℕ} {X : ParacyclicCategoryᵒᵖ ⥤ Type u}

/-- The point of the realization of a paracyclic set given by a point of the topological simplex.
This is `SSet.toTopObjMk`, for a simplex written as an element of `X.obj (op (mk n))`. -/
private noncomputable def pt (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (n + 1))) :
    |fromSimplex.op ⋙ X| :=
  toTopObjMk (X := fromSimplex.op ⋙ X) x w

private lemma pt_map (φ : ⦋m⦌ ⟶ ⦋n⦌) (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (m + 1))) :
    pt (X.map (ofSimplex φ).op x) w = pt x (w.map φ) := by
  rw [ofSimplex_eq]
  -- By definition of the composite functor, it sends `φ.op` to `X.map (fromSimplex.map φ).op`.
  exact toTopObjMk_map (X := fromSimplex.op ⋙ X) φ x w

/-- The point of the realization given by a point `F` of the paracyclic simplex, computed by cutting
at the origin in the interval with index `j`. -/
private noncomputable def cutPt (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) (j : ℤ)
    (h : F.CutsAt j) : |fromSimplex.op ⋙ X| :=
  pt (X.map (cutHom n j).op x) (F.cut j h)

private lemma ofSimplex_δ_apply (i : Fin (n + 2)) {r : ℕ} (hr : r ≤ n) :
    ofSimplex (SimplexCategory.δ i) r = if r < (i : ℕ) then (r : ℤ) else r + 1 := by
  rw [ofSimplex_eq]
  exact fromSimplex_map_δ_apply_natCast i hr

private lemma cutPt_eq_of_apply_eq_zero (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {j : ℤ}
    (h : F.CutsAt j) {w : StdSimplex ℝ (Fin (n + 1))} (hw : ofStdSimplex w = map (τZPow n j) F) :
    cutPt x F j h = pt (X.map (τZPow n (-j)).op x) w := by
  have hcomp : ofSimplex (SimplexCategory.δ (Fin.last (n + 1))) ≫ cutHom n j = τZPow n (-j) :=
    hom_ext_of_le fun r hr ↦ by
      have hr' : r ≤ n := hr
      rw [ParacyclicCategory.comp_apply, ofSimplex_δ_apply _ hr',
        ite_eq_left (by rw [Fin.val_last]; omega), cutHom_apply (by omega), τZPow_apply]
      ring
  rw [cutPt, cut_eq_map_succAbove_last h hw, ← hcomp, op_comp, Functor.map_comp_apply, pt_map]
  -- The function underlying `SimplexCategory.δ i` is `i.succAbove` by definition.
  rfl

private lemma cutPt_eq_of_apply_add_one_eq_zero (x : X.obj (op (mk n))) {F : ParacyclicSimplex n}
    {j : ℤ} (h : F.CutsAt j) {w : StdSimplex ℝ (Fin (n + 1))}
    (hw : ofStdSimplex w = map (τZPow n (j + 1)) F) :
    cutPt x F j h = pt (X.map (τZPow n (-(j + 1))).op x) w := by
  have hcomp : ofSimplex (SimplexCategory.δ (0 : Fin (n + 2))) ≫ cutHom n j = τZPow n (-(j + 1)) :=
    hom_ext_of_le fun r hr ↦ by
      have hr' : r ≤ n := hr
      rw [ParacyclicCategory.comp_apply, ofSimplex_δ_apply _ hr',
        ite_eq_right (by simp), ← Nat.cast_succ, cutHom_apply (by omega), τZPow_apply]
      push_cast
      ring
  rw [cutPt, cut_eq_map_succAbove_zero h hw, ← hcomp, op_comp, Functor.map_comp_apply, pt_map]
  -- The function underlying `SimplexCategory.δ i` is `i.succAbove` by definition.
  rfl

/-- The point does not depend on the interval containing the origin at which one cuts. -/
private lemma cutPt_eq_cutPt (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {i j : ℤ}
    (hi : F.CutsAt i) (hj : F.CutsAt j) : cutPt x F i hi = cutPt x F j hj := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (le_of_not_ge hij)).symm
  induction j, hij using Int.leInduction with
  | base => rfl
  | succ j hij ih =>
    -- The interval with index `j` ends at the origin, where the interval with index `j + 1` starts.
    have h₀ : F (j + 1) = 0 := le_antisymm hj.nonpos (hi.nonneg.trans (F.monotone_coe (by omega)))
    have hj' : F.CutsAt j := ⟨(F.monotone_coe (by omega)).trans hj.nonpos, h₀.ge⟩
    obtain ⟨w, hw⟩ := exists_ofStdSimplex_eq (F := map (τZPow n (j + 1)) F) (by simpa using h₀)
    rw [ih hj', cutPt_eq_of_apply_add_one_eq_zero x hj' hw, cutPt_eq_of_apply_eq_zero x hj hw]

/-- The characteristic map of a simplex `x` of a paracyclic set `X`, from the topological paracyclic
simplex to the realization of `X`. -/
noncomputable def realize (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) :
    |fromSimplex.op ⋙ X| :=
  cutPt x F _ F.exists_cutsAt.choose_spec

private lemma realize_eq_cutPt (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {j : ℤ}
    (h : F.CutsAt j) : realize x F = cutPt x F j h := by
  rw [realize, cutPt_eq_cutPt x _ h]

/-- The value of the characteristic map at `F`, computed by cutting at the origin in the interval
with index `j`. -/
lemma realize_eq (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) :
    realize x F =
      toTopObjMk (X := fromSimplex.op ⋙ X) (n := n + 1) (X.map (cutHom n j).op x) (F.cut j h) := by
  rw [realize_eq_cutPt x h, cutPt, pt]

/-- On the topological simplex, `realize x` is the characteristic map of the simplicial set. -/
@[simp]
lemma realize_ofStdSimplex (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (n + 1))) :
    realize x (ofStdSimplex w) = toTopObjMk (X := fromSimplex.op ⋙ X) x w := by
  have h : (ofStdSimplex w).CutsAt 0 :=
    ⟨(ofStdSimplex_zero w).le, (ofStdSimplex_zero w).ge.trans (monotone_coe _ (by simp))⟩
  rw [realize_eq_cutPt x h, cutPt_eq_of_apply_eq_zero x h (w := w) (by simp), neg_zero, τZPow_zero,
    op_id, X.map_id]
  -- What is left is the definition of `pt`.
  rfl

/-- **The characteristic maps are natural in the paracyclic category.** -/
@[simp]
lemma realize_map (f : mk m ⟶ mk n) (x : X.obj (op (mk n))) (F : ParacyclicSimplex m) :
    realize (X.map f.op x) F = realize x (F.map f) := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  obtain ⟨φ, hφ, hcut⟩ := exists_cut_map hj f
  rw [realize_eq_cutPt _ hj, realize_eq_cutPt x (hj.map f), cutPt, cutPt, hcut, ← pt_map]
  simp only [← Functor.map_comp_apply, ← op_comp, hφ]

/-- The characteristic maps are continuous. -/
@[fun_prop]
lemma continuous_realize (x : X.obj (op (mk n))) : Continuous (realize x) := by
  refine locallyFinite_cutsAt.continuous
    (eq_univ_of_forall fun F ↦ mem_iUnion.2 F.exists_cutsAt) isClosed_cutsAt fun j ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_toTopObjMk _).comp (continuous_cut j)).congr fun F ↦
    (realize_eq x F.property).symm

/-! ### The action of the real line -/

/-- The action of `ℝ` on the realization of a paracyclic set, as a continuous family of paths. -/
private noncomputable def orbitMap (X : ParacyclicCategoryᵒᵖ ⥤ Type u) :
    C(|fromSimplex.op ⋙ X|, C(ℝ, |fromSimplex.op ⋙ X|)) :=
  toTopDesc
    (fun n x ↦ ContinuousMap.curry
      ⟨fun p : StdSimplex ℝ (Fin (n + 1)) × ℝ ↦
          realize (n := n) (X := X) x (p.2 +ᵥ ofStdSimplex p.1),
        by fun_prop⟩)
    fun m n φ x w ↦ ContinuousMap.ext fun θ ↦ by
      have h := realize_map (ofSimplex φ) x (θ +ᵥ ofStdSimplex w)
      rw [map_vadd, map_ofSimplex_ofStdSimplex, ofSimplex_eq] at h
      -- The goal is `h`, by definition of `ContinuousMap.curry` and because the composite functor
      -- sends `φ.op` to `X.map (fromSimplex.map φ).op` by definition.
      exact h

private lemma orbitMap_pt (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (n + 1))) (θ : ℝ) :
    orbitMap X (pt x w) θ = realize x (θ +ᵥ ofStdSimplex w) := by
  rw [orbitMap, pt]
  -- The value of the curried map at `w` and `θ` is `realize x (θ +ᵥ ofStdSimplex w)` by definition.
  exact DFunLike.congr_fun (toTopDesc_toTopObjMk _ _ (X := fromSimplex.op ⋙ X) x w) θ

private lemma orbitMap_realize (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) (θ : ℝ) :
    orbitMap X (realize x F) θ = realize x (θ +ᵥ F) := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  rw [realize_eq_cutPt x hj, cutPt, orbitMap_pt, realize_map, map_vadd,
    map_cutHom_ofStdSimplex_cut]

/-- Every point of the realization is a value of a characteristic map. -/
lemma exists_realize_eq (p : |fromSimplex.op ⋙ X|) :
    ∃ (n : ℕ) (x : X.obj (op (mk n))) (F : ParacyclicSimplex n), realize x F = p := by
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk p
  exact ⟨n, x, ofStdSimplex w, realize_ofStdSimplex x w⟩

/-- **The action of the real line on the realization of a paracyclic set.** It is given by the
translations of the topological paracyclic simplices. -/
@[no_expose]
noncomputable instance : AddAction ℝ |fromSimplex.op ⋙ X| where
  vadd θ p := orbitMap X p θ
  -- The remaining fields are proved for `orbitMap`, which is the action by definition.
  zero_vadd p := by
    obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
    exact (orbitMap_realize x F 0).trans (by rw [zero_vadd])
  add_vadd θ η p := by
    obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
    refine (orbitMap_realize x F _).trans (Eq.trans ?_ (congrArg (orbitMap X · θ)
      (orbitMap_realize x F η)).symm)
    rw [orbitMap_realize, add_vadd]

/-- The characteristic maps commute with the actions of `ℝ`. -/
@[simp]
lemma vadd_realize (θ : ℝ) (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) :
    θ +ᵥ realize x F = realize x (θ +ᵥ F) :=
  -- The action is defined by `orbitMap`.
  orbitMap_realize x F θ

instance : ContinuousVAdd ℝ |fromSimplex.op ⋙ X| where
  -- The action is defined by `orbitMap`.
  continuous_vadd := (ContinuousMap.continuous_uncurry_of_continuous (orbitMap X)).comp
    continuous_swap

/-- Translation by `1` is given by the operators `τ_n ^ (n + 1)` on simplices. -/
lemma one_vadd_realize (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) :
    (1 : ℝ) +ᵥ realize x F = realize (X.map (τZPow n ((n : ℤ) + 1)).op x) F := by
  rw [vadd_realize, one_vadd, realize_map]

/-- The realization of a morphism of paracyclic sets commutes with the characteristic maps. -/
@[simp]
lemma toTop_map_realize {Y : ParacyclicCategoryᵒᵖ ⥤ Type u} (f : X ⟶ Y) (x : X.obj (op (mk n)))
    (F : ParacyclicSimplex n) :
    toTop.map (Functor.whiskerLeft fromSimplex.op f) (realize x F) =
      realize (f.app (op (mk n)) x) F := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  rw [realize_eq_cutPt x hj, realize_eq_cutPt _ hj, cutPt, cutPt, ← NatTrans.naturality_apply]
  -- By definition, `pt` is `toTopObjMk`, and the components of the whiskered transformation are
  -- those of `f`.
  exact toTop_map_toTopObjMk (Functor.whiskerLeft fromSimplex.op f) (n := n + 1) _ _

/-- The realization of a morphism of paracyclic sets commutes with the actions of `ℝ`. -/
@[simp]
lemma toTop_map_vadd {Y : ParacyclicCategoryᵒᵖ ⥤ Type u} (f : X ⟶ Y) (θ : ℝ)
    (p : |fromSimplex.op ⋙ X|) :
    toTop.map (Functor.whiskerLeft fromSimplex.op f) (θ +ᵥ p) =
      θ +ᵥ toTop.map (Functor.whiskerLeft fromSimplex.op f) p := by
  obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
  rw [vadd_realize, toTop_map_realize, toTop_map_realize, vadd_realize]

/-! ### Representable paracyclic sets -/

/-- The map from the realization of `Λ_∞(-, [n])` to the topological paracyclic simplex which sends
the point `F` of the simplex `f : [m] ⟶ [n]` to the image of `F` under `f`. -/
private noncomputable def fromRepresentable (n : ℕ) :
    C(|fromSimplex.op ⋙ yoneda.obj (mk n)|, ParacyclicSimplex n) :=
  toTopDesc
    (fun m (f : mk m ⟶ mk n) ↦
      ⟨fun w ↦ (ofStdSimplex w).map f, by fun_prop⟩)
    fun l m φ (f : mk m ⟶ mk n) w ↦ by
      have h : (ofStdSimplex w).map (ofSimplex φ ≫ f) = (ofStdSimplex (w.map φ)).map f := by
        rw [map_comp, map_ofSimplex_ofStdSimplex]
      rw [ofSimplex_eq] at h
      -- The goal is `h`, because `fromSimplex.op ⋙ yoneda.obj (mk n)` sends `φ.op` to
      -- precomposition with `fromSimplex.map φ` by definition.
      exact h

private lemma fromRepresentable_realize (f : mk m ⟶ mk n) (F : ParacyclicSimplex m) :
    fromRepresentable n (realize (X := yoneda.obj (mk n)) f F) = F.map f := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  have h : fromRepresentable n (realize (X := yoneda.obj (mk n)) f F) =
      (ofStdSimplex (F.cut j hj)).map (cutHom m j ≫ f) := by
    rw [realize_eq_cutPt _ hj]
    -- By definition, `cutPt` is `toTopObjMk` at the simplex `cutHom m j ≫ f`.
    exact toTopDesc_toTopObjMk (X := fromSimplex.op ⋙ yoneda.obj (mk n)) _ _ (n := m + 1)
      (cutHom m j ≫ f) _
  rw [h, map_comp, map_cutHom_ofStdSimplex_cut]

/-- **The realization of the representable paracyclic set `Λ_∞(-, [n])` is the topological
paracyclic simplex**, by the characteristic map of the identity of `[n]`. -/
noncomputable def realizeHomeomorph (n : ℕ) :
    ParacyclicSimplex n ≃ₜ |fromSimplex.op ⋙ yoneda.obj (mk n)| where
  toFun := realize (X := yoneda.obj (mk n)) (𝟙 (mk n))
  invFun := fromRepresentable n
  left_inv F := (fromRepresentable_realize _ F).trans (map_id F)
  right_inv p := by
    obtain ⟨m, f, F, rfl⟩ := exists_realize_eq p
    rw [fromRepresentable_realize, ← realize_map (X := yoneda.obj (mk n)) f (𝟙 (mk n)) F]
    simp
  continuous_toFun := continuous_realize _
  continuous_invFun := (fromRepresentable n).continuous

@[simp]
lemma realizeHomeomorph_apply (F : ParacyclicSimplex n) :
    realizeHomeomorph n F = realize (X := yoneda.obj (mk n)) (𝟙 (mk n)) F :=
  (rfl)

@[simp]
lemma realizeHomeomorph_symm_realize (f : mk m ⟶ mk n) (F : ParacyclicSimplex m) :
    (realizeHomeomorph n).symm (realize (X := yoneda.obj (mk n)) f F) = F.map f :=
  fromRepresentable_realize f F

/-- The identification of the realization of `Λ_∞(-, [n])` commutes with the actions of `ℝ`. -/
lemma realizeHomeomorph_vadd (θ : ℝ) (F : ParacyclicSimplex n) :
    realizeHomeomorph n (θ +ᵥ F) = θ +ᵥ realizeHomeomorph n F := by
  rw [realizeHomeomorph_apply, realizeHomeomorph_apply, vadd_realize]

end ParacyclicCategory

end TauCeti

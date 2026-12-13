/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Relative extensions of simplicial maps

To extend a map along a monomorphism it suffices to fill each new cell of its relative
skeleton. When the fillers depend on a condition at a marked vertex, the condition can
be checked in the source of the monomorphism. This gives a relative lifting criterion
for families of boundaries with prescribed fillers on a subfamily.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SSet

variable {A B C K : SSet.{u}}

open relativeCellComplexOfMono

/-- An extension over a relative skeleton extends to the next stage as soon as the
attaching map of each new cell extends across its simplex. -/
lemma extends_skeleton_succ (i : A ⟶ B) (d : ℕ)
    (g : (skeletonOfMono i d : SSet) ⟶ C)
    (h : ∀ c : Cell i d, ∃ σ : Δ[d] ⟶ C,
      c.ιSigmaBoundary ≫ t i d ≫ g = ∂Δ[d].ι ≫ σ) :
    ∃ g' : (skeletonOfMono i (d + 1) : SSet) ⟶ C, r i d ≫ g' = g := by
  choose σ hσ using h
  have he : t i d ≫ g = l i d ≫ Sigma.desc σ := by
    refine Sigma.hom_ext _ _ fun c ↦ ?_
    -- The coproduct injection at c is exactly the abbreviation c.ιSigmaBoundary.
    change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
    rw [Cell.ι_l_assoc, hσ, Sigma.ι_comp_desc]
  exact ⟨_, (isPushout i d).inl_desc g (Sigma.desc σ) he⟩

/-- The factorization through a relative skeleton. -/
abbrev relativeCellComplexOfMono.stageInclusion (i : A ⟶ B) (d : ℕ) :
    A ⟶ (skeletonOfMono i d : SSet) :=
  Subcomplex.lift i le_sup_left

/-- Compatible extensions over successive relative skeleta give an extension over a mono. -/
lemma extends_of_extends_skeleton_succ (i : A ⟶ B) [Mono i] (f : A ⟶ C)
    (h : ∀ (d : ℕ) (g : (skeletonOfMono i d : SSet) ⟶ C),
      stageInclusion i d ≫ g = f →
        ∃ g' : (skeletonOfMono i (d + 1) : SSet) ⟶ C, r i d ≫ g' = g) :
    ∃ g : B ⟶ C, i ≫ g = f := by
  let T := relativeCellComplexOfMono i
  let j (d : ℕ) : A ⟶ (skeletonOfMono i d : SSet) := stageInclusion i d
  let S (d : ℕ) := { g : (skeletonOfMono i d : SSet) ⟶ C // j d ≫ g = f }
  let e : (skeletonOfMono i 0 : SSet) ≅ A := T.isoBot
  have hj : j 0 = e.inv := by
    apply (cancel_mono (skeletonOfMono i 0).ι).1
    exact (Subcomplex.lift_ι i _).trans T.fac.symm
  let base : S 0 := ⟨e.hom ≫ f, by rw [hj, Iso.inv_hom_id_assoc]⟩
  have step (d : ℕ) (g : S d) : ∃ g' : S (d + 1), r i d ≫ g'.val = g.val := by
    obtain ⟨g', hg'⟩ := h d _ g.property
    have e : j (d + 1) = j d ≫ r i d := by
      rw [← cancel_mono (skeletonOfMono i (d + 1)).ι]
      rw [Category.assoc]
      exact (Subcomplex.lift_ι i _).trans (Subcomplex.lift_ι i _).symm
    exact ⟨⟨g', by rw [e, Category.assoc, hg', g.property]⟩, hg'⟩
  let s (d : ℕ) : S d := Nat.rec (motive := S) base (fun n g ↦ (step n g).choose) d
  let cocone : Cocone T.F := ⟨C, NatTrans.ofSequence (fun n ↦ (s n).val) fun n ↦ by
    exact (step n (s n)).choose_spec.trans (Category.comp_id _).symm⟩
  refine ⟨T.isColimit.desc cocone, ?_⟩
  have hc : (skeletonOfMono i 0).ι ≫ T.isColimit.desc cocone = (s 0).val :=
    T.isColimit.fac cocone 0
  have h0 := (s 0).property
  have hi : j 0 ≫ (skeletonOfMono i 0).ι = i := Subcomplex.lift_ι i _
  rw [← hc, ← Category.assoc, hi] at h0
  exact h0

/-- The vertex of a cell obtained by restricting its attaching map and then
including the relative skeleton in the ambient simplicial set. -/
lemma relativeCellComplexOfMono.Cell.vertex_eq {i : A ⟶ B} {n : ℕ} (c : Cell i (n + 1))
    (k : Fin (n + 2)) :
    ((c.ιSigmaBoundary ≫ t i _) ≫ (skeletonOfMono i _).ι).app _ (boundary.vertex n k) =
      B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op c.simplex := by
  rw [Category.assoc, c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
  have hv : stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm k) =
      SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k := by
    ext j
    rfl
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, Cell.map, yonedaEquiv_symm_app]
  -- The inclusion of the boundary is the subtype projection on each simplex.
  exact congrArg (fun f ↦ B.map f.op c.simplex) ((congrArg stdSimplex.objEquiv
    (boundary.vertex_val _ _)).trans hv)

/-- A map on a subobject extends whenever every new nondegenerate
simplex has a marked vertex already in the subobject at which the image has the
corresponding boundary extension property. -/
lemma exists_extension_of_boundary_at_vertex (i : A ⟶ B) [Mono i] (f : A ⟶ C)
    (v : ∀ n : ℕ, Fin (n + 1)) (P : C _⦋0⦌ → Prop)
    (hp : ∀ n (σ₀ : (∂Δ[n + 1] : SSet) ⟶ C),
      P (σ₀.app _ (boundary.vertex n (v (n + 1)))) →
        ∃ σ : Δ[n + 1] ⟶ C, σ₀ = ∂Δ[n + 1].ι ≫ σ)
    (h : ∀ d (c : Cell i d), ∃ x : A _⦋0⦌,
      i.app _ x = B.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (v d)).op c.simplex ∧ P (f.app _ x)) :
    ∃ g : B ⟶ C, i ≫ g = f := by
  apply extends_of_extends_skeleton_succ i f
  intro d g hg
  refine extends_skeleton_succ i d g fun c ↦ ?_
  obtain ⟨x, hx, hfx⟩ := h d c
  cases d with
  | zero =>
    have hv : v 0 = 0 := Fin.eq_zero _
    rw [hv, SimplexCategory.const_eq_id, op_id,
      B.map_id, ConcreteCategory.id_apply] at hx
    exact (c.notMem ⟨x, hx⟩).elim
  | succ n =>
    apply hp
    let a := boundary.vertex.{u} n (v (n + 1))
    have he : (c.ιSigmaBoundary ≫ t i _).app _ a =
        (stageInclusion i (n + 1)).app _ x := by
      have hi : stageInclusion i (n + 1) ≫ (skeletonOfMono i (n + 1)).ι = i :=
        Subcomplex.lift_ι i _
      apply (mono_iff_injective ((skeletonOfMono i (n + 1)).ι.app _)).1 (by infer_instance)
      exact (c.vertex_eq _).trans ((congr($(hi).app _ x)).trans hx).symm
    rw [← hg, NatTrans.comp_app, ConcreteCategory.comp_apply, ← he] at hfx
    exact hfx

open Subcomplex

/-- Fill a family of boundaries relative to a prescribed subfamily. A simplex outside
the union projects onto the whole simplex, so the hypothesis only concerns surjective
simplices. -/
lemma extends_unionProd_boundary {n : ℕ} (S : K.Subcomplex)
    (f : (unionProd ∂Δ[n + 1] S : SSet) ⟶ C)
    (v : ∀ d : ℕ, Fin (d + 1)) (P : C _⦋0⦌ → Prop)
    (hp : ∀ d (σ₀ : (∂Δ[d + 1] : SSet) ⟶ C),
      P (σ₀.app _ (boundary.vertex d (v (d + 1)))) →
        ∃ σ : Δ[d + 1] ⟶ C, σ₀ = ∂Δ[d + 1].ι ≫ σ)
    (h : ∀ d (s : (Δ[n + 1] : SSet.{u}) _⦋d⦌), Function.Surjective s → ∀ k : K _⦋0⦌,
      P (((unionProd.ι₂ _ _ ≫ f).app _) (boundary.vertex n (s (v d)), k))) :
    ∃ g : Δ[n + 1] ⊗ K ⟶ C, (unionProd ∂Δ[n + 1] S).ι ≫ g = f := by
  refine exists_extension_of_boundary_at_vertex _ f v P hp ?_
  intro d c
  let y := c.simplex
  have hs : Function.Surjective y.1 := by
    by_contra hn
    exact c.notMem ⟨⟨y, (mem_unionProd_iff _ _ _).2 (Or.inr hn)⟩, rfl⟩
  let k := K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (v d)).op y.2
  let x := (boundary.vertex.{u} n (y.1 (v d)), k)
  refine ⟨(unionProd.ι₂ _ _).app _ x, ?_, h d y.1 hs k⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, unionProd.ι₂_ι]
  -- Whiskering the boundary inclusion by K acts by the subtype projection
  -- on the simplex coordinate and the identity on the parameter.
  change ((boundary.vertex n (y.1 (v d))).val, k) = _
  apply Prod.ext
  · ext a
    simp [y]
  · simp [k, y]

/-- Evaluating a family of maps at two vertices agrees with evaluating its
uncurried map at the corresponding pair of vertices. -/
lemma ihomObj₀Equiv_app_vertex (b : K ⟶ (ihom A).obj C) (k : K _⦋0⦌) (a : A _⦋0⦌) :
    (ihomObj₀Equiv A C (b.app _ k)).app _ a = (uncurry b).app _ (a, k) := by
  rw [ihomObj₀Equiv_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
  -- The cartesian pairing evaluates componentwise on vertices.
  change (uncurry b).app _ (a, (const k : A ⟶ K).app _ a) = _
  simp

/-- Relative lifting for families of boundaries with the marked vertex property. -/
lemma exists_lift_pre_boundary {n : ℕ} (i : A ⟶ K) [Mono i]
    (t : A ⟶ (ihom Δ[n + 1]).obj C)
    (b : K ⟶ (ihom (∂Δ[n + 1] : SSet.{u})).obj C)
    (w : t ≫ (pre ∂Δ[n + 1].ι).app C = i ≫ b)
    (v : ∀ d : ℕ, Fin (d + 1)) (P : C _⦋0⦌ → Prop)
    (hp : ∀ d (σ₀ : (∂Δ[d + 1] : SSet) ⟶ C),
      P (σ₀.app _ (boundary.vertex d (v (d + 1)))) →
        ∃ σ : Δ[d + 1] ⟶ C, σ₀ = ∂Δ[d + 1].ι ≫ σ)
    (h : ∀ d (s : (Δ[n + 1] : SSet.{u}) _⦋d⦌), Function.Surjective s → ∀ k : K _⦋0⦌,
      P ((ihomObj₀Equiv _ C (b.app _ k)).app _ (boundary.vertex n (s (v d))))) :
    ∃ l : K ⟶ (ihom Δ[n + 1]).obj C, i ≫ l = t ∧ l ≫ (pre ∂Δ[n + 1].ι).app C = b := by
  let S := Subcomplex.range i
  let e : (S : SSet) ⟶ A := inv (toRange i)
  have hi : toRange i ≫ e = 𝟙 _ := IsIso.hom_inv_id _
  have he : e ≫ i = S.ι := by
    rw [← cancel_epi (toRange i), ← Category.assoc, hi, Category.id_comp]
    exact (toRange_ι i).symm
  let push := unionProd.isPushout ∂Δ[n + 1] S
  have hw : ∂Δ[n + 1].ι ▷ (S : SSet) ≫ uncurry (e ≫ t) =
      (∂Δ[n + 1] : SSet) ◁ S.ι ≫ uncurry b := by
    rw [← uncurry_pre_app, Category.assoc, w, ← Category.assoc, he, uncurry_natural_left]
  let f := push.desc (uncurry (e ≫ t)) (uncurry b) hw
  obtain ⟨g, hg⟩ := extends_unionProd_boundary S f v P hp (by
    intro d s hs k
    have hf : unionProd.ι₂ _ _ ≫ f = uncurry b := push.inr_desc _ _ _
    rw [hf, ← ihomObj₀Equiv_app_vertex]
    exact h d s hs k)
  refine ⟨curry g, ?_, ?_⟩
  · have hl : S.ι ≫ curry g = e ≫ t := by
      rw [← curry_natural_left, ← unionProd.ι₁_ι_assoc, hg, push.inl_desc, curry_uncurry]
    exact (congrArg (toRange i ≫ ·) hl).trans (by rw [← Category.assoc, hi, Category.id_comp])
  · rw [curry_pre_app, ← unionProd.ι₂_ι_assoc, hg, push.inr_desc, curry_uncurry]

end SSet

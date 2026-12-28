/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Relative extensions of simplicial maps

To extend a map along a monomorphism it suffices to fill each new cell of its relative
skeleton. When the fillers depend on a condition at a marked vertex, the condition can
be checked in the source of the monomorphism. This gives a relative lifting criterion
for families of boundaries with prescribed fillers on a subfamily.

A lifting property of a monomorphism can be checked on the boundary inclusions of the dimensions of
its cells (`SSet.hasLiftingProperty_of_forall_cell`). A single lifting problem of a monomorphism has
a solution as soon as its restrictions to simplices have solutions relative to the boundary
(`SSet.exists_lift_of_forall_cell`). By adjunction, the same holds for pushout-products with a
monomorphism (`SSet.exists_lift_pushoutObjObj_of_forall_cell`), for example for `A ⊗ Y ⟶ B ⊗ Y`
and the simplices of `Y` (`SSet.exists_lift_whiskerRight_of_forall_stdSimplex`).

Lifting problems against a restriction map `Fun(A, C) ⟶ Fun(S, C)` are translated into extension
problems for union products by `SSet.exists_lift_pre_of_exists_extension_unionProd` for a
subcomplex, and by `SSet.exists_lift_pre_of_exists_extension_unionProd_range` for a monomorphism.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SSet

variable {A B C K : SSet.{u}}

open relativeCellComplexOfMono

/-- A monomorphism of simplicial sets has the left lifting property with respect to `p` when the
boundary inclusions of the dimensions of its cells do. -/
lemma hasLiftingProperty_of_forall_cell {E Z : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ Z)
    (h : ∀ d, Cell i d → HasLiftingProperty ∂Δ[d].ι p) : HasLiftingProperty i p := by
  let I : MorphismProperty SSet.{u} :=
    .ofHoms fun d : {d // Nonempty (Cell i d)} ↦ (∂Δ[d.val] : SSet.Subcomplex _).ι
  have hI (s : (relativeCellComplexOfMono i).Cells) : I (∂Δ[s.j] : SSet.Subcomplex _).ι :=
    MorphismProperty.ofHoms.mk (⟨s.j, ⟨s.k⟩⟩ : {d // Nonempty (Cell i d)})
  refine I.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ i
    ⟨(relativeCellComplexOfMono i).transfiniteCompositionOfShape' hI⟩ p ?_
  rintro _ _ _ ⟨d, ⟨c⟩⟩
  exact h d c

/-- A lifting problem of a monomorphism `i : A ⟶ B` against `p` has a solution if, in every
dimension `d` of a cell of `i`, the restrictions of the bottom map `b` to `d`-simplices of `B` lift
through `p` relative to the boundary. -/
lemma exists_lift_of_forall_cell {E Z : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ Z) (a : A ⟶ E)
    (b : B ⟶ Z) (w : a ≫ p = i ≫ b)
    (h : ∀ d, Cell i d → ∀ (g : Δ[d] ⟶ B) (f : (∂Δ[d] : SSet) ⟶ E),
      f ≫ p = ∂Δ[d].ι ≫ g ≫ b → ∃ l : Δ[d] ⟶ E, ∂Δ[d].ι ≫ l = f ∧ l ≫ p = g ≫ b) :
    ∃ l : B ⟶ E, i ≫ l = a ∧ l ≫ p = b := by
  -- Lift `i` against the base change of `p` along `b`.
  have : HasLiftingProperty i (pullback.snd p b) :=
    hasLiftingProperty_of_forall_cell _ _ fun d c ↦ ⟨fun {f g} sq ↦ by
      obtain ⟨l, h₁, h₂⟩ := h d c g (f ≫ pullback.fst _ _)
        (by rw [Category.assoc, pullback.condition, sq.w_assoc])
      exact ⟨⟨⟨pullback.lift l g h₂, by apply pullback.hom_ext <;> simp [h₁, sq.w],
        pullback.lift_snd _ _ _⟩⟩⟩⟩
  have sq : CommSq (pullback.lift a i w) i (pullback.snd p b) (𝟙 B) := ⟨by simp⟩
  exact ⟨sq.lift ≫ pullback.fst _ _, by rw [sq.fac_left_assoc, pullback.lift_fst],
    by rw [Category.assoc, pullback.condition, sq.fac_right_assoc, Category.id_comp]⟩

/-- Let `P` be the pushout-product of `i : A ⟶ B` and a monomorphism `j : K ⟶ L`. A lifting problem
of `P.ι` with bottom map `b : B ⊗ L ⟶ Z` has a solution if, in every dimension `d` of a cell of `j`,
the lifting problems of the pushout-product `P' d` of `i` and `∂Δ[d] ⟶ Δ[d]` whose bottom map is a
restriction of `b` have solutions. -/
lemma exists_lift_pushoutObjObj_of_forall_cell {E L Z : SSet.{u}} {i : A ⟶ B} {j : K ⟶ L} [Mono j]
    (P : (curriedTensor SSet.{u}).PushoutObjObj i j)
    (P' : ∀ d, (curriedTensor SSet.{u}).PushoutObjObj i (∂Δ[d] : SSet.Subcomplex _).ι)
    (q : E ⟶ Z) (a : P.pt ⟶ E) (b : B ⊗ L ⟶ Z) (w : a ≫ q = P.ι ≫ b)
    (h : ∀ d, Cell j d → ∀ (y : Δ[d] ⟶ L) (e : (P' d).pt ⟶ E), e ≫ q = (P' d).ι ≫ B ◁ y ≫ b →
      ∃ l : B ⊗ Δ[d] ⟶ E, (P' d).ι ≫ l = e ∧ l ≫ q = B ◁ y ≫ b) :
    ∃ l : B ⊗ L ⟶ E, P.ι ≫ l = a ∧ l ≫ q = b := by
  let adj := internalHomAdjunction₂ (C := SSet.{u})
  let R : internalHom.PullbackObjObj i q := .ofHasPullback _ _ _
  let α : Arrow.mk P.ι ⟶ Arrow.mk q := Arrow.homMk a b w
  let β := adj.arrowHomEquiv P R α
  -- By adjunction, it suffices to solve the lifting problem `β` of `j` against `R.π`.
  suffices H : ∃ l, j ≫ l = β.left ∧ l ≫ R.π = β.right by
    obtain ⟨l, h₁, h₂⟩ := H
    let s := (adj.liftStructEquiv P R α).symm ⟨l, h₁, h₂⟩
    exact ⟨s.l, s.fac_left, s.fac_right⟩
  refine exists_lift_of_forall_cell j R.π β.left β.right (Arrow.w β) fun d c y f hf ↦ ?_
  let β' : Arrow.mk (∂Δ[d] : SSet.Subcomplex _).ι ⟶ Arrow.mk R.π := Arrow.homMk f (y ≫ β.right) hf
  obtain ⟨α', hα'⟩ := (adj.arrowHomEquiv (P' d) R).surjective β'
  have hr : α'.right = B ◁ y ≫ b := by
    apply adj.homEquiv.injective
    rw [← adj.arrowHomEquiv_apply_right_snd (P' d) R α', hα']
    simp [β', β, α, ← adj.homEquiv_naturality_two]
  obtain ⟨l, h₁, h₂⟩ := h d c y α'.left (by rw [← hr]; exact Arrow.w α')
  let s := adj.liftStructEquiv (P' d) R α' ⟨l, h₁, h₂.trans hr.symm⟩
  exact ⟨s.l, s.fac_left.trans (by simp [hα', β']), s.fac_right.trans (by simp [hα', β'])⟩

/-- Lifting problems of `A ⊗ Y ⟶ B ⊗ Y` can be solved cell by cell in `Y`: it suffices to solve
those of the pushout-products `P d` of `i : A ⟶ B` with `∂Δ[d] ⟶ Δ[d]`, for the dimensions `d` of
the nondegenerate simplices of `Y`. -/
lemma exists_lift_whiskerRight_of_forall_stdSimplex {E Y Z : SSet.{u}} {i : A ⟶ B}
    (P : ∀ d, (curriedTensor SSet.{u}).PushoutObjObj i (∂Δ[d] : SSet.Subcomplex _).ι)
    (q : E ⟶ Z) (a : A ⊗ Y ⟶ E) (b : B ⊗ Y ⟶ Z) (w : a ≫ q = i ▷ Y ≫ b)
    (h : ∀ d, (Y.nonDegenerate d).Nonempty → ∀ (y : Δ[d] ⟶ Y) (e : (P d).pt ⟶ E),
      e ≫ q = (P d).ι ≫ B ◁ y ≫ b → ∃ l : B ⊗ Δ[d] ⟶ E, (P d).ι ≫ l = e ∧ l ≫ q = B ◁ y ≫ b) :
    ∃ l : B ⊗ Y ⟶ E, i ▷ Y ≫ l = a ∧ l ≫ q = b :=
  -- The map `i ▷ Y` is the pushout-product of `i` with `∅ ⟶ Y`.
  exists_lift_pushoutObjObj_of_forall_cell
    (.ofIsInitialRight (curriedTensor _) i (initial.to Y) initialIsInitial) P q a b w
    fun d c ↦ h d ⟨_, c.nonDegenerate⟩

/-- An extension over a relative skeleton extends to the next stage as soon as the
attaching map of each new cell extends across its simplex. -/
lemma exists_extension_skeleton_succ (i : A ⟶ B) (d : ℕ)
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

/-- Compatible extensions over successive relative skeleta give an extension over a mono. -/
lemma exists_extension_of_skeleton_succ (i : A ⟶ B) [Mono i] (f : A ⟶ C)
    (h : ∀ (d : ℕ) (g : (skeletonOfMono i d : SSet) ⟶ C),
      stageInclusion i d ≫ g = f →
        ∃ g' : (skeletonOfMono i (d + 1) : SSet) ⟶ C, r i d ≫ g' = g) :
    ∃ g : B ⟶ C, i ≫ g = f := by
  let T := relativeCellComplexOfMono i
  let S (d : ℕ) := { g : (skeletonOfMono i d : SSet) ⟶ C // stageInclusion i d ≫ g = f }
  let e : (skeletonOfMono i 0 : SSet) ≅ A := T.isoBot
  have hj : stageInclusion i 0 = e.inv := by
    apply (cancel_mono (skeletonOfMono i 0).ι).1
    exact (stageInclusion_ι i 0).trans T.fac.symm
  let base : S 0 := ⟨e.hom ≫ f, by rw [hj, Iso.inv_hom_id_assoc]⟩
  have step (d : ℕ) (g : S d) : ∃ g' : S (d + 1), r i d ≫ g'.val = g.val := by
    obtain ⟨g', hg'⟩ := h d _ g.property
    exact ⟨⟨g', by rw [← stageInclusion_comp_r, Category.assoc, hg', g.property]⟩, hg'⟩
  let s (d : ℕ) : S d := Nat.rec (motive := S) base (fun n g ↦ (step n g).choose) d
  let cocone : Cocone T.F := ⟨C, NatTrans.ofSequence (fun n ↦ (s n).val) fun n ↦ by
    exact (step n (s n)).choose_spec.trans (Category.comp_id _).symm⟩
  refine ⟨T.isColimit.desc cocone, ?_⟩
  have hc : (skeletonOfMono i 0).ι ≫ T.isColimit.desc cocone = (s 0).val :=
    T.isColimit.fac cocone 0
  have h0 := (s 0).property
  rw [← hc, ← Category.assoc, stageInclusion_ι] at h0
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
    -- The inverse vertex equivalence sends k to the constant order map on [0].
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
  apply exists_extension_of_skeleton_succ i f
  intro d g hg
  refine exists_extension_skeleton_succ i d g fun c ↦ ?_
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
      have hi := stageInclusion_ι i (n + 1)
      apply (mono_iff_injective ((skeletonOfMono i (n + 1)).ι.app _)).1 (by infer_instance)
      exact (c.vertex_eq _).trans ((congr($(hi).app _ x)).trans hx).symm
    rw [← hg, NatTrans.comp_app, ConcreteCategory.comp_apply, ← he] at hfx
    exact hfx

open Subcomplex

/-- Fill a family of boundaries relative to a prescribed subfamily. A simplex outside
the union projects onto the whole simplex, so the hypothesis only concerns surjective
simplices. -/
lemma exists_extension_unionProd_boundary {n : ℕ} (S : K.Subcomplex)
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

/-- A lifting problem of a subcomplex inclusion `T ⟶ B` against the restriction
`Fun(A, C) ⟶ Fun(S, C)` to a subcomplex `S` of `A` has a solution as soon as the adjoint map
`S × B ∪ A × T ⟶ C` extends to `A × B`. -/
lemma exists_lift_pre_of_exists_extension_unionProd (S : A.Subcomplex) (T : B.Subcomplex)
    (t : (T : SSet) ⟶ (ihom A).obj C) (b : B ⟶ (ihom (S : SSet)).obj C)
    (w : t ≫ (pre S.ι).app C = T.ι ≫ b)
    (h : ∀ f : (unionProd S T : SSet) ⟶ C, unionProd.ι₁ S T ≫ f = uncurry t →
      unionProd.ι₂ S T ≫ f = uncurry b → ∃ g : A ⊗ B ⟶ C, (unionProd S T).ι ≫ g = f) :
    ∃ l : B ⟶ (ihom A).obj C, T.ι ≫ l = t ∧ l ≫ (pre S.ι).app C = b := by
  let P : internalHom.PullbackObjObj S.ι (terminal.from C) :=
    .ofIsTerminal _ _ _ terminalIsTerminal
  let Q := unionProd.pushoutObjObj S T
  let E := internalHomAdjunction₂.arrowHomEquiv Q P
  -- The map `P.π` is the restriction `(pre S.ι).app C`, by definition of `ofIsTerminal`.
  let β : Arrow.mk T.ι ⟶ Arrow.mk P.π := Arrow.homMk t b w
  obtain ⟨g, hg⟩ := h (E.symm β).left
    (internalHomAdjunction₂.inl_arrowHomEquiv_symm_apply_left Q P β)
    ((internalHomAdjunction₂.inr_arrowHomEquiv_symm_apply_left Q P β).trans
      (congrArg uncurry (Category.comp_id b)))
  obtain ⟨l, h₁, h₂⟩ := internalHomAdjunction₂.liftStructEquiv Q P _ ⟨g, hg, terminal.hom_ext _ _⟩
  rw [E.apply_symm_apply] at h₁ h₂
  exact ⟨l, h₁, h₂⟩

/-- A lifting problem of a subcomplex inclusion `T ⟶ B` against the restriction
`Fun(A, C) ⟶ Fun(A', C)` along a monomorphism `i : A' ⟶ A` has a solution as soon as the adjoint
map `i(A') × B ∪ A × T ⟶ C` extends to `A × B`. This is
`SSet.exists_lift_pre_of_exists_extension_unionProd` for the image of `i`. -/
lemma exists_lift_pre_of_exists_extension_unionProd_range {A' : SSet.{u}} (i : A' ⟶ A) [Mono i]
    (T : B.Subcomplex) (t : (T : SSet) ⟶ (ihom A).obj C) (b : B ⟶ (ihom A').obj C)
    (w : t ≫ (pre i).app C = T.ι ≫ b)
    (h : ∀ f : (unionProd (range i) T : SSet) ⟶ C, unionProd.ι₁ (range i) T ≫ f = uncurry t →
      toRange i ▷ B ≫ unionProd.ι₂ (range i) T ≫ f = uncurry b →
        ∃ g : A ⊗ B ⟶ C, (unionProd (range i) T).ι ≫ g = f) :
    ∃ l : B ⟶ (ihom A).obj C, T.ι ≫ l = t ∧ l ≫ (pre i).app C = b := by
  have hpre : (pre i).app C = (pre (range i).ι).app C ≫ (pre (toRange i)).app C := by
    rw [← NatTrans.comp_app, ← pre_map, toRange_ι]
  -- Restriction along the isomorphism `toRange i` from `A'` to the image of `i` is invertible.
  have h₁₂ : (pre (toRange i)).app C ≫ (pre (inv (toRange i))).app C = 𝟙 _ := by
    simp [← NatTrans.comp_app, ← pre_map]
  have h₂₁ : (pre (inv (toRange i))).app C ≫ (pre (toRange i)).app C = 𝟙 _ := by
    simp [← NatTrans.comp_app, ← pre_map]
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_of_exists_extension_unionProd (range i) T t
    (b ≫ (pre (inv (toRange i))).app C)
    (by rw [← reassoc_of% w, hpre, Category.assoc, h₁₂, Category.comp_id])
    fun f hf₁ hf₂ ↦ h f hf₁ (by
      rw [hf₂, ← uncurry_pre_app, Category.assoc, h₂₁, Category.comp_id])
  exact ⟨l, h₁, by rw [hpre, reassoc_of% h₂, h₂₁, Category.comp_id]⟩

/-- Relative lifting for families of boundaries with the marked vertex property. -/
lemma exists_lift_pre_boundary_of_subcomplex {n : ℕ} (S : K.Subcomplex)
    (t : (S : SSet) ⟶ (ihom Δ[n + 1]).obj C)
    (b : K ⟶ (ihom (∂Δ[n + 1] : SSet.{u})).obj C)
    (w : t ≫ (pre ∂Δ[n + 1].ι).app C = S.ι ≫ b)
    (v : ∀ d : ℕ, Fin (d + 1)) (P : C _⦋0⦌ → Prop)
    (hp : ∀ d (σ₀ : (∂Δ[d + 1] : SSet) ⟶ C),
      P (σ₀.app _ (boundary.vertex d (v (d + 1)))) →
        ∃ σ : Δ[d + 1] ⟶ C, σ₀ = ∂Δ[d + 1].ι ≫ σ)
    (h : ∀ d (s : (Δ[n + 1] : SSet.{u}) _⦋d⦌), Function.Surjective s → ∀ k : K _⦋0⦌,
      P ((ihomObj₀Equiv _ C (b.app _ k)).app _ (boundary.vertex n (s (v d))))) :
    ∃ l : K ⟶ (ihom Δ[n + 1]).obj C, S.ι ≫ l = t ∧ l ≫ (pre ∂Δ[n + 1].ι).app C = b := by
  refine exists_lift_pre_of_exists_extension_unionProd _ S t b w fun f _ hf ↦
    exists_extension_unionProd_boundary S f v P hp fun d s hs k ↦ ?_
  rw [hf, ← ihomObj₀Equiv_app_vertex]
  exact h d s hs k

end SSet

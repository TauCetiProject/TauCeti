/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Pointwise terminal and initial diagrams

A diagram whose values are terminal is terminal in the functor simplicial set. Dually
pointwise initial diagrams are initial. This gives zero objects in functor quasicategories
with pointed target. The same pointwise tests are sufficient in any fibre of restriction,
where we fix the diagram along a map of indexing shapes. For constant diagrams the tests
are also necessary when the indexing shape is nonempty. No inner horn filling assumptions
are needed.

The key is a relative extension argument. Outside the product of a simplex boundary with
the indexing shape, each simplex projects onto the whole simplex. Its last vertex therefore
lies over the last vertex of the simplex, where the given diagram takes terminal values.
Each relative cell admits a filler by the terminal vertex criterion.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SSet

variable {A B C K : SSet.{u}}

open relativeCellComplexOfMono

/-- An extension over a relative skeleton extends to the next stage as soon as the
attaching map of each new cell extends across its simplex. -/
private lemma extends_skeleton_succ (i : A ⟶ B) (d : ℕ)
    (g : (skeletonOfMono i d : SSet) ⟶ C)
    (h : ∀ c : Cell i d, ∃ σ : Δ[d] ⟶ C,
      c.ιSigmaBoundary ≫ t i d ≫ g = ∂Δ[d].ι ≫ σ) :
    ∃ g' : (skeletonOfMono i (d + 1) : SSet) ⟶ C, r i d ≫ g' = g := by
  choose σ hσ using h
  have he : t i d ≫ g = l i d ≫ Sigma.desc σ := by
    refine Sigma.hom_ext _ _ fun c ↦ ?_
    change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
    rw [Cell.ι_l_assoc, hσ, Sigma.ι_comp_desc]
  exact ⟨_, (isPushout i d).inl_desc g (Sigma.desc σ) he⟩

/-- The factorization through a relative skeleton. -/
private abbrev stageInclusion (i : A ⟶ B) (d : ℕ) : A ⟶ (skeletonOfMono i d : SSet) :=
  Subcomplex.lift i le_sup_left

/-- Compatible extensions over successive relative skeleta give an extension over a mono. -/
private lemma extends_of_extends_skeleton_succ (i : A ⟶ B) [Mono i] (f : A ⟶ C)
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
    rw [show v 0 = 0 from Fin.eq_zero _, SimplexCategory.const_eq_id, op_id,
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
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc,
        c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        hi, hx, NatTrans.comp_app, ConcreteCategory.comp_apply,
        Cell.map, yonedaEquiv_symm_app]
      change B.map (stdSimplex.objEquiv a.val).op c.simplex = _
      rw [show a.val = _ from boundary.vertex_val _ _]
      rfl
    rw [← hg, NatTrans.comp_app, ConcreteCategory.comp_apply, ← he] at hfx
    exact hfx

open Subcomplex

/-- Fill a family of boundaries relative to a prescribed subfamily. A simplex outside
the union projects onto the whole simplex, so the hypothesis only concerns surjective
simplices. -/
private lemma extends_unionProd_boundary {n : ℕ} (S : K.Subcomplex)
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
  apply Prod.ext
  · change (boundary.vertex n (y.1 (v d))).val = _
    rw [boundary.vertex_val]
    rfl
  · rfl

/-- Relative lifting for families of boundaries with the marked vertex property. -/
private lemma exists_lift_pre_boundary {n : ℕ} (i : A ⟶ K) [Mono i]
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
    rw [show unionProd.ι₂ _ _ ≫ f = uncurry b from push.inr_desc _ _ _]
    have hk := h d s hs k
    rw [ihomObj₀Equiv_app] at hk
    change P ((uncurry b).app _ (boundary.vertex n (s (v d)),
      (const k : (∂Δ[n + 1] : SSet) ⟶ K).app _ (boundary.vertex n (s (v d))))) at hk
    simpa using hk)
  refine ⟨curry g, ?_, ?_⟩
  · have hl : S.ι ≫ curry g = e ≫ t := by
      rw [← curry_natural_left, ← unionProd.ι₁_ι_assoc, hg, push.inl_desc, curry_uncurry]
    exact (congrArg (toRange i ≫ ·) hl).trans (by rw [← Category.assoc, hi, Category.id_comp])
  · rw [curry_pre_app, ← unionProd.ι₂_ι_assoc, hg, push.inr_desc, curry_uncurry]

section

variable {n : ℕ} (i : A ⟶ K) [Mono i] (t : A ⟶ (ihom Δ[n + 1]).obj C)
  (b : K ⟶ (ihom (∂Δ[n + 1] : SSet.{u})).obj C)
  (w : t ≫ (pre ∂Δ[n + 1].ι).app C = i ≫ b)

include w in
/-- A family of boundaries ending in terminal vertices can be filled compatibly
with any fillers already chosen on a subfamily. -/
theorem exists_lift_pre_boundary_of_isTerminalVertex
    (hb : ∀ k : K _⦋0⦌, C.IsTerminalVertex
      ((ihomObj₀Equiv _ C (b.app _ k)).app _ (boundary.vertex n (Fin.last (n + 1))))) :
    ∃ l : K ⟶ (ihom Δ[n + 1]).obj C, i ≫ l = t ∧ l ≫ (pre ∂Δ[n + 1].ι).app C = b := by
  refine exists_lift_pre_boundary i t b w Fin.last C.IsTerminalVertex ?_ ?_
  · intro d σ₀ hσ₀
    apply (isTerminalVertex_iff _).1 hσ₀ σ₀
    rw [yonedaEquiv_comp, ← NatTrans.naturality_apply, boundary.map_const_yonedaEquiv_ι]
    simp
  · intro d s hs k
    obtain ⟨j, hj⟩ := hs (Fin.last (n + 1))
    have hlast : s (Fin.last d) = Fin.last (n + 1) :=
      Fin.last_le_iff.mp (hj ▸ s.down.toOrderHom.monotone (Fin.le_last j))
    rw [hlast]
    exact hb k

include w in
/-- A family of boundaries starting in initial vertices can be filled compatibly
with any fillers already chosen on a subfamily. -/
theorem exists_lift_pre_boundary_of_isInitialVertex
    (hb : ∀ k : K _⦋0⦌, C.IsInitialVertex
      ((ihomObj₀Equiv _ C (b.app _ k)).app _ (boundary.vertex n 0))) :
    ∃ l : K ⟶ (ihom Δ[n + 1]).obj C, i ≫ l = t ∧ l ≫ (pre ∂Δ[n + 1].ι).app C = b := by
  refine exists_lift_pre_boundary i t b w (fun _ ↦ 0) C.IsInitialVertex ?_ ?_
  · exact fun _ σ₀ hσ₀ ↦ (isInitialVertex_iff _).1 hσ₀ σ₀ rfl
  · intro d s hs k
    obtain ⟨j, hj⟩ := hs 0
    have hzero : s 0 = 0 :=
      le_antisymm (hj ▸ s.down.toOrderHom.monotone (Fin.zero_le j)) (Fin.zero_le _)
    rw [hzero]
    exact hb k

end

variable {F : ((ihom K).obj C) _⦋0⦌}

/-- A pointwise terminal diagram is terminal in the functor simplicial set. -/
theorem isTerminalVertex_of_forall_evalAt
    (h : ∀ k : K _⦋0⦌, C.IsTerminalVertex ((evalAt k C).app _ F)) :
    ((ihom K).obj C).IsTerminalVertex F := by
  rw [isTerminalVertex_iff]
  intro n σ₀ hσ₀
  rw [yonedaEquiv_comp, ← NatTrans.naturality_apply, boundary.map_const_yonedaEquiv_ι] at hσ₀
  have hlast : σ₀.app _ (boundary.vertex n (Fin.last (n + 1))) = F := by simpa using hσ₀
  let b := ihomSwapEquiv _ _ _ σ₀
  obtain ⟨l, -, hl⟩ := exists_lift_pre_boundary_of_isTerminalVertex
    (initial.to K) (initial.to _) b (initial.hom_ext _ _) fun k ↦ by
      rw [ihomObj₀Equiv_ihomSwapEquiv_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hlast]
      exact h k
  refine ⟨ihomSwapEquiv _ _ _ l, ?_⟩
  rw [← ihomSwapEquiv_comp_pre_app, hl, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

/-- A pointwise initial diagram is initial in the functor simplicial set. -/
theorem isInitialVertex_of_forall_evalAt
    (h : ∀ k : K _⦋0⦌, C.IsInitialVertex ((evalAt k C).app _ F)) :
    ((ihom K).obj C).IsInitialVertex F := by
  rw [isInitialVertex_iff]
  intro n σ₀ hσ₀
  let b := ihomSwapEquiv _ _ _ σ₀
  obtain ⟨l, -, hl⟩ := exists_lift_pre_boundary_of_isInitialVertex
    (initial.to K) (initial.to _) b (initial.hom_ext _ _) fun k ↦ by
      rw [ihomObj₀Equiv_ihomSwapEquiv_app, NatTrans.comp_app, ConcreteCategory.comp_apply, hσ₀]
      exact h k
  refine ⟨ihomSwapEquiv _ _ _ l, ?_⟩
  rw [← ihomSwapEquiv_comp_pre_app, hl, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

/-- A pointwise zero diagram is a zero object in the functor simplicial set. -/
theorem isZeroVertex_of_forall_evalAt
    (h : ∀ k : K _⦋0⦌, C.IsZeroVertex ((evalAt k C).app _ F)) :
    ((ihom K).obj C).IsZeroVertex F :=
  (isZeroVertex_iff F).2 ⟨isInitialVertex_of_forall_evalAt fun k ↦ (h k).isInitialVertex,
    isTerminalVertex_of_forall_evalAt fun k ↦ (h k).isTerminalVertex⟩

section Fiber

variable {i : A ⟶ K} {G : ((ihom A).obj C) _⦋0⦌}

/-- The restriction on the image of the indexing map is already determined by
the restriction along that map, since the map onto its image is epic. -/
private lemma pre_range_const_square {n : ℕ} (D : (fiber ((pre i).app C) G : SSet) _⦋0⦌)
    (σ₀ : (∂Δ[n + 1] : SSet) ⟶ (fiber ((pre i).app C) G : SSet)) :
    ((Subcomplex.range i).ι ≫ ihomSwapEquiv _ Δ[n + 1] _ (const D.val)) ≫
      (pre ∂Δ[n + 1].ι).app C =
    (Subcomplex.range i).ι ≫ ihomSwapEquiv _ _ _ (σ₀ ≫ (fiber _ G).ι) := by
  rw [← cancel_epi (toRange i), Category.assoc, toRange_ι_assoc, toRange_ι_assoc,
    ← ihomSwapEquiv_comp, ← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app]
  simp

/-- A filler in the family of diagrams restricting to a fixed diagram gives a filler
in the fibre of restriction. -/
private lemma extends_fiber_pre {n : ℕ} (D : (fiber ((pre i).app C) G : SSet) _⦋0⦌)
    (σ₀ : (∂Δ[n + 1] : SSet) ⟶ (fiber ((pre i).app C) G : SSet))
    (h : ∃ l : K ⟶ (ihom Δ[n + 1]).obj C,
      (Subcomplex.range i).ι ≫ l = (Subcomplex.range i).ι ≫ ihomSwapEquiv _ _ _ (const D.val) ∧
        l ≫ (pre ∂Δ[n + 1].ι).app C = ihomSwapEquiv _ _ _ (σ₀ ≫ (fiber _ G).ι)) :
    ∃ σ : Δ[n + 1] ⟶ (fiber ((pre i).app C) G : SSet), σ₀ = ∂Δ[n + 1].ι ≫ σ := by
  obtain ⟨l, hi, hl⟩ := h
  have hi' := congrArg (toRange i ≫ ·) hi
  rw [toRange_ι_assoc, toRange_ι_assoc] at hi'
  have he : ihomSwapEquiv _ _ _ l ≫ (pre i).app C = const G := by
    rw [← ihomSwapEquiv_comp, hi', ihomSwapEquiv_comp, ← ihomSwapEquiv_symm,
      Equiv.symm_apply_apply, const_comp, fiber.app_coe_obj₀]
  refine ⟨fiber.lift _ _ _ he, ?_⟩
  rw [← cancel_mono (fiber _ G).ι, Category.assoc, fiber.lift_ι,
    ← ihomSwapEquiv_comp_pre_app, hl, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

variable {D : (fiber ((pre i).app C) G : SSet) _⦋0⦌}

/-- A pointwise terminal diagram remains terminal among diagrams with a prescribed
restriction along an arbitrary map. -/
theorem isTerminalVertex_fiber_pre_of_forall_evalAt
    (h : ∀ k : K _⦋0⦌, C.IsTerminalVertex ((evalAt k C).app _ D.val)) :
    (fiber ((pre i).app C) G : SSet).IsTerminalVertex D := by
  rw [isTerminalVertex_iff]
  intro n σ₀ hσ₀
  rw [yonedaEquiv_comp, ← NatTrans.naturality_apply, boundary.map_const_yonedaEquiv_ι] at hσ₀
  have hlast : σ₀.app _ (boundary.vertex n (Fin.last (n + 1))) = D := by simpa using hσ₀
  apply extends_fiber_pre D
  refine exists_lift_pre_boundary_of_isTerminalVertex _ _ _ (pre_range_const_square D σ₀)
    fun k ↦ ?_
  rw [ihomObj₀Equiv_ihomSwapEquiv_app, Category.assoc, NatTrans.comp_app,
    ConcreteCategory.comp_apply, hlast]
  exact h k

/-- A pointwise initial diagram remains initial among diagrams with a prescribed
restriction along an arbitrary map. -/
theorem isInitialVertex_fiber_pre_of_forall_evalAt
    (h : ∀ k : K _⦋0⦌, C.IsInitialVertex ((evalAt k C).app _ D.val)) :
    (fiber ((pre i).app C) G : SSet).IsInitialVertex D := by
  rw [isInitialVertex_iff]
  intro n σ₀ hσ₀
  apply extends_fiber_pre D
  refine exists_lift_pre_boundary_of_isInitialVertex _ _ _ (pre_range_const_square D σ₀)
    fun k ↦ ?_
  rw [ihomObj₀Equiv_ihomSwapEquiv_app, Category.assoc, NatTrans.comp_app,
    ConcreteCategory.comp_apply, hσ₀]
  exact h k

/-- A pointwise zero diagram remains a zero object among diagrams with a prescribed
restriction along an arbitrary map. -/
theorem isZeroVertex_fiber_pre_of_forall_evalAt
    (h : ∀ k : K _⦋0⦌, C.IsZeroVertex ((evalAt k C).app _ D.val)) :
    (fiber ((pre i).app C) G : SSet).IsZeroVertex D :=
  (isZeroVertex_iff D).2 ⟨isInitialVertex_fiber_pre_of_forall_evalAt fun k ↦ (h k).isInitialVertex,
    isTerminalVertex_fiber_pre_of_forall_evalAt fun k ↦ (h k).isTerminalVertex⟩

end Fiber

/-- For a nonempty indexing shape a constant diagram is terminal exactly when its
value is terminal. A diagram of empty shape is always terminal. -/
theorem isTerminalVertex_constMaps_iff (K : SSet.{u}) (x : C _⦋0⦌) :
    ((ihom K).obj C).IsTerminalVertex ((constMaps K C).app _ x) ↔
      (K.Nonempty → C.IsTerminalVertex x) := by
  constructor
  · rintro h ⟨k⟩
    rw [isTerminalVertex_iff] at h ⊢
    intro n σ₀ hσ₀
    obtain ⟨σ, hσ⟩ := h (σ₀ ≫ constMaps K C) (by
      rw [← Category.assoc, yonedaEquiv_comp, ← NatTrans.naturality_apply, hσ₀])
    refine ⟨σ ≫ evalAt k C, ?_⟩
    rw [← Category.assoc, ← hσ, Category.assoc, constMaps_evalAt, Category.comp_id]
  · intro h
    refine isTerminalVertex_of_forall_evalAt fun k ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, constMaps_evalAt]
    exact h ⟨k⟩

/-- For a nonempty indexing shape a constant diagram is initial exactly when its
value is initial. A diagram of empty shape is always initial. -/
theorem isInitialVertex_constMaps_iff (K : SSet.{u}) (x : C _⦋0⦌) :
    ((ihom K).obj C).IsInitialVertex ((constMaps K C).app _ x) ↔
      (K.Nonempty → C.IsInitialVertex x) := by
  constructor
  · rintro h ⟨k⟩
    rw [isInitialVertex_iff] at h ⊢
    intro n σ₀ hσ₀
    obtain ⟨σ, hσ⟩ := h (σ₀ ≫ constMaps K C) (by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hσ₀])
    refine ⟨σ ≫ evalAt k C, ?_⟩
    rw [← Category.assoc, ← hσ, Category.assoc, constMaps_evalAt, Category.comp_id]
  · intro h
    refine isInitialVertex_of_forall_evalAt fun k ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, constMaps_evalAt]
    exact h ⟨k⟩

/-- A constant diagram is a zero object exactly when its value is a zero object
or the indexing shape is empty. -/
theorem isZeroVertex_constMaps_iff (K : SSet.{u}) (x : C _⦋0⦌) :
    ((ihom K).obj C).IsZeroVertex ((constMaps K C).app _ x) ↔
      (K.Nonempty → C.IsZeroVertex x) := by
  simp only [isZeroVertex_iff, isInitialVertex_constMaps_iff,
    isTerminalVertex_constMaps_iff, forall_and]

/-- Functor simplicial sets with pointed target are pointed, with zero object
the constant diagram at a zero object of the target. -/
theorem HasZeroVertex.ihom (h : C.HasZeroVertex) (K : SSet.{u}) :
    ((ihom K).obj C).HasZeroVertex := by
  obtain ⟨x, hx⟩ := hasZeroVertex_iff.mp h
  exact hasZeroVertex_iff.mpr ⟨_, (isZeroVertex_constMaps_iff K x).2 fun _ ↦ hx⟩

end SSet

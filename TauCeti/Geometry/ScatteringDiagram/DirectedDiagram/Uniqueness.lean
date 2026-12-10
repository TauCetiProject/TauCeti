/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.CentralDifference
import TauCeti.Geometry.ScatteringDiagram.Path.Escape

/-!
# Uniqueness of outgoing completions

Two consistent extensions of the same walls by outgoing walls have equal products.
At each successive cutoff, equality in the preceding cutoff makes the difference of
the new products a signed sum of logarithmic label differences. The common walls
cancel in this sum. For each degree the remaining walls are outgoing in the same
direction, so consistency and the escape argument force the sum to vanish.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Uniqueness.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors.
See Travis Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183](https://arxiv.org/abs/1503.06183), Theorem 2.6.
-/

public section

open Set TauCeti.WallComplement TauCeti.CompletedGroup TauCeti.BCHGroup
open scoped symmDiff

namespace TauCeti

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

private abbrev rationalGrading (ℒ : Γ → Submodule R L) : Γ → Submodule ℚ L :=
  fun n => (ℒ n).restrictScalars ℚ

namespace DirectedDiagram

section FiniteFamily

variable {ι : Type*} [Finite ι] (F : ι → DirectedWall (d := d) h H)

private noncomputable def subsetLabel (s : Set ι) (k : ℕ) (j : ι) :
    BCHGroup (d.truncatedLie (rationalGrading ℒ) k) :=
  projection k (s.mulIndicator (fun j => (F j).label) j)

omit [Finite ι] in
private theorem subsetLabel_of_mem {s : Set ι} {j : ι} (hj : j ∈ s) (k : ℕ) :
    subsetLabel F s k j = projection k (F j).label :=
  congrArg (projection k) (mulIndicator_of_mem hj _)

omit [Finite ι] in
private theorem subsetLabel_of_notMem {s : Set ι} {j : ι} (hj : j ∉ s) (k : ℕ) :
    subsetLabel F s k j = 1 :=
  (congrArg (projection k) (mulIndicator_of_notMem hj _)).trans (map_one (projection k))

omit [Finite ι] in
private theorem lie_log_subsetLabel (s : Set ι) (k : ℕ) (j j' : ι)
    (he : affineSpan ℝ (F j).support = affineSpan ℝ (F j').support) :
    ⁅log (subsetLabel F s k j), log (subsetLabel F s k j')⁆ = 0 := by
  by_cases hj : j ∈ s
  · by_cases hj' : j' ∈ s
    · rw [subsetLabel_of_mem F hj, subsetLabel_of_mem F hj']
      exact (F j).lie_log_projection_eq_zero_of_direction_eq (F j')
        (congrArg AffineSubspace.direction he) k
    · simp only [subsetLabel_of_notMem F hj', log_one, lie_zero]
  · simp only [subsetLabel_of_notMem F hj, log_one, zero_lie]

omit [Finite ι] in
private theorem commute_subsetLabel (s : Set ι) (k : ℕ) (j j' : ι)
    (he : affineSpan ℝ (F j).support = affineSpan ℝ (F j').support) :
    Commute (subsetLabel F s k j) (subsetLabel F s k j') :=
  commute_of_lie_log_eq_zero (lie_log_subsetLabel F s k j j' he)

private noncomputable def subsetProduct (s : Set ι) (k : ℕ)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    BCHGroup (d.truncatedLie (rationalGrading ℒ) k) :=
  p.wallPathProduct (h.realCharacter ∘ DirectedWall.normal ∘ F)
    (subsetLabel F s k) (commute_subsetLabel F s k)

private theorem truncationMap_subsetProduct (s : Set ι) {k l : ℕ} (hkl : k ≤ l)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    BCHGroup.map (d.truncationMap (rationalGrading ℒ) hkl) (subsetProduct F s l p) =
      subsetProduct F s k p := by
  unfold subsetProduct
  rw [Quiver.Path.map_wallPathProduct]
  apply Quiver.Path.wallPathProduct_congr _ rfl
  funext j
  let γ := s.mulIndicator (fun j => (F j).label) j
  refine (log.injective ((log_map _ _).trans (log_truncationMap d _ hkl _).symm)).trans ?_
  exact truncationMap_projection d (rationalGrading ℒ) hkl γ

omit [Finite ι] in
private theorem mem_symmDiff_and_mem_rayDegrees_of_component_sub_ne_zero {s t : Set ι}
    {k : ℕ} {j : ι} {n : Γ}
    (hne : DirectSum.decompose (d.truncatedGrading (rationalGrading ℒ) k)
        (log (subsetLabel F s k j)) n -
      DirectSum.decompose (d.truncatedGrading (rationalGrading ℒ) k)
        (log (subsetLabel F t k j)) n ≠ 0) :
    j ∈ s ∆ t ∧ n ∈ (F j).ray.rayDegrees := by
  let 𝒜 := d.truncatedGrading (rationalGrading ℒ) k
  have hz (hn : n ∉ (F j).ray.rayDegrees) :
      (DirectSum.decompose 𝒜 (log (L := d.truncatedLie (rationalGrading ℒ) k)
        (projection k (F j).label)) n) = 0 :=
    Subtype.ext ((F j).decompose_log_projection_eq_zero_of_notMem_rayDegrees k hn)
  have hzero (u : Set ι) (hn : n ∉ (F j).ray.rayDegrees) :
      DirectSum.decompose 𝒜 (log (subsetLabel F u k j)) n = 0 := by
    by_cases hju : j ∈ u
    · rw [subsetLabel_of_mem F hju]
      exact hz hn
    · simp only [subsetLabel_of_notMem F hju, log_one, DirectSum.decompose_zero,
        DFinsupp.zero_apply]
  refine ⟨?_, ?_⟩
  · rw [Set.mem_symmDiff]
    by_cases hjs : j ∈ s <;> by_cases hjt : j ∈ t
    · exact (hne (by rw [subsetLabel_of_mem F hjs, subsetLabel_of_mem F hjt, sub_self])).elim
    · exact Or.inl ⟨hjs, hjt⟩
    · exact Or.inr ⟨hjt, hjs⟩
    · exact (hne (by rw [subsetLabel_of_notMem F hjs, subsetLabel_of_notMem F hjt, sub_self])).elim
  · by_contra hn
    exact hne (by rw [hzero s hn, hzero t hn, sub_self])

private theorem ofAdd_log_subsetProduct_div {s t : Set ι} {k : ℕ}
    (hprev : ∀ ⦃x y : WallComplement (DirectedWall.support ∘ F)⦄ (p : AdmissiblePLPath x y),
      subsetProduct F s k p = subsetProduct F t k p)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    Multiplicative.ofAdd (log (subsetProduct F s (k + 1) p / subsetProduct F t (k + 1) p)) =
      p.wallPathProduct (h.realCharacter ∘ DirectedWall.normal ∘ F)
        (fun j => Multiplicative.ofAdd
          (log (subsetLabel F s (k + 1) j) - log (subsetLabel F t (k + 1) j)))
        (fun _ _ _ => Commute.all _ _) := by
  apply p.ofAdd_log_wallPathProduct_div (h.realCharacter ∘ DirectedWall.normal ∘ F) _ _
    (lie_log_subsetLabel F s _) (lie_log_subsetLabel F t _)
    (d.truncationMap (rationalGrading ℒ) (Nat.le_succ k))
    (d.ker_truncationMap_succ_le_center (rationalGrading ℒ) k)
  intro x y e
  simp only [← Quiver.Path.wallPathProduct_toPath]
  have hs := truncationMap_subsetProduct F s (Nat.le_succ k) e.toPath
  have ht := truncationMap_subsetProduct F t (Nat.le_succ k) e.toPath
  exact hs.trans ((hprev e.toPath).trans ht.symm)

private theorem subsetProduct_succ_eq {s t : Set ι} {k : ℕ}
    (hs : WallComplement.IsConsistent (h.realCharacter ∘ DirectedWall.normal ∘ F)
      (subsetLabel F s (k + 1)) (commute_subsetLabel F s (k + 1)))
    (ht : WallComplement.IsConsistent (h.realCharacter ∘ DirectedWall.normal ∘ F)
      (subsetLabel F t (k + 1)) (commute_subsetLabel F t (k + 1)))
    (hout : ∀ j ∈ s ∆ t, (F j).Outgoing)
    (hprev : ∀ ⦃x y : WallComplement (DirectedWall.support ∘ F)⦄ (p : AdmissiblePLPath x y),
      subsetProduct F s k p = subsetProduct F t k p)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    subsetProduct F s (k + 1) p = subsetProduct F t (k + 1) p := by
  classical
  let 𝒜 := d.truncatedGrading (rationalGrading ℒ) (k + 1)
  let c j := Multiplicative.ofAdd
    (log (subsetLabel F s (k + 1) j) - log (subsetLabel F t (k + 1) j))
  have hd {u v : WallComplement (DirectedWall.support ∘ F)} (r : AdmissiblePLPath u v) :=
    ofAdd_log_subsetProduct_div F hprev r
  have hc : WallComplement.IsConsistent (W := DirectedWall.support ∘ F)
      (h.realCharacter ∘ DirectedWall.normal ∘ F) c (fun _ _ _ => Commute.all _ _) := by
    rw [WallComplement.isConsistent_iff_wallPathProduct_eq_one]
    intro x q
    have hs' : subsetProduct F s (k + 1) q = 1 := hs.wallPathProduct_eq_one q
    have ht' : subsetProduct F t (k + 1) q = 1 := ht.wallPathProduct_eq_one q
    rw [← hd, hs', ht', div_self', log_one, ofAdd_zero]
  let π (n : Γ) := ((DirectSum.component ℚ Γ (fun n => ↥(𝒜 n)) n).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap).toAddMonoidHom.toMultiplicative
  have hπ (n : Γ) (g : Multiplicative (d.truncatedLie (rationalGrading ℒ) (k + 1))) :
      (π n g).toAdd = DirectSum.decompose 𝒜 g.toAdd n := by
    simp only [π, AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
      LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component ℚ]
  have hw (n : Γ) (j : ι) (hj : π n (c j) ≠ 1) : (F j).Outgoing ∧ n ∈ (F j).ray.rayDegrees := by
    dsimp only [c] at hj
    rw [← Multiplicative.toAdd.injective.ne_iff, toAdd_one, hπ, toAdd_ofAdd,
      DirectSum.decompose_sub, DFinsupp.sub_apply] at hj
    obtain ⟨hj, hn⟩ := mem_symmDiff_and_mem_rayDegrees_of_component_sub_ne_zero F hj
    exact ⟨hout j hj, hn⟩
  have hzero := hc.wallPathProduct_eq_one_of_notMem_recessionCone_of_maps
    (fun j => (F j).isConvexPolyhedron) (fun j => (F j).finrank_direction_add_one)
    π (fun g hg => by
      apply Multiplicative.toAdd.injective
      apply (DirectSum.decompose 𝒜).injective
      apply DFinsupp.ext
      intro n
      have hn := congrArg (Multiplicative.toAdd (α := ↥(𝒜 n))) (hg n)
      simpa only [hπ, toAdd_one, DirectSum.decompose_zero, DFinsupp.zero_apply] using hn)
    (fun n => i (ρ n))
    (fun n j hj => (F j).geometricDirection_mem_direction_support_of_mem_rayDegrees
      (hw n j hj).2)
    (fun n j hj => ((F j).outgoing_iff_notMem_recessionCone_of_mem_rayDegrees
      (hw n j hj).2).mp (hw n j hj).1) p
  apply div_eq_one.mp
  apply log.injective
  rw [log_one]
  exact Multiplicative.ofAdd.injective ((hd p).trans (hzero.trans ofAdd_zero.symm))

private theorem subsetProduct_eq {s t : Set ι} {k : ℕ}
    (hs : WallComplement.IsConsistent (h.realCharacter ∘ DirectedWall.normal ∘ F)
      (subsetLabel F s k) (commute_subsetLabel F s k))
    (ht : WallComplement.IsConsistent (h.realCharacter ∘ DirectedWall.normal ∘ F)
      (subsetLabel F t k) (commute_subsetLabel F t k))
    (hout : ∀ j ∈ s ∆ t, (F j).Outgoing)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    subsetProduct F s k p = subsetProduct F t k p := by
  induction k generalizing x y with
  | zero => exact log.injective (Subsingleton.elim _ _)
  | succ k ih =>
    have lower {s : Set ι}
        (hc : WallComplement.IsConsistent (h.realCharacter ∘ DirectedWall.normal ∘ F)
          (subsetLabel F s (k + 1)) (commute_subsetLabel F s (k + 1))) :
        WallComplement.IsConsistent (h.realCharacter ∘ DirectedWall.normal ∘ F)
          (subsetLabel F s k) (commute_subsetLabel F s k) := by
      rw [WallComplement.isConsistent_iff]
      intro x y p q
      have he : subsetProduct F s (k + 1) p = subsetProduct F s (k + 1) q :=
        hc.wallPathProduct_eq p q
      have he' : subsetProduct F s k p = subsetProduct F s k q := by
        simpa only [truncationMap_subsetProduct] using congrArg
          (BCHGroup.map (d.truncationMap (rationalGrading ℒ) (Nat.le_succ k))) he
      exact he'
    exact subsetProduct_succ_eq F hs ht hout (fun {_ _} r => ih (lower hs) (lower ht) r) p

variable {η : Type*}

private def selectPath {G : η → DirectedWall (d := d) h H} (e : η → ι) (he : F ∘ e = G) :
    WallComplement (DirectedWall.support ∘ F) ⥤q WallComplement (fun j => (G j).support) := by
  subst G
  exact restrictPrefunctor (DirectedWall.support ∘ F) e

omit [Finite ι] in
private theorem selectPath_obj_val {G : η → DirectedWall (d := d) h H} (e : η → ι)
    (he : F ∘ e = G) (x : WallComplement (DirectedWall.support ∘ F)) :
    ((selectPath F e he).obj x).val = x.val := by
  subst G
  rfl

private theorem subsetProduct_range [Finite η] {G : η → DirectedWall (d := d) h H}
    (e : η ↪ ι) (he : F ∘ e = G) (k : ℕ)
    (hc : ∀ a b, affineSpan ℝ (G a).support = affineSpan ℝ (G b).support →
      Commute (projection k (G a).label) (projection k (G b).label))
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    ((selectPath F e he).mapPath p).wallPathProduct
      (fun j => h.realCharacter (G j).normal) (fun j => projection k (G j).label) hc =
        subsetProduct F (range e) k p := by
  subst G
  have hoff (j : ι) (hj : j ∉ range e) : subsetLabel F (range e) k j = 1 :=
    subsetLabel_of_notMem F hj k
  have hon : (fun j => projection k (F (e j)).label) = subsetLabel F (range e) k ∘ e := by
    funext j
    exact (subsetLabel_of_mem F (mem_range_self (f := e) j) k).symm
  -- With the wall family substituted, selection is the ordinary restriction of paths.
  let r := (restrictPrefunctor (DirectedWall.support ∘ F) e).mapPath p
  have hr := p.wallPathProduct_restrict (h.realCharacter ∘ DirectedWall.normal ∘ F)
    _ (commute_subsetLabel F (range e) k) e e.injective hoff
  have hlabel := Quiver.Path.wallPathProduct_congr (p := r) (hc₁ := hc)
    (ν₁ := fun j => h.realCharacter (F (e j)).normal)
    (hc₂ := fun a b he => commute_subsetLabel F (range e) k (e a) (e b) he) rfl hon
  exact hlabel.trans hr

end FiniteFamily

private theorem levelPathProduct_eq_of_endpoints_eq {ι : Type*}
    (D : DirectedDiagram (d := d) h H ι) {k : ℕ} (hD : D.IsLevelConsistent k)
    {x y x' y' : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y') (hx : x = x') (hy : y = y') :
    D.levelPathProduct k p = D.levelPathProduct k q := by
  subst x' y'
  exact hD.levelPathProduct_eq p q

variable {ι₀ ι₁ ι₂ : Type*}
  (D : DirectedDiagram (d := d) h H (ι₀ ⊕ ι₁))
  (E : DirectedDiagram (d := d) h H (ι₀ ⊕ ι₂))

private def completionUnion : DirectedDiagram (d := d) h H (ι₀ ⊕ (ι₁ ⊕ ι₂)) where
  wall := Sum.elim (D.wall ∘ Sum.inl) (Sum.elim (D.wall ∘ Sum.inr) (E.wall ∘ Sum.inr))
  finite_active k := by
    refine (((D.finite_active k).image (Sum.map id Sum.inl)).union
      ((E.finite_active k).image (Sum.map id Sum.inr))).subset ?_
    rintro (j | j | j) hj
    · exact Or.inl ⟨Sum.inl j, hj, rfl⟩
    · exact Or.inl ⟨Sum.inr j, hj, rfl⟩
    · exact Or.inr ⟨Sum.inr j, hj, rfl⟩

private def activeEmbedding {α β : Type*}
    (A : DirectedDiagram (d := d) h H α) (B : DirectedDiagram (d := d) h H β)
    (e : α ↪ β) (he : B.wall ∘ e = A.wall) (k : ℕ) : A.active k ↪ B.active k where
  toFun j := ⟨e j, by simpa only [mem_active, ← Function.comp_apply (f := B.wall) (g := e), he]
    using j.property⟩
  inj' a b hab := Subtype.ext (e.injective (congrArg Subtype.val hab))

private theorem levelPathProduct_eq_of_commonFamily {α β κ : Type*}
    (D : DirectedDiagram (d := d) h H α) (E : DirectedDiagram (d := d) h H β)
    (U : DirectedDiagram (d := d) h H κ) (k : ℕ)
    (a : D.active k ↪ U.active k) (b : E.active k ↪ U.active k)
    (ha : (fun j => U.wall (a j)) = fun j => D.wall (j : D.active k))
    (hb : (fun j => U.wall (b j)) = fun j => E.wall (j : E.active k))
    (hcover : ∀ j : U.active k, j ∈ range a ∨ j ∈ range b)
    (hout : ∀ j ∈ range a ∆ range b, (U.wall j).Outgoing)
    (hD : D.IsLevelConsistent k) (hE : E.IsLevelConsistent k)
    {x y : WallComplement (D.levelSupport k)} {x' y' : WallComplement (E.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    D.levelPathProduct k p = E.levelPathProduct k q := by
  let F (j : U.active k) := U.wall j
  -- Each label family on the union has identity labels outside its own diagram.
  let A := selectPath F a ha
  let B := selectPath F b hb
  have hA {u v : WallComplement (U.levelSupport k)} (r : AdmissiblePLPath u v) :
      D.levelPathProduct k (A.mapPath r) = subsetProduct F (range a) k r :=
    (D.levelPathProduct_def k _).trans
      (subsetProduct_range F a ha k (D.commute_projection_of_affineSpan_eq k) r)
  have hB {u v : WallComplement (U.levelSupport k)} (r : AdmissiblePLPath u v) :
      E.levelPathProduct k (B.mapPath r) = subsetProduct F (range b) k r :=
    (E.levelPathProduct_def k _).trans
      (subsetProduct_range F b hb k (E.commute_projection_of_affineSpan_eq k) r)
  have hcA : WallComplement.IsConsistent (fun j => h.realCharacter (F j).normal)
      (subsetLabel F (range a) k) (commute_subsetLabel F (range a) k) :=
    (WallComplement.isConsistent_iff _ _ _).mpr fun {_ _} r s =>
      (hA r).symm.trans ((hD.levelPathProduct_eq _ _).trans (hA s))
  have hcB : WallComplement.IsConsistent (fun j => h.realCharacter (F j).normal)
      (subsetLabel F (range b) k) (commute_subsetLabel F (range b) k) :=
    (WallComplement.isConsistent_iff _ _ _).mpr fun {_ _} r s =>
      (hB r).symm.trans ((hE.levelPathProduct_eq _ _).trans (hB s))
  have off (u : WallComplement (D.levelSupport k)) (v : WallComplement (E.levelSupport k))
      (huv : u.val = v.val) (j : U.active k) : u.val ∉ U.levelSupport k j := by
    rcases hcover j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simpa only [levelSupport, congrFun ha j] using u.notMem j
    · rw [huv]
      simpa only [levelSupport, congrFun hb j] using v.notMem j
  let xU : WallComplement (U.levelSupport k) := ⟨x.val, off x x' hx⟩
  let yU : WallComplement (U.levelSupport k) := ⟨y.val, off y y' hy⟩
  obtain ⟨r⟩ := U.exists_levelPath k xU yU
  have hAx : A.obj xU = x := WallComplement.ext (selectPath_obj_val F a ha xU)
  have hAy : A.obj yU = y := WallComplement.ext (selectPath_obj_val F a ha yU)
  have hBx : B.obj xU = x' := WallComplement.ext ((selectPath_obj_val F b hb xU).trans hx)
  have hBy : B.obj yU = y' := WallComplement.ext ((selectPath_obj_val F b hb yU).trans hy)
  have hP := levelPathProduct_eq_of_endpoints_eq D hD p (A.mapPath r) hAx.symm hAy.symm
  have hQ := levelPathProduct_eq_of_endpoints_eq E hE q (B.mapPath r) hBx.symm hBy.symm
  exact hP.trans ((hA r).trans ((subsetProduct_eq F hcA hcB hout r).trans
    ((hB r).symm.trans hQ.symm)))

/-- At any cutoff, two consistent extensions with the same initial walls and only
outgoing additional active walls give the same transport between common allowed points. -/
theorem levelPathProduct_eq_of_outgoingCompletion (k : ℕ)
    (hinitial : ∀ j, D.wall (Sum.inl j) = E.wall (Sum.inl j))
    (hD : D.IsLevelConsistent k) (hE : E.IsLevelConsistent k)
    (houtD : ∀ j, Sum.inr j ∈ D.active k → (D.wall (Sum.inr j)).Outgoing)
    (houtE : ∀ j, Sum.inr j ∈ E.active k → (E.wall (Sum.inr j)).Outgoing)
    {x y : WallComplement (D.levelSupport k)} {x' y' : WallComplement (E.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    D.levelPathProduct k p = E.levelPathProduct k q := by
  let U := completionUnion D E
  let left : ι₀ ⊕ ι₁ ↪ ι₀ ⊕ (ι₁ ⊕ ι₂) :=
    ⟨Sum.map id Sum.inl, Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩⟩
  let right : ι₀ ⊕ ι₂ ↪ ι₀ ⊕ (ι₁ ⊕ ι₂) :=
    ⟨Sum.map id Sum.inr, Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩⟩
  have hleft : U.wall ∘ left = D.wall := by funext j; cases j <;> rfl
  have hright : U.wall ∘ right = E.wall := by
    funext j
    cases j with
    | inl j => exact hinitial j
    | inr j => rfl
  let a := activeEmbedding D U left hleft k
  let b := activeEmbedding E U right hright k
  let F (j : U.active k) := U.wall j
  have ha : F ∘ a = fun j => D.wall (j : D.active k) :=
    funext fun j => congrFun hleft j.val
  have hb : F ∘ b = fun j => E.wall (j : E.active k) :=
    funext fun j => congrFun hright j.val
  have activeLeft (j : ι₀ ⊕ ι₁) (hj : left j ∈ U.active k) : j ∈ D.active k :=
    (D.mem_active k j).mpr (congrFun hleft j ▸ (U.mem_active k (left j)).mp hj)
  have activeRight (j : ι₀ ⊕ ι₂) (hj : right j ∈ U.active k) : j ∈ E.active k :=
    (E.mem_active k j).mpr (congrFun hright j ▸ (U.mem_active k (right j)).mp hj)
  have hout : ∀ j ∈ range a ∆ range b, (F j).Outgoing := by
    rintro ⟨j | j | j, hj⟩ hmem
    · have hD' : Sum.inl j ∈ D.active k := activeLeft (Sum.inl j) hj
      have hE' : Sum.inl j ∈ E.active k := activeRight (Sum.inl j) hj
      have ha' : (⟨Sum.inl j, hj⟩ : U.active k) ∈ range a := ⟨⟨Sum.inl j, hD'⟩, rfl⟩
      have hb' : (⟨Sum.inl j, hj⟩ : U.active k) ∈ range b := ⟨⟨Sum.inl j, hE'⟩, rfl⟩
      simp [Set.mem_symmDiff, ha', hb'] at hmem
    · exact houtD j (activeLeft (Sum.inr j) hj)
    · exact houtE j (activeRight (Sum.inr j) hj)
  have hcover (j : U.active k) : j ∈ range a ∨ j ∈ range b := by
    rcases j with ⟨j | j | j, hj⟩
    · exact Or.inl ⟨⟨Sum.inl j, activeLeft (Sum.inl j) hj⟩, rfl⟩
    · exact Or.inl ⟨⟨Sum.inr j, activeLeft (Sum.inr j) hj⟩, rfl⟩
    · exact Or.inr ⟨⟨Sum.inr j, activeRight (Sum.inr j) hj⟩, rfl⟩
  exact levelPathProduct_eq_of_commonFamily D E U k a b ha hb hcover hout hD hE p q hx hy

/-- Two consistent outgoing completions of the same initial walls are equivalent:
at every cutoff their products between common allowed endpoints agree. -/
theorem outgoingCompletion_unique
    (hinitial : ∀ j, D.wall (Sum.inl j) = E.wall (Sum.inl j))
    (hD : D.IsConsistent) (hE : E.IsConsistent)
    (houtD : ∀ j, (D.wall (Sum.inr j)).Outgoing)
    (houtE : ∀ j, (E.wall (Sum.inr j)).Outgoing)
    (k : ℕ) {x y : WallComplement (D.levelSupport k)} {x' y' : WallComplement (E.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    D.levelPathProduct k p = E.levelPathProduct k q :=
  D.levelPathProduct_eq_of_outgoingCompletion E k hinitial (D.isConsistent_iff.mp hD k)
    (E.isConsistent_iff.mp hE k)
    (fun j _ => houtD j) (fun j _ => houtE j) p q hx hy

end DirectedDiagram

end TauCeti

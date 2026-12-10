/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.CentralDifference.BCH
import TauCeti.Algebra.DirectSum.Component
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

private noncomputable def projectedLabel (k : ℕ) (j : ι) :
    BCHGroup (d.truncatedLie (rationalGrading ℒ) k) :=
  projection k (F j).label

private noncomputable def subsetLabel (s : Set ι) (k : ℕ) : ι →
    BCHGroup (d.truncatedLie (rationalGrading ℒ) k) :=
  s.mulIndicator (projectedLabel F k)

omit [Finite ι] in
private theorem commute_subsetLabel (s : Set ι) (k : ℕ) (j j' : ι)
    (he : affineSpan ℝ (F j).support = affineSpan ℝ (F j').support) :
    Commute (subsetLabel F s k j) (subsetLabel F s k j') := by
  by_cases hj : j ∈ s
  · by_cases hj' : j' ∈ s
    · simp only [subsetLabel, mulIndicator_of_mem hj, mulIndicator_of_mem hj']
      exact ((F j).commute_label_of_direction_eq (F j') (congrArg AffineSubspace.direction he)).map
        (projection k)
    · simp [subsetLabel, mulIndicator_of_notMem hj']
  · simp [subsetLabel, mulIndicator_of_notMem hj]

private noncomputable def subsetProduct (s : Set ι) (k : ℕ)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    BCHGroup (d.truncatedLie (rationalGrading ℒ) k) :=
  p.wallPathProduct (h.realCharacter ∘ DirectedWall.normal ∘ F)
    (subsetLabel F s k) (commute_subsetLabel F s k)

omit [Finite ι] in
private theorem truncationMap_subsetLabel (s : Set ι) {k l : ℕ} (hkl : k ≤ l) (j : ι) :
    BCHGroup.truncationMap d (rationalGrading ℒ) hkl (subsetLabel F s l j) =
      subsetLabel F s k j := by
  rw [subsetLabel, map_mulIndicator, subsetLabel]
  congr 1
  funext j
  exact truncationMap_projection d (rationalGrading ℒ) hkl (F j).label

private theorem truncationMap_subsetProduct (s : Set ι) {k l : ℕ} (hkl : k ≤ l)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    BCHGroup.truncationMap d (rationalGrading ℒ) hkl (subsetProduct F s l p) =
      subsetProduct F s k p := by
  unfold subsetProduct
  rw [Quiver.Path.map_wallPathProduct]
  exact Quiver.Path.wallPathProduct_congr _ rfl (funext (truncationMap_subsetLabel F s hkl))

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
    Subtype.ext (((H.restrictScalars ℚ).truncated d k).decompose_eq_zero_of_notMem_rayDegrees
      (DirectedWallSpaces.mem_wallGroup_iff.mp (F j).label_mem k) hn)
  have hzero (u : Set ι) (hn : n ∉ (F j).ray.rayDegrees) :
      DirectSum.decompose 𝒜 (log (subsetLabel F u k j)) n = 0 := by
    by_cases hju : j ∈ u
    · rw [subsetLabel, mulIndicator_of_mem hju]
      exact hz hn
    · simp only [subsetLabel, mulIndicator_of_notMem hju, log_one, DirectSum.decompose_zero,
        DFinsupp.zero_apply]
  refine ⟨?_, ?_⟩
  · rw [Set.mem_symmDiff]
    by_contra hmem
    have he : j ∈ s ↔ j ∈ t := by tauto
    have hlabel : subsetLabel F s k j = subsetLabel F t k j :=
      mulIndicator_eq_mulIndicator he rfl
    apply hne
    rw [hlabel, sub_self]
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
    (commute_subsetLabel F s _) (commute_subsetLabel F t _)
  intro x y e
  apply log_div_mem_center_of_map_eq (d.truncationMap (rationalGrading ℒ) (Nat.le_succ k))
    (d.ker_truncationMap_succ_le_center (rationalGrading ℒ) k)
  have he : BCHGroup.truncationMap d (rationalGrading ℒ) (Nat.le_succ k)
      (subsetProduct F s (k + 1) e.toPath) =
      BCHGroup.truncationMap d (rationalGrading ℒ) (Nat.le_succ k)
        (subsetProduct F t (k + 1) e.toPath) := by
    simpa only [truncationMap_subsetProduct] using hprev e.toPath
  simpa only [truncationMap_eq_map_rat, subsetProduct,
    Quiver.Path.wallPathProduct_toPath] using he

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
  let π (n : Γ) := (homogeneousProj 𝒜 n).toAddMonoidHom.toMultiplicative
  have hπ (n : Γ) (g : Multiplicative (d.truncatedLie (rationalGrading ℒ) (k + 1))) :
      (π n g).toAdd = DirectSum.decompose 𝒜 g.toAdd n := by
    simpa only [π, AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
      LinearMap.toAddMonoidHom_coe] using homogeneousProj_apply 𝒜 n g.toAdd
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
    (fun n j hj => by
      obtain ⟨a, _, ha⟩ := (SupportedRay.mem_rayDegrees.mp (hw n j hj).2).2
      exact (F j).geometricDirection_mem_direction_support_of_eq_zsmul ha)
    (fun n j hj => (hw n j hj).1.notMem_recessionCone (hw n j hj).2) p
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
      have hc' := hc.map (BCHGroup.truncationMap d (rationalGrading ℒ) (Nat.le_succ k))
      simpa only [truncationMap_subsetLabel] using hc'
    exact subsetProduct_succ_eq F hs ht hout (fun {_ _} r => ih (lower hs) (lower ht) r) p

variable {η : Type*}

private def selectPath {W : η → Set V} (e : η → ι) (he : (DirectedWall.support ∘ F) ∘ e = W) :
    WallComplement (DirectedWall.support ∘ F) ⥤q WallComplement W := by
  subst W
  exact restrictPrefunctor (DirectedWall.support ∘ F) e

omit [Finite ι] in
private theorem selectPath_obj_val {W : η → Set V} (e : η → ι)
    (he : (DirectedWall.support ∘ F) ∘ e = W) (x : WallComplement (DirectedWall.support ∘ F)) :
    ((selectPath F e he).obj x).val = x.val := by
  subst W
  rfl

private theorem subsetProduct_range [Finite η] {W : η → Set V}
    (e : η ↪ ι) (he : (DirectedWall.support ∘ F) ∘ e = W) (k : ℕ)
    (ν : η → V →ₗ[ℝ] ℝ) (label : η → BCHGroup (d.truncatedLie (rationalGrading ℒ) k))
    (hν : ∀ j, ∃ r : ℝ, 0 < r ∧ ν j = r • h.realCharacter (F (e j)).normal)
    (hlabel : label = (fun j => projection k (F j).label) ∘ e)
    (hc : ∀ a b, affineSpan ℝ (W a) = affineSpan ℝ (W b) → Commute (label a) (label b))
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    ((selectPath F e he).mapPath p).wallPathProduct ν label hc = subsetProduct F (range e) k p := by
  subst W
  have hoff (j : ι) (hj : j ∉ range e) : subsetLabel F (range e) k j = 1 :=
    mulIndicator_of_notMem hj _
  have hon : label = subsetLabel F (range e) k ∘ e :=
    hlabel.trans (Set.mulIndicator_range_comp e _).symm
  choose r hr hν using hν
  calc
    _ = ((selectPath F e rfl).mapPath p).wallPathProduct
        (fun j => r j • h.realCharacter (F (e j)).normal) label hc :=
      Quiver.Path.wallPathProduct_congr _ (funext hν) rfl
    _ = ((selectPath F e rfl).mapPath p).wallPathProduct
        ((h.realCharacter ∘ DirectedWall.normal ∘ F) ∘ e) label hc :=
      Quiver.Path.wallPathProduct_smul _ _ _ r hr _
    _ = subsetProduct F (range e) k p :=
      (Quiver.Path.wallPathProduct_congr _ rfl hon).trans
        (p.wallPathProduct_restrict (h.realCharacter ∘ DirectedWall.normal ∘ F)
          _ (commute_subsetLabel F (range e) k) e e.injective hoff)

end FiniteFamily

variable {ι₀ ι₁ ι₂ : Type*}
  (D : DirectedDiagram (d := d) h H (ι₀ ⊕ ι₁))
  (E : DirectedDiagram (d := d) h H (ι₀ ⊕ ι₂))

private def completionUnion : DirectedDiagram (d := d) h H (ι₀ ⊕ (ι₁ ⊕ ι₂)) where
  wall := Sum.elim (D.wall ∘ Sum.inl) (Sum.elim (D.wall ∘ Sum.inr) (E.wall ∘ Sum.inr))
  finite_active k :=
    finite_preimage_inl_and_inr.mp ⟨
      (finite_preimage_inl_and_inr.mpr (D.finite_active k)).1,
      finite_preimage_inl_and_inr.mp ⟨(finite_preimage_inl_and_inr.mpr (D.finite_active k)).2,
        (finite_preimage_inl_and_inr.mpr (E.finite_active k)).2⟩⟩

private theorem completionUnion_wall_inl (j : ι₀) :
    (completionUnion D E).wall (Sum.inl j) = D.wall (Sum.inl j) := rfl

private theorem completionUnion_wall_inr_inl (j : ι₁) :
    (completionUnion D E).wall (Sum.inr (Sum.inl j)) = D.wall (Sum.inr j) := rfl

private theorem completionUnion_wall_inr_inr (j : ι₂) :
    (completionUnion D E).wall (Sum.inr (Sum.inr j)) = E.wall (Sum.inr j) := rfl

private theorem completionUnion_projection_right (k : ℕ)
    (hinitial : ∀ j, Sum.inl j ∈ D.active k ∨ Sum.inl j ∈ E.active k →
      projection k (D.wall (Sum.inl j)).label = projection k (E.wall (Sum.inl j)).label)
    (j : ι₀ ⊕ ι₂) :
    projection k ((completionUnion D E).wall (Sum.map id Sum.inr j)).label =
      projection k (E.wall j).label := by
  rcases j with j | j
  · rw [Sum.map_inl, id_eq, completionUnion_wall_inl]
    by_cases hj : Sum.inl j ∈ D.active k ∨ Sum.inl j ∈ E.active k
    · exact hinitial j hj
    · simp only [mem_active, not_or, not_ne_iff] at hj
      exact hj.1.trans hj.2.symm
  · rw [Sum.map_inr, completionUnion_wall_inr_inr]

private theorem levelPathProduct_select {α κ : Type*} [Finite κ]
    (A : DirectedDiagram (d := d) h H α) (F : κ → DirectedWall (d := d) h H)
    (k : ℕ) (e : A.active k ↪ κ) (hW : (DirectedWall.support ∘ F) ∘ e = A.levelSupport k)
    (hν : ∀ j : A.active k, ∃ r : ℝ, 0 < r ∧
      h.realCharacter (A.wall j).normal = r • h.realCharacter (F (e j)).normal)
    (hl : ∀ j, projection k (F (e j)).label = projection k (A.wall j).label)
    {x y : WallComplement (DirectedWall.support ∘ F)} (p : AdmissiblePLPath x y) :
    A.levelPathProduct k ((selectPath F e hW).mapPath p) = subsetProduct F (range e) k p :=
  (A.levelPathProduct_def k _).trans (subsetProduct_range F e hW k _ _
    hν (funext fun j => (hl j).symm)
    (A.commute_projection_of_affineSpan_eq k) p)

private theorem isConsistent_subsetLabel_range {α κ : Type*} [Finite κ]
    (A : DirectedDiagram (d := d) h H α) (F : κ → DirectedWall (d := d) h H)
    (k : ℕ) (e : A.active k ↪ κ) (hW : (DirectedWall.support ∘ F) ∘ e = A.levelSupport k)
    (hν : ∀ j : A.active k, ∃ r : ℝ, 0 < r ∧
      h.realCharacter (A.wall j).normal = r • h.realCharacter (F (e j)).normal)
    (hl : ∀ j, projection k (F (e j)).label = projection k (A.wall j).label)
    (hc : A.IsLevelConsistent k) :
    WallComplement.IsConsistent (h.realCharacter ∘ DirectedWall.normal ∘ F)
      (subsetLabel F (range e) k) (commute_subsetLabel F (range e) k) := by
  rw [WallComplement.isConsistent_iff]
  intro x y p q
  exact (levelPathProduct_select A F k e hW hν hl p).symm.trans
    ((hc.levelPathProduct_eq _ _).trans (levelPathProduct_select A F k e hW hν hl q))

/-- Consistent diagrams presented inside a common active wall family have the same transport
when their embeddings preserve supports, normal characters up to positive rescaling, and
projected labels, and walls present in exactly one diagram are outgoing. -/
theorem levelTransportEquiv_of_commonFamily {α β κ : Type*}
    (D : DirectedDiagram (d := d) h H α) (E : DirectedDiagram (d := d) h H β)
    (U : DirectedDiagram (d := d) h H κ) (k : ℕ)
    (a : D.active k ↪ U.active k) (b : E.active k ↪ U.active k)
    (haW : U.levelSupport k ∘ a = D.levelSupport k)
    (hbW : U.levelSupport k ∘ b = E.levelSupport k)
    (haν : ∀ j : D.active k, ∃ r : ℝ, 0 < r ∧
      h.realCharacter (D.wall j).normal = r • h.realCharacter (U.wall (a j)).normal)
    (hbν : ∀ j : E.active k, ∃ r : ℝ, 0 < r ∧
      h.realCharacter (E.wall j).normal = r • h.realCharacter (U.wall (b j)).normal)
    (haL : ∀ j, projection k (U.wall (a j)).label = projection k (D.wall j).label)
    (hbL : ∀ j, projection k (U.wall (b j)).label = projection k (E.wall j).label)
    (hout : ∀ j ∈ range a ∆ range b, (U.wall j).Outgoing)
    (hD : D.IsLevelConsistent k) (hE : E.IsLevelConsistent k) : D.LevelTransportEquiv E k := by
  apply (D.levelTransportEquiv_iff E k).mpr
  intro x y x' y' p q hx hy
  -- Extra walls in the common family carry identity labels in both comparison products.
  let s := range a ∪ range b
  let F (j : s) := U.wall j.val
  let a' := a.codRestrict s (fun j => Or.inl (mem_range_self j))
  let b' := b.codRestrict s (fun j => Or.inr (mem_range_self j))
  have haW' : (DirectedWall.support ∘ F) ∘ a' = D.levelSupport k := haW
  have hbW' : (DirectedWall.support ∘ F) ∘ b' = E.levelSupport k := hbW
  let A := selectPath F a' haW'
  let B := selectPath F b' hbW'
  have off (u : WallComplement (D.levelSupport k)) (v : WallComplement (E.levelSupport k))
      (huv : u.val = v.val) (j : s) (hj : u.val ∈ (DirectedWall.support ∘ F) j) : False := by
    rcases j.property with ⟨l, hl⟩ | ⟨l, hl⟩
    · apply u.notMem l
      rw [← congrFun haW l]
      simpa only [Function.comp_apply, F, ← hl] using hj
    · apply v.notMem l
      rw [← huv, ← congrFun hbW l]
      simpa only [Function.comp_apply, F, ← hl] using hj
  let xU : WallComplement (DirectedWall.support ∘ F) := ⟨x.val, off x x' hx⟩
  let yU : WallComplement (DirectedWall.support ∘ F) := ⟨y.val, off y y' hy⟩
  let := h.finiteDimensional
  obtain ⟨r⟩ := AdmissiblePLPath.nonempty
    (fun j => (F j).isConvexPolyhedron) (fun j => (F j).finrank_direction_add_one) xU yU
  have hAx : A.obj xU = x := WallComplement.ext (selectPath_obj_val F a' haW' xU)
  have hAy : A.obj yU = y := WallComplement.ext (selectPath_obj_val F a' haW' yU)
  have hBx : B.obj xU = x' := WallComplement.ext ((selectPath_obj_val F b' hbW' xU).trans hx)
  have hBy : B.obj yU = y' := WallComplement.ext ((selectPath_obj_val F b' hbW' yU).trans hy)
  have hP := hD.levelPathProduct_eq_of_endpoints_eq p (A.mapPath r) hAx.symm hAy.symm
  have hQ := hE.levelPathProduct_eq_of_endpoints_eq q (B.mapPath r) hBx.symm hBy.symm
  have haRange : range a' = Subtype.val ⁻¹' range a := Set.range_codRestrict _
  have hbRange : range b' = Subtype.val ⁻¹' range b := Set.range_codRestrict _
  have hout' : ∀ j ∈ range a' ∆ range b', (F j).Outgoing := by
    intro j hj
    rw [haRange, hbRange, ← preimage_symmDiff] at hj
    exact hout j.val hj
  exact hP.trans ((levelPathProduct_select D F k a' haW' haν haL r).trans
    ((subsetProduct_eq F (isConsistent_subsetLabel_range D F k a' haW' haν haL hD)
      (isConsistent_subsetLabel_range E F k b' hbW' hbν hbL hE) hout' r).trans
      ((levelPathProduct_select E F k b' hbW' hbν hbL r).symm.trans hQ.symm)))

/-- Two consistent extensions have equivalent order-`k` transport when their initial walls
active on either side agree in support, normal character up to positive rescaling, and
order-`k` label, and all additional active walls are outgoing. -/
theorem levelTransportEquiv_of_outgoingCompletion (k : ℕ)
    (hinitial : ∀ j, Sum.inl j ∈ D.active k ∨ Sum.inl j ∈ E.active k →
      (D.wall (Sum.inl j)).support = (E.wall (Sum.inl j)).support ∧
      (∃ r : ℝ, 0 < r ∧ h.realCharacter (E.wall (Sum.inl j)).normal =
        r • h.realCharacter (D.wall (Sum.inl j)).normal) ∧
      projection k (D.wall (Sum.inl j)).label = projection k (E.wall (Sum.inl j)).label)
    (hD : D.IsLevelConsistent k) (hE : E.IsLevelConsistent k)
    (houtD : ∀ j, Sum.inr j ∈ D.active k → (D.wall (Sum.inr j)).Outgoing)
    (houtE : ∀ j, Sum.inr j ∈ E.active k → (E.wall (Sum.inr j)).Outgoing) :
    D.LevelTransportEquiv E k := by
  let U := completionUnion D E
  let left : ι₀ ⊕ ι₁ ↪ ι₀ ⊕ (ι₁ ⊕ ι₂) :=
    (Function.Embedding.refl ι₀).sumMap Function.Embedding.inl
  let right : ι₀ ⊕ ι₂ ↪ ι₀ ⊕ (ι₁ ⊕ ι₂) :=
    (Function.Embedding.refl ι₀).sumMap Function.Embedding.inr
  have right_apply (j : ι₀ ⊕ ι₂) : right j = Sum.map id Sum.inr j := by
    cases j <;> simp only [right, Function.Embedding.coe_sumMap, Function.Embedding.coe_refl,
      Sum.map_inl, Sum.map_inr, Function.Embedding.inr_apply]
  have hleft (j : ι₀ ⊕ ι₁) : U.wall (left j) = D.wall j := by
    cases j <;> simp only [U, left, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr,
      Function.Embedding.refl_apply, Function.Embedding.inl_apply, completionUnion_wall_inl,
      completionUnion_wall_inr_inl]
  have hright (j) : projection k (U.wall (right j)).label = projection k (E.wall j).label := by
    rw [right_apply]
    exact completionUnion_projection_right D E k (fun j hj => (hinitial j hj).2.2) j
  let a := D.activeEmbedding U k left (fun j => congrArg (fun w => projection k w.label) (hleft j))
  let b := E.activeEmbedding U k right hright
  have hleftActive (j : D.active k) : U.wall (a j) = D.wall j := by
    simpa only [a, activeEmbedding_apply_val] using hleft j.val
  have hdata (j : ι₀ ⊕ ι₂) (hj : j ∈ E.active k) :
      (U.wall (right j)).support = (E.wall j).support ∧
        (∃ r : ℝ, 0 < r ∧ h.realCharacter (E.wall j).normal =
          r • h.realCharacter (U.wall (right j)).normal) := by
    rcases j with j | j
    · rw [right_apply, Sum.map_inl, id_eq, completionUnion_wall_inl]
      exact ⟨(hinitial j (Or.inr hj)).1, (hinitial j (Or.inr hj)).2.1⟩
    · rw [right_apply, Sum.map_inr, completionUnion_wall_inr_inr]
      exact ⟨rfl, 1, zero_lt_one, (one_smul ℝ _).symm⟩
  have hout : ∀ j ∈ range a ∆ range b, (U.wall j).Outgoing := by
    rintro ⟨j | j | j, hj⟩ hmem
    · rw [Set.mem_symmDiff, D.mem_range_activeEmbedding, E.mem_range_activeEmbedding] at hmem
      have hL : Sum.inl j ∈ range left := ⟨Sum.inl j, rfl⟩
      have hR : Sum.inl j ∈ range right := ⟨Sum.inl j, by rw [right_apply, Sum.map_inl, id_eq]⟩
      simp [hL, hR] at hmem
    · rw [completionUnion_wall_inr_inl]
      rw [U.mem_active, completionUnion_wall_inr_inl] at hj
      exact houtD j ((D.mem_active k _).mpr hj)
    · rw [completionUnion_wall_inr_inr]
      rw [U.mem_active, completionUnion_wall_inr_inr] at hj
      exact houtE j ((E.mem_active k _).mpr hj)
  refine levelTransportEquiv_of_commonFamily D E U k a b
    (funext fun j => congrArg DirectedWall.support (hleftActive j))
    (funext fun j => by
      simpa only [Function.comp_apply, levelSupport, b, activeEmbedding_apply_val] using
        (hdata j.val j.property).1)
    (fun j => ⟨1, zero_lt_one, by rw [hleftActive, one_smul]⟩)
    (fun j => by simpa only [b, activeEmbedding_apply_val] using (hdata j.val j.property).2)
    (fun j => congrArg (fun w => projection k w.label) (hleftActive j))
    (fun j => by simpa only [b, activeEmbedding_apply_val] using hright j.val) hout hD hE

/-- Two consistent completions of the same initial walls have equivalent transport if
every additional wall active at some cutoff is outgoing. -/
theorem outgoingCompletion_unique
    (hinitial : ∀ j, D.wall (Sum.inl j) = E.wall (Sum.inl j))
    (hD : D.IsConsistent) (hE : E.IsConsistent)
    (houtD : ∀ k j, Sum.inr j ∈ D.active k → (D.wall (Sum.inr j)).Outgoing)
    (houtE : ∀ k j, Sum.inr j ∈ E.active k → (E.wall (Sum.inr j)).Outgoing) : D.TransportEquiv E :=
  (D.transportEquiv_iff E).mpr fun k => D.levelTransportEquiv_of_outgoingCompletion E k
    (fun j _ => by rw [hinitial j]; exact ⟨rfl, ⟨1, zero_lt_one, (one_smul ℝ _).symm⟩, rfl⟩)
    (D.isConsistent_iff.mp hD k) (E.isConsistent_iff.mp hE k)
    (houtD k) (houtE k)

end DirectedDiagram

end TauCeti

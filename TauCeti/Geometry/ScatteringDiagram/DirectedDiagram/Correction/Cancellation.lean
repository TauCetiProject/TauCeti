/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Meridian
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.DefectCochain.Coboundary
import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Homotopy
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Sum
import TauCeti.LinearAlgebra.AffineSpace.Triangle.Basic

/-!
# Cancellation of joint loop obstructions by swept walls

For a chamber-trivialized adapted diagram at order `k`, a family of swept correction walls
`E : D.JointSweepCorrection ...` has cochain coboundary equal to the joint loop cochain `ζ_k`.
Together with `ζ_k = d A_k`, the difference `E.cochain - A_k` is a `1`-cocycle, hence the
coboundary of a `0`-cochain, and its oriented presentation computes the loop obstruction of the
corrected diagram `D.sum E.diagram`.
-/

public section

open Set

namespace TauCeti

namespace DirectedDiagram

noncomputable section

universe u

variable {Γ : Type} {Λ R V ι : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {D : DirectedDiagram (d := d) h H ι} {k : ℕ}

private theorem crossingExponent_eq_neg_sign {r : ℝ} (hr : r ≠ 0) :
    WallComplement.crossingExponent r = -(SignType.sign r : ℤ) := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · simp [WallComplement.crossingExponent, hlt.not_gt, sign_neg hlt]
  · simp [WallComplement.crossingExponent, hgt, sign_pos hgt]

private theorem addWeightOfEPs_sub {ι' E : Type*} [AddCommGroup E]
    {W : ι' → Set V} {x y : WallComplement W} (p : Quiver.Path x y)
    (f g : WallComplement W → WallComplement W → E) :
    p.addWeightOfEPs (fun a b => f a b - g a b) =
      p.addWeightOfEPs f - p.addWeightOfEPs g := by
  induction p with
  | nil => simp [Quiver.Path.addWeightOfEPs_nil]
  | cons p e ih =>
    simp only [Quiver.Path.addWeightOfEPs_cons, ih]
    abel

private theorem addWeightOfEPs_map {ι' E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    {W : ι' → Set V} {x y : WallComplement W} (p : Quiver.Path x y)
    (φ : E →+ E') (f : WallComplement W → WallComplement W → E) :
    φ (p.addWeightOfEPs f) = p.addWeightOfEPs (fun a b => φ (f a b)) := by
  induction p with
  | nil => simp [Quiver.Path.addWeightOfEPs_nil]
  | cons p e ih => simp only [Quiver.Path.addWeightOfEPs_cons, map_add, ih]

private theorem addWeightOfEPs_eq_of_vertices_map_val_eq {ι₁ ι₂ E : Type*} [AddCommGroup E]
    {W₁ : ι₁ → Set V} {W₂ : ι₂ → Set V}
    {x₁ y₁ : WallComplement W₁} {x₂ y₂ : WallComplement W₂}
    (f : V → V → E) (p : Quiver.Path x₁ y₁) (q : Quiver.Path x₂ y₂)
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    p.addWeightOfEPs (fun a b => f a.val b.val) =
      q.addWeightOfEPs (fun a b => f a.val b.val) := by
  induction p generalizing x₂ y₂ with
  | nil =>
    cases q with
    | nil => simp [Quiver.Path.addWeightOfEPs_nil]
    | cons q e => simpa using congrArg List.length hpq
  | @cons z₁ w₁ p e₁ ih =>
    cases q with
    | nil => simpa using congrArg List.length hpq
    | @cons z₂ y₂ q e₂ =>
      simp only [Quiver.Path.vertices_cons, List.concat_eq_append, List.map_append,
        List.map_cons, List.map_nil] at hpq
      obtain ⟨hpq', hw⟩ := List.append_singleton_inj.mp hpq
      have hz : z₁.val = z₂.val := by
        have hlast := hpq'
        rw [← p.dropLast_append_end_eq, ← q.dropLast_append_end_eq, List.map_append,
          List.map_append, List.map_singleton, List.map_singleton] at hlast
        exact (List.append_singleton_inj.mp hlast).2
      rw [Quiver.Path.addWeightOfEPs_cons, Quiver.Path.addWeightOfEPs_cons,
        ih q hpq', hz, hw]

private theorem wallPathProduct_eq_of_vertices_map_val_eq {ι' G : Type*} [Finite ι'] [Group G]
    {W : ι' → Set V} (ν : ι' → V →ₗ[ℝ] ℝ) (label : ι' → G)
    (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) →
      Commute (label i) (label j))
    {x₁ y₁ x₂ y₂ : WallComplement W}
    (p : AdmissiblePLPath x₁ y₁) (q : AdmissiblePLPath x₂ y₂)
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    p.wallPathProduct ν label hcomm = q.wallPathProduct ν label hcomm := by
  induction p generalizing x₂ y₂ with
  | nil =>
    cases q with
    | nil => simp
    | cons q e => simpa using congrArg List.length hpq
  | @cons z₁ w₁ p e₁ ih =>
    cases q with
    | nil => simpa using congrArg List.length hpq
    | @cons z₂ y₂ q e₂ =>
      simp only [Quiver.Path.vertices_cons, List.concat_eq_append, List.map_append,
        List.map_cons, List.map_nil] at hpq
      obtain ⟨hpq', hw⟩ := List.append_singleton_inj.mp hpq
      have hz : z₁ = z₂ := by
        apply WallComplement.ext
        have hlast := hpq'
        rw [← p.dropLast_append_end_eq, ← q.dropLast_append_end_eq, List.map_append,
          List.map_append, List.map_singleton, List.map_singleton] at hlast
        exact (List.append_singleton_inj.mp hlast).2
      have hw' : w₁ = y₂ := WallComplement.ext hw
      subst hz hw'
      have he : e₁ = e₂ := Subsingleton.elim _ _
      subst he
      rw [Quiver.Path.wallPathProduct_cons, Quiver.Path.wallPathProduct_cons, ih q hpq']

private theorem exists_admissiblePLPath_of_eq_walls {ι' G : Type*} [Finite ι'] [Group G]
    {W₁ W₂ : ι' → Set V} (hW : W₁ = W₂)
    (ν : ι' → V →ₗ[ℝ] ℝ) (label : ι' → G)
    (hcomm : ∀ i j, affineSpan ℝ (W₁ i) = affineSpan ℝ (W₁ j) → Commute (label i) (label j))
    {x y : WallComplement W₁} (p : AdmissiblePLPath x y) :
    ∃ (x' y' : WallComplement W₂) (p' : AdmissiblePLPath x' y')
      (hcomm' : ∀ i j, affineSpan ℝ (W₂ i) = affineSpan ℝ (W₂ j) → Commute (label i) (label j)),
      x'.val = x.val ∧ y'.val = y.val ∧
      p'.vertices.map WallComplement.val = p.vertices.map WallComplement.val ∧
      p'.wallPathProduct ν label hcomm' = p.wallPathProduct ν label hcomm := by
  subst hW
  exact ⟨x, y, p, hcomm, rfl, rfl, rfl, rfl⟩

namespace JointSweepCorrection

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "K" => LieHom.ker (PositiveDegrees.truncationMap d ℒℚ (Nat.le_succ k))

section

variable {C : FinitePolyhedralComplex h} {A : D.IsAdapted (k + 1) C}
  {x : C.joints → WallComplement (fun Q : C.walls => (Q : Set V))}
  {p : ∀ j : C.joints, AdmissiblePLPath (x j) (x j)}
  {σ : C.joints → OrientedCell h 2}
  (E : D.JointSweepCorrection (fun j => A.pathPrefunctor.mapPath (p j)) σ)

/-- An oriented-wall presentation representing the swept-wall cochain `E.cochain`. -/
def presentation :
    OrientedCell h 1 →₀ d.truncatedLie ℒℚ (k + 1) :=
  let := Fintype.ofFinite (D.JointCorrectionIndex fun j => A.pathPrefunctor.mapPath (p j))
  ∑ a : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j)),
    Finsupp.single (M := d.truncatedLie ℒℚ (k + 1))
      ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a))
      (BCHGroup.log (CompletedGroup.projection (k + 1) (E.diagram.wall a).label))

/-- Definition of `presentation` as a finite sum over swept correction indices. -/
theorem presentation_def :
    let := Fintype.ofFinite (D.JointCorrectionIndex fun j => A.pathPrefunctor.mapPath (p j))
    E.presentation =
      ∑ a : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j)),
        Finsupp.single (M := d.truncatedLie ℒℚ (k + 1))
          ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a))
          (BCHGroup.log (CompletedGroup.projection (k + 1) (E.diagram.wall a).label)) :=
  (rfl)

/-- Pushing `E.presentation` down to polyhedral cochains recovers `E.cochain`. -/
@[simp]
theorem ofFinsupp_presentation :
    PolyhedralCochain.ofFinsupp (R := ℚ) E.presentation = E.cochain := by
  let := Fintype.ofFinite (D.JointCorrectionIndex fun j => A.pathPrefunctor.mapPath (p j))
  rw [E.presentation_def, map_sum, E.cochain_def]
  refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
  rw [PolyhedralCochain.ofFinsupp_single]

private theorem notMem_active_sum_inr {l : ℕ} (hl : l ≤ k)
    (a : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j))) :
    Sum.inr a ∉ (D.sum E.diagram).active l := by
  rw [inr_mem_active_sum, E.mem_active]
  omega

/-- Below order `k + 1`, every active wall of `D.sum E.diagram` comes from `D`. -/
theorem active_sum_subset_range_inl {l : ℕ} (hl : l ≤ k) :
    (D.sum E.diagram).active l ⊆ Set.range Sum.inl := by
  rintro (i | a) ha
  · exact ⟨i, rfl⟩
  · exact (E.notMem_active_sum_inr hl a ha).elim

private def activeSumEquiv : (D.sum E.diagram).active k ≃ D.active k where
  toFun
    | ⟨Sum.inl i, hj⟩ => ⟨i, by simpa [inl_mem_active_sum] using hj⟩
    | ⟨Sum.inr a, hj⟩ => False.elim (E.notMem_active_sum_inr le_rfl a hj)
  invFun i := ⟨Sum.inl i.val, (D.inl_mem_active_sum E.diagram k i.val).mpr i.property⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr a, hj⟩ => False.elim (E.notMem_active_sum_inr le_rfl a hj)
  right_inv _ := rfl

/-- Adding the order-`(k + 1)` swept correction walls preserves consistency up to order `k`. -/
theorem isLevelConsistent_sum (hk : D.IsLevelConsistent k) :
    (D.sum E.diagram).IsLevelConsistent k := by
  refine ((D.sum E.diagram).isLevelConsistent_iff k).mpr fun {y z} q r => ?_
  let e := E.activeSumEquiv
  have hwall (j : D.active k) :
      (D.sum E.diagram).wall (e.symm j) = D.wall j :=
    D.sum_wall_inl E.diagram j.val
  have hW : (fun j : D.active k => (D.sum E.diagram).levelSupport k (e.symm j)) =
      D.levelSupport k :=
    funext fun j => congrArg DirectedWall.support (hwall j)
  have hprod (s : AdmissiblePLPath y z) :
      ∃ (y' z' : WallComplement (D.levelSupport k)) (s' : AdmissiblePLPath y' z'),
        y'.val = y.val ∧ z'.val = z.val ∧
        D.levelPathProduct k s' = (D.sum E.diagram).levelPathProduct k s := by
    let p_res := (WallComplement.restrictPrefunctor ((D.sum E.diagram).levelSupport k)
      e.symm).mapPath s
    have hcomm_res : ∀ a b : D.active k,
        affineSpan ℝ ((D.sum E.diagram).levelSupport k (e.symm a)) =
          affineSpan ℝ ((D.sum E.diagram).levelSupport k (e.symm b)) →
        Commute (CompletedGroup.projection k (D.wall a).label)
          (CompletedGroup.projection k (D.wall b).label) := fun a b hab => by
      rw [congrFun hW a, congrFun hW b] at hab
      exact D.commute_projection_of_affineSpan_eq k a b hab
    obtain ⟨y', z', s', hcomm', hy', hz', -, hs'⟩ := exists_admissiblePLPath_of_eq_walls hW
      (fun j : D.active k => h.realCharacter (D.wall j).normal)
      (fun j : D.active k => CompletedGroup.projection k (D.wall j).label) hcomm_res p_res
    refine ⟨y', z', s', hy', hz', ?_⟩
    rw [levelPathProduct_def, hs', (D.sum E.diagram).levelPathProduct_def k s]
    exact s.wallPathProduct_restrict_congr
      (hcomm := (D.sum E.diagram).commute_projection_of_affineSpan_eq k)
      (hcomm' := hcomm_res) e.symm.injective
      (funext fun j => congrArg (fun W => h.realCharacter W.normal) (hwall j).symm)
      (funext fun j => congrArg (fun W => CompletedGroup.projection k W.label) (hwall j).symm)
      (fun j hj => (hj (e.symm.surjective j)).elim)
  obtain ⟨y₁, z₁, q', hy₁, hz₁, hq'⟩ := hprod q
  obtain ⟨y₂, z₂, r', hy₂, hz₂, hr'⟩ := hprod r
  have hy : y₁ = y₂ := WallComplement.ext (hy₁.trans hy₂.symm)
  have hz : z₁ = z₂ := WallComplement.ext (hz₁.trans hz₂.symm)
  subst hy hz
  rw [← hq', ← hr']
  exact hk.levelPathProduct_eq q' r'

private theorem sum_active_sum_eq_sum_jointCorrectionIndex
    {M : Type*} [AddCommMonoid M]
    [Fintype ↑((D.sum E.diagram).active (k + 1))]
    [Fintype (D.JointCorrectionIndex fun j => A.pathPrefunctor.mapPath (p j))]
    (f : ↑((D.sum E.diagram).active (k + 1)) → M)
    (hf : ∀ i (hj : Sum.inl i ∈ (D.sum E.diagram).active (k + 1)), f ⟨Sum.inl i, hj⟩ = 0) :
    ∑ j, f j =
      ∑ a, f ⟨Sum.inr a, (D.inr_mem_active_sum E.diagram (k + 1) a).mpr
        ((E.mem_active a (k + 1)).mpr le_rfl)⟩ := by
  classical
  let g : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j)) →
      ↑((D.sum E.diagram).active (k + 1)) :=
    fun a => ⟨Sum.inr a, (D.inr_mem_active_sum E.diagram (k + 1) a).mpr
      ((E.mem_active a (k + 1)).mpr le_rfl)⟩
  have hginj : Function.Injective g := fun _ _ hab => Sum.inr.inj (congrArg Subtype.val hab)
  symm
  rw [← Finset.sum_image (g := g) (fun _ _ _ _ hab => hginj hab)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  rcases j with ⟨jval, hjact⟩
  rcases jval with i | a
  · exact hf i hjact
  · exfalso
    exact hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Subtype.ext rfl⟩)

open Classical in
private theorem coe_correctionCrossingSum_summand
    {y₀ y₁ : WallComplement ((D.sum E.diagram).levelSupport (k + 1))} (e : y₀ ⟶ y₁)
    (a : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j))) :
    let g_a : ↑((D.sum E.diagram).active (k + 1)) :=
      ⟨Sum.inr a, (D.inr_mem_active_sum E.diagram (k + 1) a).mpr
        ((E.mem_active a (k + 1)).mpr le_rfl)⟩
    (if ∃ t, (g_a, t) ∈ y₀.crossings y₁ then
      WallComplement.crossingExponent
        ((h.realCharacter ((D.sum E.diagram).wall (Sum.inr a)).normal) (y₁.val - y₀.val))
    else 0) =
      -(if (segment ℝ y₀.val y₁.val ∩
          ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).carrier).Nonempty then
        (((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).orientation.evalSign
          (fun _ => y₁.val - y₀.val) : ℤ)
      else 0) := by
  intro g_a
  have hsupp : ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).carrier =
      (D.sum E.diagram).levelSupport (k + 1) g_a := by
    simp [DirectedDiagram.levelSupport, g_a, sum_wall_inr]
  have hne : (∃ t, (g_a, t) ∈ y₀.crossings y₁) ↔
      (segment ℝ y₀.val y₁.val ∩
        ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).carrier).Nonempty := by
    simp only [WallComplement.mem_crossings, segment_eq_image_lineMap, hsupp, g_a]
    exact ⟨fun ⟨t, ht, hz⟩ => ⟨_, ⟨t, ht, rfl⟩, hz⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, hz⟩ => ⟨t, ht, hz⟩⟩
  by_cases hc : ∃ t, (g_a, t) ∈ y₀.crossings y₁
  · obtain ⟨t, ht⟩ := hc
    have hne' := hne.mp ⟨t, ht⟩
    have hdir : (h.realCharacter (E.diagram.wall a).normal).ker ≤
        (affineSpan ℝ ((D.sum E.diagram).levelSupport (k + 1) g_a)).direction := by
      rw [DirectedDiagram.levelSupport, show (g_a : ι ⊕ _) = Sum.inr a from rfl,
        sum_wall_inr, (E.diagram.wall a).direction_support]
    have hnz := e.down.apply_sub_ne_zero_of_mem_crossings ht hdir
    have hnorm : h.realCharacter ((D.sum E.diagram).wall (Sum.inr a)).normal =
        h.realCharacter (E.diagram.wall a).normal :=
      congrArg (fun W => h.realCharacter W.normal) (sum_wall_inr D E.diagram a)
    have hc' : ∃ t, (g_a, t) ∈ y₀.crossings y₁ := ⟨t, ht⟩
    simp only [hc', ↓reduceIte, hne', hnorm, crossingExponent_eq_neg_sign hnz,
      E.sign_normal a (y₁.val - y₀.val)]
  · have hne' : ¬ (segment ℝ y₀.val y₁.val ∩
        ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).carrier).Nonempty :=
      fun h => hc (hne.mpr h)
    simp only [hc, hne', ↓reduceIte, neg_zero]

private theorem coe_correctionCrossingSum_toPath_eq_neg_intersectionPairing
    (hs : (D.sum E.diagram).active k ⊆ Set.range Sum.inl)
    {y₀ y₁ : WallComplement ((D.sum E.diagram).levelSupport (k + 1))} (e : y₀ ⟶ y₁) :
    ((D.sum E.diagram).correctionCrossingSum hs e.toPath : d.truncatedLie ℒℚ (k + 1)) =
      -OrientedCell.intersectionPairing (R := ℚ) ![y₀.val, y₁.val] E.presentation := by
  classical
  let := Fintype.ofFinite ((D.sum E.diagram).active (k + 1))
  let := Fintype.ofFinite (D.JointCorrectionIndex fun j => A.pathPrefunctor.mapPath (p j))
  rw [coe_correctionCrossingSum, Quiver.Hom.wallCrossingSum_toPath]
  rw [E.sum_active_sum_eq_sum_jointCorrectionIndex _ fun i hj => by
    have hnot : (⟨Sum.inl i, hj⟩ : ↑((D.sum E.diagram).active (k + 1))) ∉
        (Subtype.val ⁻¹' Set.range Sum.inl)ᶜ := by simp
    simp [hnot]]
  rw [E.presentation_def, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let g_a : ↑((D.sum E.diagram).active (k + 1)) :=
    ⟨Sum.inr a, (D.inr_mem_active_sum E.diagram (k + 1) a).mpr
      ((E.mem_active a (k + 1)).mpr le_rfl)⟩
  have hnotmem : g_a ∈ (Subtype.val ⁻¹' Set.range Sum.inl)ᶜ := by simp [g_a]
  rw [Set.indicator_of_mem hnotmem]
  dsimp only [Function.comp]
  have hlabel : BCHGroup.log (CompletedGroup.projection (k + 1)
      ((D.sum E.diagram).wall ↑g_a).label) =
      (BCHGroup.log (CompletedGroup.projection (k + 1) (E.diagram.wall a).label) :
        d.truncatedLie ℒℚ (k + 1)) :=
    congrArg (fun x => BCHGroup.log (CompletedGroup.projection (k + 1) x.label))
      (sum_wall_inr D E.diagram a)
  erw [hlabel]
  simp only [OrientedCell.intersectionPairing_single, OrientedCell.intersectionIndex_pair]
  erw [← neg_smul]
  exact congrArg (· • _) (E.coe_correctionCrossingSum_summand e a)

/-- Along any admissible path for `D.sum E.diagram`, the correction crossing sum is the
negative intersection pairing with `E.presentation`. -/
theorem coe_correctionCrossingSum_eq_neg_addWeightOfEPs_intersectionPairing
    (hs : (D.sum E.diagram).active k ⊆ Set.range Sum.inl)
    {y₀ y₁ : WallComplement ((D.sum E.diagram).levelSupport (k + 1))}
    (q : AdmissiblePLPath y₀ y₁) :
    ((D.sum E.diagram).correctionCrossingSum hs q : d.truncatedLie ℒℚ (k + 1)) =
      -q.addWeightOfEPs (fun a b =>
        OrientedCell.intersectionPairing (R := ℚ) ![a.val, b.val] E.presentation) := by
  induction q with
  | nil => simp [correctionCrossingSum_nil, Quiver.Path.addWeightOfEPs_nil]
  | @cons u v q e ih =>
    have hcomp : q.cons e = q.comp e.toPath := (rfl)
    rw [hcomp, correctionCrossingSum_comp, LieSubmodule.coe_add, ih,
      E.coe_correctionCrossingSum_toPath_eq_neg_intersectionPairing hs e,
      Quiver.Path.addWeightOfEPs_comp]
    simp only [Quiver.Hom.toPath, Quiver.Path.addWeightOfEPs_cons,
      Quiver.Path.addWeightOfEPs_nil, zero_add]
    abel

/-- Pushing `E.presentation - mapRange subtype (T.defectPresentation ...)` down to polyhedral
cochains gives `E.cochain - map subtype T.defectCochain`. -/
theorem ofFinsupp_presentation_sub_defectPresentation
    (T : ChamberTrivialization A)
    (σ_wall : C.walls → OrientedCell h 1) (hσ_wall : ∀ Q, (σ_wall Q).carrier = (Q : Set V)) :
    PolyhedralCochain.ofFinsupp (R := ℚ)
        (E.presentation -
          Finsupp.mapRange.linearMap (K).toSubmodule.subtype
            (T.defectPresentation σ_wall hσ_wall)) =
      E.cochain - PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain := by
  rw [map_sub, E.ofFinsupp_presentation, ← PolyhedralCochain.map_ofFinsupp,
    T.defectCochain_eq_ofFinsupp σ_wall hσ_wall]

private def restrictSumInlEquiv :
    D.active (k + 1) ≃ ((D.sum E.diagram).restrict (Set.range Sum.inl)).active (k + 1) where
  toFun j := ⟨⟨Sum.inl j.val, j.val, rfl⟩, by
    simp only [active_restrict, mem_preimage, inl_mem_active_sum, j.property]⟩
  invFun
    | ⟨⟨Sum.inl i, _⟩, hj⟩ => ⟨i, by simpa [active_restrict, inl_mem_active_sum] using hj⟩
    | ⟨⟨Sum.inr _, hi⟩, _⟩ => False.elim <| by rcases hi with ⟨_, h⟩; cases h
  left_inv _ := rfl
  right_inv
    | ⟨⟨Sum.inl _, _⟩, _⟩ => rfl
    | ⟨⟨Sum.inr _, hi⟩, _⟩ => False.elim <| by rcases hi with ⟨_, h⟩; cases h

private theorem restrict_sum_inl_levelPathProduct_eq
    {y : WallComplement ((D.sum E.diagram).levelSupport (k + 1))} (q : AdmissiblePLPath y y)
    {x₀ : WallComplement (fun Q : C.walls => (Q : Set V))} (r : AdmissiblePLPath x₀ x₀)
    (hqr : q.vertices.map WallComplement.val = r.vertices.map WallComplement.val) :
    ((D.sum E.diagram).restrict (Set.range Sum.inl)).levelPathProduct (k + 1)
        (((D.sum E.diagram).restrictLevelPath (Set.range Sum.inl) (k + 1)).mapPath q) =
      D.levelPathProduct (k + 1) (A.pathPrefunctor.mapPath r) := by
  let e_inl := E.restrictSumInlEquiv
  have hwall (j : D.active (k + 1)) :
      ((D.sum E.diagram).restrict (Set.range Sum.inl)).wall (e_inl j) = D.wall j := by
    rw [restrict_wall]
    exact D.sum_wall_inl E.diagram j.val
  have hW : (fun j : D.active (k + 1) =>
      ((D.sum E.diagram).restrict (Set.range Sum.inl)).levelSupport (k + 1) (e_inl j)) =
      D.levelSupport (k + 1) :=
    funext fun j => congrArg DirectedWall.support (hwall j)
  let q_res := ((D.sum E.diagram).restrictLevelPath (Set.range Sum.inl) (k + 1)).mapPath q
  let q_raw := (WallComplement.restrictPrefunctor
    (((D.sum E.diagram).restrict (Set.range Sum.inl)).levelSupport (k + 1)) e_inl).mapPath q_res
  have hcomm_res : ∀ a b : D.active (k + 1),
      affineSpan ℝ (((D.sum E.diagram).restrict (Set.range Sum.inl)).levelSupport (k + 1)
          (e_inl a)) =
        affineSpan ℝ (((D.sum E.diagram).restrict (Set.range Sum.inl)).levelSupport (k + 1)
          (e_inl b)) →
      Commute (CompletedGroup.projection (k + 1) (D.wall a).label)
        (CompletedGroup.projection (k + 1) (D.wall b).label) := fun a b hab => by
    rw [congrFun hW a, congrFun hW b] at hab
    exact D.commute_projection_of_affineSpan_eq (k + 1) a b hab
  obtain ⟨_, _, q_D, hcomm', -, -, hqD_verts, hqD_prod⟩ :=
    exists_admissiblePLPath_of_eq_walls hW
      (fun j : D.active (k + 1) => h.realCharacter (D.wall j).normal)
      (fun j : D.active (k + 1) => CompletedGroup.projection (k + 1) (D.wall j).label)
      hcomm_res q_raw
  have hprod_res :
      ((D.sum E.diagram).restrict (Set.range Sum.inl)).levelPathProduct (k + 1) q_res =
        D.levelPathProduct (k + 1) q_D := by
    rw [levelPathProduct_def, levelPathProduct_def, hqD_prod]
    symm
    have hcomm :=
      ((D.sum E.diagram).restrict (Set.range Sum.inl)).commute_projection_of_affineSpan_eq (k + 1)
    exact q_res.wallPathProduct_restrict_congr
      (hcomm := hcomm) (hcomm' := hcomm_res) e_inl.injective
      (funext fun j => congrArg (fun W => h.realCharacter W.normal) (hwall j).symm)
      (funext fun j => congrArg (fun W => CompletedGroup.projection (k + 1) W.label) (hwall j).symm)
      (fun j hj => (hj (e_inl.surjective j)).elim)
  have hv_qD : q_D.vertices.map WallComplement.val =
      (A.pathPrefunctor.mapPath r).vertices.map WallComplement.val := by
    rw [hqD_verts, Quiver.Path.vertices_map_val_wallCoverPrefunctor _ _ r]
    simpa only [q_raw, q_res, Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
      restrictLevelPath_obj_val] using hqr
  rw [hprod_res, levelPathProduct_def, levelPathProduct_def]
  exact wallPathProduct_eq_of_vertices_map_val_eq _ _ _ q_D _ hv_qD

/-- The loop obstruction of `D.sum E.diagram` along a closed loop whose vertices come from an
adapted-complex loop equals the negative intersection pairing with `E.presentation - A_k`. -/
theorem coe_loopObstruction_sum_eq_neg_addWeightOfEPs_sub
    (T : ChamberTrivialization A) (hk : D.IsLevelConsistent k)
    (σ_wall : C.walls → OrientedCell h 1) (hσ_wall : ∀ Q, (σ_wall Q).carrier = (Q : Set V))
    {y : WallComplement ((D.sum E.diagram).levelSupport (k + 1))} (q : AdmissiblePLPath y y)
    {x₀ : WallComplement (fun Q : C.walls => (Q : Set V))} (r : AdmissiblePLPath x₀ x₀)
    (hqr : q.vertices.map WallComplement.val = r.vertices.map WallComplement.val) :
    ((D.sum E.diagram).loopObstruction (E.isLevelConsistent_sum hk) q :
        d.truncatedLie ℒℚ (k + 1)) =
      -q.addWeightOfEPs (fun a b =>
        OrientedCell.intersectionPairing (R := ℚ) ![a.val, b.val]
          (E.presentation -
            Finsupp.mapRange.linearMap (K).toSubmodule.subtype
              (T.defectPresentation σ_wall hσ_wall))) := by
  have hs := E.active_sum_subset_range_inl le_rfl
  have hsplit := (D.sum E.diagram).loopObstruction_eq_correctionCrossingSum_add_restrict
    hs (E.isLevelConsistent_sum hk) q
  have hcoe : ((D.sum E.diagram).loopObstruction (E.isLevelConsistent_sum hk) q :
      d.truncatedLie ℒℚ (k + 1)) =
      ((D.sum E.diagram).correctionCrossingSum hs q : d.truncatedLie ℒℚ (k + 1)) +
        (((D.sum E.diagram).restrict (Set.range Sum.inl)).loopObstruction
          (((D.sum E.diagram).isLevelConsistent_restrict_iff hs).mpr (E.isLevelConsistent_sum hk))
          (((D.sum E.diagram).restrictLevelPath (Set.range Sum.inl) (k + 1)).mapPath q) :
          d.truncatedLie ℒℚ (k + 1)) := by
    rw [hsplit, LieSubmodule.coe_add]
  have hdefect : (((D.sum E.diagram).restrict (Set.range Sum.inl)).loopObstruction
      (((D.sum E.diagram).isLevelConsistent_restrict_iff hs).mpr (E.isLevelConsistent_sum hk))
      (((D.sum E.diagram).restrictLevelPath (Set.range Sum.inl) (k + 1)).mapPath q) :
        d.truncatedLie ℒℚ (k + 1)) =
      q.addWeightOfEPs (fun a b =>
        OrientedCell.intersectionPairing (R := ℚ) ![a.val, b.val]
          (Finsupp.mapRange.linearMap (K).toSubmodule.subtype
            (T.defectPresentation σ_wall hσ_wall))) := by
    have hsub_coe (z : K) :
        (z : d.truncatedLie ℒℚ (k + 1)) = (K).toSubmodule.subtype.toAddMonoidHom z := rfl
    rw [coe_loopObstruction, E.restrict_sum_inl_levelPathProduct_eq q r hqr,
      ← A.pathProduct_def r, ← T.coe_logPathDefect_loop r,
      T.logPathDefect_eq_addWeightOfEPs_intersectionPairing r σ_wall hσ_wall, hsub_coe,
      addWeightOfEPs_map r (K).toSubmodule.subtype.toAddMonoidHom]
    have hcomp (a b : V) :
        (K).toSubmodule.subtype.toAddMonoidHom
            (OrientedCell.intersectionPairing (R := ℚ) ![a, b]
              (T.defectPresentation σ_wall hσ_wall)) =
          OrientedCell.intersectionPairing (R := ℚ) ![a, b]
            (Finsupp.mapRange.linearMap (K).toSubmodule.subtype
              (T.defectPresentation σ_wall hσ_wall)) :=
      (LinearMap.congr_fun
        (OrientedCell.intersectionPairing_comp_mapRange (R := ℚ)
          (K).toSubmodule.subtype ![a, b])
        (T.defectPresentation σ_wall hσ_wall)).symm
    have hsame := addWeightOfEPs_eq_of_vertices_map_val_eq
      (fun a b => OrientedCell.intersectionPairing (R := ℚ) ![a, b]
        (Finsupp.mapRange.linearMap (K).toSubmodule.subtype
          (T.defectPresentation σ_wall hσ_wall))) q r hqr
    rw [hsame]
    exact congrArg (r.addWeightOfEPs ·) (funext fun a => funext fun b => hcomp a.val b.val)
  rw [hcoe, E.coe_correctionCrossingSum_eq_neg_addWeightOfEPs_intersectionPairing hs q, hdefect]
  simp only [map_sub]
  rw [← sub_eq_neg_add, ← neg_sub, addWeightOfEPs_sub]

/-- When the joint loop cochain matches `d(T.defectCochain)`, `E.cochain - A_k` is closed. -/
theorem coboundary_sub_defectCochain_eq_zero (T : ChamberTrivialization A)
    (hzeta : D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ =
      PolyhedralCochain.coboundary
        (PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain)) :
    PolyhedralCochain.coboundary
      (E.cochain - PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain) = 0 := by
  have hd : PolyhedralCochain.coboundary
      (D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ) = 0 := by
    rw [hzeta, PolyhedralCochain.coboundary_coboundary]
  rw [map_sub, E.coboundary_cochain hd, hzeta, sub_self]

/-- When `E.cochain - A_k` is closed, it is the coboundary of a `0`-cochain. -/
theorem exists_coboundary_eq_sub_defectCochain (T : ChamberTrivialization A)
    (hzeta : D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ =
      PolyhedralCochain.coboundary
        (PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain)) :
    ∃ c₀ : PolyhedralCochain ℚ h (d.truncatedLie ℒℚ (k + 1)) 0,
      PolyhedralCochain.coboundary c₀ =
        E.cochain - PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain :=
  (PolyhedralCochain.coboundary_eq_zero_iff_exists_coboundary _).mp
    (E.coboundary_sub_defectCochain_eq_zero T hzeta)

end

end JointSweepCorrection

namespace ChamberTrivialization

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "K" => LieHom.ker (PositiveDegrees.truncationMap d ℒℚ (Nat.le_succ k))

/-- Existence of swept correction walls realizing `ζ_k = d E.cochain = d A_k` and exactness of
`E.cochain - A_k` as the coboundary of a `0`-cochain. -/
theorem exists_jointSweepCorrection_coboundary_eq [Module.Free ℤ Γ]
    {C : FinitePolyhedralComplex h} {A : D.IsAdapted (k + 1) C}
    (T : ChamberTrivialization A) (hk : D.IsLevelConsistent k)
    (σ : C.joints → OrientedCell h 2) (hσ : ∀ j : C.joints, (σ j).carrier = (j : Set V))
    (q : C.joints → V) (hq : ∀ j : C.joints, q j ∈ intrinsicInterior ℝ (j : Set V))
    (U : C.joints → Submodule ℝ V)
    (hU : ∀ j : C.joints, IsCompl (affineSpan ℝ (j : Set V)).direction (U j))
    (hfull : ∀ n : Γ, d.degree n = (k + 1 : ℕ) → ∀ j : D.active (k + 1),
      homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n
          (BCHGroup.log (CompletedGroup.projection (k + 1) (D.wall j).label)) ≠ 0 →
        ∃ b, D.levelSupport (k + 1) j = {v | D.levelNormal (k + 1) j v = b}) :
    ∃ (s : C.joints → Affine.Triangle ℝ V)
      (x : C.joints → WallComplement (fun Q : C.walls => (Q : Set V)))
      (p : ∀ j : C.joints, AdmissiblePLPath (x j) (x j))
      (E : D.JointSweepCorrection (fun j => A.pathPrefunctor.mapPath (p j)) σ),
      (∀ j : C.joints,
        0 < (σ j).orientation.someVector (fun a : Fin 2 => (s j).points a.succ - (s j).points 0) ∧
        (s j).centroid = q j ∧
        vectorSpan ℝ (range (s j).points) = U j ∧
        convexHull ℝ (range (s j).points) ∩ (C.codimensionGE 2).support = {q j} ∧
        Disjoint (convexHull ℝ (range (s j).points)) (intrinsicFrontier ℝ (j : Set V)) ∧
        (p j).vertices.map WallComplement.val =
          [(s j).points 0, (s j).points 1, (s j).points 2, (s j).points 0]) ∧
      PolyhedralCochain.coboundary E.cochain =
        D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ ∧
      D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ =
        PolyhedralCochain.coboundary
          (PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain) ∧
      PolyhedralCochain.coboundary
        (E.cochain - PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain) = 0 ∧
      ∃ c₀ : PolyhedralCochain ℚ h (d.truncatedLie ℒℚ (k + 1)) 0,
        PolyhedralCochain.coboundary c₀ =
          E.cochain - PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain := by
  obtain ⟨ε, hε, hsmall⟩ := T.exists_radius_coboundary_defectCochain_eq σ hσ q hq
  obtain ⟨s, x, p, hgeom, ⟨E⟩⟩ :=
    A.exists_jointSweepCorrection hk σ hσ q hq U hU ε hε hfull
  have hint : ∀ j : C.joints, q j ∈ (s j).interior := fun j =>
    (hgeom j).2.1 ▸ (s j).centroid_mem_interior
  have hcomp : ∀ j : C.joints,
      IsCompl (affineSpan ℝ (j : Set V)).direction (vectorSpan ℝ (range (s j).points)) :=
    fun j => (hgeom j).2.2.1.symm ▸ hU j
  obtain ⟨-, hzeta, hd⟩ := hsmall s x p
    (fun j => (hgeom j).1) hint hcomp (fun j => (hgeom j).2.2.2.1)
    (fun j => (hgeom j).2.2.2.2.2.2)
  exact ⟨s, x, p, E, fun j =>
    ⟨(hgeom j).1, (hgeom j).2.1, (hgeom j).2.2.1, (hgeom j).2.2.2.2.1,
      (hgeom j).2.2.2.2.2.1, (hgeom j).2.2.2.2.2.2⟩,
    E.coboundary_cochain hd, hzeta, E.coboundary_sub_defectCochain_eq_zero T hzeta,
    E.exists_coboundary_eq_sub_defectCochain T hzeta⟩

end ChamberTrivialization

end

end DirectedDiagram

end TauCeti

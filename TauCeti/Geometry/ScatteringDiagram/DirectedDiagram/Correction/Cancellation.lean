/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Meridian
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.DefectCochain.Coboundary
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Homotopy
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Sum
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Cancellation of joint loop obstructions by swept walls

For a chamber-trivialized adapted diagram at order `k`, a family of swept correction walls
`E : D.JointSweepCorrection ...` has cochain coboundary equal to the joint loop cochain `ζ_k`.
Together with `ζ_k = d A_k`, the difference `E.cochain - A_k` is a `1`-cocycle, hence the
coboundary of a `0`-cochain, and its oriented presentation computes the loop obstruction of the
corrected diagram `D.sum E.diagram`.

This is the cancellation step of the order-by-order completion argument of T. Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6, and of
Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Appendix C.1.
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

/-- Below order `k + 1`, every active wall of `D.sum E.diagram` comes from `D`. -/
theorem active_sum_subset_range_inl {l : ℕ} (hl : l ≤ k) :
    (D.sum E.diagram).active l ⊆ Set.range Sum.inl := by
  rintro (i | a) ha
  · exact ⟨i, rfl⟩
  · rw [inr_mem_active_sum, E.mem_active] at ha
    omega

/-- Adding the order-`(k + 1)` swept correction walls preserves consistency up to order `k`. -/
theorem isLevelConsistent_sum (hk : D.IsLevelConsistent k) :
    (D.sum E.diagram).IsLevelConsistent k :=
  hk.sum <| Set.eq_empty_iff_forall_notMem.mpr fun a ha => by
    rw [E.mem_active] at ha
    omega

/-- A swept correction index, as an active index of `D.sum E.diagram` at order `k + 1`. -/
private def activeInr (a : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j))) :
    ↑((D.sum E.diagram).active (k + 1)) :=
  ⟨Sum.inr a, (D.inr_mem_active_sum E.diagram (k + 1) a).mpr
    ((E.mem_active a (k + 1)).mpr le_rfl)⟩

private theorem coe_activeInr
    (a : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j))) :
    (E.activeInr a : ι ⊕ D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j))) =
      Sum.inr a :=
  rfl

private theorem sum_active_sum_eq_sum_jointCorrectionIndex
    {M : Type*} [AddCommMonoid M]
    [Fintype ↑((D.sum E.diagram).active (k + 1))]
    [Fintype (D.JointCorrectionIndex fun j => A.pathPrefunctor.mapPath (p j))]
    (f : ↑((D.sum E.diagram).active (k + 1)) → M)
    (hf : ∀ i (hj : Sum.inl i ∈ (D.sum E.diagram).active (k + 1)), f ⟨Sum.inl i, hj⟩ = 0) :
    ∑ j, f j = ∑ a, f (E.activeInr a) := by
  classical
  have hginj : Function.Injective E.activeInr := fun a b hab =>
    Sum.inr_injective (by simpa only [coe_activeInr] using congrArg Subtype.val hab)
  symm
  rw [← Finset.sum_image (g := E.activeInr) (fun _ _ _ _ hab => hginj hab)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  rcases j with ⟨jval, hjact⟩
  rcases jval with i | a
  · exact hf i hjact
  · exfalso
    exact hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Subtype.ext (E.coe_activeInr a)⟩)

open Classical in
private theorem coe_correctionCrossingSum_summand
    {y₀ y₁ : WallComplement ((D.sum E.diagram).levelSupport (k + 1))} (e : y₀ ⟶ y₁)
    (a : D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j))) :
    (if ∃ t, (E.activeInr a, t) ∈ y₀.crossings y₁ then
      WallComplement.crossingExponent
        ((h.realCharacter (E.diagram.wall a).normal) (y₁.val - y₀.val))
    else 0) =
      -(if (segment ℝ y₀.val y₁.val ∩
          ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).carrier).Nonempty then
        (((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).orientation.evalSign
          (fun _ => y₁.val - y₀.val) : ℤ)
      else 0) := by
  have hsupp : ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).carrier =
      (D.sum E.diagram).levelSupport (k + 1) (E.activeInr a) := by
    simp [DirectedDiagram.levelSupport, coe_activeInr]
  have hne : (∃ t, (E.activeInr a, t) ∈ y₀.crossings y₁) ↔
      (segment ℝ y₀.val y₁.val ∩
        ((σ ↑a.snd).sweep (ρ ↑a.fst) (E.transverse a)).carrier).Nonempty := by
    simp only [WallComplement.mem_crossings, segment_eq_image_lineMap, hsupp]
    exact ⟨fun ⟨t, ht, hz⟩ => ⟨_, ⟨t, ht, rfl⟩, hz⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, hz⟩ => ⟨t, ht, hz⟩⟩
  by_cases hc : ∃ t, (E.activeInr a, t) ∈ y₀.crossings y₁
  · obtain ⟨t, ht⟩ := hc
    have hne' := hne.mp ⟨t, ht⟩
    have hdir : (h.realCharacter (E.diagram.wall a).normal).ker ≤
        (affineSpan ℝ ((D.sum E.diagram).levelSupport (k + 1) (E.activeInr a))).direction := by
      rw [DirectedDiagram.levelSupport, coe_activeInr, sum_wall_inr,
        (E.diagram.wall a).direction_support]
    have hnz := e.down.apply_sub_ne_zero_of_mem_crossings ht hdir
    have hc' : ∃ t, (E.activeInr a, t) ∈ y₀.crossings y₁ := ⟨t, ht⟩
    simp only [hc', ↓reduceIte, hne', WallComplement.crossingExponent_eq_neg_sign hnz,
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
  have hnotmem : E.activeInr a ∈ (Subtype.val ⁻¹' Set.range Sum.inl)ᶜ := by
    simp [coe_activeInr]
  rw [Set.indicator_of_mem hnotmem]
  dsimp only [Function.comp]
  simp only [coe_activeInr, sum_wall_inr, OrientedCell.intersectionPairing_single,
    OrientedCell.intersectionIndex_pair, E.coe_correctionCrossingSum_summand e a]
  exact neg_smul _ _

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
    have hcomp : q.cons e = q.comp e.toPath := (q.comp_toPath_eq_cons e).symm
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

private theorem restrict_sum_inl_levelPathProduct_eq
    {y : WallComplement ((D.sum E.diagram).levelSupport (k + 1))} (q : AdmissiblePLPath y y)
    {x₀ : WallComplement (fun Q : C.walls => (Q : Set V))} (r : AdmissiblePLPath x₀ x₀)
    (hqr : q.vertices.map WallComplement.val = r.vertices.map WallComplement.val) :
    ((D.sum E.diagram).restrict (Set.range Sum.inl)).levelPathProduct (k + 1)
        (((D.sum E.diagram).restrictLevelPath (Set.range Sum.inl) (k + 1)).mapPath q) =
      D.levelPathProduct (k + 1) (A.pathPrefunctor.mapPath r) := by
  let e := Equiv.ofInjective
    (Sum.inl : ι → ι ⊕ D.JointCorrectionIndex (fun j => A.pathPrefunctor.mapPath (p j)))
    Sum.inl_injective
  obtain ⟨_, _, q_D, -, -, hv, hprod⟩ := D.exists_levelPathProduct_eq_of_embedding
    (E := (D.sum E.diagram).restrict (Set.range Sum.inl)) e.toEmbedding
    (fun i => by rw [restrict_wall, Equiv.coe_toEmbedding, Equiv.ofInjective_apply, sum_wall_inl])
    (fun j _ => e.surjective j)
    (((D.sum E.diagram).restrictLevelPath (Set.range Sum.inl) (k + 1)).mapPath q)
  rw [← hprod, levelPathProduct_def, levelPathProduct_def]
  refine Quiver.Path.wallPathProduct_eq_of_map_vertices_eq _ _ _ q_D _ ?_
  rw [hv, Quiver.Path.vertices_map_val_wallCoverPrefunctor _ _ r]
  simpa only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
    restrictLevelPath_obj_val] using hqr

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
        (z : d.truncatedLie ℒℚ (k + 1)) = (K).toSubmodule.subtype.toAddMonoidHom z := by
      rw [LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply]
    rw [coe_loopObstruction, E.restrict_sum_inl_levelPathProduct_eq q r hqr,
      ← A.pathProduct_def r, ← T.coe_logPathDefect_loop r,
      T.logPathDefect_eq_addWeightOfEPs_intersectionPairing r σ_wall hσ_wall, hsub_coe,
      Quiver.Path.addWeightOfEPs, Quiver.Path.map_addWeight]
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
    have hsame := Quiver.Path.addWeightOfEPs_eq_of_map_vertices_eq
      (fun a b => OrientedCell.intersectionPairing (R := ℚ) ![a, b]
        (Finsupp.mapRange.linearMap (K).toSubmodule.subtype
          (T.defectPresentation σ_wall hσ_wall))) q r hqr
    rw [hsame]
    exact congrArg (r.addWeightOfEPs ·) (funext fun a => funext fun b => hcomp a.val b.val)
  rw [hcoe, E.coe_correctionCrossingSum_eq_neg_addWeightOfEPs_intersectionPairing hs q, hdefect]
  simp only [map_sub]
  rw [← sub_eq_neg_add, ← neg_sub, Quiver.Path.addWeightOfEPs_sub]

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
  choose hpos hcentroid hspan hball hcodim hfrontier hvert using hgeom
  have hint : ∀ j : C.joints, q j ∈ (s j).interior := fun j =>
    hcentroid j ▸ (s j).centroid_mem_interior
  have hcomp : ∀ j : C.joints,
      IsCompl (affineSpan ℝ (j : Set V)).direction (vectorSpan ℝ (range (s j).points)) :=
    fun j => (hspan j).symm ▸ hU j
  obtain ⟨-, hzeta, hd⟩ := hsmall s x p hpos hint hcomp hball hvert
  exact ⟨s, x, p, E, fun j =>
    ⟨hpos j, hcentroid j, hspan j, hcodim j, hfrontier j, hvert j⟩,
    E.coboundary_cochain hd, hzeta, E.coboundary_sub_defectCochain_eq_zero T hzeta,
    E.exists_coboundary_eq_sub_defectCochain T hzeta⟩

end ChamberTrivialization

end

end DirectedDiagram

end TauCeti

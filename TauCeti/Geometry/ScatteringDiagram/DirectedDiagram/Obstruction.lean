/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Log
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Joint
import TauCeti.Analysis.Convex.Polyhedron.Rational.Direction

/-!
# Loop obstructions for directed scattering diagrams

A loop at the next order of a consistent truncation has logarithm in the central
Lie kernel. In a homogeneous component for which only full hyperplane labels
contribute to the linear term, that term cancels around any loop. The remaining
brackets lie in the transverse joint submodule: a component tangent to the joint
vanishes, and a transverse component lies in the wall space normal to the swept
joint. Purely homogeneous labels of lower order have no linear contribution in
the correction order.

The linear and nonlinear decomposition follows Mandel, *Scattering diagrams,
theta functions, and refined tropical curve counts*, proof of Theorem 2.6, and
Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*, Appendix C.
Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Obstruction/Basic.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0, original copyright 2026 Mei contributors).
-/

public section

noncomputable section

open Set TauCeti.BCHGroup TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

universe u

variable {Γ : Type} {Λ R V ι : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  (D : DirectedDiagram (d := d) h H ι)

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))

section Successor

variable {k : ℕ} (hk : D.IsLevelConsistent k)
  {x : WallComplement (D.levelSupport (k + 1))} (p : AdmissiblePLPath x x)

/-- A loop at the successor of a consistent order has logarithm in the successive Lie kernel. -/
def loopObstruction : (d.truncationMap ℒℚ (Nat.le_succ k)).ker :=
  ⟨log (L := d.truncatedLie ℒℚ (k + 1)) (D.levelPathProduct (k + 1) p), by
    have ht := D.truncationMap_levelPathProduct (Nat.le_succ k) p
    have hone : truncationMap d ℒℚ (Nat.le_succ k) (D.levelPathProduct (k + 1) p) = 1 :=
      ht.trans ((D.isLevelConsistent_iff_levelPathProduct_eq_one k).mp hk _ _)
    exact LieHom.mem_ker.mpr ((log_truncationMap d ℒℚ (Nat.le_succ k) _).symm.trans
      ((congrArg (log (L := d.truncatedLie ℒℚ k)) hone).trans log_one))⟩

/-- The ambient value of the obstruction is the logarithm of loop transport. -/
@[simp]
theorem coe_loopObstruction :
    (D.loopObstruction hk p : d.truncatedLie ℒℚ (k + 1)) =
      log (L := d.truncatedLie ℒℚ (k + 1)) (D.levelPathProduct (k + 1) p) := (rfl)

/-- Loop obstructions of successor order are central in the Lie truncation. -/
theorem loopObstruction_mem_center :
    (D.loopObstruction hk p : d.truncatedLie ℒℚ (k + 1)) ∈
      LieAlgebra.center ℚ (d.truncatedLie ℒℚ (k + 1)) :=
  d.ker_truncationMap_succ_le_center ℒℚ k (D.loopObstruction hk p).property

/-- Reversing a loop negates its obstruction. -/
@[simp]
theorem loopObstruction_reverse : D.loopObstruction hk p.reverse = -D.loopObstruction hk p := by
  apply Subtype.ext
  simp only [coe_loopObstruction, LieSubmodule.coe_neg, levelPathProduct_reverse]
  exact log_inv (L := d.truncatedLie ℒℚ (k + 1)) _

/-- The obstruction vanishes exactly when the loop's transport is the identity. -/
@[simp]
theorem loopObstruction_eq_zero_iff :
    D.loopObstruction hk p = 0 ↔ D.levelPathProduct (k + 1) p = 1 := by
  rw [← Subtype.val_inj, coe_loopObstruction, ZeroMemClass.coe_zero,
    ← log_one (L := d.truncatedLie ℒℚ (k + 1))]
  exact (log (L := d.truncatedLie ℒℚ (k + 1))).injective.eq_iff

/-- In the successive central kernel, concatenating loops adds their obstructions. -/
@[simp]
theorem loopObstruction_comp (q : AdmissiblePLPath x x) :
    D.loopObstruction hk (p.comp q) = D.loopObstruction hk p + D.loopObstruction hk q := by
  let a : BCHGroup (d.truncatedLie ℒℚ (k + 1)) := D.levelPathProduct (k + 1) p
  have hp : a ∈ (truncationMap d ℒℚ (Nat.le_succ k)).ker :=
    (mem_ker_truncationMap_iff d ℒℚ (Nat.le_succ k)).mpr (D.loopObstruction hk p).property
  apply Subtype.ext
  simp only [coe_loopObstruction, LieSubmodule.coe_add, D.levelPathProduct_comp]
  exact (log_mul_of_right_mem_truncationMap_ker_succ d ℒℚ k
    (D.levelPathProduct (k + 1) q) hp).trans (add_comm _ _)

include hk in
/-- A nonzero homogeneous component of a loop logarithm at the successor of a
consistent order has exactly the newly retained degree.

Adapted from Mei's `degree_jointCorrectionIndex` in
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Family.lean` at the commit
cited above (Apache-2.0, copyright 2026 Mei contributors, original author Codex). -/
theorem degree_eq_succ_of_homogeneousComponent_log_levelPathProduct_ne_zero {n : Γ}
    (hn : homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n
      (log (L := d.truncatedLie ℒℚ (k + 1)) (D.levelPathProduct (k + 1) p)) ≠ 0) :
    d.degree n = (k + 1 : ℕ) := by
  have hp := (D.loopObstruction hk p).property
  have hdeg := d.degree_bounds_of_homogeneousComponent_ne_zero_of_mem_ker_truncationMap ℒℚ
    (Nat.le_succ k) hp (by simpa only [D.coe_loopObstruction] using hn)
  omega

end Successor

section Cochain

variable {J : Type*} [Fintype J] {k : ℕ}
  {x : J → WallComplement (D.levelSupport (k + 1))}
  (p : ∀ j, AdmissiblePLPath (x j) (x j))

/-- The degree component of a joint loop logarithm at order `k + 1`. -/
abbrev jointLoopComponent (j : J) (n : Γ) : d.truncatedLie ℒℚ (k + 1) :=
  homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n
    (BCHGroup.log (L := d.truncatedLie ℒℚ (k + 1)) (D.levelPathProduct (k + 1) (p j)))

variable (σ : J → OrientedCell h 2)

/-- The oriented joint cochain with coefficients given by the loop logarithms at order `k + 1`.
For positive meridians in the chosen orientations, these coefficients are the
joint obstructions. -/
def jointLoopCochain : PolyhedralCochain ℚ h (d.truncatedLie ℒℚ (k + 1)) 2 :=
  ∑ j, PolyhedralCochain.mk (σ j)
    (log (L := d.truncatedLie ℒℚ (k + 1)) (D.levelPathProduct (k + 1) (p j)))

/-- The joint cochain is the sum of its oriented joint generators. -/
theorem jointLoopCochain_def :
    D.jointLoopCochain p σ =
      ∑ j, PolyhedralCochain.mk (σ j)
        (log (L := d.truncatedLie ℒℚ (k + 1)) (D.levelPathProduct (k + 1) (p j))) := (rfl)

end Cochain

section Homogeneous

variable {k : ℕ} {x y : WallComplement (D.levelSupport k)}

local notation "θ" => (fun j : DirectedDiagram.active D k =>
  (projection k (DirectedWall.label (DirectedDiagram.wall D j)) :
    BCHGroup (PositiveDegrees.truncatedLie d ℒℚ k)))
local notation "Gₖ" => (PositiveDegrees.truncatedGrading d ℒℚ k)
local notation "Hₖ" => (DirectedWallSpaces.truncated (DirectedWallSpaces.restrictScalars ℚ H) d k)
local notation "levelLog" => (BCHGroup.log (L := PositiveDegrees.truncatedLie d ℒℚ k))

/-- If the crossed normals annihilate a set of tangent vectors, the nonlinear remainder of
the logarithm of transport lies in the transverse joint submodule for that tangent set. -/
theorem log_levelPathProduct_sub_wallCrossingSum_mem (p : AdmissiblePLPath x y)
    (U : Submodule ℝ V) (hnormal : ∀ S ∈ p.signedCrossingEvents (D.levelNormal k),
      ∀ a ∈ S, U ≤ (D.levelNormal k a.1).ker) :
    levelLog (D.levelPathProduct k p) - p.wallCrossingSum (D.levelNormal k) (levelLog ∘ θ) ∈
      (Hₖ).transverseJointSubmodule (i ⁻¹' (U : Set V)) := by
  let W : Set Λ := i ⁻¹' (U : Set V)
  have hlabel (S : Finset (D.active k × ℤ))
      (hS : S ∈ p.signedCrossingEvents (D.levelNormal k))
      (a : D.active k × ℤ) (ha : a ∈ S) : θ a.1 ∈ ((Hₖ).jointSubalgebra W).bchSubgroup := by
    have hm (v : Λ) (hv : v ∈ W) : (D.wall a.1).normal v = 0 := by
      simpa only [LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero] using
        hnormal S hS a ha hv
    exact LieSubalgebra.mem_bchSubgroup.mpr
      ((Hₖ).raySubmodule_le_jointSubalgebra W (D.wall a.1).ray hm
        ((DirectedWallSpaces.mem_wallGroup_iff.mp (D.wall a.1).label_mem) k))
  have hp : (D.levelPathProduct k p : BCHGroup (d.truncatedLie ℒℚ k)) =
      p.wallPathProduct (G := BCHGroup (d.truncatedLie ℒℚ k)) (D.levelNormal k) θ
        (D.commute_projection_of_affineSpan_eq k) := D.levelPathProduct_def k p
  have hmem := p.log_wallPathProduct_sub_wallCrossingSum_mem (L := d.truncatedLie ℒℚ k)
    (D.levelNormal k) θ (D.commute_projection_of_affineSpan_eq k) ((Hₖ).jointSubalgebra W) _
    (fun _ hx _ hy => (Hₖ).lie_mem_transverseJointSubmodule hx hy) hlabel
  exact hp.symm ▸ hmem

/-- The degree component of a loop logarithm equals that of its nonlinear remainder
when the only nonzero degree components of the labels are on full affine hyperplanes. -/
theorem homogeneousComponent_log_levelPathProduct_eq_homogeneousComponent_sub_wallCrossingSum
    (p : AdmissiblePLPath x x) (n : Γ)
    (hfull : ∀ j : D.active k, homogeneousComponent Gₖ n (levelLog (θ j)) ≠ 0 →
      ∃ b, D.levelSupport k j = {v | (D.levelNormal k) j v = b}) :
    homogeneousComponent Gₖ n (levelLog (D.levelPathProduct k p)) =
      homogeneousComponent Gₖ n (levelLog (D.levelPathProduct k p) -
        p.wallCrossingSum (D.levelNormal k) (levelLog ∘ θ)) := by
  let f := (homogeneousComponent Gₖ n).toAddMonoidHom
  have hc : f (p.wallCrossingSum (D.levelNormal k) (levelLog ∘ θ)) = 0 := by
    rw [f.map_wallCrossingSum]
    exact p.wallCrossingSum_loop_eq_zero (D.levelNormal k) _ hfull
  rw [map_sub]
  exact (sub_eq_self.mpr hc).symm

/-- At the correction order a nonzero homogeneous label component must come from a full
hyperplane if every other active wall has a pure logarithm of strictly lower order. -/
theorem exists_levelSupport_eq_levelSet_of_homogeneousComponent_ne_zero
    (initial : Set ι)
    (hfull : ∀ j ∈ initial, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (hpure : ∀ j : D.active k, j.val ∉ initial →
      ∃ m : Γ, d.degree m < k ∧ ∃ a ∈ ℒ m, (D.wall j).label = d.expToCompletion ℒℚ a)
    {n : Γ} (hn : d.degree n = k) {j : D.active k}
    (hj : homogeneousComponent Gₖ n (levelLog (θ j)) ≠ 0) :
    ∃ b, D.levelSupport k j = {v | (D.levelNormal k) j v = b} := by
  by_cases hi : j.val ∈ initial
  · exact hfull j hi
  · obtain ⟨m, hm, a, ha, he⟩ := hpure j hi
    have hmn : m ≠ n := by
      rintro rfl
      omega
    have hmem : (d.degreeIdeal ℒℚ k).mkQ a ∈ Gₖ m :=
      (d.mem_truncatedGrading_iff ℒℚ).mpr ⟨a, ha, rfl⟩
    exfalso
    apply hj
    simpa only [he, PositiveDegrees.projection_expToCompletion, log_exp] using
      homogeneousComponent_apply_of_mem_ne Gₖ hmem hmn

variable {x : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x x)
  {n : Γ}
  (hfull : ∀ j : D.active k,
    homogeneousComponent (d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k) n
      (log (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)
        (projection k (D.wall j).label)) ≠ 0 →
    ∃ b, D.levelSupport k j = {v | h.realCharacter (D.wall j).normal v = b})

include hfull in
/-- The degree component of a loop logarithm vanishes when its direction lies in a
real subspace annihilated by all crossed normals and its linear term comes from full
hyperplanes. -/
theorem homogeneousComponent_log_levelPathProduct_eq_zero_of_direction_mem
    (U : Submodule ℝ V) (hnormal : ∀ S ∈ p.signedCrossingEvents (D.levelNormal k),
      ∀ a ∈ S, U ≤ (D.levelNormal k a.1).ker) (hn : i (ρ n) ∈ U) :
    homogeneousComponent Gₖ n (levelLog (D.levelPathProduct k p)) = 0 := by
  rw [D.homogeneousComponent_log_levelPathProduct_eq_homogeneousComponent_sub_wallCrossingSum
    p n hfull, homogeneousComponent_apply]
  exact (Hₖ).decompose_eq_zero_of_mem_transverseJointSubmodule
    (D.log_levelPathProduct_sub_wallCrossingSum_mem p U hnormal) hn

include hfull in
/-- A zero-direction component of a loop logarithm vanishes whenever its linear term
comes from full affine hyperplanes. The loop may cross walls with arbitrary normals. -/
theorem homogeneousComponent_log_levelPathProduct_eq_zero_of_direction_eq_zero (hn : ρ n = 0) :
    homogeneousComponent Gₖ n (levelLog (D.levelPathProduct k p)) = 0 :=
  D.homogeneousComponent_log_levelPathProduct_eq_zero_of_direction_mem p hfull ⊥
    (fun _ _ _ _ => bot_le) (by simp [hn])

include hfull in
/-- For a transverse degree at a joint cut out by two integral conormals, the degree
component of the loop logarithm lies in the wall space with the contracted normal. -/
theorem homogeneousComponent_log_levelPathProduct_mem_wall_bracketCharacter
    (f g : Λ →+ ℤ) (hn : i (ρ n) ∉ (h.realCharacter f).ker ⊓ (h.realCharacter g).ker)
    (hnormal : ∀ S ∈ p.signedCrossingEvents (D.levelNormal k),
      ∀ a ∈ S, (h.realCharacter f).ker ⊓ (h.realCharacter g).ker ≤ (D.levelNormal k a.1).ker) :
    homogeneousComponent Gₖ n (levelLog (D.levelPathProduct k p)) ∈
      (Hₖ).wall n (bracketCharacter ρ n n f g) := by
  let U := (h.realCharacter f).ker ⊓ (h.realCharacter g).ker
  have hpre :
      i ⁻¹' (U : Set V) = (↑(f.ker ⊓ g.ker) : Set Λ) := by
    ext v
    simp [U, h.realCharacter_apply]
  have htrans := D.log_levelPathProduct_sub_wallCrossingSum_mem p U hnormal
  rw [hpre] at htrans
  have hmem := (Hₖ).homogeneousComponent_mem_iSup_wall_of_mem_transverseJointSubmodule htrans n
  have hnt : ρ n ∉ f.ker ⊓ g.ker := by
    intro ht
    exact hn (Set.mem_preimage.mp (hpre ▸ ht))
  have hsup :
      (⨆ m : {m : Λ →+ ℤ // ∀ v ∈ (↑(f.ker ⊓ g.ker) : Set Λ), m v = 0}, (Hₖ).wall n m) =
        ⨆ (m : Λ →+ ℤ) (_ : f.ker ⊓ g.ker ≤ m.ker), (Hₖ).wall n m := by
    rw [iSup_subtype]
    refine iSup_congr fun m => iSup_congr_Prop ?_ (fun _ => rfl)
    exact ⟨fun hm _ hv => AddMonoidHom.mem_ker.mpr (hm _ hv),
      fun hm _ hv => AddMonoidHom.mem_ker.mp (hm hv)⟩
  rw [hsup, (Hₖ).iSup_wall_eq_wall_bracketCharacter_of_notMem_inf_ker f g hnt] at hmem
  exact (D.homogeneousComponent_log_levelPathProduct_eq_homogeneousComponent_sub_wallCrossingSum
    p n hfull).symm ▸ hmem

include hfull in
/-- At a nonempty rational-normal joint, the transverse degree component of the
loop logarithm lies in a wall space whose nonzero normal cuts out the swept
direction. It suffices that every crossed wall contains the joint. -/
theorem exists_homogeneousComponent_log_levelPathProduct_mem_wall
    {P : Set V} (hP : IsRationalNormalPolyhedron h P) (hne : P.Nonempty)
    (hdim : Module.finrank ℝ (affineSpan ℝ P).direction + 2 = Module.finrank ℝ V)
    (hn : i (ρ n) ∉ (affineSpan ℝ P).direction)
    (hcross : ∀ S ∈ p.signedCrossingEvents (D.levelNormal k), ∀ a ∈ S, P ⊆ D.levelSupport k a.1) :
    ∃ m : Λ →+ ℤ, m ≠ 0 ∧
      (h.realCharacter m).ker = (affineSpan ℝ P).direction ⊔ ℝ ∙ i (ρ n) ∧
      homogeneousComponent Gₖ n (levelLog (D.levelPathProduct k p)) ∈ (Hₖ).wall n m := by
  obtain ⟨f, g, hind, hfg⟩ := hP.exists_direction_eq_inf_ker hne hdim
  have hn' := hfg ▸ hn
  have hm : bracketCharacter ρ n n f g = f (ρ n) • g - g (ρ n) • f := by
    ext v
    simp [bracketCharacter_apply]
  have hnormal (S : Finset (D.active k × ℤ))
      (hS : S ∈ p.signedCrossingEvents (D.levelNormal k))
      (a : D.active k × ℤ) (ha : a ∈ S) :
      (h.realCharacter f).ker ⊓ (h.realCharacter g).ker ≤ (D.levelNormal k a.1).ker := by
    rw [← hfg, ← (D.wall a.1).direction_support]
    exact AffineSubspace.direction_le (affineSpan_mono ℝ (hcross S hS a ha))
  refine ⟨bracketCharacter ρ n n f g, ?_, ?_,
    D.homogeneousComponent_log_levelPathProduct_mem_wall_bracketCharacter p hfull f g hn'
      hnormal⟩
  · rw [hm]
    exact h.apply_smul_sub_apply_smul_ne_zero f g hind hn'
  · rw [hm, h.ker_realCharacter_apply_smul_sub_apply_smul f g _ hn', ← hfg]

end Homogeneous

end TauCeti.DirectedDiagram

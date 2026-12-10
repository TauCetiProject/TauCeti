/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Coorientation
public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.PureBirth

/-!
# Outgoing walls from swept joints

A nonzero homogeneous obstruction coefficient at a transverse joint gives a wall on
the negative-ray sweep. Its coorientation is the contracted joint orientation, and
the logarithm of its label at the birth order is the negative of the coefficient.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/Sweep.lean` and
`WallSpace/Coorientation.lean` in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0, original copyright 2026
Mei contributors, original author Codex). The construction follows Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*, Theorem 2.6,
and Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*, Appendix C.
-/

public section

open Module TauCeti.CompletedGroup

namespace TauCeti.DirectedWall

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [Module.Free ℤ Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

/-- A nonzero homogeneous coefficient in the birth-order wall space of a transverse
joint is realized by an outgoing swept wall. Its normal induces the sweep orientation,
its ray contains the actual degree, and its label first appears at the birth order,
where its logarithm is the negative of the coefficient. -/
theorem exists_cooriented_sweep (σ : OrientedCell h 2) {n : Γ} {k : ℕ}
    (hdegree : d.degree n = k) (htrans : i (ρ n) ∉ (affineSpan ℝ σ.carrier).direction)
    {m₀ : Λ →+ ℤ}
    (hker : (h.realCharacter m₀).ker = (affineSpan ℝ σ.carrier).direction ⊔ ℝ ∙ i (ρ n))
    {c : d.truncatedLie (fun j => (ℒ j).restrictScalars ℚ) k}
    (hc : c ∈ ((H.restrictScalars ℚ).truncated d k).wall n m₀) (hc₀ : c ≠ 0) :
    ∃ W : DirectedWall (d := d) h H,
      W.support = (σ.sweep (ρ n) htrans).carrier ∧
      (∀ v : V, SignType.sign (h.realCharacter W.normal v) =
        (σ.sweep (ρ n) htrans).orientation.evalSign (fun _ : Fin 1 => v)) ∧
      n ∈ W.ray.rayDegrees ∧ W.Outgoing ∧ W.HasPureBirthLog k ∧
      BCHGroup.log (L := d.truncatedLie (fun j => (ℒ j).restrictScalars ℚ) k)
        (projection k W.label) = -c := by
  let τ := σ.sweep (ρ n) htrans
  obtain ⟨m, hm, hdir, hsign⟩ := τ.exists_ker_realCharacter_eq_direction_and_sign_eq_evalSign
  -- Match the supplied wall space to the integral normal with the sweep's orientation.
  have hspan := σ.sweep_direction (ρ n) htrans
  have hrealKer := hdir.trans (hspan.trans hker.symm)
  have hintegralKer : m.ker = m₀.ker := by
    ext v
    simpa only [AddMonoidHom.mem_ker, LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero]
      using SetLike.ext_iff.mp hrealKer (i v)
  rw [← ((H.restrictScalars ℚ).truncated d k).wall_eq_of_ker_eq n hintegralKer,
    DirectedWallSpaces.truncated_wall] at hc
  obtain ⟨a, ha, haq⟩ := Submodule.mem_map.mp hc
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hc₀ (by simpa using haq.symm)
  have hap : a ∈ ℒ n := (H.restrictScalars ℚ).wall_le_piece n m ha
  have hn : n ∈ d.monoid ∧ n ≠ 0 := by
    by_contra hbad
    have hbad' : n ∉ d.monoid ∨ n = 0 := by simpa only [not_not] using not_and_or.mp hbad
    rw [IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) n hbad'] at hap
    exact ha₀ ((Submodule.mem_bot R).mp hap)
  obtain ⟨w, hw⟩ := d.exists_supportedRay hn.1 hn.2
  have hnormal : m (ρ w.generator) = 0 := by
    have hmn := (H.restrictScalars ℚ).normal_apply_eq_zero ha ha₀
    obtain ⟨b, hb, rfl⟩ := (SupportedRay.mem_rayDegrees.mp hw).2
    simpa only [map_zsmul, IsAddTorsionFree.zsmul_eq_zero_iff_right hb.ne'] using hmn
  let W : DirectedWall (d := d) h H :=
    { normal := m, normal_ne_zero := hm, ray := w, normal_direction := hnormal
      support := τ.carrier, support_nonempty := τ.nonempty, rational_support := τ.rational
      direction_support := hdir.symm
      label := d.expToCompletion (fun j => (ℒ j).restrictScalars ℚ) (-a)
      label_mem := by
        refine DirectedWallSpaces.mem_wallGroup_iff.mpr fun l => ?_
        rw [PositiveDegrees.projection_expToCompletion, BCHGroup.log_exp]
        exact (H.restrictScalars ℚ).mkQ_mem_truncated_raySubmodule d l
          ((H.restrictScalars ℚ).wall_le_raySubmodule w m hw
            (((H.restrictScalars ℚ).wall n m).neg_mem ha)) }
  refine ⟨W, rfl, hsign, hw, ?_, ?_, ?_⟩
  · have hnot := (W.incoming_iff_of_mem_rayDegrees hw).not.mpr
      (σ.notMem_recessionCone_sweep_carrier (ρ n) htrans)
    exact W.outgoing_iff.mpr (by simpa only [W.incoming_iff, not_forall, exists_prop] using hnot)
  · exact (W.hasPureBirthLog_iff k).mpr
      ⟨n, hw, hdegree, -a, (ℒ n).neg_mem hap, neg_ne_zero.mpr ha₀, rfl⟩
  · dsimp only [W]
    rw [PositiveDegrees.projection_expToCompletion, BCHGroup.log_exp, map_neg]
    exact congrArg Neg.neg haq

end TauCeti.DirectedWall

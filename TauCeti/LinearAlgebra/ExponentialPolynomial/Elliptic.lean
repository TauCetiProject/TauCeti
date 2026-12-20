/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.RealPath

/-!
# The elliptic factor

Each character value of the phase has modulus one. Its additive part
is zero, so all regular functions stay bounded on the integer powers.
A bound for a matrix and its inverse gives a compact set in the
general linear group.
-/

public section

open Set Topology
open Matrix (GeneralLinearGroup)

namespace TauCeti.ExponentialPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem norm_phase_pow (a : ℂˣ) (n : ℤ) : ‖((phase ^ n).1 a : ℂ)‖ = 1 := by
  change ‖((phase.1 ^ n) a : ℂ)‖ = 1
  rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, norm_phase_fst_apply, one_zpow]

private theorem phase_pow_snd (n : ℤ) : (phase ^ n).2.toAdd = 0 := by
  change (phase.2 ^ n).toAdd = 0
  simp [phase_snd]

private theorem Regular.bounded_phase {f : Point → ℂ} (hf : Regular f) :
    ∃ C : ℝ, ∀ n : ℤ, ‖f (phase ^ n)‖ ≤ C := by
  induction hf with
  | atom a p =>
    refine ⟨‖p.eval 0‖, fun n ↦ ?_⟩
    rw [norm_mul, norm_phase_pow, phase_pow_snd, one_mul]
  | add _ _ ih jh =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := jh
    exact ⟨a + b, fun n ↦ (norm_add_le _ _).trans (add_le_add (ha n) (hb n))⟩

/-- An entrywise bound on integer powers gives compact containment in
the unit group, since it also bounds the inverse matrices. -/
theorem exists_compact_of_bounded_entries {x : GeneralLinearGroup ι ℝ}
    (h : ∀ i j, ∃ C : ℝ, ∀ n : ℤ, ‖(x ^ n).val i j‖ ≤ C) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ ∀ n : ℤ, x ^ n ∈ K := by
  choose C hc using h
  let K := {A : Matrix ι ι ℝ | ∀ i j, A i j ∈ Icc (-(C i j)) (C i j)}
  have hk : IsCompact K := isCompact_pi_infinite fun i ↦
    isCompact_pi_infinite fun j ↦ isCompact_Icc
  have hm (n : ℤ) : (x ^ n).val ∈ K := fun i j ↦ abs_le.mp (hc i j n)
  have he := Units.isClosedEmbedding_embedProduct (α := Matrix ι ι ℝ)
  refine ⟨_, he.isCompact_preimage (hk.prod (hk.image MulOpposite.continuous_op)), fun n ↦ ?_⟩
  refine ⟨hm n, mem_image_of_mem MulOpposite.op ?_⟩
  change ((x ^ n)⁻¹).val ∈ K
  rw [← zpow_neg]
  exact hm _

/-- A real unit representing the phase has relatively compact powers. -/
theorem exists_compact_of_phase {F : Point →* Matrix ι ι ℂ} (hf : IsRegularMatrixFamily F)
    {x : GeneralLinearGroup ι ℝ} (hx : Complex.ofRealHom.mapMatrix x.val = F phase) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ ∀ n : ℤ, x ^ n ∈ K := by
  have he (n : ℤ) : Complex.ofRealHom.mapMatrix (x ^ n).val = F (phase ^ n) := by
    have hm : Units.map Complex.ofRealHom.mapMatrix.toMonoidHom x = F.toHomUnits phase :=
      Units.ext hx
    have h := congrArg (fun a ↦ a ^ n) hm
    rw [← map_zpow, ← map_zpow] at h
    exact congrArg Units.val h
  apply exists_compact_of_bounded_entries
  intro i j
  obtain ⟨C, hc⟩ := ((isRegularMatrixFamily_iff.mp hf) i j).bounded_phase
  refine ⟨C, fun n ↦ ?_⟩
  simpa only [← he n, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.norm_real] using hc n

end TauCeti.ExponentialPolynomial

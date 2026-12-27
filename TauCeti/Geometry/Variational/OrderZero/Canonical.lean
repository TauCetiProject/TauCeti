/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Image
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

/-!
# Compact Hamiltonian variations

Use inverse contraction only in the finite-dimensional phase fibre. At a smooth
section, the resulting pointwise field represents the derivative under integration
and is unique among continuous representatives. It lies in the compactly
supported tangent space exactly when the Euler covector at the reference has
compact support. The test is independent of the section at which it is made.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s : S → E}
variable [FiniteDimensional ℝ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

theorem contDiff_uncurry_euler (hne : (sections b).Nonempty)
    (F : LinearMap.range (integralMap μ b)) :
    ContDiff ℝ ∞ (uncurry (euler μ hne F)) := by
  obtain ⟨h, rfl⟩ := (integralMap μ b).surjective_rangeRestrict F
  rw [euler_integralMap]
  exact contDiff_uncurry_verticalDeriv h

variable [FiniteDimensional ℝ E] (σ : SymplecticForm E)
  (F : LinearMap.range (integralMap μ b))

/-- Pointwise Hamiltonian representative of the first variation. -/
def hamiltonianField (hne : (sections b).Nonempty) (s : S → E) (x : S) : E :=
  σ.toBilinForm.toContinuousBilinearMap.inverse (euler μ hne F x (s x))

theorem hamiltonianField_apply (hne : (sections b).Nonempty) (s : S → E) (x : S) :
    hamiltonianField σ F hne s x =
      σ.toBilinForm.toContinuousBilinearMap.inverse (euler μ hne F x (s x)) := (rfl)

@[simp] theorem hamiltonianField_add (G : LinearMap.range (integralMap μ b))
    (hne : (sections b).Nonempty) (s : S → E) :
    hamiltonianField σ (F + G) hne s =
      hamiltonianField σ F hne s + hamiltonianField σ G hne s := by
  funext x
  simp only [hamiltonianField_apply, map_add, Pi.add_apply]

@[simp] theorem hamiltonianField_smul (r : ℝ) (hne : (sections b).Nonempty) (s : S → E) :
    hamiltonianField σ (r • F) hne s = r • hamiltonianField σ F hne s := by
  funext x
  simp only [hamiltonianField_apply, map_smul, Pi.smul_apply]

@[simp] theorem hamiltonianField_neg (hne : (sections b).Nonempty) (s : S → E) :
    hamiltonianField σ (-F) hne s = -hamiltonianField σ F hne s := by
  funext x
  simp only [hamiltonianField_apply, map_neg, Pi.neg_apply]

@[simp] theorem hamiltonianField_zero (hne : (sections b).Nonempty) (s : S → E) :
    hamiltonianField (μ := μ) σ 0 hne s = 0 := by
  funext x
  simp only [hamiltonianField_apply, map_zero, Pi.zero_apply]

theorem hamiltonianField_integralMap (h : densities b) (hne : (sections b).Nonempty)
    (s : S → E) (x : S) :
    hamiltonianField σ ((integralMap μ b).rangeRestrict h) hne s x =
      σ.hamiltonianVectorField (h.val x) (s x) := by
  rw [hamiltonianField, euler_integralMap, verticalDeriv_apply,
    SymplecticForm.hamiltonianVectorField_def]

@[simp] theorem apply_hamiltonianField (hne : (sections b).Nonempty) (s : S → E) (x : S) (v : E) :
    σ (hamiltonianField σ F hne s x) v = euler μ hne F x (s x) v :=
  DFunLike.congr_fun
    (σ.isInvertible_toContinuousBilinearMap.self_apply_inverse (euler μ hne F x (s x))) v

theorem contDiff_hamiltonianField (hne : (sections b).Nonempty) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (hamiltonianField σ F hne s) := by
  unfold hamiltonianField
  exact σ.toBilinForm.toContinuousBilinearMap.inverse.contDiff.comp
    ((contDiff_uncurry_euler hne F).comp (contDiff_id.prodMk hs))

theorem tsupport_hamiltonianField (hne : (sections b).Nonempty) (s : S → E) :
    tsupport (hamiltonianField σ F hne s) = tsupport (fun x ↦ euler μ hne F x (s x)) := by
  exact tsupport_comp_eq
    (map_eq_zero_iff _ σ.isInvertible_toContinuousBilinearMap.inverse.injective)
    (fun x ↦ euler μ hne F x (s x))

/-- Along a section equal to the reference off a compact set, the Hamiltonian field
has compact support iff the reference Euler covector has compact support. -/
theorem hasCompactSupport_hamiltonianField_iff (hne : (sections b).Nonempty)
    (hs : s =ᶠ[coclosedCompact S] b) :
    HasCompactSupport (hamiltonianField σ F hne s) ↔
      HasCompactSupport (fun x ↦ euler μ hne F x (b x)) := by
  rw [HasCompactSupport, tsupport_hamiltonianField]
  exact hasCompactSupport_eval_iff (A := euler μ hne F) hs

/-- For every smooth compactly supported variation `v`, the derivative of `F` at `s`
along `v` is `∫ x, σ (X x) (v x) ∂μ`. -/
def Represents (hs : s ∈ sections b) (X : S → E) : Prop :=
  ∀ (v : S → E) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v),
    HasDerivAt (fun t : ℝ ↦ F.val ⟨s + t • v, add_smul_mem hs hv hk t⟩)
      (∫ x, σ (X x) (v x) ∂μ) 0

omit [FiniteDimensional ℝ S] [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] in
theorem represents_def (hs : s ∈ sections b) (X : S → E) :
    Represents σ F hs X ↔
      ∀ (v : S → E) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v),
        HasDerivAt (fun t : ℝ ↦ F.val ⟨s + t • v, add_smul_mem hs hv hk t⟩)
          (∫ x, σ (X x) (v x) ∂μ) 0 :=
  Iff.rfl

/-- The Hamiltonian field represents the first variation of the functional. -/
theorem represents_hamiltonianField (hs : s ∈ sections b) :
    Represents σ F hs (hamiltonianField σ F ⟨s, hs⟩ s) := by
  intro v hv hk
  refine (hasDerivAt_apply F hs hv hk).congr_deriv ?_
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    (apply_hamiltonianField σ F ⟨s, hs⟩ s x (v x)).symm)

/-- A continuous field represents the first variation of `F` at `s` if and only if
it is the pointwise Hamiltonian field. -/
theorem represents_iff (hs : s ∈ sections b) {X : S → E} (hX : Continuous X) :
    Represents σ F hs X ↔ X = hamiltonianField σ F ⟨s, hs⟩ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ represents_hamiltonianField σ F hs⟩
  let L := σ.toBilinForm.toContinuousBilinearMap
  have hc := (contDiff_hamiltonianField σ F ⟨s, hs⟩ (mem_sections.mp hs).1).continuous
  have he := eq_of_integral_apply_eq (μ := μ)
    (L.continuous.comp hX) (L.continuous.comp hc) (fun v hv hk ↦
      (h v hv hk).unique (represents_hamiltonianField σ F hs v hv hk))
  exact funext fun x ↦ σ.isInvertible_toContinuousBilinearMap.injective (congr_fun he x)

/-- An integral functional generates a smooth compact perturbation precisely when
its Euler covector vanishes off a compact set at the reference. -/
theorem exists_compact_representative_iff (hs : s ∈ sections b) :
    (∃ X : S → E, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ Represents σ F hs X) ↔
      HasCompactSupport (fun x ↦ euler μ ⟨s, hs⟩ F x (b x)) := by
  rw [← hasCompactSupport_hamiltonianField_iff σ F ⟨s, hs⟩ (mem_sections.mp hs).2]
  constructor
  · rintro ⟨X, hd, hc, hX⟩
    rwa [← (represents_iff σ F hs hd.continuous).mp hX]
  · exact fun hc ↦ ⟨_, contDiff_hamiltonianField σ F _ (mem_sections.mp hs).1, hc,
      represents_hamiltonianField σ F hs⟩

end TauCeti.OrderZero

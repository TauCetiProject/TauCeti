/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Basic.Real.ConjExponents
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Holder

/-!
# Bochner representatives modulo the common moment kernel

Restricting the Bochner pairing to the range of `TauCeti.synthesisLp` gives a functional
on finite coefficient sums. Two densities represent the same functional precisely when
their moments against each scalar coordinate agree. This description of the kernel also
works for linearly dependent coordinates.

For a biorthogonal system on a finite measure space,
`TauCeti.BiorthogonalAt.quotientKerEquivFiniteDual` identifies the quotient by this kernel
isometrically with the whole dual of the coefficient space. The norm calculation uses
`TauCeti.BiorthogonalAt.jointDualNorm_eq_iInf` and allows representatives whose norms only
approach the quotient norm. In particular it applies at both endpoint exponents and does
not require a Radon–Nikodým property of the dual space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Proposition 6.3.4 and its proof, pp. 29–33.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ : Measure Ω} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}

/-- The Bochner pairing takes the density exponent first. -/
private local instance : p.conjExponent.HolderConjugate p :=
  (inferInstance : p.HolderConjugate _).symm

/-- The Bochner pairing restricted to finite coefficient sums with scalar coordinates `a`. -/
def finiteDualRestriction (ha : ∀ i, MemLp (a i) p μ) :
    Lp (StrongDual 𝕜 X) p.conjExponent μ →L[𝕜]
      StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha)) :=
  (ContinuousLinearMap.precomp 𝕜 (LinearMap.range (synthesisLp ha)).subtypeL).comp
    (bochnerDualMap 𝕜 X μ p p.conjExponent)

variable (ha : ∀ i, MemLp (a i) p μ)

/-- A density acts on a coefficient sum by the integral pairing. -/
@[simp]
theorem finiteDualRestriction_apply (F : Lp (StrongDual 𝕜 X) p.conjExponent μ)
    (u : LinearMap.range (synthesisLp (X := X) ha)) :
    finiteDualRestriction ha F u = ∫ ω, F ω (u.val ω) ∂μ :=
  bochnerDualMap_apply F u.val

/-- The coordinates of the restricted functional are the moments of its density. -/
@[simp]
theorem finiteDualCoordinates_finiteDualRestriction
    (F : Lp (StrongDual 𝕜 X) p.conjExponent μ) (i : ι) :
    finiteDualCoordinates ha (finiteDualRestriction ha F) i = ∫ ω, a i ω • F ω ∂μ := by
  classical
  ext x
  simp only [finiteDualCoordinates_apply, synthesisLpSingle_apply, finiteDualRestriction,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, Submodule.subtypeL_apply,
    LinearMap.rangeRestrict, LinearMap.codRestrict_apply, synthesisLp_single]
  rw [bochnerDualMap_apply_of_ae_eq .rfl ((ha i).smul (r := p) (memLp_top_const x)).coeFn_toLp,
    ContinuousLinearMap.integral_apply ((ha i).integrable_smul (Lp.memLp F))]
  simp

/-- A density represents a given functional exactly when its moments are the coordinates
of that functional. -/
theorem finiteDualRestriction_eq_iff (F : Lp (StrongDual 𝕜 X) p.conjExponent μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) :
    finiteDualRestriction ha F = Φ ↔
      ∀ i, ∫ ω, a i ω • F ω ∂μ = finiteDualCoordinates ha Φ i := by
  simp only [← finiteDualCoordinates_finiteDualRestriction ha F]
  exact ⟨fun h i ↦ by rw [h], fun h ↦ finiteDualCoordinates_injective ha (funext h)⟩

/-- The kernel of restriction is the common zero set of the coordinate moments. -/
theorem mem_ker_finiteDualRestriction_iff (F : Lp (StrongDual 𝕜 X) p.conjExponent μ) :
    F ∈ (finiteDualRestriction ha).ker ↔ ∀ i, ∫ ω, a i ω • F ω ∂μ = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, finiteDualRestriction_eq_iff]
  simp

/-- Two representatives belong to the same coset precisely when all their moments agree. -/
theorem mk_eq_mk_ker_finiteDualRestriction_iff
    (F G : Lp (StrongDual 𝕜 X) p.conjExponent μ) :
    (Submodule.Quotient.mk F : _ ⧸ (finiteDualRestriction ha).ker) = Submodule.Quotient.mk G ↔
      ∀ i, ∫ ω, a i ω • F ω ∂μ = ∫ ω, a i ω • G ω ∂μ := by
  let V := LinearMap.range (synthesisLp (X := X) ha)
  let : NormedAddCommGroup (StrongDual 𝕜 V) := inferInstance
  rw [Submodule.Quotient.eq, LinearMap.sub_mem_ker_iff (M₂ := StrongDual 𝕜 V),
    ContinuousLinearMap.coe_coe, finiteDualRestriction_eq_iff]
  simp only [finiteDualCoordinates_finiteDualRestriction]

/-- For an unbundled density one can check the moments before passing to the `Lp` class. -/
theorem finiteDualRestriction_toLp_eq_iff {F : Ω → StrongDual 𝕜 X}
    (hF : MemLp F p.conjExponent μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) :
    finiteDualRestriction ha (hF.toLp F) = Φ ↔
      ∀ i, ∫ ω, a i ω • F ω ∂μ = finiteDualCoordinates ha Φ i := by
  rw [finiteDualRestriction_eq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [integral_congr_ae (hF.coeFn_toLp.mono fun ω hω ↦ congrArg (a i ω • ·) hω)]

namespace BiorthogonalAt

variable (hab : BiorthogonalAt a b p μ)

/-- The density formed from the conjugate tests and the coordinates of a functional
represents that functional. -/
@[simp]
theorem finiteDualRestriction_sum_conj_smul
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left))) :
    finiteDualRestriction hab.memLp_left
      ((hab.memLp_sum_conj_smul (finiteDualCoordinates hab.memLp_left Φ)).toLp _) = Φ :=
  (finiteDualRestriction_toLp_eq_iff _ _ Φ).2 (hab.integral_smul_sum_conj_smul _)

/-- Biorthogonal tests give a Bochner representative of every continuous functional on
the coefficient space, even for an arbitrary underlying measure. -/
theorem finiteDualRestriction_surjective :
    Function.Surjective (finiteDualRestriction hab.memLp_left (X := X)) :=
  fun Φ ↦ ⟨_, hab.finiteDualRestriction_sum_conj_smul Φ⟩

variable [IsFiniteMeasure μ]

/-- On a finite measure space the norm of the restricted functional is exactly the quotient
norm of its density modulo the common moment kernel. -/
theorem norm_finiteDualRestriction (F : Lp (StrongDual 𝕜 X) p.conjExponent μ) :
    ‖finiteDualRestriction hab.memLp_left F‖ =
      ‖(Submodule.Quotient.mk F : _ ⧸ (finiteDualRestriction hab.memLp_left).ker)‖ := by
  let T := finiteDualRestriction hab.memLp_left (X := X)
  let V := LinearMap.range (synthesisLp (X := X) hab.memLp_left)
  let : NormedAddCommGroup (StrongDual 𝕜 V) := inferInstance
  have hclass (G : Lp (StrongDual 𝕜 X) p.conjExponent μ) :
      (Submodule.Quotient.mk G : _ ⧸ T.ker) = Submodule.Quotient.mk F ↔ T G = T F :=
    (Submodule.Quotient.eq _).trans (LinearMap.sub_mem_ker_iff (f := T.toLinearMap))
  refine le_antisymm ?_ ?_
  · apply QuotientAddGroup.le_norm_iff.mpr
    intro G hG
    have h := (hclass G).mp hG
    have hle := jointDualNorm_le_eLpNorm hab.memLp_left (Lp.memLp G)
      ((finiteDualRestriction_eq_iff hab.memLp_left G (T F)).mp h)
    rw [jointDualNorm_finiteDualCoordinates, ← Lp.eNorm_def] at hle
    exact eNorm_le_iff_norm_le.mp hle
  apply eNorm_le_iff_norm_le.mp
  rw [← jointDualNorm_finiteDualCoordinates hab.memLp_left (T F), hab.jointDualNorm_eq_iInf]
  refine le_iInf₂ fun G hG ↦ le_iInf fun h ↦ ?_
  have heq := (hclass (hG.toLp G)).mpr ((finiteDualRestriction_toLp_eq_iff
    hab.memLp_left hG (T F)).2 h)
  rw [← heq, ← Lp.eNorm_toLp hG]
  exact eNorm_le_iff_norm_le.mpr (Submodule.Quotient.norm_mk_le _ _)

/-- **The dual of a finite coefficient space as a Bochner quotient.** The class of a density
modulo the common moment kernel corresponds isometrically to the functional it represents. -/
def quotientKerEquivFiniteDual :
    (Lp (StrongDual 𝕜 X) p.conjExponent μ ⧸ (finiteDualRestriction hab.memLp_left).ker) ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left)) := by
  let T := finiteDualRestriction hab.memLp_left (X := X)
  let V := LinearMap.range (synthesisLp (X := X) hab.memLp_left)
  -- Fix the dual norm instance before elaborating the quotient equivalence.
  letI : NormedAddCommGroup (StrongDual 𝕜 V) := inferInstance
  let L : Lp (StrongDual 𝕜 X) p.conjExponent μ →ₗ[𝕜] StrongDual 𝕜 V := T.toLinearMap
  have hL : Function.Surjective L := hab.finiteDualRestriction_surjective
  let e := LinearMap.quotKerEquivOfSurjective (M₂ := StrongDual 𝕜 V) L hL
  refine { e with norm_map' := fun u ↦ ?_ }
  obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ u
  simp only [e, Submodule.mkQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact hab.norm_finiteDualRestriction F

/-- On a representative the quotient isometry is restriction of the Bochner pairing. -/
@[simp]
theorem quotientKerEquivFiniteDual_mk (F : Lp (StrongDual 𝕜 X) p.conjExponent μ) :
    hab.quotientKerEquivFiniteDual (Submodule.Quotient.mk F) =
      finiteDualRestriction hab.memLp_left F := by
  let V := LinearMap.range (synthesisLp (X := X) hab.memLp_left)
  let : NormedAddCommGroup (StrongDual 𝕜 V) := inferInstance
  exact LinearMap.quotKerEquivOfSurjective_apply_mk (M₂ := StrongDual 𝕜 V)
    (finiteDualRestriction hab.memLp_left).toLinearMap hab.finiteDualRestriction_surjective F

/-- The inverse isometry recovers the class of any representing density. -/
@[simp]
theorem quotientKerEquivFiniteDual_symm_finiteDualRestriction
    (F : Lp (StrongDual 𝕜 X) p.conjExponent μ) :
    hab.quotientKerEquivFiniteDual.symm (finiteDualRestriction hab.memLp_left F) =
      Submodule.Quotient.mk F := by
  rw [LinearIsometryEquiv.symm_apply_eq, quotientKerEquivFiniteDual_mk]

/-- The inverse sends a functional to the class of its representative built from the tests. -/
theorem quotientKerEquivFiniteDual_symm_apply
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left))) :
    hab.quotientKerEquivFiniteDual.symm Φ = Submodule.Quotient.mk
      ((hab.memLp_sum_conj_smul (finiteDualCoordinates hab.memLp_left Φ)).toLp _) := by
  rw [LinearIsometryEquiv.symm_apply_eq, quotientKerEquivFiniteDual_mk,
    hab.finiteDualRestriction_sum_conj_smul]

end BiorthogonalAt

end TauCeti

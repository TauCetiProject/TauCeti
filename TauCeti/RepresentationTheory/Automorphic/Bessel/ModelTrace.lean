/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Fiber

/-!
# The trace of the Bessel model on a level factor

Only the diagonal class blocks contribute to this trace. A rational unipotent lift of a
residue translates the identity fiber, multiplying its sum by the reduced character after a
change of cutoff. In the other case, rigidity makes every diagonal fiber empty. This gives the
model trace used when summing the compression operators against a central projector's coefficients.

The Bessel model and trace identity are from `New.Filling.trace_besselTranslate_eq_mul_reducedChar`
in `New/Spanning/Unfolding/Moments.lean` of lsernau/grh-lean at revision `72fead1`.
-/

public section

namespace TauCeti

/-- The trace of the Bessel model at a residue `s` is the source dimension times the reduced
unipotent character extended by zero. The diagonal block at class `c` sums over the fiber over
`s⁻¹` of the reduction map on the rational Bessel stabilizer at `c`. At the identity the
block is normalized to the identity. For `s ∈ U`, `hcov` is covariance of the normalized
fiber sum, not of individual amplitudes. For cutoff-weighted integrals it follows from
`MonoidHom.tsum_fiber_integral_eq_mul_tsum_ker` using a rational unipotent lift of `s⁻¹`.
Otherwise `hrigid` rules out all terms of any diagonal block. In applications `hrigid` holds
for residues trivial on one level factor. -/
theorem trace_besselTranslate_eq_mul_reducedChar
    {R C ι : Type*} [Group R] [Fintype C] [Fintype ι]
    {B : C → Type*} [∀ c, Group (B c)] (red : ∀ c, B c →* R)
    {U : Subgroup R} (χ : U → ℂ) {s : R}
    (w : (c : C) → ι → B c → ℂ) (A : Matrix (C × ι) (C × ι) ℂ)
    (hdiag : ∀ c i, A (c, i) (c, i) = ∑' x : {x // red c x = s⁻¹}, w c i x)
    (hone : ∀ c i, ∑' t : (red c).ker, w c i t = 1)
    (hcov : ∀ c i (h : s ∈ U), (∑' t : {t // red c t = s⁻¹}, w c i t) =
      χ ⟨s, h⟩ * ∑' t : (red c).ker, w c i t)
    (hrigid : ∀ c, s ∈ (red c).range → s ∈ U) :
    A.trace = (Fintype.card (C × ι) : ℂ) * Function.extend Subtype.val χ 0 s := by
  classical
  by_cases hu : s ∈ U
  · have hχ : Function.extend Subtype.val χ 0 s = χ ⟨s, hu⟩ :=
      Subtype.val_injective.extend_apply _ _ (⟨s, hu⟩ : U)
    rw [hχ, Matrix.trace]
    calc
      _ = ∑ _p : C × ι, χ ⟨s, hu⟩ := by
        refine Finset.sum_congr rfl fun ⟨c, i⟩ _ ↦ ?_
        rw [Matrix.diag_apply, hdiag, hcov c i hu, hone, mul_one]
      _ = _ := by simp
  · have hχ : Function.extend Subtype.val χ 0 s = 0 := by
      apply Function.extend_apply' χ
      rintro ⟨x, hx⟩
      exact hu (hx ▸ x.property)
    rw [hχ, mul_zero, Matrix.trace]
    refine Finset.sum_eq_zero fun ⟨c, i⟩ _ ↦ ?_
    have : IsEmpty {x // red c x = s⁻¹} := by
      refine ⟨fun x ↦ hu (hrigid c ⟨(x : B c)⁻¹, ?_⟩)⟩
      rw [map_inv, x.property, inv_inv]
    rw [Matrix.diag_apply, hdiag, tsum_empty]

end TauCeti

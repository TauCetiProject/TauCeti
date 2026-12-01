/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Pairing

/-!
# Length bound for the trace dual of a rational Hermitian frame lattice

For a definite frame and a positive integer `N` in the different, the squared trace-coordinate
length of a nonzero trace-dual vector is at least `1 / N`. This bound is an input to the
short-basis argument of `New.Space.exists_short_basis_stdSpace` in
[lsernau/grh-lean, `Lib/Adelic/Reduction/FirstMinimumShortBases.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing nonZeroDivisors RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- For a definite frame, if a positive integer `N` lies in the different, every nonzero vector
whose trace coordinates lie in the dual of the trace-coordinate lattice has squared
trace-coordinate length at least `1 / N`. -/
theorem one_le_mul_norm_traceCoords_sq_of_mem_dual
    (W : FramedHermitianSpace E (1 : ι → ℤˣ)) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {x : ι → E} (hx₀ : x ≠ 0)
    (hx : W.traceCoords x ∈ ZLattice.dual
      ((W.lattice.restrictScalars ℤ).map (W.traceCoords.restrictScalars ℤ))) :
    1 ≤ (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by
  let B := Matrix.toLinearMapₛₗ₂' E (starRingEnd E) (RingHom.id E) W.gram
  have hB (u v : ι → E) : B u v = star u ⬝ᵥ (W.gram *ᵥ v) := by
    simp only [B, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum,
      starRingEnd_apply, RingHom.id_apply, smul_eq_mul, Pi.star_apply, mul_comm (v _)]
  have hσ (r : 𝓞 E) : starRingEnd E (algebraMap (𝓞 E) E r) ∈ (1 : Submodule (𝓞 E) E) :=
    Submodule.mem_one.mpr ⟨ringOfIntegersComplexConj E r, rfl⟩
  have htrace : ∀ y ∈ W.lattice, Algebra.trace ℚ E (B x y) ∈ (algebraMap ℤ ℚ).range := by
    intro y hy
    have hd := (W.traceCoords_mem_dual_iff _ x).mp hx
    rw [LinearMap.BilinForm.mem_dualSubmodule] at hd
    exact Submodule.mem_one.mp (by simpa only [hB, W.traceForm_apply] using hd y hy)
  have hNat : starRingEnd E (N : E) ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨(N : 𝓞 E), hN, by simp⟩
  have hd := B.smul_mem_dualSubmodule_of_forall_trace_mem (hσ := hσ) htrace hNat
  let e (y : ι → E) : ι → 𝔸ᶠ[E] := algebraMap E 𝔸ᶠ[E] ∘ y
  let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
  have hNx : (N : E) • x ∈ W.lattice := by
    refine (W.mem_finiteLattice_one_iff _).mp <|
      (W.mem_finiteLattice_iff_finiteForm 1 (e ((N : E) • x))).mpr fun z hz ↦ ?_
    rw [← W.star_finiteForm, star_mem_integralAdeles_iff]
    -- A nonintegral pairing on the finite lattice would yield one at a rational point.
    by_contra hn
    have hopen : IsOpen {z | W.finiteForm (e ((N : E) • x)) z ∉ O} :=
      ((FiniteAdeleRing.isClosed_integralAdeles (𝓞 E) E).preimage
        (W.continuous_finiteForm _)).isOpen_compl
    have he : DenseRange e :=
      DenseRange.piMap fun _ : ι ↦ FiniteAdeleRing.denseRange_algebraMap (𝓞 E) E
    obtain ⟨y, hy, hbad⟩ := he.exists_mem_open ((W.isOpen_finiteLattice 1).inter hopen)
      ⟨z, hz, hn⟩
    have hy' := (W.mem_finiteLattice_one_iff y).mp hy
    change W.finiteForm (e ((N : E) • x)) (e y) ∉ O at hbad
    simp only [e, O, W.finiteForm_algebraMap, ← hB,
      FiniteAdeleRing.algebraMap_mem_integralAdeles_iff] at hbad
    exact hbad (Submodule.mem_one.mp (LinearMap.mem_dualSubmodule.mp hd y hy'))
  obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp hx (W.traceCoords ((N : E) • x))
    (Submodule.mem_map_of_mem hNx)
  have heq : ⟪W.traceCoords x, W.traceCoords ((N : E) • x)⟫ =
      (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by
    simp only [Nat.cast_smul_eq_nsmul, map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [heq] at hk
  have hne : W.traceCoords x ≠ 0 := fun h ↦
    hx₀ (W.traceCoords_injective (h.trans W.traceCoords.map_zero.symm))
  have hpos : 0 < (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by positivity
  rw [hk] at hpos ⊢
  exact_mod_cast (Int.add_one_le_iff.mpr (Int.cast_pos.mp hpos))

end TauCeti.FramedHermitianSpace

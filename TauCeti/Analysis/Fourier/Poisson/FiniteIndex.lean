/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice

/-!
# Poisson summation with weights on a lattice quotient

For nested lattices `M ≤ L`, a weight on `L / M` gives a finite Fourier coefficient at
each point of the dual of `M`. The weighted Schwartz sum on `L` is the sum of these
coefficients times Fourier samples, with the inverse covolume of `M` as prefactor.
The positive phase on the quotient comes from Poisson summation on the translated cosets.

This is the coset-summation step of the twisted theta transformation in J. Neukirch,
*Algebraic Number Theory*, Chapter VII, (7.7). The rank-one version in Tau Ceti is
`SchwartzMap.tsum_mul_periodic_eq_tsum_invDFT_fourier`.
-/

public section

open Complex MeasureTheory
open scoped Real RealInnerProductSpace SchwartzMap FourierTransform

namespace SchwartzMap

section Cosets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L M : Submodule ℤ E} [DiscreteTopology L]

/-- Split a weighted lattice sum into shifted sums on a sublattice, using one representative
per coset. -/
theorem tsum_mul_quotient_eq_sum_tsum (f : 𝓢(E, ℂ)) (hML : M ≤ L)
    [Fintype (L ⧸ M.submoduleOf L)] (w : (L ⧸ M.submoduleOf L) → ℂ)
    (r : (L ⧸ M.submoduleOf L) → L) (hr : ∀ a, Submodule.Quotient.mk (r a) = a) :
    ∑' x : L, w (Submodule.Quotient.mk x) * f x =
      ∑ a, w a * ∑' z : M, f ((r a : E) + z) := by
  let Q := L ⧸ M.submoduleOf L
  let j := Submodule.inclusion hML
  let q := (M.submoduleOf L).mkQ
  have hq (z : M) : q (j z) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr z.property
  have hadd (a : Q) (z : M) : q (r a + j z) = a := by
    have ha : q (r a) = a := hr a
    rw [map_add, ha, hq, add_zero]
  let e : Q × M ≃ L := Equiv.ofBijective (fun p ↦ r p.1 + j p.2) (by
    constructor
    · rintro ⟨a, z⟩ ⟨b, v⟩ he
      have hab : a = b := (hadd a z).symm.trans ((congrArg q he).trans (hadd b v))
      subst b
      exact Prod.ext rfl (Submodule.inclusion_injective hML (add_left_cancel he))
    · intro x
      have hx : x - r (q x) ∈ M.submoduleOf L :=
        (Submodule.Quotient.eq _).mp (hr (q x)).symm
      refine ⟨(q x, ⟨(x - r (q x) : L).val, hx⟩), ?_⟩
      exact Subtype.ext (by simp [j]))
  have hs : Summable (fun x : L ↦ w (q x) * f x) := by
    have hb (x : L) : ‖w (q x)‖ ≤ ∑ a, ‖w a‖ :=
      Finset.single_le_sum (fun a _ ↦ norm_nonneg (w a)) (Finset.mem_univ (q x))
    have hf := (ZLattice.summable_norm_poisson_left L f 0).mul_left (∑ a, ‖w a‖)
    refine hf.of_norm_bounded fun x ↦ ?_
    rw [norm_mul, zero_add]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hse : Summable (fun p : Q × M ↦ w (Submodule.Quotient.mk (e p)) * f (e p)) :=
    e.summable_iff.mpr hs
  rw [← e.tsum_eq, hse.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  have he : e (a, z) = r a + j z := rfl
  rw [he, ← Submodule.mkQ_apply, hadd, Submodule.coe_add, Submodule.coe_inclusion]

end Cosets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L M : Submodule ℤ E} [DiscreteTopology L]

/-- Poisson summation on `L` with a weight periodic modulo `M`. The Fourier samples are taken
on the dual of `M`; each is multiplied by the positive-phase finite Fourier coefficient of
its coset weights. The representatives can be chosen arbitrarily. -/
theorem tsum_mul_periodic_eq_tsum_dual_fourier (f : 𝓢(E, ℂ)) (hML : M ≤ L)
    (hM : Submodule.span ℝ (M : Set E) = ⊤) [Fintype (L ⧸ M.submoduleOf L)]
    (w : (L ⧸ M.submoduleOf L) → ℂ)
    (r : (L ⧸ M.submoduleOf L) → L) (hr : ∀ a, Submodule.Quotient.mk (r a) = a) :
    ∑' x : L, w (Submodule.Quotient.mk x) * f x =
      (ZLattice.covolume M : ℂ)⁻¹ * ∑' m : ZLattice.dual M,
        (𝓕 (f : E → ℂ)) m * ∑ a, w a * cexp (2 * π * I * ⟪(r a : E), (m : E)⟫) := by
  have : DiscreteTopology M := DiscreteTopology.of_subset ‹DiscreteTopology L› hML
  have : IsZLattice ℝ M := ⟨hM⟩
  rw [f.tsum_mul_quotient_eq_sum_tsum hML w r hr]
  simp_rw [f.tsum_eq_tsum_dual_fourier M]
  simp_rw [mul_left_comm (w _) ((ZLattice.covolume M : ℂ)⁻¹), ← tsum_mul_left (a := w _)]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Summable.tsum_finsetSum
    (fun a _ ↦ (ZLattice.summable_poisson_right M f (r a)).mul_left (w a))]
  refine tsum_congr fun m ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end SchwartzMap

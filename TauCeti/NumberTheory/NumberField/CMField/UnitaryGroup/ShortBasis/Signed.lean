/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
import TauCeti.Algebra.Module.Lattice
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.LastMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SuccessiveMinima

/-!
# Covering and short bases for frames of any signs

Let `V` be a Hermitian space over a CM field `E` with an adelic frame of any signs, `Λ_V` its
rational lattice, `λ(V)` its first minimum (truncated at one) and `m = [E : ℚ] · n` the real
dimension of its archimedean coordinate space. Let `d ≠ 0` be an element and `N ≥ 1` an integer
in the different of `E`.

* Every point of the archimedean coordinate space lies within `m² / (2 λ(V))` of the
  coordinates of `d⁻¹ a` for a vector `a` of `Λ_V`
  (`exists_mem_lattice_norm_sub_archCoords_inv_smul_le`). For `d = N` this says that every point
  lies within `m² N / (2 λ(V))` of the coordinates of a vector of `Λ_V`
  (`exists_mem_lattice_norm_sub_archCoords_le`).
* `Λ_V` contains a basis of `E^n` over `E` of vectors of length at most `m N / (2 λ(V))`
  (`exists_basis_mem_lattice_vectorLength_le`). Taking `N = |N(𝔇)|`, the lattice of the moved
  space `V · g` contains such a basis of vectors of length at most a constant times the height
  `ht_V(g)` (`exists_basis_mem_lattice_vectorLength_le_mul_height`).

For signs `(1, …, 1)`, `exists_basis_mem_lattice_norm_traceCoords_sq_le` gives a bound that does
not depend on the frame.

## Proof outline

In trace coordinates the Euclidean dual of `Λ_V` is the signed image of its trace dual. The
integer `N` carries the trace dual into the Hermitian dual, which lies in `Λ_V`. So nonzero dual
vectors have length at least `√2 λ(V) / N` (`le_norm_of_mem_dual_map_traceCoords_lattice`), and
Euclidean transference bounds every successive minimum of `Λ_V` by `m N / (√2 λ(V))`
(`successiveMin_map_traceCoords_lattice_le`). Short bases then come from a real basis attaining
the minima. For the covering, the same argument applies to `d⁻¹ Λ_V`: the Euclidean dual of its
image is the signed image of vectors `x` with `(conj d)⁻¹ x` in the trace dual of `Λ_V`, and
`conj d`, which lies in the different, carries `(conj d)⁻¹ x` back to `x ∈ Λ_V`
(`le_norm_of_mem_dual_map_traceCoords_inv_smul_lattice`). The covering then comes from rounding
coordinates in a basis attaining the minima of `d⁻¹ Λ_V`.

These are `New.Space.exists_norm_sub_archCoords_le` and `New.Space.exists_short_basis` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean)
at `bc0e48a9c6` (Apache 2.0, descended from lsernau/grh-lean). There the covering comes from a
transference argument by induction on the dimension, with the lattice scaled by `2 / d`; here the
existing Gaussian transference bounds the last minimum instead, with the lattice scaled by
`1 / d`.
-/

public section

open Module NumberField
open scoped Pointwise nonZeroDivisors

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {N : ℕ}

/-- **Covering by a scaled lattice of a frame of any signs.** If a nonzero `d` lies in the
different of `E`, every point `u` of the archimedean coordinate space lies within
`([E : ℚ] · n)² / (2 λ(V))` of the archimedean coordinates of `d⁻¹ a` for some `a ∈ Λ_V`, where
`n` is the rank. -/
theorem exists_mem_lattice_norm_sub_archCoords_inv_smul_le {d : E} (hd₀ : d ≠ 0)
    (hd : d ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))
    (u : EuclideanSpace ℂ (ι × InfinitePlace E)) :
    ∃ a ∈ V.lattice, ‖u - V.archCoords (d⁻¹ • a)‖ ≤
      (finrank ℚ E * Fintype.card ι) ^ 2 / (2 * V.firstMinimum) := by
  have hmin := V.firstMinimum_pos
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, zero_mem _, ?_⟩
    rw [smul_zero, Subsingleton.elim u (V.archCoords 0), sub_self, norm_zero]
    positivity
  let D := Units.mk0 d hd₀
  let L := D⁻¹ • V.lattice.restrictScalars ℤ
  have : L.IsFullLattice ℚ := Submodule.IsFullLattice.pointwise_smul _ _
  have hdim := V.finrank_euclideanSpace_eq_finrank_mul_card
  have hm : 0 < finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) := by
    rw [hdim]
    exact Nat.mul_pos finrank_pos Fintype.card_pos
  obtain ⟨_, ⟨_, hy, rfl⟩, hux⟩ :=
    (L.map (V.traceCoords.restrictScalars ℤ)).exists_mem_norm_sub_le_finrank_mul_successiveMin_last
      hm ((√2 : ℝ) • u)
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
  refine ⟨a, ha, ?_⟩
  have hlast := ZLattice.successiveMin_le_finrank_div_of_le_norm_dual _
    (V.two_le_finrank_euclideanSpace hm) (by positivity : 0 < √2 * V.firstMinimum)
    (fun _ hv hv₀ ↦ V.le_norm_of_mem_dual_map_traceCoords_inv_smul_lattice (d := D) hd hv hv₀)
    ⟨_, Nat.sub_one_lt hm.ne'⟩
  -- `D⁻¹ • a` is the scalar multiple `d⁻¹ • a` in `E^n`.
  have hDa : D⁻¹ • a = d⁻¹ • a := by rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [LinearMap.restrictScalars_apply, traceCoords_apply, hDa, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hux
  have hux' := hux.trans (mul_le_mul_of_nonneg_left hlast (Nat.cast_nonneg _))
  rw [hdim, Nat.cast_mul] at hux'
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [← le_div_iff₀' h2] at hux'
  refine hux'.trans (le_of_eq ?_)
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- **Covering by the lattice of a frame of any signs.** If a positive integer `N` lies in the
different of `E`, every point `u` of the archimedean coordinate space lies within
`([E : ℚ] · n)² · N / (2 λ(V))` of the archimedean coordinates of some vector of `Λ_V`, where `n`
is the rank. -/
theorem exists_mem_lattice_norm_sub_archCoords_le (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (u : EuclideanSpace ℂ (ι × InfinitePlace E)) :
    ∃ a ∈ V.lattice, ‖u - V.archCoords a‖ ≤
      (finrank ℚ E * Fintype.card ι) ^ 2 * N / (2 * V.firstMinimum) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  obtain ⟨a, ha, hu⟩ := V.exists_mem_lattice_norm_sub_archCoords_inv_smul_le
    (Nat.cast_ne_zero.mpr hN) (by simpa using FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ hNd)
    ((N : ℝ)⁻¹ • u)
  refine ⟨a, ha, ?_⟩
  -- The coordinates of `a` are `N` times those of `N⁻¹ a`.
  have hNa : V.archCoords a = (N : ℝ) • V.archCoords ((N : E)⁻¹ • a) := by
    rw [Nat.cast_smul_eq_nsmul, ← archCoords_nsmul, ← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀
      (Nat.cast_ne_zero.mpr hN)]
  have heq : u - V.archCoords a =
      (N : ℝ) • ((N : ℝ)⁻¹ • u - V.archCoords ((N : E)⁻¹ • a)) := by
    rw [smul_sub, smul_inv_smul₀ hN'.ne', hNa]
  rw [heq, norm_smul, Real.norm_of_nonneg hN'.le]
  calc _ ≤ (N : ℝ) * ((finrank ℚ E * Fintype.card ι) ^ 2 / (2 * V.firstMinimum)) := by gcongr
    _ = _ := by ring

/-- **Short bases for frames of any signs.** If a positive integer `N` lies in the different of
`E`, then `Λ_V` contains a basis of `E^n` over `E` whose vectors have length at most
`[E : ℚ] · n · N / (2 λ(V))`, where `n` is the rank. The vectors need not form a basis over the
ring of integers. -/
theorem exists_basis_mem_lattice_vectorLength_le (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ V.lattice ∧
      V.vectorLength (b i) ≤ finrank ℚ E * Fintype.card ι * N / (2 * V.firstMinimum) := by
  have hmin := V.firstMinimum_pos
  let R : ℝ := finrank ℚ E * Fintype.card ι * N / (√2 * V.firstMinimum)
  obtain ⟨b, hb⟩ := V.exists_basis_traceCoords_sq_le_of_minima V.lattice (B := R ^ 2) fun i ↦
    pow_le_pow_left₀ (ZLattice.successiveMin_nonneg _ _ _)
      (V.successiveMin_map_traceCoords_lattice_le hN hNd i) 2
  refine ⟨b, fun i ↦ ⟨(hb i).1, ?_⟩⟩
  have hR : 0 ≤ R := by positivity
  have h := (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp (hb i).2
  rw [norm_traceCoords, ← le_div_iff₀' (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  simp only [R]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- **Short bases of moved lattices.** There is `K ≥ 0` such that, for every `g`, the lattice of
`V · g` contains a basis of `E^n` over `E` whose vectors have length at most `K ht_V(g)`. -/
theorem exists_basis_mem_lattice_vectorLength_le_mul_height :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : adelicUnitaryGroup E s, ∃ b : Basis ι E (ι → E), ∀ j,
      b j ∈ (MulOpposite.op g • V).lattice ∧
        (MulOpposite.op g • V).vectorLength (b j) ≤ K * V.height g := by
  -- `N = |N(𝔇)|` is a positive integer in the different `𝔇`.
  set N := Ideal.absNorm (differentIdeal ℤ (𝓞 E))
  have hN : N ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot
  refine ⟨finrank ℚ E * Fintype.card ι * N / 2, by positivity, fun g ↦ ?_⟩
  obtain ⟨b, hb⟩ := (MulOpposite.op g • V).exists_basis_mem_lattice_vectorLength_le hN
    (Ideal.absNorm_mem _)
  refine ⟨b, fun j ↦ ⟨(hb j).1, (hb j).2.trans_eq ?_⟩⟩
  rw [height_def]
  ring

end TauCeti.FramedHermitianSpace

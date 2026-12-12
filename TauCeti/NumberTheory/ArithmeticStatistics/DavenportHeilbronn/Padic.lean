/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.Basic
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Algebra.Polynomial.Cubic

/-!
# The p-adic Davenport–Heilbronn set

The integral sieve `TauCeti.Cubic.davenportHeilbronnSet` tests cubic maximality at a prime.
The integral and p-adic sieves are both pullbacks of `davenportHeilbronnResidues` modulo
`p²`. This makes the p-adic set compact and open, with the integral sieve as its integral
points. These points are dense in the p-adic set.

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*,
  Proc. Roy. Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, §3, the set `Uₚ` after Lemma 13 and Theorem 14.
-/

public section

open scoped MatrixGroups Pointwise

namespace TauCeti.Cubic

variable (p : ℕ) [Fact p.Prime]

/-- The p-adic Davenport–Heilbronn set of binary cubics, given by the allowed classes
modulo `p²`. See `mem_padicDavenportHeilbronnSet_iff` for the intrinsic p-adic test. -/
noncomputable def padicDavenportHeilbronnSet : Set (Cubic ℤ_[p]) :=
  Cubic.map (PadicInt.toZModPow 2) ⁻¹' davenportHeilbronnResidues p

/-- Reduction modulo `p²` detects membership in the p-adic sieve. -/
theorem padicDavenportHeilbronnSet_eq_preimage :
    padicDavenportHeilbronnSet p =
      Cubic.map (PadicInt.toZModPow 2) ⁻¹' davenportHeilbronnResidues p := (rfl)

variable {p}

/-- A p-adic cubic lies in the sieve precisely if it is nonzero modulo `p` and no
`GL₂(ℤ_[p])`-translate has its first two coefficients divisible by `p²` and `p`, respectively. -/
theorem mem_padicDavenportHeilbronnSet_iff {P : Cubic ℤ_[p]} :
    P ∈ padicDavenportHeilbronnSet p ↔
      P.map PadicInt.toZMod ≠ 0 ∧
      ∀ g : GL (Fin 2) ℤ_[p], ¬ ((p : ℤ_[p]) ^ 2 ∣ (g • P).a ∧ (p : ℤ_[p]) ∣ (g • P).b) := by
  have h : (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).comp
      (PadicInt.toZModPow 2) = (PadicInt.toZMod (p := p)) := by
    ext x
    simpa only [RingHom.comp_apply, ZMod.castHom_apply] using
      PadicInt.cast_toZModPow_eq_toZMod (by decide : 2 ≠ 0) x
  rw [padicDavenportHeilbronnSet_eq_preimage, Set.mem_preimage,
    Cubic.map_mem_davenportHeilbronnResidues_iff,
    Cubic.map_map, h]
  simp only [PadicInt.toZModPow_eq_zero_iff_dvd,
    PadicInt.cast_toZModPow_eq_toZMod (by decide : 2 ≠ 0), PadicInt.toZMod_eq_zero_iff_dvd]

/-- Changing variables over the p-adic integers preserves the local condition. -/
@[simp] theorem smul_mem_padicDavenportHeilbronnSet_iff (g : GL (Fin 2) ℤ_[p])
    {P : Cubic ℤ_[p]} :
    g • P ∈ padicDavenportHeilbronnSet p ↔ P ∈ padicDavenportHeilbronnSet p := by
  simp only [padicDavenportHeilbronnSet_eq_preimage, Set.mem_preimage, ← Cubic.smul_map,
    smul_mem_davenportHeilbronnResidues_iff]

/-- The p-adic sieve is invariant under all invertible p-adic changes of variables. -/
@[simp] theorem smul_padicDavenportHeilbronnSet (p : ℕ) [Fact p.Prime] (g : GL (Fin 2) ℤ_[p]) :
    g • padicDavenportHeilbronnSet p = padicDavenportHeilbronnSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_padicDavenportHeilbronnSet_iff]

/-- The integral points of the p-adic sieve are exactly the integral Davenport–Heilbronn set. -/
@[simp] theorem map_intCast_mem_padicDavenportHeilbronnSet_iff {P : Cubic ℤ} :
    P.map (Int.castRingHom ℤ_[p]) ∈ padicDavenportHeilbronnSet p ↔
      P ∈ davenportHeilbronnSet p := by
  simp only [padicDavenportHeilbronnSet_eq_preimage, Set.mem_preimage, Cubic.map_map,
    RingHom.eq_intCast', map_intCast_mem_davenportHeilbronnResidues_iff]

variable (p)

/-- The integral sieve is the preimage of the p-adic sieve under coefficientwise cast. -/
theorem davenportHeilbronnSet_eq_preimage_padic :
    davenportHeilbronnSet p =
      Cubic.map (Int.castRingHom ℤ_[p]) ⁻¹' padicDavenportHeilbronnSet p := by
  ext P
  exact map_intCast_mem_padicDavenportHeilbronnSet_iff.symm

/-- The p-adic sieve is both open and closed in the coefficient topology. -/
theorem isClopen_padicDavenportHeilbronnSet : IsClopen (padicDavenportHeilbronnSet p) := by
  rw [padicDavenportHeilbronnSet_eq_preimage]
  exact (isClopen_discrete _).preimage (Cubic.continuous_map (PadicInt.continuous_toZModPow 2))

/-- The p-adic sieve is compact. -/
theorem isCompact_padicDavenportHeilbronnSet : IsCompact (padicDavenportHeilbronnSet p) :=
  (isClopen_padicDavenportHeilbronnSet p).isClosed.isCompact

/-- The p-adic sieve is the closure of the integral forms passing the test at `p`. -/
theorem closure_image_davenportHeilbronnSet :
    closure (Cubic.map (Int.castRingHom ℤ_[p]) '' davenportHeilbronnSet p) =
      padicDavenportHeilbronnSet p := by
  have h := isClopen_padicDavenportHeilbronnSet p
  rw [davenportHeilbronnSet_eq_preimage_padic]
  have hd : DenseRange (Int.castRingHom ℤ_[p]) := PadicInt.denseRange_intCast
  exact le_antisymm (closure_minimal (Set.image_preimage_subset _ _) h.isClosed)
    ((Cubic.denseRange_map hd).subset_closure_image_preimage_of_isOpen h.isOpen)

end TauCeti.Cubic

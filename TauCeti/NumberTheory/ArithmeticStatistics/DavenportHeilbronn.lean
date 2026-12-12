/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.ArithmeticStatistics.CubicMaximality
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Algebra.Polynomial.Cubic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The p-adic Davenport–Heilbronn set

The integral sieve `TauCeti.Cubic.davenportHeilbronnSet` tests cubic maximality at a prime.
The integral and p-adic sieves are both pullbacks of `davenportHeilbronnResidues` modulo
`p²`. This makes the p-adic set compact and open, with the integral sieve as its integral
points. These points are dense in the p-adic set.

A change of variables over the residue ring can have determinant other than ±1. Scaling its
second row makes the determinant one while preserving the bad leading-coefficient conditions.
Then `Matrix.SpecialLinearGroup.map_intCast_zmod_surjective` supplies an integral lift.
The proof of invariance adapts `TauCeti.Cubic.smul_mem_davenportHeilbronnSet_iff` to the
residue ring.

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*,
  Proc. Roy. Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, §3, the set `Uₚ` after Lemma 13 and Theorem 14.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.Cubic

variable {p : ℕ}

/-- The allowed binary cubic residue classes modulo `p²`. The second coefficient of a
translate is tested only after further reduction modulo `p`. -/
def davenportHeilbronnResidues (p : ℕ) : Set (Cubic (ZMod (p ^ 2))) :=
  {P | P.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ≠ 0 ∧
    ∀ g : GL (Fin 2) (ZMod (p ^ 2)), ¬ ((g • P).a = 0 ∧ (ZMod.cast (g • P).b : ZMod p) = 0)}

/-- The residue test uses all invertible changes of variables modulo `p²`. -/
theorem mem_davenportHeilbronnResidues_iff {P : Cubic (ZMod (p ^ 2))} :
    P ∈ davenportHeilbronnResidues p ↔
      P.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ≠ 0 ∧
      ∀ g : GL (Fin 2) (ZMod (p ^ 2)), ¬ ((g • P).a = 0 ∧ (ZMod.cast (g • P).b : ZMod p) = 0) :=
  (Iff.rfl)

/-- The residue test is invariant under the twisted action over the residue ring. -/
@[simp] theorem smul_mem_davenportHeilbronnResidues_iff (g : GL (Fin 2) (ZMod (p ^ 2)))
    {P : Cubic (ZMod (p ^ 2))} :
    g • P ∈ davenportHeilbronnResidues p ↔ P ∈ davenportHeilbronnResidues p := by
  simp only [mem_davenportHeilbronnResidues_iff, ne_eq, ← Cubic.smul_map, Cubic.smul_eq_zero_iff,
    ← mul_smul]
  exact Iff.rfl.and ((Group.mulRight_bijective g).surjective.forall
    (p := fun k ↦ ¬ ((k • P).a = 0 ∧ (ZMod.cast (k • P).b : ZMod p) = 0))).symm

/-- A bad translate of a residue class can always be witnessed by an integral matrix.
Multiplying the second row by a unit scales the leading coefficient by the inverse unit
and leaves the next coefficient unchanged under the twisted action. -/
private theorem exists_bad_int_translate {P : Cubic (ZMod (p ^ 2))}
    (g : GL (Fin 2) (ZMod (p ^ 2))) (ha : (g • P).a = 0)
    (hb : (ZMod.cast (g • P).b : ZMod p) = 0) :
    ∃ s : SL(2, ℤ),
      let t := GeneralLinearGroup.map (Int.castRingHom (ZMod (p ^ 2))) (SpecialLinearGroup.toGL s)
      (t • P).a = 0 ∧ (ZMod.cast (t • P).b : ZMod p) = 0 := by
  let u := (GeneralLinearGroup.det g)⁻¹
  have hdet : diagGL ![1, u] * g ∈
      (SpecialLinearGroup.toGL : SL(2, ZMod (p ^ 2)) →* _).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul,
      det_diagGL_one_left, inv_mul_cancel]
  obtain ⟨s, hs⟩ := hdet
  obtain ⟨t, ht⟩ := SpecialLinearGroup.map_intCast_zmod_surjective s
  refine ⟨t, ?_⟩
  dsimp only
  rw [← SpecialLinearGroup.toGL_map, ht, hs, mul_smul]
  generalize g • P = Q at ha hb ⊢
  have hnext : (diagGL ![1, u] • Q).b = Q.b := by
    rw [Cubic.smul_b, det_diagGL_one_left]
    simp [diagGL_apply, mul_comm Q.b, ← mul_assoc]
  rw [hnext, Cubic.smul_a]
  exact ⟨by simp [diagGL_apply, ha], hb⟩

/-- For any reduction to `ℤ/p²ℤ`, the translate test can be performed before reduction. -/
private theorem _root_.Cubic.map_mem_davenportHeilbronnResidues_iff {R : Type*} [CommRing R]
    (P : Cubic R) (φ : R →+* ZMod (p ^ 2)) :
    P.map φ ∈ davenportHeilbronnResidues p ↔
      (P.map φ).map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ≠ 0 ∧
      ∀ g : GL (Fin 2) R, ¬ (φ (g • P).a = 0 ∧ (ZMod.cast (φ (g • P).b) : ZMod p) = 0) := by
  rw [mem_davenportHeilbronnResidues_iff]
  refine Iff.rfl.and ⟨fun h g ↦ ?_, fun h g ⟨ha, hb⟩ ↦ ?_⟩
  · simpa only [Cubic.smul_map, Cubic.map_a, Cubic.map_b] using h (GeneralLinearGroup.map φ g)
  · obtain ⟨s, hs⟩ := exists_bad_int_translate g ha hb
    let t := GeneralLinearGroup.map (Int.castRingHom R) (SpecialLinearGroup.toGL s)
    have ht : GeneralLinearGroup.map φ t =
        GeneralLinearGroup.map (Int.castRingHom (ZMod (p ^ 2))) (SpecialLinearGroup.toGL s) := by
      ext i j
      simp [t]
    apply h t
    simp only [← ht, Cubic.smul_map, Cubic.map_a, Cubic.map_b] at hs
    exact hs

/-- The integral sieve is exactly the pullback of the residue test, even for composite
moduli. In particular testing all residue matrices introduces no extra obstructions. -/
@[simp] theorem map_intCast_mem_davenportHeilbronnResidues_iff {P : Cubic ℤ} :
    P.map (Int.castRingHom (ZMod (p ^ 2))) ∈ davenportHeilbronnResidues p ↔
      P ∈ davenportHeilbronnSet p := by
  simp only [Cubic.map_mem_davenportHeilbronnResidues_iff, Cubic.map_map, RingHom.eq_intCast',
    mem_davenportHeilbronnSet_iff, ← Cubic.map_intCast_zmod_eq_zero_iff]
  simp only [Int.coe_castRingHom, ZMod.cast_intCast (dvd_pow_self p (by decide : 2 ≠ 0)),
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow]

variable (p) [Fact p.Prime]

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
    exact PadicInt.cast_toZModPow_eq_toZMod (by decide : 2 ≠ 0) x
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

/-- The integral points of the p-adic sieve are exactly the integral Davenport–Heilbronn set. -/
@[simp] theorem map_intCast_mem_padicDavenportHeilbronnSet_iff {P : Cubic ℤ} :
    P.map (Int.castRingHom ℤ_[p]) ∈ padicDavenportHeilbronnSet p ↔
      P ∈ davenportHeilbronnSet p := by
  simp only [padicDavenportHeilbronnSet_eq_preimage, Set.mem_preimage, Cubic.map_map,
    RingHom.eq_intCast', map_intCast_mem_davenportHeilbronnResidues_iff]

variable (p)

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
  have he : davenportHeilbronnSet p =
      Cubic.map (Int.castRingHom ℤ_[p]) ⁻¹' padicDavenportHeilbronnSet p := by
    ext P
    simp
  rw [he]
  have hd : DenseRange (Int.castRingHom ℤ_[p]) := PadicInt.denseRange_intCast
  exact le_antisymm (closure_minimal (Set.image_preimage_subset _ _) h.isClosed)
    ((Cubic.denseRange_map hd).subset_closure_image_preimage_of_isOpen h.isOpen)

end TauCeti.Cubic

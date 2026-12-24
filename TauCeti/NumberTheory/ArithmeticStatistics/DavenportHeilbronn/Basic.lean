/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.ZMod
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-!
# The Davenport–Heilbronn sieve for binary cubics

For a prime `p`, the integral Davenport–Heilbronn set `Uₚ` consists of the binary cubics
that are nonzero modulo `p` and have no twisted `GL₂(ℤ)`-translate with `p² ∣ a` and `p ∣ b`.
It is invariant under the twisted action and contains every cubic whose discriminant is
not divisible by `p²`.

The sieve is the pullback of `davenportHeilbronnResidues` modulo `p²`. Whenever a residue
matrix witnesses both coefficient vanishings, the reduction of a determinant-one integral
matrix witnesses the same two vanishings. Thus allowing all invertible residue matrices
does not exclude any more integral forms. The comparison holds for any natural number `p`.

For a prime `p` and a form in normal position, nonzero modulo `p` with `p ∣ a` and `p ∣ b`, the
test reduces to the single condition `p² ∤ a`
(`TauCeti.Cubic.mem_davenportHeilbronnSet_iff_not_sq_dvd_a`, and
`TauCeti.Cubic.mem_davenportHeilbronnResidues_iff_a_ne_zero` modulo `p²`): the translates that could
witness a failure fix `(1 : 0)` modulo `p`.

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*,
  Proc. Roy. Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, §3, the set `Uₚ` after Lemma 13 and Theorem 14.
-/

public section

open Matrix
open scoped MatrixGroups Pointwise

namespace TauCeti.Cubic

/-- An integral binary cubic form lies in the Davenport–Heilbronn set at `p` if its
reduction modulo `p` is nonzero and no integral `GL₂`-translate has its first two
coefficients divisible by `p²` and `p`, respectively. -/
def davenportHeilbronnSet (p : ℕ) : Set (Cubic ℤ) :=
  {P | P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b)}

/-- Membership in `davenportHeilbronnSet p` excludes simultaneous divisibility of the
four coefficients by `p`, and the two leading-coefficient divisibilities on every translate.
Use this lemma explicitly to expand membership; `simp` instead removes translates with
`smul_mem_davenportHeilbronnSet_iff` without expanding the coefficients. -/
theorem mem_davenportHeilbronnSet_iff {p : ℕ} {P : Cubic ℤ} :
    P ∈ davenportHeilbronnSet p ↔
      (¬ ((p : ℤ) ∣ P.a ∧ (p : ℤ) ∣ P.b ∧ (p : ℤ) ∣ P.c ∧ (p : ℤ) ∣ P.d)) ∧
      ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b) :=
  (P.map_intCast_zmod_eq_zero_iff p).not.and Iff.rfl

variable {p : ℕ}

/-- A binary cubic class modulo `p²` is allowed if it is nonzero modulo `p` and no twisted
`GL₂(ℤ/p²ℤ)`-translate has both leading coefficient zero modulo `p²` and second coefficient
zero modulo `p`. -/
def davenportHeilbronnResidues (p : ℕ) : Set (Cubic (ZMod (p ^ 2))) :=
  {P | P.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ≠ 0 ∧
    ∀ g : GL (Fin 2) (ZMod (p ^ 2)), ¬ ((g • P).a = 0 ∧ (ZMod.cast (g • P).b : ZMod p) = 0)}

/-- Membership in `davenportHeilbronnResidues p` requires nonzero reduction modulo `p`
and excludes simultaneous vanishing of the first two coefficients modulo `p²` and `p`,
respectively, on every twisted translate. -/
theorem mem_davenportHeilbronnResidues_iff {P : Cubic (ZMod (p ^ 2))} :
    P ∈ davenportHeilbronnResidues p ↔
      P.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ≠ 0 ∧
      ∀ g : GL (Fin 2) (ZMod (p ^ 2)), ¬ ((g • P).a = 0 ∧ (ZMod.cast (g • P).b : ZMod p) = 0) :=
  (Iff.rfl)

/-- The residue test is invariant under the twisted action over the residue ring. -/
@[simp] theorem smul_mem_davenportHeilbronnResidues_iff (g : GL (Fin 2) (ZMod (p ^ 2)))
    {P : Cubic (ZMod (p ^ 2))} :
    g • P ∈ davenportHeilbronnResidues p ↔ P ∈ davenportHeilbronnResidues p := by
  -- MulAction.orbit_smul reindexes the translates of g • P as translates of P.
  have test (Q : Cubic (ZMod (p ^ 2))) :
      (∀ F ∈ MulAction.orbit (GL (Fin 2) (ZMod (p ^ 2))) Q,
        ¬ (F.a = 0 ∧ (ZMod.cast F.b : ZMod p) = 0)) ↔
      ∀ k : GL (Fin 2) (ZMod (p ^ 2)), ¬ ((k • Q).a = 0 ∧ (ZMod.cast (k • Q).b : ZMod p) = 0) :=
    by simp only [MulAction.orbit, Set.forall_mem_range]
  simp only [mem_davenportHeilbronnResidues_iff, ne_eq, ← Cubic.smul_map, Cubic.smul_eq_zero_iff,
    ← test, MulAction.orbit_smul]

/-- Every invertible residue matrix preserves the set of allowed classes. -/
@[simp] theorem smul_davenportHeilbronnResidues (p : ℕ) (g : GL (Fin 2) (ZMod (p ^ 2))) :
    g • davenportHeilbronnResidues p = davenportHeilbronnResidues p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_davenportHeilbronnResidues_iff]

/-- If a residue matrix makes the first two coefficients vanish modulo `p²` and `p`,
respectively, the reduction of some determinant-one integral matrix does so too. -/
private theorem exists_bad_int_translate {P : Cubic (ZMod (p ^ 2))}
    (g : GL (Fin 2) (ZMod (p ^ 2))) (ha : (g • P).a = 0)
    (hb : (ZMod.cast (g • P).b : ZMod p) = 0) :
    ∃ s : SL(2, ℤ),
      let t := SpecialLinearGroup.mapGL (ZMod (p ^ 2)) s
      (t • P).a = 0 ∧ (ZMod.cast (t • P).b : ZMod p) = 0 := by
  -- Taking the inverse of the special linear factor of g⁻¹ scales the second row of g
  -- by its inverse determinant. Lift this normalized matrix using surjectivity on SL₂.
  obtain ⟨s, hs⟩ := SpecialLinearGroup.map_intCast_zmod_surjective (g⁻¹).slFactor⁻¹
  refine ⟨s, ?_⟩
  simp only [SpecialLinearGroup.mapGL, MonoidHom.comp_apply, algebraMap_int_eq, hs, map_inv,
    GeneralLinearGroup.toGL_slFactor, _root_.mul_inv_rev, inv_inv, mul_smul]
  obtain ⟨h₁, h₂⟩ := Cubic.smul_a_b_of_coe_eq_diagonal _ (g • P)
    (diagGL_coe_fin_two 1 (GeneralLinearGroup.det g)⁻¹)
  rw [h₁, h₂, ha, mul_zero]
  exact ⟨rfl, hb⟩

/-- For any reduction to `ℤ/p²ℤ`, the translate test can be performed before reduction. -/
theorem _root_.Cubic.map_mem_davenportHeilbronnResidues_iff {R : Type*} [CommRing R]
    (P : Cubic R) (φ : R →+* ZMod (p ^ 2)) :
    P.map φ ∈ davenportHeilbronnResidues p ↔
      (P.map φ).map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ≠ 0 ∧
      ∀ g : GL (Fin 2) R, ¬ (φ (g • P).a = 0 ∧ (ZMod.cast (φ (g • P).b) : ZMod p) = 0) := by
  rw [mem_davenportHeilbronnResidues_iff]
  refine Iff.rfl.and ⟨fun h g ↦ ?_, fun h g ⟨ha, hb⟩ ↦ ?_⟩
  · simpa only [Cubic.smul_map, Cubic.map_a, Cubic.map_b] using h (GeneralLinearGroup.map φ g)
  · obtain ⟨s, hs⟩ := exists_bad_int_translate g ha hb
    apply h (SpecialLinearGroup.mapGL R s)
    simpa only [← SpecialLinearGroup.map_mapGL_int φ s, Cubic.smul_map, Cubic.map_a,
      Cubic.map_b] using hs

/-- The integral sieve is exactly the pullback of the residue test, even for composite
moduli. In particular testing all residue matrices introduces no extra obstructions. -/
@[simp] theorem map_intCast_mem_davenportHeilbronnResidues_iff {P : Cubic ℤ} :
    P.map (Int.castRingHom (ZMod (p ^ 2))) ∈ davenportHeilbronnResidues p ↔
      P ∈ davenportHeilbronnSet p := by
  simp only [Cubic.map_mem_davenportHeilbronnResidues_iff, Cubic.map_map, RingHom.eq_intCast',
    mem_davenportHeilbronnSet_iff, ← Cubic.map_intCast_zmod_eq_zero_iff]
  simp only [Int.coe_castRingHom, ZMod.cast_intCast (dvd_pow_self p (by decide : 2 ≠ 0)),
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow]

/-- The integral sieve is the preimage of the allowed residue classes modulo `p²`. -/
theorem davenportHeilbronnSet_eq_preimage_residues (p : ℕ) :
    davenportHeilbronnSet p =
      Cubic.map (Int.castRingHom (ZMod (p ^ 2))) ⁻¹' davenportHeilbronnResidues p := by
  ext P
  exact map_intCast_mem_davenportHeilbronnResidues_iff.symm

/-- Two integral binary cubics with the same reduction modulo `p²` have equivalent membership
in `davenportHeilbronnSet p`. No primality assumption on `p` is needed.
This is not a simp lemma: neither form is a canonical representative of the reduction. -/
theorem mem_davenportHeilbronnSet_iff_of_map_eq {p : ℕ} {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod (p ^ 2))) = Q.map (Int.castRingHom (ZMod (p ^ 2)))) :
    P ∈ davenportHeilbronnSet p ↔ Q ∈ davenportHeilbronnSet p := by
  rw [davenportHeilbronnSet_eq_preimage_residues, Set.mem_preimage, Set.mem_preimage, h]

/-- An integral matrix translate belongs to the Davenport–Heilbronn set at `p` exactly when
the original form does. -/
@[simp] theorem smul_mem_davenportHeilbronnSet_iff {p : ℕ} (g : GL (Fin 2) ℤ) {P : Cubic ℤ} :
    g • P ∈ davenportHeilbronnSet p ↔ P ∈ davenportHeilbronnSet p := by
  simp only [davenportHeilbronnSet_eq_preimage_residues, Set.mem_preimage, ← Cubic.smul_map,
    smul_mem_davenportHeilbronnResidues_iff]

/-- The Davenport–Heilbronn set at `p` is fixed under the pointwise action of every
integral `GL₂` matrix. -/
@[simp] theorem smul_davenportHeilbronnSet (p : ℕ) (g : GL (Fin 2) ℤ) :
    g • davenportHeilbronnSet p = davenportHeilbronnSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_davenportHeilbronnSet_iff]

/-- A form in the Davenport–Heilbronn set at `p` is nonzero modulo `p`. -/
theorem map_ne_zero_of_mem_davenportHeilbronnSet {p : ℕ} {P : Cubic ℤ}
    (hP : P ∈ davenportHeilbronnSet p) : P.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h ↦
  (mem_davenportHeilbronnSet_iff.mp hP).1 ((P.map_intCast_zmod_eq_zero_iff p).mp h)

/-- The zero form is not in the Davenport–Heilbronn set at any `p`. -/
@[simp]
theorem zero_notMem_davenportHeilbronnSet (p : ℕ) : (0 : Cubic ℤ) ∉ davenportHeilbronnSet p :=
  fun h ↦ (mem_davenportHeilbronnSet_iff.mp h).1 ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩

/-- A form with `p² ∣ a` and `p ∣ b` is not in the Davenport–Heilbronn set at `p`: the identity
matrix is a witness. -/
theorem notMem_davenportHeilbronnSet_of_sq_dvd_a_of_dvd_b {p : ℕ} {P : Cubic ℤ}
    (ha : (p : ℤ) ^ 2 ∣ P.a) (hb : (p : ℤ) ∣ P.b) : P ∉ davenportHeilbronnSet p := fun h ↦
  (mem_davenportHeilbronnSet_iff.mp h).2 1 (by rw [one_smul]; exact ⟨ha, hb⟩)

section NormalPosition

/-! ### Forms with a multiple zero at `(1 : 0)` -/

variable [Fact p.Prime]

/-- **The Davenport–Heilbronn test in normal position.** A class modulo `p²` whose reduction
modulo `p` is nonzero with `a ≡ b ≡ 0 (mod p)` passes the test exactly when `a ≢ 0 (mod p²)`.
The translates that could witness a failure fix `(1 : 0)` modulo `p`, and on those the condition
`a ≡ 0 (mod p²)` does not change. -/
theorem mem_davenportHeilbronnResidues_iff_a_ne_zero {P : Cubic (ZMod (p ^ 2))}
    (hP : P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) ≠ 0)
    (ha : (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).a = 0)
    (hb : (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).b = 0) :
    P ∈ davenportHeilbronnResidues p ↔ P.a ≠ 0 := by
  set π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hπb : π P.b = 0 := by rwa [← Cubic.map_b]
  have hsq : p * p = p ^ 2 := (sq p).symm
  rw [mem_davenportHeilbronnResidues_iff]
  refine ⟨fun h ha₀ ↦ h.2 1 ⟨by rwa [one_smul], by rw [one_smul, ← ZMod.castHom_apply]; exact hπb⟩,
    fun ha₀ ↦ ⟨hP, fun g ⟨hga, hgb⟩ ↦ ha₀ ?_⟩⟩
  -- Modulo `p` the translate keeps the multiple zero at `(1 : 0)`, so `g₀₁ ≡ 0 (mod p)`.
  set gp := GeneralLinearGroup.map π g
  have hgp : (gp • P.map π).a = 0 ∧ (gp • P.map π).b = 0 := by
    rw [Cubic.smul_map, Cubic.map_a, Cubic.map_b, hga, map_zero, ZMod.castHom_apply, hgb]
    exact ⟨rfl, rfl⟩
  have h01 : π (g 0 1) = 0 := by
    rw [← GeneralLinearGroup.map_apply]
    exact (Cubic.smul_a_eq_zero_and_smul_b_eq_zero_iff gp hP ha hb).mp hgp
  -- Then `g₀₀` is a unit, and `(g • P).a = det(g)⁻¹ g₀₀³ a` modulo `p²`.
  have h00 : IsUnit (g 0 0) := by
    refine IsUnit.of_map π _ (Ne.isUnit fun h00 ↦ gp.det_ne_zero ?_)
    simp only [det_fin_two, gp, GeneralLinearGroup.map_apply, h00, h01, zero_mul, sub_zero]
  have hb01 : P.b * g 0 1 = 0 := ZMod.mul_eq_zero_of_castHom_eq_zero p hsq dvd_rfl hπb h01
  have h0101 : g 0 1 * g 0 1 = 0 := ZMod.mul_eq_zero_of_castHom_eq_zero p hsq dvd_rfl h01 h01
  rw [Cubic.smul_a, Units.mul_right_eq_zero] at hga
  have hga' : P.a * g 0 0 ^ 3 = 0 := by
    linear_combination hga - g 0 0 ^ 2 * hb01 - (P.c * g 0 0 + P.d * g 0 1) * h0101
  exact (h00.pow 3).mul_left_eq_zero.mp hga'

/-- **The Davenport–Heilbronn set in normal position.** An integral binary cubic form that is
nonzero modulo `p`, with `p ∣ a` and `p ∣ b`, lies in `U_p` exactly when `p² ∤ a`. -/
theorem mem_davenportHeilbronnSet_iff_not_sq_dvd_a {P : Cubic ℤ}
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) (ha : (p : ℤ) ∣ P.a) (hb : (p : ℤ) ∣ P.b) :
    P ∈ davenportHeilbronnSet p ↔ ¬ (p : ℤ) ^ 2 ∣ P.a := by
  rw [← map_intCast_mem_davenportHeilbronnResidues_iff,
    mem_davenportHeilbronnResidues_iff_a_ne_zero (by rwa [Cubic.map_castHom_map_intCast])
      (by
        rw [Cubic.map_castHom_map_intCast, Cubic.map_a, eq_intCast,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast ha)
      (by
        rw [Cubic.map_castHom_map_intCast, Cubic.map_b, eq_intCast,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hb),
    Cubic.map_a, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

end NormalPosition

/-- An integral cubic `P` lies in `davenportHeilbronnSet p` if `p²` does not divide its
discriminant. No primality assumption on `p` is needed. -/
theorem mem_davenportHeilbronnSet_of_not_sq_dvd_discr {p : ℕ} {P : Cubic ℤ}
    (h : ¬ (p : ℤ) ^ 2 ∣ P.discr) : P ∈ davenportHeilbronnSet p := by
  have discr_regroup (Q : Cubic ℤ) :
      Q.discr = Q.a * (Q.c * (18 * Q.b * Q.d - 4 * Q.c ^ 2) - Q.a * (27 * Q.d ^ 2)) +
        Q.b ^ 2 * (Q.c ^ 2 - 4 * Q.b * Q.d) := by
    simp only [Cubic.discr]
    ring
  rw [mem_davenportHeilbronnSet_iff]
  constructor
  · rintro ⟨ha, hb, hc, _⟩
    apply h
    have htail : (p : ℤ) ∣
        P.c * (18 * P.b * P.d - 4 * P.c ^ 2) - P.a * (27 * P.d ^ 2) :=
      (hc.mul_right _).sub (ha.mul_right _)
    rw [discr_regroup P]
    refine dvd_add ?_ ((pow_dvd_pow_of_dvd hb 2).mul_right _)
    rw [pow_two]
    exact mul_dvd_mul ha htail
  · rintro g ⟨ha, hb⟩
    have hQ : (p : ℤ) ^ 2 ∣ (g • P).discr := by
      rw [discr_regroup (g • P)]
      exact (ha.mul_right _).add ((pow_dvd_pow_of_dvd hb 2).mul_right _)
    have hdet : IsUnit ((↑(Matrix.GeneralLinearGroup.det g) : ℤ) ^ 2) :=
      (Matrix.GeneralLinearGroup.det g).isUnit.pow 2
    apply h
    rw [Cubic.discr_smul] at hQ
    exact hdet.dvd_mul_left.mp hQ

end TauCeti.Cubic

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeakHeckeLaurentAction.Basic

import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets

/-!
# Algebra of level-one Hecke operators on weak modular forms

This file proves the product formula, coprime multiplicativity, prime and prime-power recursions,
and commutativity for the level-one Hecke slash operators on the full weak-form space.
-/

public section

open Asymptotics Filter Function Matrix Polynomial UpperHalfPlane FixedDetMatrices HeckeRing.GL2
  HeckeRing.GLn
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm Manifold Topology
open scoped IsMulCommutative

namespace TauCeti

/-- The determinant-one Hecke slash sum is the identity on functions. -/
@[simp] theorem heckeSlashLevelOne_one (k : ℤ) (f : ℍ → ℂ) :
    _root_.TauCeti.heckeSlashLevelOne k 1 f = f := by
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    Nat.divisorsAntidiagonal_one]
  simp

private theorem sum_divisorsAntidiagonal_mul_of_coprime {M : Type*} [AddCommMonoid M]
    {m n : ℕ} (hmn : m.Coprime n) (F : ℕ → ℕ → M) :
    (∑ z ∈ (m * n).divisorsAntidiagonal, F z.1 z.2) =
      ∑ x ∈ m.divisorsAntidiagonal, ∑ y ∈ n.divisorsAntidiagonal,
        F (x.1 * y.1) (x.2 * y.2) := by
  rw [Nat.sum_divisorsAntidiagonal, hmn.divisors_mul, Finset.sum_map]
  change (∑ p ∈ (m.divisors ×ˢ n.divisors).attach,
    F (p.val.1 * p.val.2) (m * n / (p.val.1 * p.val.2))) = _
  refine (Finset.sum_attach (m.divisors ×ˢ n.divisors)
    (fun p ↦ F (p.1 * p.2) (m * n / (p.1 * p.2)))).trans ?_
  rw [Finset.sum_product]
  change (∑ x ∈ m.divisors, ∑ y ∈ n.divisors,
    F (x * y) (m * n / (x * y))) = _
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun a b ↦ ∑ y ∈ n.divisorsAntidiagonal, F (a * y.1) (b * y.2))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b ↦ F (x * a) (m / x * b))]
  apply Finset.sum_congr rfl
  intro y hy
  apply congrArg (F (x * y))
  have hxd := Nat.dvd_of_mem_divisors hx
  have hyd := Nat.dvd_of_mem_divisors hy
  have hnum : m * n = (x * y) * (m / x * (n / y)) := by
    calc
      m * n = (x * (m / x)) * (y * (n / y)) := by
        rw [Nat.mul_div_cancel' hxd, Nat.mul_div_cancel' hyd]
      _ = (x * y) * (m / x * (n / y)) := by ring
  rw [hnum, Nat.mul_div_cancel_left _
    (Nat.mul_pos (Nat.pos_of_mem_divisors hx) (Nat.pos_of_mem_divisors hy))]

private theorem heckeSlashUpperTri_finset_sum {ι : Type*} {k : ℤ} {p : ℕ} (s : Finset ι)
    (F : ι → ℍ → ℂ) :
    heckeSlashUpperTri k p (∑ i ∈ s, F i) =
      ∑ i ∈ s, heckeSlashUpperTri k p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

private theorem slash_scaleRep_slash_T {k : ℤ} {d : ℕ} [NeZero d] {f : ℍ → ℂ}
    (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    (f ∣[k] (scaleRep d : GL (Fin 2) ℚ)) ∣[k]
        (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
      f ∣[k] (scaleRep d : GL (Fin 2) ℚ) := by
  have hTpow : f ∣[k] (mapGL ℚ (ModularGroup.T ^ d) : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL, map_pow, ← zpow_natCast]
    exact slash_zpow_eq_self_of_slash_eq k f
      (by rwa [ModularForm.rat_slash_mapGL] at hT) d
  have hmat : scaleRep d * (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
      mapGL ℚ (ModularGroup.T ^ d) * scaleRep d := by
    rw [show (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
        mapGL ℚ (ModularGroup.T ^ (1 : ℕ)) by rw [pow_one],
      ModularGroup.mapGL_T_pow_eq_upperRightHom,
      ModularGroup.mapGL_T_pow_eq_upperRightHom]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_scaleRep d (Nat.pos_of_neZero d)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.upperRightHom_apply]
  rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, hTpow]

private theorem scaleRep_mul (a b : ℕ) [NeZero a] [NeZero b] :
    (scaleRep a : GL (Fin 2) ℚ) * scaleRep b = scaleRep (a * b) := by
  rw [scaleRep_def, scaleRep_def, scaleRep_def,
    natDiagGL_mul 2 ![a, 1] ![b, 1]
      (fun i ↦ by fin_cases i <;> simp [Nat.pos_of_neZero])
      (fun i ↦ by fin_cases i <;> simp [Nat.pos_of_neZero])]
  congr 1
  ext i
  fin_cases i <;> simp

private theorem heckeSlashUpperTri_slash_scaleRep_self {k : ℤ} {p : ℕ} [NeZero p]
    {f : ℍ → ℂ} (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p (f ∣[k] (scaleRep p : GL (Fin 2) ℚ)) =
      (p : ℂ) ^ (k - 1) • f := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hTpow (q : ℕ) :
      f ∣[k] (mapGL ℚ (ModularGroup.T ^ q) : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL, map_pow, ← zpow_natCast]
    exact slash_zpow_eq_self_of_slash_eq k f
      (by rwa [ModularForm.rat_slash_mapGL] at hT) q
  have hmat : upperTriRep p ⟨0, hp⟩ * scaleRep p =
      (natDiagGL 2 ![p, p] : GL (Fin 2) ℚ) := by
    apply Units.ext
    rw [Units.val_mul, coe_upperTriRep, coe_scaleRep p hp,
      natDiagGL_coe 2 ![p, p] (fun i ↦ by fin_cases i <;> exact hp)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heckeSlashUpperTri_def]
  calc
    _ = ∑ _ : Fin p, (p : ℂ) ^ (k - 2) • f := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← SlashAction.slash_mul,
        scaleRep_mul_upperTriRep p hp b (q := b) (r := 0) hp
          (by simpa only [Nat.add_zero] using Nat.mul_comm p (b : ℕ))]
      rw [SlashAction.slash_mul, hTpow, hmat,
        ModularForm.rat_slash_natDiagGL_const]
    _ = _ := by
      ext τ
      rw [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      change p • ((p : ℂ) ^ (k - 2) * f τ) = (p : ℂ) ^ (k - 1) * f τ
      rw [nsmul_eq_mul]
      change (p : ℂ) * ((p : ℂ) ^ (k - 2) * f τ) = (p : ℂ) ^ (k - 1) * f τ
      rw [show k - 1 = 1 + (k - 2) by omega,
        zpow_add₀ (by exact_mod_cast (NeZero.ne p : p ≠ 0))]
      simp [mul_assoc]

private theorem heckeSlashUpperTri_slash_scaleRep_mul_self {k : ℤ} {p d : ℕ}
    [NeZero p] [NeZero d] {f : ℍ → ℂ}
    (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p (f ∣[k] (scaleRep (d * p) : GL (Fin 2) ℚ)) =
      (p : ℂ) ^ (k - 1) • (f ∣[k] (scaleRep d : GL (Fin 2) ℚ)) := by
  rw [← scaleRep_mul d p, SlashAction.slash_mul]
  exact heckeSlashUpperTri_slash_scaleRep_self (slash_scaleRep_slash_T hT)

private theorem prime_exceptional_range_term {k : ℤ} {p q : ℕ} [NeZero p]
    (i : ℕ) {f : ℍ → ℂ}
    (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p
        (heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ)) =
      (p : ℂ) ^ (k - 1) •
        (heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ i) : GL (Fin 2) ℚ)) := by
  rw [pow_succ]
  exact heckeSlashUpperTri_slash_scaleRep_mul_self
    (heckeSlashUpperTri_slash_T k q f hT)

private theorem slash_scaleRep_pow_succ {k : ℤ} {p q : ℕ} [NeZero p]
    (i : ℕ) (f : ℍ → ℂ) :
    (heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ i) : GL (Fin 2) ℚ)) ∣[k]
        (scaleRep p : GL (Fin 2) ℚ) =
      heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ) := by
  rw [← SlashAction.slash_mul, scaleRep_mul, pow_succ]

private theorem divisorsAntidiagonal_prime {p : ℕ} (hp : p.Prime) :
    p.divisorsAntidiagonal = {(1, p), (p, 1)} := by
  rw [show p = p ^ 1 by simp, Nat.divisorsAntidiagonal_prime_pow hp 1]
  ext x
  simp only [Finset.mem_map, Finset.HasAntidiagonal.mem_antidiagonal,
    Embedding.coe_prodMap, Embedding.coeFn_mk, Prod.exists, Prod.map_apply,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    have h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, 1, by omega, by simp⟩
    · exact ⟨1, 0, by omega, by simp⟩

private theorem divisorsAntidiagonal_prime_sq {p : ℕ} (hp : p.Prime) :
    (p ^ 2).divisorsAntidiagonal = {(1, p ^ 2), (p, p), (p ^ 2, 1)} := by
  rw [Nat.divisorsAntidiagonal_prime_pow hp 2]
  ext x
  simp only [Finset.mem_map, Finset.HasAntidiagonal.mem_antidiagonal,
    Embedding.coe_prodMap, Embedding.coeFn_mk, Prod.exists, Prod.map_apply,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    have h : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 2, by omega, by simp⟩
    · exact ⟨1, 1, by omega, by simp⟩
    · exact ⟨2, 0, by omega, by simp⟩

private theorem sum_divisorsAntidiagonal_prime_pow {M : Type*} [AddCommMonoid M]
    {p : ℕ} (hp : p.Prime) (r : ℕ) (F : ℕ → ℕ → M) :
    (∑ z ∈ (p ^ r).divisorsAntidiagonal, F z.1 z.2) =
      ∑ i ∈ Finset.range (r + 1), F (p ^ i) (p ^ (r - i)) := by
  rw [Nat.divisorsAntidiagonal_prime_pow hp r, Finset.sum_map]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

private theorem heckeSlashLevelOne_prime_pow_eq_sum_range {k : ℤ} {p : ℕ}
    (hp : p.Prime) (r : ℕ) [NeZero (p ^ r)] (f : ℍ → ℂ) :
    _root_.TauCeti.heckeSlashLevelOne k (p ^ r) f =
      ∑ i ∈ Finset.range (r + 1),
        heckeSlashUpperTri k (p ^ (r - i)) f ∣[k]
          (scaleRep (p ^ i) : GL (Fin 2) ℚ) := by
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash]
  simp_rw [← scaleRep_def]
  exact sum_divisorsAntidiagonal_prime_pow hp r (fun a d ↦
    heckeSlashUpperTri k d f ∣[k] (scaleRep a : GL (Fin 2) ℚ))

/-- At coprime indices, the level-one Hecke slash sums multiply. -/
theorem IsWeakForm.heckeSlashLevelOne_mul_of_coprime {k : ℤ} {m n : ℕ}
    [NeZero m] [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (hmn : m.Coprime n) :
    _root_.TauCeti.heckeSlashLevelOne k m
        (_root_.TauCeti.heckeSlashLevelOne k n f) =
      _root_.TauCeti.heckeSlashLevelOne k (m * n) f := by
  classical
  have hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL]
    exact hf.slash_eq ModularGroup.T (Subgroup.mem_top _)
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash]
  simp_rw [heckeSlashUpperTri_finset_sum, SlashAction.sum_slash]
  calc
    _ = ∑ x ∈ m.divisorsAntidiagonal, ∑ y ∈ n.divisorsAntidiagonal,
        heckeSlashUpperTri k (x.2 * y.2) f ∣[k]
          (natDiagGL 2 ![x.1 * y.1, 1] : GL (Fin 2) ℚ) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      have hx2 : x.2 ∣ m :=
        Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
      have hy1 : y.1 ∣ n :=
        Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hy)
      have hcop : y.1.Coprime x.2 :=
        (hmn.coprime_dvd_left hx2).coprime_dvd_right hy1 |>.symm
      have hUT : heckeSlashUpperTri k y.2 f ∣[k]
          (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = heckeSlashUpperTri k y.2 f :=
        heckeSlashUpperTri_slash_T k y.2 f hfT
      rw [← scaleRep_def y.1, ← scaleRep_def x.1]
      rw [heckeSlashUpperTri_slash_scaleRep_comm (k := k) (p := x.2) (d := y.1) hcop hUT,
        heckeSlashUpperTri_heckeSlashUpperTri, ← SlashAction.slash_mul]
      rw [scaleRep_def, scaleRep_def,
        natDiagGL_mul 2 ![y.1, 1] ![x.1, 1]
          (fun i ↦ by fin_cases i <;>
            simp [Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hy)])
          (fun i ↦ by fin_cases i <;>
            simp [Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)])]
      have hv : ![y.1, 1] * ![x.1, 1] = ![x.1 * y.1, 1] := by
        ext i
        fin_cases i <;> simp [mul_comm]
      rw [hv, Nat.mul_comm y.2 x.2]
    _ = _ := (sum_divisorsAntidiagonal_mul_of_coprime hmn
      (fun a d ↦ heckeSlashUpperTri k d f ∣[k]
        (natDiagGL 2 ![a, 1] : GL (Fin 2) ℚ))).symm

/-- The first prime recursion on the full weak space. -/
theorem IsWeakForm.heckeSlashLevelOne_prime_mul_self {k : ℤ} (p : ℕ) [Fact p.Prime]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k p
        (_root_.TauCeti.heckeSlashLevelOne k p f) =
      _root_.TauCeti.heckeSlashLevelOne k (p ^ 2) f + (p : ℂ) ^ (k - 1) • f := by
  have hp : p.Prime := Fact.out
  have hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL]
    exact hf.slash_eq ModularGroup.T (Subgroup.mem_top _)
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    divisorsAntidiagonal_prime hp, divisorsAntidiagonal_prime_sq hp]
  simp_rw [heckeSlashUpperTri_finset_sum, SlashAction.sum_slash]
  simp only [Finset.mem_singleton, Prod.mk.injEq, hp.ne_one, and_false,
    not_false_eq_true, Finset.sum_insert, natDiagGL_one_one, SlashAction.slash_one,
    heckeSlashUpperTri_heckeSlashUpperTri, Finset.sum_singleton, heckeSlashUpperTri_one,
    mul_one, ← SlashAction.slash_mul]
  rw [← scaleRep_def p, heckeSlashUpperTri_slash_scaleRep_self hfT, scaleRep_def]
  rw [natDiagGL_mul 2 ![p, 1] ![p, 1]
    (fun i ↦ by fin_cases i <;> simp [hp.pos])
    (fun i ↦ by fin_cases i <;> simp [hp.pos])]
  have hv : ![p, 1] * ![p, 1] = ![p ^ 2, 1] := by
    ext i
    fin_cases i <;> simp [pow_two]
  rw [hv]
  have h₁ : (1, p ^ 2) ≠ (p, p) := by
    intro h
    exact hp.ne_one (congrArg Prod.fst h).symm
  have h₂ : (1, p ^ 2) ≠ (p ^ 2, 1) := by
    intro h
    have hfst := congrArg Prod.fst h
    nlinarith [hp.two_le]
  have h₃ : (p, p) ≠ (p ^ 2, 1) := by
    intro h
    exact hp.ne_one (congrArg Prod.snd h)
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h₁, h₂⟩),
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using h₃),
    Finset.sum_singleton]
  simp only [heckeSlashUpperTri_one, pow_two]
  rw [show ![1, 1] = (fun _ : Fin 2 ↦ 1) by
    ext i
    fin_cases i <;> rfl]
  rw [natDiagGL_one 2, SlashAction.slash_one]
  exact add_right_comm (_ : ℍ → ℂ) _ _

private theorem heckeSlashUpperTri_prime_pow_range_succ {k : ℤ} {p : ℕ} [NeZero p]
    (r : ℕ) {f : ℍ → ℂ}
    (hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    (∑ x ∈ Finset.range (r + 1 + 1),
      heckeSlashUpperTri k p
        (heckeSlashUpperTri k (p ^ (r + 1 - x)) f ∣[k]
          (scaleRep (p ^ x) : GL (Fin 2) ℚ))) =
      heckeSlashUpperTri k (p ^ (r + 2)) f +
        (p : ℂ) ^ (k - 1) •
          ∑ i ∈ Finset.range (r + 1),
            heckeSlashUpperTri k (p ^ (r - i)) f ∣[k]
              (scaleRep (p ^ i) : GL (Fin 2) ℚ) := by
  have hzero : heckeSlashUpperTri k p
      (heckeSlashUpperTri k (p ^ (r + 1 - 0)) f ∣[k]
        (scaleRep (p ^ 0) : GL (Fin 2) ℚ)) =
      heckeSlashUpperTri k (p ^ (r + 2)) f := by
    simp [scaleRep_def, pow_succ, mul_comm]
  have htail :
      (∑ i ∈ Finset.range (r + 1),
        heckeSlashUpperTri k p
          (heckeSlashUpperTri k (p ^ (r + 1 - (i + 1))) f ∣[k]
            (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ))) =
        (p : ℂ) ^ (k - 1) •
          ∑ i ∈ Finset.range (r + 1),
            heckeSlashUpperTri k (p ^ (r - i)) f ∣[k]
              (scaleRep (p ^ i) : GL (Fin 2) ℚ) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hsub : r + 1 - (i + 1) = r - i := by
      have := Finset.mem_range.mp hi
      omega
    rw [hsub]
    exact prime_exceptional_range_term i hfT
  rw [Finset.sum_range_succ', htail, hzero, add_comm]

/-- The prime-power recursion on the full level-one weak space. -/
theorem IsWeakForm.heckeSlashLevelOne_prime_mul_pow_succ {k : ℤ} (p r : ℕ)
    [Fact p.Prime] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k p
        (_root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 1)) f) =
      _root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 2)) f +
        (p : ℂ) ^ (k - 1) •
          _root_.TauCeti.heckeSlashLevelOne k (p ^ r) f := by
  have hp : p.Prime := Fact.out
  have hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL]
    exact hf.slash_eq ModularGroup.T (Subgroup.mem_top _)
  rw [heckeSlashLevelOne_prime_pow_eq_sum_range hp (r + 1)]
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    divisorsAntidiagonal_prime hp]
  simp_rw [heckeSlashUpperTri_finset_sum, SlashAction.sum_slash]
  rw [heckeSlashLevelOne_prime_pow_eq_sum_range hp (r + 2),
    heckeSlashLevelOne_prime_pow_eq_sum_range hp r]
  simp only [Finset.mem_singleton, Prod.mk.injEq, hp.ne_one, and_false,
    not_false_eq_true, Finset.sum_insert, natDiagGL_one_one, SlashAction.slash_one,
    Finset.sum_singleton, heckeSlashUpperTri_one]
  have hfirst := heckeSlashUpperTri_prime_pow_range_succ (k := k) (p := p) r hfT
  have hsecond :
      (∑ x ∈ Finset.range (r + 1 + 1),
        (heckeSlashUpperTri k (p ^ (r + 1 - x)) f ∣[k]
          (scaleRep (p ^ x) : GL (Fin 2) ℚ)) ∣[k]
            (natDiagGL 2 ![p, 1] : GL (Fin 2) ℚ)) =
        ∑ x ∈ Finset.range (r + 1 + 1),
          heckeSlashUpperTri k (p ^ (r + 2 - (x + 1))) f ∣[k]
            (scaleRep (p ^ (x + 1)) : GL (Fin 2) ℚ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsub : r + 2 - (i + 1) = r + 1 - i := by
      have := Finset.mem_range.mp hi
      omega
    rw [hsub]
    simpa only [scaleRep_def] using
      (slash_scaleRep_pow_succ (k := k) (p := p) (q := p ^ (r + 1 - i)) i f)
  have hmain :
      (∑ i ∈ Finset.range (r + 2 + 1),
        heckeSlashUpperTri k (p ^ (r + 2 - i)) f ∣[k]
          (scaleRep (p ^ i) : GL (Fin 2) ℚ)) =
        (∑ i ∈ Finset.range (r + 1 + 1),
          heckeSlashUpperTri k (p ^ (r + 2 - (i + 1))) f ∣[k]
            (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ)) +
          heckeSlashUpperTri k (p ^ (r + 2)) f := by
    rw [Finset.sum_range_succ']
    simp [scaleRep_def]
  rw [hfirst, hsecond, hmain]
  abel

private noncomputable def weakFormSpace (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsWeakForm ⊤ k f}
  zero_mem' := isWeakForm_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

private noncomputable def weakHeckeEnd (k : ℤ) (n : ℕ) [NeZero n] :
    Module.End ℂ (weakFormSpace k) where
  toFun f := ⟨_root_.TauCeti.heckeSlashLevelOne k n f, f.property.heckeSlashLevelOne⟩
  map_add' f g := Subtype.ext (_root_.TauCeti.heckeSlashLevelOne_add k n f g)
  map_smul' c f := Subtype.ext (_root_.TauCeti.heckeSlashLevelOne_smul k n c f)

private theorem weakHeckeEnd_prime_pow_recurrence {k : ℤ} (p r : ℕ) [Fact p.Prime] :
    weakHeckeEnd k (p ^ (r + 2)) =
      weakHeckeEnd k p * weakHeckeEnd k (p ^ (r + 1)) -
        ((p : ℂ) ^ (k - 1) • 1) * weakHeckeEnd k (p ^ r) := by
  apply LinearMap.ext
  rintro ⟨f, hf⟩
  apply Subtype.ext
  change _root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 2)) f =
    _root_.TauCeti.heckeSlashLevelOne k p
      (_root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 1)) f) -
      (p : ℂ) ^ (k - 1) • _root_.TauCeti.heckeSlashLevelOne k (p ^ r) f
  rw [eq_sub_iff_add_eq]
  exact (hf.heckeSlashLevelOne_prime_mul_pow_succ p r).symm

private theorem weakHeckeEnd_prime_pow_mul {k : ℤ} (p : ℕ) [Fact p.Prime]
    {r s : ℕ} (hrs : r ≤ s) :
    weakHeckeEnd k (p ^ r) * weakHeckeEnd k (p ^ s) =
      ∑ i ∈ Finset.range (r + 1),
        (((p : ℂ) ^ (k - 1) • (1 : Module.End ℂ (weakFormSpace k))) ^ i) *
          weakHeckeEnd k (p ^ (r + s - 2 * i)) := by
  refine TauCeti.linearRec₂_mul_eq_sum_pow_mul
    (R := Module.End ℂ (weakFormSpace k))
    (D := weakHeckeEnd k p)
    (S := (p : ℂ) ^ (k - 1) • 1)
    (d := fun t ↦ weakHeckeEnd k (p ^ t)) ?_ ?_ ?_ ?_ hrs
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp [weakHeckeEnd, heckeSlashLevelOne_one]
  · simp
  · exact Commute.smul_right (Commute.one_right _) _
  · exact fun r ↦ weakHeckeEnd_prime_pow_recurrence (k := k) p r

private theorem smul_one_pow_apply {k : ℤ} (c : ℂ) (i : ℕ) (f : weakFormSpace k) :
    ((c • (1 : Module.End ℂ (weakFormSpace k))) ^ i) f = c ^ i • f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_smul, ih, smul_smul, pow_succ]
    rw [mul_comm]

/-- The full product table at one prime on the level-one weak space. -/
theorem IsWeakForm.heckeSlashLevelOne_prime_pow_mul {k : ℤ} (p : ℕ) [Fact p.Prime]
    {r s : ℕ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (hrs : r ≤ s) :
    _root_.TauCeti.heckeSlashLevelOne k (p ^ r)
        (_root_.TauCeti.heckeSlashLevelOne k (p ^ s) f) =
      ∑ i ∈ Finset.range (r + 1), ((p : ℂ) ^ (k - 1)) ^ i •
        _root_.TauCeti.heckeSlashLevelOne k (p ^ (r + s - 2 * i)) f := by
  have h := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ T ⟨f, hf⟩)
    (weakHeckeEnd_prime_pow_mul (k := k) p hrs)
  simpa [weakHeckeEnd, Finset.sum_apply, mul_apply_eq_comp, Function.comp_apply,
    smul_one_pow_apply] using
    congrArg Subtype.val h

private noncomputable def weakHeckePrimeEnd (k : ℤ) (p : {p : ℕ // p.Prime}) :
    Module.End ℂ (weakFormSpace k) := by
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  exact weakHeckeEnd k p.val

private theorem weakHeckePrimeEnd_commute (k : ℤ) (p q : {p : ℕ // p.Prime}) :
    Commute (weakHeckePrimeEnd k p) (weakHeckePrimeEnd k q) := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  let _ : NeZero q.val := ⟨q.property.ne_zero⟩
  rw [Commute]
  apply LinearMap.ext
  rintro ⟨f, hf⟩
  apply Subtype.ext
  change _root_.TauCeti.heckeSlashLevelOne k p.val
      (_root_.TauCeti.heckeSlashLevelOne k q.val f) =
    _root_.TauCeti.heckeSlashLevelOne k q.val
      (_root_.TauCeti.heckeSlashLevelOne k p.val f)
  by_cases hpq : p.val = q.val
  · have : p = q := Subtype.ext hpq
    subst q
    rfl
  · have hcop : p.val.Coprime q.val :=
      (Nat.coprime_primes p.property q.property).mpr hpq
    calc
      _ = _root_.TauCeti.heckeSlashLevelOne k (p.val * q.val) f :=
        hf.heckeSlashLevelOne_mul_of_coprime hcop
      _ = _root_.TauCeti.heckeSlashLevelOne k (q.val * p.val) f := by
        congr 1
        exact Nat.mul_comm p.val q.val
      _ = _ := (hf.heckeSlashLevelOne_mul_of_coprime hcop.symm).symm

private noncomputable def weakHeckeGeneratorSet (k : ℤ) :
    Set (Module.End ℂ (weakFormSpace k)) :=
  Set.range (weakHeckePrimeEnd k) ∪
    Set.range fun c : ℂ ↦ c • (1 : Module.End ℂ (weakFormSpace k))

private theorem weakHeckeGeneratorSet_pairwise (k : ℤ) :
    (weakHeckeGeneratorSet k).Pairwise Commute := by
  rintro x (⟨p, rfl⟩ | ⟨c, rfl⟩) y (⟨q, rfl⟩ | ⟨d, rfl⟩) _
  · exact weakHeckePrimeEnd_commute k p q
  · exact Commute.smul_right (Commute.one_right _) _
  · exact Commute.smul_left (Commute.one_left _) _
  · exact (Commute.refl (1 : Module.End ℂ (weakFormSpace k))).smul_left c |>.smul_right d

private noncomputable def weakHeckeCommRing (k : ℤ) :
    Subring (Module.End ℂ (weakFormSpace k)) :=
  Subring.closure (weakHeckeGeneratorSet k)

private noncomputable instance (k : ℤ) : IsMulCommutative (weakHeckeCommRing k) :=
  Subring.isMulCommutative_closure (weakHeckeGeneratorSet_pairwise k)

private theorem weakHeckeCommRing_coe_sum {ι : Type*} (k : ℤ) (s : Finset ι)
    (F : ι → weakHeckeCommRing k) :
    ((∑ i ∈ s, F i : weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) =
      ∑ i ∈ s, (F i : Module.End ℂ (weakFormSpace k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

private theorem weakHeckeCommRing_coe_nsmul (k : ℤ) (n : ℕ) (T : weakHeckeCommRing k) :
    ((n • T : weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) =
      n • (T : Module.End ℂ (weakFormSpace k)) := by
  rfl

private theorem weakHeckeEnd_one (k : ℤ) :
    weakHeckeEnd k 1 = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  simp [weakHeckeEnd, heckeSlashLevelOne_one]

private theorem weakHeckeEnd_prime_pow_mem (k : ℤ) {p : ℕ} [NeZero p]
    (hp : p.Prime) (r : ℕ) : weakHeckeEnd k (p ^ r) ∈ weakHeckeCommRing k := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction r using Nat.twoStepInduction with
  | zero =>
      convert Subring.one_mem (weakHeckeCommRing k) using 1
      simpa only [pow_zero] using weakHeckeEnd_one k
  | one =>
      have hmem : weakHeckePrimeEnd k ⟨p, hp⟩ ∈ weakHeckeCommRing k :=
        Subring.subset_closure (Or.inl ⟨⟨p, hp⟩, rfl⟩)
      simpa [weakHeckePrimeEnd] using hmem
  | more r hr hr1 =>
      rw [weakHeckeEnd_prime_pow_recurrence (k := k) p r]
      apply Subring.sub_mem
      · have hmem : weakHeckePrimeEnd k ⟨p, hp⟩ ∈ weakHeckeCommRing k :=
          Subring.subset_closure (Or.inl ⟨⟨p, hp⟩, rfl⟩)
        have hprime : weakHeckeEnd k p ∈ weakHeckeCommRing k := by
          simpa [weakHeckePrimeEnd] using hmem
        exact Subring.mul_mem _ hprime hr1
      · apply Subring.mul_mem
        · apply Subring.subset_closure
          exact Or.inr ⟨(p : ℂ) ^ (k - 1), rfl⟩
        · exact hr

private noncomputable def weakHeckeBlock (k : ℤ) (p r : ℕ) :
    weakHeckeCommRing k :=
  if hp : p.Prime then by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨weakHeckeEnd k (p ^ r), weakHeckeEnd_prime_pow_mem k hp r⟩
  else 1

@[simp]
private theorem weakHeckeBlock_coe_of_prime (k : ℤ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ((weakHeckeBlock k p r : weakHeckeCommRing k) :
      Module.End ℂ (weakFormSpace k)) = weakHeckeEnd k (p ^ r) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  simp [weakHeckeBlock, hp]

private noncomputable def weakHeckeEndOfNe (k : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Module.End ℂ (weakFormSpace k) :=
  @weakHeckeEnd k n ⟨hn⟩

private theorem weakHeckePrimePowerProd_coe (k : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) n : weakHeckeCommRing k) :
      Module.End ℂ (weakFormSpace k)) = weakHeckeEndOfNe k n hn := by
  induction n using Nat.recOnPrimePow with
  | zero => exact (hn rfl).elim
  | one => simpa [weakHeckeEndOfNe] using (weakHeckeEnd_one k).symm
  | prime_pow_mul a p r hp hpa hr ih =>
      let _ : NeZero p := ⟨hp.ne_zero⟩
      have ha : a ≠ 0 := by
        rintro rfl
        exact hpa (dvd_zero p)
      let _ : NeZero a := ⟨ha⟩
      have hcop : Nat.Coprime (p ^ r) a :=
        (hp.coprime_iff_not_dvd.mpr hpa).pow_left r
      rw [TauCeti.Nat.primePowerProd_mul_of_coprime (weakHeckeBlock k) hcop
        (fun _ _ _ _ _ ↦ Commute.all _ _)]
      rw [TauCeti.Nat.primePowerProd_prime_pow (weakHeckeBlock k) hp hr.ne']
      change (weakHeckeBlock k p r : Module.End ℂ (weakFormSpace k)) *
          (TauCeti.Nat.primePowerProd (weakHeckeBlock k) a : weakHeckeCommRing k) = _
      rw [weakHeckeBlock_coe_of_prime k hp r, ih ha]
      apply LinearMap.ext
      rintro ⟨f, hf⟩
      apply Subtype.ext
      exact hf.heckeSlashLevelOne_mul_of_coprime hcop

private noncomputable def weakHeckeScalarBlock (k : ℤ) (p r : ℕ) :
    weakHeckeCommRing k :=
  ⟨((p ^ r : ℕ) : ℂ) ^ (k - 2) • (1 : Module.End ℂ (weakFormSpace k)),
    Subring.subset_closure (Or.inr ⟨((p ^ r : ℕ) : ℂ) ^ (k - 2), rfl⟩)⟩

private theorem weakHeckeScalarPrimePowerProd_coe (k : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ((TauCeti.Nat.primePowerProd (weakHeckeScalarBlock k) n : weakHeckeCommRing k) :
      Module.End ℂ (weakFormSpace k)) =
        (n : ℂ) ^ (k - 2) • (1 : Module.End ℂ (weakFormSpace k)) := by
  induction n using Nat.recOnPrimePow with
  | zero => exact (hn rfl).elim
  | one => simp
  | prime_pow_mul a p r hp hpa hr ih =>
      have ha : a ≠ 0 := by
        rintro rfl
        exact hpa (dvd_zero p)
      have hcop : Nat.Coprime (p ^ r) a :=
        (hp.coprime_iff_not_dvd.mpr hpa).pow_left r
      rw [TauCeti.Nat.primePowerProd_mul_of_coprime (weakHeckeScalarBlock k) hcop
        (fun _ _ _ _ _ ↦ Commute.all _ _)]
      rw [TauCeti.Nat.primePowerProd_prime_pow (weakHeckeScalarBlock k) hp hr.ne']
      change (weakHeckeScalarBlock k p r : Module.End ℂ (weakFormSpace k)) *
          (TauCeti.Nat.primePowerProd (weakHeckeScalarBlock k) a : weakHeckeCommRing k) = _
      rw [ih ha]
      apply LinearMap.ext
      intro f
      simp [weakHeckeScalarBlock, smul_smul, Nat.cast_mul, mul_zpow, mul_comm]

private theorem weakHecke_prime_power_table (k : ℤ) (p : ℕ) (hp : p.Prime)
    (r s : ℕ) (hrs : r ≤ s) :
    TauCeti.Nat.primePowerProd (weakHeckeBlock k) (p ^ r) *
        TauCeti.Nat.primePowerProd (weakHeckeBlock k) (p ^ s) =
      ∑ i ∈ Finset.range (r + 1), (p ^ i) •
        (TauCeti.Nat.primePowerProd (weakHeckeScalarBlock k) (p ^ i) *
          TauCeti.Nat.primePowerProd (weakHeckeBlock k) (p ^ (r + s - 2 * i))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  apply Subtype.ext
  rw [Subring.coe_mul, weakHeckeCommRing_coe_sum]
  simp_rw [weakHeckeCommRing_coe_nsmul, Subring.coe_mul]
  rw [weakHeckePrimePowerProd_coe k (p ^ r) (pow_ne_zero _ hp.ne_zero),
    weakHeckePrimePowerProd_coe k (p ^ s) (pow_ne_zero _ hp.ne_zero)]
  change weakHeckeEnd k (p ^ r) * weakHeckeEnd k (p ^ s) = _
  rw [weakHeckeEnd_prime_pow_mul (k := k) p hrs]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [weakHeckeScalarPrimePowerProd_coe k (p ^ i) (pow_ne_zero _ hp.ne_zero),
    weakHeckePrimePowerProd_coe k (p ^ (r + s - 2 * i)) (pow_ne_zero _ hp.ne_zero)]
  apply LinearMap.ext
  intro f
  have hpi : ((p ^ i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero i hp.ne_zero
  have hscalar : ((p ^ i : ℕ) : ℂ) * ((p ^ i : ℕ) : ℂ) ^ (k - 2) =
      ((p : ℂ) ^ (k - 1)) ^ i := by
    calc
      _ = ((p ^ i : ℕ) : ℂ) ^ (1 + (k - 2)) := by
        rw [zpow_add₀ hpi, zpow_one]
      _ = ((p ^ i : ℕ) : ℂ) ^ (k - 1) := by
        congr 1
        omega
      _ = ((p : ℂ) ^ (k - 1)) ^ i := by
        simp only [Nat.cast_pow, ← zpow_natCast]
        rw [zpow_comm]
  rw [_root_.smul_pow]
  simp only [mul_apply_eq_comp, one_pow, one_apply_eq_self, LinearMap.smul_apply,
    weakHeckeEndOfNe]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hscalar]

private theorem weakHecke_div_sq_ne_zero {m n d : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : d ∈ (Nat.gcd m n).divisors) : m * n / d ^ 2 ≠ 0 := by
  have hmn : 0 < m * n := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
  have hdvdg : d ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hd
  have hdvd : d ^ 2 ∣ m * n := by
    simpa [pow_two] using Nat.mul_dvd_mul (hdvdg.trans (Nat.gcd_dvd_left m n))
      (hdvdg.trans (Nat.gcd_dvd_right m n))
  exact (Nat.div_pos (Nat.le_of_dvd hmn hdvd)
    (pow_pos (Nat.pos_of_mem_divisors hd) 2)).ne'

private theorem weakHeckeEnd_mul (k : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    weakHeckeEndOfNe k m hm * weakHeckeEndOfNe k n hn =
      ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
        ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) := by
  rw [← weakHeckePrimePowerProd_coe k m hm, ← weakHeckePrimePowerProd_coe k n hn]
  change ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) m *
      TauCeti.Nat.primePowerProd (weakHeckeBlock k) n : weakHeckeCommRing k) :
        Module.End ℂ (weakFormSpace k)) = _
  rw [TauCeti.Nat.primePowerProd_mul_eq_sum_divisors_gcd
    (D := weakHeckeBlock k) (S := weakHeckeScalarBlock k)
    (weakHecke_prime_power_table k) hm hn, weakHeckeCommRing_coe_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [weakHeckeCommRing_coe_nsmul, Subring.coe_mul,
    weakHeckeScalarPrimePowerProd_coe k d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  apply LinearMap.ext
  intro f
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
  have hscalar : (d : ℂ) * (d : ℂ) ^ (k - 2) = (d : ℂ) ^ (k - 1) := by
    calc
      _ = (d : ℂ) ^ (1 + (k - 2)) := by rw [zpow_add₀ hdC, zpow_one]
      _ = (d : ℂ) ^ (k - 1) := by
        congr 1
        omega
  simp only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.smul_apply]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hscalar]

private theorem weakHeckeEnd_sum_apply {ι : Type*} (k : ℤ) (s : Finset ι)
    (F : ι → Module.End ℂ (weakFormSpace k)) (f : weakFormSpace k) :
    (((∑ i ∈ s, F i) f).val) = ∑ i ∈ s, (F i f).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (F a f).val + (((∑ i ∈ s, F i) f).val) =
        (F a f).val + ∑ i ∈ s, (F i f).val
      rw [ih]

/-- The level-one Hecke operators on weak forms satisfy the full divisor multiplication law. -/
theorem IsWeakForm.heckeSlashLevelOne_mul {k : ℤ} {m n : ℕ} [NeZero m] [NeZero n]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k m
        (_root_.TauCeti.heckeSlashLevelOne k n f) =
      (Nat.gcd m n).divisors.attach.sum fun d ↦ (d.val : ℂ) ^ (k - 1) •
        @_root_.TauCeti.heckeSlashLevelOne k (m * n / d.val ^ 2)
          ⟨by
            have hmn : 0 < m * n := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m))
              (Nat.pos_of_ne_zero (NeZero.ne n))
            have hdvdg : d.val ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors d.property
            have hdvd : d.val ^ 2 ∣ m * n := by
              simpa [pow_two] using Nat.mul_dvd_mul
                (hdvdg.trans (Nat.gcd_dvd_left m n))
                (hdvdg.trans (Nat.gcd_dvd_right m n))
            exact (Nat.div_pos (Nat.le_of_dvd hmn hdvd)
              (pow_pos (Nat.pos_of_mem_divisors d.property) 2)).ne'⟩ f := by
  have h := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ T ⟨f, hf⟩)
    (weakHeckeEnd_mul k (NeZero.ne m) (NeZero.ne n))
  have hval := congrArg Subtype.val h
  change _root_.TauCeti.heckeSlashLevelOne k m
      (_root_.TauCeti.heckeSlashLevelOne k n f) =
    ((∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
      ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
        weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k))) ⟨f, hf⟩).val at hval
  have heval :
      ((∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
        ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k))) ⟨f, hf⟩).val =
        ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
          (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
            weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) ⟨f, hf⟩).val := by
    exact weakHeckeEnd_sum_apply k (Nat.gcd m n).divisors
      (fun d ↦ (d : ℂ) ^ (k - 1) •
        ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k))) ⟨f, hf⟩
  calc
    _ = ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
        (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) ⟨f, hf⟩).val :=
      hval.trans heval
    _ = _ := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro d _hd
      let _ : NeZero (m * n / d ^ 2) :=
        ⟨weakHecke_div_sq_ne_zero (NeZero.ne m) (NeZero.ne n) d.property⟩
      have hcoe := weakHeckePrimePowerProd_coe k (m * n / d ^ 2)
        (weakHecke_div_sq_ne_zero (NeZero.ne m) (NeZero.ne n) d.property)
      have happ := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ (T ⟨f, hf⟩).val) hcoe
      change (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) ⟨f, hf⟩).val =
        _root_.TauCeti.heckeSlashLevelOne k (m * n / d ^ 2) f at happ
      exact congrArg ((d : ℂ) ^ (k - 1) • ·) happ

private theorem weakHeckeEnd_commute (k : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Commute (weakHeckeEndOfNe k m hm) (weakHeckeEndOfNe k n hn) := by
  rw [← weakHeckePrimePowerProd_coe k m hm, ← weakHeckePrimePowerProd_coe k n hn]
  rw [Commute]
  change (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) m *
      TauCeti.Nat.primePowerProd (weakHeckeBlock k) n : weakHeckeCommRing k) :
        Module.End ℂ (weakFormSpace k))) =
    ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) n *
      TauCeti.Nat.primePowerProd (weakHeckeBlock k) m : weakHeckeCommRing k) :
        Module.End ℂ (weakFormSpace k))
  rw [mul_comm]

/-- Level-one Hecke operators commute on weak forms. -/
theorem IsWeakForm.heckeSlashLevelOne_commute {k : ℤ} {m n : ℕ} [NeZero m] [NeZero n]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k m
        (_root_.TauCeti.heckeSlashLevelOne k n f) =
      _root_.TauCeti.heckeSlashLevelOne k n
        (_root_.TauCeti.heckeSlashLevelOne k m f) := by
  have h := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ (T ⟨f, hf⟩).val)
    (weakHeckeEnd_commute k (NeZero.ne m) (NeZero.ne n)).eq
  exact h

end TauCeti

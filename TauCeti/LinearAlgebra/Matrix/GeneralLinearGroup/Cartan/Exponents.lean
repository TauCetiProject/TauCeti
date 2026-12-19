/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleCoset

/-!
# Canonical Cartan exponents of `GLₙ` over a discretely valued field

Let `R` be a discrete valuation ring with fraction field `K`. By the Cartan decomposition
(`TauCeti.existsUnique_monotone_mem_doubleCoset_diagGL_zpow`), for any uniformizer `ϖ` of `R` with
image `π` in `Kˣ`, every `g ∈ GLₙ(K)` lies in a unique double coset
`GLₙ(R) · diag(π^(a₀), …, π^(aₙ₋₁)) · GLₙ(R)` with `a₀ ≤ a₁ ≤ ⋯ ≤ aₙ₋₁`.

Because any two uniformizers of `R` differ by a unit of `R`, this monotone exponent vector is
independent of the choice of uniformizer. It defines `Matrix.GeneralLinearGroup.cartanExponents g R`
(equivalently, the Smith exponents of `g` relative to the standard `R`-lattice).

## Main definitions

* `Matrix.GeneralLinearGroup.cartanExponents`: the canonical monotone tuple `Fin n → ℤ` of
  Cartan/Smith exponents of `g : GL (Fin n) K` over a discrete valuation ring `R` with fraction
  field `K`.

## Main results

* `Matrix.GeneralLinearGroup.monotone_cartanExponents`: the exponents are monotone.
* `Matrix.GeneralLinearGroup.mem_doubleCoset_diagGL_zpow_cartanExponents` and
  `Matrix.GeneralLinearGroup.cartanExponents_eq_iff`: characterization via the `GLₙ(R)` double
  coset of `diag(π^(g.cartanExponents R))` for any uniformizer `ϖ`.
* `Matrix.GeneralLinearGroup.cartanExponents_mul_map_left`,
  `Matrix.GeneralLinearGroup.cartanExponents_mul_map_right`,
  `Matrix.GeneralLinearGroup.cartanExponents_one`,
  `Matrix.GeneralLinearGroup.cartanExponents_diagonal_zpow`, and
  `Matrix.GeneralLinearGroup.cartanExponents_scalar_zpow_mul`: invariance and normalization rules.
* `Matrix.GeneralLinearGroup.cartanExponents_eq_zero_iff` and
  `Matrix.GeneralLinearGroup.cartanExponents_nonneg_iff`: vanishing iff `g ∈ GLₙ(R)`, and
  nonnegativity iff `g` has all entries in `R`.
* `Matrix.GeneralLinearGroup.cartanExponents_inv`: inversion negates and reverses the exponents.
* `Matrix.GeneralLinearGroup.exists_unit_det_eq_mul_zpow_sum_cartanExponents`: the determinant
  is a unit of `R` times `π^(∑ i, g.cartanExponents R i)`.
* `Matrix.GeneralLinearGroup.cartanExponents_eq_single_last_of_nonneg_of_sum_eq_one`: a matrix
  with nonnegative exponents summing to `1` has exponents `(0, …, 0, 1)`.
-/

public section

open DoubleCoset TauCeti

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ} {n : ℕ}

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem algebraMap_ne_zero_of_irreducible (hϖ : Irreducible ϖ) :
    algebraMap R K ϖ ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ.ne_zero

omit [IsFractionRing R K] in
private theorem doubleCoset_diagGL_zpow_eq_of_irreducible {ϖ₁ ϖ₂ : R} {π₁ π₂ : Kˣ}
    (hϖ₁ : Irreducible ϖ₁) (hϖ₂ : Irreducible ϖ₂)
    (hπ₁ : algebraMap R K ϖ₁ = π₁) (hπ₂ : algebraMap R K ϖ₂ = π₂) (a : Fin n → ℤ) :
    doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π₁ ^ a i)
        (map (n := Fin n) (algebraMap R K)).range
        (map (n := Fin n) (algebraMap R K)).range =
      doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π₂ ^ a i)
        (map (n := Fin n) (algebraMap R K)).range
        (map (n := Fin n) (algebraMap R K)).range := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ₁ hϖ₂
  have hπu : π₂ = π₁ * Units.map (algebraMap R K).toMonoidHom u :=
    Units.ext (by simpa [hπ₁, hπ₂] using (congrArg (algebraMap R K) hu).symm)
  let d : GL (Fin n) K := map (algebraMap R K) (GeneralLinearGroup.diagonal fun i ↦ u ^ a i)
  have hdiag : GeneralLinearGroup.diagonal (fun i ↦ π₂ ^ a i) =
      GeneralLinearGroup.diagonal (fun i ↦ π₁ ^ a i) * d := by
    dsimp only [d]; rw [map_diagGL, ← map_mul]
    congr 1; funext i; simp [hπu, mul_zpow]
  have hd : d ∈ (map (n := Fin n) (algebraMap R K)).range := ⟨_, rfl⟩
  exact (doubleCoset_eq_of_mem (mem_doubleCoset.mpr
    ⟨1, one_mem _, d, hd, by rw [one_mul, hdiag]⟩)).symm

/-- The canonical monotone tuple of Cartan (Smith) exponents of `g : GL (Fin n) K` over a discrete
valuation ring `R` with fraction field `K`. It is independent of the choice of uniformizer. -/
noncomputable def cartanExponents (g : GL (Fin n) K) (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] :
    Fin n → ℤ :=
  let h := IsDiscreteValuationRing.exists_irreducible R
  let π₀ : Kˣ := Units.mk0 (algebraMap R K h.choose)
    (algebraMap_ne_zero_of_irreducible h.choose_spec)
  (exists_monotone_mem_doubleCoset_diagGL_zpow (π := π₀) h.choose_spec
    (Units.val_mk0 _).symm g).choose

/-- The Cartan exponents of `g` are monotone. -/
theorem monotone_cartanExponents (g : GL (Fin n) K) : Monotone (g.cartanExponents R) := by
  let h := IsDiscreteValuationRing.exists_irreducible R
  let π₀ : Kˣ := Units.mk0 (algebraMap R K h.choose)
    (algebraMap_ne_zero_of_irreducible h.choose_spec)
  exact (exists_monotone_mem_doubleCoset_diagGL_zpow (π := π₀) h.choose_spec
    (Units.val_mk0 _).symm g).choose_spec.1

/-- For any uniformizer `ϖ` of `R` with image `π` in `Kˣ`, `g` lies in the `GLₙ(R)` double coset
of `diag(π^(g.cartanExponents R))`. -/
theorem mem_doubleCoset_diagGL_zpow_cartanExponents (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) :
    g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ g.cartanExponents R i)
      (map (n := Fin n) (algebraMap R K)).range
      (map (n := Fin n) (algebraMap R K)).range := by
  let h := IsDiscreteValuationRing.exists_irreducible R
  let π₀ : Kˣ := Units.mk0 (algebraMap R K h.choose)
    (algebraMap_ne_zero_of_irreducible h.choose_spec)
  have hmem := (exists_monotone_mem_doubleCoset_diagGL_zpow (π := π₀) h.choose_spec
    (Units.val_mk0 _).symm g).choose_spec.2
  rw [doubleCoset_diagGL_zpow_eq_of_irreducible h.choose_spec hϖ (Units.val_mk0 _).symm hπ] at hmem
  exact hmem

/-- Characterization of `g.cartanExponents R` via monotonicity and double-coset membership for
any uniformizer `ϖ` of `R`. -/
theorem cartanExponents_eq_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (g : GL (Fin n) K) (a : Fin n → ℤ) :
    g.cartanExponents R = a ↔
      Monotone a ∧ g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)
        (map (n := Fin n) (algebraMap R K)).range
        (map (n := Fin n) (algebraMap R K)).range :=
  ⟨fun h ↦ h ▸ ⟨monotone_cartanExponents g, mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g⟩,
    fun ⟨ha, hga⟩ ↦ eq_of_monotone_of_mem_doubleCoset_diagGL_zpow hϖ hπ
      (monotone_cartanExponents g) ha (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g) hga⟩

private theorem cartanExponents_mul_map_left_right (u v : GL (Fin n) R) (g : GL (Fin n) K) :
    (map (algebraMap R K) u * g * map (algebraMap R K) v).cartanExponents R =
      g.cartanExponents R := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π : Kˣ := Units.mk0 (algebraMap R K ϖ) (algebraMap_ne_zero_of_irreducible hϖ)
  have hπ : algebraMap R K ϖ = π := (Units.val_mk0 _).symm
  set a := g.cartanExponents R with ha_def
  obtain ⟨x, hx, y, hy, hg⟩ := mem_doubleCoset.mp
    (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
  rw [← ha_def] at hg
  refine (cartanExponents_eq_iff hϖ hπ _ _).mpr ⟨monotone_cartanExponents g,
    mem_doubleCoset.mpr ⟨map (algebraMap R K) u * x, mul_mem ⟨u, rfl⟩ hx,
      y * map (algebraMap R K) v, mul_mem hy ⟨v, rfl⟩, by rw [hg]; simp only [mul_assoc]⟩⟩

/-- Left multiplication by an element of `GLₙ(R)` preserves the Cartan exponents. -/
@[simp] theorem cartanExponents_mul_map_left (u : GL (Fin n) R) (g : GL (Fin n) K) :
    (map (algebraMap R K) u * g).cartanExponents R = g.cartanExponents R := by
  simpa [map_one] using cartanExponents_mul_map_left_right u 1 g

/-- Right multiplication by an element of `GLₙ(R)` preserves the Cartan exponents. -/
@[simp] theorem cartanExponents_mul_map_right (g : GL (Fin n) K) (v : GL (Fin n) R) :
    (g * map (algebraMap R K) v).cartanExponents R = g.cartanExponents R := by
  simpa [map_one] using cartanExponents_mul_map_left_right 1 v g

/-- The Cartan exponents of a diagonal matrix `diag(π^a)` with monotone `a` are `a`. -/
theorem cartanExponents_diagonal_zpow (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {a : Fin n → ℤ} (ha : Monotone a) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ a i).cartanExponents R = a :=
  (cartanExponents_eq_iff hϖ hπ _ a).mpr ⟨ha, mem_doubleCoset_self _ _ _⟩

/-- The Cartan exponents of the identity matrix are all zero. -/
@[simp] theorem cartanExponents_one : (1 : GL (Fin n) K).cartanExponents R = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π : Kˣ := Units.mk0 (algebraMap R K ϖ) (algebraMap_ne_zero_of_irreducible hϖ)
  simpa [map_one] using cartanExponents_diagonal_zpow (n := n) (π := π) hϖ
    (Units.val_mk0 _).symm (a := 0) monotone_const

/-- Multiplying `g` by the scalar `π^m` shifts every Cartan exponent by `m`. -/
theorem cartanExponents_scalar_zpow_mul (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (m : ℤ) (g : GL (Fin n) K) (i : Fin n) :
    (scalar (Fin n) (π ^ m) * g).cartanExponents R i = g.cartanExponents R i + m := by
  have hvec : (scalar (Fin n) (π ^ m) * g).cartanExponents R =
      fun j ↦ g.cartanExponents R j + m := by
    set a := g.cartanExponents R with ha_def
    obtain ⟨x, hx, y, hy, hg⟩ := mem_doubleCoset.mp
      (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
    rw [← ha_def] at hg
    have hdiag : GeneralLinearGroup.diagonal (fun j ↦ π ^ (a j + m)) =
        scalar (Fin n) (π ^ m) * GeneralLinearGroup.diagonal fun j ↦ π ^ a j := by
      rw [← diagGL_const_mul]; congr 1; funext j; rw [_root_.zpow_add, mul_comm]
    refine (cartanExponents_eq_iff hϖ hπ _ _).mpr
      ⟨fun _ _ hj ↦ Int.add_le_add_right (monotone_cartanExponents g hj) m,
        mem_doubleCoset.mpr ⟨x, hx, y, hy, ?_⟩⟩
    rw [hg, hdiag, ← mul_assoc, ← mul_assoc, scalar_commute]
    simp only [mul_assoc]
  exact congrFun hvec i

/-- The Cartan exponents of `g` are all zero if and only if `g` lies in the image of `GLₙ(R)`. -/
theorem cartanExponents_eq_zero_iff (g : GL (Fin n) K) :
    g.cartanExponents R = 0 ↔ g ∈ (map (n := Fin n) (algebraMap R K)).range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π : Kˣ := Units.mk0 (algebraMap R K ϖ) (algebraMap_ne_zero_of_irreducible hϖ)
  have hπ : algebraMap R K ϖ = π := (Units.val_mk0 _).symm
  rw [cartanExponents_eq_iff hϖ hπ]
  have h1 : (GeneralLinearGroup.diagonal fun _ : Fin n ↦ (1 : Kˣ)) = 1 := map_one _
  simp only [Pi.zero_apply, zpow_zero, h1]
  refine ⟨fun h ↦ ?_, fun hg ↦ ⟨monotone_const,
    mem_doubleCoset.mpr ⟨g, hg, 1, one_mem _, by rw [mul_one, mul_one]⟩⟩⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp h.2
  rw [mul_one]; exact mul_mem hx hy

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem cartanExponents_nonneg_of_mem_range {g : GL (Fin n) K}
    (hent : ∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ Set.range (algebraMap R K))
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ} {x y : GL (Fin n) R}
    (hg : g = map (algebraMap R K) x * GeneralLinearGroup.diagonal (fun k ↦ π ^ a k) *
      map (algebraMap R K) y) (i : Fin n) :
    0 ≤ a i := by
  by_contra hi; push Not at hi
  let m : ℕ := (-a i).toNat
  have hmpos : 0 < m := by omega
  have hma : a i = -(m : ℤ) := by omega
  let hmat : Matrix (Fin n) (Fin n) K :=
    ((x⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map (algebraMap R K) *
      (g : Matrix (Fin n) (Fin n) K) *
      ((y⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map (algebraMap R K)
  have hdiag : hmat = ((GeneralLinearGroup.diagonal fun k ↦ π ^ a k : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := by
    have hGL : map (algebraMap R K) x⁻¹ * g * map (algebraMap R K) y⁻¹ =
        GeneralLinearGroup.diagonal fun k ↦ π ^ a k := by rw [hg, map_inv, map_inv]; group
    simpa only [hmat, Units.val_mul, val_map_apply, RingHom.mapMatrix_apply] using
      congrArg (fun u : GL (Fin n) K ↦ (u : Matrix (Fin n) (Fin n) K)) hGL
  let hS := (algebraMap R K).range
  have hmem : hmat i i ∈ hS := by
    simpa only [hmat, Matrix.mul_apply, Matrix.map_apply] using hS.sum_mem fun k _ ↦ hS.mul_mem
      (hS.sum_mem fun l _ ↦ hS.mul_mem (RingHom.mem_range_self _ _) (hent l k))
      (RingHom.mem_range_self _ _)
  obtain ⟨r, hr⟩ := hmem
  rw [hdiag, coe_diagonal_apply, Matrix.diagonal_apply_eq, hma, Units.val_zpow_eq_zpow_val,
    _root_.zpow_neg, zpow_natCast] at hr
  have hmul : algebraMap R K (ϖ ^ m * r) = algebraMap R K 1 := by
    rw [map_mul, map_one, hr, map_pow, hπ, mul_inv_cancel₀ (pow_ne_zero m π.ne_zero)]
  exact hϖ.not_isUnit ((isUnit_pow_iff hmpos.ne').mp
    (isUnit_iff_exists_inv.mpr ⟨r, IsFractionRing.injective R K hmul⟩))

/-- The Cartan exponents of `g` are all nonnegative if and only if every entry of `g` lies in the
image of `R`. -/
theorem cartanExponents_nonneg_iff (g : GL (Fin n) K) :
    (∀ i, 0 ≤ g.cartanExponents R i) ↔
      ∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ Set.range (algebraMap R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π : Kˣ := Units.mk0 (algebraMap R K ϖ) (algebraMap_ne_zero_of_irreducible hϖ)
  have hπ : algebraMap R K ϖ = π := (Units.val_mk0 _).symm
  set a := g.cartanExponents R with ha_def
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hg⟩ := mem_doubleCoset.mp
    (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
  rw [← ha_def] at hg
  refine ⟨fun hnn i j ↦ ?_, fun hent i ↦ cartanExponents_nonneg_of_mem_range hent hϖ hπ hg i⟩
  let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun k ↦ ϖ ^ (a k).toNat
  have hD : D.map (algebraMap R K) =
      ((GeneralLinearGroup.diagonal fun k ↦ π ^ a k : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
    ext r s; by_cases hrs : r = s
    · subst hrs
      simp only [D, Matrix.map_apply, Matrix.diagonal_apply_eq, coe_diagonal_apply, map_pow, hπ,
        ← zpow_natCast, Int.toNat_of_nonneg (hnn r), Units.val_zpow_eq_zpow_val]
    · simp [D, hrs]
  refine ⟨((x : Matrix (Fin n) (Fin n) R) * D * (y : Matrix (Fin n) (Fin n) R)) i j, ?_⟩
  rw [← Matrix.map_apply (f := algebraMap R K), Matrix.map_mul, Matrix.map_mul, hD, hg]
  simp [val_map_apply]

private def revPermGL (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R :=
  let hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin n)) := by ext k; simp [Fin.revPerm]
  have hmul : Fin.revPerm.permMatrix R * Fin.revPerm.permMatrix R = 1 := by
    have h := (Matrix.permMatrixHom (R := R) (n := Fin n)).map_mul Fin.revPerm Fin.revPerm
    rw [hrev, map_one] at h; exact h.symm
  ⟨Fin.revPerm.permMatrix R, Fin.revPerm.permMatrix R, hmul, hmul⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem map_revPermGL_conj_diagonal (d : Fin n → Kˣ) :
    map (algebraMap R K) (revPermGL R n) * GeneralLinearGroup.diagonal (fun j ↦ d (Fin.rev j)) *
      map (algebraMap R K) (revPermGL R n)⁻¹ = GeneralLinearGroup.diagonal d := by
  have hPinv : (revPermGL R n)⁻¹ = revPermGL R n := Units.ext rfl
  rw [hPinv]; ext r s
  simp only [Units.val_mul, val_map_apply, coe_diagonal_apply, revPermGL, Equiv.Perm.permMatrix,
    Matrix.mul_apply, Matrix.map_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Fin.revPerm_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single r.rev]
  · by_cases hrs : r = s
    · subst hrs; simp [Fin.rev_rev]
    · simp [hrs, Fin.rev_rev, eq_comm]
  · intro k _ hk; simp [hk.symm]
  · simp

/-- Inversion negates and reverses the Cartan exponents. -/
theorem cartanExponents_inv (g : GL (Fin n) K) (i : Fin n) :
    g⁻¹.cartanExponents R i = -g.cartanExponents R (Fin.rev i) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π : Kˣ := Units.mk0 (algebraMap R K ϖ) (algebraMap_ne_zero_of_irreducible hϖ)
  have hπ : algebraMap R K ϖ = π := (Units.val_mk0 _).symm
  set a := g.cartanExponents R with ha_def
  have hvec : g⁻¹.cartanExponents R = fun j ↦ -a (Fin.rev j) := by
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hg⟩ := mem_doubleCoset.mp
      (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
    rw [← ha_def] at hg
    have hdinv : (GeneralLinearGroup.diagonal fun j ↦ π ^ a j)⁻¹ =
        GeneralLinearGroup.diagonal fun j ↦ π ^ (-a j) := by
      rw [← map_inv]; congr 1; funext j; rw [Pi.inv_apply, _root_.zpow_neg]
    refine (cartanExponents_eq_iff hϖ hπ _ _).mpr
      ⟨fun _ _ hj ↦ neg_le_neg (monotone_cartanExponents g (Fin.rev_le_rev.mpr hj)),
        mem_doubleCoset.mpr ⟨map (algebraMap R K) (y⁻¹ * revPermGL R n), ⟨_, rfl⟩,
          map (algebraMap R K) ((revPermGL R n)⁻¹ * x⁻¹), ⟨_, rfl⟩, ?_⟩⟩
    calc
      g⁻¹ = map (algebraMap R K) y⁻¹ * (GeneralLinearGroup.diagonal fun j ↦ π ^ a j)⁻¹ *
            map (algebraMap R K) x⁻¹ := by
              rw [hg, _root_.mul_inv_rev, _root_.mul_inv_rev, map_inv, map_inv, mul_assoc]
      _ = _ := by
            rw [hdinv, ← map_revPermGL_conj_diagonal (R := R) (d := fun j ↦ π ^ (-a j)),
              map_mul, map_mul]
            simp only [mul_assoc]
  exact congrFun hvec i

/-- The determinant of `g` is a unit of `R` times `π^(∑ i, g.cartanExponents R i)`. -/
theorem exists_unit_det_eq_mul_zpow_sum_cartanExponents (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) :
    ∃ u : Rˣ, (g : Matrix (Fin n) (Fin n) K).det =
      algebraMap R K u * (π : K) ^ (∑ i, g.cartanExponents R i) := by
  set a := g.cartanExponents R with ha_def
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hg⟩ := mem_doubleCoset.mp
    (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
  rw [← ha_def] at hg
  refine ⟨det x * det y, ?_⟩
  have hprod (s : Finset (Fin n)) : ∏ i ∈ s, (π : K) ^ a i = (π : K) ^ ∑ i ∈ s, a i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ π.ne_zero, ih]
  rw [hg]
  simp only [Units.val_mul, Matrix.det_mul, val_map_apply, coe_diagonal_apply,
    Matrix.det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul,
    Units.val_zpow_eq_zpow_val, hprod, val_det_apply]
  ring

/-- A matrix whose Cartan exponents are all nonnegative and sum to `1` has exponents
`(0, …, 0, 1)`. -/
theorem cartanExponents_eq_single_last_of_nonneg_of_sum_eq_one {g : GL (Fin n) K}
    (hnonneg : ∀ i, 0 ≤ g.cartanExponents R i) (hsum : ∑ i, g.cartanExponents R i = 1) :
    g.cartanExponents R = fun i ↦ if i.val + 1 = n then 1 else 0 := by
  cases n with
  | zero => simp at hsum
  | succ m =>
    have hlt_zero : ∀ i : Fin (m + 1), i ≠ Fin.last m → g.cartanExponents R i = 0 := by
      intro i hi; by_contra hne
      have h1 : 1 ≤ g.cartanExponents R i := by have := hnonneg i; omega
      have hlast : 1 ≤ g.cartanExponents R (Fin.last m) :=
        h1.trans (monotone_cartanExponents g (Fin.le_last i))
      have hadd := Finset.add_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
        (Finset.mem_univ _) hi
      omega
    have hlast : g.cartanExponents R (Fin.last m) = 1 := by
      rw [← hsum, Finset.sum_eq_single (Fin.last m) (fun i _ hi ↦ hlt_zero i hi) (by simp)]
    funext i; by_cases hi : i = Fin.last m
    · subst hi; simp [hlast]
    · have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
      simp [hlt_zero i hi, hne]

end Matrix.GeneralLinearGroup

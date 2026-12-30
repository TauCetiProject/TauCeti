/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
import TauCeti.Algebra.Order.Ring.MulGrowth
import TauCeti.Analysis.Matrix.GeneralLinearGroup.RealOrbit
import TauCeti.Data.Rat.BoundedDen
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CompactPowers
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Topology.Instances.Matrix

/-!
# Lattice points of a closed orbit in a Siegel domain

Let `φ` be a representation of `GLₙ` on `ℚᵐ`, let `w` be a vector of `ℝᵐ`, and let `Σ` be a standard
Siegel domain in `GLₙ(ℝ)`. Suppose that the orbit of `w` under `GLₙ(ℝ)` is closed and that its
stabilizer is stable under transposition. Then only finitely many vectors of a given lattice in `ℚᵐ`
have the form `g • w` with `g` in `Σ`. This is the finiteness theorem of Borel and Harish-Chandra
which carries reduction theory from `GLₙ` over to its reductive subgroups. The orbit under `GLₙ(ℝ)`
is closed as soon as the orbit under `GLₙ(ℂ)` is
(`TauCeti.GeneralLinear.isClosed_range_matrixHom_mulVec`).

The main point is that these lattice points lie in `Q • w` for a compact subset `Q` of `GLₙ(ℝ)`.
Write `g = v a k` with `v` unitriangular, `a` positive diagonal and `k` orthogonal, and let
`q = g • w` be a lattice point.

* The conjugates `a⁻¹ v a` and `a⁻² v a²` stay in a compact set, by the definition of `Σ`. So
  `a⁻¹ • q = (a⁻¹ v a) k • w` is bounded.
* In a rational basis of weight vectors for the diagonal torus, `a` multiplies the `i`-th coordinate
  by a number `χᵢ`, and each nonzero coordinate `qᵢ` of a lattice point is at least `1 / N` in
  absolute value. So `|χᵢ⁻² qᵢ| ≤ N |χᵢ⁻¹ qᵢ|²`, and `a⁻² • q` is bounded.
* Hence `a⁻¹ k • w = (a⁻² v a²)⁻¹ a⁻² • q` lies in a compact subset of the closed orbit of `w`, and
  is equal to `h • w` for some `h` in a compact subset of `GLₙ(ℝ)`.
* The stabilizer of `w` is stable under inverse transpose, which sends `a⁻¹ k` to `a k`. So
  `a k • w = ᵗh⁻¹ • w`, and `q = v ᵗh⁻¹ • w`.

## Main results

* `TauCeti.RealSiegel.exists_isCompact_image_standardDomain_inter_subset`: the lattice points in
  `Σ • w` lie in `Q • w` for a compact subset `Q` of `GLₙ(ℝ)`.
* `TauCeti.RealSiegel.finite_image_standardDomain_inter`: they are finite in number.
* `TauCeti.RealSiegel.finite_image_smul_standardDomain_inter`: the same for a translate `c • Σ` with
  `c` in `GLₙ(ℚ)`.

## References

* A. Borel, Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §§5.3–5.4. They let `GLₙ(ℝ)` act on the right, by `g⁻¹`, and use the inverse Siegel
  domain.
-/

public section

open Matrix Matrix.GeneralLinearGroup MulAction Set Topology
open scoped Pointwise

namespace TauCeti.RealSiegel

open GeneralLinear (matrixHom)

variable {m n : ℕ} {u t : ℝ}

/-- If `t ≤ aᵢ / aᵢ₊₁` for all `i`, then the ratios `aⱼ / aᵢ` for `i ≤ j` are bounded. -/
private theorem inv_mul_le_max_inv_pow (ht : 0 < t) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hat : ∀ i j, i ⋖ j → t ≤ a i / a j) {i j : Fin n} (hij : i ≤ j) :
    (a i)⁻¹ * a j ≤ max t⁻¹ 1 ^ n := by
  have h := le_pow_sub_mul_of_forall_covBy (f := fun i ↦ (a i)⁻¹) (r := max t⁻¹ 1)
    (by positivity) (fun i j hij ↦ ?_) hij
  · rw [← le_mul_inv_iff₀ (ha j)]
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_right _ _) (by omega))
      (inv_pos.2 (ha j)).le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left t⁻¹ 1) (inv_pos.2 (ha j)).le)
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos ht (ha j)) ((le_div_iff₀ (ha j)).1 (hat i j hij))

/-- For `g = v * a * k` in a Siegel domain, the factors `v` and `k` and the conjugates of `v` by
`a⁻¹` and `a⁻²` lie in a compact set which depends only on the domain. -/
private theorem exists_isCompact_iwasawa_factors (n : ℕ) (u : ℝ) (ht : 0 < t) :
    ∃ S : Set (GL (Fin n) ℝ), IsCompact S ∧ ∀ g ∈ standardDomain n u t,
      ∃ (v k : GL (Fin n) ℝ) (s : Fin n → ℝˣ), g = v * GeneralLinearGroup.diagonal s * k ∧
        k ∈ S ∧ inverseTranspose k = k ∧ ∀ e ≤ 2, (GeneralLinearGroup.diagonal s ^ e)⁻¹ * v *
          GeneralLinearGroup.diagonal s ^ e ∈ S := by
  set M : ℝ := max t⁻¹ 1 ^ n
  have hM : 1 ≤ M := one_le_pow₀ (le_max_right _ _)
  set C : ℝ := max 1 (|u| * M ^ 2)
  refine ⟨_, isCompact_setOf_abs_apply_le_and_le_abs_det C one_pos, fun g hg ↦ ?_⟩
  obtain ⟨v, a, k, hv, ha, hk, hvu, hat, hg⟩ := mem_standardDomain_iff.1 hg
  let s : Fin n → ℝˣ := fun i ↦ Units.mk0 (a i) (ha i).ne'
  let v' : GL (Fin n) ℝ := GeneralLinearGroup.mk'' v hv.isUnit_det
  let k' : GL (Fin n) ℝ := Unitary.toUnits ⟨k, hk⟩
  have hk' : (k' : Matrix (Fin n) (Fin n) ℝ) = k := rfl
  refine ⟨v', k', s, Units.ext ?_, ⟨fun i j ↦ ?_, ?_⟩, ?_, fun e he ↦ ?_⟩
  · rw [Units.val_mul, Units.val_mul, coe_diagonal_apply, hk', hg]
    rfl
  · exact (entry_norm_bound_of_unitary hk i j).trans (le_max_left _ _)
  · exact (CStarRing.norm_of_mem_unitary (det_of_mem_unitary hk)).ge
  · exact (mem_unitarySubgroup_GL_iff_inverseTranspose_eq_self k').1
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 hk)
  · have hval : (((GeneralLinearGroup.diagonal s ^ e)⁻¹ * v' * GeneralLinearGroup.diagonal s ^ e :
        GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          diagonal (fun i ↦ (a i ^ e)⁻¹) * v * diagonal (fun i ↦ a i ^ e) := by
      simp only [← map_pow, ← map_inv, Units.val_mul, coe_diagonal_apply]
      simp [s, v']
    have huni := hv.diagonal_mul_mul_diagonal (d := fun i ↦ (a i ^ e)⁻¹) (e := fun i ↦ a i ^ e)
      fun i ↦ inv_mul_cancel₀ (pow_pos (ha i) e).ne'
    rw [mem_ofPred_eq, hval, huni.det_eq_one, abs_one]
    refine ⟨fun i j ↦ ?_, le_rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · refine le_max_of_le_right ?_
      rw [mul_diagonal, diagonal_mul, mul_comm (_)⁻¹, mul_assoc, abs_mul, ← inv_pow, ← mul_pow,
        abs_of_pos (pow_pos (mul_pos (inv_pos.2 (ha i)) (ha j)) e)]
      have hpos := (mul_pos (inv_pos.2 (ha i)) (ha j)).le
      exact mul_le_mul ((hvu i j hij).trans (le_abs_self u))
        ((pow_le_pow_left₀ hpos (inv_mul_le_max_inv_pow ht ha hat hij.le) e).trans
          (pow_le_pow_right₀ hM he)) (pow_nonneg hpos e) (abs_nonneg u)
    · rw [huni.apply_diag, abs_one]
      exact le_max_left _ _
    · rw [huni.isUpperTriangular hij, abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

/-- If `z` is zero or at least `1 / N` in absolute value, a bound on `c⁻¹ z` bounds `c⁻² z`. -/
private theorem abs_inv_sq_mul_le {N c z R : ℝ} (hN : 0 < N) (hz : z = 0 ∨ 1 ≤ N * |z|)
    (h : |c⁻¹ * z| ≤ R) : |(c ^ 2)⁻¹ * z| ≤ N * R ^ 2 := by
  rcases hz with rfl | hz
  · rw [mul_zero, abs_zero]
    positivity
  · calc |(c ^ 2)⁻¹ * z| ≤ |(c ^ 2)⁻¹ * z| * (N * |z|) := le_mul_of_one_le_right (abs_nonneg _) hz
      _ = N * |c⁻¹ * z| ^ 2 := by
        rw [abs_mul, abs_mul, abs_inv, abs_inv, abs_pow]
        ring
      _ ≤ N * R ^ 2 := by gcongr

/-- Rational matrices act compatibly on rational vectors and on their images in `ℝᵐ`. -/
private theorem map_mulVec_ratCast (p : GL (Fin m) ℚ) (q : Fin m → ℚ) :
    (GeneralLinearGroup.map (algebraMap ℚ ℝ) p : Matrix (Fin m) (Fin m) ℝ) *ᵥ
      (fun i ↦ (q i : ℝ)) = fun i ↦ (((p : Matrix (Fin m) (Fin m) ℚ) *ᵥ q) i : ℝ) := by
  rw [GeneralLinearGroup.val_map_apply]
  exact (funext fun i ↦ RingHom.map_mulVec (algebraMap ℚ ℝ) _ q i).symm

/-- The coordinates of a finitely generated group of rational vectors with respect to a rational
basis are zero or bounded below. -/
private theorem exists_one_le_mul_abs_mulVec (p : GL (Fin m) ℚ) {Γ : Submodule ℤ (Fin m → ℚ)}
    (hΓ : Γ.FG) : ∃ N : ℝ, 0 < N ∧ ∀ q ∈ Γ, ∀ i,
      ((GeneralLinearGroup.map (algebraMap ℚ ℝ) p : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (fun i ↦ (q i : ℝ))) i = 0 ∨
      1 ≤ N * |((GeneralLinearGroup.map (algebraMap ℚ ℝ) p : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (fun i ↦ (q i : ℝ))) i| := by
  obtain ⟨N, hN, hden⟩ := (hΓ.map ((mulVecLin (p : Matrix (Fin m) (Fin m) ℚ)).restrictScalars
    ℤ)).exists_forall_den_dvd
  refine ⟨N, by positivity, fun q hq i ↦ ?_⟩
  rw [map_mulVec_ratCast]
  dsimp only
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (hden _ (Submodule.mem_map_of_mem hq) i)
  simp only [LinearMap.restrictScalars_apply, mulVecLin_apply] at hle
  generalize ((p : Matrix (Fin m) (Fin m) ℚ) *ᵥ q) i = r at hle
  refine or_iff_not_imp_left.2 fun hr ↦ ?_
  have hr : r.num ≠ 0 := Rat.num_ne_zero.2 (by exact_mod_cast hr)
  have hnum := congrArg abs (Rat.mul_den_eq_num r)
  rw [abs_mul, Nat.abs_cast, mul_comm] at hnum
  have h : (1 : ℚ) ≤ N * |r| := calc
    (1 : ℚ) ≤ |(r.num : ℚ)| := by exact_mod_cast Int.one_le_abs hr
    _ = r.den * |r| := hnum.symm
    _ ≤ N * |r| := by gcongr
  exact_mod_cast h

variable
  {φ : GeneralLinear.coordinateHopfAlgebra ℚ m →ₐc[ℚ] GeneralLinear.coordinateHopfAlgebra ℚ n}
  {w : Fin m → ℝ} {Γ : Submodule ℤ (Fin m → ℚ)}

/-- In coordinates with respect to a suitable rational basis, the diagonal torus acts by
monomials. The statement is for the inverses of powers of a diagonal matrix. -/
private theorem exists_mulVec_matrixHom_diagonal_pow_inv
    (φ : GeneralLinear.coordinateHopfAlgebra ℚ m →ₐc[ℚ] GeneralLinear.coordinateHopfAlgebra ℚ n) :
    ∃ (p : GL (Fin m) ℚ) (d : Fin m → Fin n → ℤ), ∀ (s : Fin n → ℝˣ) (e : ℕ) (v : Fin m → ℝ) i,
      ((GeneralLinearGroup.map (algebraMap ℚ ℝ) p : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (matrixHom φ ℝ (GeneralLinearGroup.diagonal s ^ e)⁻¹ : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) i =
      (((∏ j, s j ^ d i j : ℝˣ) : ℝ) ^ e)⁻¹ *
        ((GeneralLinearGroup.map (algebraMap ℚ ℝ) p : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) i := by
  obtain ⟨p, d, hp⟩ := GeneralLinear.exists_matrixHom_diagonal_eq φ
  refine ⟨p⁻¹, d, fun s e v i ↦ ?_⟩
  have hs : ∏ j, (s ^ e)⁻¹ j ^ d i j = ((∏ j, s j ^ d i j) ^ e)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Pi.inv_apply, Pi.pow_apply, _root_.inv_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  rw [← map_pow, ← map_inv, hp, mulVec_mulVec, ← Units.val_mul, map_inv, ← mul_assoc,
    inv_mul_cancel_left, Units.val_mul, ← mulVec_mulVec, coe_diagonal_apply, mulVec_diagonal, hs,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]

/-- The vectors with bounded coordinates with respect to a basis form a compact set. -/
private theorem isCompact_preimage_mulVec_closedBall (p : GL (Fin m) ℝ) (r : ℝ) :
    IsCompact (((p : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) ⁻¹' Metric.closedBall 0 r) := by
  have hcont (x : GL (Fin m) ℝ) : Continuous ((x : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) :=
    continuous_const.matrix_mulVec continuous_id
  refine ((isCompact_closedBall 0 r).image (hcont p⁻¹)).of_isClosed_subset
    (Metric.isClosed_closedBall.preimage (hcont p)) fun v hv ↦ ⟨_, hv, ?_⟩
  dsimp only
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- **The torus part of the weight bound.** For the lattice points `q = v a k • w` with `v a k` in a
Siegel domain, the vectors `a⁻¹ k • w` stay in a compact set. No condition on `w` is needed. -/
private theorem exists_isCompact_diagonal_inv_mul_mulVec_mem (u : ℝ) (ht : 0 < t)
    (φ : GeneralLinear.coordinateHopfAlgebra ℚ m →ₐc[ℚ] GeneralLinear.coordinateHopfAlgebra ℚ n)
    (w : Fin m → ℝ) (hΓ : Γ.FG) :
    ∃ (S : Set (GL (Fin n) ℝ)) (K : Set (Fin m → ℝ)), IsCompact S ∧ IsCompact K ∧
      ∀ g ∈ standardDomain n u t, ∀ q ∈ Γ,
        (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = (fun i ↦ (q i : ℝ)) →
          ∃ v ∈ S, ∃ (k : GL (Fin n) ℝ) (s : Fin n → ℝˣ),
            g = v * GeneralLinearGroup.diagonal s * k ∧ inverseTranspose k = k ∧
              (matrixHom φ ℝ ((GeneralLinearGroup.diagonal s)⁻¹ * k) :
                Matrix (Fin m) (Fin m) ℝ) *ᵥ w ∈ K := by
  let _ : MulAction (GL (Fin n) ℝ) (Fin m → ℝ) := MulAction.compHom _ (matrixHom φ ℝ)
  have : ContinuousSMul (GL (Fin n) ℝ) (Fin m → ℝ) :=
    continuousSMul_compHom (GeneralLinear.continuous_matrixHom φ)
  -- This is the definition of the action.
  have hsmul (g : GL (Fin n) ℝ) (v : Fin m → ℝ) :
      (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ v = g • v := rfl
  simp only [hsmul]
  -- Coordinates in a rational basis which diagonalises the diagonal torus.
  obtain ⟨p, d, hp⟩ := exists_mulVec_matrixHom_diagonal_pow_inv φ
  let c (v : Fin m → ℝ) : Fin m → ℝ :=
    (GeneralLinearGroup.map (algebraMap ℚ ℝ) p : Matrix (Fin m) (Fin m) ℝ) *ᵥ v
  have hdiag (s : Fin n → ℝˣ) (e : ℕ) (v : Fin m → ℝ) (i : Fin m) :
      c ((GeneralLinearGroup.diagonal s ^ e)⁻¹ • v) i =
        (((∏ j, s j ^ d i j : ℝˣ) : ℝ) ^ e)⁻¹ * c v i := hp s e v i
  have hc : Continuous c := continuous_const.matrix_mulVec continuous_id
  obtain ⟨N, hN, hΓN⟩ := exists_one_le_mul_abs_mulVec p hΓ
  obtain ⟨S, hS, hSD⟩ := exists_isCompact_iwasawa_factors n u ht
  -- The coordinates are bounded by `R` on `(S * S) • w`, which contains `a⁻¹ • q`.
  have horb : Continuous fun g : GL (Fin n) ℝ ↦ g • w := continuous_id.smul continuous_const
  obtain ⟨R, hR⟩ := (((hS.mul hS).image horb).image hc).isBounded.exists_norm_le
  refine ⟨S, S⁻¹ • (c ⁻¹' Metric.closedBall 0 (N * R ^ 2)), hS,
    hS.inv.smul_set (isCompact_preimage_mulVec_closedBall _ _), fun g hg q hq hgq ↦ ?_⟩
  obtain ⟨v, k, s, rfl, hk, hkθ, hv⟩ := hSD g hg
  refine ⟨v, by simpa using hv 0 (Nat.zero_le _), k, s, rfl, hkθ, ?_⟩
  set a := GeneralLinearGroup.diagonal s with ha
  have hx i : |((∏ j, s j ^ d i j : ℝˣ) : ℝ)⁻¹ * c (fun i ↦ (q i : ℝ)) i| ≤ R := by
    have h := hdiag s 1 (fun i ↦ (q i : ℝ)) i
    rw [pow_one, pow_one] at h
    rw [← h]
    refine (norm_le_pi_norm (c _) i).trans (hR _ (mem_image_of_mem c
      ⟨_, mul_mem_mul (hv 1 one_le_two) hk, ?_⟩))
    simp only [← hgq, smul_smul, ← ha]
    congr 1
    group
  refine ⟨_, Set.inv_mem_inv.2 (hv 2 le_rfl), (a ^ 2)⁻¹ • (fun i ↦ (q i : ℝ)), ?_, ?_⟩
  · rw [mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [hdiag]
    exact abs_inv_sq_mul_le hN (hΓN q hq i) (hx i)
  · simp only [← hgq, smul_smul]
    congr 1
    group

/-- **Weight bound for closed orbits.** Let `φ` be a representation of `GLₙ` on `ℚᵐ`, and let `w` be
a vector of `ℝᵐ` whose orbit under `GLₙ(ℝ)` is closed and whose stabilizer in `GLₙ(ℝ)` is stable
under transposition. For every Siegel domain `Σₙ(u, t)` with `0 < t` and every finitely generated
subgroup `Γ` of `ℚᵐ`, there is a compact subset `Q` of `GLₙ(ℝ)` such that
`Σₙ(u, t) • w ∩ Γ ⊆ Q • w`. -/
theorem exists_isCompact_image_standardDomain_inter_subset (u : ℝ) (ht : 0 < t)
    (hw : IsClosed (range fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w))
    (hstab : ∀ g, (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w →
      (matrixHom φ ℝ (transposeMulEquiv _ g).unop : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w)
    (hΓ : Γ.FG) :
    ∃ Q : Set (GL (Fin n) ℝ), IsCompact Q ∧
      (fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) '' standardDomain n u t ∩
        (fun q i ↦ (q i : ℝ)) '' (Γ : Set (Fin m → ℚ)) ⊆
          (fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) '' Q := by
  let _ : MulAction (GL (Fin n) ℝ) (Fin m → ℝ) := MulAction.compHom _ (matrixHom φ ℝ)
  have : ContinuousSMul (GL (Fin n) ℝ) (Fin m → ℝ) :=
    continuousSMul_compHom (GeneralLinear.continuous_matrixHom φ)
  -- This is the definition of the action.
  have hsmul (g : GL (Fin n) ℝ) (v : Fin m → ℝ) :
      (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ v = g • v := rfl
  obtain ⟨S, K, hS, hK, hSK⟩ := exists_isCompact_diagonal_inv_mul_mulVec_mem u ht φ w hΓ
  simp only [hsmul] at hw hstab hSK ⊢
  -- The part of `K` in the orbit lifts to a compact subset `D` of the group.
  obtain ⟨D, hD, hDK⟩ := exists_isCompact_subset_image_smul_of_isLocallyClosed
    (G := GL (Fin n) ℝ) (x := w) hw.isLocallyClosed (hK.inter_right hw) inter_subset_right
  refine ⟨S * inverseTranspose '' D, hS.mul (hD.image continuous_inverseTranspose), ?_⟩
  rintro _ ⟨⟨g, hg, rfl⟩, q, hq, hgq⟩
  obtain ⟨v, hv, k, s, rfl, hk, hvk⟩ := hSK g hg q hq hgq.symm
  obtain ⟨h, hhD, hh⟩ := hDK ⟨hvk, _, rfl⟩
  refine ⟨_, mul_mem_mul hv (mem_image_of_mem _ hhD), ?_⟩
  -- Apply inverse transpose to the element `h⁻¹ a⁻¹ k` of the stabilizer.
  have hfix : ((h⁻¹ * ((GeneralLinearGroup.diagonal s)⁻¹ * k))⁻¹) • w = w := by
    rw [inv_smul_eq_iff, mul_smul, eq_inv_smul_iff]
    exact hh
  have hθ := hstab _ hfix
  have hs : inverseTranspose (GeneralLinearGroup.diagonal s) = (GeneralLinearGroup.diagonal s)⁻¹ :=
    (inverseTranspose_diagGL s).trans (map_inv GeneralLinearGroup.diagonal s)
  rw [unop_transposeMulEquiv_eq_inverseTranspose_inv, inv_inv, map_mul, map_mul, map_inv, map_inv,
    hs, inv_inv, hk, mul_smul, inv_smul_eq_iff] at hθ
  simp only [mul_assoc v, mul_smul v, hθ]

/-- **Lattice points of a closed orbit in a Siegel domain.** Let `φ` be a representation of `GLₙ` on
`ℚᵐ`, and let `w` be a vector of `ℝᵐ` whose orbit under `GLₙ(ℝ)` is closed and whose stabilizer in
`GLₙ(ℝ)` is stable under transposition. For every Siegel domain `Σₙ(u, t)` with `0 < t` and every
finitely generated subgroup `Γ` of `ℚᵐ`, the set `Σₙ(u, t) • w ∩ Γ` is finite. -/
theorem finite_image_standardDomain_inter (u : ℝ) (ht : 0 < t)
    (hw : IsClosed (range fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w))
    (hstab : ∀ g, (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w →
      (matrixHom φ ℝ (transposeMulEquiv _ g).unop : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w)
    (hΓ : Γ.FG) :
    ((fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) '' standardDomain n u t ∩
      (fun q i ↦ (q i : ℝ)) '' (Γ : Set (Fin m → ℚ))).Finite := by
  obtain ⟨Q, hQ, hsub⟩ := exists_isCompact_image_standardDomain_inter_subset u ht hw hstab hΓ
  have hbdd := (hQ.image ((Units.continuous_val.comp
    (GeneralLinear.continuous_matrixHom φ)).matrix_mulVec (continuous_const (y := w)))).isBounded
  obtain ⟨N, hN, hden⟩ := hΓ.exists_forall_den_dvd
  refine ((Set.Finite.pi' fun i ↦ (hbdd.image_eval i).finite_setOf_rat_den_le N).image
    fun (q : Fin m → ℚ) i ↦ (q i : ℝ)).subset ?_
  rintro _ ⟨hx, q, hq, rfl⟩
  exact ⟨q, fun i ↦ ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (hden q hq i), _,
    hsub ⟨hx, q, hq, rfl⟩, rfl⟩, rfl⟩

/-- **Lattice points of a closed orbit in a rational translate of a Siegel domain.** Under the
hypotheses of `TauCeti.RealSiegel.finite_image_standardDomain_inter`, the set
`(c • Σₙ(u, t)) • w ∩ Γ` is finite for every `c` in `GLₙ(ℚ)`. -/
theorem finite_image_smul_standardDomain_inter (c : GL (Fin n) ℚ) (u : ℝ) (ht : 0 < t)
    (hw : IsClosed (range fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w))
    (hstab : ∀ g, (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w →
      (matrixHom φ ℝ (transposeMulEquiv _ g).unop : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w)
    (hΓ : Γ.FG) :
    ((fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) ''
        (GeneralLinearGroup.map (algebraMap ℚ ℝ) c • standardDomain n u t) ∩
      (fun q i ↦ (q i : ℝ)) '' (Γ : Set (Fin m → ℚ))).Finite := by
  -- `c Σ w ∩ Γ` is the image under `c` of `Σ w ∩ c⁻¹ Γ`.
  have hcast (h : GL (Fin n) ℚ) : matrixHom φ ℝ (GeneralLinearGroup.map (algebraMap ℚ ℝ) h) =
      GeneralLinearGroup.map (algebraMap ℚ ℝ) (matrixHom φ ℚ h) := by
    simpa only [Algebra.toRingHom_ofId] using
      (GeneralLinear.map_matrixHom φ (Algebra.ofId ℚ ℝ) h).symm
  refine ((finite_image_standardDomain_inter u ht hw hstab (hΓ.map ((mulVecLin
    (matrixHom φ ℚ c⁻¹ : Matrix (Fin m) (Fin m) ℚ)).restrictScalars ℤ))).image fun v ↦
      (matrixHom φ ℝ (GeneralLinearGroup.map (algebraMap ℚ ℝ) c) : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        v).subset ?_
  rintro _ ⟨⟨_, ⟨g, hg, rfl⟩, rfl⟩, q, hq, hgq⟩
  refine ⟨_, ⟨⟨g, hg, rfl⟩, _, Submodule.mem_map_of_mem hq, ?_⟩, ?_⟩
  · refine (map_mulVec_ratCast (matrixHom φ ℚ c⁻¹) q).symm.trans ?_
    dsimp only at hgq ⊢
    rw [← hcast, hgq, smul_eq_mul, mulVec_mulVec, ← Units.val_mul, ← map_mul, map_inv,
      inv_mul_cancel_left]
  · dsimp only
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, smul_eq_mul]

end TauCeti.RealSiegel

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical

/-!
# Parametrised elements of the unipotent radical of an isotropic matrix

Let `R` be a commutative ring with involution, `J` a hermitian invertible `n × n` matrix over `R`
and `a` an `n × n` matrix whose columns are isotropic for the form of `J`: `aᴴ J a = 0`. This file
gives an explicit parametrisation of `Matrix.unipotentRadical J a` and the reduction step used to
move an element of the radical close to `1` by elements with prescribed parameters.

For a matrix `T`, `Matrix.radicalElem J T = 1 + 2 (T - Tᴴ - Tᴴ J T) J`. For `T = w aᴴ` with
`aᴴ J w = 0` this is `exp (2 S) = 1 + 2 S + 2 S²` for `S = (T - Tᴴ) J`, which has `S³ = 0`.

## Main definitions and results

* `Matrix.radicalElem J T`: the matrix `1 + 2 (T - Tᴴ - Tᴴ J T) J`.
* `Matrix.star_radicalElem_mul_mul_radicalElem`: for `aᴴ J a = aᴴ J w = 0`,
  `radicalElem J (w aᴴ)` preserves the form of `J`.
* `Matrix.radicalElem_mul_radicalElem`: the product of `radicalElem J (w aᴴ)` and
  `radicalElem J (z aᴴ)` is `radicalElem J ((w + z - a wᴴ J z) aᴴ)`.
* `Matrix.mem_unipotentRadical_of_eq_radicalElem`: an invertible matrix equal to
  `radicalElem J (w aᴴ)` lies in `unipotentRadical J a`.
* `Matrix.eq_radicalElem_of_mem_unipotentRadical`: if the columns of `y` span `a^⊥`, in the form
  `y e + 2 b aᴴ J = 1` with `aᴴ J y = 0`, every element `u` of `unipotentRadical J a` is
  `radicalElem J (y c aᴴ)` for `c = e (u - 1 - a bᴴ J u) b`.
* `Matrix.exists_radicalElem_mul_eq`: under the same hypotheses, with `y e + 2 b s aᴴ J = 1`,
  for every `u` in the radical there is `c` such that for every `p` there is `d` such that for
  every `q` the element `x = radicalElem J ((a q - y p) s aᴴ)` of the radical satisfies
  `x u = radicalElem J ((y (c - p) - a (d - q)) s aᴴ)`. Taking `p`, `q` to be approximations of
  `c`, `d` makes the parameter of `x u` small.
* `Matrix.conjTranspose_mul_mul_mul_eq_of_mem_unipotentRadical`: an element `g` of the radical
  satisfies `Wᴴ J g V = Wᴴ J V` for all matrices `V`, `W` with columns in `a^⊥`.
* `Matrix.exists_inv_mul_radicalElem_mul_mul_eq`: the reduction step read in a frame `x` with
  `(x⁻¹)ᴴ D = J x`, for the radical of `D` and `x⁻¹ X`; and
  `Matrix.exists_inv_mul_radicalElem_map_mul_mul_eq`, the same for data over a smaller ring read
  through a ring homomorphism commuting with the involutions, with approximations over that ring.
* `Matrix.norm_radicalElem_nsmul_sub_one_le`: over `ℝ` or `ℂ`, if `‖D‖ ≤ 1` and `‖T‖ ≤ t` then
  `‖radicalElem D (M T) - 1‖ ≤ 2 (2 M t + (M t)²)` in the operator norm; and
  `Matrix.norm_mul_sub_mul_mul_conjTranspose_le` bounds the reduced parameter `(B C - A D) Aᴴ`.

## Attribution

Adapted from `New.Reduction.radicalElem`, `New.Reduction.gram_radicalElem`,
`New.Reduction.mem_dilationGroup_of_eq_radicalElem`, `New.Reduction.radicalElem_mul`,
`New.Reduction.eq_radicalElem_of_mem_dilationGroup` and `New.Reduction.exists_radicalElem_mul_eq`
in `src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
radical is a dilation group and the rounding is a map on matrices; here the radical is
`Matrix.unipotentRadical` and the reduction step quantifies over the approximations.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
  {J a w z y e b : Matrix n n R}

/-- The matrix `1 + 2 (T - Tᴴ - Tᴴ J T) J`. For hermitian `J` and `T = w aᴴ` with
`aᴴ J a = aᴴ J w = 0` it lies in the unipotent radical of `a`
(`Matrix.mem_unipotentRadical_of_eq_radicalElem`). -/
@[expose] def radicalElem (J T : Matrix n n R) : Matrix n n R :=
  1 + 2 * ((T - Tᴴ - Tᴴ * J * T) * J)

theorem radicalElem_def (J T : Matrix n n R) :
    radicalElem J T = 1 + 2 * ((T - Tᴴ - Tᴴ * J * T) * J) :=
  rfl

omit [DecidableEq n] in
/-- If `J` is hermitian and `aᴴ J w = 0`, then `aᴴ J w z = 0` and `wᴴ J a z = 0` for all `z`. -/
theorem conjTranspose_mul_mul_mul_eq_zero (hJ : Jᴴ = J) (hw : aᴴ * (J * w) = 0)
    (z : Matrix n n R) : aᴴ * (J * (w * z)) = 0 ∧ wᴴ * (J * (a * z)) = 0 := by
  have hw' : wᴴ * (J * a) = 0 := by
    simpa [conjTranspose_mul, hJ, Matrix.mul_assoc] using congrArg conjTranspose hw
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc J, ← Matrix.mul_assoc, hw, Matrix.zero_mul]
  · rw [← Matrix.mul_assoc J, ← Matrix.mul_assoc, hw', Matrix.zero_mul]

/-- `radicalElem` commutes with ring homomorphisms that commute with the involutions. -/
theorem radicalElem_map {S : Type*} [CommRing S] [StarRing S] (f : R →+* S)
    (hf : Function.Semiconj f star star) (J T : Matrix n n R) :
    (radicalElem J T).map f = radicalElem (J.map f) (T.map f) := by
  simp [radicalElem, two_mul, Matrix.map_add, Matrix.map_sub, Matrix.map_mul,
    Matrix.map_one _ f.map_zero f.map_one, conjTranspose_map f hf]

/-- **Change of frame.** If `x` carries the form of `D` to that of `J`, in the sense that
`(x⁻¹)ᴴ D = J x`, then conjugating `radicalElem J T` by `x` gives `radicalElem D (x⁻¹ T (x⁻¹)ᴴ)`. -/
theorem inv_mul_radicalElem_mul {D : Matrix n n R} {x : GL n R}
    (hx : star (↑x⁻¹ : Matrix n n R) * D = J * x) (T : Matrix n n R) :
    (↑x⁻¹ : Matrix n n R) * radicalElem J T * x =
      radicalElem D ((↑x⁻¹ : Matrix n n R) * T * star (↑x⁻¹ : Matrix n n R)) := by
  set xi : Matrix n n R := ↑x⁻¹
  have h_inv : xi * (x : Matrix n n R) = 1 := by simp [xi]
  have hJ : star xi * D * xi = J := by
    rw [hx, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have h_star : (xi * T * star xi)ᴴ = xi * Tᴴ * star xi := by
    simp [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
  have h_quad : xi * Tᴴ * star xi * D * (xi * T * star xi) = xi * (Tᴴ * J * T) * star xi := by
    rw [← hJ]
    simp only [Matrix.mul_assoc]
  have key : (xi * T * star xi - xi * Tᴴ * star xi - xi * Tᴴ * star xi * D * (xi * T * star xi)) *
      D = xi * ((T - Tᴴ - Tᴴ * J * T) * J) * x := by
    rw [h_quad]
    calc _ = xi * (T - Tᴴ - Tᴴ * J * T) * (star xi * D) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hx]
          simp only [Matrix.mul_assoc]
  rw [radicalElem_def, radicalElem_def, h_star, key]
  simp only [two_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc, h_inv]

/-- For a natural number `M`, `radicalElem J (M • T) - 1 = M • 2 ((T - Tᴴ - M Tᴴ J T) J)`. -/
theorem radicalElem_nsmul_sub_one (J T : Matrix n n R) (M : ℕ) :
    radicalElem J (M • T) - 1 = M • (2 * ((T - Tᴴ - M • (Tᴴ * J * T)) * J)) := by
  rw [radicalElem_def, add_sub_cancel_left, conjTranspose_nsmul]
  have h : M • Tᴴ * J * (M • T) = M • (M • (Tᴴ * J * T)) := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  rw [h, ← smul_sub, ← smul_sub, smul_mul_assoc, mul_smul_comm]

section Norm

open scoped Matrix.Norms.L2Operator

/-- If `‖D‖ ≤ 1` and `‖T‖ ≤ t` in the operator norm, then
`‖radicalElem D (M • T) - 1‖ ≤ 2 (2 M t + (M t)²)`. -/
theorem norm_radicalElem_nsmul_sub_one_le {𝕜 : Type*} [RCLike 𝕜] {D T : Matrix n n 𝕜}
    (hD : ‖D‖ ≤ 1) {t : ℝ} (hT : ‖T‖ ≤ t) (M : ℕ) :
    ‖radicalElem D (M • T) - 1‖ ≤ 2 * (2 * (M * t) + (M * t) ^ 2) := by
  have ht : 0 ≤ t := (norm_nonneg _).trans hT
  have hTs : ‖Tᴴ‖ ≤ t := by rwa [l2_opNorm_conjTranspose]
  have h_quad : ‖Tᴴ * D * T‖ ≤ t ^ 2 :=
    calc ‖Tᴴ * D * T‖ ≤ ‖Tᴴ‖ * ‖D‖ * ‖T‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ t * 1 * t := by gcongr
      _ = t ^ 2 := by ring
  have h_inner : ‖T - Tᴴ - M • (Tᴴ * D * T)‖ ≤ 2 * t + M * t ^ 2 :=
    calc _ ≤ ‖T‖ + ‖Tᴴ‖ + M * ‖Tᴴ * D * T‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) norm_nsmul_le)
      _ ≤ t + t + M * t ^ 2 := by gcongr
      _ = 2 * t + M * t ^ 2 := by ring
  have h_mul : ‖(T - Tᴴ - M • (Tᴴ * D * T)) * D‖ ≤ 2 * t + M * t ^ 2 :=
    calc _ ≤ ‖T - Tᴴ - M • (Tᴴ * D * T)‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ ‖T - Tᴴ - M • (Tᴴ * D * T)‖ * 1 := by gcongr
      _ ≤ 2 * t + M * t ^ 2 := by rw [mul_one]; exact h_inner
  rw [radicalElem_nsmul_sub_one]
  calc _ ≤ M * ‖2 * ((T - Tᴴ - M • (Tᴴ * D * T)) * D)‖ := norm_nsmul_le
    _ ≤ M * (2 * (2 * t + M * t ^ 2)) := by
        gcongr
        rw [two_mul, two_mul]
        exact (norm_add_le _ _).trans (add_le_add h_mul h_mul)
    _ = 2 * (2 * (M * t) + (M * t) ^ 2) := by ring

/-- The parameter `(B C - A D) Aᴴ` of a reduced radical element is bounded by `2 a b c` in the
operator norm when `‖A‖ ≤ a ≤ b`, `‖B‖ ≤ b` and `‖C‖, ‖D‖ ≤ c`. -/
theorem norm_mul_sub_mul_mul_conjTranspose_le {𝕜 : Type*} [RCLike 𝕜] {A B C D : Matrix n n 𝕜}
    {a b c : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ c) (hab : a ≤ b) :
    ‖(B * C - A * D) * Aᴴ‖ ≤ 2 * (a * b * c) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hc : 0 ≤ c := (norm_nonneg _).trans hC
  have hb : 0 ≤ b := ha.trans hab
  have h_sub : ‖B * C - A * D‖ ≤ b * c + a * c :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hB hC (norm_nonneg _) hb))
      ((norm_mul_le _ _).trans (mul_le_mul hA hD (norm_nonneg _) ha)))
  calc _ ≤ ‖B * C - A * D‖ * ‖Aᴴ‖ := norm_mul_le _ _
    _ ≤ (b * c + a * c) * a := by
        rw [l2_opNorm_conjTranspose]
        exact mul_le_mul h_sub hA (norm_nonneg _) (add_nonneg (mul_nonneg hb hc) (mul_nonneg ha hc))
    _ ≤ 2 * (a * b * c) := by nlinarith [mul_le_mul_of_nonneg_right hab (mul_nonneg ha hc)]

end Norm

section IsotropicRadical

variable (hJ : Jᴴ = J) (ha : aᴴ * (J * a) = 0)
include hJ ha

/-- If `J` is hermitian and `aᴴ J a = aᴴ J w = 0`, then `radicalElem J (w aᴴ)` preserves the form
of `J`. -/
theorem star_radicalElem_mul_mul_radicalElem (hw : aᴴ * (J * w) = 0) :
    star (radicalElem J (w * aᴴ)) * J * radicalElem J (w * aᴴ) = J := by
  rw [star_eq_conjTranspose]
  simp [radicalElem, hJ, conjTranspose_mul_mul_mul_eq_zero hJ ha,
    conjTranspose_mul_mul_mul_eq_zero hJ hw, Matrix.mul_assoc, sub_mul, mul_sub, two_mul,
    add_mul, mul_add]
  abel

/-- If `J` is hermitian and `aᴴ J a = aᴴ J w = aᴴ J z = 0`, the product of the radical elements
with parameters `w` and `z` has the parameter `w + z - a wᴴ J z`. -/
theorem radicalElem_mul_radicalElem (hw : aᴴ * (J * w) = 0) (hz : aᴴ * (J * z) = 0) :
    radicalElem J (w * aᴴ) * radicalElem J (z * aᴴ) =
      radicalElem J ((w + z - a * (wᴴ * J * z)) * aᴴ) := by
  simp [radicalElem, hJ, conjTranspose_mul_mul_mul_eq_zero hJ ha,
    conjTranspose_mul_mul_mul_eq_zero hJ hw, conjTranspose_mul_mul_mul_eq_zero hJ hz,
    Matrix.mul_assoc, sub_mul, mul_sub, two_mul, mul_add, add_mul]
  abel

/-- If `J` is hermitian and `aᴴ J a = aᴴ J w = 0`, an invertible matrix equal to
`radicalElem J (w aᴴ)` lies in the unipotent radical of `a`. -/
theorem mem_unipotentRadical_of_eq_radicalElem (hw : aᴴ * (J * w) = 0) {g : GL n R}
    (hg : (g : Matrix n n R) = radicalElem J (w * aᴴ)) : g ∈ unipotentRadical J a := by
  have hw' := (conjTranspose_mul_mul_mul_eq_zero hJ hw 1).2
  rw [Matrix.mul_one] at hw'
  refine mem_unipotentRadical_iff.2 ⟨?_, ?_, fun v v' hv hv' ↦ ?_⟩
  · rw [mem_unitaryGroupOf_iff, hg]
    exact star_radicalElem_mul_mul_radicalElem hJ ha hw
  · rw [hg]
    simp [radicalElem, ha, hw', Matrix.mul_assoc, sub_mul, add_mul]
  · -- `g v = v - 2 a wᴴ J v` for `v ∈ a^⊥`, and `a` pairs to zero with `a^⊥`.
    have hgv : (g : Matrix n n R) *ᵥ v = v + a *ᵥ (-(2 • (wᴴ * J)) *ᵥ v) := by
      have hv₀ : aᴴ *ᵥ (J *ᵥ v) = 0 := by rw [mulVec_mulVec, hv]
      rw [hg, radicalElem_def]
      simp only [add_mulVec, one_mulVec, ← mulVec_mulVec, sub_mulVec, conjTranspose_mul,
        conjTranspose_conjTranspose, hv₀, mulVec_zero, sub_zero, zero_sub]
      simp [two_mul, add_mulVec, mulVec_add, ← mulVec_mulVec, neg_mulVec, mulVec_neg]
      module
    have h_orth (t : n → R) : star v' ⬝ᵥ J *ᵥ (a *ᵥ t) = 0 := by
      rw [mulVec_mulVec, dotProduct_mulVec, ← conjTranspose_conjTranspose (J * a), ← star_mulVec,
        conjTranspose_mul, hJ, hv', star_zero, zero_dotProduct]
    rw [hgv, mulVec_add, dotProduct_add, h_orth, add_zero]

end IsotropicRadical

/-- **The orthogonal condition in matrix form.** An element `g` of `unipotentRadical J a`
satisfies `Wᴴ J g V = Wᴴ J V` for all matrices `V`, `W` whose columns lie in
`a^⊥ = {v | aᴴ J v = 0}`. -/
theorem conjTranspose_mul_mul_mul_eq_of_mem_unipotentRadical {l : Type*}
    {g : GL n R} (hg : g ∈ unipotentRadical J a) {V W : Matrix n l R} (hV : aᴴ * (J * V) = 0)
    (hW : aᴴ * (J * W) = 0) : Wᴴ * (J * ((g : Matrix n n R) * V)) = Wᴴ * (J * V) := by
  have hcol {Z : Matrix n l R} (hZ : aᴴ * (J * Z) = 0) (j : l) : (aᴴ * J) *ᵥ Z.col j = 0 := by
    rw [← mulVec_mulVec, ← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, hZ]
    rfl
  ext i j
  exact (mem_unipotentRadical_iff.1 hg).2.2 _ _ (hcol hV j) (hcol hW i)

/-- **The parametrisation of the radical.** Let `J` be hermitian and invertible,
`aᴴ J a = aᴴ J y = 0` and `y e + 2 b aᴴ J = 1`, so that the columns of `y` span `a^⊥`. Every
element `u` of `unipotentRadical J a` is `radicalElem J (y c aᴴ)` with
`c = e (u - 1 - a bᴴ J u) b`. -/
theorem eq_radicalElem_of_mem_unipotentRadical {u : GL n R} (hu : u ∈ unipotentRadical J a)
    (hJ : Jᴴ = J) (hJ_unit : IsUnit J) (ha : aᴴ * (J * a) = 0) (hy : aᴴ * (J * y) = 0)
    (h_split : y * e + 2 * b * aᴴ * J = 1) :
    (u : Matrix n n R) = radicalElem J (y * (e * (u - 1 - a * bᴴ * J * u) * b) * aᴴ) := by
  obtain ⟨hu_unitary, hu_fixes, -⟩ := mem_unipotentRadical_iff.1 hu
  -- The relations in the form of rewriting rules for products associated to the right.
  have ye_mul (z : Matrix n n R) : y * (e * z) = z - 2 * (b * (aᴴ * (J * z))) := by
    simpa [sub_mul, Matrix.mul_assoc] using congrArg (· * z) (eq_sub_of_add_eq h_split)
  have ye_adj_mul (z : Matrix n n R) : eᴴ * (yᴴ * z) = z - 2 * (J * (a * (bᴴ * z))) := by
    simpa [hJ, two_mul, add_mul, sub_mul, Matrix.mul_assoc]
      using congrArg (·ᴴ * z) (eq_sub_of_add_eq h_split)
  have preserves_mul (z : Matrix n n R) : (u : Matrix n n R)ᴴ * (J * (u * z)) = J * z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroupOf_iff.1 hu_unitary]
  -- `u` preserves `J` and fixes `a`, hence so does its adjoint for `J`.
  have adj_fixes (z : Matrix n n R) : (u : Matrix n n R)ᴴ * (J * (a * z)) = J * (a * z) := by
    simpa only [← Matrix.mul_assoc (u : Matrix n n R), hu_fixes] using preserves_mul (a * z)
  have fixes_adj (z : Matrix n n R) : aᴴ * (J * (u * z)) = aᴴ * (J * z) := by
    conv_lhs => rw [← hu_fixes, conjTranspose_mul, Matrix.mul_assoc, preserves_mul]
  -- The candidate has the parameter `y c aᴴ`. Both `y (e - 2 c aᴴ J)` and `y` are orthogonal to
  -- `a`, and `u - 1` pairs them to zero. By the rules for `y e`, `J u J - J x J` is this pairing
  -- times `e J`.
  set c : Matrix n n R := e * (u - 1 - a * bᴴ * J * u) * b with hc
  have h_sandwich : J * (u : Matrix n n R) * J - J * radicalElem J (y * c * aᴴ) * J =
      (e - 2 * c * aᴴ * J)ᴴ * (yᴴ * (J * ((u - 1 : Matrix n n R) * y))) * e * J := by
    simp [radicalElem, hc, (conjTranspose_mul_mul_mul_eq_zero hJ ha ·), ye_mul, ye_adj_mul,
      preserves_mul, adj_fixes, fixes_adj, hJ, Matrix.mul_assoc, mul_sub, sub_mul, two_mul,
      add_mul, mul_add]
    abel
  have h_trivial : yᴴ * (J * ((u - 1 : Matrix n n R) * y)) = 0 := by
    rw [sub_mul, Matrix.one_mul, mul_sub, mul_sub,
      conjTranspose_mul_mul_mul_eq_of_mem_unipotentRadical hu hy hy, sub_self]
  rw [h_trivial, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, sub_eq_zero] at h_sandwich
  exact hJ_unit.mul_left_cancel (hJ_unit.mul_right_cancel h_sandwich)

/-- **Reduction in the radical of an isotropic matrix.** Let `J` be hermitian and invertible,
`aᴴ J a = aᴴ J y = 0` and `y e + 2 b s aᴴ J = 1`, so that the columns of `y` span `a^⊥`, and let
`u` lie in `unipotentRadical J a`. There is `c` such that for every `p` there is `d` such that for
every `q` the element `x` with matrix `radicalElem J ((a q - y p) s aᴴ)` lies in the radical and
`x u = radicalElem J ((y (c - p) - a (d - q)) s aᴴ)`. Think of `p` and `q` as approximations of
`c` and `d`, and of `s` as a scaling. -/
theorem exists_radicalElem_mul_eq {u : GL n R} (hu : u ∈ unipotentRadical J a) (hJ : Jᴴ = J)
    (hJ_unit : IsUnit J) {s : Matrix n n R} (ha : aᴴ * (J * a) = 0) (hy : aᴴ * (J * y) = 0)
    (h_split : y * e + 2 * b * s * aᴴ * J = 1) :
    ∃ c : Matrix n n R, ∀ p : Matrix n n R, ∃ d : Matrix n n R, ∀ q : Matrix n n R,
      ∃ x ∈ unipotentRadical J a, (x : Matrix n n R) = radicalElem J ((a * q - y * p) * s * aᴴ) ∧
        (x : Matrix n n R) * u = radicalElem J ((y * (c - p) - a * (d - q)) * s * aᴴ) := by
  -- `u` is `radicalElem J (z aᴴ)` with `z = y c s`, and `x` is `radicalElem J (w aᴴ)`. The
  -- product has the parameter `w + z - a wᴴ J z`, and `d` is chosen so that `wᴴ J z = d s`.
  set c : Matrix n n R := e * (u - 1 - a * (b * s)ᴴ * J * u) * b with hc
  refine ⟨c, fun p ↦ ⟨-(y * p * s)ᴴ * J * y * c, fun q ↦ ?_⟩⟩
  set d : Matrix n n R := -(y * p * s)ᴴ * J * y * c with hd_def
  set w : Matrix n n R := (a * q - y * p) * s with hw_def
  have hu_eq : (u : Matrix n n R) = radicalElem J (y * c * s * aᴴ) := by
    simpa only [hc, Matrix.mul_assoc] using eq_radicalElem_of_mem_unipotentRadical hu hJ hJ_unit
      ha hy (b := b * s) (by simpa only [Matrix.mul_assoc] using h_split)
  have hw : aᴴ * (J * w) = 0 := by
    simp [hw_def, ← Matrix.mul_assoc, ha, hy, sub_mul, mul_sub]
  have hz : aᴴ * (J * (y * c * s)) = 0 := by
    simp [conjTranspose_mul_mul_mul_eq_zero hJ hy, Matrix.mul_assoc]
  have hd : wᴴ * J * (y * c * s) = d * s := by
    simp [hw_def, hd_def, conjTranspose_mul_mul_mul_eq_zero hJ hy, sub_mul, Matrix.mul_assoc]
  have h_param : w + y * c * s - a * (d * s) = (y * (c - p) - a * (d - q)) * s := by
    simp only [hw_def]
    noncomm_ring
  let x : GL n R := (unitaryGroupOf.ofMatrix hJ_unit (radicalElem J (w * aᴴ))
    (star_radicalElem_mul_mul_radicalElem hJ ha hw) : GL n R)
  have hx : (x : Matrix n n R) = radicalElem J (w * aᴴ) := unitaryGroupOf.val_ofMatrix _ _ _
  refine ⟨x, mem_unipotentRadical_of_eq_radicalElem hJ ha hw hx, hx, ?_⟩
  rw [hx, hu_eq, radicalElem_mul_radicalElem hJ ha hw hz, hd, h_param]

/-- **Reduction in the radical, in a frame.** Let `J` be hermitian, `D` hermitian and invertible,
and `x` invertible with `(x⁻¹)ᴴ D = J x`. Let `Xᴴ J X = Xᴴ J Y = 0` and `Y e + 2 b s Xᴴ J = 1`,
and let `u` lie in the unipotent radical of `a = x⁻¹ X` for `D`, with `y = x⁻¹ Y`. There is `c`
such that for every `p` there is `d` such that for every `q` the conjugate by `x` of
`radicalElem J ((X q - Y p) s Xᴴ)` lies in the radical, and its product with `u` is
`radicalElem D ((y (c - p) - a (d - q)) s aᴴ)`. -/
theorem exists_inv_mul_radicalElem_mul_mul_eq {D X Y : Matrix n n R} {x : GL n R}
    (hx : star (↑x⁻¹ : Matrix n n R) * D = J * x) (hD : Dᴴ = D) (hD_unit : IsUnit D)
    {s : Matrix n n R} (hX : Xᴴ * (J * X) = 0) (hXY : Xᴴ * (J * Y) = 0)
    (h_split : Y * e + 2 * b * s * Xᴴ * J = 1) {u : GL n R}
    (hu : u ∈ unipotentRadical D ((↑x⁻¹ : Matrix n n R) * X)) :
    ∃ c : Matrix n n R, ∀ p : Matrix n n R, ∃ d : Matrix n n R, ∀ q : Matrix n n R,
      ∃ g ∈ unipotentRadical D ((↑x⁻¹ : Matrix n n R) * X),
        (g : Matrix n n R) = (↑x⁻¹ : Matrix n n R) * radicalElem J ((X * q - Y * p) * s * Xᴴ) * x ∧
        (g : Matrix n n R) * u = radicalElem D (((↑x⁻¹ : Matrix n n R) * Y * (c - p) -
          (↑x⁻¹ : Matrix n n R) * X * (d - q)) * s * ((↑x⁻¹ : Matrix n n R) * X)ᴴ) := by
  set xi : Matrix n n R := ↑x⁻¹
  have h_inv : xi * (x : Matrix n n R) = 1 := by simp [xi]
  have hx' (Z : Matrix n n R) : xiᴴ * (D * Z) = J * ((x : Matrix n n R) * Z) := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, hx, Matrix.mul_assoc]
  have hx'' : xiᴴ * D = J * x := by rw [← star_eq_conjTranspose, hx]
  have hJ (Z : Matrix n n R) : J * ((x : Matrix n n R) * (xi * Z)) = J * Z := by
    rw [← Matrix.mul_assoc (x : Matrix n n R), ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  have h_gram (P Q : Matrix n n R) : (xi * P)ᴴ * (D * (xi * Q)) = Pᴴ * (J * Q) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, hx', hJ]
  have h_split' : xi * Y * (e * x) + 2 * (xi * b) * s * (xi * X)ᴴ * D = 1 := by
    have h := congrArg (fun Z ↦ xi * Z * (x : Matrix n n R)) h_split
    simp only [Matrix.mul_one, h_inv] at h
    rw [← h]
    simp only [two_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, conjTranspose_mul, hx'']
  have ha : (xi * X)ᴴ * (D * (xi * X)) = 0 := by rw [h_gram, hX]
  have hy : (xi * X)ᴴ * (D * (xi * Y)) = 0 := by rw [h_gram, hXY]
  obtain ⟨c, hc⟩ := exists_radicalElem_mul_eq (y := xi * Y) (e := e * x) (b := xi * b) hu hD
    hD_unit ha hy h_split'
  refine ⟨c, fun p ↦ ?_⟩
  obtain ⟨d, hd⟩ := hc p
  refine ⟨d, fun q ↦ ?_⟩
  obtain ⟨g, hg, hg_eq, hg_mul⟩ := hd q
  refine ⟨g, hg, ?_, by simpa only [Matrix.mul_assoc] using hg_mul⟩
  rw [hg_eq, inv_mul_radicalElem_mul hx]
  congr 1
  simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.sub_mul]
  rfl

/-- **Reduction in the radical, in a frame, for matrices over a smaller ring.** The version of
`Matrix.exists_inv_mul_radicalElem_mul_mul_eq` for data `J`, `X`, `Y`, `e`, `b`, `s` over `K`,
read in `R` through a ring homomorphism `f` commuting with the involutions, and approximations
`p`, `q` over `K`. -/
theorem exists_inv_mul_radicalElem_map_mul_mul_eq {K : Type*} [CommRing K] [StarRing K]
    (f : K →+* R) (hf : Function.Semiconj f star star) {J X Y e b s : Matrix n n K}
    {D : Matrix n n R} {x : GL n R} (hx : star (↑x⁻¹ : Matrix n n R) * D = J.map f * x)
    (hD : Dᴴ = D) (hD_unit : IsUnit D) (hX : Xᴴ * (J * X) = 0) (hXY : Xᴴ * (J * Y) = 0)
    (h_split : Y * e + 2 * b * s * Xᴴ * J = 1) {u : GL n R}
    (hu : u ∈ unipotentRadical D ((↑x⁻¹ : Matrix n n R) * X.map f)) :
    ∃ c : Matrix n n R, ∀ p : Matrix n n K, ∃ d : Matrix n n R, ∀ q : Matrix n n K,
      ∃ g ∈ unipotentRadical D ((↑x⁻¹ : Matrix n n R) * X.map f),
        (g : Matrix n n R) =
          (↑x⁻¹ : Matrix n n R) * (radicalElem J ((X * q - Y * p) * s * Xᴴ)).map f * x ∧
        (g : Matrix n n R) * u = radicalElem D (((↑x⁻¹ : Matrix n n R) * Y.map f * (c - p.map f) -
          (↑x⁻¹ : Matrix n n R) * X.map f * (d - q.map f)) * s.map f *
            ((↑x⁻¹ : Matrix n n R) * X.map f)ᴴ) := by
  have hmap (A B : Matrix n n K) : (Aᴴ * B).map f = (A.map f)ᴴ * B.map f := by
    rw [Matrix.map_mul, conjTranspose_map f hf]
  have hX' : (X.map f)ᴴ * (J.map f * X.map f) = 0 := by
    rw [← Matrix.map_mul, ← hmap, hX, Matrix.map_zero _ (map_zero f)]
  have hXY' : (X.map f)ᴴ * (J.map f * Y.map f) = 0 := by
    rw [← Matrix.map_mul, ← hmap, hXY, Matrix.map_zero _ (map_zero f)]
  have h_split' : Y.map f * e.map f + 2 * b.map f * s.map f * (X.map f)ᴴ * J.map f = 1 := by
    have h := congrArg (Matrix.map · f) h_split
    simp only [two_mul, Matrix.add_mul, Matrix.map_add _ (map_add f), Matrix.map_mul,
      conjTranspose_map f hf, Matrix.map_one _ (map_zero f) (map_one f)] at h
    simpa only [two_mul, Matrix.add_mul] using h
  obtain ⟨c, hc⟩ := exists_inv_mul_radicalElem_mul_mul_eq hx hD hD_unit hX' hXY' h_split' hu
  refine ⟨c, fun p ↦ ?_⟩
  obtain ⟨d, hd⟩ := hc (p.map f)
  refine ⟨d, fun q ↦ ?_⟩
  obtain ⟨g, hg, hg_eq, hg_mul⟩ := hd (q.map f)
  refine ⟨g, hg, ?_, hg_mul⟩
  rw [hg_eq, radicalElem_map f hf]
  simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub f), conjTranspose_map f hf]

end Matrix

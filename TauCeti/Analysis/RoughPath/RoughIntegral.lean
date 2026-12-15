/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.HolderRoughPath
public import TauCeti.Analysis.RoughPath.Sewing.Basic

/-!
# Controlled paths and the rough integral

A path `Y : ℝ → W` is *controlled* by a path `X : ℝ → ℝ^d` on `[0, T]`, with *Gubinelli
derivative* `Y' : ℝ → ℝ^d →L[ℝ] W`, when `Y'` is `α`-Hölder and `Y` looks like `Y'` applied to the
increments of `X` up to a remainder of order `2α`:
`‖Y t - Y s - Y' s (X t - X s)‖ ≤ C |t - s| ^ (2α)`. Controlled paths are the integrands of rough
integration.

For an `α`-Hölder rough path `(X, XX)` with `α > 1/3`, an operator-valued integrand
`Y : ℝ → ℝ^d →L[ℝ] W` controlled by `X` with derivative `Y'`, the *rough integral* `∫_s^t Y dX` is
the sewing of the compensated increments `Y u (X v - X u) + Y' u (XX u v)`, where the bilinear map
`Y' u` acts on the second-level tensor `XX u v` by the contraction `RoughPath.contract2`. By Chen's
relation the defect of these increments is a remainder of `Y` times an increment of `X` plus an
increment of `Y'` times the second level, of order `3α > 1`, so the sewing lemma applies. The
integral is additive, lies within `O((t - s) ^ (3α))` of the compensated increment, and is again
controlled by `X`, with Gubinelli derivative `Y`.

## Main declarations

* `TauCeti.RoughPath.contract2 B A`: the contraction `∑ᵢⱼ A (i, j) • B eᵢ eⱼ` of a bilinear map
  with a second-level tensor; `TauCeti.RoughPath.contract2_outer`: `contract2 B (x ⊗ y) = B x y`;
  `TauCeti.RoughPath.norm_contract2_le`: `‖contract2 B A‖ ≤ d ^ 2 ‖B‖ ‖A‖`.
* `TauCeti.IsControlled α T X Y Y'`: `(Y, Y')` is controlled by `X` on `[0, T]`.
* `TauCeti.IsControlled.of_remainder_le`: the remainder bound needs checking only for `s ≤ t`.
* `TauCeti.IsControlled.exists_norm_sub_le`: a path controlled by an `α`-Hölder path is
  `α`-Hölder.
* `TauCeti.roughIntegral X XX Y Y'`: the rough integral.
* `TauCeti.roughIncrement_defect_eq` and `TauCeti.norm_roughIncrement_defect_le`: the defect of the
  compensated increments, and its bound by `(Kx Kr + d ^ 2 Kxx Kd) (t - s) ^ (3α)`.
* `TauCeti.roughIntegral_spec`: **Gubinelli's theorem**: additivity, the local bound
  `‖∫_s^t Y dX - Y s (X t - X s) - Y' s (XX s t)‖ ≤ C (Kx Kr + Kxx Kd) (t - s) ^ (3α)` with `C`
  depending only on `α` and `d`, and controlledness of `t ↦ ∫_0^t Y dX`.
* `TauCeti.IsControlled.roughIntegral`: the rough integral of a controlled integrand is controlled.

## References

* M. Gubinelli, *Controlling rough paths*, J. Funct. Anal. 216 (2004), 86–140.
* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Definition 4.6,
  p. 70 (controlled paths), Theorem 4.10 and (4.22), p. 71 (the rough integral).
-/

public section

noncomputable section

open Set Finset

namespace TauCeti

namespace RoughPath

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The contraction `∑ᵢⱼ A (i, j) • B eᵢ eⱼ` of a bilinear map `B` on `ℝ^d` with a second-level
tensor `A`. It is linear in `B` and in `A`, and `contract2 B (outer x y) = B x y`. -/
def contract2 (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) : W :=
  ∑ i, ∑ j, A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem contract2_def (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B A =
      ∑ i, ∑ j, A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  (rfl)

@[simp]
theorem contract2_outer (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (x y : Vec d) :
    contract2 B (outer x y) = B x y := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x,
    ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y]
  simp only [contract2_def, outer_apply, mul_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, map_sum, map_smul, sum_apply, smul_apply, smul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ smul_comm _ _ _

theorem contract2_add_left (B B' : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (B + B') A = contract2 B A + contract2 B' A := by
  simp [contract2_def, Finset.sum_add_distrib]

theorem contract2_add_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A A' : Ten2 d) :
    contract2 B (A + A') = contract2 B A + contract2 B A' := by
  simp [contract2_def, add_smul, Finset.sum_add_distrib]

theorem contract2_sub_left (B B' : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (B - B') A = contract2 B A - contract2 B' A := by
  simp [contract2_def, smul_sub, Finset.sum_sub_distrib]

theorem contract2_sub_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A A' : Ten2 d) :
    contract2 B (A - A') = contract2 B A - contract2 B A' := by
  simp [contract2_def, sub_smul, Finset.sum_sub_distrib]

@[simp]
theorem contract2_smul_left (c : ℝ) (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (c • B) A = c • contract2 B A := by
  simp [contract2_def, Finset.smul_sum, smul_comm c]

@[simp]
theorem contract2_smul_right (c : ℝ) (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B (c • A) = c • contract2 B A := by
  simp [contract2_def, Finset.smul_sum, mul_smul]

@[simp]
theorem contract2_neg_left (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (-B) A = -contract2 B A := by
  simp [contract2_def]

@[simp]
theorem contract2_neg_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B (-A) = -contract2 B A := by
  simp [contract2_def]

@[simp]
theorem contract2_zero_left (A : Ten2 d) : contract2 (0 : Vec d →L[ℝ] Vec d →L[ℝ] W) A = 0 := by
  simp [contract2_def]

@[simp]
theorem contract2_zero_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) : contract2 B 0 = 0 := by
  simp [contract2_def]

/-- The contraction is bounded: `‖contract2 B A‖ ≤ d ^ 2 ‖B‖ ‖A‖`. -/
theorem norm_contract2_le (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    ‖contract2 B A‖ ≤ d ^ 2 * ‖B‖ * ‖A‖ := by
  have hB : ∀ i j, ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ‖B‖ := by
    intro i j
    simpa using B.le_opNorm₂ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  calc ‖contract2 B A‖ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ * ‖B‖ := by
        rw [contract2_def]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun j _ ↦ ?_))
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le A (i, j)) (hB i j) (norm_nonneg _) (norm_nonneg _)
    _ = d ^ 2 * ‖B‖ * ‖A‖ := by simp; ring

end RoughPath

open RoughPath

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Controlled

/-- `(Y, Y')` is controlled by `X` on `[0, T]`: the Gubinelli derivative `Y'` is `α`-Hölder and
the remainder `Y t - Y s - Y' s (X t - X s)` is bounded by `C |t - s| ^ (2α)`. -/
structure IsControlled (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W) :
    Prop where
  /-- The `α`-Hölder bound of the Gubinelli derivative. -/
  deriv_holder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ C * |t - s| ^ α
  /-- The `2α`-Hölder bound of the remainder. -/
  remainder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    ‖Y t - Y s - Y' s (X t - X s)‖ ≤ C * |t - s| ^ (2 * α)

/-- A path is controlled by itself, with Gubinelli derivative the identity and remainder `0`. -/
theorem isControlled_self (α T : ℝ) (X : ℝ → Vec d) :
    IsControlled α T X X fun _ ↦ ContinuousLinearMap.id ℝ (Vec d) :=
  ⟨⟨0, fun _ _ _ _ ↦ by simp⟩, ⟨0, fun _ _ _ _ ↦ by simp⟩⟩

/-- A nonnegative quantity bounded by `K |r| ^ γ` with `r ≠ 0` forces `0 ≤ K`. -/
private theorem nonneg_of_le_mul_rpow {a K r γ : ℝ} (ha : 0 ≤ a) (h : a ≤ K * |r| ^ γ)
    (hr : r ≠ 0) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left (ha.trans h) (Real.rpow_pos_of_pos (abs_pos.2 hr) γ)

/-- For `s, t ∈ [0, T]` and `α ≥ 0`, `|t - s| ^ (2α) ≤ T ^ α |t - s| ^ α`. -/
private theorem abs_sub_rpow_two_mul_le {α T s t : ℝ} (hα : 0 ≤ α) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : |t - s| ^ (2 * α) ≤ T ^ α * |t - s| ^ α := by
  rw [two_mul, Real.rpow_add_of_nonneg (abs_nonneg _) hα hα]
  gcongr
  rw [abs_sub_le_iff]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- An `α`-Hölder path on `[0, T]`, `α ≥ 0`, is bounded there by `‖f 0‖ + |C| T ^ α`. -/
private theorem norm_le_of_holder {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {α T C : ℝ} (hα : 0 ≤ α) (hf : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ C * |t - s| ^ α)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖f t‖ ≤ ‖f 0‖ + |C| * T ^ α := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hT : |t - 0| ^ α ≤ T ^ α := by
    rw [sub_zero, abs_of_nonneg ht.1]
    exact Real.rpow_le_rpow ht.1 ht.2 hα
  calc ‖f t‖ ≤ ‖f 0‖ + ‖f t - f 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖f 0‖ + |C| * T ^ α := by
      gcongr
      exact (hf 0 h0 t ht).trans (mul_le_mul (le_abs_self C) hT (by positivity) (abs_nonneg C))

/-- If `X` and `Y'` are `α`-Hölder on `[0, T]`, then `(Y, Y')` is controlled by `X` as soon as
the remainder bound `‖Y t - Y s - Y' s (X t - X s)‖ ≤ C (t - s) ^ (2α)` holds for ordered times
`0 ≤ s ≤ t ≤ T`. -/
theorem IsControlled.of_remainder_le {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W}
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    (hY' : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ C * |t - s| ^ α)
    (hR : ∃ C, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ C * (t - s) ^ (2 * α)) :
    IsControlled α T X Y Y' := by
  obtain ⟨Cx, hCx⟩ := hX
  obtain ⟨Cd, hCd⟩ := hY'
  obtain ⟨Cr, hCr⟩ := hR
  refine ⟨⟨Cd, hCd⟩, |Cr| + |Cd| * |Cx|, fun s hs t ht ↦ ?_⟩
  have hC : Cr ≤ |Cr| + |Cd| * |Cx| := le_add_of_le_of_nonneg (le_abs_self Cr) (by positivity)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact (hCr s t hs.1 hst ht.2).trans (by gcongr)
  rcases eq_or_lt_of_le hts with rfl | hts
  · simp only [sub_self, map_zero, norm_zero]
    positivity
  have hr : 0 < s - t := sub_pos.2 hts
  have hrem : Y t - Y s - Y' s (X t - X s) =
      -(Y s - Y t - Y' t (X s - X t)) + (Y' s - Y' t) (X s - X t) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hrem, abs_sub_comm, abs_of_pos hr, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact (hCr t s ht.1 hts.le hs.2).trans (by gcongr; exact le_abs_self Cr)
  · have hd := hCd t ht s hs
    have hx := hCx t ht s hs
    rw [abs_of_pos hr] at hd hx
    calc ‖(Y' s - Y' t) (X s - X t)‖ ≤ ‖Y' s - Y' t‖ * ‖X s - X t‖ := (Y' s - Y' t).le_opNorm _
      _ ≤ (|Cd| * (s - t) ^ α) * (|Cx| * (s - t) ^ α) := by
          gcongr
          · exact hd.trans (by gcongr; exact le_abs_self Cd)
          · exact hx.trans (by gcongr; exact le_abs_self Cx)
      _ = |Cd| * |Cx| * (s - t) ^ (2 * α) := by rw [two_mul, Real.rpow_add hr]; ring

/-- A path controlled by an `α`-Hölder path on `[0, T]`, `α ≥ 0`, is itself `α`-Hölder there. -/
theorem IsControlled.exists_norm_sub_le {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W} (hα : 0 ≤ α) (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α) :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s‖ ≤ C * |t - s| ^ α := by
  obtain ⟨Cx, hCx⟩ := hX
  obtain ⟨Cd, hCd⟩ := hY.deriv_holder
  obtain ⟨Cr, hCr⟩ := hY.remainder
  set M := ‖Y' 0‖ + |Cd| * T ^ α
  refine ⟨M * |Cx| + |Cr| * T ^ α, fun s hs t ht ↦ ?_⟩
  have hM : ‖Y' s‖ ≤ M := norm_le_of_holder hα hCd hs
  have hsplit : Y t - Y s = Y' s (X t - X s) + (Y t - Y s - Y' s (X t - X s)) := by abel
  rw [hsplit, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖Y' s (X t - X s)‖ ≤ ‖Y' s‖ * ‖X t - X s‖ := (Y' s).le_opNorm _
      _ ≤ M * (|Cx| * |t - s| ^ α) :=
          mul_le_mul hM ((hCx s hs t ht).trans (by gcongr; exact le_abs_self Cx))
            (norm_nonneg _) ((norm_nonneg _).trans hM)
      _ = M * |Cx| * |t - s| ^ α := by ring
  · calc ‖Y t - Y s - Y' s (X t - X s)‖ ≤ |Cr| * |t - s| ^ (2 * α) :=
          (hCr s hs t ht).trans (by gcongr; exact le_abs_self Cr)
      _ ≤ |Cr| * (T ^ α * |t - s| ^ α) := by
          gcongr; exact abs_sub_rpow_two_mul_le hα hs ht
      _ = |Cr| * T ^ α * |t - s| ^ α := by ring

end Controlled

section RoughIntegral

variable {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} {Y : ℝ → Vec d →L[ℝ] W}
  {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}

/-- The rough integral `∫_s^t Y dX` of `Y : ℝ → ℝ^d →L[ℝ] W` with Gubinelli derivative `Y'`
against the rough path `(X, XX)`: the sewing of the compensated increments
`(u, v) ↦ Y u (X v - X u) + contract2 (Y' u) (XX u v)`. It is a junk value when the dyadic sums
of the increments diverge. -/
def roughIntegral (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) : W :=
  sewing (fun u v ↦ Y u (X v - X u) + contract2 (Y' u) (XX u v)) s t

theorem roughIntegral_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) :
    roughIntegral X XX Y Y' s t =
      sewing (fun u v ↦ Y u (X v - X u) + contract2 (Y' u) (XX u v)) s t :=
  (rfl)

/-- The Hölder constants of the rough integral's hypotheses are nonnegative as soon as `[0, T]`
contains two distinct times. -/
private theorem holder_constants_nonneg {α T Kx Kxx Kd Kr : ℝ}
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s < t) :
    0 ≤ Kx ∧ 0 ≤ Kxx ∧ 0 ≤ Kd ∧ 0 ≤ Kr := by
  have hts : t - s ≠ 0 := (sub_pos.2 hst).ne'
  exact ⟨nonneg_of_le_mul_rpow (norm_nonneg (X t - X s)) (hX s hs t ht) hts,
    nonneg_of_le_mul_rpow (norm_nonneg (XX s t)) (hXX s hs t ht) hts,
    nonneg_of_le_mul_rpow (norm_nonneg (Y' t - Y' s)) (hY' s hs t ht) hts,
    nonneg_of_le_mul_rpow (norm_nonneg (Y t - Y s - Y' s (X t - X s))) (hR s hs t ht) hts⟩

/-- The defect of the compensated increments over `s, u, t`: when Chen's relation holds at
`(s, u, t)`, it is `-(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t)`,
a product of the remainder of `Y` with an increment of `X` plus a product of an increment of `Y'`
with the second level. -/
theorem roughIncrement_defect_eq {s u t : ℝ}
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    (Y s (X t - X s) + contract2 (Y' s) (XX s t)) -
        (Y s (X u - X s) + contract2 (Y' s) (XX s u)) -
        (Y u (X t - X u) + contract2 (Y' u) (XX u t)) =
      -(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t) := by
  rw [hchen, contract2_add_right, contract2_add_right, contract2_outer, contract2_sub_left]
  simp only [sub_apply, map_sub]
  abel

/-- The defect of the compensated increments over `0 ≤ s ≤ u ≤ t ≤ T` is at most
`(Kx Kr + d ^ 2 Kxx Kd) (t - s) ^ (3α)` when `X`, `XX`, `Y'` and the remainder of `Y` satisfy
Hölder bounds with constants `Kx`, `Kxx`, `Kd`, `Kr` and Chen's relation holds at `(s, u, t)`. -/
theorem norm_roughIncrement_defect_le {α T Kx Kxx Kd Kr : ℝ} (hα : 0 < α)
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T)
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    ‖(Y s (X t - X s) + contract2 (Y' s) (XX s t)) -
        (Y s (X u - X s) + contract2 (Y' s) (XX s u)) -
        (Y u (X t - X u) + contract2 (Y' u) (XX u t))‖ ≤
      (Kx * Kr + d ^ 2 * Kxx * Kd) * (t - s) ^ (3 * α) := by
  rw [roughIncrement_defect_eq hchen]
  rcases eq_or_lt_of_le (hsu.trans hut) with rfl | hst
  · obtain rfl : u = s := le_antisymm hut hsu
    simp [Real.zero_rpow (mul_pos three_pos hα).ne']
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have huI : u ∈ Icc 0 T := ⟨hs.trans hsu, hut.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  obtain ⟨hKx, hKxx, hKd, hKr⟩ := holder_constants_nonneg hX hXX hY' hR hsI htI hst
  -- Each Hölder bound on a subinterval of `[s, t]` is a bound by a power of `t - s`.
  have hmono : ∀ {a b : ℝ}, s ≤ a → a ≤ b → b ≤ t → ∀ γ : ℝ, 0 ≤ γ →
      |b - a| ^ γ ≤ (t - s) ^ γ :=
    fun hsa hab hbt γ hγ ↦ by
      rw [abs_of_nonneg (sub_nonneg.2 hab)]
      exact Real.rpow_le_rpow (sub_nonneg.2 hab) (by linarith) hγ
  have hRsu := (hR s hsI u huI).trans (mul_le_mul_of_nonneg_left
    (hmono le_rfl hsu hut _ (by positivity)) hKr)
  have hXut := (hX u huI t htI).trans (mul_le_mul_of_nonneg_left
    (hmono hsu hut le_rfl _ hα.le) hKx)
  have hY'su := (hY' s hsI u huI).trans (mul_le_mul_of_nonneg_left
    (hmono le_rfl hsu hut _ hα.le) hKd)
  have hXXut := (hXX u huI t htI).trans (mul_le_mul_of_nonneg_left
    (hmono hsu hut le_rfl _ (by positivity)) hKxx)
  calc ‖-(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t)‖
      ≤ ‖Y u - Y s - Y' s (X u - X s)‖ * ‖X t - X u‖ + d ^ 2 * ‖Y' u - Y' s‖ * ‖XX u t‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_contract2_le _ _))
        rw [norm_neg]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Kr * (t - s) ^ (2 * α)) * (Kx * (t - s) ^ α) +
          d ^ 2 * (Kd * (t - s) ^ α) * (Kxx * (t - s) ^ (2 * α)) := by
        gcongr
    _ = (Kx * Kr + d ^ 2 * Kxx * Kd) * (t - s) ^ (3 * α) := by
        rw [show 3 * α = 2 * α + α by ring, Real.rpow_add (sub_pos.2 hst)]
        ring

/-- If the rough integral is additive on `[0, T]` and within `K (t - s) ^ (3α)` of the
compensated increment, then `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli derivative `Y`. -/
private theorem isControlled_roughIntegral_of_norm_sub_le {α T Kx Kxx Kd Kr K : ℝ} (hα : 0 < α)
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    (hadd : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t)
    (hI : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
        K * (t - s) ^ (3 * α)) :
    IsControlled α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y := by
  obtain ⟨CY, hCY⟩ := IsControlled.exists_norm_sub_le hα.le ⟨⟨Kd, hY'⟩, ⟨Kr, hR⟩⟩ ⟨Kx, hX⟩
  set M := ‖Y' 0‖ + |Kd| * T ^ α
  refine IsControlled.of_remainder_le ⟨Kx, hX⟩ ⟨CY, hCY⟩
    ⟨|K| * T ^ α + d ^ 2 * M * |Kxx|, fun s t hs hst ht ↦ ?_⟩
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  rw [hadd 0 s t le_rfl hs hst ht, add_sub_cancel_left, ← sub_add_cancel
    (roughIntegral X XX Y Y' s t - Y s (X t - X s)) (contract2 (Y' s) (XX s t)), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ K * (t - s) ^ (3 * α) := hI s t hs hst ht
      _ ≤ |K| * (T ^ α * (t - s) ^ (2 * α)) := by
          rw [show 3 * α = α + 2 * α by ring, Real.rpow_add' hts (by positivity)]
          gcongr
          · exact le_abs_self K
          · linarith [hsI.1]
      _ = |K| * T ^ α * (t - s) ^ (2 * α) := by ring
  · have hXXst : ‖XX s t‖ ≤ |Kxx| * (t - s) ^ (2 * α) := by
      refine (hXX s hsI t htI).trans ?_
      rw [abs_of_nonneg hts]
      gcongr
      exact le_abs_self Kxx
    have hM : ‖Y' s‖ ≤ M := norm_le_of_holder (f := Y') hα.le hY' hsI
    calc _ ≤ d ^ 2 * ‖Y' s‖ * ‖XX s t‖ := norm_contract2_le _ _
      _ ≤ d ^ 2 * M * (|Kxx| * (t - s) ^ (2 * α)) :=
          mul_le_mul (by gcongr) hXXst (norm_nonneg _)
            (mul_nonneg (by positivity) ((norm_nonneg (Y' s)).trans hM))
      _ = d ^ 2 * M * |Kxx| * (t - s) ^ (2 * α) := by ring

/-- **Gubinelli's theorem**: for `α > 1/3` there is a constant `C`, depending only on `α` and `d`,
such that for every `α`-Hölder rough path `(X, XX)` on `[0, T]` and every integrand `Y` with
Gubinelli derivative `Y'`, where `X`, `XX`, `Y'` and the remainder of `Y` satisfy Hölder bounds
with constants `Kx`, `Kxx`, `Kd`, `Kr`, the rough integral is additive on `[0, T]`,
`‖∫_s^t Y dX - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤ C (Kx Kr + Kxx Kd) (t - s) ^ (3α)`,
and `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli derivative `Y`. -/
theorem roughIntegral_spec [CompleteSpace W] {α : ℝ} (hα : 1 / 3 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T Kx Kxx Kd Kr : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
      {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W},
      IsHolderRoughPath α T X XX →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α)) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α)) →
      (∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
        roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
          C * (Kx * Kr + Kxx * Kd) * (t - s) ^ (3 * α)) ∧
      IsControlled α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y := by
  have hγ : 1 < 3 * α := by linarith
  have hα0 : 0 < α := by linarith
  have hr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine ⟨max 1 ((d : ℝ) ^ 2) / (1 - 2 ^ (1 - 3 * α)), div_pos (lt_max_of_lt_left one_pos) hr, ?_⟩
  intro T Kx Kxx Kd Kr X XX Y Y' hXX hX hXX₂ hY' hR
  have hδ : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      ‖(Y s (X t - X s) + contract2 (Y' s) (XX s t)) -
        (Y s (X u - X s) + contract2 (Y' s) (XX s u)) -
        (Y u (X t - X u) + contract2 (Y' u) (XX u t))‖ ≤
      (Kx * Kr + d ^ 2 * Kxx * Kd) * (t - s) ^ (3 * α) := fun s u t hs hsu hut ht ↦
    norm_roughIncrement_defect_le hα0 hX hXX₂ hY' hR hs hsu hut ht
      (hXX.chen s ⟨hs, (hsu.trans hut).trans ht⟩ u ⟨hs.trans hsu, hut.trans ht⟩ t
        ⟨(hs.trans hsu).trans hut, ht⟩)
  have hadd : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t :=
    fun s u t hs hsu hut ht ↦ (sewing_add_adjacent hγ hδ hs hsu hut ht).symm
  have hbound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
        max 1 ((d : ℝ) ^ 2) / (1 - 2 ^ (1 - 3 * α)) * (Kx * Kr + Kxx * Kd) * (t - s) ^ (3 * α) := by
    intro s t hs hst ht
    have h := norm_sewing_sub_le hγ hδ hs hst ht
    rw [← sub_sub, ← roughIntegral_def] at h
    rcases eq_or_lt_of_le hst with rfl | hst
    · simpa [Real.zero_rpow (mul_pos three_pos hα0).ne'] using h
    have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
    have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
    obtain ⟨hKx, hKxx, hKd, hKr⟩ := holder_constants_nonneg hX hXX₂ hY' hR hsI htI hst
    have hC : Kx * Kr + d ^ 2 * Kxx * Kd ≤ max 1 ((d : ℝ) ^ 2) * (Kx * Kr + Kxx * Kd) := by
      rw [mul_add, mul_assoc _ Kxx]
      exact add_le_add (le_mul_of_one_le_left (mul_nonneg hKx hKr) (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hKxx hKd))
    refine h.trans ?_
    calc _ ≤ max 1 ((d : ℝ) ^ 2) * (Kx * Kr + Kxx * Kd) / (1 - 2 ^ (1 - 3 * α)) *
          (t - s) ^ (3 * α) := by gcongr
      _ = _ := by ring
  exact ⟨hadd, hbound, isControlled_roughIntegral_of_norm_sub_le hα0 hX hXX₂ hY' hR hadd hbound⟩

/-- The rough integral of a controlled integrand against an `α`-Hölder rough path, `α > 1/3`, is
controlled: `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli derivative `Y`. -/
theorem IsControlled.roughIntegral [CompleteSpace W] {α T : ℝ} (hα : 1 / 3 < α)
    (hXX : IsHolderRoughPath α T X XX) (hY : IsControlled α T X Y Y') :
    IsControlled α T X (fun t ↦ TauCeti.roughIntegral X XX Y Y' 0 t) Y := by
  obtain ⟨C, -, h⟩ := roughIntegral_spec (d := d) (W := W) hα
  obtain ⟨Kx, hX⟩ := hXX.holder
  obtain ⟨Kxx, hXX₂⟩ := hXX.holder₂
  obtain ⟨Kd, hY'⟩ := hY.deriv_holder
  obtain ⟨Kr, hR⟩ := hY.remainder
  exact (h hXX hX hXX₂ hY' hR).2.2

end RoughIntegral

end TauCeti

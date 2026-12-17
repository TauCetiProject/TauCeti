/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.HolderRoughPath
public import TauCeti.Analysis.RoughPath.YoungIntegral.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Controlled paths and the rough integral

Let `(X, XX)` be a level-2 `α`-Hölder rough path over `ℝ^d` on `[0, T]`. A path `Y` with values in
a normed space `W` is *controlled* by `X`, with Gubinelli derivative `Y'`, if `Y'` is `α`-Hölder
and the remainder `Y t - Y s - Y' s (X t - X s)` is `O(|t - s| ^ (2α))`. For `α > 1/3`, a
controlled path `(Y, Y')` with values in `ℝ^d →L[ℝ] W` can be integrated against the rough path:
the compensated increments

`Y u (X v - X u) + ∑ᵢⱼ (XX u v)ᵢⱼ Y' u eᵢ eⱼ`

have a defect of order `(v - u) ^ (3α)`, by Chen's relation, so the sewing lemma produces an
additive map, the **rough integral** `∫_s^t Y dX`. It depends on `XX` and on `Y'`, and not only on
the paths `X` and `Y`.

## Main definitions

* `TauCeti.RoughPath.contract2 B A`: the contraction `∑ᵢⱼ Aᵢⱼ B eᵢ eⱼ` of a bilinear map with a
  second-level tensor; `TauCeti.RoughPath.contract2_outer`: it is `B x y` on `x ⊗ y`.
* `TauCeti.IsControlled α T X Y Y'`: `(Y, Y')` is controlled by `X` on `[0, T]`.
* `TauCeti.controlledDist α T X Y Y' Xt Yt Yt'`: the distance of two controlled paths, over
  possibly different drivers, in `ℝ≥0∞`.
* `TauCeti.roughIntegral X XX Y Y' s t`: the rough integral, by sewing.

## Main results

* `TauCeti.IsControlled.exists_norm_sub_le`: a path controlled by an `α`-Hölder path is
  `α`-Hölder.
* `TauCeti.roughIntegral_add_adjacent`, `TauCeti.hasPartitionLimit_roughIntegral`: the rough
  integral is additive, and it is the limit of the compensated Riemann sums along all partitions
  of vanishing mesh.
* `TauCeti.norm_roughIntegral_sub_le`: the local expansion of the rough integral up to
  `O((t - s) ^ (3α))`, with an explicit constant.
* `TauCeti.IsControlled.roughIntegral`: the integral is controlled by `X`, with derivative `Y`.
* `TauCeti.roughIntegral_spec`: **Gubinelli's theorem**, the three statements together, with a
  constant depending only on `α` and `d`.
* `TauCeti.roughIntegral_zero_deriv`: for `Y' = 0` the rough integral is the Young integral.

## References

* M. Gubinelli, *Controlling rough paths*, J. Funct. Anal. 216 (2004), 86–140.
* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Definition 4.6,
  p. 70, Theorem 4.10 and (4.22), p. 71, and the distance before Theorem 4.17, p. 75.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Contraction of a bilinear map with a tensor -/

namespace RoughPath

/-- The contraction `∑ᵢⱼ Aᵢⱼ B eᵢ eⱼ` of a bilinear map `B` with a second-level tensor `A`. -/
def contract2 (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) : W :=
  ∑ i, ∑ j, A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem contract2_def (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B A =
      ∑ i, ∑ j, A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  (rfl)

theorem contract2_add_left (B B' : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (B + B') A = contract2 B A + contract2 B' A := by
  simp [contract2_def, Finset.sum_add_distrib]

theorem contract2_sub_left (B B' : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (B - B') A = contract2 B A - contract2 B' A := by
  simp [contract2_def, smul_sub, Finset.sum_sub_distrib]

@[simp]
theorem contract2_smul_left (c : ℝ) (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (c • B) A = c • contract2 B A := by
  simp [contract2_def, Finset.smul_sum, smul_comm c]

@[simp]
theorem contract2_zero_left (A : Ten2 d) :
    contract2 (0 : Vec d →L[ℝ] Vec d →L[ℝ] W) A = 0 := by
  simp [contract2_def]

theorem contract2_add_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A A' : Ten2 d) :
    contract2 B (A + A') = contract2 B A + contract2 B A' := by
  simp [contract2_def, add_smul, Finset.sum_add_distrib]

@[simp]
theorem contract2_smul_right (c : ℝ) (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B (c • A) = c • contract2 B A := by
  simp [contract2_def, Finset.smul_sum, mul_smul]

@[simp]
theorem contract2_zero_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) : contract2 B 0 = 0 := by
  simp [contract2_def]

/-- On a tensor product of two vectors the contraction is the value of the bilinear map. -/
@[simp]
theorem contract2_outer (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (x y : Vec d) :
    contract2 B (outer x y) = B x y := by
  have key (f : Vec d →L[ℝ] W) (z : Vec d) : f z = ∑ i, z i • f (EuclideanSpace.single i 1) := by
    have hz : ∑ i, z i • EuclideanSpace.single i (1 : ℝ) = z := by
      simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
    conv_lhs => rw [← hz]
    simp only [map_sum, map_smul]
  rw [← B.flip_apply x y, key (B.flip y) x, contract2_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.flip_apply, key (B (EuclideanSpace.single i 1)) y, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [outer_apply, mul_smul]

/-- The contraction is bounded: `‖contract2 B A‖ ≤ d ‖B‖ ‖A‖`. -/
theorem norm_contract2_le (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    ‖contract2 B A‖ ≤ d * ‖B‖ * ‖A‖ := by
  have hsum : ∑ p, |A p| ≤ d * ‖A‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
    simpa [sq_abs, sq (d : ℝ)] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p ↦ |A p|)
  rw [contract2_def, ← Fintype.sum_prod_type'
    (f := fun i j ↦ A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))]
  calc ‖∑ p : Fin d × Fin d, A (p.1, p.2) •
        B (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)‖
      ≤ ∑ p : Fin d × Fin d, |A p| * ‖B‖ := norm_sum_le_of_le _ fun p _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        simpa using B.le_opNorm₂ (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)
    _ ≤ d * ‖B‖ * ‖A‖ := by
        rw [← Finset.sum_mul, mul_right_comm]
        gcongr

end RoughPath

open RoughPath

/-! ### Controlled paths -/

section Controlled

variable {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W} {Y' : ℝ → Vec d →L[ℝ] W}

/-- `(Y, Y')` is **controlled** by `X` on `[0, T]`: `Y'` is `α`-Hölder and the remainder
`Y t - Y s - Y' s (X t - X s)` is bounded by `C |t - s| ^ (2α)`. The derivative `Y'` is not
determined by `Y` in general. -/
structure IsControlled (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W) :
    Prop where
  /-- The `α`-Hölder bound of the Gubinelli derivative. -/
  deriv_holder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ C * |t - s| ^ α
  /-- The `2α`-Hölder bound of the remainder. -/
  remainder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    ‖Y t - Y s - Y' s (X t - X s)‖ ≤ C * |t - s| ^ (2 * α)

/-- Every path is controlled by itself, with the identity as derivative. -/
theorem isControlled_self (α T : ℝ) (X : ℝ → Vec d) :
    IsControlled α T X X fun _ ↦ ContinuousLinearMap.id ℝ (Vec d) :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- On a compact interval a function with a Hölder bound is bounded. -/
private theorem exists_norm_le_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {C : ℝ} (hα : 0 ≤ α) (hf : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ C * |t - s| ^ α) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ‖f s‖ ≤ M := by
  refine ⟨‖f 0‖ + |C| * |T| ^ α, by positivity, fun s hs ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsT : |s - 0| ≤ |T| := by
    rw [sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans (le_abs_self T)
  calc ‖f s‖ ≤ ‖f 0‖ + ‖f s - f 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖f 0‖ + |C| * |s - 0| ^ α := by
        gcongr
        exact (hf 0 h0 s hs).trans (by gcongr; exact le_abs_self C)
    _ ≤ ‖f 0‖ + |C| * |T| ^ α := by gcongr

/-- A higher power of the distance of two times in `[0, T]` is at most a constant times a lower
one. -/
private theorem rpow_add_le {β γ s t : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : |t - s| ^ (β + γ) ≤ |T| ^ β * |t - s| ^ γ := by
  have h : |t - s| ≤ |T| := (by simpa using abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2 :
    |t - s| ≤ T).trans (le_abs_self T)
  rw [Real.rpow_add_of_nonneg (abs_nonneg _) hβ hγ]
  gcongr

/-- A path controlled by an `α`-Hölder path is `α`-Hölder, for `α ≥ 0`. -/
theorem IsControlled.exists_norm_sub_le (hY : IsControlled α T X Y Y') (hα : 0 ≤ α)
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α) :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s‖ ≤ C * |t - s| ^ α := by
  obtain ⟨Kd, hd⟩ := hY.deriv_holder
  obtain ⟨Kr, hr⟩ := hY.remainder
  obtain ⟨Kx, hx⟩ := hX
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_norm_sub_le hα hd
  refine ⟨|Kr| * |T| ^ α + M * Kx, fun s hs t ht ↦ ?_⟩
  calc ‖Y t - Y s‖ = ‖(Y t - Y s - Y' s (X t - X s)) + Y' s (X t - X s)‖ := by
        rw [sub_add_cancel]
    _ ≤ |Kr| * (|T| ^ α * |t - s| ^ α) + M * (Kx * |t - s| ^ α) := by
        refine norm_add_le_of_le ((hr s hs t ht).trans ?_)
          ((Y' s).le_of_opNorm_le_of_le (hM s hs) (hx s hs t ht))
        rw [two_mul]
        gcongr
        · exact le_abs_self Kr
        · exact rpow_add_le hα hα hs ht
    _ = _ := by ring

end Controlled

/-! ### The distance of controlled paths -/

section Dist

/-- The distance `‖Y' - Yt'‖_α + ‖R - Rt‖_{2α}` on `[0, T]` between the controlled paths `(Y, Y')`
over `X` and `(Yt, Yt')` over `Xt`, in `ℝ≥0∞`, where `R` and `Rt` are the remainders with respect
to the respective drivers. Against the zero path over the same driver it is the seminorm of
`(Y, Y')`. -/
def controlledDist (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
    (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W) : ℝ≥0∞ :=
  (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
    ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
        ENNReal.ofReal ((t - s) ^ (2 * α))

variable (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
  (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W)

theorem controlledDist_def :
    controlledDist α T X Y Y' Xt Yt Yt' =
      (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
        ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
            ENNReal.ofReal ((t - s) ^ (2 * α)) :=
  (rfl)

@[simp]
theorem controlledDist_self : controlledDist α T X Y Y' X Y Y' = 0 := by
  have h : ‖(0 : Vec d →L[ℝ] W)‖ₑ = 0 := by
    rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  simp [controlledDist_def, h]

theorem controlledDist_comm :
    controlledDist α T X Y Y' Xt Yt Yt' = controlledDist α T Xt Yt Yt' X Y Y' := by
  simp only [controlledDist_def]
  congr 1 <;> refine iSup_congr fun s ↦ iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_ <;>
    rw [eNorm_sub_rev]

variable {α T X Y Y' Xt Yt Yt'}

/-- The derivative term of `controlledDist` at a pair of times `0 ≤ s < t ≤ T` is at most the
distance. -/
theorem enorm_sub_div_le_controlledDist {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤
      controlledDist α T X Y Y' Xt Yt Yt' :=
  le_add_right (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

/-- The remainder term of `controlledDist` at a pair of times `0 ≤ s < t ≤ T` is at most the
distance. -/
theorem enorm_remainder_sub_div_le_controlledDist {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ T) :
    ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
        ENNReal.ofReal ((t - s) ^ (2 * α)) ≤
      controlledDist α T X Y Y' Xt Yt Yt' :=
  le_add_left (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

/-- `controlledDist α T X Y Y' Xt Yt Yt' ≤ a + b` when every derivative term is at most `a` and
every remainder term is at most `b`. -/
theorem controlledDist_le {a b : ℝ≥0∞}
    (ha : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤ a)
    (hb : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
        ENNReal.ofReal ((t - s) ^ (2 * α)) ≤ b) :
    controlledDist α T X Y Y' Xt Yt Yt' ≤ a + b :=
  add_le_add (iSup₂_le fun s t ↦ iSup_le fun h ↦ ha s t h.1 h.2.1 h.2.2)
    (iSup₂_le fun s t ↦ iSup_le fun h ↦ hb s t h.1 h.2.1 h.2.2)

end Dist

/-! ### The rough integral -/

/-- The **rough integral** `∫_s^t Y dX` of `(Y, Y')` against `(X, XX)`: the sewing of the
compensated increments `(u, v) ↦ Y u (X v - X u) + contract2 (Y' u) (XX u v)`. It is a junk value
when their dyadic sums diverge. -/
def roughIntegral (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) : W :=
  sewing (fun u v ↦ Y u (X v - X u) + contract2 (Y' u) (XX u v)) s t

variable {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} {Y : ℝ → Vec d →L[ℝ] W}
  {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} {Kx Kxx Kd Kr : ℝ}

theorem roughIntegral_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) :
    roughIntegral X XX Y Y' s t =
      sewing (fun u v ↦ Y u (X v - X u) + contract2 (Y' u) (XX u v)) s t :=
  (rfl)

/-- For the Gubinelli derivative `0` the rough integral is the Young integral, whatever the second
level. -/
@[simp]
theorem roughIntegral_zero_deriv (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (s t : ℝ) : roughIntegral X XX Y (fun _ ↦ 0) s t = youngIntegral X Y s t := by
  simp only [roughIntegral_def, youngIntegral_def, contract2_zero_left, add_zero]

/-- The rough integral over an interval of length `0` vanishes if the second level does, as it
does for a rough path, by Chen's relation. -/
theorem roughIntegral_self {s : ℝ} (hs : XX s s = 0) : roughIntegral X XX Y Y' s s = 0 := by
  rw [roughIntegral_def, sewing_def]
  exact (tendsto_const_nhds.congr fun n ↦ by simp [dyadicSum_def, hs]).limUnder_eq

/-- **The defect of the compensated increments.** By Chen's relation, the defect at `s, u, t` is
`-(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t)`. -/
theorem roughGerm_defect_eq {s u t : ℝ}
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    (Y s (X t - X s) + contract2 (Y' s) (XX s t)) -
        (Y s (X u - X s) + contract2 (Y' s) (XX s u)) -
        (Y u (X t - X u) + contract2 (Y' u) (XX u t)) =
      -((Y u - Y s - Y' s (X u - X s)) (X t - X u)) - contract2 (Y' u - Y' s) (XX u t) := by
  have hX : X t - X s = (X u - X s) + (X t - X u) := by abel
  rw [hchen, contract2_add_right, contract2_add_right, contract2_outer, contract2_sub_left, hX]
  simp only [map_add, sub_apply]
  abel

/-- The defect of the compensated increments is at most
`(d + 1) (|Kx| |Kr| + |Kxx| |Kd|) (t - s) ^ (3α)`. -/
private theorem norm_roughGerm_defect_le (hα : 0 ≤ α)
    (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u))
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hr : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    (s u t : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T) :
    ‖(Y s (X t - X s) + contract2 (Y' s) (XX s t)) -
        (Y s (X u - X s) + contract2 (Y' s) (XX s u)) -
        (Y u (X t - X u) + contract2 (Y' u) (XX u t))‖ ≤
      (d + 1) * (|Kx| * |Kr| + |Kxx| * |Kd|) * (t - s) ^ (3 * α) := by
  have hsI : s ∈ Icc 0 T := ⟨hs, (hsu.trans hut).trans ht⟩
  have huI : u ∈ Icc 0 T := ⟨hs.trans hsu, hut.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨(hs.trans hsu).trans hut, ht⟩
  -- Each bound holds with `|K|` and with the length of the whole interval `[s, t]`.
  have key {K β a b : ℝ} (hβ : 0 ≤ β) (h : |b - a| ≤ t - s) :
      K * |b - a| ^ β ≤ |K| * (t - s) ^ β := by
    gcongr
    exact le_abs_self K
  have hus : |u - s| ≤ t - s := by rw [abs_of_nonneg (by linarith)]; linarith
  have htu : |t - u| ≤ t - s := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2α : 0 ≤ 2 * α := by positivity
  have hpow : (t - s) ^ (3 * α) = (t - s) ^ (2 * α) * (t - s) ^ α := by
    rw [← Real.rpow_add_of_nonneg (by linarith) h2α hα]
    ring_nf
  have h₁ := (Y u - Y s - Y' s (X u - X s)).le_of_opNorm_le_of_le
    ((hr s hsI u huI).trans (key h2α hus)) ((hX u huI t htI).trans (key hα htu))
  have h₂ : ‖contract2 (Y' u - Y' s) (XX u t)‖ ≤
      d * (|Kd| * (t - s) ^ α) * (|Kxx| * (t - s) ^ (2 * α)) := by
    refine (norm_contract2_le _ _).trans ?_
    have hts : 0 ≤ t - s := by linarith
    gcongr
    · exact (hd s hsI u huI).trans (key hα hus)
    · exact (hXX u huI t htI).trans (key h2α htu)
  rw [roughGerm_defect_eq (hchen s hsI u huI t htI)]
  refine (norm_sub_le_of_le ((norm_neg _).trans_le h₁) h₂).trans ?_
  rw [hpow]
  have hP : 0 ≤ (t - s) ^ (2 * α) * (t - s) ^ α :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hA : 0 ≤ d * (|Kx| * |Kr|) * ((t - s) ^ (2 * α) * (t - s) ^ α) := by positivity
  have hB : 0 ≤ |Kxx| * |Kd| * ((t - s) ^ (2 * α) * (t - s) ^ α) := by positivity
  linarith

/-- **The local expansion of the rough integral.** If `XX` satisfies Chen's relation and the Hölder
constants on `[0, T]` of `X`, `XX`, `Y'` and the remainder of `(Y, Y')` are `Kx`, `Kxx`, `Kd`, `Kr`,
for an exponent `α > 1/3`, then
`‖∫_s^t Y dX - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤ C (Kx Kr + Kxx Kd) (t - s) ^ (3α)`
with `C = (d + 1) / (1 - 2 ^ (1 - 3α))`. -/
theorem norm_roughIntegral_sub_le [CompleteSpace W] (hα : 1 / 3 < α)
    (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u))
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hr : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
      (d + 1) / (1 - 2 ^ (1 - 3 * α)) * (Kx * Kr + Kxx * Kd) * (t - s) ^ (3 * α) := by
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  rcases hst.eq_or_lt with rfl | hlt
  · have h0 : XX s s = 0 := by simpa using hchen s hsI s hsI s hsI
    simp [roughIntegral_self h0, h0, Real.zero_rpow (by linarith : 3 * α ≠ 0)]
  -- Since `s < t`, all four constants are nonnegative.
  have hK {K β a : ℝ} (ha : 0 ≤ a) (h : a ≤ K * |t - s| ^ β) : |K| = K :=
    abs_of_nonneg <| nonneg_of_mul_nonneg_left (ha.trans h)
      (Real.rpow_pos_of_pos (abs_pos.2 (sub_pos.2 hlt).ne') β)
  have h := norm_sewing_sub_le (by linarith)
    (norm_roughGerm_defect_le (by linarith) hchen hX hXX hd hr) hs hst ht
  rw [hK (norm_nonneg _) (hX s hsI t htI), hK (norm_nonneg _) (hXX s hsI t htI),
    hK (norm_nonneg (Y' t - Y' s)) (hd s hsI t htI),
    hK (norm_nonneg _) (hr s hsI t htI),
    ← roughIntegral_def, ← sub_sub] at h
  exact h.trans_eq (by ring)

/-- **The rough integral is the limit of the compensated Riemann sums**
`∑ᵢ Y uᵢ (X uᵢ₊₁ - X uᵢ) + contract2 (Y' uᵢ) (XX uᵢ uᵢ₊₁)` along partitions of `[s, t] ⊆ [0, T]` of
vanishing mesh, for an `α`-Hölder rough path and a path controlled by it, `α > 1/3`. -/
theorem hasPartitionLimit_roughIntegral [CompleteSpace W] (hα : 1 / 3 < α)
    (hX : IsHolderRoughPath α T X XX) (hY : IsControlled α T X Y Y') {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ T) :
    HasPartitionLimit (fun u v ↦ Y u (X v - X u) + contract2 (Y' u) (XX u v)) s t
      (roughIntegral X XX Y Y' s t) := by
  obtain ⟨Kx, hx⟩ := hX.holder
  obtain ⟨Kxx, hxx⟩ := hX.holder₂
  obtain ⟨Kd, hd⟩ := hY.deriv_holder
  obtain ⟨Kr, hr⟩ := hY.remainder
  rw [roughIntegral_def]
  exact hasPartitionLimit_sewing (by linarith)
    (norm_roughGerm_defect_le (by linarith) hX.chen hx hxx hd hr) hs ht

/-- **Additivity of the rough integral** of a path controlled by an `α`-Hölder rough path,
`α > 1/3`. -/
theorem roughIntegral_add_adjacent [CompleteSpace W] (hα : 1 / 3 < α)
    (hX : IsHolderRoughPath α T X XX) (hY : IsControlled α T X Y Y') {s u t : ℝ} (hs : 0 ≤ s)
    (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T) :
    roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t = roughIntegral X XX Y Y' s t := by
  obtain ⟨Kx, hx⟩ := hX.holder
  obtain ⟨Kxx, hxx⟩ := hX.holder₂
  obtain ⟨Kd, hd⟩ := hY.deriv_holder
  obtain ⟨Kr, hr⟩ := hY.remainder
  simp only [roughIntegral_def]
  exact sewing_add_adjacent (by linarith)
    (norm_roughGerm_defect_le (by linarith) hX.chen hx hxx hd hr) hs hsu hut ht

/-- The first-order expansion of the rough integral, `∫_s^t Y dX = Y s (X t - X s) + O((t-s)^(2α))`
for `s ≤ t`. -/
private theorem exists_norm_roughIntegral_sub_apply_le [CompleteSpace W] (hα : 1 / 3 < α)
    (hX : IsHolderRoughPath α T X XX) (hY : IsControlled α T X Y Y') :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖roughIntegral X XX Y Y' s t - Y s (X t - X s)‖ ≤ C * |t - s| ^ (2 * α) := by
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨Kx, hx⟩ := hX.holder
  obtain ⟨Kxx, hxx⟩ := hX.holder₂
  obtain ⟨Kd, hd⟩ := hY.deriv_holder
  obtain ⟨Kr, hr⟩ := hY.remainder
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_norm_sub_le hα0 hd
  set C := (d + 1) / (1 - 2 ^ (1 - 3 * α)) * (Kx * Kr + Kxx * Kd)
  refine ⟨|C| * |T| ^ α + d * M * |Kxx|, fun s hs t ht hst ↦ ?_⟩
  have h3 : (t - s) ^ (3 * α) = |t - s| ^ (α + 2 * α) := by
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    ring_nf
  have h₁ : ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
      |C| * (|T| ^ α * |t - s| ^ (2 * α)) := by
    refine (norm_roughIntegral_sub_le hα hX.chen hx hxx hd hr hs.1 hst ht.2).trans ?_
    rw [h3]
    gcongr
    · exact le_abs_self C
    · exact rpow_add_le hα0 (by positivity) hs ht
  have h₂ : ‖contract2 (Y' s) (XX s t)‖ ≤ d * M * (|Kxx| * |t - s| ^ (2 * α)) := by
    refine (norm_contract2_le _ _).trans ?_
    gcongr
    · exact hM s hs
    · exact (hxx s hs t ht).trans (by gcongr; exact le_abs_self Kxx)
  rw [← sub_add_cancel (roughIntegral X XX Y Y' s t - Y s (X t - X s)) (contract2 (Y' s) (XX s t))]
  exact (norm_add_le_of_le h₁ h₂).trans_eq (by ring)

/-- **The rough integral is a controlled path.** For a path `(Y, Y')` controlled by an `α`-Hölder
rough path `(X, XX)`, `α > 1/3`, the integral `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli
derivative `Y`. -/
theorem IsControlled.roughIntegral [CompleteSpace W] (hY : IsControlled α T X Y Y')
    (hα : 1 / 3 < α) (hX : IsHolderRoughPath α T X XX) :
    IsControlled α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y := by
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨Ky, hy⟩ := hY.exists_norm_sub_le hα0 hX.holder
  obtain ⟨Kx, hx⟩ := hX.holder
  obtain ⟨C, hC⟩ := exists_norm_roughIntegral_sub_apply_le hα hX hY
  set I : ℝ → W := fun t ↦ TauCeti.roughIntegral X XX Y Y' 0 t
  have hle : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖I t - I s - Y s (X t - X s)‖ ≤ C * |t - s| ^ (2 * α) := by
    intro s hs t ht hst
    have hadd : I t - I s = TauCeti.roughIntegral X XX Y Y' s t :=
      sub_eq_iff_eq_add'.2 (roughIntegral_add_adjacent hα hX hY le_rfl hs.1 hst ht.2).symm
    exact hadd ▸ hC s hs t ht hst
  refine ⟨⟨Ky, hy⟩, C + |Ky| * |Kx|, fun s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · exact (hle s hs t ht hst).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · -- For `t ≤ s`, exchange the two times; this moves the base point of `Y` from `t` to `s`.
    have hswap : I t - I s - Y s (X t - X s) =
        -(I s - I t - Y t (X s - X t)) + (Y t - Y s) (X t - X s) := by
      simp only [sub_apply, map_sub]
      abel
    have h₂ : ‖(Y t - Y s) (X t - X s)‖ ≤ |Ky| * |Kx| * |t - s| ^ (2 * α) := by
      refine ((Y t - Y s).le_of_opNorm_le_of_le ((hy s hs t ht).trans
        (mul_le_mul_of_nonneg_right (le_abs_self Ky) (by positivity))) ((hx s hs t ht).trans
        (mul_le_mul_of_nonneg_right (le_abs_self Kx) (by positivity)))).trans_eq ?_
      rw [two_mul, Real.rpow_add_of_nonneg (abs_nonneg _) hα0 hα0]
      ring
    have h₁ := hle t ht s hs hts
    rw [abs_sub_comm s t] at h₁
    rw [hswap, add_mul]
    exact norm_add_le_of_le ((norm_neg _).trans_le h₁) h₂

/-- **Gubinelli's theorem.** For `α > 1/3` there is a constant `C`, depending only on `α` and `d`,
such that for every `XX` satisfying Chen's relation over `X` on `[0, T]` and every integrand
`(Y, Y')`, if the Hölder constants of `X`, `XX`, `Y'` and the remainder of `(Y, Y')` are `Kx`,
`Kxx`, `Kd`, `Kr`, then the rough integral is additive, its local expansion
`Y s (X t - X s) + contract2 (Y' s) (XX s t)` has an error of at most
`C (Kx Kr + Kxx Kd) (t - s) ^ (3α)`, and `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli
derivative `Y`. -/
theorem roughIntegral_spec [CompleteSpace W] (hα : 1 / 3 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T Kx Kxx Kd Kr : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
      {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W},
      (∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) →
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
  have h2 : (2 : ℝ) ^ (1 - 3 * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨(d + 1) / (1 - 2 ^ (1 - 3 * α)), div_pos (by positivity) (sub_pos.2 h2),
    fun hchen hx hxx hd hr ↦ ?_⟩
  have hX : IsHolderRoughPath α _ _ _ := ⟨hchen, ⟨_, hx⟩, ⟨_, hxx⟩⟩
  have hY : IsControlled α _ _ _ _ := ⟨⟨_, hd⟩, ⟨_, hr⟩⟩
  exact ⟨fun s u t hs hsu hut ht ↦ (roughIntegral_add_adjacent hα hX hY hs hsu hut ht).symm,
    fun s t hs hst ht ↦ norm_roughIntegral_sub_le hα hchen hx hxx hd hr hs hst ht,
    hY.roughIntegral hα hX⟩

end TauCeti

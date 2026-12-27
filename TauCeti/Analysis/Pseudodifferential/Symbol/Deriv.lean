/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Spatial and frequency derivatives of symbols

This file develops differentiation of symbols in `TauCeti.Symbol n V W m` in the position variable
`x` and the frequency variable `ξ`:

* `TauCeti.Symbol.frequencyDeriv`: a frequency derivative `∂_{ξ_j}` lowers the order by one;
* `TauCeti.Symbol.spatialDeriv`: a spatial derivative `∂_{x_j}` preserves the order; spatial and
  frequency derivatives commute with each other (`TauCeti.Symbol.spatialDeriv_comm`,
  `TauCeti.Symbol.frequencyDeriv_comm`, `TauCeti.Symbol.spatialDeriv_frequencyDeriv_comm`) and with
  the order inclusions (`TauCeti.Symbol.frequencyDeriv_inclusion`,
  `TauCeti.Symbol.spatialDeriv_inclusion`), and preserve uniform estimates and compact spatial
  support;
* `TauCeti.Symbol.frequencyLaplacian`: the frequency Laplacian `Δ_ξ = ∑ⱼ ∂²_{ξ_j}` lowers the
  order by two, and `TauCeti.Symbol.frequencyLaplacianPow` iterates it, preserving local vanishing
  in the frequency (`Filter.EventuallyEq.coefficient_frequencyLaplacianPow`);
* `TauCeti.Symbol.exists_norm_coefficient_add_sub_le`: increments in frequency satisfy
  `‖a(x, ξ + v) - a(x, ξ)‖ ≤ C ⟨ξ⟩ ^ (m - 1) ⟨v⟩ ^ (|m - 1| + 1)` locally uniformly in `x`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.15).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1.
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' : ℝ}

/-- One more frequency derivative lowers the order of the weight by one. -/
theorem order_sub_one_sub_length (m : ℝ) (β : List (Fin n)) (j : Fin n) :
    m - 1 - (β.length : ℝ) = m - ((β ++ [j]).length : ℝ) := by
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  ring

/-- The frequency derivative `∂_{ξ_j} a` of a symbol of order `m`, a symbol of order `m - 1`. -/
def frequencyDeriv (j : Fin n) : Symbol n V W m →ₗ[ℂ] Symbol n V W (m - 1) where
  toFun a :=
    { coefficient := fun p => coordinateDeriv [j] (fun η => a.coefficient (p.1, η)) p.2
      contDiff_coefficient := a.contDiff_coefficient.coordinateDeriv_snd [j]
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α (β ++ [j])
        refine ⟨C, hC, fun x hx ξ => ?_⟩
        rw [mixedDeriv_coordinateDeriv_snd, order_sub_one_sub_length]
        exact ha x hx ξ }
  map_add' a b := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_add [j]
      (contDiff_infty.1 (a.contDiff_coefficient.comp (contDiff_prodMk_right p.1)) _)
      (contDiff_infty.1 (b.contDiff_coefficient.comp (contDiff_prodMk_right p.1)) _)) p.2
  map_smul' c a := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_const_smul [j] (fun η => a.coefficient (p.1, η)) c) p.2

@[simp]
theorem coefficient_frequencyDeriv (j : Fin n) (a : Symbol n V W m) (x ξ : CoordinateSpace n) :
    (frequencyDeriv j a).coefficient (x, ξ) =
      coordinateDeriv [j] (fun η => a.coefficient (x, η)) ξ := (rfl)

/-- Along the `j`-th coordinate direction, the frequency slice `ξ ↦ a(x, ξ)` of a symbol has line
derivative `∂_{ξ_j} a (x, ξ)`. -/
theorem hasLineDerivAt_coefficient_single (a : Symbol n V W m) (j : Fin n)
    (x ξ : CoordinateSpace n) :
    HasLineDerivAt ℝ (fun η => a.coefficient (x, η)) ((frequencyDeriv j a).coefficient (x, ξ)) ξ
      (EuclideanSpace.single j 1) := by
  rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  exact ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable
    (by simp) ξ).hasFDerivAt.hasLineDerivAt _

/-- The frequency derivative of the slice `ξ ↦ a(x, ξ)` of a symbol in the `j`-th coordinate
direction is the coefficient of its frequency derivative `∂_{ξ_j} a`. -/
theorem fderiv_coefficient_slice_single (a : Symbol n V W m) (j : Fin n) (x ξ : CoordinateSpace n) :
    fderiv ℝ (fun η ↦ a.coefficient (x, η)) ξ (EuclideanSpace.single j 1) =
      (frequencyDeriv j a).coefficient (x, ξ) := by
  rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]

/-- The mixed derivatives of `∂_{ξ_j} a` are those of `a` with one more frequency derivative. -/
@[simp]
theorem mixedDeriv_frequencyDeriv (j : Fin n) (a : Symbol n V W m) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (frequencyDeriv j a).coefficient x ξ =
      mixedDeriv α (β ++ [j]) a.coefficient x ξ := by
  have h : (frequencyDeriv j a).coefficient =
      fun p => coordinateDeriv [j] (fun η => a.coefficient (p.1, η)) p.2 :=
    funext fun p => coefficient_frequencyDeriv j a p.1 p.2
  rw [h, mixedDeriv_coordinateDeriv_snd]

/-- The spatial derivative `∂_{x_j} a` of a symbol of order `m`, again a symbol of order `m`. -/
def spatialDeriv (j : Fin n) : Symbol n V W m →ₗ[ℂ] Symbol n V W m where
  toFun a :=
    { coefficient := fun p => coordinateDeriv [j] (fun y => a.coefficient (y, p.2)) p.1
      contDiff_coefficient := a.contDiff_coefficient.coordinateDeriv_fst [j]
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK (α ++ [j]) β
        exact ⟨C, hC, fun x hx ξ => by
          rw [mixedDeriv_coordinateDeriv_fst a.contDiff_coefficient]
          exact ha x hx ξ⟩ }
  map_add' a b := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_add [j]
      (contDiff_infty.1 (a.contDiff_coefficient.comp (contDiff_prodMk_left p.2)) _)
      (contDiff_infty.1 (b.contDiff_coefficient.comp (contDiff_prodMk_left p.2)) _)) p.1
  map_smul' c a := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_const_smul [j] (fun y => a.coefficient (y, p.2)) c) p.1

@[simp]
theorem coefficient_spatialDeriv (j : Fin n) (a : Symbol n V W m) (x ξ : CoordinateSpace n) :
    (spatialDeriv j a).coefficient (x, ξ) =
      coordinateDeriv [j] (fun y => a.coefficient (y, ξ)) x := (rfl)

/-- The mixed derivatives of `∂_{x_j} a` are those of `a` with one more position derivative. -/
@[simp]
theorem mixedDeriv_spatialDeriv (j : Fin n) (a : Symbol n V W m) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (spatialDeriv j a).coefficient x ξ =
      mixedDeriv (α ++ [j]) β a.coefficient x ξ := by
  have h : (spatialDeriv j a).coefficient =
      fun p => coordinateDeriv [j] (fun y => a.coefficient (y, p.2)) p.1 :=
    funext fun p => coefficient_spatialDeriv j a p.1 p.2
  rw [h, mixedDeriv_coordinateDeriv_fst a.contDiff_coefficient]

/-- Two frequency derivatives of a symbol commute. -/
theorem frequencyDeriv_comm (j l : Fin n) (a : Symbol n V W m) :
    frequencyDeriv j (frequencyDeriv l a) = frequencyDeriv l (frequencyDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp only [coefficient_frequencyDeriv]
  rw [← coordinateDeriv_append, ← coordinateDeriv_append]
  exact coordinateDeriv_pair_comm
    ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).of_le (by simp)) j l ξ

/-- Two spatial derivatives of a symbol commute. -/
theorem spatialDeriv_comm (j l : Fin n) (a : Symbol n V W m) :
    spatialDeriv j (spatialDeriv l a) = spatialDeriv l (spatialDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp only [coefficient_spatialDeriv]
  rw [← coordinateDeriv_append, ← coordinateDeriv_append]
  exact coordinateDeriv_pair_comm ((a.contDiff_coefficient_slice ξ).of_le (by simp)) j l x

/-- A spatial and a frequency derivative of a symbol commute. -/
theorem spatialDeriv_frequencyDeriv_comm (j l : Fin n) (a : Symbol n V W m) :
    spatialDeriv j (frequencyDeriv l a) = frequencyDeriv l (spatialDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  exact (coordinateDeriv_coordinateDeriv_comm a.contDiff_coefficient [j] [l] x ξ).symm

/-- The position derivative of a symbol in the `j`-th coordinate direction is the coefficient of
its spatial derivative `∂_{x_j} a`. -/
theorem fderiv_coefficient_single (a : Symbol n V W m) (j : Fin n) (x ξ : CoordinateSpace n) :
    fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x (EuclideanSpace.single j 1) =
      (spatialDeriv j a).coefficient (x, ξ) := by
  rw [coefficient_spatialDeriv, coordinateDeriv_cons, coordinateDeriv_nil]

/-- The derivative of a symbol along `(u, v)`, expanded in `∂_{x_k} a` and `∂_{ξ_k} a`. -/
theorem fderiv_coefficient_apply (a : Symbol n V W m) (q : CoordinateSpace n × CoordinateSpace n)
    (u v : CoordinateSpace n) :
    fderiv ℝ a.coefficient q (u, v) =
      ∑ k, u k • (spatialDeriv k a).coefficient q +
        ∑ k, v k • (frequencyDeriv k a).coefficient q :=
  fderiv_apply_eq_sum_coordinateDeriv (a.contDiff_coefficient.differentiable (by simp) q) (u, v)

/-- The position derivative of a symbol of order `m` is bounded by `C ⟨ξ⟩ ^ m` locally uniformly in
the position. -/
theorem exists_bound_fderiv_coefficient (a : Symbol n V W m) (K : Set (CoordinateSpace n))
    (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ ξ,
      ‖fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  choose C hC0 hC using fun j ↦ (spatialDeriv j a).exists_bound_coefficient K hK
  obtain ⟨D, -, hD⟩ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.exists_opNorm_le (F := V →L[ℂ] W)
  refine ⟨D * ∑ j, C j, fun x hx ξ ↦ ?_⟩
  rw [mul_assoc]
  refine hD (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hC0 j) (by positivity)) fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, fderiv_coefficient_single]
  refine (hC j x hx ξ).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_univ j)

/-- The symbol estimates of `a` bound the Fréchet derivatives in `ξ` of each position derivative
`∂_x^α a(x, ξ)`: the `i`-th one is at most `G ⟨ξ⟩^(m - i)` for `x` in a compact set. -/
theorem exists_norm_iteratedFDeriv_coordinateDeriv_le (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α : List (Fin n)) (i : ℕ) :
    ∃ G, 0 ≤ G ∧ ∀ x ∈ K, ∀ ξ,
      ‖iteratedFDeriv ℝ i (fun η => coordinateDeriv α (fun y => a.coefficient (y, η)) x) ξ‖ ≤
        G * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2) := by
  choose A hA0 hA using fun β : List (Fin n) => a.exists_bound K hK α β
  refine ⟨∑ w : Fin i → Fin n, A (List.ofFn w), Finset.sum_nonneg fun w _ => hA0 _,
    fun x hx ξ => ?_⟩
  have hg : ContDiff ℝ ∞ fun η => coordinateDeriv α (fun y => a.coefficient (y, η)) x :=
    (a.contDiff_coefficient.coordinateDeriv_fst α).comp (contDiff_prodMk_right x)
  refine (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1 hg _).contDiffAt).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  have h := hA (List.ofFn w) x hx ξ
  rwa [List.length_ofFn, mixedDeriv_eq_coordinateDeriv_snd a.contDiff_coefficient] at h

/-- **Increments of a symbol in the frequency.** For a symbol `a` of order `m`,
`‖a(x, ξ + v) - a(x, ξ)‖ ≤ C ⟨ξ⟩ ^ (m - 1) ⟨v⟩ ^ (|m - 1| + 1)` uniformly for positions in a
compact set: by the mean value theorem and Peetre's inequality, the frequency derivative of `a`,
of order `m - 1`, is at most `C ⟨ξ⟩ ^ (m - 1) ⟨v⟩ ^ |m - 1|` on the segment from `ξ` to
`ξ + v`. -/
theorem exists_norm_coefficient_add_sub_le (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ v, ‖a.coefficient (x, ξ + v) - a.coefficient (x, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) * (1 + ‖v‖ ^ 2) ^ ((|m - 1| + 1) / 2) := by
  obtain ⟨G, hG0, hG⟩ := a.exists_norm_iteratedFDeriv_coordinateDeriv_le hK [] 1
  refine ⟨G * 2 ^ (|m - 1| / 2), by positivity, fun x hx ξ v ↦ ?_⟩
  set B := G * 2 ^ (|m - 1| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) *
    (1 + ‖v‖ ^ 2) ^ (|m - 1| / 2) with hB
  have hf : ContDiff ℝ ∞ fun ζ ↦ a.coefficient (x, ζ) :=
    a.contDiff_coefficient.comp (contDiff_prodMk_right x)
  have hbound : ∀ ζ ∈ segment ℝ ξ (ξ + v),
      ‖fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) ζ‖ ≤ B := by
    intro ζ hζ
    rw [segment_eq_image', add_sub_cancel_left] at hζ
    obtain ⟨t, ht, rfl⟩ := hζ
    have h := hG x hx (ξ + t • v)
    simp only [coordinateDeriv_nil, norm_iteratedFDeriv_one, Nat.cast_one] at h
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2
    calc ‖fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) (ξ + t • v)‖
        ≤ G * (2 ^ (|m - 1| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) *
            (1 + ‖t • v‖ ^ 2) ^ (|m - 1| / 2)) :=
          h.trans (by gcongr; exact one_add_norm_add_sq_rpow_le_mul _ _ _)
      _ ≤ G * (2 ^ (|m - 1| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) *
            (1 + ‖v‖ ^ 2) ^ (|m - 1| / 2)) := by gcongr
      _ = B := by ring
  have hmv := (convex_segment ξ (ξ + v)).norm_image_sub_le_of_norm_fderiv_le
    (fun ζ _ ↦ (hf.differentiable (by simp)).differentiableAt) hbound
    (left_mem_segment ℝ ξ (ξ + v)) (right_mem_segment ℝ ξ (ξ + v))
  rw [add_sub_cancel_left] at hmv
  have hv : ‖v‖ ≤ (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsplit : (1 + ‖v‖ ^ 2) ^ ((|m - 1| + 1) / 2) =
      (1 + ‖v‖ ^ 2) ^ (|m - 1| / 2) * (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) :=
    one_add_norm_sq_rpow_add v _ _
  calc ‖a.coefficient (x, ξ + v) - a.coefficient (x, ξ)‖ ≤ B * ‖v‖ := hmv
    _ ≤ B * (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
    _ = _ := by rw [hsplit, hB]; ring

/-- Frequency derivatives commute with the order inclusions. -/
@[simp]
theorem frequencyDeriv_inclusion (j : Fin n) (h : m ≤ m') (a : Symbol n V W m) :
    frequencyDeriv j (inclusion h a) = inclusion (by linarith) (frequencyDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp

/-- Spatial derivatives commute with the order inclusions. -/
@[simp]
theorem spatialDeriv_inclusion (j : Fin n) (h : m ≤ m') (a : Symbol n V W m) :
    spatialDeriv j (inclusion h a) = inclusion h (spatialDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp

theorem IsUniform.frequencyDeriv {a : Symbol n V W m} (ha : a.IsUniform) (j : Fin n) :
    (frequencyDeriv j a).IsUniform := isUniform_iff.2 fun α β => by
  obtain ⟨C, hC, hCa⟩ := isUniform_iff.1 ha α (β ++ [j])
  refine ⟨C, hC, fun x ξ => ?_⟩
  rw [mixedDeriv_frequencyDeriv, order_sub_one_sub_length]
  exact hCa x ξ

theorem IsUniform.spatialDeriv {a : Symbol n V W m} (ha : a.IsUniform) (j : Fin n) :
    (spatialDeriv j a).IsUniform := isUniform_iff.2 fun α β => by
  obtain ⟨C, hC, hCa⟩ := isUniform_iff.1 ha (α ++ [j]) β
  refine ⟨C, hC, fun x ξ => ?_⟩
  rw [mixedDeriv_spatialDeriv]
  exact hCa x ξ

/-- The frequency derivatives of a family with common bounds have common bounds. -/
theorem HasCommonBounds.frequencyDeriv {ι : Type*} {a : ι → Symbol n V W m}
    (ha : HasCommonBounds a) (j : Fin n) :
    HasCommonBounds fun i ↦ Symbol.frequencyDeriv j (a i) := hasCommonBounds_iff.2 fun α β ↦
  (hasCommonBounds_iff.1 ha α (β ++ [j])).imp fun _ hC i x ξ ↦ by
    rw [mixedDeriv_frequencyDeriv, order_sub_one_sub_length]
    exact hC i x ξ

/-- The position derivatives of a family with common bounds have common bounds. -/
theorem HasCommonBounds.spatialDeriv {ι : Type*} {a : ι → Symbol n V W m}
    (ha : HasCommonBounds a) (j : Fin n) :
    HasCommonBounds fun i ↦ Symbol.spatialDeriv j (a i) := hasCommonBounds_iff.2 fun α β ↦ by
  simpa only [mixedDeriv_spatialDeriv] using hasCommonBounds_iff.1 ha (α ++ [j]) β

/-- The frequency Laplacian `Δ_ξ a = ∑ⱼ ∂²_{ξ_j} a` of a symbol of order `m`, a symbol of order
`m - 2`. -/
def frequencyLaplacian : Symbol n V W m →ₗ[ℂ] Symbol n V W (m - 2) :=
  ∑ j, inclusion (by linarith) ∘ₗ frequencyDeriv j ∘ₗ frequencyDeriv (m := m) j

@[simp]
theorem coefficient_frequencyLaplacian (a : Symbol n V W m) (x ξ : CoordinateSpace n) :
    (frequencyLaplacian a).coefficient (x, ξ) =
      ∑ j, coordinateDeriv [j]
        (fun η => coordinateDeriv [j] (fun ζ => a.coefficient (x, ζ)) η) ξ := by
  simp [frequencyLaplacian]

/-- The frequency Laplacian is the sum of the second frequency derivatives `∂²_{ξ_j} a`. -/
theorem frequencyLaplacian_eq_sum (a : Symbol n V W m) :
    frequencyLaplacian a =
      ∑ j, inclusion (by linarith) (frequencyDeriv j (frequencyDeriv (m := m) j a)) := by
  simp [frequencyLaplacian]

/-- Mixed derivatives of `Δ_ξ a` are sums of those of `a` with two more frequency derivatives. -/
@[simp]
theorem mixedDeriv_frequencyLaplacian (a : Symbol n V W m) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (frequencyLaplacian a).coefficient x ξ =
      ∑ j, mixedDeriv α (β ++ [j, j]) a.coefficient x ξ := by
  simp [frequencyLaplacian_eq_sum, coefficient_sum, coefficient_inclusion,
    mixedDeriv_sum fun _ _ => Symbol.contDiff_coefficient _]

/-- The iterated frequency Laplacian `Δ_ξ^N a` of a symbol of order `m`, a symbol of order
`m - 2N`. -/
def frequencyLaplacianPow : (N : ℕ) → {m : ℝ} → Symbol n V W m →ₗ[ℂ] Symbol n V W (m - 2 * N)
  | 0, _ => inclusion (by simp)
  | N + 1, _ => inclusion (by push_cast; linarith) ∘ₗ frequencyLaplacianPow N ∘ₗ frequencyLaplacian

@[simp]
theorem coefficient_frequencyLaplacianPow_zero (a : Symbol n V W m) :
    (frequencyLaplacianPow 0 a).coefficient = a.coefficient := by simp [frequencyLaplacianPow]

theorem coefficient_frequencyLaplacianPow_succ (N : ℕ) (a : Symbol n V W m) :
    (frequencyLaplacianPow (N + 1) a).coefficient =
      (frequencyLaplacianPow N (frequencyLaplacian a)).coefficient := by
  simp [frequencyLaplacianPow]

theorem coefficient_frequencyLaplacianPow_succ' (N : ℕ) (a : Symbol n V W m) :
    (frequencyLaplacianPow (N + 1) a).coefficient =
      (frequencyLaplacian (frequencyLaplacianPow N a)).coefficient := by
  induction N generalizing m with
  | zero => exact funext fun ⟨x, ξ⟩ => by simp [coefficient_frequencyLaplacianPow_succ]
  | succ N ih =>
    funext ⟨x, ξ⟩
    rw [coefficient_frequencyLaplacianPow_succ, ih, coefficient_frequencyLaplacian,
      coefficient_frequencyLaplacian, coefficient_frequencyLaplacianPow_succ]

/-- The iterated frequency Laplacian commutes with frequency derivatives. The two symbols have
orders `(m - 1) - 2N` and `(m - 2N) - 1`, so the statement compares their coefficients. -/
theorem coefficient_frequencyLaplacianPow_frequencyDeriv (N : ℕ) (j : Fin n) (a : Symbol n V W m) :
    (frequencyLaplacianPow N (frequencyDeriv j a)).coefficient =
      (frequencyDeriv j (frequencyLaplacianPow N a)).coefficient := by
  induction N with
  | zero => exact funext fun ⟨x, ξ⟩ => by simp
  | succ N ih =>
    funext ⟨x, ξ⟩
    have hcomm : (frequencyLaplacian (frequencyDeriv j (frequencyLaplacianPow N a))).coefficient =
        (frequencyDeriv j (frequencyLaplacian (frequencyLaplacianPow N a))).coefficient := by
      simp [frequencyLaplacian_eq_sum, frequencyDeriv_comm j, coefficient_sum]
    rw [coefficient_frequencyLaplacianPow_succ', coefficient_frequencyLaplacian, ih,
      ← coefficient_frequencyLaplacian, hcomm, coefficient_frequencyDeriv,
      coefficient_frequencyDeriv, coefficient_frequencyLaplacianPow_succ']

/-- **Locality of the frequency Laplacian.** If at a position `x` the coefficients of `a` and `b`
agree for frequencies near `ξ`, then so do the coefficients of `Δ_ξ^N a` and `Δ_ξ^N b`. -/
theorem _root_.Filter.EventuallyEq.coefficient_frequencyLaplacianPow {m' : ℝ} {a : Symbol n V W m}
    {b : Symbol n V W m'} {x ξ : CoordinateSpace n}
    (h : (fun η => a.coefficient (x, η)) =ᶠ[nhds ξ] fun η => b.coefficient (x, η)) (N : ℕ) :
    (fun η => (frequencyLaplacianPow N a).coefficient (x, η)) =ᶠ[nhds ξ]
      fun η => (frequencyLaplacianPow N b).coefficient (x, η) := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    filter_upwards [Filter.eventually_all.2 fun j => (ih.coordinateDeriv [j]).coordinateDeriv [j]]
      with η hη
    simp [coefficient_frequencyLaplacianPow_succ', hη]

/-- If `a` vanishes at `x` for all frequencies in an open set `U`, then so does `Δ_ξ^N a`. -/
theorem coefficient_frequencyLaplacianPow_eq_zero_of_isOpen (a : Symbol n V W m)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) (x : CoordinateSpace n)
    (ha : ∀ ξ ∈ U, a.coefficient (x, ξ) = 0) (N : ℕ) {ξ : CoordinateSpace n} (hξ : ξ ∈ U) :
    (frequencyLaplacianPow N a).coefficient (x, ξ) = 0 := by
  simpa using (Filter.EventuallyEq.coefficient_frequencyLaplacianPow (b := (0 : Symbol n V W m))
    (Filter.eventually_of_mem (hU.mem_nhds hξ) fun η hη => by simpa using ha η hη) N).eq_of_nhds

/-- If a symbol vanishes for all frequencies at the position `x`, so does each of its frequency
derivatives. -/
theorem coefficient_frequencyDeriv_eq_zero {a : Symbol n V W m} {x : CoordinateSpace n}
    (ha : ∀ ξ, a.coefficient (x, ξ) = 0) (j : Fin n) (ξ : CoordinateSpace n) :
    (frequencyDeriv j a).coefficient (x, ξ) = 0 := by
  rw [coefficient_frequencyDeriv, show (fun η => a.coefficient (x, η)) = 0 from funext ha,
    coordinateDeriv_zero, Pi.zero_apply]

/-- If a symbol vanishes at all positions outside a closed set `K`, so does each of its position
derivatives. -/
theorem coefficient_spatialDeriv_eq_zero {a : Symbol n V W m} {K : Set (CoordinateSpace n)}
    (hK : IsClosed K) (ha : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) (j : Fin n)
    {x : CoordinateSpace n} (hx : x ∉ K) (ξ : CoordinateSpace n) :
    (spatialDeriv j a).coefficient (x, ξ) = 0 := by
  have h : (fun y => a.coefficient (y, ξ)) =ᶠ[nhds x] 0 :=
    Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy => ha y hy ξ
  rw [coefficient_spatialDeriv, (h.coordinateDeriv [j]).eq_of_nhds, coordinateDeriv_zero,
    Pi.zero_apply]

theorem HasCompactSpatialSupport.frequencyDeriv {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (j : Fin n) :
    (frequencyDeriv j a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ => coefficient_frequencyDeriv_eq_zero (hKa x hx) j ξ⟩

theorem HasCompactSpatialSupport.spatialDeriv {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (j : Fin n) :
    (spatialDeriv j a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ => coefficient_spatialDeriv_eq_zero hK.isClosed hKa j hx ξ⟩

/-- A frequency-only symbol does not depend on the position. -/
@[simp]
theorem spatialDeriv_ofFrequency {b : CoordinateSpace n → V →L[ℂ] W} (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2))
    (j : Fin n) : spatialDeriv j (ofFrequency b hb hbound) = 0 :=
  Symbol.ext <| funext fun ⟨_, _⟩ => by simp [coordinateDeriv_const _ (List.cons_ne_nil j [])]

end Symbol

end TauCeti

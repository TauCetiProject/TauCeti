/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Pointwise composition of symbols

This file defines the pointwise composition `TauCeti.Symbol.comp` of symbols of orders `m'` and `m`,
giving a symbol of order `m' + m` (for matrices, the matrix product).

By the Leibniz rule `ContinuousLinearMap.mixedDeriv_of_bilinear`, `∂_x^α ∂_ξ^β (b ∘ a)` is a sum
of terms `∂_x^{α₁} ∂_ξ^{β₁} b ∘ ∂_x^{α₂} ∂_ξ^{β₂} a`, each of size
`⟨ξ⟩^(m' - |β₁|) ⟨ξ⟩^(m - |β₂|) = ⟨ξ⟩^(m' + m - |β|)`. This estimate holds for every continuous
bilinear map (`ContinuousLinearMap.norm_mixedDeriv_le_of_bilinear`) and specializes to composition
(`TauCeti.Symbol.norm_mixedDeriv_comp_le`).

Composition is bilinear and associative, has the constant identity symbol as two-sided identity
(`TauCeti.Symbol.const_id_comp`, `TauCeti.Symbol.comp_const_id`), preserves uniform estimates
(`TauCeti.Symbol.IsUniform.comp`) and compact spatial support of either factor
(`TauCeti.Symbol.HasCompactSpatialSupport.comp_right`,
`TauCeti.Symbol.HasCompactSpatialSupport.comp_left`), and obeys the Leibniz rule for spatial and
frequency derivatives (`TauCeti.Symbol.spatialDeriv_comp`, `TauCeti.Symbol.frequencyDeriv_comp`).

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

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' m'' : ℝ}

/-- The **Leibniz estimate** for a continuous bilinear map `B`: bounds `C s t ⟨ξ⟩^(μ - |t|)` and
`D s t ⟨ξ⟩^(ν - |t|)` on the mixed derivatives of `f` and `g` at `(x, ξ)` of total length at most
`|α| + |β|` bound the mixed derivative `∂_x^α ∂_ξ^β` of `p ↦ B (f p) (g p)` by `‖B‖` times a
constant times `⟨ξ⟩^(μ + ν - |β|)`. The constant sums `C s₁ t₁ * D s₂ t₂` over all splittings of
`α` into `s₁, s₂` and of `β` into `t₁, t₂`, as in the Leibniz rule
`ContinuousLinearMap.mixedDeriv_of_bilinear`. -/
theorem _root_.ContinuousLinearMap.norm_mixedDeriv_le_of_bilinear {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H)
    {f : CoordinateSpace n × CoordinateSpace n → F} {g : CoordinateSpace n × CoordinateSpace n → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x ξ : CoordinateSpace n} {μ ν : ℝ}
    {C D : List (Fin n) → List (Fin n) → ℝ} (α β : List (Fin n))
    (hC : ∀ s t, s.length + t.length ≤ α.length + β.length →
      ‖mixedDeriv s t f x ξ‖ ≤ C s t * (1 + ‖ξ‖ ^ 2) ^ ((μ - t.length) / 2))
    (hD : ∀ s t, s.length + t.length ≤ α.length + β.length →
      ‖mixedDeriv s t g x ξ‖ ≤ D s t * (1 + ‖ξ‖ ^ 2) ^ ((ν - t.length) / 2)) :
    ‖mixedDeriv α β (fun p => B (f p) (g p)) x ξ‖ ≤
      ‖B‖ * (β.sublists'.revzip.map fun t =>
        (α.sublists'.revzip.map fun s => C s.1 t.1 * D s.2 t.2).sum).sum *
        (1 + ‖ξ‖ ^ 2) ^ ((μ + ν - β.length) / 2) := by
  have hlen : ∀ {l : List (Fin n)}, ∀ q ∈ l.sublists'.revzip,
      q.1.length + q.2.length = l.length := fun q hq => by
    rw [← List.length_append, (List.revzip_sublists' _ _ _ hq).length_eq]
  rw [B.mixedDeriv_of_bilinear (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)), ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
  rw [List.map_map]
  refine List.sum_le_sum fun t ht => ?_
  refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
  rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine List.sum_le_sum fun s hs => ?_
  have hs' := hlen s hs
  have ht' := hlen t ht
  have hC' := hC s.1 t.1 (by omega)
  have hD' := hD s.2 t.2 (by omega)
  have hw : (1 + ‖ξ‖ ^ 2) ^ ((μ + ν - β.length) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((μ - t.1.length) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((ν - t.2.length) / 2) := by
    rw [← one_add_norm_sq_rpow_add, ← ht']
    push_cast
    ring_nf
  calc ‖B (mixedDeriv s.1 t.1 f x ξ) (mixedDeriv s.2 t.2 g x ξ)‖
      ≤ ‖B‖ * ‖mixedDeriv s.1 t.1 f x ξ‖ * ‖mixedDeriv s.2 t.2 g x ξ‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (C s.1 t.1 * (1 + ‖ξ‖ ^ 2) ^ ((μ - t.1.length) / 2)) *
        (D s.2 t.2 * (1 + ‖ξ‖ ^ 2) ^ ((ν - t.2.length) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hC' B.opNorm_nonneg) hD' (norm_nonneg _)
          (mul_nonneg B.opNorm_nonneg ((norm_nonneg _).trans hC'))
    _ = ‖B‖ * (C s.1 t.1 * D s.2 t.2) * (1 + ‖ξ‖ ^ 2) ^ ((μ + ν - β.length) / 2) := by
        rw [hw]
        ring

/-- The constant in `norm_mixedDeriv_comp_le` is nonnegative. -/
private theorem comp_bound_nonneg {C D : List (Fin n) → List (Fin n) → ℝ}
    (hC : ∀ s t, 0 ≤ C s t) (hD : ∀ s t, 0 ≤ D s t) (α β : List (Fin n)) :
    0 ≤ (β.sublists'.revzip.map fun t =>
        (α.sublists'.revzip.map fun s => C s.1 t.1 * D s.2 t.2).sum).sum :=
  List.sum_nonneg fun _ h => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
    exact List.sum_nonneg fun _ h' => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h'
      exact mul_nonneg (hC _ _) (hD _ _)

/-- The product estimate behind `TauCeti.Symbol.comp`: bounds `C s t ⟨ξ⟩^(m' - |t|)` and
`D s t ⟨ξ⟩^(m - |t|)` on all mixed derivatives of `b` and `a` at `(x, ξ)` bound the mixed
derivative `∂_x^α ∂_ξ^β` of `b ∘ a` by a constant times `⟨ξ⟩^(m' + m - |β|)`. The constant sums
`C s₁ t₁ * D s₂ t₂` over all splittings of `α` into `s₁, s₂` and of `β` into `t₁, t₂`, as in the
Leibniz rule. This is `ContinuousLinearMap.norm_mixedDeriv_le_of_bilinear` for composition, whose
norm is at most `1`. -/
theorem norm_mixedDeriv_comp_le {b : CoordinateSpace n × CoordinateSpace n → W →L[ℂ] U}
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hb : ContDiff ℝ ∞ b)
    (ha : ContDiff ℝ ∞ a) {x ξ : CoordinateSpace n} {C D : List (Fin n) → List (Fin n) → ℝ}
    (hC : ∀ s t, ‖mixedDeriv s t b x ξ‖ ≤ C s t * (1 + ‖ξ‖ ^ 2) ^ ((m' - t.length) / 2))
    (hD : ∀ s t, ‖mixedDeriv s t a x ξ‖ ≤ D s t * (1 + ‖ξ‖ ^ 2) ^ ((m - t.length) / 2))
    (α β : List (Fin n)) :
    ‖mixedDeriv α β (fun p => (b p).comp (a p)) x ξ‖ ≤
      (β.sublists'.revzip.map fun t =>
        (α.sublists'.revzip.map fun s => C s.1 t.1 * D s.2 t.2).sum).sum *
        (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  -- Composition of `ℂ`-linear maps: `ℝ`-bilinear of norm `≤ 1` (normed codomain given explicitly).
  let _ : SeminormedAddCommGroup ((V →L[ℂ] W) →L[ℝ] V →L[ℂ] U) := inferInstance
  let _ : NormedSpace ℝ ((V →L[ℂ] W) →L[ℝ] V →L[ℂ] U) := inferInstance
  let B := (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound₂ zero_le_one fun u v => by
    simpa [B] using ContinuousLinearMap.opNorm_comp_le u v
  have hS := comp_bound_nonneg
    (fun s t => nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC s t)) (by positivity))
    (fun s t => nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD s t)) (by positivity)) α β
  refine (B.norm_mixedDeriv_le_of_bilinear hb ha α β (fun s t _ => hC s t)
    (fun s t _ => hD s t)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hS hB) (by positivity)

/-- The pointwise composition `(x, ξ) ↦ b(x, ξ) ∘ a(x, ξ)` of symbols of orders `m'` and `m` is a
symbol of order `m' + m`. For matrix-valued symbols this is the matrix product. -/
def comp (b : Symbol n W U m') (a : Symbol n V W m) : Symbol n V U (m' + m) where
  coefficient p := (b.coefficient p).comp (a.coefficient p)
  contDiff_coefficient :=
    -- Composition of `ℂ`-linear maps, viewed as a continuous `ℝ`-bilinear map.
    (((ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ).isBoundedBilinearMap.contDiff
      (n := ∞)).comp (b.contDiff_coefficient.prodMk a.contDiff_coefficient)
  exists_bound K hK α β := by
    choose C hC0 hC using fun s t => b.exists_bound K hK s t
    choose D hD0 hD using fun s t => a.exists_bound K hK s t
    exact ⟨_, comp_bound_nonneg hC0 hD0 α β, fun x hx ξ => norm_mixedDeriv_comp_le
      b.contDiff_coefficient a.contDiff_coefficient (fun s t => hC s t x hx ξ)
      (fun s t => hD s t x hx ξ) α β⟩

@[simp]
theorem coefficient_comp (b : Symbol n W U m') (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (b.comp a).coefficient p = (b.coefficient p).comp (a.coefficient p) := (rfl)

theorem comp_add (b : Symbol n W U m') (a₁ a₂ : Symbol n V W m) :
    b.comp (a₁ + a₂) = b.comp a₁ + b.comp a₂ := by
  ext p : 2
  simp [ContinuousLinearMap.comp_add]

theorem add_comp (b₁ b₂ : Symbol n W U m') (a : Symbol n V W m) :
    (b₁ + b₂).comp a = b₁.comp a + b₂.comp a := by
  ext p : 2
  simp [ContinuousLinearMap.add_comp]

@[simp]
theorem comp_smul (c : ℂ) (b : Symbol n W U m') (a : Symbol n V W m) :
    b.comp (c • a) = c • b.comp a := by
  ext p : 2
  simp

@[simp]
theorem smul_comp (c : ℂ) (b : Symbol n W U m') (a : Symbol n V W m) :
    (c • b).comp a = c • b.comp a := by
  ext p : 2
  simp [ContinuousLinearMap.smul_comp]

@[simp]
theorem comp_zero (b : Symbol n W U m') : b.comp (0 : Symbol n V W m) = 0 := by
  ext1
  funext p
  simp

@[simp]
theorem zero_comp (a : Symbol n V W m) : (0 : Symbol n W U m').comp a = 0 := by
  ext1
  funext p
  simp

@[simp]
theorem comp_neg (b : Symbol n W U m') (a : Symbol n V W m) : b.comp (-a) = -b.comp a := by
  ext1
  funext p
  simp

@[simp]
theorem neg_comp (b : Symbol n W U m') (a : Symbol n V W m) : (-b).comp a = -b.comp a := by
  ext1
  funext p
  simp

theorem comp_sub (b : Symbol n W U m') (a₁ a₂ : Symbol n V W m) :
    b.comp (a₁ - a₂) = b.comp a₁ - b.comp a₂ := by
  ext1
  funext p
  simp [ContinuousLinearMap.comp_sub]

theorem sub_comp (b₁ b₂ : Symbol n W U m') (a : Symbol n V W m) :
    (b₁ - b₂).comp a = b₁.comp a - b₂.comp a := by
  ext1
  funext p
  simp [ContinuousLinearMap.sub_comp]

/-- Composing after raising the order of the outer symbol raises the order of the composition. -/
theorem inclusion_comp (h : m' ≤ m'') (b : Symbol n W U m') (a : Symbol n V W m) :
    (inclusion h b).comp a = inclusion (by linarith) (b.comp a) := by
  ext1
  funext p
  simp only [coefficient_comp, coefficient_inclusion]

/-- Composing after raising the order of the inner symbol raises the order of the composition. -/
theorem comp_inclusion (h : m ≤ m'') (b : Symbol n W U m') (a : Symbol n V W m) :
    b.comp (inclusion h a) = inclusion (by linarith) (b.comp a) := by
  ext1
  funext p
  simp only [coefficient_comp, coefficient_inclusion]

/-- Composition of symbols is associative, up to the identification of the orders
`(m'' + m') + m = m'' + (m' + m)`. -/
theorem comp_assoc {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U'] (c : Symbol n U U' m'')
    (b : Symbol n W U m') (a : Symbol n V W m) :
    (c.comp b).comp a = inclusion (add_assoc m'' m' m).ge (c.comp (b.comp a)) := by
  ext1
  funext p
  simp only [coefficient_comp, coefficient_inclusion, ContinuousLinearMap.comp_assoc]

theorem IsUniform.comp {b : Symbol n W U m'} {a : Symbol n V W m} (hb : b.IsUniform)
    (ha : a.IsUniform) : (b.comp a).IsUniform := isUniform_iff.2 fun α β => by
  choose C hC0 hC using isUniform_iff.1 hb
  choose D hD0 hD using isUniform_iff.1 ha
  exact ⟨_, comp_bound_nonneg hC0 hD0 α β, fun x ξ => norm_mixedDeriv_comp_le
    b.contDiff_coefficient a.contDiff_coefficient (fun s t => hC s t x ξ)
    (fun s t => hD s t x ξ) α β⟩

/-- Composing a symbol with compact spatial support on the right with another symbol keeps compact
spatial support. -/
theorem HasCompactSpatialSupport.comp_right {b : Symbol n W U m'}
    (hb : b.HasCompactSpatialSupport) (a : Symbol n V W m) :
    (b.comp a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKb⟩ := hasCompactSpatialSupport_iff.1 hb
  exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ => by simp [hKb x hx ξ]⟩

/-- Composing a symbol with compact spatial support on the left with another symbol keeps compact
spatial support. -/
theorem HasCompactSpatialSupport.comp_left {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (b : Symbol n W U m') :
    (b.comp a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ => by simp [hKa x hx ξ]⟩

/-- The constant symbol `id` is a left identity for composition. -/
@[simp]
theorem const_id_comp (a : Symbol n V W m) :
    (const (ContinuousLinearMap.id ℂ W)).comp a = inclusion (zero_add m).ge a := by
  ext1
  funext p
  simp

/-- The constant symbol `id` is a right identity for composition. -/
@[simp]
theorem comp_const_id (b : Symbol n W U m') :
    b.comp (const (ContinuousLinearMap.id ℂ W)) = inclusion (add_zero m').ge b := by
  ext1
  funext p
  simp

/-- The Leibniz rule for a spatial derivative of a composition. -/
theorem spatialDeriv_comp (j : Fin n) (b : Symbol n W U m') (a : Symbol n V W m) :
    spatialDeriv j (b.comp a) = (spatialDeriv j b).comp a + b.comp (spatialDeriv j a) := by
  ext1
  funext ⟨x, ξ⟩
  simpa only [coefficient_spatialDeriv, coefficient_comp, coefficient_add, Pi.add_apply] using
    coordinateDeriv_singleton_clm_comp (f := fun y => b.coefficient (y, ξ))
      (g := fun y => a.coefficient (y, ξ))
      ((b.contDiff_coefficient.comp (contDiff_prodMk_left ξ)).of_le (by simp))
      ((a.contDiff_coefficient.comp (contDiff_prodMk_left ξ)).of_le (by simp)) j x

/-- The Leibniz rule for a frequency derivative of a composition. The orders `m' - 1 + m` and
`m' + (m - 1)` of the two terms are identified with the order `m' + m - 1` of the left side
through `Symbol.inclusion`. -/
theorem frequencyDeriv_comp (j : Fin n) (b : Symbol n W U m') (a : Symbol n V W m) :
    frequencyDeriv j (b.comp a) =
      inclusion (by linarith) ((frequencyDeriv j b).comp a) +
        inclusion (by linarith) (b.comp (frequencyDeriv j a)) := by
  ext1
  funext ⟨x, ξ⟩
  simpa only [coefficient_frequencyDeriv, coefficient_comp, coefficient_add, Pi.add_apply,
    coefficient_inclusion] using
    coordinateDeriv_singleton_clm_comp (f := fun η => b.coefficient (x, η))
      (g := fun η => a.coefficient (x, η))
      ((b.contDiff_coefficient.comp (contDiff_prodMk_right x)).of_le (by simp))
      ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).of_le (by simp)) j ξ


end Symbol

end TauCeti

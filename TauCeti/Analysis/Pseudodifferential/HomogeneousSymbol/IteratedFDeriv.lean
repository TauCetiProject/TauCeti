/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Basic
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# Fréchet and mixed derivatives of homogeneous symbols

At a nonzero frequency a homogeneous symbol is smooth, so its Fréchet derivatives in the position
and the frequency behave like those of a smooth function there, and inherit the homogeneity of the
symbol. This file develops smooth local representatives, higher Fréchet derivative homogeneity and
bounds, mixed coordinate derivatives on `ℝⁿ × ℝⁿ`, and the pointwise jet comparison bounds.

## Main results

* `TauCeti.HomogeneousSymbol.exists_contDiff_eventuallyEq_coefficient`: near every nonzero
  frequency, a homogeneous symbol agrees with a smooth function on the whole space.
* `TauCeti.HomogeneousSymbol.iteratedFDeriv_coefficient_smul_frequency` and
  `TauCeti.HomogeneousSymbol.iteratedFDeriv_coefficient_smul_frequency_append`: the derivative of
  `a` in `j` position directions and `l` frequency directions is homogeneous of degree `m - l`.
* `TauCeti.HomogeneousSymbol.exists_norm_iteratedFDeriv_le`: on a proper frequency space, the
  derivative in `j` position directions and `l` frequency directions is bounded by
  `C ‖ξ‖ ^ (m - l)` for positions in a compact set and nonzero frequencies.
* `TauCeti.HomogeneousSymbol.iteratedFDeriv_coefficient_sub`: at a nonzero frequency, the higher
  derivatives of `a - b` are the differences of those of `a` and `b`.
* `TauCeti.HomogeneousSymbol.exists_norm_mixedDeriv_le`,
  `TauCeti.HomogeneousSymbol.mixedDeriv_coefficient_smul_frequency`,
  `TauCeti.HomogeneousSymbol.mixedDeriv_coefficient_add`, and
  `TauCeti.HomogeneousSymbol.mixedDeriv_spatialDeriv_frequencyDeriv`: growth, homogeneity,
  additivity, and iteration of the mixed partial derivatives `∂_x^α ∂_ξ^β a` on `ℝⁿ × ℝⁿ`.
* `TauCeti.HomogeneousSymbol.norm_mixedDeriv_coefficient_le`: at a nonzero frequency, the mixed
  derivative `∂_x^α ∂_ξ^β a` is bounded by the Fréchet derivative of order `|α| + |β|`.
* `TauCeti.HomogeneousSymbol.norm_iteratedFDeriv_coefficient_le_sum`: conversely, the Fréchet
  derivative of order `k` is bounded by the sum of the mixed derivatives along the words of length
  `k` in position and frequency letters.

Higher derivatives are full Fréchet derivatives on `X × E`; a derivative in `j` position
directions `u` and `l` frequency directions `w` is the iterated derivative evaluated on
`Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i))`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2.
-/

public section

open Filter
open scoped ContDiff Topology

namespace TauCeti

namespace HomogeneousSymbol

variable {X E V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### Smooth local representatives and higher Fréchet derivatives -/

section IteratedDeriv

variable (a : HomogeneousSymbol X E V W m)

/-- **Smooth local representatives.** Near the points with a fixed nonzero frequency `ξ₀`, a
homogeneous symbol agrees with a smooth function on the whole space. -/
theorem exists_contDiff_eventuallyEq_coefficient {ξ₀ : E} (hξ₀ : ξ₀ ≠ 0) :
    ∃ f : X × E → V →L[ℂ] W, ContDiff ℝ ∞ f ∧ ∀ x, f =ᶠ[𝓝 (x, ξ₀)] a.coefficient := by
  -- Precompose with a smooth frequency map that misses the zero frequency and is the identity
  -- near `ξ₀`.
  obtain ⟨g, hgc, hg0, hg⟩ := exists_contDiff_ne_zero_eventuallyEq_id hξ₀
  refine ⟨fun p ↦ a.coefficient (p.1, g p.2), a.contDiffOn_coefficient.comp_contDiff
    (contDiff_fst.prodMk (hgc.comp contDiff_snd)) fun p ↦ hg0 p.2, fun x ↦ ?_⟩
  filter_upwards [(continuous_snd.tendsto (x, ξ₀)).eventually hg] with q hq
  simp [hq]

/-- The higher derivatives of a homogeneous symbol are homogeneous: rescaling the frequency by
`t > 0`, together with the frequency components of the directions, multiplies the derivative by
`t ^ m`. -/
theorem iteratedFDeriv_coefficient_smul_frequency {x : X} {ξ : E} (hξ : ξ ≠ 0) {t : ℝ}
    (ht : 0 < t) (k : ℕ) (v : Fin k → X × E) :
    iteratedFDeriv ℝ k a.coefficient (x, t • ξ) (fun i ↦ ((v i).1, t • (v i).2)) =
      t ^ m • iteratedFDeriv ℝ k a.coefficient (x, ξ) v :=
  iteratedFDeriv_smul_snd_of_smul_snd_eq (fun x ξ _ t ht ↦ a.homogeneous x ξ t ht) hξ ht v

/-- The derivative of a homogeneous symbol of degree `m` in `j` position directions and `l`
frequency directions is homogeneous of degree `m - l` in the frequency. -/
theorem iteratedFDeriv_coefficient_smul_frequency_append {x : X} {ξ : E} (hξ : ξ ≠ 0) {t : ℝ}
    (ht : 0 < t) {j l : ℕ} (u : Fin j → X) (w : Fin l → E) :
    iteratedFDeriv ℝ (j + l) a.coefficient (x, t • ξ)
        (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i))) =
      t ^ (m - l) •
        iteratedFDeriv ℝ (j + l) a.coefficient (x, ξ)
          (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i))) :=
  iteratedFDeriv_append_smul_snd_of_smul_snd_eq (fun x ξ _ t ht ↦ a.homogeneous x ξ t ht) hξ ht u w

/-- On a proper frequency space, the derivatives of a homogeneous symbol of degree `m` in `j`
position directions and `l` frequency directions are bounded by `C ‖ξ‖ ^ (m - l)` for positions
in a compact set and nonzero frequencies `ξ`. -/
theorem exists_norm_iteratedFDeriv_le [ProperSpace E] {K : Set X} (hK : IsCompact K)
    (j l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → ∀ (u : Fin j → X) (w : Fin l → E),
      ‖iteratedFDeriv ℝ (j + l) a.coefficient (x, ξ)
          (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i)))‖ ≤
        C * ‖ξ‖ ^ (m - l) * (∏ i, ‖u i‖) * ∏ i, ‖w i‖ :=
  exists_norm_iteratedFDeriv_append_le_of_smul_snd_eq hK a.contDiffOn_coefficient
    (fun x ξ _ t ht ↦ a.homogeneous x ξ t ht) (mod_cast le_top)

/-- At a nonzero frequency, the higher derivatives of a difference of homogeneous symbols are the
differences of their higher derivatives. -/
theorem iteratedFDeriv_coefficient_sub (b : HomogeneousSymbol X E V W m) (k : ℕ) {x : X}
    {ξ : E} (hξ : ξ ≠ 0) :
    iteratedFDeriv ℝ k (a - b).coefficient (x, ξ) =
      iteratedFDeriv ℝ k a.coefficient (x, ξ) - iteratedFDeriv ℝ k b.coefficient (x, ξ) := by
  rw [coefficient_sub]
  exact iteratedFDeriv_sub_apply (contDiffAt_infty.1 (a.contDiffAt_coefficient (p := (x, ξ)) hξ) _)
    (contDiffAt_infty.1 (b.contDiffAt_coefficient (p := (x, ξ)) hξ) _)

end IteratedDeriv

/-! ### Mixed coordinate derivatives -/

section MixedDeriv

variable {n : ℕ}

/-- The iterated frequency derivative `∂_ξ^β a`, a homogeneous symbol of degree `m - |β|`. -/
private noncomputable def iterFrequencyDeriv (a : HomogeneousSymbol X (CoordinateSpace n) V W m) :
    (β : List (Fin n)) → HomogeneousSymbol X (CoordinateSpace n) V W (m - β.length)
  | [] => a.castDegree (by simp)
  | j :: js => ((iterFrequencyDeriv a js).frequencyDeriv (EuclideanSpace.single j 1)).castDegree
      (by simp only [List.length_cons]; push_cast; ring)

/-- The iterated spatial derivative `∂_x^α a`, a homogeneous symbol of the same degree. -/
private noncomputable def iterSpatialDeriv (a : HomogeneousSymbol (CoordinateSpace n) E V W m) :
    List (Fin n) → HomogeneousSymbol (CoordinateSpace n) E V W m
  | [] => a
  | j :: js => (iterSpatialDeriv a js).spatialDeriv (EuclideanSpace.single j 1)

private theorem coefficient_iterFrequencyDeriv (a : HomogeneousSymbol X (CoordinateSpace n) V W m)
    (β : List (Fin n)) (x : X) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (iterFrequencyDeriv a β).coefficient (x, ξ) =
      coordinateDeriv β (fun η => a.coefficient (x, η)) ξ := by
  induction β generalizing ξ with
  | nil => simp [iterFrequencyDeriv]
  | cons j js ih =>
    -- The two sides are derivatives of functions that agree on the open set of nonzero
    -- frequencies.
    have h : (fun η => (iterFrequencyDeriv a js).coefficient (x, η)) =ᶠ[𝓝 ξ]
        coordinateDeriv js (fun η => a.coefficient (x, η)) :=
      eventually_of_mem (isOpen_ne.mem_nhds hξ) fun η hη => ih hη
    rw [iterFrequencyDeriv, coefficient_castDegree, coefficient_frequencyDeriv _ _ hξ,
      coordinateDeriv_cons, h.fderiv_eq]

private theorem coefficient_iterSpatialDeriv (a : HomogeneousSymbol (CoordinateSpace n) E V W m)
    (α : List (Fin n)) (x : CoordinateSpace n) {ξ : E} :
    (iterSpatialDeriv a α).coefficient (x, ξ) =
      coordinateDeriv α (fun y => a.coefficient (y, ξ)) x := by
  induction α generalizing x with
  | nil => simp [iterSpatialDeriv]
  | cons j js ih =>
    rw [iterSpatialDeriv, coefficient_spatialDeriv _ _, coordinateDeriv_cons, funext ih]

/-- At a nonzero frequency, the iterated derivatives `∂_x^α ∂_ξ^β a` as homogeneous symbols
compute the mixed derivative of the coefficient. -/
private theorem coefficient_iterSpatialDeriv_iterFrequencyDeriv
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (α β : List (Fin n))
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (iterSpatialDeriv (iterFrequencyDeriv a β) α).coefficient (x, ξ) =
      mixedDeriv α β a.coefficient x ξ := by
  rw [coefficient_iterSpatialDeriv _ _ _, mixedDeriv_def]
  exact congrArg (coordinateDeriv α · x)
    (funext fun y => coefficient_iterFrequencyDeriv a β y hξ)

/-- **Growth of the mixed derivatives of a homogeneous symbol.** On a compact set of positions,
the mixed derivatives of a homogeneous symbol of degree `m` satisfy
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ‖ξ‖ ^ (m - |β|)` at every nonzero frequency. -/
theorem exists_norm_mixedDeriv_le
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ξ ≠ 0 →
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * ‖ξ‖ ^ (m - β.length) := by
  obtain ⟨C, hC, hCK⟩ := (iterSpatialDeriv (iterFrequencyDeriv a β) α).exists_norm_coefficient_le hK
  refine ⟨C, hC, fun x hx ξ hξ => ?_⟩
  exact coefficient_iterSpatialDeriv_iterFrequencyDeriv a α β x hξ ▸ hCK x hx ξ

/-- **Homogeneity of the mixed derivatives.** The mixed derivative `∂_x^α ∂_ξ^β a` of a
homogeneous symbol of degree `m` is positively homogeneous of degree `m - |β|` in the frequency,
away from the zero frequency. -/
theorem mixedDeriv_coefficient_smul_frequency
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (α β : List (Fin n))
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) {t : ℝ} (ht : 0 < t) :
    mixedDeriv α β a.coefficient x (t • ξ) =
      t ^ (m - β.length) • mixedDeriv α β a.coefficient x ξ := by
  rw [← coefficient_iterSpatialDeriv_iterFrequencyDeriv a α β x (smul_ne_zero ht.ne' hξ),
    ← coefficient_iterSpatialDeriv_iterFrequencyDeriv a α β x hξ]
  exact (iterSpatialDeriv (iterFrequencyDeriv a β) α).homogeneous x ξ t ht

/-- At a nonzero frequency, the mixed derivatives of homogeneous symbols are additive. -/
theorem mixedDeriv_coefficient_add
    (a b : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (α β : List (Fin n))
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    mixedDeriv α β (a + b).coefficient x ξ =
      mixedDeriv α β a.coefficient x ξ + mixedDeriv α β b.coefficient x ξ := by
  obtain ⟨f, hf, hfa⟩ := a.exists_contDiff_eventuallyEq_coefficient hξ
  obtain ⟨g, hg, hgb⟩ := b.exists_contDiff_eventuallyEq_coefficient hξ
  rw [← (hfa x).mixedDeriv_eq, ← (hgb x).mixedDeriv_eq, ← mixedDeriv_add hf hg, coefficient_add]
  exact ((hfa x).add (hgb x)).mixedDeriv_eq α β |>.symm

/-- At a nonzero frequency, the mixed derivatives of `∂_{xᵢ} ∂_{ξⱼ} a` are the mixed derivatives
of `a` with one more position derivative along `i` and one more frequency derivative along `j`. -/
theorem mixedDeriv_spatialDeriv_frequencyDeriv
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (i j : Fin n)
    (α β : List (Fin n)) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    mixedDeriv α β ((a.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
        (EuclideanSpace.single i 1)).coefficient x ξ =
      mixedDeriv (α ++ [i]) (β ++ [j]) a.coefficient x ξ := by
  -- The smooth function `G = a ∘ (id × g)`, for a smooth frequency map `g` that misses the zero
  -- frequency and is the identity on an open neighbourhood `U` of `ξ`, equals `a` over `U`.
  obtain ⟨g, hgc, hg0, hg⟩ := exists_contDiff_ne_zero_eventuallyEq_id hξ
  obtain ⟨U, hgU, hU, hξU⟩ := _root_.eventually_nhds_iff.1 hg
  let G : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W := fun p ↦ a.coefficient (p.1, g p.2)
  have hG : ContDiff ℝ ∞ G := a.contDiffOn_coefficient.comp_contDiff
    (contDiff_fst.prodMk (hgc.comp contDiff_snd)) fun p ↦ hg0 p.2
  have hGa (p : CoordinateSpace n × CoordinateSpace n) (hp : p.2 ∈ U) : G p = a.coefficient p := by
    simp [G, hgU _ hp]
  have hnhds : ∀ᶠ q : CoordinateSpace n × CoordinateSpace n in 𝓝 (x, ξ), q.2 ∈ U :=
    continuous_snd.continuousAt.eventually (hU.mem_nhds hξU)
  -- Near `(x, ξ)`, the derivative `∂_{xᵢ} ∂_{ξⱼ} a` is that of `G`.
  have hgerm : ((a.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
      (EuclideanSpace.single i 1)).coefficient =ᶠ[𝓝 (x, ξ)]
        fun p ↦ coordinateDeriv [i] (fun y ↦ coordinateDeriv [j] (fun η ↦ G (y, η)) p.2) p.1 := by
    filter_upwards [hnhds] with p hp
    have hp0 : p.2 ≠ 0 := by simpa [hgU _ hp] using hg0 p.2
    rw [coefficient_spatialDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
    congr 2
    funext y
    have h : (fun η ↦ G (y, η)) =ᶠ[𝓝 p.2] fun η ↦ a.coefficient (y, η) := by
      filter_upwards [hU.mem_nhds hp] with η hη
      exact hGa (y, η) hη
    rw [coefficient_frequencyDeriv _ _ hp0, coordinateDeriv_cons, coordinateDeriv_nil,
      h.fderiv_eq]
  rw [hgerm.mixedDeriv_eq, mixedDeriv_coordinateDeriv_fst (hG.coordinateDeriv_snd [j]),
    mixedDeriv_coordinateDeriv_snd]
  exact (Filter.EventuallyEq.mixedDeriv_eq (hnhds.mono fun q hq ↦ hGa q hq) _ _)

/-- At a nonzero frequency, the mixed derivative `∂_x^α ∂_ξ^β a(x, ξ)` of a homogeneous symbol is
bounded by the norm of its Fréchet derivative of order `|α| + |β|` in `(x, ξ)`. -/
theorem norm_mixedDeriv_coefficient_le
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (α β : List (Fin n))
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ‖mixedDeriv α β a.coefficient x ξ‖ ≤
      ‖iteratedFDeriv ℝ (α.length + β.length) a.coefficient (x, ξ)‖ := by
  -- Both sides only depend on the germ of the coefficient at `(x, ξ)`, which is smooth.
  obtain ⟨f, hf, hfa⟩ := a.exists_contDiff_eventuallyEq_coefficient hξ
  rw [← (hfa x).mixedDeriv_eq, ← ((hfa x).iteratedFDeriv ℝ _).eq_of_nhds]
  exact norm_mixedDeriv_le α β (contDiff_infty.1 hf _) x ξ

/-- At a nonzero frequency, the Fréchet derivative of order `k` of a homogeneous symbol in
`(x, ξ)` is bounded by the sum of the norms of its mixed derivatives along the words of length `k`
in position and frequency letters. -/
theorem norm_iteratedFDeriv_coefficient_le_sum
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (k : ℕ)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ k a.coefficient (x, ξ)‖ ≤ ∑ w : Fin k → Fin n ⊕ Fin n,
      ‖mixedDeriv ((List.ofFn w).filterMap Sum.getLeft?) ((List.ofFn w).filterMap Sum.getRight?)
        a.coefficient x ξ‖ := by
  -- Both sides only depend on the germ of the coefficient at `(x, ξ)`, which is smooth.
  obtain ⟨f, hf, hfa⟩ := a.exists_contDiff_eventuallyEq_coefficient hξ
  simp only [← (hfa x).mixedDeriv_eq, ← ((hfa x).iteratedFDeriv ℝ k).eq_of_nhds]
  exact norm_iteratedFDeriv_le_sum_mixedDeriv (contDiff_infty.1 hf k) (x, ξ)

end MixedDeriv

end HomogeneousSymbol

end TauCeti

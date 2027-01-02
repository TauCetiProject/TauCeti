/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Topology.Compactness.Normed

/-!
# Uniform bounds for families with compact support over a compact parameter set

Let `f z : E → F` be a family of maps, jointly of class `C²` in the parameter `z` and the point `y`.
If `z` runs over a compact set and the maps `f z` vanish off a common compact set, then the maps,
their derivatives and the Lipschitz constants of their derivatives are bounded uniformly in `z`.
These are the uniform bounds that a superposition operator `ξ ↦ (z ↦ f z (ξ z))` needs in order to
be strictly differentiable on a space of maps controlled in the supremum norm.

The bounds hold for all parameters `z` as soon as all the maps of the family occur for `z` in a
compact set. This covers families that are periodic in a real parameter, whose maps all occur over
one period, and families of maps on a cylinder that are periodic in one variable and constant near
the ends in the other.

## Main results

* `ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact`: the uniform bounds
  over a compact parameter set.
* `ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv`: the uniform bounds over all parameters,
  for a family whose maps all occur over a compact parameter set.
* `ContDiffOn.exists_forall_norm_iteratedFDeriv_le_of_isCompact`: the uniform bound on the
  derivatives of any order, for maps that are constant off a common compact set.
* `ContDiffOn.exists_forall_norm_iteratedFDeriv_le_of_finite_families`: the same bound over an open
  parameter set, for a family which off a compact set of parameters consists of maps of finitely
  many families over a compact parameter set.
-/

public section

open Function Set Topology
open scoped NNReal

variable {𝕜 P E F : Type*} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Families with compact support over a compact parameter set are uniformly bounded in `C²`.**
Let `f z y` be jointly of class `C²`, and let `A` and `S` be compact sets such that `f z` vanishes
off `S` for every `z ∈ A`. Then the maps `f z` with `z ∈ A` are bounded, with bounded and Lipschitz
derivatives, by a constant independent of `z`. -/
theorem ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact {f : P → E → F}
    (hf : ContDiff 𝕜 2 (uncurry f)) {A : Set P} (hA : IsCompact A) {S : Set E} (hS : IsCompact S)
    (h0 : ∀ z ∈ A, ∀ y ∉ S, f z y = 0) :
    ∃ C : ℝ≥0, ∀ z ∈ A, (∀ y, ‖f z y‖ ≤ C) ∧ (∀ y, ‖fderiv 𝕜 (f z) y‖ ≤ C) ∧
      LipschitzWith C (fderiv 𝕜 (f z)) := by
  have hf₁ : ContDiff 𝕜 1 (uncurry fun z ↦ fderiv 𝕜 (f z)) := hf.uncurry_fderiv (by norm_num)
  have hf₂ : ContDiff 𝕜 0 (uncurry fun z ↦ fderiv 𝕜 (fderiv 𝕜 (f z))) :=
    hf₁.uncurry_fderiv (by norm_num)
  -- The derivatives vanish off `S`, as `S` is closed.
  have h1 (z : P) (hz : z ∈ A) (y : E) (hy : y ∉ S) : fderiv 𝕜 (f z) y = 0 :=
    TauCeti.fderiv_eq_zero_of_eqOn_const 𝕜 hS.isClosed.isOpen_compl (h0 z hz) hy
  obtain ⟨C₀, hC₀⟩ := hf.continuous.continuousOn.exists_forall_norm_le_of_isCompact hA hS h0
  obtain ⟨C₁, hC₁⟩ := hf₁.continuous.continuousOn.exists_forall_norm_le_of_isCompact hA hS h1
  obtain ⟨C₂, hC₂⟩ := ContinuousOn.exists_forall_norm_le_of_isCompact
    (g := fun z ↦ fderiv 𝕜 (fderiv 𝕜 (f z))) hf₂.continuous.continuousOn hA hS fun z hz y hy ↦
      TauCeti.fderiv_eq_zero_of_eqOn_const 𝕜 hS.isClosed.isOpen_compl (h1 z hz) hy
  refine ⟨C₀ ⊔ (C₁ ⊔ C₂), fun z hz ↦ ⟨fun y ↦ (hC₀ z hz y).trans (mod_cast le_sup_left),
    fun y ↦ (hC₁ z hz y).trans (mod_cast le_sup_left.trans le_sup_right), ?_⟩⟩
  exact (lipschitzWith_of_nnNorm_fderiv_le (𝕜 := 𝕜) (C := C₂)
    ((hf₁.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero)
      fun y ↦ hC₂ z hz y).weaken (le_sup_right.trans le_sup_right)

/-- **Uniform `C²` bounds for families of compact support.** Let `f_p` be a family of maps `E → F`
that is `C²` jointly in `(p, y)` and zero off a compact set `S` independent of `p`, and suppose that
every map of the family is `f_p` for some `p` in a compact set `Q`. Then the maps `f_p` are bounded,
with bounded and Lipschitz derivatives, uniformly in `p`. -/
theorem ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv {f : P → E → F}
    (hf : ContDiff 𝕜 2 (uncurry f)) {Q : Set P} (hQ : IsCompact Q)
    (hfQ : ∀ p, ∃ p' ∈ Q, f p' = f p) {S : Set E} (hS : IsCompact S)
    (h0 : ∀ p, ∀ y ∉ S, f p y = 0) :
    ∃ C : ℝ≥0, ∀ p, (∀ y, ‖f p y‖ ≤ C) ∧ (∀ y, ‖fderiv 𝕜 (f p) y‖ ≤ C) ∧
      LipschitzWith C (fderiv 𝕜 (f p)) := by
  obtain ⟨C, hC⟩ := hf.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact hQ hS
    fun p _ ↦ h0 p
  refine ⟨C, fun p ↦ ?_⟩
  -- Every map of the family occurs for a parameter in `Q`.
  obtain ⟨p', hp', h⟩ := hfQ p
  exact h ▸ hC p' hp'

/-- **Uniform bounds on the derivatives of any order.** Let `f z y` be jointly of class `C^k` for
`z` in an open set `O`, let `A ⊆ O` and `S` be compact, and suppose that for every `z ∈ A` the map
`f z` is constant off `S`. Then the derivatives of order `k` of the maps `f z` with `z ∈ A` are
bounded by a constant independent of `z`. For `k = 0` this bounds the maps themselves. -/
theorem ContDiffOn.exists_forall_norm_iteratedFDeriv_le_of_isCompact {f : P → E → F} {O A : Set P}
    {S : Set E} {k : ℕ} (hf : ContDiffOn 𝕜 k (uncurry f) (O ×ˢ univ)) (hO : IsOpen O)
    (hA : IsCompact A) (hAO : A ⊆ O) (hS : IsCompact S)
    (h0 : ∀ z ∈ A, ∃ c, ∀ y ∉ S, f z y = c) :
    ∃ C : ℝ≥0, ∀ z ∈ A, ∀ y, ‖iteratedFDeriv 𝕜 k (f z) y‖ ≤ C := by
  have hc (L : Set E) : ContinuousOn (uncurry fun z ↦ iteratedFDeriv 𝕜 k (f z)) (A ×ˢ L) :=
    fun q hq ↦ ((hf.contDiffAt ((hO.prod isOpen_univ).mem_nhds
      ⟨hAO hq.1, mem_univ q.2⟩)).iteratedFDeriv_snd (f := f) (m := 0) (i := k)
        (by simp)).continuousAt.continuousWithinAt
  -- Off `S` the derivative is that of a constant, so one point off `S` accounts for all of them.
  have hoff {z : P} (hz : z ∈ A) {y y' : E} (hy : y ∉ S) (hy' : y' ∉ S) :
      iteratedFDeriv 𝕜 k (f z) y = iteratedFDeriv 𝕜 k (f z) y' := by
    obtain ⟨c, hc⟩ := h0 z hz
    have h {x : E} (hx : x ∉ S) : f z =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with x' hx' using hc x' hx'
    rw [((h hy).iteratedFDeriv 𝕜 k).eq_of_nhds, ((h hy').iteratedFDeriv 𝕜 k).eq_of_nhds]
    cases k <;> simp [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_const_of_ne]
  obtain ⟨L, hL, hSL, hLS⟩ : ∃ L : Set E, IsCompact L ∧ S ⊆ L ∧ ∀ y ∉ L, ∃ y' ∈ L, y' ∉ S := by
    by_cases h : S = univ
    · exact ⟨S, hS, subset_rfl, fun y hy ↦ absurd (h ▸ mem_univ y) hy⟩
    · obtain ⟨y₀, hy₀⟩ := (ne_univ_iff_exists_notMem S).1 h
      exact ⟨insert y₀ S, hS.insert y₀, subset_insert _ _, fun _ _ ↦ ⟨y₀, mem_insert _ _, hy₀⟩⟩
  obtain ⟨C, hC⟩ := (hA.prod hL).exists_bound_of_continuousOn (hc L)
  refine ⟨C.toNNReal, fun z hz y ↦ ?_⟩
  by_cases hy : y ∈ L
  · exact (hC (z, y) ⟨hz, hy⟩).trans (Real.le_coe_toNNReal C)
  · obtain ⟨y', hy', hy'S⟩ := hLS y hy
    rw [hoff hz (fun h ↦ hy (hSL h)) hy'S]
    exact (hC (z, y') ⟨hz, hy'⟩).trans (Real.le_coe_toNNReal C)

/-- **Uniform bounds from a compact set and finitely many compact families.** Let `f z y` be
jointly of class `C^k` for `z` in an open set `O`, and constant in `y` off a compact set `S`, for
every `z ∈ O`. Suppose that for `z ∈ O` off a compact set `A ⊆ O` the map `f z` is one of the maps
`Φ i p` of finitely many families `Φ i`, jointly of class `C^k`, for a parameter `p` in a compact
set `Q` over which these maps are constant off `S` as well. Then the derivatives of order `k` of
the maps `f z` with `z ∈ O` are bounded by a constant independent of `z`. -/
theorem ContDiffOn.exists_forall_norm_iteratedFDeriv_le_of_finite_families {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Finite ι] {f : P → E → F} {O A : Set P}
    {S : Set E} {k : ℕ} {Φ : ι → X → E → F} {Q : Set X}
    (hf : ContDiffOn 𝕜 k (uncurry f) (O ×ˢ univ)) (hO : IsOpen O) (hA : IsCompact A)
    (hAO : A ⊆ O) (hS : IsCompact S) (h0 : ∀ z ∈ O, ∃ c, ∀ y ∉ S, f z y = c)
    (hΦ : ∀ i, ContDiff 𝕜 k (uncurry (Φ i))) (hQ : IsCompact Q)
    (hΦ0 : ∀ i, ∀ p ∈ Q, ∃ c, ∀ y ∉ S, Φ i p y = c)
    (hfΦ : ∀ z ∈ O, z ∉ A → ∃ i, ∃ p ∈ Q, f z = Φ i p) :
    ∃ C : ℝ≥0, ∀ z ∈ O, ∀ y, ‖iteratedFDeriv 𝕜 k (f z) y‖ ≤ C := by
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := hf.exists_forall_norm_iteratedFDeriv_le_of_isCompact hO hA hAO hS
    fun z hz ↦ h0 z (hAO hz)
  choose C' hC' using fun i ↦ (hΦ i).contDiffOn.exists_forall_norm_iteratedFDeriv_le_of_isCompact
    isOpen_univ hQ (subset_univ Q) hS (hΦ0 i)
  refine ⟨C ⊔ Finset.univ.sup C', fun z hz y ↦ ?_⟩
  by_cases hzA : z ∈ A
  · exact (hC z hzA y).trans (mod_cast le_sup_left)
  · obtain ⟨i, p, hp, hfp⟩ := hfΦ z hz hzA
    rw [hfp]
    exact (hC' i p hp y).trans (mod_cast (Finset.le_sup (Finset.mem_univ i)).trans le_sup_right)

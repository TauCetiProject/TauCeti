/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.Sard.EqualDimension

/-!
# Approximation by maps without zeros, or with finitely many

A continuous map from a closed subset of a finite-dimensional real normed space `X` to a real normed
space `F` of larger dimension is uniformly close to the restriction of a continuous map `X → F`
without zeros (`ContinuousOn.exists_continuous_forall_ne_zero_dist_lt`). Indeed the map extends to
`X` by the Tietze extension theorem, the extension is uniformly close to a differentiable map, and
the range of a differentiable map `X → F` has dense complement, so that a small translation moves it
off zero. If `F` has the same dimension as `X`, a small translation makes zero a regular value, by
Sard's theorem, and then the zeros in a compact set are finite in number
(`ContinuousOn.exists_continuous_finite_zeros_dist_lt`).

Read in a chart, the same holds for maps on a compact subset of the source of the chart
(`PartialEquiv.exists_continuousOn_forall_ne_zero_dist_lt`,
`PartialEquiv.exists_continuousOn_finite_zeros_dist_lt`). The charts are partial equivalences
continuous in both directions, so that the extended charts of a manifold with corners are allowed.

## Main results

* `ContinuousOn.exists_continuous_forall_ne_zero_dist_lt`: approximation by maps without zeros.
* `ContinuousOn.exists_continuous_finite_zeros_dist_lt`: approximation by maps with finitely many
  zeros in a compact set.
* `PartialEquiv.exists_continuousOn_forall_ne_zero_dist_lt`: approximation by maps without zeros on
  a compact subset of the source of a chart.
* `PartialEquiv.exists_continuousOn_finite_zeros_dist_lt`: approximation by maps with finitely many
  zeros in a compact subset of the source of a chart.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapters 2 and 3.
-/

public section

open Function Module Set

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous map on a closed set is uniformly close to all the small translates of some
continuously differentiable map. -/
private theorem ContinuousOn.exists_contDiff_forall_dist_sub_lt [FiniteDimensional ℝ F] {C : Set X}
    (hC : IsClosed C) {g : X → F} (hg : ContinuousOn g C) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : X → F, ContDiff ℝ 1 k ∧
      ∀ c : F, dist 0 c < ε / 2 → ∀ x ∈ C, dist (k x - c) (g x) < ε := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hC ⟨C.domRestrict g, hg.domRestrict⟩
  obtain ⟨k, hk, hkG, -⟩ := G.continuous.exists_contDiff_approx 1
    (ε := fun _ ↦ ε / 2) continuous_const fun _ ↦ half_pos hε
  refine ⟨k, hk, fun c hc x hx ↦ ?_⟩
  have hGx : G x = g x := DFunLike.congr_fun hG ⟨x, hx⟩
  calc dist (k x - c) (g x) ≤ dist (k x - c) (k x) + dist (k x) (g x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hc) (hGx ▸ hkG x)
    _ = ε := add_halves ε

/-- **Approximation by nowhere-zero maps.** Let `X` and `F` be real normed spaces, with `X`
finite-dimensional and `dim X < dim F`. A continuous map from a closed subset `C` of `X` to `F` is
uniformly close, to any precision, to the restriction to `C` of a continuous map `X → F` without
zeros. -/
theorem ContinuousOn.exists_continuous_forall_ne_zero_dist_lt
    (hdim : finrank ℝ X < finrank ℝ F) {C : Set X} (hC : IsClosed C) {g : X → F}
    (hg : ContinuousOn g C) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X → F, Continuous h ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∈ C, dist (h x) (g x) < ε := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (pos_of_gt hdim)
  obtain ⟨k, hk, hkg⟩ := hg.exists_contDiff_forall_dist_sub_lt hC hε
  obtain ⟨c, hc, hcε⟩ := (hk.differentiable one_ne_zero
    |>.dense_compl_range_of_finrank_lt_finrank hdim).exists_dist_lt 0 (half_pos hε)
  exact ⟨fun x ↦ k x - c, hk.continuous.sub continuous_const,
    fun x hx ↦ hc ⟨x, sub_eq_zero.1 hx⟩, hkg c hcε⟩

/-- **Approximation by maps with finitely many zeros.** Let `X` and `F` be real normed spaces, with
`X` finite-dimensional and `dim X ≤ dim F`. A continuous map from a compact subset `C` of `X` to `F`
is uniformly close, to any precision, to the restriction to `C` of a continuous map `X → F` with
finitely many zeros in `C`. -/
theorem ContinuousOn.exists_continuous_finite_zeros_dist_lt
    (hdim : finrank ℝ X ≤ finrank ℝ F) {C : Set X} (hC : IsCompact C) {g : X → F}
    (hg : ContinuousOn g C) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X → F, Continuous h ∧ {x ∈ C | h x = 0}.Finite ∧ ∀ x ∈ C, dist (h x) (g x) < ε := by
  rcases hdim.lt_or_eq with hlt | heq
  · obtain ⟨h, hh, hh₀, hhg⟩ :=
      hg.exists_continuous_forall_ne_zero_dist_lt hlt hC.isClosed hε
    exact ⟨h, hh, by simp [hh₀], hhg⟩
  rcases (finrank ℝ X).eq_zero_or_pos with h₀ | h₀
  · have : Subsingleton X := finrank_zero_iff.1 h₀
    exact ⟨g, continuous_of_const fun x y ↦ congrArg g (Subsingleton.elim x y),
      Set.toFinite _, by simp [hε]⟩
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (heq ▸ h₀)
  obtain ⟨k, hk, hkg⟩ := hg.exists_contDiff_forall_dist_sub_lt hC.isClosed hε
  borelize X F
  obtain ⟨c, hc, hcε⟩ := (TauCeti.dense_setOf_forall_surjective_fderiv (s := univ)
    (fun x _ ↦ hk.differentiable one_ne_zero x) heq).exists_dist_lt 0 (half_pos hε)
  refine ⟨fun x ↦ k x - c, hk.continuous.sub continuous_const, ?_, hkg c hcε⟩
  -- At a regular point between spaces of the same dimension the derivative is invertible.
  have hfin := hC.finite_inter_preimage_of_isInvertible_fderiv (𝕜 := ℝ) (y := c)
    hk.continuous.continuousOn fun x hx ↦ by
      have hs := hc x (mem_univ x) hx.2
      exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hs))
        (LinearMap.range_eq_top.2 hs), by ext; simp⟩
  exact hfin.subset fun x hx ↦ ⟨hx.1, sub_eq_zero.1 hx.2⟩

section Chart

variable {B : Type*} [TopologicalSpace B] (φ : PartialEquiv B X) {T : Set B} {g : B → F} {δ : ℝ}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ F] in
/-- An approximation theorem for maps on compact subsets of `X`, read in a chart. -/
private theorem PartialEquiv.exists_continuous_dist_comp_lt (hφ : ContinuousOn φ φ.source)
    (hφ' : ContinuousOn φ.symm φ.target) (hT : IsCompact T) (hTφ : T ⊆ φ.source)
    (hg : ContinuousOn g T) {p : (X → F) → Prop}
    (H : ∀ {g' : X → F}, IsCompact (φ '' T) → ContinuousOn g' (φ '' T) →
      ∃ h : X → F, Continuous h ∧ p h ∧ ∀ x ∈ φ '' T, dist (h x) (g' x) < δ) :
    ∃ h : X → F, Continuous h ∧ p h ∧ ∀ x ∈ T, dist (h (φ x)) (g x) < δ := by
  have hφT : MapsTo φ.symm (φ '' T) T := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [φ.left_inv (hTφ hx)]
  obtain ⟨h, hh, hp, hhg⟩ := H (hT.image_of_continuousOn (hφ.mono hTφ))
    (hg.comp (hφ'.mono (φ.mapsTo.mono_left hTφ).image_subset) hφT)
  exact ⟨h, hh, hp, fun x hx ↦ by
    simpa [φ.left_inv (hTφ hx)] using hhg _ (mem_image_of_mem φ hx)⟩

/-- **Approximation by nowhere-zero maps in a chart.** Let `φ` be a chart of a space `B` with values
in a finite-dimensional real normed space `X`, continuous on its source with inverse continuous on
its target, such as an extended chart of a manifold with corners. Let `F` be a real normed space
with `dim X < dim F`. A continuous map from a compact subset `T` of the source of `φ` to `F` is
uniformly close, to any precision, to the restriction to `T` of a map `B → F` without zeros which is
continuous on the source of `φ`. -/
theorem PartialEquiv.exists_continuousOn_forall_ne_zero_dist_lt (hφ : ContinuousOn φ φ.source)
    (hφ' : ContinuousOn φ.symm φ.target) (hdim : finrank ℝ X < finrank ℝ F) (hT : IsCompact T)
    (hTφ : T ⊆ φ.source) (hg : ContinuousOn g T) (hδ : 0 < δ) :
    ∃ h : B → F, ContinuousOn h φ.source ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∈ T, dist (h x) (g x) < δ := by
  obtain ⟨h, hh, hh₀, hhg⟩ := φ.exists_continuous_dist_comp_lt hφ hφ' hT hTφ hg fun hC hg' ↦
    hg'.exists_continuous_forall_ne_zero_dist_lt hdim hC.isClosed hδ
  exact ⟨h ∘ φ, hh.comp_continuousOn hφ, fun x ↦ hh₀ (φ x), hhg⟩

/-- **Approximation by maps with finitely many zeros in a chart.** Let `φ` be a chart of a space `B`
with values in a finite-dimensional real normed space `X`, continuous on its source with inverse
continuous on its target, such as an extended chart of a manifold with corners. Let `F` be a real
normed space with `dim X ≤ dim F`. A continuous map from a compact subset `T` of the source of `φ`
to `F` is uniformly close, to any precision, to the restriction to `T` of a map `B → F` with
finitely many zeros in `T` which is continuous on the source of `φ`. -/
theorem PartialEquiv.exists_continuousOn_finite_zeros_dist_lt (hφ : ContinuousOn φ φ.source)
    (hφ' : ContinuousOn φ.symm φ.target) (hdim : finrank ℝ X ≤ finrank ℝ F) (hT : IsCompact T)
    (hTφ : T ⊆ φ.source) (hg : ContinuousOn g T) (hδ : 0 < δ) :
    ∃ h : B → F, ContinuousOn h φ.source ∧ {x ∈ T | h x = 0}.Finite ∧
      ∀ x ∈ T, dist (h x) (g x) < δ := by
  obtain ⟨h, hh, hh₀, hhg⟩ := φ.exists_continuous_dist_comp_lt hφ hφ' hT hTφ hg
    (p := fun h ↦ {x ∈ φ '' T | h x = 0}.Finite) fun hC hg' ↦
      hg'.exists_continuous_finite_zeros_dist_lt hdim hC hδ
  have hφT : MapsTo φ {x ∈ T | h (φ x) = 0} {x ∈ φ '' T | h x = 0} :=
    fun x hx ↦ ⟨mem_image_of_mem φ hx.1, hx.2⟩
  exact ⟨h ∘ φ, hh.comp_continuousOn hφ,
    .of_injOn hφT (φ.injOn.mono fun x hx ↦ hTφ hx.1) hh₀, hhg⟩

end Chart

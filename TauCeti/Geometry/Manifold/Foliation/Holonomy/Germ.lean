/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Germ
public import TauCeti.Geometry.Manifold.Foliation.Homotopy
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Order.Filter.Germ

/-!
# Holonomy germs of leafwise paths

The holonomy germ `F.holonomyGerm ι₀ ι₁ γ z₀ z₁` of a path `γ` from a point `ι₀ z₀` to a point
`ι₁ z₁` is the germ at `z₀` of the endpoint map of a sliding of `γ` from `ι₀` to `ι₁` sending `z₀`
to `z₁` (`TauCeti.Foliation.IsSliding`); its value at `z₀` is `z₁`
(`TauCeti.Foliation.holonomyGerm_value`). On a manifold modelled on a finite-dimensional space
without boundary, with `1 ≤ n`, every sliding of `γ` to a transversal `ι₁` has this germ
(`TauCeti.Foliation.IsSliding.holonomyGerm_eq`), and every leafwise path from `ι₀ z₀`, for a map
`ι₀` continuous near `z₀`, to an interior point `ι₁ z₁` of a transversal has a sliding
(`TauCeti.Foliation.exists_isSliding_holonomyGerm_eq`).

The holonomy germ is functorial. Write `hol(γ)` for the holonomy germ of `γ` between transversals,
at interior points of the transversals.

* The constant path at a point of a transversal has the identity germ
  (`TauCeti.Foliation.holonomyGerm_const`).
* The concatenation of two paths has the composite germ, `hol(γ₂ · γ₁) = hol(γ₂) ∘ hol(γ₁)`, where
  `γ₂ · γ₁` runs through `γ₁` first (`TauCeti.Foliation.holonomyGerm_curveConcatIcc`).
* The reverse of a path has the inverse germ: `hol(γ⁻¹) ∘ hol(γ)` and `hol(γ) ∘ hol(γ⁻¹)` are
  identity germs (`TauCeti.Foliation.holonomyGerm_reverse_compTendsto'_holonomyGerm`,
  `TauCeti.Foliation.holonomyGerm_compTendsto'_holonomyGerm_reverse`).
* The holonomy germ only depends on the leafwise homotopy class of the path
  (`TauCeti.Foliation.holonomyGerm_eq_of_isLeafwiseHomotopy`) and does not change under
  reparametrization (`TauCeti.Foliation.holonomyGerm_comp`).

Holonomy germs change by plaque projections when the transversals change. For a leafwise path
contained in a `C^m` foliation chart (`m ≠ 0`)—in particular, for the constant path at a point
`x = ι₀ z₀ = ι₁ z₁` in the chart—the holonomy germ is the germ of the plaque projection: of any
map, continuous at the base point `z₀` and sending `z₀` to `z₁`, which sends a point of the first
transversal to a point of the second in the same plaque of the chart
(`TauCeti.Foliation.holonomyGerm_eq_of_snd_eq`,
`TauCeti.Foliation.holonomyGerm_const_eq_of_snd_eq`). Composing with these germs
changes the transversal at the start or at the end of a path
(`TauCeti.Foliation.holonomyGerm_eq_compTendsto'_holonomyGerm_const`,
`TauCeti.Foliation.holonomyGerm_eq_holonomyGerm_const_compTendsto'`), so the holonomy germs of one
path between different transversals are conjugate by plaque projections. In particular, whether two
paths have the same holonomy germ does not depend on the starting transversal
(`TauCeti.Foliation.holonomyGerm_eq_of_holonomyGerm_eq`), and between interior points of
transversals it holds exactly when the loop running through the first path and then through the
second in reverse has the identity holonomy germ
(`TauCeti.Foliation.holonomyGerm_eq_iff_holonomyGerm_curveConcatIcc_reverse_eq_id`).

For the lines of slope `θ` in `ℝ²`, the holonomy germ of the leaf segment from the vertical axis to
the line `{1} × ℝ` is the germ of the translation `v ↦ v + θ`
(`TauCeti.Foliation.holonomyGerm_slope`).

## Main definitions

* `TauCeti.Foliation.holonomyGerm F ι₀ ι₁ γ z₀ z₁`: the holonomy germ at `z₀` of the path `γ` from
  `ι₀` to `ι₁`, ending at `z₁`.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2;
  arXiv:math/0504095v2, p. 8.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Manifold Topology

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}
  {N₀ : Type*} [TopologicalSpace N₀] {ι₀ : N₀ → M} {z₀ : N₀}
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ G₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] {ι₁ : N₁ → M} {z₁ : N₁}
  {γ : ℝ → M}

omit [TopologicalSpace N₁] in
variable (F) in
/-- The holonomy germ of a path `γ` from `ι₀` to `ι₁`, based at `z₀` and ending at `z₁`: the germ
at `z₀` of the endpoint map of a sliding of `γ` from `ι₀` to `ι₁` that sends `z₀` to `z₁`, if there
is one, and the germ of the constant map at `z₁` otherwise. On a manifold modelled on a
finite-dimensional space without boundary, with `1 ≤ n`, it does not depend on the sliding when
`ι₁` is a transversal (`TauCeti.Foliation.IsSliding.holonomyGerm_eq`). -/
def holonomyGerm (ι₀ : N₀ → M) (ι₁ : N₁ → M) (γ : ℝ → M) (z₀ : N₀) (z₁ : N₁) :
    Germ (𝓝 z₀) N₁ :=
  open Classical in
  if hs : ∃ h : N₀ → N₁, h z₀ = z₁ ∧ ∃ (U : Set N₀) (Γ : N₀ → ℝ → M),
      F.IsSliding ι₀ ι₁ γ z₀ U Γ h then
    (hs.choose : N₀ → N₁)
  else ((fun _ ↦ z₁ : N₀ → N₁) : Germ (𝓝 z₀) N₁)

omit [TopologicalSpace N₁] in
/-- The holonomy germ of a path ending at `z₁` takes the value `z₁` at the base point. -/
@[simp]
theorem holonomyGerm_value : (F.holonomyGerm ι₀ ι₁ γ z₀ z₁).value = z₁ := by
  rw [holonomyGerm]
  split_ifs with hs <;> rw [Germ.value_ofFun]
  exact hs.choose_spec.1

/-- **The holonomy germ is the germ of any sliding.** On a manifold modelled on a
finite-dimensional space without boundary, the endpoint map of a sliding of a path to a
transversal has the holonomy germ of the path as its germ at the base point. -/
theorem IsSliding.holonomyGerm_eq [FiniteDimensional ℝ E] [I.Boundaryless] {U : Set N₀}
    {Γ : N₀ → ℝ → M} {h : N₀ → N₁} (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hn : 1 ≤ n) {m : ℕ∞ω}
    (hι₁ : F.IsTransversal J₁ m ι₁) (hm : m ≠ 0) :
    F.holonomyGerm ι₀ ι₁ γ z₀ (h z₀) = h := by
  have hex : ∃ h' : N₀ → N₁, h' z₀ = h z₀ ∧ ∃ (U : Set N₀) (Γ : N₀ → ℝ → M),
      F.IsSliding ι₀ ι₁ γ z₀ U Γ h' := ⟨h, rfl, U, Γ, hs⟩
  rw [holonomyGerm, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, _, _, hs'⟩ := hex.choose_spec
  exact hs'.germ_eq_of_isSliding hs hn hι₁ hm

/-- **Existence of holonomy germs.** On a manifold modelled on a finite-dimensional space without
boundary, a leafwise path from a point `ι₀ z₀` of a map `ι₀` continuous near `z₀` to an interior
point `ι₁ z₁` of a transversal has a sliding from `ι₀` to `ι₁` sending `z₀` to `z₁`, whose endpoint
map represents the holonomy germ of the path. -/
theorem exists_isSliding_holonomyGerm_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₁ 1 N₁] (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁)
    (hγ₁ : γ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    ∃ (U : Set N₀) (Γ : N₀ → ℝ → M) (h : N₀ → N₁), F.IsSliding ι₀ ι₁ γ z₀ U Γ h ∧ h z₀ = z₁ ∧
      F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = h := by
  obtain ⟨U, Γ, h, hs, rfl⟩ := exists_isSliding hn hγ h₀ hγ₀ hι₁ hγ₁ hz₁
  exact ⟨U, Γ, h, hs, rfl, hs.holonomyGerm_eq hn hι₁ one_ne_zero⟩

/-- When `ι₁` is an inducing map, for instance a transversal, the holonomy germ of a path ending at
`z₁` tends to `z₁`, so it can be composed with holonomy germs based at `z₁`. -/
theorem tendsto_holonomyGerm (hι₁ : IsInducing ι₁) :
    (F.holonomyGerm ι₀ ι₁ γ z₀ z₁).Tendsto (𝓝 z₁) := by
  rw [holonomyGerm]
  split_ifs with hs
  · obtain ⟨hz, U, Γ, hs⟩ := hs.choose_spec
    have := ((hs.continuousOn hι₁).continuousAt (hs.isOpen.mem_nhds hs.mem)).tendsto
    rw [hz] at this
    exact Germ.coe_tendsto.2 this
  · exact Germ.coe_tendsto.2 tendsto_const_nhds

omit [TopologicalSpace N₁] in
/-- The holonomy germ of a path only depends on the path on `[0, 1]`. -/
theorem holonomyGerm_congr_path {γ' : ℝ → M} (hγ : EqOn γ γ' (Icc 0 1)) :
    F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ' z₀ z₁ := by
  have heq : F.IsSliding ι₀ ι₁ γ z₀ = F.IsSliding ι₀ ι₁ γ' z₀ := by
    funext U Γ h
    exact propext ⟨fun hs ↦ hs.congr_path hγ, fun hs ↦ hs.congr_path hγ.symm⟩
  rw [holonomyGerm, holonomyGerm, heq]

/-- **The holonomy of a constant path is the identity.** On a manifold modelled on a
finite-dimensional space without boundary, the constant path at a point `ι z` of a transversal `ι`
has the identity germ as its holonomy germ from `ι` to itself. -/
theorem holonomyGerm_const [FiniteDimensional ℝ E] [I.Boundaryless] (hn : 1 ≤ n) {m : ℕ∞ω}
    (hι : F.IsTransversal J₁ m ι₁) (hm : m ≠ 0) (z : N₁) :
    F.holonomyGerm ι₁ ι₁ (fun _ ↦ ι₁ z) z z = (id : N₁ → N₁) :=
  (isSliding_const F hι.continuous z).holonomyGerm_eq hn hι hm

/-- **Leafwise homotopy invariance of holonomy germs.** On a manifold modelled on a
finite-dimensional space without boundary, leafwise homotopic paths from a point `ι₀ z₀` of a map
`ι₀` continuous near `z₀` to an interior point `ι₁ z₁` of a transversal have the same holonomy
germ. -/
theorem holonomyGerm_eq_of_isLeafwiseHomotopy [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₁ 1 N₁] {Ψ : ℝ → ℝ → M} {γ' : ℝ → M} (hn : 1 ≤ n)
    (hΨ : F.IsLeafwiseHomotopy Ψ γ γ') (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z)
    (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁) (hγ₁ : γ 1 = ι₁ z₁)
    (hz₁ : J₁.IsInteriorPoint z₁) :
    F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ' z₀ z₁ := by
  obtain ⟨U, Γ, h, hs, rfl, he⟩ :=
    exists_isSliding_holonomyGerm_eq hn hΨ.isLeafwisePath_left h₀ hγ₀ hι₁ hγ₁ hz₁
  obtain ⟨V, Δ, g, hs', -, he'⟩ := exists_isSliding_holonomyGerm_eq hn hΨ.isLeafwisePath_right h₀
    (hΨ.path_zero_eq.trans hγ₀) hι₁ (hΨ.path_one_eq.trans hγ₁) hz₁
  rw [he, he']
  exact hs.germ_eq_of_isLeafwiseHomotopy hn hΨ hs' hι₁ one_ne_zero hz₁

/-- **Reparametrization invariance of holonomy germs.** On a manifold modelled on a
finite-dimensional space without boundary, let `γ` be a leafwise path from a point `ι₀ z₀` of a map
`ι₀` continuous near `z₀` to an interior point `ι₁ z₁` of a transversal, and let `φ` be `C¹` on
`[0, 1]`, map `[0, 1]` into itself and fix `0` and `1`. Then `γ ∘ φ` has the holonomy germ of
`γ`. -/
theorem holonomyGerm_comp [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold J₁ 1 N₁]
    (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ) (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z)
    (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁) (hγ₁ : γ 1 = ι₁ z₁)
    (hz₁ : J₁.IsInteriorPoint z₁) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1))
    (hmaps : MapsTo φ (Icc 0 1) (Icc 0 1)) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) :
    F.holonomyGerm ι₀ ι₁ (γ ∘ φ) z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ z₀ z₁ := by
  obtain ⟨U, Γ, h, hs, rfl, he⟩ := exists_isSliding_holonomyGerm_eq hn hγ h₀ hγ₀ hι₁ hγ₁ hz₁
  rw [he, (hs.comp hφ hmaps hφ₀ hφ₁).holonomyGerm_eq hn hι₁ one_ne_zero]

/-- Prepending the constant path at the starting point does not change the holonomy germ. -/
theorem holonomyGerm_curveConcatIcc_const_left [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₁ 1 N₁] (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁)
    (hγ₁ : γ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    F.holonomyGerm ι₀ ι₁ (curveConcatIcc (fun _ ↦ γ 0) γ) z₀ z₁ =
      F.holonomyGerm ι₀ ι₁ γ z₀ z₁ := by
  rw [curveConcatIcc_const_left]
  refine holonomyGerm_comp hn hγ h₀ hγ₀ hι₁ hγ₁ hz₁
    (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
    (fun _ _ ↦ Real.smoothTransition.mem_Icc _) ?_ ?_
  · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  · exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- Appending the constant path at the end point does not change the holonomy germ. -/
theorem holonomyGerm_curveConcatIcc_const_right [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₁ 1 N₁] (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁)
    (hγ₁ : γ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    F.holonomyGerm ι₀ ι₁ (curveConcatIcc γ fun _ ↦ γ 1) z₀ z₁ =
      F.holonomyGerm ι₀ ι₁ γ z₀ z₁ := by
  rw [curveConcatIcc_const_right]
  refine holonomyGerm_comp hn hγ h₀ hγ₀ hι₁ hγ₁ hz₁
    (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
    (fun _ _ ↦ Real.smoothTransition.mem_Icc _) ?_ ?_
  · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  · exact Real.smoothTransition.one_of_one_le (by norm_num)

variable {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ G₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] {ι₂ : N₂ → M} {z₂ : N₂}
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ G₀ H₀} [ChartedSpace H₀ N₀]

/-- **Functoriality of holonomy germs.** On a manifold modelled on a finite-dimensional space
without boundary, let `γ₁` be a leafwise path from a point `ι₀ z₀` of a map `ι₀` continuous near
`z₀` to an interior point `ι₁ z₁` of a transversal, and `γ₂` a leafwise path from `ι₁ z₁` to an
interior point `ι₂ z₂` of a transversal. Then the concatenation `γ₂ · γ₁` of `γ₁` and `γ₂`, running
through `γ₁` first, has the composite holonomy germ, `hol(γ₂ · γ₁) = hol(γ₂) ∘ hol(γ₁)`. -/
theorem holonomyGerm_curveConcatIcc [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold J₁ 1 N₁]
    [IsManifold J₂ 1 N₂] {γ₁ γ₂ : ℝ → M} (hn : 1 ≤ n) (hγ₁ : F.IsLeafwisePath γ₁)
    (hγ₂ : F.IsLeafwisePath γ₂) (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₁₀ : γ₁ 0 = ι₀ z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hγ₁₁ : γ₁ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁)
    (hι₂ : F.IsTransversal J₂ 1 ι₂) (hγ₂₀ : γ₂ 0 = ι₁ z₁) (hγ₂₁ : γ₂ 1 = ι₂ z₂)
    (hz₂ : J₂.IsInteriorPoint z₂) :
    F.holonomyGerm ι₀ ι₂ (curveConcatIcc γ₁ γ₂) z₀ z₂ =
      (F.holonomyGerm ι₁ ι₂ γ₂ z₁ z₂).compTendsto' (F.holonomyGerm ι₀ ι₁ γ₁ z₀ z₁)
        (tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing) := by
  obtain ⟨U₁, Γ₁, h₁, hs₁, rfl, he₁⟩ :=
    exists_isSliding_holonomyGerm_eq hn hγ₁ h₀ hγ₁₀ hι₁ hγ₁₁ hz₁
  obtain ⟨U₂, Γ₂, h₂, hs₂, rfl, he₂⟩ := exists_isSliding_holonomyGerm_eq hn hγ₂
    (Eventually.of_forall fun _ ↦ hι₁.continuous.continuousAt) hγ₂₀ hι₂ hγ₂₁ hz₂
  have hs := hs₁.trans hs₂ (hs₁.continuousOn hι₁.isSmoothEmbedding.isEmbedding.isInducing)
  simp only [he₁, he₂, Germ.coe_compTendsto', Germ.map_coe]
  exact hs.holonomyGerm_eq hn hι₂ one_ne_zero

/-- **Change of the starting transversal.** On a manifold modelled on a finite-dimensional space
without boundary, let `γ` be a leafwise path from `x = ι₀ z₀ = ι₂ z₂` to an interior point `ι₁ z₁`
of a transversal, where `ι₀` is a transversal with `z₀` an interior point and `ι₂` is continuous
near `z₂`. Then the holonomy germ of `γ` from `ι₂` is that from `ι₀` composed with the holonomy germ
of the constant path at `x` from `ι₂` to `ι₀`, the plaque projection
(`TauCeti.Foliation.holonomyGerm_const_eq_of_snd_eq`). -/
theorem holonomyGerm_eq_compTendsto'_holonomyGerm_const [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₀ 1 N₀] [IsManifold J₁ 1 N₁] (hn : 1 ≤ n)
    (hγ : F.IsLeafwisePath γ) (hι₀ : F.IsTransversal J₀ 1 ι₀) (hγ₀ : γ 0 = ι₀ z₀)
    (hz₀ : J₀.IsInteriorPoint z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁) (hγ₁ : γ 1 = ι₁ z₁)
    (hz₁ : J₁.IsInteriorPoint z₁) (h₂ : ∀ᶠ z in 𝓝 z₂, ContinuousAt ι₂ z) (hγ₂ : γ 0 = ι₂ z₂) :
    F.holonomyGerm ι₂ ι₁ γ z₂ z₁ =
      (F.holonomyGerm ι₀ ι₁ γ z₀ z₁).compTendsto' (F.holonomyGerm ι₂ ι₀ (fun _ ↦ γ 0) z₂ z₀)
        (tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing) := by
  rw [← holonomyGerm_curveConcatIcc hn (isLeafwisePath_const F _) hγ h₂ hγ₂ hι₀ hγ₀ hz₀ hι₁ hγ₀ hγ₁
    hz₁, holonomyGerm_curveConcatIcc_const_left hn hγ h₂ hγ₂ hι₁ hγ₁ hz₁]

/-- **Change of the ending transversal.** On a manifold modelled on a finite-dimensional space
without boundary, let `γ` be a leafwise path from a point `ι₀ z₀` of a map `ι₀` continuous near
`z₀` to `y = ι₁ z₁ = ι₂ z₂`, where `z₁` and `z₂` are interior points of transversals `ι₁` and `ι₂`.
Then the holonomy germ of `γ` to `ι₂` is that to `ι₁` followed by the holonomy germ of the constant
path at `y` from `ι₁` to `ι₂`, the plaque projection
(`TauCeti.Foliation.holonomyGerm_const_eq_of_snd_eq`). -/
theorem holonomyGerm_eq_holonomyGerm_const_compTendsto' [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₁ 1 N₁] [IsManifold J₂ 1 N₂] (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁)
    (hγ₁ : γ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) (hι₂ : F.IsTransversal J₂ 1 ι₂)
    (hγ₂ : γ 1 = ι₂ z₂) (hz₂ : J₂.IsInteriorPoint z₂) :
    F.holonomyGerm ι₀ ι₂ γ z₀ z₂ =
      (F.holonomyGerm ι₁ ι₂ (fun _ ↦ γ 1) z₁ z₂).compTendsto' (F.holonomyGerm ι₀ ι₁ γ z₀ z₁)
        (tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing) := by
  rw [← holonomyGerm_curveConcatIcc hn hγ (isLeafwisePath_const F _) h₀ hγ₀ hι₁ hγ₁ hz₁ hι₂ hγ₁ hγ₂
    hz₂, holonomyGerm_curveConcatIcc_const_right hn hγ h₀ hγ₀ hι₂ hγ₂ hz₂]

/-- Let `Γ` slide `γ` from `ι₀` to `ι₁` with endpoint map `h`, and `Δ` slide the reverse of `γ`
back from `ι₁` to the transversal `ι₀` with endpoint map `g`, based at `h z₀`. Then `g ∘ h` has the
germ of the identity at `z₀`. -/
private theorem IsSliding.germ_comp_eq_id [FiniteDimensional ℝ E] [I.Boundaryless]
    {U : Set N₀} {Γ : N₀ → ℝ → M}
    {h : N₀ → N₁} {V : Set N₁} {Δ : N₁ → ℝ → M} {g : N₁ → N₀} (hn : 1 ≤ n)
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hs' : F.IsSliding ι₁ ι₀ (fun t ↦ γ (1 - t)) (h z₀) V Δ g)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hι₁ : IsInducing ι₁) :
    ((g ∘ h : N₀ → N₀) : Germ (𝓝 z₀) N₀) = (id : N₀ → N₀) :=
  (hs.trans hs' (hs.continuousOn hι₁)).germ_eq_of_isSliding hs.curveConcatIcc_reverse hn hι₀
    one_ne_zero

/-- **Holonomy of the reverse path, first composite.** On a manifold modelled on a
finite-dimensional space without boundary, let `γ` be a leafwise path from an interior point
`ι₀ z₀` of a transversal to an interior point `ι₁ z₁` of a transversal. Then the holonomy germ of
the reverse of `γ` composed after that of `γ` is the identity germ at `z₀`. -/
theorem holonomyGerm_reverse_compTendsto'_holonomyGerm [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₀ 1 N₀] [IsManifold J₁ 1 N₁] (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hγ₀ : γ 0 = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hγ₁ : γ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    (F.holonomyGerm ι₁ ι₀ (fun t ↦ γ (1 - t)) z₁ z₀).compTendsto'
        (F.holonomyGerm ι₀ ι₁ γ z₀ z₁)
        (tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing) = (id : N₀ → N₀) := by
  obtain ⟨U, Γ, h, hs, rfl, he⟩ := exists_isSliding_holonomyGerm_eq hn hγ
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hγ₀ hι₁ hγ₁ hz₁
  obtain ⟨V, Δ, g, hs', -, he'⟩ := exists_isSliding_holonomyGerm_eq hn hγ.reverse
    (Eventually.of_forall fun _ ↦ hι₁.continuous.continuousAt) (by rw [sub_zero, hγ₁]) hι₀
    (by rw [sub_self, hγ₀]) hz₀
  simp only [he, he', Germ.coe_compTendsto', Germ.map_coe]
  exact hs.germ_comp_eq_id hn hs' hι₀ hι₁.isSmoothEmbedding.isEmbedding.isInducing

/-- **Holonomy of the reverse path, second composite.** On a manifold modelled on a
finite-dimensional space without boundary, let `γ` be a leafwise path from an interior point
`ι₀ z₀` of a transversal to an interior point `ι₁ z₁` of a transversal. Then the holonomy germ of
`γ` composed after that of the reverse of `γ` is the identity germ at `z₁`. -/
theorem holonomyGerm_compTendsto'_holonomyGerm_reverse [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₀ 1 N₀] [IsManifold J₁ 1 N₁] (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hγ₀ : γ 0 = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hγ₁ : γ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    (F.holonomyGerm ι₀ ι₁ γ z₀ z₁).compTendsto'
        (F.holonomyGerm ι₁ ι₀ (fun t ↦ γ (1 - t)) z₁ z₀)
        (tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing) = (id : N₁ → N₁) := by
  obtain ⟨U, Γ, h, hs, rfl, he⟩ := exists_isSliding_holonomyGerm_eq hn hγ
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hγ₀ hι₁ hγ₁ hz₁
  obtain ⟨V, Δ, g, hs', hg, he'⟩ := exists_isSliding_holonomyGerm_eq hn hγ.reverse
    (Eventually.of_forall fun _ ↦ hι₁.continuous.continuousAt) (by rw [sub_zero, hγ₁]) hι₀
    (by rw [sub_self, hγ₀]) hz₀
  simp only [he, he', Germ.coe_compTendsto', Germ.map_coe]
  -- The reverse of the reverse of `γ` is `γ`, which slides back with endpoint map `h`.
  have hs'' : F.IsSliding ι₀ ι₁ (fun t ↦ γ (1 - (1 - t))) (g (h z₀)) U Γ h := by
    rw [hg]
    exact hs.congr_path fun t _ ↦ by rw [sub_sub_cancel]
  exact hs'.germ_comp_eq_id hn hs'' hι₁ hι₀.isSmoothEmbedding.isEmbedding.isInducing

/-- **Equal holonomy germs and loops.** On a manifold modelled on a finite-dimensional space
without boundary, let `γ` and `γ'` be leafwise paths from an interior point `ι₀ z₀` of a transversal
to an interior point `ι₁ z₁` of a transversal. Then `γ` and `γ'` have the same holonomy germ
exactly when the loop `curveConcatIcc γ (fun t ↦ γ' (1 - t))`, running through `γ` and then through
`γ'` in reverse, has the identity holonomy germ at `z₀`. -/
theorem holonomyGerm_eq_iff_holonomyGerm_curveConcatIcc_reverse_eq_id [FiniteDimensional ℝ E]
    [I.Boundaryless] [IsManifold J₀ 1 N₀] [IsManifold J₁ 1 N₁]
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hz₁ : J₁.IsInteriorPoint z₁)
    {γ' : ℝ → M} (hγ : F.IsLeafwisePath γ) (hγ' : F.IsLeafwisePath γ')
    (hγ₀ : γ 0 = ι₀ z₀) (hγ'₀ : γ' 0 = ι₀ z₀) (hγ₁ : γ 1 = ι₁ z₁) (hγ'₁ : γ' 1 = ι₁ z₁) :
    F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ' z₀ z₁ ↔
      F.holonomyGerm ι₀ ι₀ (curveConcatIcc γ fun t ↦ γ' (1 - t)) z₀ z₀ = (id : N₀ → N₀) := by
  rw [holonomyGerm_curveConcatIcc F.one_le hγ hγ'.reverse
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hγ₀ hι₁ hγ₁ hz₁ hι₀
    (by rw [sub_zero, hγ'₁]) (by rw [sub_self, hγ'₀]) hz₀]
  constructor
  · intro heq
    exact (Germ.compTendsto'_congr_right _ heq _ _).trans
      (holonomyGerm_reverse_compTendsto'_holonomyGerm F.one_le hγ' hι₀ hγ'₀ hz₀ hι₁ hγ'₁ hz₁)
  · intro hcomp
    exact (Germ.eq_of_compTendsto'_eq_id
      (tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing)
      (tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing)
      (holonomyGerm_compTendsto'_holonomyGerm_reverse F.one_le hγ' hι₀ hγ'₀ hz₀ hι₁ hγ'₁ hz₁)
      hcomp).symm

/-- **Equality of holonomy germs does not depend on the starting transversal.** On a manifold
modelled on a finite-dimensional space without boundary, let `γ` and `γ'` be leafwise paths from
`x = ι₀ z₀ = ι₂ z₂` to an interior point `ι₁ z₁` of a transversal, where `ι₀` is a transversal with
`z₀` an interior point and `ι₂` is merely continuous near `z₂`. If `γ` and `γ'` have the same
holonomy germ from `ι₀`, then they have the same holonomy germ from `ι₂`. -/
theorem holonomyGerm_eq_of_holonomyGerm_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₀ 1 N₀] [IsManifold J₁ 1 N₁]
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hz₁ : J₁.IsInteriorPoint z₁)
    (h₂ : ∀ᶠ z in 𝓝 z₂, ContinuousAt ι₂ z) {γ' : ℝ → M}
    (hγ : F.IsLeafwisePath γ) (hγ' : F.IsLeafwisePath γ')
    (hγ₀ : γ 0 = ι₀ z₀) (hγ'₀ : γ' 0 = ι₀ z₀) (hγ₁ : γ 1 = ι₁ z₁) (hγ'₁ : γ' 1 = ι₁ z₁)
    (hγ₂ : γ 0 = ι₂ z₂)
    (heq : F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ' z₀ z₁) :
    F.holonomyGerm ι₂ ι₁ γ z₂ z₁ = F.holonomyGerm ι₂ ι₁ γ' z₂ z₁ := by
  have hc₀ : γ' 0 = γ 0 := hγ'₀.trans hγ₀.symm
  rw [holonomyGerm_eq_compTendsto'_holonomyGerm_const F.one_le hγ hι₀ hγ₀ hz₀ hι₁ hγ₁ hz₁ h₂ hγ₂,
    holonomyGerm_eq_compTendsto'_holonomyGerm_const F.one_le hγ' hι₀ hγ'₀ hz₀ hι₁ hγ'₁ hz₁ h₂
      (hc₀.trans hγ₂), heq, hc₀]

/-- **Holonomy of a leafwise path inside a foliation chart is a plaque projection.** On a manifold
modelled on a finite-dimensional space without boundary, let `γ` be a leafwise path from `ι₀ z₀`
to an interior point `ι₁ z₁` of a `C¹` transversal, with `ι₀` continuous near `z₀`, whose image on
`[0, 1]` lies in a `C^m` foliation chart `φ` (`m ≠ 0`). If a map `p`, continuous at `z₀` with
`p z₀ = z₁`, sends every point `z` near `z₀` to a point `ι₁ (p z)` in the plaque of `φ` through
`ι₀ z`, then `p` represents the holonomy germ of `γ` from `ι₀` to `ι₁`. -/
theorem holonomyGerm_eq_of_snd_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₁ 1 N₁] {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    (hγ : F.IsLeafwisePath γ) (hγφ : MapsTo γ (Icc 0 1) φ.source)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₀ : γ 0 = ι₀ z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hγ₁ : γ 1 = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁)
    {p : N₀ → N₁} (hp : ContinuousAt p z₀) (hp₀ : p z₀ = z₁)
    (hpe : ∀ᶠ z in 𝓝 z₀, (φ (ι₁ (p z))).2 = (φ (ι₀ z)).2) :
    F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = p := by
  obtain ⟨U, Γ, h, hs, rfl, he⟩ :=
    exists_isSliding_holonomyGerm_eq F.one_le hγ h₀ hγ₀ hι₁ hγ₁ hz₁
  rw [he]
  have := hι₁.finiteDimensional one_ne_zero (h z₀)
  refine hφ.germ_eq_of_eventually_snd_eq hm hι₁ one_ne_zero
    ((hs.continuousOn hι₁.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
      (hs.isOpen.mem_nhds hs.mem)) hp hp₀.symm (hγ₁ ▸ hγφ (right_mem_Icc.2 zero_le_one)) ?_
  -- For parameters near `z₀`, the slid paths stay in `φ`, hence each lies in a single plaque.
  have hK := hs.eventually_forall_mem isCompact_Icc subset_rfl φ.open_source hγφ
  filter_upwards [hpe, hK, hs.isOpen.mem_nhds hs.mem] with z hz hzK hzU
  have hsnd := hφ.snd_eq_of_isLeafwisePath hm (hs.isLeafwisePath z hzU) subset_rfl
    (fun t ht ↦ hzK t ht) zero_le_one
  rw [hs.apply_zero z hzU, hs.apply_one z hzU] at hsnd
  rw [hz, hsnd]

/-- **Holonomy of a constant path between two transversals is a plaque projection.** On a manifold
modelled on a finite-dimensional space without boundary, let `x = ι₀ z₀ = ι₁ z₁` lie in a `C^m`
foliation chart `φ` (`m ≠ 0`), with `ι₀` continuous near `z₀` and `z₁` an interior point of a
transversal `ι₁`. If a map `p`, continuous at `z₀` with `p z₀ = z₁`, sends every point `z` near
`z₀` to a point `ι₁ (p z)` in the plaque of `φ` through `ι₀ z`, then `p` represents the holonomy
germ of the constant path at `x` from `ι₀` to `ι₁`. -/
theorem holonomyGerm_const_eq_of_snd_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J₁ 1 N₁] {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hι₁ : F.IsTransversal J₁ 1 ι₁)
    (hz₁ : J₁.IsInteriorPoint z₁) (hx : ι₀ z₀ = ι₁ z₁) (hxφ : ι₀ z₀ ∈ φ.source) {p : N₀ → N₁}
    (hp : ContinuousAt p z₀) (hp₀ : p z₀ = z₁)
    (hpe : ∀ᶠ z in 𝓝 z₀, (φ (ι₁ (p z))).2 = (φ (ι₀ z)).2) :
    F.holonomyGerm ι₀ ι₁ (fun _ ↦ ι₀ z₀) z₀ z₁ = p :=
  holonomyGerm_eq_of_snd_eq hφ hm (isLeafwisePath_const F _) (fun _ _ ↦ hxφ) h₀ rfl hι₁ hx hz₁
    hp hp₀ hpe

/-- **Holonomy of the lines of slope `θ`.** On `ℝ²` foliated by the lines of slope `θ`, the holonomy
germ of the leaf segment `t ↦ (t, v₀ + θ t)` from the vertical axis `{0} × ℝ` to the line
`{1} × ℝ` is the germ of the translation `v ↦ v + θ`. -/
theorem holonomyGerm_slope (hn : 1 ≤ n) (θ v₀ : ℝ) :
    (ofSubmodule (Submodule.span ℝ {((1 : ℝ), θ)}) hn).holonomyGerm (fun v : ℝ ↦ ((0 : ℝ), v))
      (fun v : ℝ ↦ ((1 : ℝ), v)) (fun t ↦ (t, v₀ + θ * t)) v₀ (v₀ + θ) =
      fun v : ℝ ↦ v + θ :=
  (isSliding_slope hn θ v₀).holonomyGerm_eq hn (isTransversal_slope hn θ 1 (m := 1)) one_ne_zero

end TauCeti.Foliation

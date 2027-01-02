/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
import TauCeti.Analysis.LocallyConvex.Barrelled.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Topology.Algebra.Group.Baire

/-!
# Continuity of the composition of pseudodifferential operators

Let `M` be a manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact. The classical
pseudodifferential operators of order `m` on `M` are properly supported, and carry the topology of
the localized coefficient and remainder seminorms
(`TauCeti.classicalPseudodifferentialOperators.instTopologicalSpace`). This file studies the
continuity of the composition `(P, Q) ↦ P ∘ Q`, from operators of orders `m` and `m'` to those of
order `m + m'`.

For a compactly supported smooth function `h`, the map `(P, Q) ↦ P h Q` is jointly continuous
(`TauCeti.classicalPseudodifferentialOperators.continuous_comp_mulLeft_comp`). Composition itself is
continuous in each variable
(`TauCeti.classicalPseudodifferentialOperators.continuous_const_comp` and
`TauCeti.classicalPseudodifferentialOperators.continuous_comp_const`). If `P y → P₀` and `Q y → Q₀`
along a filter, then `P y ∘ Q y → P₀ ∘ Q₀` as soon as one of the two families is properly supported
uniformly in `y`: over each compact set, the outputs of the `P y` depend only on the inputs on one
compact set (`TauCeti.classicalPseudodifferentialOperators.tendsto_comp_of_eventually_eqOn`), or the
`Q y` send the functions supported in each compact set to functions supported in one compact set
(`TauCeti.classicalPseudodifferentialOperators.tendsto_comp_of_eventually_tsupport_subset`).

On a noncompact manifold some condition on the supports is needed, because the topology does not
control the supports of the kernels. For instance, let `a` and `b` be nonzero test functions on
`ℝⁿ`, and let `b_k` be the translates of `b` by vectors tending to infinity. The smoothing operators
`P_k u = (∫ b_k u) a` and `Q_k u = (∫ a u) b_k` tend to zero, since every compression to a compact
set vanishes for large `k`, but `P_k (Q_k u) = (∫ b²) (∫ a u) a` does not depend on `k`.

## The argument

For compactly supported `f` and `g`, the localized operator `f P g` is a finite sum of chart
quantizations of symbols depending continuously on `P`. So the localized composite
`f P h Q g` is a bilinear function of finitely many classical symbols. These form Fréchet spaces, so
it is enough to prove continuity in each variable, and by the closed graph theorem
(`TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_continuous_apply`) it is enough
to test it on the values of the operators at functions and points. In the variable `P` this is the
continuity of `P ↦ (P u)(x)`. In the variable `Q` it is the statement that a fixed operator `P`
sends a linear family `T a` of smooth functions, whose values depend continuously on a parameter `a`
in a Fréchet space, to a family with the same property
(`TauCeti.continuous_apply_comp_of_mem_classicalPseudodifferentialOperators`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.Continuity`).

The version for operators between vector bundles is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Composition`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorems 18.1.8
  and 18.1.23.
* W. Rudin, *Functional Analysis*, 2nd ed., Theorems 2.15 and 2.17 (the closed graph theorem and
  separately continuous bilinear maps).
-/

public section

noncomputable section

universe u

open Filter Set TauCeti Topology
open scoped ContDiff Manifold

variable {n : ℕ} {m m' : ℝ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

namespace TauCeti.classicalPseudodifferentialOperators

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n]

/-! ### Composition through a compactly supported function -/

/-- For compactly supported `f` and `g`, the map `P ↦ f P g` factors through finitely many classical
symbols: it is `S ∘ L` for continuous linear maps `L` and `S`. The operators `S a` have outputs
supported in the support of `f`, and all their values depend continuously on `a`. -/
private theorem exists_forall_apply_eq_mulLeft_comp_comp_mulLeft
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    ∃ (ι : Type u) (_ : Fintype ι)
      (L : classicalPseudodifferentialOperators (n := n) (M := M) m →L[ℂ]
        (ι → ClassicalSymbol n ℂ ℂ m))
      (S : (ι → ClassicalSymbol n ℂ ℂ m) →L[ℂ]
        classicalPseudodifferentialOperators (n := n) (M := M) m),
      (∀ P, (S (L P)).val = LinearMap.mulLeft ℂ f ∘ₗ P.val ∘ₗ LinearMap.mulLeft ℂ g) ∧
      (∀ a u, tsupport ((S a).val u) ⊆ tsupport f) ∧
      ∀ u x, Continuous fun a ↦ (S a).val u x := by
  obtain ⟨ι, _, e, he, φ, ψ, φ₁, ψ₁, h⟩ :=
    exists_forall_mulLeft_comp_comp_mulLeft_eq_sum_chartQuantization (m := m) hf hg
  let R : (ι → ClassicalSymbol n ℂ ℂ m) →L[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) m :=
    ∑ i, ((e i).chartQuantizationCLM (he i) (φ₁ i) (ψ₁ i)).comp (.proj i)
  have hR (a) : (R a).val = ∑ i, (e i).chartQuantization (he i) (φ₁ i) (ψ₁ i) (a i) := by
    simp [R]
  let S : (ι → ClassicalSymbol n ℂ ℂ m) →L[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) m :=
    { toFun a := ⟨_, mulLeft_comp_mem_classicalPseudodifferentialOperators
        (comp_mulLeft_mem_classicalPseudodifferentialOperators (R a).property g) f⟩
      map_add' a b := Subtype.ext <| by
        simp [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' c a := Subtype.ext <| by
        simp [LinearMap.smul_comp, LinearMap.comp_smul]
      cont := (continuous_mulLeft_comp f).comp ((continuous_comp_mulLeft g).comp R.continuous) }
  have hS (a u) : (S a).val u =
      f * ∑ i, (e i).chartQuantization (he i) (φ₁ i) (ψ₁ i) (a i) (g * u) := by
    simp [S, hR, Finset.mul_sum]
  refine ⟨ι, inferInstance, .pi fun i ↦ ⟨(e i).chartCompressionSymbol (he i) (φ i) (ψ i),
    continuous_chartCompressionSymbol _ _ _⟩, S, fun P ↦ ?_, fun a u ↦ ?_, fun u x ↦ ?_⟩
  · refine LinearMap.ext fun u ↦ ?_
    rw [hS, h P]
    simp [Finset.mul_sum]
  · rw [hS]
    exact tsupport_mul_subset_left
  · simp only [hS, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
    exact (continuous_finsetSum _ fun i _ ↦ ((e i).continuous_chartQuantization_apply (he i) _ _ _
      _).comp (continuous_apply i)).const_mul _

/-- **Composition through a compactly supported function is jointly continuous.** On a manifold
modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, let `h` be a compactly supported smooth
function. For classical pseudodifferential operators `P` and `Q` of orders `m` and `m'`, the
operator `P h Q` of order `m + m'` depends jointly continuously on `P` and `Q`. -/
theorem continuous_comp_mulLeft_comp {h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hh : HasCompactSupport h) :
    Continuous fun R : classicalPseudodifferentialOperators (n := n) (M := M) m ×
        classicalPseudodifferentialOperators (n := n) (M := M) m' ↦
      (⟨R.1.val ∘ₗ LinearMap.mulLeft ℂ h ∘ₗ R.2.val,
        comp_mem_classicalPseudodifferentialOperators R.1.property
          (mulLeft_comp_mem_classicalPseudodifferentialOperators R.2.property h)⟩ :
          classicalPseudodifferentialOperators (n := n) (M := M) (m + m')) := by
  refine continuous_of_forall_isCompact fun K K' hK hK' ↦ ?_
  -- Between `K` and `K'`, `P h Q` is the composite of `f P θ` and `h Q g`, where `f`, `θ` and `g`
  -- are cutoffs around `K'`, the support of `h` and `K`.
  obtain ⟨f, hfc, hf⟩ :=
    hK'.exists_contMDiffMap_complex_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨θ, hθc, hθ⟩ :=
    hh.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨g, hgc, hg⟩ :=
    hK.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨ι, _, L, S, hS, -, -⟩ := exists_forall_apply_eq_mulLeft_comp_comp_mulLeft (m := m) hfc
    (ContMDiffMap.hasCompactSupport_ofReal.2 hθc)
  obtain ⟨κ, _, L', S', hS', hS's, hS'c⟩ :=
    exists_forall_apply_eq_mulLeft_comp_comp_mulLeft (m := m') hh
      (ContMDiffMap.hasCompactSupport_ofReal.2 hgc)
  let B : (ι → ClassicalSymbol n ℂ ℂ m) →ₗ[ℂ] (κ → ClassicalSymbol n ℂ ℂ m') →ₗ[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) (m + m') :=
    LinearMap.mk₂ ℂ (fun a b ↦ ⟨(S a).val ∘ₗ (S' b).val,
        comp_mem_classicalPseudodifferentialOperators (S a).property (S' b).property⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.add_comp]))
      (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.smul_comp]))
      (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.comp_add]))
      (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.comp_smul]))
  have hBab (a b u x) : (B a b).val u x = (S a).val ((S' b).val u) x := by simp [B]
  have : BaireSpace (ι → ClassicalSymbol n ℂ ℂ m) :=
    TauCeti.baireSpace_of_complete_isUniformAddGroup
  have hB : Continuous fun z : (ι → ClassicalSymbol n ℂ ℂ m) × (κ → ClassicalSymbol n ℂ ℂ m') ↦
      B z.1 z.2 :=
    LinearMap.continuous_uncurry_of_barrelledSpace (𝕜 := ℂ)
      (E := ι → ClassicalSymbol n ℂ ℂ m) (F := κ → ClassicalSymbol n ℂ ℂ m')
      (G := classicalPseudodifferentialOperators (n := n) (M := M) (m + m')) B
      (fun b ↦ continuous_of_forall_continuous_apply (B.flip b) fun u x ↦
        ((continuous_apply_of_hasCompactSupport
          (hh.of_isClosed_subset (isClosed_tsupport _) (hS's b u)) x).comp S.continuous).congr
            fun a ↦ by rw [LinearMap.flip_apply, hBab, Function.comp_apply])
      fun a ↦ continuous_of_forall_continuous_apply (B a) fun u x ↦
        (continuous_apply_comp_of_mem_classicalPseudodifferentialOperators (S a).property
          (T := LinearMap.applyₗ u ∘ₗ Submodule.subtype _ ∘ₗ S'.toLinearMap)
            (fun y ↦ by simpa using hS'c u y) x).congr fun b ↦ by simp [hBab]
  refine ⟨fun R ↦ B (L R.1) (L' R.2), hB.comp (L.continuous.prodMap L'.continuous),
    fun R u hu x hx ↦ ?_⟩
  have hgu : ContMDiffMap.ofReal g * u = u := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hg.self_of_nhdsSet y (hu (subset_tsupport _ hy))
  have hθh : ContMDiffMap.ofReal θ * h = h := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hθ.self_of_nhdsSet y (subset_tsupport _ hy)
  simp [B, hS, hS', hgu, ← mul_assoc, hθh, hf.self_of_nhdsSet x hx]

/-! ### Composition -/

/-- If, between any two compact sets, `P y ∘ Q y` and `P₀ ∘ Q₀` factor through one compactly
supported function, eventually in `y`, then `P y ∘ Q y` converges to `P₀ ∘ Q₀`. -/
private theorem tendsto_comp_of_forall_exists_hasCompactSupport {Y : Type*} {l : Filter Y}
    {P : Y → classicalPseudodifferentialOperators (n := n) (M := M) m}
    {P₀ : classicalPseudodifferentialOperators (n := n) (M := M) m}
    {Q : Y → classicalPseudodifferentialOperators (n := n) (M := M) m'}
    {Q₀ : classicalPseudodifferentialOperators (n := n) (M := M) m'}
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    (H : ∀ K K' : Set M, IsCompact K → IsCompact K' →
      ∃ h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport h ∧
        (∀ᶠ y in l, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport u ⊆ K →
          EqOn ((P y).val ((Q y).val u)) ((P y).val (h * (Q y).val u)) K') ∧
        ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport u ⊆ K →
          EqOn (P₀.val (Q₀.val u)) (P₀.val (h * Q₀.val u)) K') :
    Tendsto (fun y ↦ (⟨(P y).val ∘ₗ (Q y).val,
      comp_mem_classicalPseudodifferentialOperators (P y).property (Q y).property⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) (m + m'))) l
      (𝓝 ⟨P₀.val ∘ₗ Q₀.val,
        comp_mem_classicalPseudodifferentialOperators P₀.property Q₀.property⟩) :=
  tendsto_of_forall_isCompact fun K K' hK hK' ↦
    let ⟨_, hh, h₁, h₂⟩ := H K K' hK hK'
    ⟨_, _, ((continuous_comp_mulLeft_comp hh).tendsto (P₀, Q₀)).comp (hP.prodMk_nhds hQ), h₁, h₂⟩

/-- **Convergence of composites, with uniform proper support on the left.** Let `P y → P₀` and
`Q y → Q₀` be convergent families of classical pseudodifferential operators of orders `m` and `m'`
on a manifold modelled on `ℝⁿ`, `n ≠ 0`. Suppose that for every compact set `K` there is a compact
set `K'` such that eventually the outputs of `P y` over `K` depend only on the inputs on `K'`. Then
`P y ∘ Q y → P₀ ∘ Q₀` in the operators of order `m + m'`. -/
theorem tendsto_comp_of_eventually_eqOn {Y : Type*} {l : Filter Y}
    {P : Y → classicalPseudodifferentialOperators (n := n) (M := M) m}
    {P₀ : classicalPseudodifferentialOperators (n := n) (M := M) m}
    {Q : Y → classicalPseudodifferentialOperators (n := n) (M := M) m'}
    {Q₀ : classicalPseudodifferentialOperators (n := n) (M := M) m'}
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    (hK : ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      ∀ᶠ y in l, ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        EqOn u v K' → EqOn ((P y).val u) ((P y).val v) K) :
    Tendsto (fun y ↦ (⟨(P y).val ∘ₗ (Q y).val,
      comp_mem_classicalPseudodifferentialOperators (P y).property (Q y).property⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) (m + m'))) l
      (𝓝 ⟨P₀.val ∘ₗ Q₀.val,
        comp_mem_classicalPseudodifferentialOperators P₀.property Q₀.property⟩) := by
  refine tendsto_comp_of_forall_exists_hasCompactSupport hP hQ fun _ K' _ hK' ↦ ?_
  obtain ⟨K₁, hK₁, h₁⟩ := hK K' hK'
  obtain ⟨K₂, hK₂, h₂⟩ := (mem_classicalPseudodifferentialOperators_iff.1 P₀.property).1
    |>.exists_isCompact_forall_eqOn hK'
  obtain ⟨h, hhc, hh⟩ := (hK₁.union hK₂).exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  have hu (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : EqOn u (h * u) (K₁ ∪ K₂) :=
    fun x hx ↦ by simp [hh.self_of_nhdsSet x hx]
  exact ⟨h, hhc, h₁.mono fun y hy u _ ↦ hy _ _ ((hu _).mono subset_union_left),
    fun u _ ↦ h₂ _ _ ((hu _).mono subset_union_right)⟩

/-- **Convergence of composites, with uniform proper support on the right.** Let `P y → P₀` and
`Q y → Q₀` be convergent families of classical pseudodifferential operators of orders `m` and `m'`
on a manifold modelled on `ℝⁿ`, `n ≠ 0`. Suppose that for every compact set `K` there is a compact
set `K'` such that eventually `Q y` sends the functions supported in `K` to functions supported in
`K'`. Then `P y ∘ Q y → P₀ ∘ Q₀` in the operators of order `m + m'`. -/
theorem tendsto_comp_of_eventually_tsupport_subset {Y : Type*} {l : Filter Y}
    {P : Y → classicalPseudodifferentialOperators (n := n) (M := M) m}
    {P₀ : classicalPseudodifferentialOperators (n := n) (M := M) m}
    {Q : Y → classicalPseudodifferentialOperators (n := n) (M := M) m'}
    {Q₀ : classicalPseudodifferentialOperators (n := n) (M := M) m'}
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    (hK : ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      ∀ᶠ y in l, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        tsupport u ⊆ K → tsupport ((Q y).val u) ⊆ K') :
    Tendsto (fun y ↦ (⟨(P y).val ∘ₗ (Q y).val,
      comp_mem_classicalPseudodifferentialOperators (P y).property (Q y).property⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) (m + m'))) l
      (𝓝 ⟨P₀.val ∘ₗ Q₀.val,
        comp_mem_classicalPseudodifferentialOperators P₀.property Q₀.property⟩) := by
  refine tendsto_comp_of_forall_exists_hasCompactSupport hP hQ fun K _ hKc _ ↦ ?_
  obtain ⟨K₁, hK₁, h₁⟩ := hK K hKc
  obtain ⟨K₂, hK₂, h₂, -⟩ := isProperlySupported_iff.1
    (mem_classicalPseudodifferentialOperators_iff.1 Q₀.property).1 K hKc
  obtain ⟨h, hhc, hh⟩ := (hK₁.union hK₂).exists_contMDiffMap_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  have hu {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hu : tsupport u ⊆ K₁ ∪ K₂) :
      ContMDiffMap.ofReal h * u = u := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun x hx ↦ hh.self_of_nhdsSet x (hu (subset_tsupport _ hx))
  refine ⟨_, ContMDiffMap.hasCompactSupport_ofReal.2 hhc, h₁.mono fun y hy u huK ↦ ?_,
    fun u huK ↦ ?_⟩
  · rw [hu ((hy u huK).trans subset_union_left)]
    exact eqOn_refl _ _
  · rw [hu ((h₂ u huK).trans subset_union_right)]
    exact eqOn_refl _ _

/-- **Composition with a fixed operator on the left is continuous.** On a manifold modelled on `ℝⁿ`,
`n ≠ 0`, not necessarily compact, for a fixed classical pseudodifferential operator `P` of order `m`
the composite `P ∘ Q`, of order `m + m'`, depends continuously on the operator `Q` of order `m'`. -/
theorem continuous_const_comp (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
    Continuous fun Q : classicalPseudodifferentialOperators (n := n) (M := M) m' ↦
      (⟨P.val ∘ₗ Q.val, comp_mem_classicalPseudodifferentialOperators P.property Q.property⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) (m + m')) :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_comp_of_eventually_eqOn tendsto_const_nhds tendsto_id fun _ hK ↦
      let ⟨K', hK', h⟩ := (mem_classicalPseudodifferentialOperators_iff.1 P.property).1
        |>.exists_isCompact_forall_eqOn hK
      ⟨K', hK', .of_forall fun _ ↦ h⟩

/-- **Composition with a fixed operator on the right is continuous.** On a manifold modelled on
`ℝⁿ`, `n ≠ 0`, not necessarily compact, for a fixed classical pseudodifferential operator `Q` of
order `m'` the composite `P ∘ Q`, of order `m + m'`, depends continuously on the operator `P` of
order `m`. -/
theorem continuous_comp_const (Q : classicalPseudodifferentialOperators (n := n) (M := M) m') :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      (⟨P.val ∘ₗ Q.val, comp_mem_classicalPseudodifferentialOperators P.property Q.property⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) (m + m')) :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_comp_of_eventually_tsupport_subset tendsto_id tendsto_const_nhds fun K hK ↦
      let ⟨K', hK', h, _⟩ := isProperlySupported_iff.1
        (mem_classicalPseudodifferentialOperators_iff.1 Q.property).1 K hK
      ⟨K', hK', .of_forall fun _ ↦ h⟩

/-- **Composition is continuous on a compact manifold.** On a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, the composite `P ∘ Q` of classical pseudodifferential operators of orders `m` and `m'`, an
operator of order `m + m'`, depends jointly continuously on `P` and `Q`: the coefficient and
remainder seminorms of the chart symbols of `P ∘ Q` are controlled by those of `P` and of `Q`. -/
theorem continuous_comp [CompactSpace M] :
    Continuous fun R : classicalPseudodifferentialOperators (n := n) (M := M) m ×
        classicalPseudodifferentialOperators (n := n) (M := M) m' ↦
      (⟨R.1.val ∘ₗ R.2.val,
        comp_mem_classicalPseudodifferentialOperators R.1.property R.2.property⟩ :
          classicalPseudodifferentialOperators (n := n) (M := M) (m + m')) :=
  (continuous_comp_mulLeft_comp (h := 1) (.of_compactSpace _)).congr fun R ↦
    Subtype.ext <| LinearMap.ext fun u ↦ by simp

end TauCeti.classicalPseudodifferentialOperators

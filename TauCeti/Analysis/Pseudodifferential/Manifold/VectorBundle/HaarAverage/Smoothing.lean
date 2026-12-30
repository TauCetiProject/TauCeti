/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Classical
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Coordinates

/-!
# Averaging operators of order `-∞` between bundles over a compact group

Let `M` be a manifold modelled on `ℝⁿ`, `n ≠ 0`, and let `E`, `F` be smooth complex vector bundles
of finite rank over `M`. Let `G` be a compact manifold, for instance a compact Lie group, carrying a
finite measure `ν`, such as its normalized Haar measure, and let `ρ g` be diffeomorphisms of `M`,
with `(g, x) ↦ (ρ g)⁻¹ x` smooth on `G × M`. Let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be continuous linear fibre maps which, read in trivializations, are
smooth jointly in `g` and the base point. They move an operator `P : Γ(E) → Γ(F)` to

`(g • P) s (x) = Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))`,

where `σ_g s` is the section with `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For a smooth action of a
group `G` on `E` and `F` by linear maps of the fibres covering the action `ρ` on `M`, `Φ_g` is the
action of `g` on `F`, `Ψ_g` that of `g⁻¹` on `E`, so that `g • P = g ∘ P ∘ g⁻¹`, and the average
`∫ g • P dν(g)` is the Haar average of `P`, an equivariant operator when `ν` is a Haar measure.
This file shows that the average of an operator of order `-∞` has order `-∞`, in two settings. The
fibres of `F` carry no norm, so the average is the operator `Q` with
`φ (Q s x) = ∫ φ ((g • P) s x) dν(g)` for every smooth section `s` and every continuous linear
functional `φ` on `F_x`; this determines `Q`, since such functionals separate the points of a fibre.

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral`:
  on a compact `M` with a measure `μ` that has smooth nonvanishing densities in the charts and is
  preserved by every `ρ g`, there is an operator `Q` of order `-∞` which is the average of `P`.
  Here `G` needs no group structure and may have a boundary.
* `mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral_apply_symm`, in the
  namespace `TauCeti`: for a boundaryless `G` with a group structure acting on `M` through `ρ`,
  every operator `Q` which is the average of `P` has order `-∞`. Neither compactness of `M` nor a
  measure on `M` is needed: the average is classical of every order `m`
  (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`).

These are the bundle forms of the results for operators on functions in
`TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage.Smoothing`. They are the smoothing part of
making an operator between bundles equivariant by averaging over a compact group without changing
its order.

## The kernel of the average

In the first setting, an operator `P` of order `-∞` is the integral operator of a kernel `K` smooth
in trivializations
(`TauCeti.exists_forall_apply_eq_integral_of_mem_sectionSmoothingPseudodifferentialOperators`).
Since `ρ g` preserves `μ`, the moved operator `g • P` is the integral operator of the kernel

`K_g(x, y) = Φ_g(x) ∘ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) ∘ Ψ_g(y) : E_y → F_x`.

Read in trivializations, `K_g(x, y)` is smooth jointly in `(x, y, g)`: near a point, insert the
trivializations at the moved points `(ρ g)⁻¹ x` and `(ρ g)⁻¹ y` between the three factors, each of
which is then smooth by hypothesis. The averaged kernel `∫ K_g dν(g)`, formed in trivializations,
is smooth by differentiation under the integral over the compact manifold `G`
(`TauCeti.contMDiffAt_parametric_integral`). So the integral operator of the averaged kernel
(`TauCeti.sectionSmoothKernelOperator`) has order `-∞`, and Fubini's theorem on the compact space
`M × G` identifies its values with the averages of the values of the moved operators.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the operators
  of order `-∞` are those with smooth kernels).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*}
  {ρ : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)} {K : ∀ x y : M, E y →L[ℂ] F x}

variable (ρ Φ Ψ K) in
/-- The kernel `Φ_g(x) ∘ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) ∘ Ψ_g(y) : E_y → F_x` of the operator obtained by
moving the integral operator of `K` along `g`. -/
private def transportKernel (g : G) (x y : M) : E y →L[ℂ] F x :=
  (Φ g x).comp ((K ((ρ g).symm x) ((ρ g).symm y)).comp (Ψ g y))

/-- Moving the integral operator of `K` along `g` gives the integral operator of the transported
kernel, since `ρ g` preserves `μ`. -/
private theorem apply_eq_integral_transportKernel
    [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ s x (φ : F x →L[ℂ] ℂ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ)
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (g : G)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
    φ (Φ g x (P (σ g s) ((ρ g).symm x))) =
      ∫ y, φ (transportKernel ρ Φ Ψ K g x y (s y)) ∂μ := by
  rw [← ContinuousLinearMap.comp_apply φ (Φ g x), hP]
  conv_rhs => rw [← (hμρ g).integral_comp (ρ g).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [transportKernel, ContinuousLinearMap.comp_apply, ← hσ]
  -- `(ρ g)⁻¹ (ρ g w) = w` occurs in dependent positions, so it is rewritten everywhere at once.
  rw [Diffeomorph.symm_apply_apply]

variable [TopologicalSpace G] [ChartedSpace HG G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
/-- A kernel smooth in trivializations, taken at the moved points `((ρ g)⁻¹ x, (ρ g)⁻¹ y)` and read
in trivializations `T'` of `F` and `T` of `E`, is smooth in `((x, y), g)` near every point whose
moved points lie in the base sets. -/
private theorem contMDiffAt_kernel_symm_symm
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (T : Trivialization V (π V E)) [MemTrivializationAtlas T]
    (T' : Trivialization W (π W F)) [MemTrivializationAtlas T'] {x₀ y₀ : M} {g₀ : G}
    (hz₀ : (ρ g₀).symm x₀ ∈ T'.baseSet) (hw₀ : (ρ g₀).symm y₀ ∈ T.baseSet) :
    ContMDiffAt ((𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)).prod IG)
      𝓘(ℝ, V →L[ℝ] W) ∞ (fun p : (M × M) × G ↦ (((T'.continuousLinearMapAt ℂ
        ((ρ p.2).symm p.1.1)).comp ((K ((ρ p.2).symm p.1.1) ((ρ p.2).symm p.1.2)).comp
          (T.symmL ℂ ((ρ p.2).symm p.1.2)))).restrictScalars ℝ)) ((x₀, y₀), g₀) := by
  refine contMDiffAt_clm_apply.2 fun v ↦ ?_
  refine ContMDiffAt.comp ((x₀, y₀), g₀) (g := fun q : M × M ↦ T'.continuousLinearMapAt ℂ q.1
    (K q.1 q.2 (T.symmL ℂ q.2 v))) ?_
    ((hρ.comp (contMDiff_snd.prodMk (contMDiff_fst.comp contMDiff_fst))).prodMk
      (hρ.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)))).contMDiffAt
  exact (hK T T' v).contMDiffAt ((T'.open_baseSet.prod T.open_baseSet).mem_nhds ⟨hz₀, hw₀⟩)

/-- The transported kernels, read in trivializations `t'` of `F` and `t` of `E`, are smooth in
`((x, y), g)` near every point with `x` and `y` in the base sets. -/
private theorem contMDiffAt_transportKernel
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] {x₀ y₀ : M} {g₀ : G}
    (hx₀ : x₀ ∈ t'.baseSet) (hy₀ : y₀ ∈ t.baseSet) :
    ContMDiffAt ((𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)).prod IG)
      𝓘(ℝ, V →L[ℂ] W) ∞ (fun p : (M × M) × G ↦ (t'.continuousLinearMapAt ℂ p.1.1).comp
        ((transportKernel ρ Φ Ψ K p.2 p.1.1 p.1.2).comp (t.symmL ℂ p.1.2))) ((x₀, y₀), g₀) := by
  -- Insert the preferred trivializations `T'` of `F` at `(ρ g₀)⁻¹ x₀` and `T` of `E` at
  -- `(ρ g₀)⁻¹ y₀` between the three factors of the transported kernel.
  set T' := trivializationAt W F ((ρ g₀).symm x₀)
  set T := trivializationAt V E ((ρ g₀).symm y₀)
  have hz₀ : (ρ g₀).symm x₀ ∈ T'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F _
  have hw₀ : (ρ g₀).symm y₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt V E _
  have hzc : Continuous fun p : (M × M) × G ↦ (ρ p.2).symm p.1.1 :=
    hρ.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have hwc : Continuous fun p : (M × M) × G ↦ (ρ p.2).symm p.1.2 :=
    hρ.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hO : {p : (M × M) × G | p.1.1 ∈ t'.baseSet ∧ p.1.2 ∈ t.baseSet ∧
      (ρ p.2).symm p.1.1 ∈ T'.baseSet ∧ (ρ p.2).symm p.1.2 ∈ T.baseSet} ∈ 𝓝 ((x₀, y₀), g₀) :=
    ((t'.open_baseSet.preimage (continuous_fst.comp continuous_fst)).inter
      ((t.open_baseSet.preimage (continuous_snd.comp continuous_fst)).inter
        ((T'.open_baseSet.preimage hzc).inter (T.open_baseSet.preimage hwc)))).mem_nhds
      ⟨hx₀, hy₀, hz₀, hw₀⟩
  -- The first factor `t'ₓ ∘ Φ_g(x) ∘ T'⁻¹`, as a family of real-linear maps.
  have hA : ContMDiffAt ((𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)).prod IG)
      𝓘(ℝ, W →L[ℝ] W) ∞ (fun p : (M × M) × G ↦ (((t'.continuousLinearMapAt ℂ p.1.1).comp
        ((Φ p.2 p.1.1).comp (T'.symmL ℂ ((ρ p.2).symm p.1.1)))).restrictScalars ℝ))
      ((x₀, y₀), g₀) := by
    refine contMDiffAt_clm_apply.2 fun w ↦ ?_
    refine ContMDiffAt.comp ((x₀, y₀), g₀) (g := fun q : G × M ↦ t'.continuousLinearMapAt ℂ q.2
      (Φ q.1 q.2 (T'.symmL ℂ ((ρ q.1).symm q.2) w))) ?_ (contMDiffAt_snd.prodMk
        (contMDiffAt_fst.comp _ contMDiffAt_fst))
    exact (hΦ T' t' w).contMDiffAt (((t'.open_baseSet.preimage continuous_snd).inter
      (T'.open_baseSet.preimage hρ.continuous)).mem_nhds ⟨hx₀, hz₀⟩)
  -- The last factor `T ∘ Ψ_g(y) ∘ t⁻¹`.
  have hC : ContMDiffAt ((𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)).prod IG)
      𝓘(ℝ, V →L[ℝ] V) ∞ (fun p : (M × M) × G ↦ (((T.continuousLinearMapAt ℂ
        ((ρ p.2).symm p.1.2)).comp ((Ψ p.2 p.1.2).comp (t.symmL ℂ p.1.2))).restrictScalars ℝ))
      ((x₀, y₀), g₀) := by
    refine contMDiffAt_clm_apply.2 fun v ↦ ?_
    refine ContMDiffAt.comp ((x₀, y₀), g₀) (g := fun q : G × M ↦
      T.continuousLinearMapAt ℂ ((ρ q.1).symm q.2) (Ψ q.1 q.2 (t.symmL ℂ q.2 v))) ?_
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
    exact (hΨ t T v).contMDiffAt (((t.open_baseSet.preimage continuous_snd).inter
      (T.open_baseSet.preimage hρ.continuous)).mem_nhds ⟨hy₀, hw₀⟩)
  refine contMDiffAt_clm_apply_of_isScalarTower.2 fun v ↦ ?_
  -- The middle factor `T' ∘ K ∘ T⁻¹` is the kernel at the moved points.
  refine (hA.clm_apply ((contMDiffAt_kernel_symm_symm hρ hK T T' hz₀ hw₀).clm_apply
    (hC.clm_apply (contMDiffAt_const (c := v))))).congr_of_eventuallyEq ?_
  filter_upwards [hO] with p hp
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
    Function.comp_apply, transportKernel, T.symmL_continuousLinearMapAt hp.2.2.2,
    T'.symmL_continuousLinearMapAt hp.2.2.1]

/-- For fixed `x`, the transported kernels applied to a smooth section and read through a
continuous linear functional are continuous in `(y, g)`. -/
private theorem continuous_transportKernel_apply
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
    Continuous fun q : M × G ↦ φ (transportKernel ρ Φ Ψ K q.2 x q.1 (s q.1)) := by
  set T' := trivializationAt W F x
  have hx : x ∈ T'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  set T := trivializationAt V E q₀.1
  have hy₀ : q₀.1 ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt V E q₀.1
  -- Read the kernel in `T'` and `T`, and the section in `T`.
  have hA : ContinuousAt (fun q : M × G ↦ T'.continuousLinearMapAt ℂ x ∘L
      transportKernel ρ Φ Ψ K q.2 x q.1 ∘L T.symmL ℂ q.1) q₀ :=
    (contMDiffAt_transportKernel hρ hΦ hΨ hK T T' hx hy₀ (g₀ := q₀.2)).continuousAt.comp
      (f := fun q : M × G ↦ ((x, q.1), q.2)) (x := q₀)
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousAt
  have hu : ContinuousAt (fun q : M × G ↦ T.continuousLinearMapAt ℂ q.1 (s q.1)) q₀ :=
    (ContMDiffAt.contMDiffAt_continuousLinearMapAt_trivializationAt (R := ℂ)
      (s.contMDiff q₀.1)).continuousAt.comp continuous_fst.continuousAt
  refine (((φ.comp (T'.symmL ℂ x)).continuous.continuousAt.comp
    (hA.clm_apply hu))).congr ?_
  filter_upwards [(T.open_baseSet.preimage continuous_fst).mem_nhds hy₀] with q hq
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    T.symmL_continuousLinearMapAt hq, T'.symmL_continuousLinearMapAt hx]

section Average

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsFiniteMeasure ν]

variable (V W ρ Φ Ψ K) in
/-- The average `∫ Φ_g(x) ∘ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) ∘ Ψ_g(y) dν(g) : E_y → F_x` of the transported
kernels. The fibres carry no norm, so the integral is formed in the preferred trivializations of
`E` at `y` and of `F` at `x`. -/
private def averageKernel (x y : M) : E y →L[ℂ] F x :=
  ((trivializationAt W F x).symmL ℂ x).comp ((∫ g, (trivializationAt W F x).continuousLinearMapAt
    ℂ x ∘L transportKernel ρ Φ Ψ K g x y ∘L (trivializationAt V E y).symmL ℂ y ∂ν).comp
      ((trivializationAt V E y).continuousLinearMapAt ℂ y))

/-- For fixed `x` and `y`, the transported kernels read in the preferred trivializations are
integrable in `g`. -/
private theorem integrable_transportKernel
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet)) (x y : M) :
    Integrable (fun g ↦ (trivializationAt W F x).continuousLinearMapAt ℂ x ∘L
      transportKernel ρ Φ Ψ K g x y ∘L (trivializationAt V E y).symmL ℂ y) ν :=
  (continuous_iff_continuousAt.2 fun g ↦ (contMDiffAt_transportKernel hρ hΦ hΨ hK _ _
    (FiberBundle.mem_baseSet_trivializationAt W F x)
    (FiberBundle.mem_baseSet_trivializationAt V E y) (g₀ := g)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- The averaged kernel, read through a continuous linear map `L` on `F_x`, is the average of the
transported kernels. -/
private theorem map_averageKernel_apply
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] {x y : M}
    (L : F x →L[ℂ] Z) (v : E y) :
    L (averageKernel V W ρ Φ Ψ K ν x y v) =
      ∫ g, L (transportKernel ρ Φ Ψ K g x y v) ∂ν := by
  have hx := FiberBundle.mem_baseSet_trivializationAt W F x
  have hy := FiberBundle.mem_baseSet_trivializationAt V E y
  have hint := integrable_transportKernel ν hρ hΦ hΨ hK x y
  rw [averageKernel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply hint, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (hint.apply_continuousLinearMap _)]
  simp only [ContinuousLinearMap.comp_apply,
    (trivializationAt V E y).symmL_continuousLinearMapAt hy,
    (trivializationAt W F x).symmL_continuousLinearMapAt hx]

/-- The averaged kernel is smooth in trivializations. -/
private theorem contMDiffOn_averageKernel [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space G]
    [IsManifold IG ∞ G]
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V) :
    ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1
        (averageKernel V W ρ Φ Ψ K ν p.1 p.2 (t.symmL ℂ p.2 v)))
      (t'.baseSet ×ˢ t.baseSet) := by
  intro p hp
  -- The averaged kernel is the integral over `G` of the transported kernels, which are smooth
  -- jointly in the points and in `g`.
  refine (contMDiffAt_parametric_integral (μ := ν) (J := IG) (f := fun (q : M × M) (g : G) ↦
      t'.continuousLinearMapAt ℂ q.1 (transportKernel ρ Φ Ψ K g q.1 q.2 (t.symmL ℂ q.2 v)))
    fun g ↦ contMDiffAt_clm_apply_of_isScalarTower.1
      (contMDiffAt_transportKernel hρ hΦ hΨ hK t t' hp.1 hp.2 (g₀ := g)) v).contMDiffWithinAt.congr
    (fun q _ ↦ map_averageKernel_apply ν hρ hΦ hΨ hK _ _)
    (map_averageKernel_apply ν hρ hΦ hΨ hK _ _)

/-- **The average of an operator of order `-∞` between bundles has order `-∞`.** Let `M` be a
compact manifold of positive dimension with a measure `μ` that has smooth nonvanishing densities in
the charts, and let `ρ g`, for `g` in a compact manifold `G`, be diffeomorphisms of `M` preserving
`μ`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth. Let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps that are smooth in trivializations jointly in `g`
and the base point, and let `σ_g` move sections of `E` by
`(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For every finite measure `ν` on `G` and every operator `P` of
order `-∞`, the average `s ↦ (x ↦ ∫ Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x)) dν(g))`, read through every
continuous linear functional `φ` on `F_x`, is an operator of order `-∞`. For a smooth linear action
of a compact Lie group on the bundles and its Haar measure, this is the Haar average
`∫ g ∘ P ∘ g⁻¹ dν(g)`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral
    [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ] [T2Space G]
    [IsManifold IG ∞ G]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ s x (φ : F x →L[ℂ] ℂ),
        φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨K, hK, hPK⟩ :=
    exists_forall_apply_eq_integral_of_mem_sectionSmoothingPseudodifferentialOperators hμ hP
  have hKν := contMDiffOn_averageKernel ν hρ hΦ hΨ hK
  have hKνc : ∃ C : Set (M × M), IsCompact C ∧
      ∀ x y, (x, y) ∉ C → averageKernel V W ρ Φ Ψ K ν x y = 0 :=
    ⟨univ, isCompact_univ, fun _ _ h ↦ (h (mem_univ _)).elim⟩
  refine ⟨sectionSmoothKernelOperator μ _ hKν hKνc,
    sectionSmoothKernelOperator_mem_sectionSmoothingPseudodifferentialOperators μ
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) _ hKν hKνc, fun s x φ ↦ ?_⟩
  -- The averaged operator has the averaged kernel; exchange the integrals over `M` and `G`.
  rw [sectionSmoothKernelOperator_apply]
  simp_rw [map_averageKernel_apply ν hρ hΦ hΨ hK φ,
    apply_eq_integral_transportKernel hμρ hPK σ hσ]
  exact integral_integral_swap (Continuous.integrable_of_hasCompactSupport
    (continuous_transportKernel_apply hρ hΦ hΨ hK s x φ) (.of_compactSpace _))

/-- **The average of an operator of order `-∞` between bundles over a manifold which need not be
compact has order `-∞`.** In the setting of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`, if `P` has
order `-∞`, then so does its average `Q`. In contrast to
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral`, `M` need
not be compact and need not carry an invariant measure. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral_apply_symm
    [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [NeZero n]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ EG]
    [IG.Boundaryless] [IsManifold IG ∞ G] [T2Space G] [Group G]
    {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν) :
    Q ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral ν hρ hΦ hΨ hσ
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) hQ

end Average

end TauCeti

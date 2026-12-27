/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Continuity
import TauCeti.MeasureTheory.Function.LpSection.Integral
import TauCeti.Topology.VectorBundle.IsometricAction.Continuity

/-!
# Haar averages of operators between bundles in `L²`

Let `M` be a compact manifold modelled on `ℝⁿ` with a finite measure `μ`, `E` and `F` smooth
complex vector bundles of finite rank over `M`, `F` with Hermitian fibres, and let a compact group
`G`, which is a manifold, act on `M` preserving `μ` and on `F` by fibrewise linear isometries
`Ψ g y` (`TauCeti.IsometricBundleAction`), with its unitary representation on `L²(F, μ)`
(`TauCeti.IsometricBundleAction.lpSectionRepresentation`). The Haar average of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` over `G` is a classical operator `Q` of the same order
(`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq`
in `TauCeti`), known only pointwise and weakly:

`φ (Q s x) = ∫ φ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)`

for every continuous linear functional `φ` on the fibre `F x`, where `σ g` moves smooth sections of
`E` by `g⁻¹`. This file shows that on the vectors representing smooth sections, `Q` agrees with the
Haar average of a bounded realization of `P` between spaces of sections. Averaging over a compact
group with unitary representations does not move an operator further from an intertwiner
(`ContRepresentation.norm_averageOperator_sub_le_of_isUnitary`).

* `toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral` in the namespace
  `TauCeti.IsometricBundleAction`: **the class of the Haar average is the average of the
  classes.** If `(g, x) ↦ u g x` is a jointly smooth family of sections of `E` and `q` is the weak
  pointwise average of the moved sections `y ↦ Ψ g y (P (u g) (g⁻¹ • y))`, then the class of `q`
  in `L²(F, μ)` is the Bochner integral of the classes `π g (P (u g))`, for the representation `π`
  of `G` on `L²(F, μ)`.
* `TauCeti.IsometricBundleAction.averageOperator_apply_eq_toLp_of_forall_apply_eq_integral`:
  **the realization of the Haar average is the average of the realization.** Let
  `T : H → L²(F, μ)` be a bounded operator on a normed space `H` carrying a strongly continuous
  representation of `G`, which acts as `P` on a family `ι s` of vectors indexed by the smooth
  sections, `T (ι s) = [P s]`, compatibly with the moves of sections. Then the Haar average of `T`
  (`ContRepresentation.averageOperator`) acts as `Q` on these vectors.

For instance `H` can be the graph space of the realization in `L²` of an equivariant elliptic
operator `D` of order `m`, which is the Sobolev space `H^m(M; E)` with an invariant Hilbert norm,
and `T` the realization of an approximation `P` of `D`. The Haar average `Q` of `P` is a classical
equivariant operator, and its action on the vectors `ι s` is that of `averageOperator T`. If
moreover the representations on `H` and on `L²(F, μ)` are unitary, the realization of `D` is an
intertwiner, and the vectors `ι s` are dense in `H`, then `averageOperator T` is the bounded
extension of the action of `Q`, and the contraction lemma above shows that it is at least as close
to the realization of `D` in operator norm as `T`. This is how classical approximations of an
equivariant operator are made equivariant without losing their approximation property, as in the
comparison of the product of two equivariant elliptic operators with classical operators on the
product.

The identification goes through the pointwise theory of averages of continuous families of
sections (`TauCeti.LpSection.eq_integral_of_forall_apply_eq_integral`). The family
`(g, x) ↦ P (u g) x` is jointly continuous, since `P` is continuous for the `C^∞` topology
(`TauCeti.continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators`), and
so is the moved family `(g, y) ↦ Ψ g y (P (u g) (g⁻¹ • y))` for a continuous action
(`TauCeti.IsometricBundleAction.continuous_totalSpaceMk_apply_apply`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IG ∞ G] [CompactSpace G] [MeasurableSpace G] [Group G] [MulAction G M]
  (Ψ : IsometricBundleAction ℂ W F G) (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

namespace IsometricBundleAction

/-- **The class of a Haar average is the average of the classes.** Let a compact group `G`, which is
a manifold, act on a compact manifold preserving the finite measure `μ`, and on a Hermitian bundle
`F` by fibrewise linear isometries `Ψ g y`, continuously: moving a continuous section `s` gives a
jointly continuous family `(g, y) ↦ Ψ g y (s (g⁻¹ • y))`. Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator and `(g, x) ↦ u g x` a jointly smooth family of sections of `E`. If `q`
is the weak pointwise average of the moved sections `y ↦ Ψ g y (P (u g) (g⁻¹ • y))` for a finite
measure `ν` on `G`, `φ (q x) = ∫ φ (Ψ g x (P (u g) (g⁻¹ • x))) dν(g)` for every continuous linear
functional `φ` on `F x`, then the class of `q` in `L²(F, μ)` is the Bochner integral
`∫ π g [P (u g)] dν(g)` for the representation `π` of `G` on `L²(F, μ)`. -/
theorem toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcont : ∀ s : ∀ x, F x, Continuous (fun x ↦ TotalSpace.mk' W x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' W q.2 (Ψ q.1 q.2 (s (q.1⁻¹ • q.2))))
    {u : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : G × M ↦ TotalSpace.mk' V z.2 (u z.1 z.2))
    {q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hq : ∀ x (φ : F x →L[ℂ] ℂ), φ (q x) = ∫ g, φ (Ψ g x (P (u g) (g⁻¹ • x))) ∂ν) :
    ContMDiffSection.toLp 2 μ q =
      ∫ g, Ψ.lpSectionRepresentation hμG 2 g (ContMDiffSection.toLp 2 μ (P (u g))) ∂ν := by
  refine LpSection.eq_integral_of_forall_apply_eq_integral (I := 𝓘(ℝ, CoordinateSpace n)) ν
    (f := fun g x ↦ Ψ g x (P (u g) (g⁻¹ • x)))
    (Ψ.continuous_totalSpaceMk_apply_apply ℂ hcont (t := fun g ↦ P (u g))
      (continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators hP hu))
    (fun g ↦ ?_) (ContMDiffSection.coeFn_toLp 2 μ q) hq
  filter_upwards [Ψ.coeFn_lpSectionRepresentation hμG (p := 2) g _,
    (hμG g⁻¹).quasiMeasurePreserving.ae (ContMDiffSection.coeFn_toLp 2 μ (P (u g)))] with y h₁ h₂
  rw [h₁, h₂]

/-- **The realization of a Haar average is the average of the realization.** In the setting of
`toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral`, let `G` be a topological
group and `σ g` move the smooth sections of `E`, jointly smoothly in `g` and the point.
Let `H` be a normed space with a strongly continuous representation `κ` of `G`, `ι s ∈ H` vectors
indexed by the smooth sections of `E` with `κ g⁻¹ (ι s) = ι (σ g s)`, and `T : H → L²(F, μ)` a
bounded operator acting as `P` on them, `T (ι s) = [P s]`. If `Q` is the Haar average of `P`,
`φ (Q s x) = ∫ φ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)` for the normalized Haar measure `ν` and every
continuous linear functional `φ` on `F x`, then the Haar average of `T`
(`ContRepresentation.averageOperator`) acts as `Q`: it sends `ι s` to `[Q s]`. -/
theorem averageOperator_apply_eq_toLp_of_forall_apply_eq_integral [IsTopologicalGroup G]
    [BorelSpace G] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcont : ∀ s : ∀ x, F x, Continuous (fun x ↦ TotalSpace.mk' W x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' W q.2 (Ψ q.1 q.2 (s (q.1⁻¹ • q.2))))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (κ : ContRepresentation ℂ G H)
    (hκ : ∀ v, Continuous fun g ↦ κ g v)
    (T : H →L[ℂ] LpSection ℂ W F 2 μ) {ι : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → H}
    (hT : ∀ s, T (ι s) = ContMDiffSection.toLp 2 μ (P s))
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hσ : ∀ s, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      ∞ fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 s z.2))
    (hι : ∀ g s, κ g⁻¹ (ι s) = ι (σ g s))
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ),
      φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂haarProb G)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContRepresentation.averageOperator κ hκ (Ψ.lpSectionRepresentation hμG 2)
        (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG
          ENNReal.ofNat_ne_top (fun u ↦ hcont u u.contMDiff.continuous)) T (ι s) =
      ContMDiffSection.toLp 2 μ (Q s) := by
  rw [ContRepresentation.averageOperator_apply,
    Ψ.toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral hμG (haarProb G) hP
      hcont (hσ s) (hQ s),
    ← integral_inv_eq_self _ (haarProb G)]
  simp_rw [inv_inv, hι, hT]

end IsometricBundleAction

end TauCeti

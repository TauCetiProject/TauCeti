/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Representation

/-!
# The equivariant index on the Sobolev scale

Let `E` and `F` be smooth complex vector bundles over a compact manifold `M`, and let a Lie group
`G` act on the smooth sections of `E` and `F` by linear maps `σ g` and `τ g` which cover
diffeomorphisms of `M` and depend smoothly on `g`, for instance through smooth actions of `G` on
the two bundles. Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of any
real order `m` with `P ∘ σ g = τ g ∘ P`. For every real `s`, its extension
`H^s(M; E) → H^{s - m}(M; F)` is a Fredholm operator which intertwines the strongly continuous
representations of `G` on the Sobolev spaces
(`Representation.sectionChartSobolevRepresentation`), so it has an equivariant index
`[ker P] - [coker P]` in the representation ring of `G`
(`TauCeti.sectionChartSobolevScaleEquivariantIndex`). No invariant metrics or measure enter, and `m`
may be negative.

* **Independence of the choices.** By elliptic regularity the kernels and the cokernels at two
  Sobolev orders correspond through the equivariant inclusions `H^u ⊆ H^s`, so the equivariant index
  does not depend on `s` (`TauCeti.sectionChartSobolevScaleEquivariantIndex_eq`). It does not depend
  on the chart and frame data either (`TauCeti.sectionChartSobolevScaleEquivariantIndex_congr`).
* **Comparison with the index in `L²`.** If `m ≥ 0` and `G` acts by fibrewise isometries and
  preserves a measure on `M`, it is the equivariant index of the realization of `P` in `L²`
  (`TauCeti.sectionChartSobolevScaleEquivariantIndex_eq_sectionChartSobolevEquivariantIndex`).
* **Changing the order.** Composing `P` on the right with an equivariant elliptic operator `B` of
  any real order that is bijective on smooth sections, such as a power of a positive elliptic
  operator, keeps the equivariant index
  (`TauCeti.sectionChartSobolevScaleEquivariantIndex_comp_of_bijective`).

## Main definitions

* `TauCeti.sectionChartSobolevScaleEquivariantIndex`: the equivariant index of
  `P : H^s(M; E) → H^{s - m}(M; F)`.

## Main results

* `TauCeti.sectionChartSobolevScaleEquivariantIndex_eq`: it does not depend on `s`.
* `TauCeti.sectionChartSobolevScaleEquivariantIndex_congr`: it does not depend on the chart and
  frame data.
* `TauCeti.repRingFinrank_sectionChartSobolevScaleEquivariantIndex`: its virtual dimension is the
  index of `P` on smooth sections.
* `TauCeti.sectionChartSobolevScaleEquivariantIndex_eq_sectionChartSobolevEquivariantIndex`: it is
  the equivariant index in `L²` for `m ≥ 0` and isometric actions.
* `TauCeti.sectionChartSobolevScaleEquivariantIndex_comp_of_bijective`: it does not change under
  composition on the right with an invertible equivariant elliptic operator.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the index of a `G`-invariant elliptic operator with values in `R(G)`, and its
  independence of the Sobolev order).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions ContRepresentation

namespace TauCeti

/-- **Regularity squares keep the equivariant index.** Let `T'` and `T` be equivariant Fredholm
operators with `T (i x) = j (T' x)`, where `i` and `j` are injective and equivariant and `j` has
dense range, such that `T x = j y` only has solutions in the range of `i`. Then `T'` and `T` have
the same equivariant index. -/
private theorem equivariantIndex_eq_of_regularity {𝕜 G X Y X' Y' : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']
    {α : ContRepresentation 𝕜 G X} {β : ContRepresentation 𝕜 G Y}
    {α' : ContRepresentation 𝕜 G X'} {β' : ContRepresentation 𝕜 G Y'} {T : α →ⁱL β}
    {T' : α' →ⁱL β'} (hT : T.toContinuousLinearMap.IsFredholm)
    (hT' : T'.toContinuousLinearMap.IsFredholm) (hα : ∀ v, Continuous fun g ↦ α g v)
    (hβ : ∀ w, Continuous fun g ↦ β g w) (hα' : ∀ v, Continuous fun g ↦ α' g v)
    (hβ' : ∀ w, Continuous fun g ↦ β' g w) {i : X' →L[𝕜] X} {j : Y' →L[𝕜] Y}
    (hcomm : ∀ x, T (i x) = j (T' x)) (hiG : ∀ g x, i (α' g x) = α g (i x))
    (hjG : ∀ g y, j (β' g y) = β g (j y)) (hi : Function.Injective i)
    (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    T'.equivariantIndex hT' hα' hβ' = T.equivariantIndex hT hα hβ := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  rw [T.equivariantIndex_def]
  refine T'.equivariantIndex_eq_sub_of_linearEquiv hT' hα' hβ' _ _ _ _
    (LinearMap.kerEquivOfRegularity (f := T.toContinuousLinearMap.toLinearMap)
      (f' := T'.toContinuousLinearMap.toLinearMap) hcomm hi hj hreg) (fun g x ↦ ?_)
    (LinearMap.cokerEquivOfRegularity (f := T.toContinuousLinearMap.toLinearMap)
      (f' := T'.toContinuousLinearMap.toLinearMap) hcomm hj hreg
      (hT.range_sup_range_eq_top hjd)) fun g y ↦ ?_
  · ext1
    simp [hiG]
  · induction y using Submodule.Quotient.induction_on with
    | H y => simp [hjG]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {J : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold J ∞ G]
  [Group G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [BaireSpace G]

section Index

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hσ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      σ g (f • u) = Φ.compRightComplexAlgEquiv f • σ g u)
  (hσs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
    fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2))
  (hτ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      τ g (f • u) = Φ.compRightComplexAlgEquiv f • τ g u)
  (hτs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
    fun z : G × M ↦ TotalSpace.mk' W z.2 (τ z.1 u z.2))
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hPG : ∀ g u, P (σ g u) = τ g (P u))

/-- **The equivariant index on the Sobolev scale.** Let a Lie group `G` act on the smooth sections
of the bundles `E` and `F` over a compact manifold by linear maps `σ g` and `τ g` which cover
diffeomorphisms and depend smoothly on `g`, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of real order `m` with `P ∘ σ g = τ g ∘ P`. This is the virtual
representation `[ker P] - [coker P]` in the representation ring of `G`, for the extension
`H^s(M; E) → H^{s - m}(M; F)` of `P` as an intertwining map of the representations of `G` on the
Sobolev spaces. It does not depend on `s`
(`TauCeti.sectionChartSobolevScaleEquivariantIndex_eq`). -/
def sectionChartSobolevScaleEquivariantIndex (s : ℝ) : contRepRing ℂ G :=
  (Representation.sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ hρψ he' φ t' χ hχ b' hτ
      hφ hχφ hP hPG (le_refl (s - m))).equivariantIndex
    (by
      rw [Representation.toContinuousLinearMap_sectionChartSobolevIntertwiningMap]
      exact hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s)
    (Representation.continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hσ hσs hψ hρψ
      s)
    (Representation.continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hτ hτs hφ
      hχφ (s - m))

/-- The equivariant index on the Sobolev scale is that of the extension `H^s(M; E) → H^q(M; F)`,
for a target order `q` that is equal to `s - m` but not definitionally so. -/
theorem sectionChartSobolevScaleEquivariantIndex_eq_equivariantIndex {s q : ℝ} (hq : q = s - m)
    (hT : (Representation.sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ hρψ he' φ t' χ hχ
      b' hτ hφ hχφ hP hPG hq.le).toContinuousLinearMap.IsFredholm) :
    sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs hτ
        hτs hP hPe hPG s =
      (Representation.sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ hρψ he' φ t' χ hχ b' hτ
        hφ hχφ hP hPG hq.le).equivariantIndex hT
        (Representation.continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hσ hσs hψ
          hρψ s)
        (Representation.continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hτ hτs
          hφ hχφ q) := by
  subst hq
  rfl

/-- **The equivariant index does not depend on the Sobolev order.** The equivariant indices of the
extensions `H^s(M; E) → H^{s - m}(M; F)` and `H^u(M; E) → H^{u - m}(M; F)` of an equivariant
elliptic operator `P` of order `m` agree, for all real `s` and `u`. -/
theorem sectionChartSobolevScaleEquivariantIndex_eq (s u : ℝ) :
    sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs hτ
        hτs hP hPe hPG u =
      sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs
        hτ hτs hP hPe hPG s := by
  wlog hsu : s ≤ u generalizing s u
  · exact (this u s (le_of_not_ge hsu)).symm
  have hsum : s - m ≤ u - m := by linarith
  refine equivariantIndex_eq_of_regularity _ _ _ _ _ _
    (i := sectionChartSobolevInclusion he ψ t ρ hρ b hsu)
    (j := sectionChartSobolevInclusion he' φ t' χ hχ b' hsum)
    (fun x ↦ ?_)
    (σ.sectionChartSobolevInclusion_sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ hsu)
    (τ.sectionChartSobolevInclusion_sectionChartSobolevRepresentation he' φ t' χ hχ b' hτ hφ hχφ
      hsum)
    (sectionChartSobolevInclusion_injective he ψ t ρ hρ b hsu)
    (sectionChartSobolevInclusion_injective he' φ t' χ hχ b' hsum)
    (LinearMap.denseRange_rangeClosureMap (piMap_inclusion_sectionChartReading he' φ t' χ hχ b' _))
    fun x y h ↦ ?_
  · simpa only [Representation.sectionChartSobolevIntertwiningMap_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem hP
        hψ hρψ hsu hsum le_rfl le_rfl) x
  · rw [Representation.sectionChartSobolevIntertwiningMap_apply] at h
    exact hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ hsu h

/-- **The equivariant index refines the index.** The virtual dimension of the equivariant index of
`P` is the index `dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` on smooth sections. -/
@[simp]
theorem repRingFinrank_sectionChartSobolevScaleEquivariantIndex (s : ℝ) :
    repRingFinrank ℂ G (contRepRingToRepRing ℂ G
      (sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs
        hτ hτs hP hPe hPG s)) = P.index := by
  rw [sectionChartSobolevScaleEquivariantIndex, ContIntertwiningMap.repRingFinrank_equivariantIndex,
    Representation.toContinuousLinearMap_sectionChartSobolevIntertwiningMap,
    hPe.index_sectionChartSobolevExtension_eq_index hP hψ hρψ hφ hχφ s]

/-- **The equivariant index does not depend on the chart and frame data.** -/
theorem sectionChartSobolevScaleEquivariantIndex_congr
    {ι₂ κ₂ ι₂' κ₂' : Type*} [Fintype ι₂] [Fintype κ₂] [Fintype ι₂'] [Fintype κ₂']
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
    (t₂ : ι₂ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t₂ i)]
    (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
    (b₂ : Module.Basis κ₂ ℂ V) (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    {e₂' : ι₂' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
    (t₂' : ι₂' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t₂' j)]
    (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet)
    (b₂' : Module.Basis κ₂' ℂ W) (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1) (s : ℝ) :
    sectionChartSobolevScaleEquivariantIndex he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
        hφ₂ hχφ₂ hσ hσs hτ hτs hP hPe hPG s =
      sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs
        hτ hτs hP hPe hPG s := by
  set A := σ.sectionChartSobolevRepresentationCongr he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hσ hψ₂ hρψ₂ he ψ t ρ hρ b
    hψ hρψ s
  set B := τ.sectionChartSobolevRepresentationCongr he₂' φ₂ t₂' χ₂ hχ₂ b₂' hτ hφ₂ hχφ₂ he' φ t' χ hχ
    b' hφ hχφ (s - m)
  refine equivariantIndex_eq_of_regularity _ _ _ _ _ _
    (i := A.toContinuousLinearEquiv) (j := B.toContinuousLinearEquiv)
    (fun x ↦ ?_)
    A.toContIntertwiningMap.isIntertwining B.toContIntertwiningMap.isIntertwining
    A.injective B.injective B.surjective.denseRange fun x _ _ ↦ A.surjective x
  simp only [Representation.sectionChartSobolevIntertwiningMap_apply]
  refine DFunLike.congr_fun (LinearMap.rangeClosure_ext _
    (f := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) ∘L
      (A.toContinuousLinearEquiv : _ →L[ℂ] _))
    (g := (B.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
      sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' P s (s - m))
    fun u ↦ ?_) x
  simp [A, B, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ₂ hρψ₂ le_rfl]

/-- **Composing with an invertible equivariant operator keeps the equivariant index.** Let `B` be
an equivariant elliptic classical pseudodifferential operator of real order `m'` from the smooth
sections of a bundle `D` to those of `E` that is bijective on smooth sections. Then `P ∘ B`, of
order `m + m'`, has the equivariant index of `P`. For `B` a real power of a positive elliptic
operator, this changes the order of `P` to any prescribed value. -/
theorem sectionChartSobolevScaleEquivariantIndex_comp_of_bijective
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    {D : M → Type*} [TopologicalSpace (TotalSpace U D)] [∀ x, AddCommGroup (D x)]
    [∀ x, Module ℝ (D x)] [∀ x, Module ℂ (D x)] [∀ x, TopologicalSpace (D x)] [FiberBundle U D]
    [VectorBundle ℝ U D] [VectorBundle ℂ U D]
    [ContMDiffVectorBundle ∞ U D 𝓘(ℝ, CoordinateSpace n)]
    {ι₀ κ₀ : Type*} [Fintype ι₀] [Fintype κ₀]
    {e₀ : ι₀ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ))
    (t₀ : ι₀ → Trivialization U (π U D)) [∀ i, MemTrivializationAtlas (t₀ i)]
    (ρ₀ : ι₀ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
    (b₀ : Module.Basis κ₀ ℂ U) (hψ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (ψ₀ i) 1 x = 1)
    (hρψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    {ν : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, D⟯}
    (hν : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
      ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
        ν g (f • u) = Φ.compRightComplexAlgEquiv f • ν g u)
    (hνs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, U)) ∞ fun z : G × M ↦ TotalSpace.mk' U z.2 (ν z.1 u z.2))
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, D⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m' : ℝ}
    (hB : B ∈ sectionClassicalPseudodifferentialOperators m')
    (hBe : IsSectionClassicalElliptic m' B) (hBG : ∀ g u, B (ν g u) = σ g (B u))
    (hBb : Function.Bijective B) (s u : ℝ) :
    sectionChartSobolevScaleEquivariantIndex he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ hψ₀ hρψ₀ he' φ t' χ hχ b' hφ hχφ hν
        hνs hτ hτs (comp_mem_sectionClassicalPseudodifferentialOperators hP hB)
        (hPe.comp hP hB hBe) (fun g u ↦ by simp [hBG, hPG]) u =
      sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs
        hτ hτs hP hPe hPG s := by
  rw [sectionChartSobolevScaleEquivariantIndex_eq he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ
    hσs hτ hτs hP hPe hPG (u - m') s]
  have hq : u - (m + m') = u - m' - m := by ring
  have hT : (Representation.sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ hρψ he' φ t' χ hχ
      b' hτ hφ hχφ hP hPG hq.le).toContinuousLinearMap.IsFredholm := by
    rw [Representation.toContinuousLinearMap_sectionChartSobolevIntertwiningMap, hq]
    exact hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ _
  have hb := (hBe.sectionChartSobolevExtension_bijective_iff (t := t₀) (hρ := hρ₀) (b := b₀)
    (t' := t) (hχ := hρ) (b' := b) hB hψ₀ hρψ₀ hψ hρψ u).2 hBb
  rw [sectionChartSobolevScaleEquivariantIndex_eq_equivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hσ hσs hτ hτs hP hPe hPG hq hT]
  refine equivariantIndex_eq_of_regularity _ _ _ _ _ _
    (i := sectionChartSobolevExtension he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ he ψ t ρ hρ b B u (u - m'))
    (j := .id ℂ _) (fun x ↦ ?_) (fun g x ↦ ?_)
    (fun _ _ ↦ rfl) hb.injective Function.injective_id Function.surjective_id.denseRange
    fun x _ _ ↦ hb.surjective x
  · simpa only [Representation.sectionChartSobolevIntertwiningMap_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (sectionChartSobolevExtension_comp_of_mem hB hP hψ₀ hρψ₀ hψ hρψ le_rfl
        hq.le) x
  · simpa only [Representation.sectionChartSobolevIntertwiningMap_apply] using
      (Representation.sectionChartSobolevIntertwiningMap he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ hν hψ₀ hρψ₀ he ψ t ρ
        hρ b hσ hψ hρψ hB hBG le_rfl).isIntertwining g x

end Index

/-! ### Comparison with the equivariant index in `L²` -/

section L2

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hσ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      σ g (f • u) = Φ.compRightComplexAlgEquiv f • σ g u)
  (hσs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
    fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2))
  (hτ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      τ g (f • u) = Φ.compRightComplexAlgEquiv f • τ g u)
  (hτs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
    fun z : G × M ↦ TotalSpace.mk' W z.2 (τ z.1 u z.2))
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  [MulAction G M] (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
  (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)

/-- **The equivariant index on the Sobolev scale is the equivariant index in `L²`.** Let `G` act on
`M`, preserving a finite measure `μ` with a smooth positive density, and on `E` and `F` by fibrewise
linear isometries `Φ` and `Ψ`, and let `(σ g u)(y) = Φ g y (u (g⁻¹ • y))` and
`(τ g v)(y) = Ψ g y (v (g⁻¹ • y))` for smooth sections `u` and `v`. For an equivariant elliptic
operator `P` of order `m ≥ 0`, the equivariant index of `P : H^s(M; E) → H^{s - m}(M; F)` is, for
every real `s`, the equivariant index `TauCeti.sectionChartSobolevEquivariantIndex` of the
realization of `P` in `L²`. -/
theorem sectionChartSobolevScaleEquivariantIndex_eq_sectionChartSobolevEquivariantIndex
    (hm : 0 ≤ m) (hσΦ : ∀ g u y, σ g u y = Φ g y (u (g⁻¹ • y)))
    (hτΨ : ∀ g v y, τ g v y = Ψ g y (v (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) (s : ℝ) :
    sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs hτ
        hτs hP hPe (fun g u ↦ ContMDiffSection.ext fun y ↦
          (hPG g u _ (hσΦ g u) y).trans (hτΨ g (P u) y).symm) s =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe (fun g u ↦ ⟨σ g u, hσΦ g u⟩) hPG hcE hcF := by
  have hPG' (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : P (σ g u) = τ g (P u) :=
    ContMDiffSection.ext fun y ↦ (hPG g u _ (hσΦ g u) y).trans (hτΨ g (P u) y).symm
  obtain ⟨hcl, hf, hF, h⟩ :=
    isClosed_and_exists_sectionChartSobolevEquivariantIndex_eq_equivariantIndex hμ he ψ t ρ hρ b hψ
      hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hP hPe (fun g u ↦ ⟨σ g u, hσΦ g u⟩) hPG hcE hcF
  have hT : (Representation.sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ hρψ he' φ t' χ hχ
      b' hτ hφ hχφ hP hPG' (sub_self m).symm.le).toContinuousLinearMap.IsFredholm := by
    rw [Representation.toContinuousLinearMap_sectionChartSobolevIntertwiningMap, ← sub_self m]
    exact hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ _
  rw [h, sectionChartSobolevScaleEquivariantIndex_eq he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ
    hσs hτ hτs hP hPe hPG' m s,
    sectionChartSobolevScaleEquivariantIndex_eq_equivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ hσ hσs hτ hτs hP hPe hPG' (sub_self m).symm hT]
  -- `H^m(M; E)` is the graph space of the realization, and `H⁰(M; F)` is `L²(F, μ)`.
  let S := ContinuousLinearMap.domainOperatorGraphSpaceEquiv hcl
  let Z := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  refine equivariantIndex_eq_of_regularity _ _ _ _ _ _ (i := S) (j := Z)
    (fun x ↦ ?_) (fun g x ↦ ?_) (fun g y ↦ ?_) S.injective Z.injective Z.surjective.denseRange
    fun x _ _ ↦ S.surjective x
  · rw [LinearPMap.graphSndIntertwiningMap_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_domainOperatorGraphSpaceEquiv_apply]
    simp [Z]
  · -- An element of the graph space is determined by its first coordinate.
    refine LinearPMap.graphFst_injective _ ?_
    rw [LinearPMap.graphFst_graphSpaceRepresentation_apply, LinearPMap.graphFst_apply,
      LinearPMap.graphFst_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_domainOperatorGraphSpaceEquiv_apply,
      ContinuousLinearMap.coe_domainOperatorGraphSpaceEquiv_apply]
    simp [
      Representation.sectionChartSobolevToLpSection_sectionChartSobolevRepresentation hμ he ψ t ρ hρ
        b hσ hψ hρψ Φ hμG hσΦ]
  · simpa [Z] using
      Representation.sectionChartSobolevToLpSection_sectionChartSobolevRepresentation hμ he' φ t' χ
        hχ b' hτ hφ hχφ Ψ hμG hτΨ le_rfl g y

end L2

end TauCeti

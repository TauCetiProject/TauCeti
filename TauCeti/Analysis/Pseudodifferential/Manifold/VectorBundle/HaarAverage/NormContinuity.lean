/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Representation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction
public import TauCeti.RepresentationTheory.Compact.Intertwiner.NormContinuous
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Bochner
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Continuity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Equivariant
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Geometry.Diffeomorphism.Action

/-!
# Conjugation by a compact group is continuous in the Sobolev operator norms

Let a compact Lie group `G` act smoothly on a compact manifold `M` of positive dimension, and by
smooth isometric actions on complex vector bundles `E` and `F` over `M`. Write `σ` and `τ` for the
representations of `G` on the smooth sections of `E` and `F`, and also for their extensions to the
Sobolev spaces `H^s(M; E)` and `H^q(M; F)` (`TauCeti.sectionChartSobolevRepresentation`). These
extensions are strongly continuous, but in general not continuous in the operator norm.

For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and `q ≤ s - m`, this
file proves that the conjugates `τ g ∘ P ∘ σ g⁻¹ : H^s(M; E) → H^q(M; F)` do depend continuously on
`g` in the operator norm. In the language of representations, the extension of `P` is a continuous
vector (`ContRepresentation.continuousVectors`) of the representation of `G` on the bounded
operators `H^s(M; E) → H^q(M; F)` by conjugation (`ContRepresentation.linHom`). The same then holds
for all operators in the closure of the classical operators of order `m` in the operator norm.

It follows that the Haar average of `P` is a Bochner integral in the Banach space of bounded
operators `H^s(M; E) → H^q(M; F)`, not only vector by vector. Averaging also shows that a limit of
classical operators of order `m` in the operator norm which commutes with `G` is a limit of
classical operators of order `m` that commute with `G`.

## Main results

* `TauCeti.sectionChartSobolevExtension_mem_continuousVectors_linHom`: the conjugates of a classical
  operator are continuous in the operator norm.
* `TauCeti.closure_sectionChartSobolevExtension_subset_continuousVectors_linHom`: the same for
  limits of classical operators.
* `TauCeti.sectionChartSobolevExtension_eq_integral_linHom`: the Haar average as a Bochner integral
  of operators.
* `TauCeti.closure_sectionChartSobolevExtension_inter_intertwining`: equivariant limits of classical
  operators are limits of equivariant classical operators.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6), pp. 516–517 (continuity of conjugation and averaging over a compact
  group, for the closure of the pseudodifferential operators in the Sobolev operator norms).
-/

public section

noncomputable section

open Bundle ContRepresentation MeasureTheory Set
open scoped ContDiff Manifold Distributions

namespace TauCeti

section Conjugation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {G : Type*} [Group G]
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {a a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m s q : ℝ}

/-- **The conjugate of an extension is the extension of the conjugate.** Let a group `G` act on the
smooth sections of `E` and `F` by representations `σ` and `τ` covering diffeomorphisms of `M`, and
let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`. For `q ≤ s - m`, the
conjugate by `g` of the extension `H^s(M; E) → H^q(M; F)` of `P` is the extension of
`τ g ∘ P ∘ σ g⁻¹`. -/
theorem linHom_sectionChartSobolevExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hq : q ≤ s - m) (g : G) :
    linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (τ g ∘ₗ P ∘ₗ σ g⁻¹) s q :=
  (LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    rw [linHom_apply_apply]
    simp only [sectionChartSobolevRepresentation_toSectionChartSobolevSpace,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq,
      LinearMap.comp_apply]).symm

/-- **Continuous families of conjugates are norm continuous.** Let a topological group `G` act on
the smooth sections of `E` and `F` by representations `σ` and `τ` covering diffeomorphisms of `M`.
If the conjugates `τ g ∘ P ∘ σ g⁻¹` of a classical pseudodifferential operator `P` of order `m` are
classical operators of order `m` depending continuously on `g`, then for `q ≤ s - m` the conjugates
of the extension `H^s(M; E) → H^q(M; F)` of `P` depend continuously on `g` in the operator norm. -/
theorem sectionChartSobolevExtension_mem_continuousVectors_linHom_of_continuousMap [NeZero n]
    [TopologicalSpace G]
    {Q : C(G, sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m)} (hQ : ∀ g, (Q g).val = τ g ∘ₗ P ∘ₗ σ g⁻¹) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∈
      (linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q)).continuousVectors := by
  have hP : P ∈ sectionClassicalPseudodifferentialOperators m := by
    have h := (Q 1).property
    rwa [hQ, inv_one, map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id,
      LinearMap.id_comp, LinearMap.comp_id] at h
  have hcont := (sectionClassicalPseudodifferentialOperators.continuous_sectionChartSobolevExtension
    (he := he) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hψ hρψ
    hq).comp Q.continuous
  refine mem_continuousVectors.2 (hcont.congr fun g ↦ ?_)
  rw [linHom_sectionChartSobolevExtension hψ hρψ hφ hχφ hσ hτ hP hq, Function.comp_apply, hQ]

end Conjugation

section IsometricAction

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup IG ∞ G] [T2Space G] [CompactSpace G] [MulAction G M]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hσΦ : ∀ g u x, σ g u x = Φ g x (u (g⁻¹ • x))) (hτΨ : ∀ g v x, τ g v x = Ψ g x (v (g⁻¹ • x)))
  {a a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)
  {m s q : ℝ}

include hΦ hσΦ in
omit [NeZero n] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ EG]
  [IG.Boundaryless] [T2Space G] [CompactSpace G]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The representation on smooth sections given by a smooth isometric action is jointly smooth. -/
private theorem contMDiff_totalSpaceMk_representation_apply
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2) := by
  simp only [hσΦ]
  exact hΦ.contMDiff_apply_section (contMDiff_inv_smul IG 𝓘(ℝ, CoordinateSpace n) ∞) u.contMDiff

include hΦ hΨ hσΦ hτΨ

/-- **Conjugation is continuous in the Sobolev operator norms.** Let a compact Lie group `G` act
smoothly on a compact manifold `M` of positive dimension, and by smooth isometric actions `Φ` on `E`
and `Ψ` on `F`, with representations `σ` and `τ` on smooth sections. For a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and `q ≤ s - m`, the conjugates
`τ g ∘ P ∘ σ g⁻¹ : H^s(M; E) → H^q(M; F)` depend continuously on `g` in the operator norm. -/
theorem sectionChartSobolevExtension_mem_continuousVectors_linHom
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∈
      (linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q)).continuousVectors := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  obtain ⟨Q, hQ⟩ :=
    exists_continuousMap_sectionClassicalPseudodifferentialOperators_of_isContMDiff hΦ hΨ hP
  refine sectionChartSobolevExtension_mem_continuousVectors_linHom_of_continuousMap hψ hρψ hφ hχφ hσ
    hτ (Q := Q) (fun g ↦ LinearMap.ext fun v ↦ ContMDiffSection.ext fun x ↦ ?_) hq
  rw [hQ g (σ g⁻¹ v) v fun x ↦ by rw [← hσΦ, σ.self_inv_apply], ← hτΨ]
  rfl

variable [IsTopologicalGroup G]

/-- **Conjugation is norm continuous on limits of classical operators.** For smooth isometric
actions of a compact Lie group `G` as in
`TauCeti.sectionChartSobolevExtension_mem_continuousVectors_linHom`, let
`T : H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, be a limit in the operator norm of classical
pseudodifferential operators of order `m`. Then the conjugates `τ g ∘ T ∘ σ g⁻¹` depend continuously
on `g` in the operator norm. -/
theorem closure_sectionChartSobolevExtension_subset_continuousVectors_linHom (hq : q ≤ s - m) :
    closure ((fun P ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) ''
        (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m : Set (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯))) ⊆
      (linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q)).continuousVectors :=
  closure_minimal (image_subset_iff.2 fun _ hP ↦
      sectionChartSobolevExtension_mem_continuousVectors_linHom hψ hρψ hφ hχφ hΦ hΨ hσΦ hτΨ hσ hτ
        hP hq)
    (isClosed_continuousVectors_linHom
      (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ
        (contMDiff_totalSpaceMk_representation_apply hΦ hσΦ) s)
      (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ
        (contMDiff_totalSpaceMk_representation_apply hΨ hτΨ) q))

omit [NeZero n] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
omit hΦ hΨ hσΦ hτΨ in
/-- Real and complex scalars commute on `H^q(M; F)`. Instance search finds this only in the other
order: in this order it compares two real module structures on `H^q(M; F)` and runs out of
heartbeats. The real normed space of bounded operators into `H^q(M; F)` needs it. -/
local instance instSMulCommClassSectionChartSobolevSpace :
    SMulCommClass ℂ ℝ (sectionChartSobolevSpace he' φ t' χ hχ b' q) :=
  SMulCommClass.symm ℝ ℂ _

variable [MeasurableSpace G] [BorelSpace G]

/-- **The Haar average is a Bochner integral of operators.** For smooth isometric actions of a
compact Lie group `G` as in `TauCeti.sectionChartSobolevExtension_mem_continuousVectors_linHom`, let
`P` be a classical pseudodifferential operator of order `m`, and let `Q : Γ(E) → Γ(F)` be its Haar
average, `ℓ (Q u x) = ∫ ℓ (τ g (P (σ g⁻¹ u)) x) dν(g)` for every continuous linear functional `ℓ` on
`F_x`. For `q ≤ s - m`, the extension of `Q` is the Bochner integral `∫ τ g ∘ P ∘ σ g⁻¹ dν(g)` in
the Banach space of bounded operators `H^s(M; E) → H^q(M; F)`. -/
theorem sectionChartSobolevExtension_eq_integral_linHom
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u x (ℓ : F x →L[ℂ] ℂ), ℓ (Q u x) = ∫ g, ℓ (τ g (P (σ g⁻¹ u)) x) ∂haarProb G)
    (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q =
      ∫ g, linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) ∂haarProb G := by
  have hσG := contMDiff_totalSpaceMk_representation_apply hΦ hσΦ
  have hτG := contMDiff_totalSpaceMk_representation_apply hΨ hτΨ
  rw [← averageOperator_sectionChartSobolevExtension_eq hψ hρψ hφ hχφ hσ hτ hσG hτG hP hPQ hq]
  exact averageOperator_eq_integral_linHom _ _
    (sectionChartSobolevExtension_mem_continuousVectors_linHom hψ hρψ hφ hχφ hΦ hΨ hσΦ hτΨ hσ hτ
      hP hq)

omit [MeasurableSpace G] [BorelSpace G]

/-- A classical operator has a Haar average, which is an equivariant classical operator. -/
private theorem exists_average
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    [CompactSpace M] [MeasurableSpace G] [BorelSpace G]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m, (∀ g u, Q (σ g u) = τ g (Q u)) ∧
        ∀ u x (ℓ : F x →L[ℂ] ℂ), ℓ (Q u x) = ∫ g, ℓ (τ g (P (σ g⁻¹ u)) x) ∂haarProb G := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  obtain ⟨Q, hQ, hPQ, hQG⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
      (IG := IG) (haarProb G) (ρ := Diffeomorph.smulMonoidHom 𝓘(ℝ, CoordinateSpace n) ∞ G M)
      (Φ := fun g x ↦ (Ψ g x).toContinuousLinearMap)
      (Ψ := fun g x ↦ ((Φ.linearIsometryEquiv g x).symm.toContinuousLinearEquiv :
        E x →L[ℂ] E (g⁻¹ • x)))
      (contMDiff_inv_smul IG 𝓘(ℝ, CoordinateSpace n) ∞)
      (IsometricBundleAction.isContMDiff_iff.1 hΨ) hΦ.contMDiffOn_linearIsometryEquiv_symm
      (fun g ↦ σ g⁻¹)
      (fun g u x ↦ (hσΦ g⁻¹ u _).trans (Φ.linearIsometryEquiv_symm_apply_section g u x).symm)
      Φ Ψ (fun _ _ _ ↦ rfl) (fun g ↦ hσΦ g⁻¹) hP
  refine ⟨Q, hQ, fun g u ↦ ContMDiffSection.ext fun x ↦ ?_, fun u x ℓ ↦ ?_⟩
  · rw [hQG g u (σ g u) (hσΦ g u), hτΨ]
  · simp only [hτΨ, (hPQ u x ℓ).2]

/-- **Equivariant limits of classical operators are limits of equivariant classical operators.** For
smooth isometric actions of a compact Lie group `G` as in
`TauCeti.sectionChartSobolevExtension_mem_continuousVectors_linHom` and `q ≤ s - m`, a bounded
operator `H^s(M; E) → H^q(M; F)` that commutes with `G` and is a limit in the operator norm of
classical pseudodifferential operators of order `m` is a limit of classical operators of order `m`
that commute with `G`, and conversely. -/
theorem closure_sectionChartSobolevExtension_inter_intertwining (hq : q ≤ s - m) :
    closure ((fun P ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) ''
        (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m : Set (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯))) ∩
      {T | ∀ g, T ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
        sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T} =
    closure ((fun P ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) ''
      {P | P ∈ sectionClassicalPseudodifferentialOperators m ∧ ∀ g u, P (σ g u) = τ g (P u)}) := by
  borelize G
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  have hσG := contMDiff_totalSpaceMk_representation_apply hΦ hσΦ
  have hτG := contMDiff_totalSpaceMk_representation_apply hΨ hτΨ
  refine Subset.antisymm (fun T ⟨hT, hTG⟩ ↦ ?_) (subset_inter
    (closure_mono (image_mono fun P hP ↦ hP.1)) (closure_minimal ?_ ?_))
  · -- The average of `T` is `T`, and averaging is continuous and maps classical operators to
    -- equivariant classical operators.
    rw [← averageOperator_eq_self _
      (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσG s) _
      (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτG q) T hTG]
    refine map_mem_closure (continuous_averageOperator _ _ _ _) hT ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, hQG, hPQ⟩ := exists_average hΦ hΨ hσΦ hτΨ hP
    exact ⟨Q, ⟨hQ, hQG⟩,
      (averageOperator_sectionChartSobolevExtension_eq hψ hρψ hφ hχφ hσ hτ hσG hτG hP hPQ hq).symm⟩
  · rintro _ ⟨P, ⟨hP, hPG⟩, rfl⟩ g
    exact sectionChartSobolevExtension_comp_sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ
      hσ he' φ t' χ hχ b' hφ hχφ τ hτ hP (hPG g) hq
  · simp only [ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)

end IsometricAction

end TauCeti

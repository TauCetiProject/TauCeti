/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Representation
public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.SmoothFamily

/-!
# Haar averages of operators between bundles as Bochner integrals

Let `M` be a compact manifold modelled on `ℝⁿ`, and `E` and `F` smooth complex vector bundles of
finite rank over `M`. Let a compact Lie group `G` act on the smooth sections of `E` and of `F` by
representations `σ` and `τ` covering diffeomorphisms of `M`, smoothly in `g` and the point jointly.
The Haar average of a pseudodifferential operator `P : Γ(E) → Γ(F)` is the operator `Q` given
pointwise and weakly by

`ℓ (Q u x) = ∫ ℓ (τ g (P (σ g⁻¹ u)) x) dν(g)`

for every linear functional `ℓ` on the fibre `F_x`, with `ν` the normalized Haar measure of `G`.
For actions through isometries of the fibres, `(τ g v)(x) = Ψ g x (v (g⁻¹ x))`, this is the average
which exists as an equivariant classical operator of the order of `P` by
`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq` in
`TauCeti`.
This file identifies it with the average of the bounded operators defined by `P` between Sobolev
spaces. For `P` classical of order `m` and `q ≤ s - m`, and for the representations of `G` on
`H^s(M; E)` and `H^q(M; F)` extending `σ` and `τ` (`TauCeti.sectionChartSobolevRepresentation`), the
operator `Q` extends to `H^s(M; E) → H^q(M; F)`, and there

`Q z = ∫ τ g (P (σ g⁻¹ z)) dν(g)`,

a Bochner integral in `H^q(M; F)`, for every `z` in `H^s(M; E)`
(`TauCeti.sectionChartSobolevExtension_apply_eq_integral_of_forall_apply_eq_integral`). In terms of
averages of operators between representations (`ContRepresentation.averageOperator`), the extension
of the average is the average of the extension
(`TauCeti.averageOperator_sectionChartSobolevExtension_eq`).

**Operator norms.** The representations on the Sobolev spaces are uniformly bounded but in general
not unitary, so averaging can increase operator norms, though only by a factor `C` depending on `s`
and `q` and not on the operator (`TauCeti.exists_norm_sectionChartSobolevExtension_average_le`).
The distance to an operator `T : H^s(M; E) → H^q(M; F)` commuting with the actions also grows at
most by a constant factor (`TauCeti.exists_norm_sectionChartSobolevExtension_average_sub_le`).
Hence, if classical operators approximate such a `T` in operator norm, then so do their averages
(`TauCeti.tendsto_sectionChartSobolevExtension_average`): approximations of an equivariant operator
can be made equivariant.

## Main results

* `TauCeti.averageOperator_sectionChartSobolevExtension_eq`: the average of the extension of `P` is
  the extension of the average of `P`.
* `TauCeti.sectionChartSobolevExtension_apply_eq_integral_of_forall_apply_eq_integral`: the
  extension of the average as a Bochner integral.
* `TauCeti.exists_norm_sectionChartSobolevExtension_average_le`,
  `TauCeti.exists_norm_sectionChartSobolevExtension_average_sub_le` and
  `TauCeti.tendsto_sectionChartSobolevExtension_average`: operator norms of averages.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact
  group).
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Topology
open scoped ContDiff Manifold Distributions

namespace TauCeti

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
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [IsManifold IG ∞ G]
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {a a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)
  (hσG : ∀ u, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n))
    (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞ fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2))
  (hτG : ∀ v, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n))
    (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞ fun z : G × M ↦ TotalSpace.mk' W z.2 (τ z.1 v z.2))

/-! ### The average as a Bochner integral -/

section Bochner

variable {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

/-- **The extension of the average is the average of the extension.** Let a compact Lie group `G`
act on the smooth sections of `E` and `F` by representations `σ` and `τ` covering diffeomorphisms of
`M`, jointly smoothly, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order
`m`. If the linear operator `Q : Γ(E) → Γ(F)` is the Haar average of `P`,
`ℓ (Q u x) = ∫ ℓ (τ g (P (σ g⁻¹ u)) x) dν(g)` for every continuous linear functional `ℓ` on `F_x`,
then for `q ≤ s - m` the Haar average (`ContRepresentation.averageOperator`) of the extension
`H^s(M; E) → H^q(M; F)` of `P` is the extension of `Q`. -/
theorem averageOperator_sectionChartSobolevExtension_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u x (ℓ : F x →L[ℂ] ℂ), ℓ (Q u x) = ∫ g, ℓ (τ g (P (σ g⁻¹ u)) x) ∂haarProb G)
    {s q : ℝ} (hq : q ≤ s - m) :
    ContRepresentation.averageOperator
        (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσG s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q)
        (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτG q)
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q := by
  refine (LinearMap.rangeClosureExtension_eq _ fun u ↦ ?_).symm
  -- The moved sections `τ g⁻¹ (P (σ g u))` are the values at a smooth section of the extensions of
  -- all orders, so they depend continuously on `g` in every Sobolev space.
  have hcont (r : ℝ) : Continuous fun g ↦
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (τ g⁻¹ (P (σ g u))) := by
    have h := (ContRepresentation.continuous_apply_prod
      (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτG r)).comp
        (continuous_inv.prodMk
          ((sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P (r + m) r).continuous.comp
            (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσG
              (r + m) (toSectionChartSobolevSpace he ψ t ρ hρ b (r + m) u))))
    simpa only [Function.comp_def, sectionChartSobolevRepresentation_toSectionChartSobolevSpace,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ
        (add_sub_cancel_right r m).ge] using h
  have hr : (n : ℝ) < 2 * (max q n + 1) := by
    linarith [le_max_right q (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  rw [ContRepresentation.averageOperator_apply]
  simp only [sectionChartSobolevRepresentation_toSectionChartSobolevSpace,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq]
  refine (toSectionChartSobolevSpace_eq_integral_of_forall_apply_eq_integral
    hr ((le_max_left _ _).trans (by linarith))
    ((hcont _).integrable_of_hasCompactSupport (.of_compactSpace _)) fun x ℓ ↦ ?_).symm
  rw [hPQ, ← integral_inv_eq_self _ (haarProb G)]
  simp only [inv_inv]

include hσG hτG in
/-- **The extension of the average is a Bochner integral.** Under the hypotheses of
`TauCeti.averageOperator_sectionChartSobolevExtension_eq`, the extension
`H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the Haar average `Q` of `P` sends `z` to the Bochner
integral `∫ τ g (P (σ g⁻¹ z)) dν(g)` in `H^q(M; F)`. -/
theorem sectionChartSobolevExtension_apply_eq_integral_of_forall_apply_eq_integral
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u x (ℓ : F x →L[ℂ] ℂ), ℓ (Q u x) = ∫ g, ℓ (τ g (P (σ g⁻¹ u)) x) ∂haarProb G)
    {s q : ℝ} (hq : q ≤ s - m) (z : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q z =
      ∫ g, sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q
          (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g⁻¹ z)) ∂haarProb G := by
  rw [← averageOperator_sectionChartSobolevExtension_eq hψ hρψ hφ hχφ hσ hτ hσG hτG hP hPQ hq,
    ContRepresentation.averageOperator_apply, ← integral_inv_eq_self _ (haarProb G)]
  simp only [inv_inv]

end Bochner

/-! ### Operator norms of averages -/

include hψ hρψ hφ hχφ hσ hτ hσG hτG

/-- **Averaging is bounded in operator norm on the Sobolev scale.** For actions of a compact Lie
group `G` on the smooth sections of `E` and `F` as in
`TauCeti.averageOperator_sectionChartSobolevExtension_eq` and real `s` and `q`, there is a constant
`C` such that for every classical pseudodifferential operator `P` of order `m ≤ s - q`, the
extensions to `H^s(M; E) → H^q(M; F)` of `P` and of its Haar average `Q` satisfy
`‖Q‖ ≤ C ‖P‖`. -/
theorem exists_norm_sectionChartSobolevExtension_average_le (s q : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (m : ℝ)
      (P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      q ≤ s - m → P ∈ sectionClassicalPseudodifferentialOperators m →
      (∀ u x (ℓ : F x →L[ℂ] ℂ), ℓ (Q u x) = ∫ g, ℓ (τ g (P (σ g⁻¹ u)) x) ∂haarProb G) →
      ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q‖ ≤
        C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q‖ := by
  obtain ⟨C, hC0, hC⟩ := ContRepresentation.exists_norm_averageOperator_le _
    (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσG s) _
    (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτG q)
  refine ⟨C, hC0, fun m P Q hq hP hPQ ↦ ?_⟩
  rw [← averageOperator_sectionChartSobolevExtension_eq hψ hρψ hφ hχφ hσ hτ hσG hτG hP hPQ hq]
  exact hC _

/-- **Averaging and the distance to equivariant operators.** For actions of a compact Lie group `G`
on the smooth sections of `E` and `F` as in
`TauCeti.averageOperator_sectionChartSobolevExtension_eq` and real `s` and `q`, there is a constant
`C` such that for every bounded operator `T : H^s(M; E) → H^q(M; F)` commuting with the actions of
`G`, and every classical pseudodifferential operator `P` of order `m ≤ s - q`, the extensions to
`H^s(M; E) → H^q(M; F)` of `P` and of its Haar average `Q` satisfy `‖Q - T‖ ≤ C ‖P - T‖`. -/
theorem exists_norm_sectionChartSobolevExtension_average_sub_le (s q : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' q,
      (∀ g, T ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
        sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T) →
      ∀ (m : ℝ)
        (P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
        q ≤ s - m → P ∈ sectionClassicalPseudodifferentialOperators m →
        (∀ u x (ℓ : F x →L[ℂ] ℂ), ℓ (Q u x) = ∫ g, ℓ (τ g (P (σ g⁻¹ u)) x) ∂haarProb G) →
        ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q - T‖ ≤
          C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q - T‖ := by
  obtain ⟨C, hC0, hC⟩ := ContRepresentation.exists_norm_averageOperator_sub_le _
    (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσG s) _
    (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτG q)
  refine ⟨C, hC0, fun T hT m P Q hq hP hPQ ↦ ?_⟩
  rw [← averageOperator_sectionChartSobolevExtension_eq hψ hρψ hφ hχφ hσ hτ hσG hτG hP hPQ hq]
  exact hC _ ⟨T, hT⟩

/-- **Averages of approximations of an equivariant operator.** Let `T : H^s(M; E) → H^q(M; F)` be a
bounded operator commuting with the actions of a compact Lie group `G`, as in
`TauCeti.averageOperator_sectionChartSobolevExtension_eq`. If the extensions of classical
pseudodifferential operators `P k`, of orders at most `s - q`, tend to `T` in operator norm, then so
do the extensions of their Haar averages `Q k`. -/
theorem tendsto_sectionChartSobolevExtension_average {s q : ℝ}
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q}
    (hT : ∀ g, T ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T)
    {K : Type*} {l : Filter K} {m : K → ℝ}
    {P Q : K → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hq : ∀ k, q ≤ s - m k) (hP : ∀ k, P k ∈ sectionClassicalPseudodifferentialOperators (m k))
    (hPQ : ∀ k u x (ℓ : F x →L[ℂ] ℂ),
      ℓ (Q k u x) = ∫ g, ℓ (τ g (P k (σ g⁻¹ u)) x) ∂haarProb G)
    (h : Tendsto (fun k ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P k) s q) l
      (𝓝 T)) :
    Tendsto (fun k ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (Q k) s q) l
      (𝓝 T) := by
  have hlim := ((ContRepresentation.continuous_averageOperator _
    (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσG s) _
    (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτG
      q)).tendsto T).comp h
  rw [ContRepresentation.averageOperator_eq_self _ _ _ _ T hT] at hlim
  exact hlim.congr fun k ↦
    averageOperator_sectionChartSobolevExtension_eq hψ hρψ hφ hχφ hσ hτ hσG hτG (hP k) (hPQ k)
      (hq k)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Besov
public import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LocalizedChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.LocalizedChangeOfVariables

/-!
# Interior elliptic estimates between vector bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, which need not be compact, let `E`, `F` be
smooth complex vector bundles over `M` with finite-dimensional model fibres `V` and `W`, and let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
(`TauCeti.IsSectionClassicalElliptic`). A smooth section `u` of `E` is read in a chart `e` through
a cutoff `φ`, a trivialization `t'` of `E` with a cutoff `χ` supported in its base set, and a
functional `ℓ` on `V`, as the Schwartz function `φ · (χ ℓ(t' u) ∘ e⁻¹)` on `ℝⁿ`
(`Bundle.Trivialization.cutoffFrameCoeff`). This file proves the **interior elliptic estimate**:
there is a compact set `K ⊆ M`, depending only on `P`, `e` and `φ`, such that for finitely many
cutoffs `ψᵢ` in charts `e'ᵢ` whose readings `ψᵢ ∘ e'ᵢ` on `M` add up to `1` on `K`, with
trivializations `tᵢ` of `F` and a basis `(c_k)` of `W`, and a second such family `ψ'ᵢ`, `e''ᵢ`,
`t''ᵢ` for `E`, with a basis `(b_k)` of `V`, for all real `s` and `r` and `1 < p < ∞` there is a
constant `C` with

`‖φ · (χ ℓ(t' u) ∘ e⁻¹)‖_{H^{s + m,p}} ≤`
`  C (∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ c_k*(tᵢ (P u)) ∘ e'ᵢ⁻¹)‖_{H^{s,p}} +`
`    ∑ᵢ ∑ₖ ‖ψ'ᵢ · (ρ'ᵢ b_k*(t''ᵢ u) ∘ e''ᵢ⁻¹)‖_{H^{r,p}})`

for every smooth section `u` of `E`
(`IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`),
and likewise in the Besov norms `B^s_{p,∞}`, `1 ≤ p ≤ ∞`, which at `p = ∞` are the Hölder–Zygmund
norms
(`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`). The
order `s + m` norm of `u` near the support of `φ` is controlled by the order `s` norm of `P u`
and an arbitrarily weak norm of `u`, both on the compact set `K`, with no global hypothesis on
`u`. Cutoffs adding up to `1` on `K` exist (`IsCompact.exists_sum_cutoffPullback_eq_one`). On a
compact manifold, cutoffs adding up to `1` everywhere serve for every `K`, and the estimate is the
elliptic estimate
`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`.
These are the bundle forms of the scalar interior estimate
`TauCeti.IsClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`.

The proof is the parametrix argument of the compact case, localized by proper support. A
parametrix `Q : Γ(F) → Γ(E)` of `P`, of order `-m`, has `R = Q ∘ P - 1` of every order `-N`
(`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`),
so `u = Q (P u) - R u`. Both `Q` and `R` are properly supported, so near the support of `φ` the
readings of `Q (P u)` and `R u` only depend on `P u` and `u` on a compact set `K`
(`TauCeti.IsSectionProperlySupported.exists_isCompact_forall_eqOn`), and the chart-patching
estimate for cutoffs adding up to `1` on `K`
(`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn`) bounds them by the
readings of `P u` in order `s` and of `u` in order `r`, since `R` has an order `-N` with
`s + m ≤ r + N`. As for the compact case, the argument is carried out once for abstract norms
`‖Ls ·‖`, `‖Lr ·‖` and `‖Lt ·‖` on `𝓢(ℝⁿ, ℂ)`
(`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn`).

## Main results

* `TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn`: the interior
  estimate for a left parametrix and abstract norms, for readings adding up to `1` on a set `K` on
  which the parametrix and its remainder see their inputs.
* `IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`:
  the interior elliptic estimate in `H^{s,p}` norms, `1 < p < ∞`, on a σ-compact manifold.
* `TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`: the
  interior elliptic estimate in `B^s_{p,∞}` norms, `1 ≤ p ≤ ∞`, on a σ-compact manifold.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (4.6)–(4.11),
  (3.32)–(3.34) and §8, and Lecture II, (3.1)–(3.8).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (properly supported operators, parametrices and operators between bundles).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m N : ℝ} {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- **The interior elliptic estimate between bundles, for abstract norms.** Let `Ls`, `Lr` and `Lt`
be linear maps out of `𝓢(ℝⁿ, ℂ)` into normed spaces, with `Ls` and `Lr` injective and every
localized change of variables bounded in `‖Ls ·‖` and in `‖Lr ·‖`. Suppose that for every symbol `a`
with compact spatial support, `‖Lt (Op(a) w)‖ ≤ A ‖Ls w‖` when `a` has order `-m`, and
`‖Lt (Op(a) w)‖ ≤ A ‖Lr w‖` when `a` has order `-N`. Let `P : Γ(E) → Γ(F)` be linear with a left
parametrix `Q : Γ(F) → Γ(E)`, a classical pseudodifferential operator of order `-m` such that
`R = Q ∘ P - 1` has order `-N`.

Let `φ` be a cutoff in a chart `e`, and `K ⊆ M` a set such that `Q v` and `Q w` agree on
`e⁻¹(supp φ)` whenever `v` and `w` agree on `K`, and likewise for `R`. Read `P u` through cutoffs
`ψᵢ` in charts `e'ᵢ` whose readings `ψᵢ ∘ e'ᵢ` on `M` add up to `1` on `K`, trivializations `tᵢ` of
`F` with smooth functions `ρᵢ` supported in their base sets and equal to `1` on `e'ᵢ⁻¹(supp ψᵢ)`,
and a basis `(c_k)` of `W`; read `u` through a second such family `ψ'ᵢ`, `e''ᵢ`, `t''ᵢ`, `ρ'ᵢ` for
`E`, with a basis `(b_k)` of `V`. For a trivialization `t'` of `E` with a cutoff `χ` and a
functional `ℓ` on `V`, there is a constant `C` such that every smooth section `u` of `E` satisfies

`‖Lt (φ · (χ ℓ(t' u) ∘ e⁻¹))‖ ≤`
`  C (∑ᵢ ∑ₖ ‖Ls (ψᵢ · (ρᵢ c_k*(tᵢ (P u)) ∘ e'ᵢ⁻¹))‖ +`
`    ∑ᵢ ∑ₖ ‖Lr (ψ'ᵢ · (ρ'ᵢ b_k*(t''ᵢ u) ∘ e''ᵢ⁻¹))‖)`. -/
theorem exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn
    {Xs Xr Y Gs Gr Gt : Type*} [NormedAddCommGroup Xs] [NormedSpace ℂ Xs]
    [NormedAddCommGroup Xr] [NormedSpace ℂ Xr] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FunLike Gs 𝓢(CoordinateSpace n, ℂ) Xs] [LinearMapClass Gs ℂ 𝓢(CoordinateSpace n, ℂ) Xs]
    [FunLike Gr 𝓢(CoordinateSpace n, ℂ) Xr] [LinearMapClass Gr ℂ 𝓢(CoordinateSpace n, ℂ) Xr]
    [FunLike Gt 𝓢(CoordinateSpace n, ℂ) Y] [LinearMapClass Gt ℂ 𝓢(CoordinateSpace n, ℂ) Y]
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-N))
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcovs : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    {Lr : Gr} (hLr : Function.Injective Lr)
    (hcovr : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Lr v‖ ≤ C * ‖Lr u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ (-m), ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    (hqN : ∀ a : Symbol n ℂ ℂ (-N), ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Lr w‖)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {K : Set M}
    (hQK : ∀ v w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      (∀ x ∈ K, v x = w x) → ∀ x ∈ e.symm '' tsupport φ, Q v x = Q w x)
    (hRK : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ x ∈ K, u x = v x) → ∀ x ∈ e.symm '' tsupport φ, Q (P u) x - u x = Q (P v) x - v x)
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1)
    {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
    {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ))
    (hψ' : ∀ x ∈ K, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1)
    (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
    (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet)
    (hρψ' : ∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1)
    {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖ ≤
        C * (∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap (P u)))‖ +
          ∑ i, ∑ k, ‖Lr ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
            ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap u))‖) := by
  -- The mapping estimates for `Q`, from order `s` to order `s + m`, and for `R = Q ∘ P - 1`, near
  -- the support of `φ`.
  obtain ⟨A, hA⟩ := exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn hQ hLs
    hcovs Lt hq he φ hQK t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c
  obtain ⟨B, hB⟩ := exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn hQP hLr
    hcovr Lt hqN he φ (fun u v huv x hx ↦ by simpa using hRK u v huv x hx) t' χ hχ ℓ he'' ψ' hψ'
    t'' ρ' hρ' hρψ' b
  set R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    Q ∘ₗ P - LinearMap.id with hRdef
  refine ⟨|A| + |B|, fun u ↦ ?_⟩
  set X := ∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
    ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap (P u)))‖
  set Y := ∑ i, ∑ k, ‖Lr ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
    ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap u))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- The reading of `u = Q (P u) - R u` is split accordingly.
  have hsplit : u = Q (P u) - R u := by simp [hRdef]
  calc ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖
      ≤ ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (Q (P u))))‖ +
          ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (R u)))‖ := by
        conv_lhs => rw [hsplit, map_sub, map_sub, map_sub]
        exact norm_sub_le _ _
    _ ≤ A * X + B * Y := add_le_add (hA (P u)) (hB u)
    _ ≤ |A| * X + |B| * Y := by gcongr <;> exact le_abs_self _
    _ ≤ (|A| + |B|) * (X + Y) := by
        have := mul_nonneg (abs_nonneg A) hY
        have := mul_nonneg (abs_nonneg B) hX
        nlinarith

/-- An elliptic operator between bundles on a σ-compact manifold has a parametrix `Q` of order `-m`
and a compact set `K` such that, near the support of a cutoff `φ` in a chart `e`, `Q` and
`R = Q ∘ P - 1` only see their inputs on `K`; `R` has every order `-N`. -/
private theorem IsSectionClassicalElliptic.exists_parametrix_isCompact_forall_eqOn
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators (V := W) (E := F) (W := V) (F := E) (-m),
      (∀ N : ℕ, Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-N)) ∧
      ∃ K : Set M, IsCompact K ∧
        (∀ v w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
          (∀ x ∈ K, v x = w x) → ∀ x ∈ e.symm '' tsupport φ, Q v x = Q w x) ∧
        ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          (∀ x ∈ K, u x = v x) → ∀ x ∈ e.symm '' tsupport φ,
            Q (P u) x - u x = Q (P v) x - v x := by
  obtain ⟨Q, hQ, hQN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  obtain ⟨K₁, hK₁, hQK⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1
    |>.exists_isCompact_forall_eqOn (e.isCompact_symm_image_tsupport φ)
  obtain ⟨K₂, hK₂, hRK⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 (hQN 0).2).1
    |>.exists_isCompact_forall_eqOn (e.isCompact_symm_image_tsupport φ)
  exact ⟨Q, hQ, fun N ↦ (hQN N).2, K₁ ∪ K₂, hK₁.union hK₂,
    fun v w hvw ↦ hQK v w fun x hx ↦ hvw x (Or.inl hx),
    fun u v huv x hx ↦ by simpa using hRK u v (fun x hx ↦ huv x (Or.inr hx)) x hx⟩

/-- **The interior elliptic estimate between bundles, in `H^{s,p}`.** Let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` between bundles on a σ-compact
manifold, and `φ` a cutoff in a chart `e`. There is a compact set `K ⊆ M` with the following
property. Read `P u` through cutoffs `ψᵢ` in charts `e'ᵢ` whose readings `ψᵢ ∘ e'ᵢ` on `M`, extended
by `0`, add up to `1` on `K`, trivializations `tᵢ` of `F` with smooth functions `ρᵢ` supported in
their base sets and equal to `1` on `e'ᵢ⁻¹(supp ψᵢ)`, and a basis `(c_k)` of `W`; read `u` through a
second such family `ψ'ᵢ`, `e''ᵢ`, `t''ᵢ`, `ρ'ᵢ` for `E`, adding up to `1` on `K`, with a basis
`(b_k)` of `V`. For a trivialization `t'` of `E` with a cutoff `χ`, a functional `ℓ` on `V`,
`1 < p < ∞` and all real `s` and `r`, there is a constant `C` such that every smooth section `u` of
`E` satisfies

`‖φ · (χ ℓ(t' u) ∘ e⁻¹)‖_{H^{s + m,p}} ≤`
`  C (∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ c_k*(tᵢ (P u)) ∘ e'ᵢ⁻¹)‖_{H^{s,p}} +`
`    ∑ᵢ ∑ₖ ‖ψ'ᵢ · (ρ'ᵢ b_k*(t''ᵢ u) ∘ e''ᵢ⁻¹)‖_{H^{r,p}})`. -/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ K : Set M, IsCompact K ∧
      ∀ (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
        {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) →
      ∀ (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
        (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) →
      ∀ {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
        {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1) →
      ∀ (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
        (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1) →
      ∀ {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V)
        (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → ∀ s r : ℝ, ∃ C,
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
              (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖ ≤
            C * (∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
                ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
                  ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap
                    (P u)))‖ +
              ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM r p
                ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
                  ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap
                    u))‖) := by
  obtain ⟨Q, hQ, hQN, K, hK, hQK, hRK⟩ := hPe.exists_parametrix_isCompact_forall_eqOn hP φ
  refine ⟨K, hK, fun t' _ χ hχ ℓ κ _ e' he' ψ hψ t _ ρ hρ hρψ ι _ c κ' _ e'' he'' ψ' hψ' t'' _ ρ'
    hρ' hρψ' ι' _ b p _ hp hp_top s r ↦ ?_⟩
  -- `R` has an order `-N` with `s + m ≤ r + N`.
  have hN : s + m ≤ r - -(⌈s + m - r⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (s + m - r)]
  exact exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn hQ (hQN _)
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s p)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs hp hp_top s)
    (SchwartzMap.toBesselPotentialSpaceCLM_injective r p)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs hp hp_top r)
    _ (fun a ha ↦ ha.isUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le_of_le
      (sub_neg_eq_add s m).ge hp hp_top)
    -- `Op(a)` maps `H^{r,p}` to `H^{r + N,p}`, which embeds into `H^{s + m,p}`.
    (fun a ha ↦ ha.isUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le_of_le hN
      hp hp_top) he φ hQK hRK t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b

/-- **The interior elliptic estimate between bundles, in Besov and Hölder–Zygmund norms.** Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m` between bundles
on a σ-compact manifold, and `φ` a cutoff in a chart `e`. There is a compact set `K ⊆ M` with the
following property. Read `P u` and `u` through two families of cutoffs `ψᵢ`, `ψ'ᵢ` in charts adding
up to `1` on `K`, with trivializations `tᵢ` of `F` and `t''ᵢ` of `E` and bases `(c_k)` of `W` and
`(b_k)` of `V`, as in
`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`.
For a trivialization `t'` of `E` with a cutoff `χ`, a functional `ℓ` on `V`, `1 ≤ p ≤ ∞` and all
real `s` and `r`, there is a constant `C` such that every smooth section `u` of `E` satisfies

`‖φ · (χ ℓ(t' u) ∘ e⁻¹)‖_{B^{s + m}_{p,∞}} ≤`
`  C (∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ c_k*(tᵢ (P u)) ∘ e'ᵢ⁻¹)‖_{B^s_{p,∞}} +`
`    ∑ᵢ ∑ₖ ‖ψ'ᵢ · (ρ'ᵢ b_k*(t''ᵢ u) ∘ e''ᵢ⁻¹)‖_{B^r_{p,∞}})`.

For `p = ∞` these are the Hölder–Zygmund norms `𝒞^s = B^s_{∞,∞}`. -/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ K : Set M, IsCompact K ∧
      ∀ (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
        {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) →
      ∀ (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
        (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) →
      ∀ {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
        {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1) →
      ∀ (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
        (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1) →
      ∀ {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V)
        (β : ContDiffBump (0 : CoordinateSpace n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s r : ℝ), ∃ C,
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ‖SchwartzMap.toBesovSpaceCLM ℂ β (s + m) p ∞
              (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖ ≤
            C * (∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β s p ∞
                ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
                  ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap
                    (P u)))‖ +
              ∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β r p ∞
                ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
                  ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap
                    u))‖) := by
  obtain ⟨Q, hQ, hQN, K, hK, hQK, hRK⟩ := hPe.exists_parametrix_isCompact_forall_eqOn hP φ
  refine ⟨K, hK, fun t' _ χ hχ ℓ κ _ e' he' ψ hψ t _ ρ hρ hρψ ι _ c κ' _ e'' he'' ψ' hψ' t'' _ ρ'
    hρ' hρψ' ι' _ b β p _ s r ↦ ?_⟩
  -- `R` has an order `-N` with `s + m ≤ r + N`.
  have hN : s + m ≤ r - -(⌈s + m - r⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (s + m - r)]
  exact exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn hQ (hQN _)
    (SchwartzMap.toBesovSpaceCLM_injective ℂ β s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs β s p ∞)
    (SchwartzMap.toBesovSpaceCLM_injective ℂ β r p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs β r p ∞)
    _ (fun a ha ↦ ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le_of_le β
      (sub_neg_eq_add s m).ge p)
    -- `Op(a)` maps `B^r_{p,∞}` to `B^{r + N}_{p,∞}`, which embeds into `B^{s + m}_{p,∞}`.
    (fun a ha ↦ ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le_of_le β hN p)
    he φ hQK hRK t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b

end TauCeti

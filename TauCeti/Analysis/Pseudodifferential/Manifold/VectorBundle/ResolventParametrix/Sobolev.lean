/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification

/-!
# Seeley's resolvent parametrix on the Sobolev scale of a vector bundle

Let `P : Γ(V) → Γ(V)` be a real differential operator of order at most `2` on the smooth sections
of a real vector bundle `V` over a manifold `M` modelled on `ℝⁿ`, whose geometric principal symbol
is a negative scalar `q • id` at every nonzero covector, such as `1 + ∇*∇`, acting on the sections
of the complexification `ℂ ⊗ V` by complexification. For finitely many charts `eᵢ`, frames `tᵢ` of
`V` over their sources and cutoffs `φᵢ` whose readings add up to `1`, Seeley's resolvent parametrix
of `P - z` is the sum of the pullbacks through cutoffs `θᵢ` of
`ψᵢ · Op(Bₙ,ᵢ(z)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`, with matrix-valued symbols `Bₙ,ᵢ(z)` acting on the
readings of sections of `ℂ ⊗ V` in the real frames, and its remainder is bounded uniformly in the
spectral parameter `z`, down to `z = 0`, by the theorem of the namespace `TauCeti`
`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`.
This file extends the parametrix and its remainder to the Sobolev spaces `H^r(M; ℂ ⊗ V)`, as chart
quantizations on the Sobolev scale (`TauCeti.sectionChartSobolevQuantization`): this is the bundle
form of `TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`. Right
parametrices of `P - z` on the Sobolev scale, with uniformly bounded remainders and continuous in
`z`, are what Balakrishnan's integral for the negative powers of the realization of `P` takes as
input, in the namespace `TauCeti.IsSectionClassicalElliptic`:
`exists_negPow_eq_integral_sub_of_sub_smul_eq_add`.

**The Sobolev spaces.** The complex bundle `ℂ ⊗ V` has the complex frames `tᵢ,ℂ`, the
complexifications of the `tᵢ` (`Bundle.Trivialization.complexification`), and the real basis `b` of
the model fibre is a complex basis `b_ℂ` of the complexified model fibre
(`IsBaseChange.basis` of `TauCeti.Complexification.isBaseChange`). The Sobolev spaces
`H^r(M; ℂ ⊗ V)` are read through the `φᵢ`, the frames `tᵢ,ℂ`, the basis `b_ℂ` and functions `ρᵢ`
supported in the base sets of the `tᵢ` and equal to `1` on `eᵢ⁻¹(supp θᵢ)`. The matrix symbols
`Bₙ,ᵢ(z)` become symbols with values in the endomorphisms of the complexified model fibre by
conjugating with the coordinates in `b_ℂ`.

**The parametrix**, in the namespace `TauCeti`:
`exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`.
With `G(z) : H^r(M; ℂ ⊗ V) → H^{r + 2}(M; ℂ ⊗ V)` the chart quantization of the conjugated symbols
`Qᵢ(z) = ψᵢ Bₙ,ᵢ(z)` through the `φᵢ` and `θᵢ`, there are remainder symbols `Tᵢ(z)` of order `-N`
such that, with `R(z) : H^r(M; ℂ ⊗ V) → H^{r + N}(M; ℂ ⊗ V)` their chart quantization through the
`ψᵢ` and `θᵢ`, for every real `r`:

* `(P - z) G(z) = 1 + R(z)` for every spectral parameter `z` in a set `Λ` as above, where
  `P : H^{r + 2}(M; ℂ ⊗ V) → H^r(M; ℂ ⊗ V)` is the extension of `P`
  (`TauCeti.sectionChartSobolevExtension`);
* the operators `R(z)` are bounded uniformly in `z ∈ Λ`;
* `G(z)`, as an operator `H^r(M; ℂ ⊗ V) → H^{r + 1}(M; ℂ ⊗ V)`, depends continuously on `z ∈ Λ`.

On smooth sections the chart quantization of a conjugated symbol, read entry by entry in the complex
frame `tᵢ,ℂ`, is the operator acting on the readings in the real frame `tᵢ`: the components of the
reading of a section are the readings of its frame coefficients in `tᵢ,ℂ`
(`OpenPartialHomeomorph.cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification`), and pulling
back a function with values in `ℂ^ι` is summing its components against the cut-off frame sections
(`OpenPartialHomeomorph.sectionComplexCutoffPullback_ofContDiff_eq_sum_smul_cutoffFrameSection`).
So the identity on the Sobolev scale holds on the dense subspace of smooth sections, where it is
Seeley's identity, and hence everywhere.

## Main results

* `exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`, in
  the namespace `TauCeti`: Seeley's resolvent parametrix of `P - z` on the Sobolev scale of
  `ℂ ⊗ V`, with uniformly bounded remainders and continuous dependence on the spectral parameter.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§9–11 (the resolvent parametrix and the complex powers).
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Topology Distributions SchwartzMap TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

/-- The complex basis of the complexified model fibre given by the real basis `b`. -/
local notation "bℂ" => IsBaseChange.basis b (Complexification.isBaseChange F)

/-- The coordinates in `bℂ`, as a continuous linear equivalence `ℂ^ι ≃ Complexification F`. -/
local notation "𝔢" => LinearEquiv.toContinuousLinearEquiv
  (LinearEquiv.symm
    (Module.Basis.equivFun (IsBaseChange.basis b (Complexification.isBaseChange F))))

/-- Conjugation by the coordinates in `bℂ`, which turns matrix-valued symbols into symbols with
values in the endomorphisms of the complexified model fibre. -/
local notation "Ψ" => ContinuousLinearMap.restrictScalars ℝ
  (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.arrowCongr 𝔢 𝔢))

/-! ### Matrix symbols in the complexified frame -/

section Chart

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)

/-- The entries of a matrix symbol `a`, conjugated by the coordinates in `b_ℂ`, along the basis
`b_ℂ` are its matrix entries. -/
private theorem map_map_entryMap {m : ℝ} (a : Symbol n (ι → ℂ) (ι → ℂ) m) (l k : ι) :
    (a.map Ψ).map (Symbol.entryMap ((bℂ).coord l).toContinuousLinearMap ((bℂ) k)) =
      a.map (Symbol.entryMap ((Pi.basisFun ℂ ι).coord l).toContinuousLinearMap
        (Pi.basisFun ℂ ι k)) := by
  classical
  refine Symbol.ext (funext fun p ↦ ContinuousLinearMap.ext fun c ↦ ?_)
  simp [Symbol.coefficient_map, Symbol.entryMap_apply, Finsupp.single_eq_pi_single,
    Finsupp.single_apply]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Entrywise chart quantization in the complexified frame.** If `ρ = 1` on `e⁻¹(supp φ)` and on
`e⁻¹(supp θ)`, quantizing the entries along `b_ℂ` of a matrix symbol `a` conjugated by the
coordinates on the cut-off frame coefficients of a section `u` of `ℂ ⊗ V` in `t_ℂ`, pulling back
through `θ` and summing against the cut-off frame sections of `t_ℂ`, is pulling back through `θ`
the quantization of `a` on the reading `φ · t(u ∘ e⁻¹)` of `u` in the real frame. -/
private theorem sum_sum_complexCutoffPullback_smul_cutoffFrameSection {m : ℝ}
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hρ : tsupport ρ ⊆ t.complexification.baseSet) (hρφ : ∀ y ∈ tsupport φ, ρ (e.symm y) = 1)
    (hρθ : ∀ y ∈ tsupport θ, ρ (e.symm y) = 1) (a : Symbol n (ι → ℂ) (ι → ℂ) m) (u : Γℂ) :
    ∑ l, ∑ k, e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue
          ((a.map Ψ).map
            (Symbol.entryMap ((bℂ).coord l).toContinuousLinearMap ((bℂ) k))).coefficient
          (e.cutoffPushforwardSchwartz he φ (t.complexification.cutoffFrameCoeff ρ hρ
            ((bℂ).coord k).toContinuousLinearMap u)))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) •
        t.complexification.cutoffFrameSection ρ hρ ((bℂ) l) =
      e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue a.coefficient
          (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  rw [sectionComplexCutoffPullback_ofContDiff_eq_sum_smul_cutoffFrameSection he t ht b θ hρ hρθ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul, ← map_sum]
  congr 2
  ext y
  simp only [ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_sum, Finset.sum_apply,
    map_map_entryMap,
    cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification he t ht b φ hρ hρφ]
  have := Symbol.apply_quantizeSchwartzValue_eq_sum a (Pi.basisFun ℂ ι)
    ((Pi.basisFun ℂ ι).coord l).toContinuousLinearMap
    (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u) y
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    Pi.basisFun_repr] at this
  rw [this]
  rfl


end Chart

/-! ### The parametrix on the Sobolev scale -/

section Parametrix

variable {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}
  {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : κ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)

/-- On smooth sections, the chart quantization on the Sobolev scale of `ℂ ⊗ V` of matrix symbols
conjugated by the coordinates in `b_ℂ`, read through cutoffs `φ'ᵢ`, is the sum of the pullbacks
through `θᵢ` of their quantizations on the readings `φ'ᵢ · tᵢ(u ∘ eᵢ⁻¹)` in the real frames. -/
private theorem sectionChartSobolevQuantization_map_toSectionChartSobolevSpace
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (φ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hρφ' : ∀ i, ∀ y ∈ tsupport (φ' i), ρ i ((e i).symm y) = 1) {m : ℝ}
    (a : κ → Symbol n (ι → ℂ) (ι → ℂ) m) (ha : ∀ i, (a i).HasCompactSpatialSupport) (r : ℝ)
    (u : Γℂ) :
    sectionChartSobolevQuantization he φ (fun i ↦ (t i).complexification) ρ hρ bℂ he φ
        (fun i ↦ (t i).complexification) ρ hρ bℂ he θ φ' (fun i ↦ (t i).complexification) ρ hρ
        (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (a i).map Ψ) (fun i ↦ (ha i).map _) r
        (toSectionChartSobolevSpace he φ (fun i ↦ (t i).complexification) ρ hρ bℂ r u) =
      toSectionChartSobolevSpace he φ (fun i ↦ (t i).complexification) ρ hρ bℂ (r - m)
        (∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (a i).coefficient
            ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ' i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _))) := by
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace he
    (fun i ↦ (t i).complexification) hρ bℂ he φ (fun i ↦ (t i).complexification) ρ hρ bℂ he θ
    φ' (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (t i).complexification) ρ hρ hφ hρφ]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    sum_sum_complexCutoffPullback_smul_cutoffFrameSection b (he i) (t i) (ht i) (φ' i) (θ i)
      (hρ i) (hρφ' i) (hρθ i) (a i) u)

/-- **From smooth sections to the Sobolev scale.** An identity `P ∘ G - z G = 1 + R` between
operators on the smooth sections of `ℂ ⊗ V`, with `G` and `R` the sums of the pullbacks through the
`θᵢ` of the quantizations of matrix symbols `Qᵢ` of order `-2` and `Tᵢ` of order `-N` on the
readings through the `φᵢ` and the `ψᵢ`, holds between the extensions to `H^r(M; ℂ ⊗ V)` of `P` and
of the chart quantizations of the conjugated symbols, for every real `r`. -/
private theorem sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {N : ℕ}
    {Q : κ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2)} (hQ : ∀ i, (Q i).HasCompactSpatialSupport)
    {T : κ → Symbol n (ι → ℂ) (ι → ℂ) (-N)} (hT : ∀ i, (T i).HasCompactSpatialSupport) {z : ℂ}
    (h : ∀ u : Γℂ,
      ContMDiffSection.complexifyLinearMap P.val (∑ i, (e i).sectionComplexCutoffPullback
        (he i) (t i) (ht i) b (θ i) (ContMDiffMap.ofContDiff (quantizeSchwartzValue
          (Q i).coefficient ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b
            (φ i) u)) (Symbol.contDiff_quantizeSchwartzValue _ _))) -
        z • ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
            ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      u + ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
          ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) (r : ℝ) :
    sectionChartSobolevExtension he φ (fun i ↦ (t i).complexification) ρ hρ bℂ he φ
        (fun i ↦ (t i).complexification) ρ hρ bℂ
        (ContMDiffSection.complexifyLinearMap P.val) (r - (0 + -2)) r ∘L
      sectionChartSobolevQuantization he φ (fun i ↦ (t i).complexification) ρ hρ bℂ he φ
        (fun i ↦ (t i).complexification) ρ hρ bℂ he θ φ (fun i ↦ (t i).complexification) ρ hρ
        (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (Q i).map Ψ) (fun i ↦ (hQ i).map _) r -
      z • (sectionChartSobolevInclusion he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
        (by norm_num : r ≤ r - (0 + -2)) ∘L sectionChartSobolevQuantization he φ
        (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
        he θ φ (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (t i).complexification) ρ hρ
        (fun i ↦ (Q i).map Ψ) (fun i ↦ (hQ i).map _) r) =
    1 + sectionChartSobolevInclusion he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
        (by simp : r ≤ r - -(N : ℝ)) ∘L sectionChartSobolevQuantization he φ
        (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
        he θ ψ (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (t i).complexification) ρ hρ
        (fun i ↦ (T i).map Ψ) (fun i ↦ (hT i).map _) r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP' := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply, one_apply_eq_self]
  rw [sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he t ht hρ hφ hρφ hρθ φ hρφ Q
      hQ, sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he t ht hρ hφ hρφ hρθ ψ
      hρψ T hT,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP' hφ hρφ (by norm_num)]
  simp only [LinearMap.rangeClosureMap_toRangeClosure]
  rw [← map_smul, ← map_sub, h u, map_add]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Uniform bounds.** If matrix symbols `Tᵢ(a)` vanish at the positions outside compact sets `Kᵢ`
and each of their seminorms on `Kᵢ` is bounded uniformly in `a ∈ S`, then the chart quantizations on
the Sobolev scale of `ℂ ⊗ V` of the `Tᵢ(a)` conjugated by the coordinates in `b_ℂ` are bounded
uniformly in `a ∈ S`. -/
private theorem exists_forall_norm_sectionChartSobolevQuantization_map_le {α : Type*} {m : ℝ}
    {T : α → κ → Symbol n (ι → ℂ) (ι → ℂ) m} (hT : ∀ a i, (T a i).HasCompactSpatialSupport)
    {S : Set α} (K : κ → Compacts (CoordinateSpace n))
    (hTK : ∀ a ∈ S, ∀ i, ∀ x ∉ K i, ∀ ξ, (T a i).coefficient (x, ξ) = 0)
    (hTb : ∀ i β, BddAbove ((fun a ↦ Symbol.seminorm (K i) β [] (T a i)) '' S))
    (ψ₀ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (r : ℝ) :
    ∃ C, ∀ a ∈ S, ‖sectionChartSobolevQuantization he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
      he φ (fun i ↦ (t i).complexification) ρ hρ bℂ he θ ψ₀ (fun i ↦ (t i).complexification) ρ hρ
      (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (T a i).map Ψ) (fun i ↦ (hT a i).map _)
      r‖ ≤ C := by
  have hΨ (A : (ι → ℂ) →L[ℂ] (ι → ℂ)) : ‖Ψ A‖ ≤ ‖Ψ‖ * ‖A‖ := (Ψ).le_opNorm A
  refine exists_forall_norm_sectionChartSobolevQuantization_le he φ _ ρ hρ _ he φ _ ρ hρ _ he θ ψ₀
    _ ρ hρ _ ρ hρ (fun a i ↦ (hT a i).map _) K
    (fun a ha i x hx ξ ↦
      Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero _ (hTK a ha i x hx ξ))
    (fun i β ↦ ?_) r
  -- Conjugation multiplies the seminorms by at most the norm of `Ψ`.
  obtain ⟨C, hC⟩ := hTb i β
  refine ⟨‖Ψ‖ * C, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  refine (Symbol.seminorm_map_le (ContinuousLinearMap.opNorm_nonneg _) hΨ _ _ _ _).trans ?_
  gcongr
  exact hC ⟨a, ha, rfl⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Continuity in the spectral parameter.** For parameter-dependent matrix symbols `Bᵢ` of order
`m` vanishing at the positions outside compact sets `Kᵢ`, and `m < m'`, the chart quantizations on
the Sobolev scale of `ℂ ⊗ V` of their symbols `Bᵢ(z)` conjugated by the coordinates in `b_ℂ`,
followed by the inclusion `H^{r - m} ⊆ H^{r - m'}`, depend continuously on `z ∈ Λ`. -/
private theorem continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_map
    {Λ : Opens ℂ} {m : ℝ} (B : κ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) m) {m' : ℝ} (h : m < m')
    (hB : ∀ z i, ((B i).toSymbol z).HasCompactSpatialSupport) (K : κ → Compacts (CoordinateSpace n))
    (hBK : ∀ i z, ∀ x ∉ K i, ∀ ξ, ((B i).toSymbol z).coefficient (x, ξ) = 0) (r : ℝ) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion he φ (fun i ↦ (t i).complexification) ρ hρ
      bℂ (sub_le_sub_left h.le r) ∘L sectionChartSobolevQuantization he φ
        (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
        he θ φ (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (t i).complexification) ρ hρ
        (fun i ↦ ((B i).toSymbol z).map Ψ) (fun i ↦ (hB z i).map _) r) Λ := by
  have hK (z : ℂ) (i : κ) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) :
      ((Symbol.inclusion h.le ((B i).toSymbol z)).map Ψ).coefficient (x, ξ) = 0 :=
    Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero _
      (by rw [Symbol.coefficient_inclusion]; exact hBK i z x hx ξ)
  -- Viewed as symbols of order `m'`, the conjugated `Bᵢ(z)` depend continuously on `z ∈ Λ`.
  refine (continuousOn_sectionChartSobolevQuantization he φ _ ρ hρ _ he φ _ ρ hρ _ he θ φ _ ρ hρ
    _ ρ hρ (fun z i ↦ Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (K i).isCompact, hK z i⟩) K
    (fun z _ ↦ hK z) (fun i ↦ (Symbol.continuous_map _).comp_continuousOn
      ((B i).continuousOn_inclusion_toSymbol h)) r).congr fun z _ ↦ ?_
  rw [sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he φ _ ρ hρ _ he φ _ ρ hρ
    _ he θ φ _ ρ hρ _ ρ hρ h.le _ (fun i ↦ (hB z i).map _)
    (fun i ↦ ((hB z i).map _).inclusion h.le) r]
  simp only [Symbol.map_inclusion]

open ParameterSymbol in
/-- **Seeley's resolvent parametrix on the Sobolev scale of a vector bundle.** Let `P` be a real
differential operator of order at most `2` on the smooth sections of `V` whose geometric principal
symbol is a negative scalar `q • id`, `q < 0`, at every nonzero covector, acting on the sections of
`ℂ ⊗ V` by complexification. Let `φᵢ`, `ψᵢ`, `θᵢ` be cutoffs in charts `eᵢ` over whose sources `V`
has frames `tᵢ`, as in the theorem of the namespace `TauCeti`
`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`,
and read the Sobolev spaces `H^r(M; ℂ ⊗ V)` through the `φᵢ`, the complexified frames `tᵢ,ℂ`, the
complex basis `b_ℂ` of the complexified model fibre given by `b`, and functions `ρᵢ` supported in
the base sets of the `tᵢ` and equal to `1` on `eᵢ⁻¹(supp θᵢ)`. Let `N ≥ 1`. Then on every open set
`Λ` of spectral parameters in a half plane `Re z ≤ r₀` as there, with `Qᵢ(z)` the matrix symbols
`ψᵢ Bₙ,ᵢ(z)` of the local Seeley parametrices and `G(z) : H^r(M; ℂ ⊗ V) → H^{r + 2}(M; ℂ ⊗ V)` the
chart quantization through the `φᵢ` and `θᵢ` of the `Qᵢ(z)` conjugated by the coordinates in `b_ℂ`,
there are matrix symbols `Tᵢ(z)` of order `-N` with compact spatial support such that, with
`R(z) : H^r(M; ℂ ⊗ V) → H^{r + N}(M; ℂ ⊗ V)` the chart quantization through the `ψᵢ` and `θᵢ` of the
conjugated `Tᵢ(z)`, for every real `r`:

* `(P - z) G(z) = 1 + R(z)` for `z ∈ Λ`, where `P : H^{r + 2}(M; ℂ ⊗ V) → H^r(M; ℂ ⊗ V)` is the
  extension of `P`;
* the operators `R(z)` are bounded uniformly in `z ∈ Λ`;
* `G(z)`, as an operator `H^r(M; ℂ ⊗ V) → H^{r + 1}(M; ℂ ⊗ V)`, depends continuously on `z ∈ Λ`.

This is the bundle form of
`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`. -/
theorem exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add
    [DecidableEq ι] (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : κ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : κ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : κ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : κ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic,
          ∃ (Q : ℂ → κ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2))
            (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport)
            (T : ℂ → κ → Symbol n (ι → ℂ) (ι → ℂ) (-N))
            (hT : ∀ z i, (T z i).HasCompactSpatialSupport),
          (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
            ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
              (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ‖sectionChartSobolevQuantization he φ
            (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
            he θ ψ (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (t i).complexification) ρ hρ
            (fun i ↦ (T z i).map Ψ) (fun i ↦ (hT z i).map _) r‖ ≤ C) ∧
          (∀ r : ℝ, ContinuousOn (fun z ↦ sectionChartSobolevInclusion he φ
            (fun i ↦ (t i).complexification) ρ hρ bℂ (by norm_num : r - -1 ≤ r - (0 + -2)) ∘L
            sectionChartSobolevQuantization he φ
            (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
            he θ φ (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (t i).complexification) ρ hρ
            (fun i ↦ (Q z i).map Ψ) (fun i ↦ (hQ z i).map _) r) Λ) ∧
          ∀ r : ℝ, ∀ z ∈ Λ,
            sectionChartSobolevExtension he φ (fun i ↦ (t i).complexification) ρ hρ bℂ he φ
                (fun i ↦ (t i).complexification) ρ hρ bℂ
                (ContMDiffSection.complexifyLinearMap P.val) (r - (0 + -2)) r ∘L
              sectionChartSobolevQuantization he φ
                (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ
                hρ bℂ he θ φ (fun i ↦ (t i).complexification) ρ hρ
                (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (Q z i).map Ψ)
                (fun i ↦ (hQ z i).map _) r -
              z • (sectionChartSobolevInclusion he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
                (by norm_num : r ≤ r - (0 + -2)) ∘L sectionChartSobolevQuantization he φ
                (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ
                hρ bℂ he θ φ (fun i ↦ (t i).complexification) ρ hρ
                (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (Q z i).map Ψ)
                (fun i ↦ (hQ z i).map _) r) =
            1 + sectionChartSobolevInclusion he φ (fun i ↦ (t i).complexification) ρ hρ bℂ
                (by simp : r ≤ r - -(N : ℝ)) ∘L sectionChartSobolevQuantization he φ
                (fun i ↦ (t i).complexification) ρ hρ bℂ he φ (fun i ↦ (t i).complexification) ρ
                hρ bℂ he θ ψ (fun i ↦ (t i).complexification) ρ hρ
                (fun i ↦ (t i).complexification) ρ hρ (fun i ↦ (T z i).map Ψ)
                (fun i ↦ (hT z i).map _) r := by
  obtain ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq
      b hP he t ht hφ hφψ hθψ hN
  refine ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ ↦ ?_⟩
  obtain ⟨he', T, hTψ, hTb, hT⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', ?_⟩
  -- `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)` and on `eᵢ⁻¹(supp φᵢ)`, which lie in `eᵢ⁻¹(supp θᵢ)`.
  have hρψ (i : κ) (y) (hy : y ∈ tsupport (ψ i)) : ρ i ((e i).symm y) = 1 :=
    hρθ i y (subset_tsupport _ (by rw [Function.mem_support, hθψ i y hy]; exact one_ne_zero))
  have hρφ (i : κ) (y) (hy : y ∈ tsupport (φ i)) : ρ i ((e i).symm y) = 1 :=
    hρψ i y (subset_tsupport _ (by
      rw [Function.mem_support, (hφψ i).self_of_nhdsSet y hy]; exact one_ne_zero))
  set B : κ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N) with hB
  -- The supports of the `ψᵢ` are compact, so symbols vanishing at the positions outside them have
  -- compact spatial support.
  set Kψ : κ → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hcs {k : ℝ} (i : κ) {a : Symbol n (ι → ℂ) (ι → ℂ) k}
      (ha : ∀ x ∉ tsupport (ψ i), ∀ ξ, a.coefficient (x, ξ) = 0) : a.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (Kψ i).isCompact, ha⟩
  -- The symbols of `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  have hBψ (i : κ) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : ((B i).toSymbol z).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ
    · simp [hB, hz, image_eq_zero_of_notMem_tsupport hx]
    · simp [(B i).toSymbol_of_notMem hz]
  have hQ (z : ℂ) (i : κ) : ((B i).toSymbol z).HasCompactSpatialSupport := hcs i (hBψ i z)
  -- Outside `Λ` the remainder symbols are replaced by `0`, so that they always have compact
  -- spatial support.
  classical
  set T' : ℂ → κ → Symbol n (ι → ℂ) (ι → ℂ) (-N) := fun z i ↦ if z ∈ Λ then T i z else 0
    with hT'
  have hT'ψ (i : κ) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : (T' z i).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ <;> simp [hT', hz, hTψ i z, hx]
  have hTc (z : ℂ) (i : κ) : (T' z i).HasCompactSpatialSupport := hcs i (hT'ψ i z)
  refine ⟨fun z i ↦ (B i).toSymbol z, hQ, T', hTc, fun z i ↦ rfl, fun r ↦ ?_, fun r ↦ ?_,
    fun r z hz ↦ ?_⟩
  · -- The operators `Op(Tᵢ(z))` are bounded uniformly in `z ∈ Λ`, by the seminorms of `Tᵢ(z)`.
    refine exists_forall_norm_sectionChartSobolevQuantization_map_le b he t hρ hTc Kψ
      (fun z _ i x hx ↦ hT'ψ i z x hx) (fun i β ↦ ?_) ψ r
    obtain ⟨C, hC⟩ := hTb i (Kψ i) β []
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa [hT', show z ∈ Λ from hz] using hC ⟨⟨z, hz⟩, rfl⟩
  · exact continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_map b
      he t hρ B (by norm_num) hQ Kψ (fun i z ↦ hBψ i z) r
  · -- On smooth sections this is the parametrix identity on `M`.
    have hTz : T' z = fun i ↦ T i z := funext fun i ↦ by simp [hT', hz]
    simp only [hTz]
    exact sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq b he t ht hρ
      hφ hρφ hρψ hρθ (hQ z) (fun i ↦ hcs i (hTψ i z hz)) (hT z hz) r

end Parametrix

end TauCeti

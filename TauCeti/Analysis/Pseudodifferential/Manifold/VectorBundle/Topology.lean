/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame

/-!
# Continuous quantization between vector bundles by properly supported operators

Let `M` be a manifold modelled on `ℝⁿ`, not necessarily compact, and `E`, `F` smooth complex vector
bundles over `M`. A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is
properly supported and its matrix entries `f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` in all trivializations
(`TauCeti.sectionEntry`) are classical pseudodifferential operators of order `m` on functions. The
classical pseudodifferential operators of order `m` from `Γ(E)` to `Γ(F)` carry the coarsest
topology for which all matrix entries are continuous, in the topology of the localized coefficient
and remainder seminorms of the operators on functions
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`). They form a locally
convex topological vector space. If the fibres are finite-dimensional, the matrix entries determine
the operator, so the topology is Hausdorff when `n ≠ 0`
(`TauCeti.sectionClassicalPseudodifferentialOperators.instT2Space`).

On a σ-compact manifold there is a linear map `Q` from the smooth positively homogeneous
`Hom(E, F)`-valued symbols of degree `m` to these operators with `σ_m(Q(s)) = s`, such that a family
`y ↦ Q(s y)` is continuous exactly when the readings of the symbols `s y` in all charts and
trivializations are, in the `C^∞` seminorms on compact sets of positions times the unit sphere of
frequencies
(`TauCeti.exists_linearMap_sectionClassicalPrincipalSymbolLinearMap_eq_and_continuous_iff`). So
every continuous family of principal symbols, for instance a homotopy of elliptic symbols, lifts to
a continuous family of operators, starting at any prescribed operator `P₀` with the right principal
symbol: take `P y = Q(s y) + P₀ - Q(s y₀)`
(`TauCeti.exists_continuous_sectionClassicalPrincipalSymbolLinearMap_eq`).

## The formal adjoint

Let the fibres of `E` and `F` carry smooth real inner products invariant under multiplication by
`i`, the real parts of Hermitian metrics, and let `μ` be a measure on `M`, finite on compact sets,
with a smooth positive density. If the operators `P y : Γ(E) → Γ(F)` depend continuously on `y`,
then so do their formal adjoints `Q y : Γ(F) → Γ(E)`
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_of_isFormalAdjoint`). Indeed, for
compactly supported sections `s` of `E` and `σ` of `F`, the operator `f ↦ ⟪σ, P y (f s)⟫_ℂ` on
functions depends continuously on `y`, and its formal adjoint is `f ↦ ⟪s, Q y (f σ)⟫_ℂ`, so the
statement on functions applies; over a compact set, the entries of `Q y` are combinations of
finitely many of these operators, with smooth coefficients. On a σ-compact manifold of positive
dimension, where formal adjoints exist and are unique, the formal adjoint is a conjugate-linear
homeomorphism from the operators of order `m` from `Γ(E)` to `Γ(F)` onto those from `Γ(F)` to `Γ(E)`
(`TauCeti.sectionClassicalPseudodifferentialOperators.formalAdjointCLE`).

## The construction

`Q` is the patched quantization `TauCeti.patchedSectionSymbolQuantization`, the locally finite sum

`Q(s) u = ∑ᵢ ∑ⱼ ∑ₖ Q₀(sᵢⱼₖ) (θᵢ bₖ*(tᵢ u)) θᵢ t'ᵢ⁻¹ cⱼ`

for the continuous quantization `Q₀` of scalar principal symbols
(`TauCeti.exists_linearMap_classicalPrincipalSymbolLinearMap_eq_and_continuous_iff`) and the scalar
readings `sᵢⱼₖ` of `s`. A matrix entry of the `(i, j, k)` term is `Q₀(sᵢⱼₖ)` multiplied on both
sides by smooth functions, which is continuous in `Q₀(sᵢⱼₖ)`, and locally only finitely many `i`
contribute.

## Main results

* `TauCeti.sectionClassicalPseudodifferentialOperators.continuous_iff`: a family of operators
  between bundles is continuous exactly when all its matrix entries are. The version for convergence
  along a filter is `TauCeti.sectionClassicalPseudodifferentialOperators.tendsto_nhds_iff`.
* `TauCeti.sectionClassicalPseudodifferentialOperators.eq_zero_of_forall_entry_eq_zero` and
  `TauCeti.sectionClassicalPseudodifferentialOperators.instT2Space`: for finite-dimensional fibres,
  an operator is determined by its matrix entries, and the topology is Hausdorff when `n ≠ 0`.
* `continuous_of_forall_isCompact` and `continuous_of_forall_continuous_apply`, in the same
  namespace: continuity of a family of operators is local on the base, and a linear map from a
  Fréchet space into the operators is continuous if its values are, by the closed graph theorem.
* `continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff` and
  `continuous_of_forall_apply_eq_finsum` (in the namespace
  `TauCeti.sectionClassicalPseudodifferentialOperators`): scalar operators tensored with cut-off
  frames, and locally finite sums, depend continuously on their terms.
* `continuous_smul_left`, `continuous_comp_smul` and `continuous_smul_comp_smul_of_disjoint`
  (in the same namespace): multiplication by a smooth function on either side is continuous, and
  the off-diagonal pieces `f P g` of an operator, for `f` and `g` with disjoint supports, depend
  continuously on it in every order.
* `continuous_cutoffFrameCoeff_comp_comp_toSpanSingleton` and
  `continuous_comp_comp_toSpanSingleton_of_apply_eq` (in the same namespace): the scalar operators
  obtained by reading `P` along a section, and by pairing its output with a compactly supported
  field of functionals, depend continuously on `P`.
* `continuous_of_isFormalAdjoint`, `continuous_iff_of_isFormalAdjoint` and `formalAdjointCLE` (in
  the same namespace): formal adjoints depend continuously on the operator, and taking them is a
  conjugate-linear homeomorphism.
* `continuous_smul_comp_smul_of_continuous_entry` (in the same namespace): the localizations
  `f P(y) g` of a family of operators to the base sets of one pair of trivializations are continuous
  if the matrix entries in these trivializations are. So these entries control those of the
  localized operators in all other trivializations.
* `continuous_chartHomogeneousSymbol_sectionClassicalPrincipalSymbol` (in the same namespace): the
  principal symbol depends continuously on the operator.
* `TauCeti.continuous_patchedSectionSymbolQuantization`,
  `TauCeti.exists_linearMap_sectionClassicalPrincipalSymbolLinearMap_eq_and_continuous_iff`: the
  continuous linear quantization.
* `TauCeti.exists_continuous_sectionClassicalPrincipalSymbolLinearMap_eq`: continuous lifts of
  families of principal symbols, with a prescribed initial value.

## References

* R. B. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.2.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7 and
  §18.1 after Definition 18.1.20 (adjoints).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5 (continuous families of symbols and operators).
-/

public section

noncomputable section

open Bundle Filter Module OpenPartialHomeomorph Set TauCeti
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace sectionClassicalPseudodifferentialOperators

/-! ### The topology -/

/-- The topology of the classical pseudodifferential operators of order `m` between bundles: the
coarsest one for which all matrix entries are continuous, in the topology of the localized
coefficient and remainder seminorms of the operators of order `m` on functions. -/
instance instTopologicalSpace :
    TopologicalSpace
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  ⨅ (t : Trivialization V (π V E)) (_ : MemTrivializationAtlas t)
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) (_ : MemTrivializationAtlas t')
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
    .induced (entry t ψ hψ v t' χ hχ ℓ) inferInstance

instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) := by
  refine isTopologicalAddGroup_iInf fun t ↦ isTopologicalAddGroup_iInf fun _ ↦
    isTopologicalAddGroup_iInf fun ψ ↦ isTopologicalAddGroup_iInf fun hψ ↦
    isTopologicalAddGroup_iInf fun v ↦ isTopologicalAddGroup_iInf fun t' ↦
    isTopologicalAddGroup_iInf fun _ ↦ isTopologicalAddGroup_iInf fun χ ↦
    isTopologicalAddGroup_iInf fun hχ ↦ isTopologicalAddGroup_iInf fun ℓ ↦
    isTopologicalAddGroup_induced (entry t ψ hψ v t' χ hχ ℓ)

/-- Addition is continuous. This is stated separately from `instIsTopologicalAddGroup`, whose
addition comes from the additive group structure of the linear maps: instance search does not
identify it with the addition of a submodule. -/
instance instContinuousAdd :
    ContinuousAdd
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  continuousAdd_iInf fun t ↦ continuousAdd_iInf fun _ ↦ continuousAdd_iInf fun ψ ↦
    continuousAdd_iInf fun hψ ↦ continuousAdd_iInf fun v ↦ continuousAdd_iInf fun t' ↦
    continuousAdd_iInf fun _ ↦ continuousAdd_iInf fun χ ↦ continuousAdd_iInf fun hχ ↦
    continuousAdd_iInf fun ℓ ↦ continuousAdd_induced (entry t ψ hψ v t' χ hχ ℓ)

instance instContinuousSMul :
    ContinuousSMul ℂ
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  continuousSMul_iInf fun t ↦ continuousSMul_iInf fun _ ↦ continuousSMul_iInf fun ψ ↦
    continuousSMul_iInf fun hψ ↦ continuousSMul_iInf fun v ↦ continuousSMul_iInf fun t' ↦
    continuousSMul_iInf fun _ ↦ continuousSMul_iInf fun χ ↦ continuousSMul_iInf fun hχ ↦
    continuousSMul_iInf fun ℓ ↦ continuousSMul_induced (entry t ψ hψ v t' χ hχ ℓ)

instance instLocallyConvexSpace :
    LocallyConvexSpace ℝ
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  .iInf fun t ↦ .iInf fun _ ↦ .iInf fun ψ ↦ .iInf fun hψ ↦ .iInf fun v ↦ .iInf fun t' ↦
    .iInf fun _ ↦ .iInf fun χ ↦ .iInf fun hχ ↦ .iInf fun ℓ ↦
      .induced ((entry (m := m) t ψ hψ v t' χ hχ ℓ).restrictScalars ℝ)

/-- The uniform structure of the additive group of the classical pseudodifferential operators of
order `m` between bundles. -/
instance instUniformSpace :
    UniformSpace
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance instIsUniformAddGroup :
    IsUniformAddGroup
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  isUniformAddGroup_of_addCommGroup

instance instPolynormableSpace :
    PolynormableSpace ℂ
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  (polynormableSpace_iff_locallyConvexSpace ℂ _).2 (locallyConvexSpace_RCLike_iff.2 inferInstance)

variable {X : Type*} [TopologicalSpace X]

/-- **Continuous families of pseudodifferential operators between bundles.** A family of classical
pseudodifferential operators of order `m` between bundles is continuous exactly when all its matrix
entries are continuous families of operators on functions. -/
theorem continuous_iff
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} :
    Continuous P ↔ ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
      Continuous fun y ↦ entry t ψ hψ v t' χ hχ ℓ (P y) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- **Convergence of pseudodifferential operators between bundles.** A family of classical
pseudodifferential operators of order `m` between bundles converges to `P₀` along a filter exactly
when all its matrix entries converge to those of `P₀`. -/
theorem tendsto_nhds_iff {Y : Type*} {l : Filter Y}
    {P : Y → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    {P₀ : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} :
    Tendsto P l (𝓝 P₀) ↔ ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
      Tendsto (fun y ↦ entry t ψ hψ v t' χ hχ ℓ (P y)) l
        (𝓝 (entry t ψ hψ v t' χ hχ ℓ P₀)) := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- Each matrix entry depends continuously on the operator. -/
theorem continuous_entry (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) :
    Continuous (entry (m := m) t ψ hψ v t' χ hχ ℓ) :=
  continuous_iff.1 continuous_id t ψ hψ v t' χ hχ ℓ

/-- Continuity into the operators of order `m` only depends on the value of `m`, not on the way it
is written. -/
theorem continuous_mk_congr
    {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {m' : ℝ} (h : m = m') {hP : ∀ x, P x ∈ sectionClassicalPseudodifferentialOperators m}
    (hc : Continuous fun x ↦
      (⟨P x, hP x⟩ : sectionClassicalPseudodifferentialOperators (n := n) m)) :
    Continuous fun x ↦
      (⟨P x, h ▸ hP x⟩ : sectionClassicalPseudodifferentialOperators (n := n) m') := by
  subst h
  exact hc

/-! ### The Hausdorff property -/

section Separation

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The matrix entries determine the operator.** Over a manifold modelled on `ℝⁿ`, a classical
pseudodifferential operator between bundles with finite-dimensional fibres all of whose matrix
entries vanish is zero. Since `P` is properly supported, `P u` at a point only depends on `u` on a
compact set, where `u` is a finite sum of cut-off frame sections with smooth coefficients `f`; the
cut-off frame coefficients of `P (f ψ t⁻¹ v)` are the entries of `P` applied to `f`. -/
theorem eq_zero_of_forall_entry_eq_zero
    {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m}
    (hP : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
      entry t ψ hψ v t' χ hχ ℓ P = 0) :
    P = 0 := by
  refine Subtype.ext (LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ ?_)
  -- `P u` at `x` only depends on `u` on a compact set `K`, where `u` is a sum of cut-off frame
  -- sections of `E` with smooth coefficients; near `x`, sections of `F` are sums of cut-off frame
  -- sections with their cut-off frame coefficients.
  obtain ⟨K, hK, hPK⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 P.property).1
    |>.exists_isCompact_forall_eqOn (isCompact_singleton (x := x))
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hE⟩ :=
    hK.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E) (finBasis ℂ V)
  obtain ⟨κ, _, c', χ, θ, hχ, hθ, hF⟩ :=
    (isCompact_singleton (x := x)).exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) (finBasis ℂ W)
  -- The frame coefficients of `P (f ψᵢ tᵢ⁻¹ vⱼ)` are entries of `P`, hence vanish.
  have hz (i : ι) (j : Fin (finrank ℂ V)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      P.val (f • (trivializationAt V E (c i)).cutoffFrameSection (ψ i) (hψ i) (finBasis ℂ V j))
        x = 0 := by
    have h (k : κ) (l : Fin (finrank ℂ W)) := congr(($(hP (trivializationAt V E (c i)) (ψ i) (hψ i)
      (finBasis ℂ V j) (trivializationAt W F (c' k)) (χ k) (hχ k)
      ((finBasis ℂ W).coord l).toContinuousLinearMap)).val f)
    simp only [coe_entry_apply, sectionEntry_apply_eq_cutoffFrameCoeff, ZeroMemClass.coe_zero,
      LinearMap.zero_apply] at h
    rw [← hF _ x rfl]
    simp [h]
  rw [← hPK _ u (fun y hy ↦ hE u y hy) x rfl]
  simp [hz]

/-- Over a manifold modelled on `ℝⁿ`, `n ≠ 0`, the topology of the classical pseudodifferential
operators of order `m` between bundles with finite-dimensional fibres is Hausdorff: distinct
operators differ in some matrix entry. -/
instance instT2Space [NeZero n] :
    T2Space (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) where
  t2 P Q hPQ := by
    obtain ⟨t, _, ψ, hψ, v, t', _, χ, hχ, ℓ, h⟩ : ∃ (t : Trivialization V (π V E))
        (_ : MemTrivializationAtlas t) (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (hψ : tsupport ψ ⊆ t.baseSet) (v : V) (t' : Trivialization W (π W F))
        (_ : MemTrivializationAtlas t') (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
        entry t ψ hψ v t' χ hχ ℓ P ≠ entry t ψ hψ v t' χ hχ ℓ Q := by
      by_contra! h
      exact hPQ (sub_eq_zero.1 (eq_zero_of_forall_entry_eq_zero
        fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by rw [map_sub, h t _ ψ hψ v t' _ χ hχ ℓ, sub_self]))
    exact separated_by_continuous (continuous_entry t ψ hψ v t' χ hχ ℓ) h

end Separation

/-! ### Criteria for continuity -/

/-- **Continuity is local.** A family `Q` of classical pseudodifferential operators of order `m`
between bundles is continuous if, for all compact sets `K` and `K'`, some continuous family `R` has
the same outputs over `K'` as `Q` on all sections supported in `K`. -/
theorem continuous_of_forall_isCompact
    {Q : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (h : ∀ K K' : Set M, IsCompact K → IsCompact K' →
      ∃ R : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, Continuous R ∧
          ∀ y (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), s.tsupport ⊆ K → ∀ x ∈ K',
            (Q y).val s x = (R y).val s x) : Continuous Q := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    classicalPseudodifferentialOperators.continuous_of_forall_isCompact fun K K' hK hK' ↦ ?_
  obtain ⟨R, hR, hQR⟩ := h K K' hK hK'
  refine ⟨_, (continuous_entry t ψ hψ v t' χ hχ ℓ).comp hR, fun y f hf x hx ↦ ?_⟩
  simp only [Function.comp_apply, coe_entry_apply, sectionEntry_apply]
  rw [hQR y _ ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
    (inter_subset_left.trans hf)) x hx]

/-- **Automatic continuity.** Let `L` be a linear map from a Fréchet space `A`, or more generally a
complete metrizable topological vector space, to the classical pseudodifferential operators of order
`m` between bundles. If `a ↦ φ ((L a) s (x))` is continuous for every smooth section `s`, every
point `x` and every continuous linear functional `φ` on `F_x`, then `L` is continuous. This is the
closed graph theorem, applied to every matrix entry. -/
theorem continuous_of_forall_continuous_apply
    {A : Type*} [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul ℂ A]
    (L : A →ₗ[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m)
    (hL : ∀ s x (φ : F x →L[ℂ] ℂ), Continuous fun a ↦ φ ((L a).val s x)) : Continuous L := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    classicalPseudodifferentialOperators.continuous_of_forall_continuous_apply
      ((entry t ψ hψ v t' χ hχ ℓ).comp L) fun f x ↦ ?_
  simp only [LinearMap.comp_apply, coe_entry_apply, sectionEntry_apply]
  exact (hL _ x (ℓ.comp (t'.continuousLinearMapAt ℂ x))).const_smul (χ x)

/-! ### Continuity of the operations -/

/-- **Scalar operators tensored with cut-off frames are continuous.** For a cut-off frame
coefficient `ρ ℓ(t u)` of the sections `u` of `E` and a smooth section `σ` of `F`, the operator
`u ↦ A (ρ ℓ(t u)) σ` depends continuously on the scalar operator `A` of order `m`. -/
theorem continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Continuous fun A : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      (⟨_,
        toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
          A.property t ρ hρ ℓ σ⟩ :
          sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
            m) := by
  refine continuous_iff.2 fun t₀ _ ψ hψ v t' _ χ hχ ℓ' ↦ ?_
  -- Each entry is `A` multiplied on both sides by smooth functions.
  refine ((classicalPseudodifferentialOperators.continuous_mulLeft_comp
    (t'.cutoffFrameCoeff χ hχ ℓ' σ)).comp
      (classicalPseudodifferentialOperators.continuous_comp_mulLeft
        (t.cutoffFrameCoeff ρ hρ ℓ (t₀.cutoffFrameSection ψ hψ v)))).congr fun A ↦ Subtype.ext ?_
  rw [coe_entry_apply]
  exact (sectionEntry_toSpanSingleton_comp_comp_cutoffFrameCoeff t₀ ψ hψ v t' χ hχ ℓ' A.val t ρ hρ
    ℓ σ).symm

/-- Multiplication on the left by a smooth function, `P ↦ g P`, is continuous. -/
theorem continuous_smul_left (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      (⟨_, smul_mem_sectionClassicalPseudodifferentialOperators P.property g⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  -- Each entry of `g P` is the corresponding entry of `P` multiplied by `g` on the left.
  refine ((classicalPseudodifferentialOperators.continuous_mulLeft_comp g).comp
    (continuous_entry t ψ hψ v t' χ hχ ℓ)).congr fun P ↦ Subtype.ext ?_
  simp only [Function.comp_apply, coe_entry_apply, sectionEntry_smul]

/-- Multiplication on the right by a smooth function, `P ↦ P g`, is continuous. -/
theorem continuous_comp_smul (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      (⟨_, comp_smul_mem_sectionClassicalPseudodifferentialOperators P.property g⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  -- Each entry of `P g` is the corresponding entry of `P` multiplied by `g` on the right.
  refine ((classicalPseudodifferentialOperators.continuous_comp_mulLeft g).comp
    (continuous_entry t ψ hψ v t' χ hχ ℓ)).congr fun P ↦ Subtype.ext ?_
  simp only [Function.comp_apply, coe_entry_apply, sectionEntry_comp_smul]

/-- **Off-diagonal pieces are continuous in every order.** If the smooth functions `f` and `g` have
disjoint supports, then `P ↦ f P g` is continuous from the classical pseudodifferential operators of
order `m` between bundles to those of any order `m'`. -/
theorem continuous_smul_comp_smul_of_disjoint
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hfg : Disjoint (tsupport f) (tsupport g))
    (m' : ℝ) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      (⟨_,
        sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
          m' (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators P.property hfg)⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m') := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  -- Each entry of `f P g` is the off-diagonal piece `f A g` of the corresponding entry `A` of `P`.
  refine ((classicalPseudodifferentialOperators.continuous_mulLeft_comp_comp_mulLeft_of_disjoint
    hfg m').comp (continuous_entry t ψ hψ v t' χ hχ ℓ)).congr fun P ↦ Subtype.ext ?_
  simp only [Function.comp_apply, coe_entry_apply, sectionEntry_smul_comp_smul]

/-- **One pair of trivializations controls the localized operator.** Let `ψ` and `χ` be cutoffs
supported in the base sets of trivializations `t` of `E` and `t'` of `F`, and `g` and `f` smooth
functions with `ψ = 1` on the support of `g` and `χ = 1` on that of `f`. If all matrix entries
`h ↦ χ ℓ(t' (P(y) (h ψ t⁻¹ v)))` of a family of operators `P(y)` are continuous, then so is the
family of operators `f P(y) g`. -/
theorem continuous_smul_comp_smul_of_continuous_entry [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W]
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    {ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hψ : tsupport ψ ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : ∀ x ∈ tsupport f, χ x = 1)
    (hg : ∀ x ∈ tsupport g, ψ x = 1)
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hP : ∀ (v : V) (ℓ : W →L[ℂ] ℂ), Continuous fun y ↦ entry t ψ hψ v t' χ hχ ℓ (P y)) :
    Continuous fun y ↦ (⟨_, smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators (P y).property
        (ContMDiffMap.ofReal g)) (ContMDiffMap.ofReal f)⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
  have hgE : tsupport g ⊆ t.baseSet := fun x hx ↦
    hψ (subset_tsupport _ (by rw [Function.mem_support, hg x hx]; exact one_ne_zero))
  have hfF : tsupport f ⊆ t'.baseSet := fun x hx ↦
    hχ (subset_tsupport _ (by rw [Function.mem_support, hf x hx]; exact one_ne_zero))
  set bV := finBasis ℂ V
  set bW := finBasis ℂ W
  -- `f P g` is the sum of the entries of `P` in the bases, tensored with cut-off frames.
  have h (k : Fin (finrank ℂ V)) (j : Fin (finrank ℂ W)) :=
    (continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff (m := m) t g hgE
      (bV.coord k).toContinuousLinearMap (t'.cutoffFrameSection f hfF (bW j))).comp
        (hP (bV k) (bW.coord j).toContinuousLinearMap)
  refine (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_finsetSum Finset.univ fun k _ ↦ h k j).congr fun y ↦ Subtype.ext <|
      LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ ?_
  have hgu : ContMDiffMap.ofReal g • u = ∑ k, t.cutoffFrameCoeff g hgE
      (bV.coord k).toContinuousLinearMap u • t.cutoffFrameSection ψ hψ (bV k) :=
    ContMDiffSection.ext fun z ↦ by
      rw [t.sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply g hgE ψ hψ hg bV u z,
        ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply]
  simp only [Function.comp_apply, Submodule.coe_sum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, coe_entry_apply,
    sectionEntry_apply_eq_cutoffFrameCoeff, LinearMap.smul_apply, LinearMap.id_apply, hgu]
  simp only [← Finset.sum_smul, ← map_sum, ContMDiffSection.smul_apply_of_normedAlgebra,
    ContMDiffSection.coe_sum, Finset.sum_apply]
  -- Expand `f P (g u)` at `x` in the frame `t'`.
  rw [ContMDiffMap.ofReal_apply]
  by_cases hfx : f x = 0
  · simp [hfx]
  have hx := subset_tsupport _ hfx
  conv_rhs => rw [← t'.sum_repr_smul_symmL bW (hfF hx) (P y |>.val _ x), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [t'.cutoffFrameSection_apply_eq_symmL f hfF _ (hfF hx), map_smul, smul_comm _ (f x : ℂ)]
  simp [hf x hx]

/-- **Locally finite sums of continuous families between bundles.** Let `Pᵢ(y)` be classical
pseudodifferential operators of order `m` between bundles with outputs supported in the sets `Sᵢ` of
a locally finite family, depending continuously on `y`. If `Q(y)` is a classical pseudodifferential
operator of order `m` with `Q(y) = ∑ᵢ Pᵢ(y)`, then `Q(y)` depends continuously on `y`. -/
theorem continuous_of_forall_apply_eq_finsum {ι : Type*} {S : ι → Set M} (hS : LocallyFinite S)
    {P : X → ι → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hsupp : ∀ y i u, ((P y i).val u).tsupport ⊆ S i) (hP : ∀ i, Continuous fun y ↦ P y i)
    {Q : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hQ : ∀ y u x, (Q y).val u x = ∑ᶠ i, (P y i).val u x) : Continuous Q := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  refine classicalPseudodifferentialOperators.continuous_of_forall_apply_eq_finsum hS
    (P := fun y i ↦ entry t ψ hψ v t' χ hχ ℓ (P y i)) (fun y i f ↦ ?_)
    (fun i ↦ (continuous_entry t ψ hψ v t' χ hχ ℓ).comp (hP i)) fun y f x ↦ ?_
  · have h : Function.support ((entry t ψ hψ v t' χ hχ ℓ (P y i)).val f) ⊆
        {x | (P y i).val (f • t.cutoffFrameSection ψ hψ v) x ≠ 0} := fun x hx h ↦ hx (by simp [h])
    exact (closure_mono h).trans (((P y i).val _).tsupport_def ▸ hsupp y i _)
  · -- The entries of the sum are the sums of the entries.
    have hlf (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
        LocallyFinite fun i ↦ {x | (P y i).val u x ≠ 0} :=
      hS.subset fun i _ hz ↦ hsupp y i u (ContMDiffSection.mem_tsupport_of_ne_zero _ hz)
    have h : (Q y).val = ContMDiffSection.locallyFiniteSum (fun i ↦ (P y i).val) hlf :=
      LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ by
        rw [hQ, ContMDiffSection.locallyFiniteSum_apply]
    simp only [coe_entry_apply, h, sectionEntry_locallyFiniteSum_apply]

section AlongSection

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]

/-- **Reading an operator along a section is continuous.** For a smooth section `s` of `E` and a
cut-off frame coefficient `χ ℓ(t' ·)` of the sections of `F`, the operator `f ↦ χ ℓ(t' (P (f s)))`
on functions depends continuously on `P`. The matrix entries are the case of cut-off frame sections
`s = ψ t⁻¹ v`. -/
theorem continuous_cutoffFrameCoeff_comp_comp_toSpanSingleton
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      (⟨_, cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
        t' χ hχ ℓ P.property s⟩ : classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  refine classicalPseudodifferentialOperators.continuous_of_forall_isCompact fun K _ hK _ ↦ ?_
  -- On functions supported in `K`, `s` may be replaced by a compactly supported section, which is
  -- a finite combination of cut-off frame sections.
  obtain ⟨s', hs', hss'⟩ := hK.exists_isCompact_tsupport_forall_smul_eq ℂ s
  obtain ⟨ι, _, c, ψ, hψ, a, rfl⟩ :=
    ContMDiffSection.exists_eq_sum_sum_smul_cutoffFrameSection hs' (finBasis ℂ V)
  refine ⟨_, continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (classicalPseudodifferentialOperators.continuous_comp_mulLeft (a i j)).comp
      (continuous_entry (trivializationAt V E (c i)) (ψ i) (hψ i) (finBasis ℂ V j) t' χ hχ ℓ),
    fun P f hf x _ ↦ ?_⟩
  simp [hss' f hf, Finset.smul_sum, smul_smul, map_sum, sectionEntry_apply_eq_cutoffFrameCoeff,
    mul_comm]

/-- **Pairing the output of an operator with a field of functionals is continuous.** Let `L` send a
smooth section `σ` of `F` to the function `x ↦ φ x (σ x)`, for a field `φ` of complex-linear
functionals on the fibres of `F` vanishing outside a compact set. For a smooth section `s` of `E`,
the operator `f ↦ L (P (f s))` on functions depends continuously on `P`. -/
theorem continuous_comp_comp_toSpanSingleton_of_apply_eq [FiniteDimensional ℂ W]
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {φ : ∀ x, F x →ₗ[ℂ] ℂ} (hL : ∀ σ x, L σ x = φ x (σ x)) {K : Set M} (hK : IsCompact K)
    (hφK : ∀ x ∉ K, φ x = 0) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      (⟨_, comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators_of_apply_eq
        P.property s hL hK hφK⟩ : classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  obtain ⟨ι, _, c, ρ, hρ, g, hLg⟩ :=
    hK.exists_eq_sum_sum_mulLeft_comp_cutoffFrameCoeff hL hφK (finBasis ℂ W)
  refine (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (classicalPseudodifferentialOperators.continuous_mulLeft_comp (g i j)).comp
      (continuous_cutoffFrameCoeff_comp_comp_toSpanSingleton (trivializationAt W F (c i)) (ρ i)
        (hρ i) ((finBasis ℂ W).coord j).toContinuousLinearMap s)).congr fun P ↦
        Subtype.ext <| LinearMap.ext fun f ↦ ?_
  simp [hLg]

end AlongSection

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The principal symbol depends continuously on the operator**: the reading of `σ_m(P)` in every
pair of trivializations and every chart, localized by cutoffs, is a continuous function of the
operator `P` between bundles, with values in the homogeneous symbols of degree `m`. -/
theorem continuous_chartHomogeneousSymbol_sectionClassicalPrincipalSymbol
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      e.chartHomogeneousSymbol he θ (mem_sectionHomogeneousCotangentSymbols_iff.1
        (sectionClassicalPrincipalSymbolLinearMap n V E W F m P).property t ψ hψ v t' χ hχ ℓ) := by
  -- The readings of `σ_m(P)` are the principal symbols of the entries of `P`.
  have h (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) :
      classicalPrincipalSymbolLinearMap n M m (entry t ψ hψ v t' χ hχ ℓ P) =
        sectionSymbolReading n V E W F m t ψ hψ v t' χ hχ ℓ
          (sectionClassicalPrincipalSymbolLinearMap n V E W F m P) :=
    Subtype.ext <| funext₂ fun x ξ ↦ by
      rw [coe_classicalPrincipalSymbolLinearMap_apply, coe_entry_apply,
        classicalPrincipalSymbol_sectionEntry P.property, coe_sectionSymbolReading_apply,
        coe_sectionClassicalPrincipalSymbolLinearMap_apply]
  refine ((open classicalPseudodifferentialOperators in
    continuous_chartHomogeneousSymbol_classicalPrincipalSymbol he θ).comp
      (continuous_entry t ψ hψ v t' χ hχ ℓ)).congr fun P ↦ ?_
  simp only [Function.comp_apply, h, chartHomogeneousSymbol_sectionSymbolReading]

end sectionClassicalPseudodifferentialOperators

/-! ### Continuity of the quantization of principal symbols -/

section Quantization

open sectionClassicalPseudodifferentialOperators

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {X : Type*} [TopologicalSpace X]
  {Q₀ : homogeneousCotangentSymbols n M m →ₗ[ℂ]
    classicalPseudodifferentialOperators (n := n) (M := M) m}
  {s : X → sectionHomogeneousCotangentSymbols n V E W F m}

/-- **Quantizations over a common base set are continuous.** If the scalar quantizations of the
readings `ρ(x) θ(x) ℓ(t'ₓ (s y (x, ξ) (t⁻¹ₓ v)))` of the symbols `s y` depend continuously on `y`,
then so do the quantizations `TauCeti.frameSymbolQuantization` of the symbols `s y`. -/
theorem continuous_frameSymbolQuantization
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (ρ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρF : tsupport ρ ⊆ t'.baseSet)
    (hθE : tsupport θ ⊆ t.baseSet) (hθF : tsupport θ ⊆ t'.baseSet)
    (hs : ∀ v ℓ, Continuous fun y ↦
      Q₀ (sectionSymbolReading n V E W F m t θ hθE v t' ρ hρF ℓ (s y))) :
    Continuous fun y ↦ frameSymbolQuantization Q₀ t t' ρ θ hρF hθE hθF (s y) := by
  have h (j : Fin (finrank ℂ W)) (k : Fin (finrank ℂ V)) :=
    (continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff (m := m) t θ hθE
      ((finBasis ℂ V).coord k).toContinuousLinearMap
      (t'.cutoffFrameSection θ hθF (finBasis ℂ W j))).comp
        (hs (finBasis ℂ V k) ((finBasis ℂ W).coord j).toContinuousLinearMap)
  refine (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_finsetSum Finset.univ fun k _ ↦ h j k).congr fun y ↦ Subtype.ext ?_
  simp [coe_frameSymbolQuantization_apply]

/-- **The patched quantization between bundles is continuous.** If the scalar quantizations of the
readings of the symbols `s y` in the trivializations `tᵢ` and `t'ᵢ` depend continuously on `y`, then
so do the operators `Q(s y)`, for the patched quantization
`TauCeti.patchedSectionSymbolQuantization`. -/
theorem continuous_patchedSectionSymbolQuantization {ι : Type*}
    (T : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (ρ θ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρF : ∀ i, tsupport (ρ i) ⊆ (T' i).baseSet)
    (hθE : ∀ i, tsupport (θ i) ⊆ (T i).baseSet) (hθF : ∀ i, tsupport (θ i) ⊆ (T' i).baseSet)
    (hθc : ∀ i, HasCompactSupport (θ i)) (hθf : LocallyFinite fun i ↦ tsupport (θ i))
    (hs : ∀ i v ℓ, Continuous fun y ↦
      Q₀ (sectionSymbolReading n V E W F m (T i) (θ i) (hθE i) v (T' i) (ρ i) (hρF i) ℓ (s y))) :
    Continuous fun y ↦
      patchedSectionSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθc hθf (s y) :=
  continuous_of_forall_apply_eq_finsum hθf
    (fun y _ ↦ tsupport_frameSymbolQuantization_apply_subset Q₀ _ _ _ _ _ _ _ (s y))
    (fun i ↦ continuous_frameSymbolQuantization (T i) (T' i) (ρ i) (θ i) (hρF i) (hθE i) (hθF i)
      (hs i))
    fun y ↦ patchedSectionSymbolQuantization_apply_apply Q₀ T T' ρ θ hρF hθE hθF hθc hθf (s y)

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]

variable (n V E W F m) in
/-- **A continuous linear quantization of principal symbols between bundles by properly supported
operators.** On a σ-compact manifold, which need not be compact, there is a linear map `Q` from the
smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m` on the cotangent bundle to
the classical pseudodifferential operators of order `m` from `Γ(E)` to `Γ(F)` that inverts the
principal symbol map, `σ_m(Q(s)) = s`, and is continuous with continuous inverse: a family
`y ↦ Q(s y)` is continuous, in all localized coefficient and remainder seminorms, exactly when the
readings of `s y` in all trivializations and charts, localized by cutoffs, are continuous families
of homogeneous symbols, in the `C^∞` seminorms on compact sets of positions times the unit sphere of
frequencies. -/
theorem exists_linearMap_sectionClassicalPrincipalSymbolLinearMap_eq_and_continuous_iff :
    ∃ Q : sectionHomogeneousCotangentSymbols n V E W F m →ₗ[ℂ]
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m,
      (∀ s, sectionClassicalPrincipalSymbolLinearMap n V E W F m (Q s) = s) ∧
      ∀ {X : Type*} [TopologicalSpace X] {s : X → sectionHomogeneousCotangentSymbols n V E W F m},
        Continuous (fun y ↦ Q (s y)) ↔
          ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
            (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
            (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
            (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
            (e : OpenPartialHomeomorph M (CoordinateSpace n))
            (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
            (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
            Continuous fun y ↦ e.chartHomogeneousSymbol he θ
              (mem_sectionHomogeneousCotangentSymbols_iff.1 (s y).property t ψ hψ v t' χ hχ ℓ) := by
  obtain ⟨Q₀, hQ₀, hQ₀c⟩ :=
    exists_linearMap_classicalPrincipalSymbolLinearMap_eq_and_continuous_iff n m M
  obtain ⟨ρ, θ, hρF, hθE, hθF, hθc, hθf, hθρ, hρ⟩ :=
    exists_finsum_eq_one_cutoff_eq_one_on_tsupport_subset_baseSet (n := n) V E W F
  have hQ := sectionClassicalPrincipalSymbolLinearMap_patchedSectionSymbolQuantization Q₀
    (trivializationAt V E) (trivializationAt W F) ρ θ hρF hθE hθF hθc hθf hQ₀ hθρ hρ
  refine ⟨patchedSectionSymbolQuantization Q₀ (trivializationAt V E) (trivializationAt W F) ρ θ hρF
    hθE hθF hθc hθf, hQ, fun {X _ s} ↦ ⟨fun h t _ ψ hψ v t' _ χ hχ ℓ e he θ ↦ ?_, fun h ↦ ?_⟩⟩
  · -- The principal symbol depends continuously on the operator.
    refine ((continuous_chartHomogeneousSymbol_sectionClassicalPrincipalSymbol t ψ hψ v t' χ hχ ℓ
      he θ).comp h).congr fun y ↦ ?_
    simp only [Function.comp_apply, hQ]
  · exact continuous_patchedSectionSymbolQuantization _ _ ρ θ hρF hθE hθF hθc hθf fun x v ℓ ↦
      hQ₀c.2 fun e he θ₀ ↦ by
        simpa only [chartHomogeneousSymbol_sectionSymbolReading] using
          h _ (θ x) (hθE x) v _ (ρ x) (hρF x) ℓ e he θ₀

/-- **Continuous lifts of families of principal symbols between bundles, with a prescribed initial
value.** On a σ-compact manifold, let `y ↦ s y` be a family of smooth positively homogeneous
`Hom(E, F)`-valued symbols of degree `m` on the cotangent bundle whose readings in all
trivializations and charts, localized by cutoffs, depend continuously on `y`, for instance a
homotopy of elliptic symbols. Every classical pseudodifferential operator `P₀ : Γ(E) → Γ(F)` of
order `m` with principal symbol `s y₀` extends to a continuous family of classical
pseudodifferential operators `P y` of order `m` with principal symbols `s y` and `P y₀ = P₀`. It is
`P y = Q(s y) + P₀ - Q(s y₀)` for the continuous linear quantization `Q` of
`TauCeti.exists_linearMap_sectionClassicalPrincipalSymbolLinearMap_eq_and_continuous_iff`. -/
theorem exists_continuous_sectionClassicalPrincipalSymbolLinearMap_eq
    (hs : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
      (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
      Continuous fun y ↦ e.chartHomogeneousSymbol he θ
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (s y).property t ψ hψ v t' χ hχ ℓ))
    {y₀ : X}
    {P₀ : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m}
    (hP₀ : sectionClassicalPrincipalSymbolLinearMap n V E W F m P₀ = s y₀) :
    ∃ P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m,
      Continuous P ∧ (∀ y, sectionClassicalPrincipalSymbolLinearMap n V E W F m (P y) = s y) ∧
        P y₀ = P₀ := by
  obtain ⟨Q, hQ, hQc⟩ :=
    exists_linearMap_sectionClassicalPrincipalSymbolLinearMap_eq_and_continuous_iff n V E W F m
  have hQs : Continuous fun y ↦ Q (s y) := hQc.2 hs
  refine ⟨fun y ↦ Q (s y) + (P₀ + (-1 : ℂ) • Q (s y₀)), hQs.add continuous_const, fun y ↦ ?_, ?_⟩
  · simp only [map_add, map_smul, hQ, hP₀]
    module
  · module

end Quantization

end TauCeti

/-! ### Continuity of the formal adjoint -/

namespace TauCeti.sectionClassicalPseudodifferentialOperators

open MeasureTheory
open ContMDiffSection (complexInnerSection complexInnerSection_apply)
open scoped ComplexConjugate RealInnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] {m : ℝ}
  [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

section Family

variable [OpensMeasurableSpace M] {X : Type*} [TopologicalSpace X]
  {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
    (F := F) m}
  {Q : X → sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := V)
    (F := E) m}

/-- **Formal adjoints between bundles depend continuously on the operator.** Let the fibres of `E`
and `F` carry smooth real inner products invariant under multiplication by `i`, and let `μ` be a
measure on `M`, finite on compact sets, with a smooth positive density. Let `Q y : Γ(F) → Γ(E)` be a
formal adjoint of `P y : Γ(E) → Γ(F)`, for two families of classical pseudodifferential operators of
order `m`. If `y ↦ P y` is continuous, in all localized coefficient and remainder seminorms, then so
is `y ↦ Q y`. The manifold need not be compact. -/
theorem continuous_of_isFormalAdjoint (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫) (hP : Continuous P)
    (hPQ : ∀ y, ((P y).val.restrictScalars ℝ).IsFormalAdjoint ((Q y).val.restrictScalars ℝ) μ) :
    Continuous Q := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  refine classicalPseudodifferentialOperators.continuous_of_forall_isCompact fun K K' hK hK' ↦ ?_
  -- On functions supported in `K`, the cut-off frame section `ψ t⁻¹ v` may be replaced by a
  -- compactly supported section `σ`. Over `K'`, the frame coefficient `χ ℓ(t' ·)` is a combination
  -- of the pairings with compactly supported sections `s i`.
  obtain ⟨σ, hσ, hfσ⟩ :=
    hK.exists_isCompact_tsupport_forall_smul_eq ℂ (t.cutoffFrameSection ψ hψ v)
  obtain ⟨N, s, a, hs, hsum⟩ :=
    hK'.exists_cutoffFrameCoeff_apply_eq_sum_mul_complexInnerSection t' χ hχ ℓ
  -- The operators `f ↦ ⟪s i, Q y (f σ)⟫_ℂ` are formal adjoints of `f ↦ ⟪σ, P y (f (s i))⟫_ℂ`,
  -- which depend continuously on `y`.
  have hQ (i : Fin N) : Continuous fun y ↦ (⟨_,
      complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
        (Q y).property σ (hs i)⟩ : classicalPseudodifferentialOperators (n := n) (M := M) m) :=
    classicalPseudodifferentialOperators.continuous_of_forall_integral_inner_eq hμ
      ((continuous_comp_comp_toSpanSingleton_of_apply_eq (s i) (complexInnerSection_apply σ) hσ
        fun x hx ↦ LinearMap.ext fun w ↦ by
          simp [Module.Dual.extendRCLike_apply, σ.eq_zero_of_notMem_tsupport hx]).comp hP)
      fun y u w _ _ ↦
        (hPQ y).integral_inner_complexInnerSection_comp_comp_toSpanSingleton_eq hE hF (hs i) hσ u w
  refine ⟨_, continuous_finsetSum Finset.univ fun i _ ↦
    (classicalPseudodifferentialOperators.continuous_mulLeft_comp (a i)).comp (hQ i),
    fun y f hf x hx ↦ ?_⟩
  rw [coe_entry_apply, sectionEntry_apply_eq_cutoffFrameCoeff, hfσ f hf, hsum _ x hx]
  simp

/-- For two families of formally adjoint classical pseudodifferential operators of order `m` between
bundles, one is continuous exactly when the other is. -/
theorem continuous_iff_of_isFormalAdjoint (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : ∀ y, ((P y).val.restrictScalars ℝ).IsFormalAdjoint ((Q y).val.restrictScalars ℝ) μ) :
    Continuous P ↔ Continuous Q :=
  ⟨fun h ↦ continuous_of_isFormalAdjoint hμ hE hF h hPQ,
    fun h ↦ continuous_of_isFormalAdjoint hμ hF hE h fun y ↦ (hPQ y).symm⟩

end Family

section Equiv

variable [BorelSpace M] [SigmaCompactSpace M] [NeZero n]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] [NeZero n] in
/-- Two classical pseudodifferential operators that are formal adjoints of the same operator, for a
measure with a smooth positive density, are equal. -/
private theorem eq_of_isFormalAdjoint (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q Q' : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := V)
      (F := E) m}
    (h : (P.restrictScalars ℝ).IsFormalAdjoint (Q.val.restrictScalars ℝ) μ)
    (h' : (P.restrictScalars ℝ).IsFormalAdjoint (Q'.val.restrictScalars ℝ) μ) : Q = Q' := by
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : μ.IsOpenPosMeasure := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional
    𝓘(ℝ, CoordinateSpace n)
  exact Subtype.ext (LinearMap.restrictScalars_injective ℝ (h.unique h'))

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)

include hμ hE hF in
/-- The existence of formal adjoints, for bundled classical pseudodifferential operators. -/
private theorem exists_isFormalAdjoint
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    ∃ Q : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := V) (F := E)
        m,
      (P.val.restrictScalars ℝ).IsFormalAdjoint (Q.val.restrictScalars ℝ) μ :=
  let ⟨Q, hQ, h⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint hμ hE hF P.property
  ⟨⟨Q, hQ⟩, h⟩

/-- **The formal adjoint as a topological isomorphism.** Let `E` and `F` be smooth complex vector
bundles of finite rank over a σ-compact manifold `M` modelled on `ℝⁿ`, `n ≠ 0`, compact or not,
whose fibres carry smooth real inner products invariant under multiplication by `i`, and let `μ` be
a measure on `M`, finite on compact sets, with a smooth positive density. Sending a classical
pseudodifferential operator of order `m` from `Γ(E)` to `Γ(F)` to its formal adjoint
(`isFormalAdjoint_formalAdjointCLE`) is a conjugate-linear homeomorphism onto the classical
pseudodifferential operators of order `m` from `Γ(F)` to `Γ(E)`, for the topologies of the localized
coefficient and remainder seminorms. -/
def formalAdjointCLE :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m
      ≃L⋆[ℂ]
        sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := V) (F := E)
          m where
  toFun P := (exists_isFormalAdjoint hμ hE hF P).choose
  invFun Q := (exists_isFormalAdjoint hμ hF hE Q).choose
  map_add' P P' := by
    have : IsContinuousRiemannianBundle V E :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
        (n := ∞)
    have : IsContinuousRiemannianBundle W F :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
        (n := ∞)
    exact eq_of_isFormalAdjoint hμ (exists_isFormalAdjoint hμ hE hF (P + P')).choose_spec
      ((exists_isFormalAdjoint hμ hE hF P).choose_spec.add_of_isSectionProperlySupported
        (exists_isFormalAdjoint hμ hE hF P').choose_spec
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 P.property).1
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 P'.property).1
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 (Subtype.property _)).1
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 (Subtype.property _)).1)
  map_smul' c P := eq_of_isFormalAdjoint hμ (exists_isFormalAdjoint hμ hE hF (c • P)).choose_spec
    ((exists_isFormalAdjoint hμ hE hF P).choose_spec.complex_smul hF c)
  left_inv P := eq_of_isFormalAdjoint hμ (exists_isFormalAdjoint hμ hF hE _).choose_spec
    (exists_isFormalAdjoint hμ hE hF P).choose_spec.symm
  right_inv Q := eq_of_isFormalAdjoint hμ (exists_isFormalAdjoint hμ hE hF _).choose_spec
    (exists_isFormalAdjoint hμ hF hE Q).choose_spec.symm
  continuous_toFun := continuous_of_isFormalAdjoint hμ hE hF continuous_id
    fun P ↦ (exists_isFormalAdjoint hμ hE hF P).choose_spec
  continuous_invFun := continuous_of_isFormalAdjoint hμ hF hE continuous_id
    fun Q ↦ (exists_isFormalAdjoint hμ hF hE Q).choose_spec

/-- `formalAdjointCLE hμ hE hF P` is a formal adjoint of `P`. -/
theorem isFormalAdjoint_formalAdjointCLE
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    (P.val.restrictScalars ℝ).IsFormalAdjoint
      ((formalAdjointCLE hμ hE hF P).val.restrictScalars ℝ) μ :=
  (exists_isFormalAdjoint hμ hE hF P).choose_spec

/-- `formalAdjointCLE hμ hE hF P` is characterized as the formal adjoint of `P`. -/
theorem formalAdjointCLE_apply_eq_iff
    {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m}
    {Q : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := V) (F := E)
      m} :
    formalAdjointCLE hμ hE hF P = Q ↔
      (P.val.restrictScalars ℝ).IsFormalAdjoint (Q.val.restrictScalars ℝ) μ :=
  ⟨fun h ↦ h ▸ isFormalAdjoint_formalAdjointCLE hμ hE hF P,
    eq_of_isFormalAdjoint hμ (isFormalAdjoint_formalAdjointCLE hμ hE hF P)⟩

/-- As a real-linear map, `formalAdjointCLE hμ hE hF P` is the formal adjoint
`LinearMap.formalAdjoint` of `P`. -/
theorem restrictScalars_coe_formalAdjointCLE
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    (formalAdjointCLE hμ hE hF P).val.restrictScalars ℝ =
      (P.val.restrictScalars ℝ).formalAdjoint μ := by
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : μ.IsOpenPosMeasure := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional
    𝓘(ℝ, CoordinateSpace n)
  exact (isFormalAdjoint_formalAdjointCLE hμ hE hF P).formalAdjoint_eq.symm

/-- Taking formal adjoints twice gives back the operator. -/
@[simp]
theorem formalAdjointCLE_formalAdjointCLE
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    formalAdjointCLE hμ hF hE (formalAdjointCLE hμ hE hF P) = P :=
  (formalAdjointCLE_apply_eq_iff hμ hF hE).2 (isFormalAdjoint_formalAdjointCLE hμ hE hF P).symm

/-- The inverse of the formal adjoint map from `E` to `F` is the formal adjoint map from `F` to
`E`. -/
@[simp]
theorem formalAdjointCLE_symm :
    (formalAdjointCLE (V := V) (W := W) (m := m) hμ hE hF).symm = formalAdjointCLE hμ hF hE :=
  ContinuousLinearEquiv.ext <| funext fun Q ↦
    (ContinuousLinearEquiv.symm_apply_eq _).2 (formalAdjointCLE_formalAdjointCLE hμ hF hE Q).symm

end Equiv

end TauCeti.sectionClassicalPseudodifferentialOperators

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Elliptic classical pseudodifferential operators on a manifold

Let `P` be a classical pseudodifferential operator of order `m` on a manifold `M` modelled on
`ℝⁿ` (`TauCeti.classicalPseudodifferentialOperators`), with principal symbol `σ_m(P)` on the
cotangent bundle (`TauCeti.classicalPrincipalSymbol`). The operator is **elliptic at** `x`
(`TauCeti.IsClassicalEllipticAt`) when `σ_m(P)(x, ξ) ≠ 0` for every nonzero covector `ξ ∈ T*ₓM`,
and **elliptic** (`TauCeti.IsClassicalElliptic`) when it is elliptic at every point.

Ellipticity only sees the principal symbol, so it is unchanged by adding an operator of order
`m - 1` and by multiplying by a nonzero constant. It is an open condition
(`TauCeti.IsClassicalEllipticAt.eventually`). In positive dimension an operator elliptic at some
point has order `m` and not `m - 1`, while in dimension zero there are no nonzero covectors and
every operator is elliptic.

Ellipticity is read in charts. If `a` is the symbol of a chart compression
`u ↦ φ · (P ((ψ u) ∘ e)) ∘ e⁻¹` and `φ ψ` does not vanish at `e x`, then `P` is elliptic at `x`
exactly when the principal symbol of `a` is invertible at `e x` at every nonzero frequency
(`TauCeti.isClassicalEllipticAt_iff_forall_isInvertible`). So on an open set `U` where `φ ψ ≠ 0`,
which lies in the chart target since the cutoffs are supported there, the restriction of `a` to `U`
is an elliptic classical symbol on `U` exactly when `P` is elliptic over `U`
(`TauCeti.isElliptic_restrict_iff_forall_isClassicalEllipticAt`). On a compact subset of such a set,
`a` is then elliptic at large frequencies with the inverse bound of order `-m`, and a symbol of
order `-m` inverts `a` at large frequencies near that compact set
(`TauCeti.exists_isEllipticOn_of_forall_isClassicalEllipticAt`,
`TauCeti.exists_comp_eq_id_of_forall_isClassicalEllipticAt`). These are the local inverse symbols
from which a parametrix of an elliptic operator is assembled chart by chart.

The complexification of a real differential operator of order at most `m` is elliptic exactly
where its geometric principal symbol has no nonzero zero covectors
(`TauCeti.isClassicalEllipticAt_complexifyLinearMap_iff`,
`TauCeti.isClassicalElliptic_complexifyLinearMap_iff`). For example the complexification of an
operator of Laplace type with constant `c`, such as `-Δ`, has principal symbol `c ‖ξ‖²` and is
elliptic of order `2` (`TauCeti.IsLaplaceType.isClassicalElliptic_complexifyLinearMap`), and so is
the complexification of `1 - Δ`
(`TauCeti.isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami`).

## Main definitions

* `TauCeti.IsClassicalEllipticAt m P x`: the principal symbol `σ_m(P)(x, ·)` vanishes at no
  nonzero covector.
* `TauCeti.IsClassicalElliptic m P`: `P` is elliptic at every point.

## Main results

* `TauCeti.isClassicalElliptic_of_mem_slitPlane`: an operator whose principal symbol lies in the
  slit plane `ℂ \ (-∞, 0]` at nonzero covectors is elliptic.
* `TauCeti.isClassicalElliptic_of_pos`, `TauCeti.mem_classicalPseudodifferentialOperators_of_pos`:
  an operator with positive principal symbol is elliptic, and on a compact manifold it has order
  `m`.
* `TauCeti.isClassicalEllipticAt_add_iff`, `TauCeti.isClassicalEllipticAt_smul_iff`: ellipticity
  is unchanged by perturbations of order `m - 1` and by nonzero scalars.
* `TauCeti.IsClassicalEllipticAt.mem`, `TauCeti.IsClassicalEllipticAt.notMem_sub_one`: in positive
  dimension an operator elliptic at a point has order `m` and not `m - 1`.
* `TauCeti.IsClassicalElliptic.mem_of_isProperlySupported`: in every dimension a properly supported
  elliptic operator has order `m`.
* `TauCeti.isClassicalEllipticAt_of_subsingleton`: in dimension zero every operator is elliptic.
* `TauCeti.IsClassicalEllipticAt.eventually`, `TauCeti.isOpen_setOf_isClassicalEllipticAt`:
  ellipticity is an open condition.
* `TauCeti.isClassicalEllipticAt_iff_forall_isInvertible`: ellipticity read on the symbol of a chart
  compression.
* `TauCeti.isElliptic_restrict_iff_forall_isClassicalEllipticAt`: the chart symbol restricted to an
  open set where the cutoffs do not vanish is elliptic exactly when `P` is elliptic there.
* `TauCeti.IsClassicalElliptic.inv_classicalPrincipalSymbol_mem_homogeneousCotangentSymbols`: the
  inverse `σ_m(P)⁻¹` of the principal symbol of an elliptic operator is a smooth homogeneous
  function of degree `-m` on the cotangent bundle.
* `TauCeti.exists_isEllipticOn_of_forall_isClassicalEllipticAt`,
  `TauCeti.exists_comp_eq_id_of_forall_isClassicalEllipticAt`: ellipticity of the chart symbol at
  large frequencies over a compact set, and a local inverse symbol of order `-m`.
* `TauCeti.isClassicalEllipticAt_complexifyLinearMap_iff`,
  `TauCeti.isClassicalElliptic_complexifyLinearMap_iff`: complexified differential operators.
* `TauCeti.IsLaplaceType.classicalPrincipalSymbol_complexifyLinearMap`,
  `TauCeti.IsLaplaceType.isClassicalElliptic_complexifyLinearMap`: operators of Laplace type.
* `TauCeti.complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators`,
  `TauCeti.isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami`: the complexification
  of `-Δ` is an elliptic classical pseudodifferential operator of order `2`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (classical
  pseudodifferential operators on manifolds and their principal symbols).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §4 and §8.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### Ellipticity at a point -/

variable (m P) in
/-- A classical pseudodifferential operator `P` of order `m` on `M` is **elliptic at** `x` if its
principal symbol `σ_m(P)(x, ξ)` (`TauCeti.classicalPrincipalSymbol`) is nonzero at every nonzero
covector `ξ ∈ T*ₓM`. -/
def IsClassicalEllipticAt (x : M) : Prop :=
  ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
    classicalPrincipalSymbol m P x ξ ≠ 0

variable (m P) in
/-- A classical pseudodifferential operator `P` of order `m` on `M` is **elliptic** if it is
elliptic at every point (`TauCeti.IsClassicalEllipticAt`). -/
def IsClassicalElliptic : Prop :=
  ∀ x : M, IsClassicalEllipticAt m P x

theorem isClassicalEllipticAt_iff {x : M} :
    IsClassicalEllipticAt m P x ↔ ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      classicalPrincipalSymbol m P x ξ ≠ 0 :=
  Iff.rfl

theorem isClassicalElliptic_iff : IsClassicalElliptic m P ↔ ∀ x : M, IsClassicalEllipticAt m P x :=
  Iff.rfl

/-- An operator whose principal symbol takes values in the slit plane `ℂ \ (-∞, 0]` at nonzero
covectors, for instance a real positive principal symbol, is elliptic. -/
theorem isClassicalElliptic_of_mem_slitPlane
    (h : ∀ x ξ, ξ ≠ 0 → classicalPrincipalSymbol m P x ξ ∈ Complex.slitPlane) :
    IsClassicalElliptic m P :=
  isClassicalElliptic_iff.2 fun x ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦
    Complex.slitPlane_ne_zero (h x ξ hξ)

/-- An operator whose principal symbol is positive at nonzero covectors is elliptic. -/
theorem isClassicalElliptic_of_pos (h : ∀ x ξ, ξ ≠ 0 → 0 < classicalPrincipalSymbol m P x ξ) :
    IsClassicalElliptic m P :=
  isClassicalElliptic_iff.2 fun x ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ (h x ξ hξ).ne'

/-- **Ellipticity ignores lower order terms.** Adding an operator of order `m - 1` does not change
ellipticity at a point. -/
theorem isClassicalEllipticAt_add_iff (hQ : Q ∈ classicalPseudodifferentialOperators (m - 1))
    {x : M} : IsClassicalEllipticAt m (P + Q) x ↔ IsClassicalEllipticAt m P x :=
  forall₂_congr fun ξ _ ↦ by rw [classicalPrincipalSymbol_add_of_mem_sub_one hQ]

/-- **Ellipticity ignores lower order terms.** Adding an operator of order `m - 1` does not change
ellipticity. -/
theorem isClassicalElliptic_add_iff (hQ : Q ∈ classicalPseudodifferentialOperators (m - 1)) :
    IsClassicalElliptic m (P + Q) ↔ IsClassicalElliptic m P :=
  forall_congr' fun _ ↦ isClassicalEllipticAt_add_iff hQ

/-- Multiplying by a nonzero complex number does not change ellipticity at a point. -/
@[simp]
theorem isClassicalEllipticAt_smul_iff {c : ℂ} (hc : c ≠ 0) {x : M} :
    IsClassicalEllipticAt m (c • P) x ↔ IsClassicalEllipticAt m P x :=
  forall₂_congr fun ξ _ ↦ by
    rw [classicalPrincipalSymbol_smul_of_ne_zero hc, mul_ne_zero_iff, and_iff_right hc]

/-- Multiplying by a nonzero complex number does not change ellipticity. -/
@[simp]
theorem isClassicalElliptic_smul_iff {c : ℂ} (hc : c ≠ 0) :
    IsClassicalElliptic m (c • P) ↔ IsClassicalElliptic m P :=
  forall_congr' fun _ ↦ isClassicalEllipticAt_smul_iff hc

/-- Over a manifold of positive dimension, the principal symbol of an operator elliptic at `x` is
nonzero at some covector at `x`, read in the preferred chart at `x`. -/
private theorem IsClassicalEllipticAt.exists_ne_zero [Nontrivial (CoordinateSpace n)] {x : M}
    (hPx : IsClassicalEllipticAt m P x) :
    ∃ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, classicalPrincipalSymbol m P x ξ ≠ 0 := by
  obtain ⟨η, hη⟩ := exists_ne (0 : CoordinateSpace n)
  have he : chartAt (CoordinateSpace n) x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x
  exact ⟨_, hPx _ ((innerSL_comp_mvfderiv_eq_zero_iff
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) (mem_chart_source _ x)).not.2 hη)⟩

/-- **Ellipticity forces the order.** Over a manifold of positive dimension, an operator elliptic
at some point is a classical pseudodifferential operator of order `m`: otherwise its principal
symbol vanishes by convention. -/
theorem IsClassicalEllipticAt.mem [Nontrivial (CoordinateSpace n)] {x : M}
    (hPx : IsClassicalEllipticAt m P x) : P ∈ classicalPseudodifferentialOperators m := by
  by_contra hP
  obtain ⟨ξ, hξ⟩ := hPx.exists_ne_zero
  exact hξ (classicalPrincipalSymbol_of_notMem hP x ξ)

/-- **Ellipticity forces the order of a properly supported operator.** A properly supported
operator elliptic at every point is a classical pseudodifferential operator of order `m`. Proper
support is only needed in dimension zero, where every operator is elliptic. -/
theorem IsClassicalElliptic.mem_of_isProperlySupported (hPe : IsClassicalElliptic m P)
    (hPs : IsProperlySupported P) : P ∈ classicalPseudodifferentialOperators m := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · -- An empty manifold has no charts.
    exact mem_classicalPseudodifferentialOperators_iff.2 ⟨hPs, fun e _ _ _ ↦ isEmptyElim (e.symm 0)⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact mem_classicalPseudodifferentialOperators_of_dim_eq_zero hn hPs m
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (hPe x).mem

/-- On a compact manifold, an operator whose principal symbol of order `m` is positive at nonzero
covectors is a classical pseudodifferential operator of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_of_pos [CompactSpace M]
    (h : ∀ x ξ, ξ ≠ 0 → 0 < classicalPrincipalSymbol m P x ξ) :
    P ∈ classicalPseudodifferentialOperators m :=
  (isClassicalElliptic_of_pos h).mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)

/-- **An elliptic operator has exact order `m`.** Over a manifold of positive dimension, an operator
elliptic at some point is not of order `m - 1`, since its principal symbol would vanish. -/
theorem IsClassicalEllipticAt.notMem_sub_one [Nontrivial (CoordinateSpace n)] {x : M}
    (hPx : IsClassicalEllipticAt m P x) : P ∉ classicalPseudodifferentialOperators (m - 1) := by
  intro hP
  obtain ⟨ξ, hξ⟩ := hPx.exists_ne_zero
  exact hξ (classicalPrincipalSymbol_eq_zero_of_mem_sub_one hP x ξ)

/-- In dimension zero every covector vanishes, so every operator is elliptic at every point. -/
theorem isClassicalEllipticAt_of_subsingleton [Subsingleton (CoordinateSpace n)] (x : M) :
    IsClassicalEllipticAt m P x := fun ξ hξ ↦ by
  -- The tangent space at `x` is `ℝ⁰`.
  have : Subsingleton (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    inferInstanceAs (Subsingleton (CoordinateSpace n))
  exact absurd (ContinuousLinearMap.ext fun v ↦ by
    simp [Subsingleton.elim v 0]) hξ

/-! ### Ellipticity in a chart -/

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}

/-- **Ellipticity in a chart.** Let `a` be the symbol of the chart compression
`u ↦ φ · (P ((ψ u) ∘ e)) ∘ e⁻¹` of a classical pseudodifferential operator `P` of order `m`. At a
point `x` of the chart source where `φ ψ` does not vanish, `P` is elliptic exactly when the
principal symbol of `a` is invertible at `e x` at every nonzero frequency. -/
theorem isClassicalEllipticAt_iff_forall_isInvertible
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {x : M} (hx : x ∈ e.source) (hφψ : φ (e x) * ψ (e x) ≠ 0) :
    IsClassicalEllipticAt m P x ↔
      ∀ η : CoordinateSpace n, η ≠ 0 → (a.principal.coefficient (e x, η)).IsInvertible := by
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hc : ((φ (e x) * ψ (e x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφψ
  simp_rw [coefficient_principal_eq_classicalPrincipalSymbol hP he φ ψ ha hx,
    ContinuousLinearMap.isInvertible_smul_id_iff, mul_ne_zero_iff, and_iff_right hc]
  refine ⟨fun h η hη ↦ h _ ((innerSL_comp_mvfderiv_eq_zero_iff he₁ hx).not.2 hη),
    fun h ξ hξ ↦ ?_⟩
  -- The covector `ξ` is `⟪η, ·⟫ ∘ de_x` for the frequency `η` dual to `ξ ∘ (de_x)⁻¹`.
  have hηξ := innerSL_toDual_symm_comp_inverse_mvfderiv he₁ hx ξ
  exact hηξ ▸ h _ (toDual_symm_comp_inverse_mvfderiv_ne_zero he₁ hx hξ)

/-- **The chart symbol of an elliptic operator.** Let `a` be the symbol of the chart compression of
`P` by `φ`, `ψ` in a chart `e`, and let `U` be an open set on which `φ ψ` does not vanish (so `U`
lies in the chart target). The restriction of `a` to `U` is an elliptic classical symbol on `U`
exactly when `P` is elliptic at `e⁻¹ y` for every `y ∈ U`. -/
theorem isElliptic_restrict_iff_forall_isClassicalEllipticAt
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {U : TopologicalSpace.Opens (CoordinateSpace n)} (hφψ : ∀ y ∈ U, φ y * ψ y ≠ 0) :
    (ClassicalSymbol.restrict U a).IsElliptic ↔ ∀ y ∈ U, IsClassicalEllipticAt m P (e.symm y) := by
  rw [ClassicalSymbol.isElliptic_restrict_iff]
  refine forall₂_congr fun y hy ↦ ?_
  have hU := OpenPartialHomeomorph.mem_target_of_mul_ne_zero (hφψ y hy)
  have hy' := e.right_inv hU
  rw [isClassicalEllipticAt_iff_forall_isInvertible hP ha (e.map_target hU)
    (hy'.symm ▸ hφψ y hy), hy']

/-! ### Openness -/

/-- **Ellipticity is an open condition.** A classical pseudodifferential operator elliptic at `x` is
elliptic at every point near `x`. -/
theorem IsClassicalEllipticAt.eventually {x : M} (hPx : IsClassicalEllipticAt m P x) :
    ∀ᶠ y in 𝓝 x, IsClassicalEllipticAt m P y := by
  -- In dimension zero every operator is elliptic; otherwise `P` has order `m`.
  rcases subsingleton_or_nontrivial (CoordinateSpace n) with hn | hn
  · exact .of_forall isClassicalEllipticAt_of_subsingleton
  have hP := hPx.mem
  set e := chartAt (CoordinateSpace n) x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source _ x
  -- A cutoff `χ` equal to `1` near `e x`, and the symbol `a` of the compression by `χ`, `χ`.
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    isCompact_singleton (singleton_subset_iff.2 (e.map_source hx))
  rw [nhdsSet_singleton] at hχ
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he χ χ
  have hinv := (isClassicalEllipticAt_iff_forall_isInvertible hP ha hx
    (by simp [hχ.self_of_nhds])).1 hPx
  -- The principal symbol of `a` is invertible near `e x` at every nonzero frequency.
  have hall := hχ.and (a.principal.eventually_forall_isInvertible_coefficient hinv)
  filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually hall] with y hy hy'
  exact (isClassicalEllipticAt_iff_forall_isInvertible hP ha hy (by simp [hy'.1])).2 hy'.2

variable (m P) in
/-- **Ellipticity is an open condition.** The points at which a classical pseudodifferential
operator is elliptic form an open set. -/
theorem isOpen_setOf_isClassicalEllipticAt :
    IsOpen {x : M | IsClassicalEllipticAt m P x} :=
  isOpen_iff_mem_nhds.2 fun _ hx ↦ hx.eventually

/-! ### The inverse principal symbol -/

/-- **The inverse principal symbol of an elliptic operator.** If `P` is elliptic of order `m`, the
inverse `σ_m(P)(x, ξ)⁻¹` of its principal symbol is a smooth positively homogeneous function of
degree `-m` on the cotangent bundle. -/
theorem IsClassicalElliptic.inv_classicalPrincipalSymbol_mem_homogeneousCotangentSymbols
    (hP : IsClassicalElliptic m P) :
    (fun x ξ ↦ (classicalPrincipalSymbol m P x ξ)⁻¹) ∈ homogeneousCotangentSymbols n M (-m) :=
  inv_mem_homogeneousCotangentSymbols classicalPrincipalSymbol_mem_homogeneousCotangentSymbols
    fun x ξ hξ ↦ isClassicalEllipticAt_iff.1 (isClassicalElliptic_iff.1 hP x) ξ hξ

/-! ### Local inverse symbols -/

/-- The chart symbol of `P` is elliptic on an open set containing a set `K` at whose points `φ ψ`
does not vanish and over which `P` is elliptic. -/
private theorem exists_isElliptic_restrict_of_forall_isClassicalEllipticAt
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {K : Set (CoordinateSpace n)} (hKφψ : ∀ y ∈ K, φ y * ψ y ≠ 0)
    (hKP : ∀ y ∈ K, IsClassicalEllipticAt m P (e.symm y)) :
    ∃ U : TopologicalSpace.Opens (CoordinateSpace n), K ⊆ U ∧
      (ClassicalSymbol.restrict U a).IsElliptic := by
  set U : TopologicalSpace.Opens (CoordinateSpace n) :=
    ⟨{y | φ y * ψ y ≠ 0 ∧ IsClassicalEllipticAt m P (e.symm y)},
      e.isOpen_setOf_mul_ne_zero_and_symm_mem φ ψ (isOpen_setOf_isClassicalEllipticAt m P)⟩
  exact ⟨U, fun y hy ↦ ⟨hKφψ y hy, hKP y hy⟩,
    (isElliptic_restrict_iff_forall_isClassicalEllipticAt (U := U) hP ha fun _ hy ↦ hy.1).2
      fun _ hy ↦ hy.2⟩

/-- **Ellipticity of a chart symbol over a compact set.** Let `a` be the symbol of the chart
compression of `P` by `φ`, `ψ` in a chart `e`, and `K` a compact set at whose points `φ ψ` does not
vanish (so `K` lies in the chart target) and over which `P` is elliptic. Then `a` is elliptic over
`K` at all frequencies of norm at least some radius `R`: its value is invertible there, with
`‖a(y, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`. -/
theorem exists_isEllipticOn_of_forall_isClassicalEllipticAt
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hKφψ : ∀ y ∈ K, φ y * ψ y ≠ 0) (hKP : ∀ y ∈ K, IsClassicalEllipticAt m P (e.symm y)) :
    ∃ R, a.toSymbol.IsEllipticOn {p | p.1 ∈ K ∧ R ≤ ‖p.2‖} := by
  obtain ⟨U, hKU, hUa⟩ := exists_isElliptic_restrict_of_forall_isClassicalEllipticAt hP ha hKφψ hKP
  exact ClassicalSymbol.exists_isEllipticOn_of_isElliptic_restrict hUa hKU hK

/-- **Local inverse symbols of an elliptic operator.** Let `a` be the symbol of the chart
compression of `P` by `φ`, `ψ` in a chart `e`, and `K` a compact set at whose points `φ ψ` does not
vanish (so `K` lies in the chart target) and over which `P` is elliptic. Then a symbol `b` of order
`-m` inverts `a` on both sides at all large frequencies and all positions near `K`. -/
theorem exists_comp_eq_id_of_forall_isClassicalEllipticAt
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hKφψ : ∀ y ∈ K, φ y * ψ y ≠ 0) (hKP : ∀ y ∈ K, IsClassicalEllipticAt m P (e.symm y)) :
    ∃ (b : Symbol n ℂ ℂ (-m)) (R : ℝ), ∀ᶠ y in 𝓝ˢ K, ∀ ξ, R ≤ ‖ξ‖ →
      b.coefficient (y, ξ) ∘L a.toSymbol.coefficient (y, ξ) = .id ℂ ℂ ∧
        a.toSymbol.coefficient (y, ξ) ∘L b.coefficient (y, ξ) = .id ℂ ℂ := by
  obtain ⟨U, hKU, hUa⟩ := exists_isElliptic_restrict_of_forall_isClassicalEllipticAt hP ha hKφψ hKP
  exact ClassicalSymbol.exists_comp_eq_id_of_isElliptic_restrict hUa hKU hK

/-! ### Differential operators -/

/-- **Elliptic differential operators.** The complexification of a differential operator `D` of
order at most `m` on the real-valued smooth functions on `M` is elliptic of order `m` at `x` exactly
when the geometric principal symbol of `D` (`TauCeti.smoothPrincipalSymbol`) vanishes at no nonzero
covector at `x`. -/
theorem isClassicalEllipticAt_complexifyLinearMap_iff {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m) (x : M) :
    IsClassicalEllipticAt m (ContMDiffMap.complexifyLinearMap D) x ↔
      ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
        smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨D, hD⟩ ξ ≠ 0 :=
  forall₂_congr fun ξ hξ ↦ by
    rw [classicalPrincipalSymbol_complexifyLinearMap hD x hξ, mul_ne_zero_iff,
      and_iff_right (pow_ne_zero _ Complex.I_ne_zero), Complex.ofReal_ne_zero]

/-- The complexification of a differential operator `D` of order at most `m` on the real-valued
smooth functions on `M` is elliptic of order `m` exactly when the geometric principal symbol of `D`
(`TauCeti.smoothPrincipalSymbol`) vanishes at no nonzero covector. For instance an operator with
negative definite principal symbol is elliptic. -/
theorem isClassicalElliptic_complexifyLinearMap_iff {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m) :
    IsClassicalElliptic m (ContMDiffMap.complexifyLinearMap D) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨D, hD⟩ ξ ≠ 0 :=
  forall_congr' fun x ↦ isClassicalEllipticAt_complexifyLinearMap_iff hD x

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2} {c : ℝ}

/-- **The principal symbol of an operator of Laplace type.** The complexification of an operator
of Laplace type with constant `c` has principal symbol `c ‖ξ‖²` of order `2`, the norm being the
one the metric induces on `T*ₓM`. -/
theorem IsLaplaceType.classicalPrincipalSymbol_complexifyLinearMap (hD : IsLaplaceType D c)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol 2 (ContMDiffMap.complexifyLinearMap
      (D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)) x ξ =
      c * ‖ξ‖ ^ 2 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have h := TauCeti.classicalPrincipalSymbol_complexifyLinearMap D.property x hξ
  rw [Nat.cast_ofNat] at h
  rw [h, hD.smoothPrincipalSymbol_eq, Complex.I_sq]
  push_cast
  ring

/-- **Operators of Laplace type are elliptic.** The complexification of an operator of Laplace
type, such as `-Δ`, is an elliptic classical pseudodifferential operator of order `2`. -/
theorem IsLaplaceType.isClassicalElliptic_complexifyLinearMap (hD : IsLaplaceType D c) :
    IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap
      (D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)) :=
    fun x ξ hξ ↦ by
  rw [hD.classicalPrincipalSymbol_complexifyLinearMap]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hD.pos.ne') (pow_ne_zero _
    (Complex.ofReal_ne_zero.2 fun h ↦ hξ ((ContinuousLinearMap.opNorm_zero_iff ξ).1 h)))

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- The complexification of `-Δ` is a classical pseudodifferential operator of order `2`. -/
theorem complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators :
    ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) ∈
      classicalPseudodifferentialOperators (n := n) (M := M) 2 := by
  simpa using complexifyLinearMap_mem_classicalPseudodifferentialOperators
    (neg_mem (smoothLaplaceBeltrami_mem_differentialOperators_two
      (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)))

/-- The complexification of `-Δ` is elliptic of order `2`. -/
theorem isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami :
    IsClassicalElliptic 2
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) := by
  simpa using (isLaplaceType_neg_smoothLaplaceBeltrami (I := 𝓘(ℝ, CoordinateSpace n))
    (M := M)).isClassicalElliptic_complexifyLinearMap

omit [T2Space M] in
/-- The complexification of `1 - Δ` is `1` plus the complexification of `-Δ`. -/
private theorem complexifyLinearMap_id_sub_smoothLaplaceBeltrami_eq :
    ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) =
      LinearMap.id +
        ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) := by
  rw [sub_eq_add_neg, map_add, ContMDiffMap.complexifyLinearMap_id]

/-- The complexification of `1 - Δ`, where `Δ = div grad`, is a classical pseudodifferential
operator of order `2`. -/
theorem complexifyLinearMap_id_sub_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators :
    ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) ∈
      classicalPseudodifferentialOperators (n := n) (M := M) 2 := by
  rw [complexifyLinearMap_id_sub_smoothLaplaceBeltrami_eq]
  exact add_mem (classicalPseudodifferentialOperators_le 2 (by norm_num)
      id_mem_classicalPseudodifferentialOperators)
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators

/-- **The complexification of `1 - Δ` is elliptic** of order `2`. -/
theorem isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami :
    IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap
      (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) := by
  -- `1 - Δ` differs from `-Δ` by the operator `1` of order `0 ≤ 2 - 1`.
  rw [complexifyLinearMap_id_sub_smoothLaplaceBeltrami_eq, add_comm,
    isClassicalElliptic_add_iff (classicalPseudodifferentialOperators_le 1 (by norm_num)
      id_mem_classicalPseudodifferentialOperators)]
  exact isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami

end TauCeti

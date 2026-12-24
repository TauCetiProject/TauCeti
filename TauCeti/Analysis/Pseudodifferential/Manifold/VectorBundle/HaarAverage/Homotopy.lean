/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Equivariant
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.RelativeNorm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Approximation
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Geometry.Manifold.VectorBundle.Section.IsometricAction
import TauCeti.MeasureTheory.Measure.Haar.Basic

/-!
# Smooth homotopies of equivariant elliptic operators

Let a compact Lie group `G` act on a compact manifold `M` and on complex vector bundles `E`, `F`
over `M` by fibrewise linear isometries. Let `p ↦ H p`, `p ∈ [0, 1]`, be a continuous homotopy of
invariant elliptic symbols: families of linear maps `H p (x, ξ) : E_x → F_x`, positively
homogeneous of degree `m`, bijective at nonzero covectors and invariant under `G`, whose readings
in charts and trivializations are continuous in the parameter, the position and the nonzero
frequency. The intermediate `H p` need not be smooth.

If equivariant classical pseudodifferential operators `P` and `R` of order `m` have principal
symbols `H 0` and `H 1`, this file joins them by a path `p ↦ Q p` of *equivariant elliptic*
classical operators of order `m` whose principal symbols are *jointly smooth* in the parameter, the
position and the nonzero frequency
(`TauCeti.exists_contDiffOn_equivariant_homotopy_of_continuous_homotopy`). The path is `P` for
`p ≤ 0` and `R` for `1 ≤ p`, and for a prescribed `ε > 0`

`‖σ_m(Q p)(x, ξ) v - H p (x, ξ) v‖ ≤ ε ‖H p (x, ξ) v‖` for `p ∈ [0, 1]`.

Moreover `Q p = ∑ₖ wₖ(p) Aₖ` for finitely many fixed classical operators `Aₖ` of order `m` and
smooth functions `wₖ`. So the extensions of `Q p` to Sobolev spaces depend continuously on `p` in
operator norm (`TauCeti.continuous_sectionChartSobolevExtension_sum_smul`): a homotopy of
invariant elliptic symbols lifts to a norm-continuous family of equivariant elliptic operators.
Without a group, the statement for symbols is
`TauCeti.exists_contDiffOn_homotopy_of_continuous_homotopy`.

## The argument

Symbols of classical operators approximate `H p` in the readings of a finite atlas
(`TauCeti.exists_mem_forall_dist_chartFrameReading_lt`), but they are not invariant. Averaging over
`G` makes them invariant, and moves the charts and frames in which the closeness is measured. So
closeness is measured relative to the size of `H p`, as in the display above, for the norms of the
fibres of `F`. This bound is open in the readings, uniformly along the homotopy
(`TauCeti.exists_forall_dist_chartFrameReading_lt_norm_sub_le_of_abs_sub_lt`), and it survives
averaging: the principal symbol of the average is the average of the moved principal symbols, and
each of them is as close to the moved `H p`, which is `H p` itself, since the action is isometric
(`TauCeti.norm_sectionClassicalPrincipalSymbol_sub_le_of_forall_apply_eq_integral`).

This gives `η > 0` and equivariant classical operators `B p`, `p ∈ [0, 1]`, such that the principal
symbol of `B p`, and `H p` itself, are within `ε` of `H p₀` relative to its size whenever
`|p - p₀| < η` (`TauCeti.exists_forall_norm_sectionClassicalPrincipalSymbol_sub_le`). Take
`1 / (L + 1) < η`, the operators `B₀ = P`, `Bₖ = B (k / (L + 1))` for `0 < k ≤ L` and `B_{L+1} = R`,
and

`Q p = B₀ + ∑_{k ≤ L} λ((L + 1) p - k) (Bₖ₊₁ - Bₖ)`

with the smooth transition `λ` from `0` on `(-∞, 0]` to `1` on `[1, ∞)`
(`Real.smoothTransition`). For `(L + 1) p ∈ [k, k + 1]` the operator `Q p` is a point of the segment
from `Bₖ` to `Bₖ₊₁`, both of whose principal symbols are within `ε` of `H p` relative to its size,
and this bound is convex. For `ε < 1` it makes `Q p` elliptic.

## Main results

* `TauCeti.exists_contDiffOn_equivariant_homotopy_of_continuous_homotopy`: equivariant operators
  whose principal symbols are the ends of a continuous homotopy of invariant elliptic symbols are
  joined by a path of equivariant elliptic operators with jointly smooth principal symbols, as
  close to the homotopy as required.
* `TauCeti.exists_forall_norm_sectionClassicalPrincipalSymbol_sub_le`: equivariant operators with
  principal symbols close to a continuous homotopy of invariant elliptic symbols.
* `TauCeti.norm_sectionClassicalPrincipalSymbol_sub_le_of_forall_apply_eq_integral`: averaging
  keeps closeness to an invariant family.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6) (averaging over a compact group) and §6, (6.2) (homotopies of elliptic
  symbols).
-/

public section

noncomputable section

open Bundle Set Metric MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Topology

namespace TauCeti

open Bundle.Trivialization (chartFrameReading)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {m : ℝ}

/-! ### Averaging keeps closeness -/

section Average

variable [CompactSpace M] [NeZero n]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν]
  {α : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {κF : ∀ (g : G) (x : M), F ((α g).symm x) →L[ℂ] F x}
  {κE : ∀ (g : G) (y : M), E y →L[ℂ] E ((α g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- **Averaging keeps closeness to an invariant family.** Let `Q` be the average of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` over a compact group `G` acting through
diffeomorphisms `α g` of `M` and fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and
`κE g x : E_x → E_{(α g)⁻¹ x}`, for a probability measure `ν`, as in
`integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral` in
the namespace `TauCeti`, where the maps `κF g x` preserve the norms of the fibres. Let `S` be an
invariant family of linear maps `S(x, ξ) : E_x → F_x`:
`κF g x ∘ S((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = S(x, ξ)`. If
`‖σ_m(P)(x, ξ) v - S(x, ξ) v‖ ≤ ε ‖S(x, ξ) v‖` for every nonzero covector `ξ` and every `v`, then
the same holds for `σ_m(Q)`: it is the average of the moved principal symbols of `P`, each of which
satisfies the bound by invariance. -/
theorem norm_sectionClassicalPrincipalSymbol_sub_le_of_forall_apply_eq_integral
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (κF g x (P (σ g s) ((α g).symm x))) ∂ν)
    (hκFn : ∀ g x (f : F ((α g).symm x)), ‖κF g x f‖ = ‖f‖)
    {S : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hS : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      κF g x (S ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = S x ξ w) {ε : ℝ}
    (hPS : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x,
      ‖sectionClassicalPrincipalSymbol m P x ξ v - S x ξ v‖ ≤ ε * ‖S x ξ v‖)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (w : E x) :
    ‖sectionClassicalPrincipalSymbol m Q x ξ w - S x ξ w‖ ≤ ε * ‖S x ξ w‖ := by
  -- The moved principal symbols of `P` satisfy the bound.
  have hg (g : G) : ‖κF g x (sectionClassicalPrincipalSymbol m P ((α g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
      (κE g x w)) - S x ξ w‖ ≤ ε * ‖S x ξ w‖ := by
    rw [← hS g x ξ w, ← map_sub, hκFn, hκFn]
    exact hPS _ _ (fun h0 ↦ hξ (((α g).comp_mfderiv_eq_zero_iff (by simp) _).1 h0)) _
  -- So does their average, tested against the continuous linear functionals on `F_x`.
  refine NormedSpace.norm_le_dual_bound ℂ _ ((norm_nonneg _).trans (hPS x ξ hξ w)) fun f ↦ ?_
  obtain ⟨hint, heq⟩ :=
    integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
      ν hα hκF hκE hσ hP hQ x ξ w f
  have hc : f (S x ξ w) = ∫ _, f (S x ξ w) ∂ν := by simp
  rw [map_sub, heq, hc, ← integral_sub hint (integrable_const _)]
  refine (norm_integral_le_of_norm_le_const (C := ε * ‖S x ξ w‖ * ‖f‖)
    (Filter.Eventually.of_forall fun g ↦ ?_)).trans_eq (by simp)
  rw [← map_sub, mul_comm]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg g) (norm_nonneg f))

end Average

/-! ### Smooth paths of operators -/

section Path

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- **A smooth path through finitely many operators.** For classical pseudodifferential operators
`B 0, …, B (L + 1)` of order `m` there is a path `p ↦ Q p`, equal to `B 0` for `p ≤ 0` and to
`B (L + 1)` for `1 ≤ p`, whose values are points `(1 - τ) B j + τ B (j + 1)` of the segments between
consecutive operators, with `(L + 1) p ∈ [j, j + 1]` when `p ∈ [0, 1]`. The readings of the
principal symbols of `Q p` are jointly smooth, and `Q p` is a finite combination of fixed classical
operators of order `m` with smooth coefficients. -/
private theorem exists_contDiffOn_path (L : ℕ) {B : ℕ →
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)}
    (hB : ∀ k, B k ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : ℝ → (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ p ≤ 0, Q p = B 0) ∧ (∀ p, 1 ≤ p → Q p = B (L + 1)) ∧
      (∀ p, ∃ j ≤ L, (p ∈ Icc (0 : ℝ) 1 → (L + 1 : ℝ) * p ∈ Icc (j : ℝ) (j + 1)) ∧
        ∃ τ ∈ Icc (0 : ℝ) 1, Q p = ((1 - τ : ℝ) : ℂ) • B j + (τ : ℂ) • B (j + 1)) ∧
      (∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
        (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
        (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
        (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
        ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
          chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) *
            ℓ (t₀'.continuousLinearMapAt ℂ x
              (sectionClassicalPrincipalSymbol m (Q q.1) x ξ (t₀.symm x v)))) e₀ q.2)
          (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0}))) ∧
      ∃ (N : ℕ) (w : Fin N → ℝ → ℝ) (A : Fin N →
          (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)),
        (∀ k, ContDiff ℝ ∞ (w k)) ∧ (∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) ∧
          ∀ p, Q p = ∑ k, ((w k p : ℝ) : ℂ) • A k := by
  set f : ℕ → ℝ → ℝ := fun i p ↦ Real.smoothTransition ((L + 1 : ℝ) * p - i)
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hBs (i : ℕ) : B (i + 1) - B i ∈ sectionClassicalPseudodifferentialOperators m :=
    sub_mem (hB _) (hB _)
  refine ⟨fun p ↦ B 0 + ∑ i ∈ Finset.range (L + 1), ((f i p : ℝ) : ℂ) • (B (i + 1) - B i),
    fun p hp ↦ ?_, fun p hp ↦ ?_, fun p ↦ ?_, fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ e₀ he₀ ↦ ?_,
    L + 2, Fin.cons (fun _ ↦ 1) fun i ↦ f i, Fin.cons (B 0) fun i ↦ B (i + 1) - B i,
    Fin.cases contDiff_const fun i ↦ hf i, Fin.cases (hB 0) fun i ↦ hBs i, fun p ↦ ?_⟩
  · simpa only [f, Complex.coe_algebraMap] using add_sum_smoothTransition_smul_sub_of_nonpos
      (R := ℂ) B L (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp)
  · simpa only [f, Complex.coe_algebraMap] using add_sum_smoothTransition_smul_sub_of_le
      (R := ℂ) B (le_mul_of_one_le_right (by positivity) hp)
  · obtain ⟨j, hj, hjp, τ, hτ, h⟩ :=
      exists_add_sum_smoothTransition_smul_sub_eq (R := ℂ) B L ((L + 1 : ℝ) * p)
    exact ⟨j, hj, fun hp ↦ hjp ⟨mul_nonneg (by positivity) hp.1,
      mul_le_of_le_one_right (by positivity) hp.2⟩, τ, hτ, by
        simpa only [f, Complex.coe_algebraMap] using h⟩
  · -- The principal symbol of `Q p` is the same combination of the principal symbols.
    refine (contDiffOn_chartCotangentSymbol_add_sum_smul (Finset.range (L + 1))
      ⟨sectionClassicalPrincipalSymbol m (B 0),
        sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols⟩
      (fun i ↦ ⟨sectionClassicalPrincipalSymbol m (B (i + 1) - B i),
        sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols⟩)
      hf t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀).congr fun q _ ↦ ?_
    have hsmul (i : ℕ) := Submodule.smul_mem (sectionClassicalPseudodifferentialOperators m)
      ((f i q.1 : ℝ) : ℂ) (hBs i)
    simp only [chartCotangentSymbol_apply, Submodule.coe_add, Submodule.coe_sum,
      Submodule.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      sectionClassicalPrincipalSymbol_add (hB 0) (Submodule.sum_mem _ fun i _ ↦ hsmul i),
      sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ hsmul i,
      sectionClassicalPrincipalSymbol_smul (hBs _)]
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_one, one_smul,
      Finset.sum_range]

end Path

/-! ### Homotopies of invariant symbols -/

section Homotopy

variable [CompactSpace M] [NeZero n]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [IsManifold IG ∞ G] [T2Space G] [CompactSpace G] [MulAction G M]
  {α : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {κF : ∀ (g : G) (x : M), F ((α g).symm x) →L[ℂ] F x}
  {κE : ∀ (g : G) (y : M), E y →L[ℂ] E ((α g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- **Equivariant operators close to an invariant homotopy.** Let a compact Lie group `G` act on a
compact manifold `M` of positive dimension through diffeomorphisms `α g` with
`(α g)⁻¹ x = g⁻¹ • x`, and on the bundles `E`, `F` by fibrewise linear isometries `Φ`, `Ψ`, read
through fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and `κE g x : E_x → E_{(α g)⁻¹ x}` smooth in
trivializations jointly in `g` and the point. Let `p ↦ H p`, `p ∈ [0, 1]`, be a continuous homotopy
of invariant elliptic families of linear maps, positively homogeneous of degree `m`. For every
`ε > 0` there are `η > 0` and equivariant classical pseudodifferential operators `Q p`,
`p ∈ [0, 1]`, of order `m` such that, whenever `|p - p₀| < η`, both the principal symbol of `Q p`
and `H p` are within `ε` of `H p₀` relative to its size:
`‖σ_m(Q p)(x, ξ) v - H p₀ (x, ξ) v‖ ≤ ε ‖H p₀ (x, ξ) v‖` for every nonzero covector `ξ` and every
`v`, and likewise for `H p`. Each `Q p` is the Haar average of an operator whose principal symbol
is close to `H p` in the readings of a finite atlas. -/
theorem exists_forall_norm_sectionClassicalPrincipalSymbol_sub_le
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    (hHG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (w : E x), κF g x (H p ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = H p x ξ w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ Q : Icc (0 : ℝ) 1 →
        (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ p, Q p ∈ sectionClassicalPseudodifferentialOperators m) ∧
      (∀ p (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q p v y = Ψ g y (Q p u (g⁻¹ • y))) ∧
      ∀ p₀ p : Icc (0 : ℝ) 1, |(p : ℝ) - p₀| < η →
        ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x,
          ‖sectionClassicalPrincipalSymbol m (Q p) x ξ v - H p₀ x ξ v‖ ≤ ε * ‖H p₀ x ξ v‖ ∧
            ‖H p x ξ v - H p₀ x ξ v‖ ≤ ε * ‖H p₀ x ξ v‖ := by
  -- Average over the normalized Haar measure of `G`.
  borelize G
  set ν : Measure G := Measure.haarMeasure ⊤
  -- Charts with cutoffs summing to `1`, each over the base sets of trivializations of `E`, `F`.
  obtain ⟨N, x₀, θ, hθU, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := CoordinateSpace n) (M := M)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ Filter.inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  have hc (i : Fin N) : chartAt (CoordinateSpace n) (x₀ i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (x₀ i)
  have hθ' (x : M) := hθ x (mem_univ x)
  have hθT (i : Fin N) := (hθU i).2
  set T := fun i ↦ trivializationAt V E (x₀ i)
  set T' := fun i ↦ trivializationAt W F (x₀ i)
  -- The readings of `H` are continuous, with margins of closeness `δᵢ` along steps `η`.
  have hHc (i : Fin N) : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading (T i) (T' i) (chartAt (CoordinateSpace n) (x₀ i)) (H q.1) q.2)
      (Icc 0 1 ×ˢ (tsupport (θ i) ×ˢ sphere 0 1)) :=
    (continuousOn_chartFrameReading (hc i) (T i) (T' i) (hθT i) hH).mono
      (prod_mono subset_rfl (prod_mono subset_rfl fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩))
  obtain ⟨δ, hδ, η, hη, hδη⟩ :=
    exists_forall_dist_chartFrameReading_lt_norm_sub_le_of_abs_sub_lt hc T T' hθT hHc hHb hε
  -- At each parameter, a classical operator `B p` with principal symbol within `δᵢ` of `H p`.
  choose B hB hBH using fun p : Icc (0 : ℝ) 1 ↦ exists_mem_forall_dist_chartFrameReading_lt hc T T'
    hθ' hθT (hHh p p.property)
    (fun i ↦ (hHc i).comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq ↦ ⟨p.property, hq⟩) hδ
  -- Its Haar average `Q p`, an equivariant classical operator.
  choose Q hQ hQint hQG using fun p : Icc (0 : ℝ) 1 ↦
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
      ν hα hκF hκE σ hσ Φ Ψ hκFΨ hσΦ (hB p)
  refine ⟨η, hη, Q, hQ, hQG, fun p₀ p hp x ξ hξ v ↦ ⟨?_, ?_⟩⟩
  · refine norm_sectionClassicalPrincipalSymbol_sub_le_of_forall_apply_eq_integral ν hα hκF hκE hσ
      (hB p) (fun s x f ↦ ?_) (Ψ.norm_apply_eq_of_forall_apply_eq hαG hκFΨ) (hHG p₀ p₀.property)
      (fun x ξ hξ v ↦ ?_) x hξ v
    · simp only [hκFΨ]
      exact (hQint p s x f).2
    · exact norm_sub_le_of_forall_norm_eq_one hc (hHh p₀ p₀.property)
        (fun x ξ r hr ↦ sectionClassicalPrincipalSymbol_smul_covector x ξ hr)
        (fun i y hy u hu ↦ hδη p₀ p₀.property p p.property hp i y hy u hu _ (hBH p i y hy u hu))
        (hθ' x) hξ v
  · exact norm_sub_le_of_forall_norm_eq_one hc (hHh p₀ p₀.property) (hHh p p.property)
      (fun i y hy u hu ↦ hδη p₀ p₀.property p p.property hp i y hy u hu _ (by
        rw [dist_self]; exact hδ i)) (hθ' x) hξ v

/-- **Equivariant operators at evenly spaced parameters.** In the setting of
`TauCeti.exists_forall_norm_sectionClassicalPrincipalSymbol_sub_le`, let `P` and `R` be equivariant
classical operators of order `m` with principal symbols `H 0` and `H 1` at nonzero covectors. For
every `ε > 0` there are `L` and equivariant classical operators `B 0 = P, B 1, …, B (L + 1) = R` of
order `m` such that the principal symbols of `B j` and `B (j + 1)` are within `ε` of `H p` relative
to its size whenever `(L + 1) p ∈ [j, j + 1]`. -/
private theorem exists_equivariant_nodes
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    (hHG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (w : E x), κF g x (H p ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = H p x ξ w)
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hPH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m P x ξ = H 0 x ξ)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hRH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m R x ξ = H 1 x ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (B : ℕ →
        (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)),
      B 0 = P ∧ B (L + 1) = R ∧ (∀ k, B k ∈ sectionClassicalPseudodifferentialOperators m) ∧
      (∀ k (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, B k v y = Ψ g y (B k u (g⁻¹ • y))) ∧
      ∀ j ≤ L, ∀ p ∈ Icc (0 : ℝ) 1, (L + 1 : ℝ) * p ∈ Icc (j : ℝ) (j + 1) →
        ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x,
          ‖sectionClassicalPrincipalSymbol m (B j) x ξ v - H p x ξ v‖ ≤ ε * ‖H p x ξ v‖ ∧
            ‖sectionClassicalPrincipalSymbol m (B (j + 1)) x ξ v - H p x ξ v‖ ≤
              ε * ‖H p x ξ v‖ := by
  obtain ⟨η, hη, Q, hQ, hQG, hQH⟩ := exists_forall_norm_sectionClassicalPrincipalSymbol_sub_le
    hα hαG hκF hκE hσ Φ Ψ hκFΨ hσΦ hH hHh hHb hHG hε
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 1 / (L + 1 : ℝ) < η :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)).exists
  -- The nodes `q k = min (k / (L + 1)) 1`.
  set q : ℕ → Icc (0 : ℝ) 1 := fun k ↦
    ⟨min (k / (L + 1 : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  set B : ℕ → (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
    fun k ↦ if k = 0 then P else if k = L + 1 then R else Q (q k) with hBdef
  have hB (k : ℕ) : B k = P ∧ k = 0 ∨ B k = R ∧ k = L + 1 ∨ B k = Q (q k) := by
    rcases eq_or_ne k 0 with hk | hk
    · exact .inl ⟨by simp [hBdef, hk], hk⟩
    rcases eq_or_ne k (L + 1) with hkL | hkL
    · exact .inr (.inl ⟨by simp [hBdef, hkL], hkL⟩)
    · exact .inr (.inr (by simp [hBdef, hk, hkL]))
  -- The principal symbol of `B k` is close to `H p` when `(L + 1) p` is within `1` of `k`.
  have hclose {k : ℕ} (hk : k ≤ L + 1) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
      (hkp : |(k : ℝ) - (L + 1) * p| ≤ 1) (x : M)
      (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x) :
      ‖sectionClassicalPrincipalSymbol m (B k) x ξ v - H p x ξ v‖ ≤ ε * ‖H p x ξ v‖ := by
    have hqk : (q k : ℝ) = k / (L + 1 : ℝ) :=
      min_eq_left ((div_le_one (by positivity)).2 (by exact_mod_cast hk))
    have hstep : |(q k : ℝ) - p| < η := by
      rw [hqk, show (k / (L + 1) : ℝ) - p = ((k : ℝ) - (L + 1) * p) / (L + 1) by field_simp,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < L + 1)]
      exact (div_le_div_of_nonneg_right hkp (by positivity)).trans_lt hL
    have h := hQH ⟨p, hp⟩ (q k) hstep x ξ hξ v
    rcases hB k with ⟨hBk, rfl⟩ | ⟨hBk, rfl⟩ | hBk
    · rw [hBk, hPH x ξ hξ]
      simpa [hqk] using h.2
    · rw [hBk, hRH x ξ hξ]
      simpa [hqk, div_self (by positivity : (L + 1 : ℝ) ≠ 0)] using h.2
    · exact hBk ▸ h.1
  refine ⟨L, B, by simp [hBdef], by simp [hBdef], fun k ↦ ?_, fun k ↦ ?_,
    fun j hj p hp hjp x ξ hξ v ↦
      ⟨hclose (hj.trans L.le_succ) hp (abs_le.2 ⟨by linarith [hjp.2], by linarith [hjp.1]⟩)
        x ξ hξ v,
        hclose (Nat.succ_le_succ hj) hp (abs_le.2 ⟨by push_cast; linarith [hjp.2], by
          push_cast; linarith [hjp.1]⟩) x ξ hξ v⟩⟩
  · rcases hB k with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h]
    exacts [hP, hR, hQ _]
  · rcases hB k with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h]
    exacts [hPG, hRG, hQG _]

/-- **Smooth homotopies of equivariant elliptic operators from continuous homotopies of invariant
symbols.** Let a compact Lie group `G` act on a compact manifold `M` of positive dimension through
diffeomorphisms `α g` with `(α g)⁻¹ x = g⁻¹ • x`, and on the bundles `E`, `F` by fibrewise linear
isometries `Φ`, `Ψ`, read through fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and
`κE g x : E_x → E_{(α g)⁻¹ x}` smooth in trivializations jointly in `g` and the point.

Let `p ↦ H p`, `p ∈ [0, 1]`, be a family of linear maps `H p (x, ξ) : E_x → F_x` indexed by
covectors, positively homogeneous of degree `m`, bijective at every nonzero covector and invariant,
`κF g x ∘ H p ((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = H p (x, ξ)`, whose readings in all trivializations,
read in every chart of the maximal atlas, depend continuously on the parameter, the position and
the nonzero frequency. Let `P` and `R` be equivariant classical pseudodifferential operators of
order `m` whose principal symbols are `H 0` and `H 1` at nonzero covectors, and let `ε > 0`. Then
there are equivariant elliptic classical operators `Q p` of order `m`, for all real `p`, with
`Q p = P` for `p ≤ 0` and `Q p = R` for `1 ≤ p`, such that

* the readings of the principal symbols of `Q p` are jointly smooth in the parameter, the position
  and the nonzero frequency;
* `‖σ_m(Q p)(x, ξ) v - H p (x, ξ) v‖ ≤ ε ‖H p (x, ξ) v‖` for `p ∈ [0, 1]`, every nonzero covector
  `ξ` and every `v`;
* `Q p = ∑ₖ wₖ(p) Aₖ` for finitely many classical operators `Aₖ` of order `m` and smooth real
  functions `wₖ`, so that the Sobolev extensions of `Q p` depend continuously on `p` in operator
  norm (`TauCeti.continuous_sectionChartSobolevExtension_sum_smul`). -/
theorem exists_contDiffOn_equivariant_homotopy_of_continuous_homotopy
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    (hHG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (w : E x), κF g x (H p ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = H p x ξ w)
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hPH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m P x ξ = H 0 x ξ)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hRH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m R x ξ = H 1 x ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ → (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ p ≤ 0, Q p = P) ∧ (∀ p, 1 ≤ p → Q p = R) ∧
      (∀ p, Q p ∈ sectionClassicalPseudodifferentialOperators m) ∧
      (∀ p, IsSectionClassicalElliptic m (Q p)) ∧
      (∀ p (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q p v y = Ψ g y (Q p u (g⁻¹ • y))) ∧
      (∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
        (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
        (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
        (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
        ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
          chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) *
            ℓ (t₀'.continuousLinearMapAt ℂ x
              (sectionClassicalPrincipalSymbol m (Q q.1) x ξ (t₀.symm x v)))) e₀ q.2)
          (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0}))) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        ∀ v : E x, ‖sectionClassicalPrincipalSymbol m (Q p) x ξ v - H p x ξ v‖ ≤
          ε * ‖H p x ξ v‖) ∧
      ∃ (N : ℕ) (w : Fin N → ℝ → ℝ) (A : Fin N →
          (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)),
        (∀ k, ContDiff ℝ ∞ (w k)) ∧ (∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) ∧
          ∀ p, Q p = ∑ k, ((w k p : ℝ) : ℂ) • A k := by
  -- A precision at most `1 / 2` forces ellipticity.
  obtain ⟨L, B, hB₀, hB₁, hB, hBG, hBH⟩ := exists_equivariant_nodes hα hαG hκF hκE hσ Φ Ψ hκFΨ hσΦ
    hH hHh hHb hHG hP hPG hPH hR hRG hRH (lt_min hε one_half_pos)
  obtain ⟨Q, hQ₀, hQ₁, hQB, hQc, hQA⟩ := exists_contDiffOn_path L hB
  -- On `[0, 1]`, `Q p` is on a segment between operators with symbols close to `H p`.
  have hclose (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (x : M)
      (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x) :
      ‖sectionClassicalPrincipalSymbol m (Q p) x ξ v - H p x ξ v‖ ≤
        min ε (1 / 2) * ‖H p x ξ v‖ := by
    obtain ⟨j, hj, hjp, τ, hτ, hQp⟩ := hQB p
    obtain ⟨h₀, h₁⟩ := hBH j hj p hp (hjp hp) x ξ hξ v
    rw [← mem_closedBall_iff_norm] at h₀ h₁ ⊢
    have h := convex_closedBall (H p x ξ v) _ h₀ h₁ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
    rwa [hQp, sectionClassicalPrincipalSymbol_add (Submodule.smul_mem _ _ (hB j))
      (Submodule.smul_mem _ _ (hB (j + 1))), sectionClassicalPrincipalSymbol_smul (hB j),
      sectionClassicalPrincipalSymbol_smul (hB (j + 1)), LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Complex.coe_smul, Complex.coe_smul]
  have hell (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : IsSectionClassicalElliptic m (Q p) := by
    refine isSectionClassicalElliptic_of_norm_sub_lt (hHb p hp) fun x ξ hξ v hv ↦
      (hclose p hp x ξ hξ v).trans_lt ?_
    have hHv : 0 < ‖H p x ξ v‖ :=
      norm_pos_iff.2 fun h ↦ hv ((hHb p hp x ξ hξ).1 (h.trans (map_zero _).symm))
    exact mul_lt_of_lt_one_left hHv ((min_le_right _ _).trans_lt one_half_lt_one)
  refine ⟨Q, fun p hp ↦ (hQ₀ p hp).trans hB₀, fun p hp ↦ (hQ₁ p hp).trans hB₁, fun p ↦ ?_,
    fun p ↦ ?_, fun p g u v hv y ↦ ?_, hQc, fun p hp x ξ hξ v ↦ (hclose p hp x ξ hξ v).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)), hQA⟩
  · obtain ⟨j, -, -, τ, -, hQp⟩ := hQB p
    exact hQp ▸ add_mem (Submodule.smul_mem _ _ (hB j)) (Submodule.smul_mem _ _ (hB (j + 1)))
  · -- Outside `[0, 1]` the path is constant.
    rcases le_total p 0 with hp0 | hp0
    · exact hQ₀ p hp0 ▸ hQ₀ 0 le_rfl ▸ hell 0 (left_mem_Icc.2 zero_le_one)
    rcases le_total 1 p with hp1 | hp1
    · exact hQ₁ p hp1 ▸ hQ₁ 1 le_rfl ▸ hell 1 (right_mem_Icc.2 zero_le_one)
    · exact hell p ⟨hp0, hp1⟩
  · obtain ⟨j, -, -, τ, -, hQp⟩ := hQB p
    simp only [hQp, LinearMap.add_apply, LinearMap.smul_apply, ContMDiffSection.coe_add,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.add_apply, Pi.smul_apply, hBG j g u v hv y,
      hBG (j + 1) g u v hv y, map_add, map_smul]

end Homotopy

end TauCeti

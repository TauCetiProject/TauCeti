/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Differential operators on a manifold in local coordinates

Let `M` be a Hausdorff manifold modelled on a finite-dimensional real space `E`, and let `D` be a
linear endomorphism of the smooth functions `C^∞(M)`. Grothendieck's notion of a differential
operator of order at most `m` (`TauCeti.differentialOperators`) asks that all `(m + 1)`-fold
commutators of `D` with multiplication operators vanish; no continuity of `D` is assumed. The
classical notion asks instead that in every chart `e` of the maximal atlas, with coordinates
along a basis `b` of `E`, `D` be a finite coordinate expression

`(D f)(x) = ∑_{|α| ≤ m} c_α(e x) ∂^α (f ∘ e⁻¹)(e x)`,  `x ∈ e.source`,

with coefficients `c_α` smooth on the chart target. Here `∂^α` is the iterated derivative along
the basis vectors, each `bᵢ` taken `αᵢ` times (`TauCeti.multiIndexWord`). This file proves that
the two notions agree
(`Module.Basis.mem_differentialOperators_iff_forall_exists_contDiffOn_apply_eq_sum`) and that the
coefficients are unique.

* Grothendieck's operators have coordinate expressions in every chart
  (`OpenPartialHomeomorph.exists_contDiffOn_forall_apply_eq_sum`). Near a point `y` of the chart
  target, the chart compression `g ↦ θ · (D ((θ g) ∘ e)) ∘ e⁻¹` by a cutoff `θ` equal to `1` near
  `y` is a differential operator on `C^∞(E)`
  (`OpenPartialHomeomorph.chartCompression_mem_differentialOperators`), hence a coordinate
  expression on `E` with smooth coefficients
  (`Module.Basis.eq_coordinateOperator_coordinateCoeff`), and it computes `D` near `e⁻¹ y` because
  `D` is local. Two such compressions agree near every point where both cutoffs are `1`, and the
  coordinate coefficients at a point only depend on the values of the operator there, so the
  coefficients of the compressions glue to functions on the whole chart target.
* Conversely, an operator whose value at each point `x` only depends on the derivatives of order
  at most `m` at `e x` of the chart expression in some chart `e` around `x` is a differential
  operator of order at most `m`
  (`TauCeti.mem_differentialOperators_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero`): a
  function in the `(m + 1)`-st power of the ideal `I_x` of functions vanishing at `x` has
  vanishing `m`-jet at `e x`
  (`OpenPartialHomeomorph.iteratedFDeriv_comp_symm_eq_zero_of_mem_smoothVanishingIdeal_pow`), and
  `D` has order at most `m` exactly when `(D f)(x) = 0` for such `f`
  (`TauCeti.mem_differentialOperators_iff_forall_apply_eq_zero`). These facts only involve the
  vanishing ideals and the atlas and are proved in
  `TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow`. The coefficients need not be smooth for
  this direction.
* The values `c_α(e x)`, `|α| ≤ m`, are determined by the values `(D f)(x)`
  (`OpenPartialHomeomorph.eq_of_forall_sum_mul_iteratedFDeriv_comp_symm_eq`): the chart pullback
  of the monomial `∏ⱼ (uⱼ - uⱼ(e x)) ^ βⱼ` in the coordinates `uⱼ` of `b`, cut off near `e x`, has
  `∂^α` equal to `β!` at `e x` for `α = β` and to `0` otherwise.

On `E` itself this is `Module.Basis.mem_differentialOperators_iff_exists_eq_coordinateOperator`.

The principal symbol `TauCeti.smoothPrincipalSymbol`, defined by iterated commutators, is the
top-order part of the coordinate expression: if `(D f)(x) = ∑_{|α| ≤ m} c_α ∂^α (f ∘ e⁻¹)(e x)` at
a point `x` of the chart source, then at a covector `ξ` at `x`

`σ(D)(x, ξ) = ∑_{|α| = m} c_α ∏ᵢ ξ(∂ᵢ) ^ αᵢ`,

where `∂ᵢ = d(e⁻¹)(bᵢ)` are the coordinate tangent vectors at `x`
(`OpenPartialHomeomorph.smoothPrincipalSymbol_eq_sum_mfderiv_symm`). The proof compresses `D` to
the chart by a cutoff equal to `1` near `e x`: the compression has the same coefficients at `e x`
(`Module.Basis.coordinateCoeff_apply_eq_of_forall_apply_eq_sum`), so its principal symbol there is
the polynomial (`Module.Basis.smoothPrincipalSymbol_eq_sum_of_forall_apply_eq_sum`), and it is the
principal symbol of `D` read through the chart
(`OpenPartialHomeomorph.smoothPrincipalSymbol_chartCompressionDifferentialOperators`).

## Main results

* `OpenPartialHomeomorph.exists_contDiffOn_forall_apply_eq_sum`: a differential operator of order
  at most `m` is a coordinate expression of order `m` with smooth coefficients in every chart.
* `OpenPartialHomeomorph.eq_of_forall_sum_mul_iteratedFDeriv_comp_symm_eq`: uniqueness of the
  coefficients.
* `Module.Basis.mem_differentialOperators_iff_forall_exists_contDiffOn_apply_eq_sum`: the
  differential operators of order at most `m` on `C^∞(M)` are exactly the operators which are
  coordinate expressions of order `m` with smooth coefficients in every chart.
* `OpenPartialHomeomorph.smoothPrincipalSymbol_comp_mfderiv_eq_sum`,
  `OpenPartialHomeomorph.smoothPrincipalSymbol_eq_sum_mfderiv_symm`: the principal symbol is the
  polynomial `∑_{|α| = m} c_α ξ^α` in the top-order coefficients of the coordinate expression.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19.
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
-/

public section

noncomputable section

open Set Filter Finset Topology TauCeti
open scoped ContDiff Manifold Nat Distributions

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)

include he

/-! ### Compressions of local operators by cutoffs equal to `1` near a point -/

section Local

variable {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  (hD : ∀ (f g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M), (f : M → ℝ) =ᶠ[𝓝 x] g → D f x = D g x)
include hD

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **A local operator read through a chart compression.** Let `D` be local: `(D f)(x)` only
depends on `f` near `x`. If the cutoff `θ` is `1` near `e x`, the value of `D f` at `x` is the
value at `e x` of the chart compression of `D` by `θ` on both sides, applied to the pushforward
`θ · (f ∘ e⁻¹)`. -/
theorem apply_eq_chartCompression_cutoffPushforward {x : M} (hx : x ∈ e.source)
    (hθ : (θ : E → ℝ) =ᶠ[𝓝 (e x)] 1) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    D f x = e.chartCompression he θ θ D (e.cutoffPushforward he θ f) (e x) := by
  rw [chartCompression_apply, hθ.eq_of_nhds, Pi.one_apply, one_mul, e.left_inv hx]
  refine hD _ _ x ?_
  filter_upwards [e.cutoffPullback_eventuallyEq he hx hθ _, e.open_source.mem_nhds hx,
    (e.continuousAt hx).eventually (e.cutoffPushforward_eventuallyEq he hθ f)] with x' h₁ hx' h₂
  rw [h₁, Function.comp_apply, h₂, Function.comp_apply, e.left_inv hx']

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Chart compressions agree where their cutoffs are `1`.** If two cutoffs `θ` and `θ'` are both
`1` near `y`, the compressions of a local operator `D` by `θ` and by `θ'` take the same values near
`y`. -/
theorem eventually_chartCompression_apply_eq {θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {y : E}
    (hy : y ∈ e.target) (hθ : (θ : E → ℝ) =ᶠ[𝓝 y] 1) (hθ' : (θ' : E → ℝ) =ᶠ[𝓝 y] 1) :
    ∀ᶠ z in 𝓝 y, ∀ g, e.chartCompression he θ θ D g z = e.chartCompression he θ' θ' D g z := by
  filter_upwards [e.open_target.mem_nhds hy, hθ.eventually_nhds, hθ'.eventually_nhds]
    with z hz (hθz : (θ : E → ℝ) =ᶠ[𝓝 z] 1) (hθ'z : (θ' : E → ℝ) =ᶠ[𝓝 z] 1) g
  have hzx : e (e.symm z) = z := e.right_inv hz
  rw [chartCompression_apply, chartCompression_apply, hθz.eq_of_nhds, hθ'z.eq_of_nhds]
  congr 1
  refine hD _ _ _ ?_
  have hz' := e.map_target hz
  exact (e.cutoffPullback_eventuallyEq he hz' (by rwa [hzx]) g).trans
    (e.cutoffPullback_eventuallyEq he hz' (by rwa [hzx]) g).symm

end Local

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

include he

/-! ### Coordinate expressions in a chart -/

/-- **Differential operators in local coordinates.** In every chart `e` of the maximal atlas, a
differential operator `D` of order at most `m` on `C^∞(M)` is a coordinate expression

`(D f)(x) = ∑_{|α| ≤ m} c_α(e x) ∂^α (f ∘ e⁻¹)(e x)`,  `x ∈ e.source`,

with coefficients `c_α` smooth on the chart target, where `∂^α` is the iterated derivative along
the basis vectors `bᵢ`, each taken `αᵢ` times. -/
theorem exists_contDiffOn_forall_apply_eq_sum
    {D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {m : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m) :
    ∃ c : (Fin n → ℕ) → E → ℝ, (∀ α, ContDiffOn ℝ ∞ (c α) e.target) ∧
      ∀ x ∈ e.source, ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        D f x = ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α (e x) * iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x)
            (b ∘ multiIndexWord α) := by
  -- At every point `y` of the chart target, a cutoff `θ y` equal to `1` near `y`, and the
  -- coordinate coefficients `C y` of the compression of `D` by `θ y`.
  have hθ (y : E) (hy : y ∈ e.target) :
      ∃ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ), (θ : E → ℝ) =ᶠ[𝓝 y] 1 :=
    (TestFunction.exists_eventually_eq_one_nhds (Ω := ⟨e.target, e.open_target⟩) hy).imp
      fun _ h ↦ h
  choose! θ hθ using hθ
  set C : E → (Fin n → ℕ) → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := fun y ↦
    coordinateCoeff b.smoothCoord (e.chartCompression he (θ y) (θ y) D)
  -- Near each `y`, the coefficients `C z` at `z` are those of the compression by `θ y`.
  have hloc (f g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (hfg : (f : M → ℝ) =ᶠ[𝓝 x] g) :
      D f x = D g x :=
    differentialOperators_apply_eq_of_eventuallyEq hD hfg
  have hCz (y : E) (hy : y ∈ e.target) (α : Fin n → ℕ) :
      ∀ᶠ z in 𝓝 y, C z α z = C y α z := by
    filter_upwards [e.open_target.mem_nhds hy, (hθ y hy).eventually_nhds] with z hz hθyz
    exact coordinateCoeff_apply_eq_of_forall_apply_eq _
      (e.eventually_chartCompression_apply_eq he hloc hz (hθ z hz) hθyz).self_of_nhds α
  refine ⟨fun α y ↦ C y α y, fun α y hy ↦ ?_, fun x hx f ↦ ?_⟩
  · -- The coefficient agrees near `y` with the smooth function `C y α`.
    exact (contMDiff_iff_contDiff.1 (C y α).contMDiff).contDiffAt.congr_of_eventuallyEq
      (hCz y hy α) |>.contDiffWithinAt
  · set y := e x
    have hy : y ∈ e.target := e.map_source hx
    rw [e.apply_eq_chartCompression_cutoffPushforward he hloc hx (hθ y hy),
      b.eq_coordinateOperator_coordinateCoeff (e.chartCompression_mem_differentialOperators he
        (θ y) (θ y) hD), coordinateOperator_apply]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      Pi.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    -- `∂^α` of the pushforward of `f` at `y` is an iterated derivative, and the pushforward is the
    -- chart expression of `f` near `y`.
    rw [multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord,
      ((e.cutoffPushforward_eventuallyEq he (hθ y hy) f).iteratedFDeriv ℝ _).eq_of_nhds,
      mul_comm]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Uniqueness of coordinate expressions.** If two families of numbers `a_α` and `a'_α` give the
same value `∑_{|α| ≤ m} a_α ∂^α (f ∘ e⁻¹)(e x)` for every smooth function `f` on `M`, at a point `x`
of the chart source, then `a_α = a'_α` for `|α| ≤ m`. In particular the coefficients of the
coordinate expression of a differential operator in a chart are unique on the chart target. -/
theorem eq_of_forall_sum_mul_iteratedFDeriv_comp_symm_eq {x : M} (hx : x ∈ e.source) {m : ℕ}
    {a a' : (Fin n → ℕ) → ℝ}
    (h : ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          a α * iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x) (b ∘ multiIndexWord α) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          a' α * iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x) (b ∘ multiIndexWord α))
    {β : Fin n → ℕ} (hβ : ∑ i, β i ≤ m) :
    a β = a' β := by
  set y := e x
  have hy : y ∈ e.target := e.map_source hx
  obtain ⟨θ, hθ⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hy
  -- The monomial `∏ⱼ tⱼ ^ βⱼ` in the coordinates `tⱼ = uⱼ - uⱼ(y)` centred at `y`.
  let t (j : Fin n) : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ :=
    b.smoothCoord j - algebraMap ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ (b.smoothCoord j y)
  have hdt (i j : Fin n) : lineDerivation ℝ (b i) (t j) = if j = i then 1 else 0 := by
    simp [t, b.lineDerivation_smoothCoord]
  have ht (j : Fin n) : t j y = 0 := by simp [t]
  -- Its chart pullback, cut off near `x`, has `∂^α` equal to `β!` at `y` for `α = β` and to
  -- `0` otherwise, since it is the monomial itself near `y`.
  have hmono (c : (Fin n → ℕ) → ℝ) :
      ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α * iteratedFDeriv ℝ (∑ i, α i)
            ((e.cutoffPullback he θ (∏ j, t j ^ β j) : M → ℝ) ∘ e.symm) y
            (b ∘ multiIndexWord α) =
        c β * ((∏ j, (β j)! : ℕ) : ℝ) := by
    have hloc : (e.cutoffPullback he θ (∏ j, t j ^ β j) : M → ℝ) ∘ e.symm =ᶠ[𝓝 y]
        ((∏ j, t j ^ β j : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : E → ℝ) := by
      filter_upwards [e.open_target.mem_nhds hy, hθ] with z hz hθz
      rw [Function.comp_apply, cutoffPullback_apply_of_mem he _ _ (e.map_target hz),
        e.right_inv hz, hθz, one_mul]
    simp only [(hloc.iteratedFDeriv ℝ _).eq_of_nhds,
      ← multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord]
    exact sum_mul_multiIndexDeriv_prod_pow_apply _ hdt ht c hβ
  have hβ' := h (e.cutoffPullback he θ (∏ j, t j ^ β j))
  rw [hmono, hmono] at hβ'
  exact mul_right_cancel₀ (by positivity) hβ'

/-! ### The principal symbol in a chart -/

/-- **The principal symbol in local coordinates.** Let `D` be a differential operator of order at
most `m` on `C^∞(M)`, and let `x` be a point of the source of a chart `e` at which `D` is the
coordinate expression

`(D f)(x) = ∑_{|α| ≤ m} c_α ∂^α (f ∘ e⁻¹)(e x)`

with numbers `c_α`, as the values at `e x` of the coefficients of
`OpenPartialHomeomorph.exists_contDiffOn_forall_apply_eq_sum` are. Then the principal symbol of
`D` at `x`, defined by iterated commutators, is the polynomial in the top-order coefficients
`η ∘ de_x ↦ ∑_{|α| = m} c_α η^α`, `η^α = ∏ᵢ η(bᵢ) ^ αᵢ`, where `η` is a covector on the model
space read through the differential of the chart. -/
theorem smoothPrincipalSymbol_comp_mfderiv_eq_sum {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m)
    {x : M} (hx : x ∈ e.source) {c : (Fin n → ℕ) → ℝ}
    (hc : ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) f x =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α * iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x) (b ∘ multiIndexWord α))
    (η : TangentSpace 𝓘(ℝ, E) (e x) →L[ℝ] ℝ) :
    smoothPrincipalSymbol 𝓘(ℝ, E) BoundarylessManifold.isInteriorPoint D
        (η.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x)) =
      ∑ α ∈ piAntidiag univ m, c α * ∏ i, η (b i) ^ α i := by
  have hy : e x ∈ e.target := e.map_source hx
  obtain ⟨θ, hθ⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hy
  -- The compression of `D` by `θ` is, at `e x`, the coordinate expression with the numbers `c_α`:
  -- near `e x` the chart expression of the pullback of `g` by `θ` is `g`.
  have hC (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
      (e.chartCompressionDifferentialOperators he θ θ m D :
          C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯) g (e x) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α * multiIndexDeriv (fun i ↦ lineDerivation ℝ (b i))
            (fun i j ↦ commute_lineDerivation (b i) (b j)) α g (e x) := by
    have hloc : (e.cutoffPullback he θ g : M → ℝ) ∘ e.symm =ᶠ[𝓝 (e x)] g := by
      filter_upwards [e.open_target.mem_nhds hy, hθ] with z hz hθz
      rw [Function.comp_apply, cutoffPullback_apply_of_mem he _ _ (e.map_target hz),
        e.right_inv hz, hθz, one_mul]
    rw [chartCompressionDifferentialOperators_apply, hθ.self_of_nhds, one_mul, e.left_inv hx, hc]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord,
      (hloc.iteratedFDeriv ℝ _).eq_of_nhds]
  -- So is its principal symbol, which is that of `D` read through the chart.
  have h := e.smoothPrincipalSymbol_chartCompressionDifferentialOperators he θ θ D hy η
  rw [b.smoothPrincipalSymbol_eq_sum_of_forall_apply_eq_sum _ hC, hθ.self_of_nhds, one_mul,
    one_mul, e.left_inv hx] at h
  exact h.symm

/-- **The principal symbol in local coordinates**, at every covector. Let `D` be a differential
operator of order at most `m` on `C^∞(M)`, and let `x` be a point of the source of a chart `e` at
which `D` is the coordinate expression `(D f)(x) = ∑_{|α| ≤ m} c_α ∂^α (f ∘ e⁻¹)(e x)` with numbers
`c_α`. Then the principal symbol of `D` at a covector `ξ` at `x` is
`∑_{|α| = m} c_α ∏ᵢ ξ(∂ᵢ) ^ αᵢ`, where `∂ᵢ = d(e⁻¹)(bᵢ)` are the coordinate tangent vectors of the
chart at `x`: the covector `ξ` is read in the chart as `ξ ∘ d(e⁻¹)`. -/
theorem smoothPrincipalSymbol_eq_sum_mfderiv_symm {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m)
    {x : M} (hx : x ∈ e.source) {c : (Fin n → ℕ) → ℝ}
    (hc : ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) f x =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α * iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x) (b ∘ multiIndexWord α))
    (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    smoothPrincipalSymbol 𝓘(ℝ, E) BoundarylessManifold.isInteriorPoint D ξ =
      ∑ α ∈ piAntidiag univ m,
        c α * ∏ i, (ξ ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)) (b i) ^ α i := by
  -- `ξ` is the covector `ξ ∘ d(e⁻¹)` on the model space read through the differential of `e`.
  have hξ : (ξ ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x) = ξ := by
    ext w
    exact congr_arg ξ congr($((mdifferentiable_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (by simp) he)).symm_comp_deriv hx) w)
  have h := e.smoothPrincipalSymbol_comp_mfderiv_eq_sum he b D hx hc
    (ξ ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x))
  rwa [hξ] at h

end OpenPartialHomeomorph

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {m : ℕ}

/-- **Differential operators in local coordinates.** A linear endomorphism `D` of `C^∞(M)` is a
differential operator of order at most `m`, in the sense of iterated commutators with
multiplication operators, if and only if in every chart `e` of the maximal atlas it is a
coordinate expression

`(D f)(x) = ∑_{|α| ≤ m} c_α(e x) ∂^α (f ∘ e⁻¹)(e x)`,  `x ∈ e.source`,

with coefficients `c_α` smooth on the chart target, where `∂^α` is the iterated derivative along
the basis vectors `bᵢ`, each taken `αᵢ` times. No continuity of `D` is assumed. -/
theorem mem_differentialOperators_iff_forall_exists_contDiffOn_apply_eq_sum {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) :
    D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m ↔
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∃ c : (Fin n → ℕ) → E → ℝ,
        (∀ α, ContDiffOn ℝ ∞ (c α) e.target) ∧ ∀ x ∈ e.source, ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
          D f x = ∑ k ∈ Finset.range (m + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
            c α (e x) * iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x)
              (b ∘ multiIndexWord α) := by
  refine ⟨fun hD e he ↦ e.exists_contDiffOn_forall_apply_eq_sum he b hD, fun h ↦ ?_⟩
  refine mem_differentialOperators_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero fun x ↦ ?_
  obtain ⟨c, -, hc⟩ := h (chartAt E x) (IsManifold.chart_mem_maximalAtlas x)
  refine ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, fun f hf ↦ ?_⟩
  rw [hc x (mem_chart_source E x) f]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun α hα ↦ ?_
  have hαm : ∑ i, α i ≤ m := (Finset.mem_piAntidiag.1 hα).1 ▸ Nat.lt_succ_iff.1
    (Finset.mem_range.1 hk)
  simp [hf _ hαm]

end Module.Basis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Evaluation
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.W1p

/-!
# Transversality of evaluation along Floer maps into a manifold

Let `U ⊆ ℝ × ℝ` be a connected open set with a conformal weight `ρ`, such as the pair of pants
`ℂ ∖ {0, 1}` with its cylindrical weight, let `u` be a map from `U` to a manifold `M` with a
nondegenerate two-form `ω`, and let `Φ` be a frame along `u` modelled on a finite-dimensional
complex inner product space `F`. Write `D_u : W^{1,p}_0(U, F) → Lᵖ(U, ρ ds dt; F)` for the operator
on orthonormal jets with coefficient field `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`.
When `Φ` is invertible, differentiable and carries `i` to `J` along `u`, this is the linearized
Floer operator along `u` read in the frame
(`TauCeti.SmoothTwoForm.apply_floerFrameConformalJetCoeff_jet`); the theorems here do not need
this. For `p > 2` the elements of `W^{1,p}_0(U, F)` are continuous, and the value `ξ (z)` in the
frame is the tangent vector `Φ z (ξ z)` of `M` at `u z`: it is the variation of the point `u z`.
Counting Floer maps through given cycles, or attached at interior points to other curves, requires
`D_u` to be onto together with these values at finitely many points `z i ∈ U`. This file proves
that the Hamiltonian variations
`TauCeti.SmoothTwoForm.conformalFrameHamiltonianVariationsOn ω U ρ p Φ W` achieve this.

* **Evaluation, dense range.** For `2 < p < ∞`, the range of `ξ ↦ (D_u ξ, (ξ (z i))ᵢ)` and the
  variations `(y, 0)` span a dense subspace of the pairs `(g, a)` such that the tuple `a` agrees at
  coinciding points. No Fredholm property is needed
  (`topologicalClosure_range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_eq`).
* **Evaluation, range of finite codimension.** If the range of `D_u` has finite codimension, they
  span all of these pairs
  (`range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq`), and finitely
  many variations suffice
  (`exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq`). In terms of
  tangent vectors, if the frame is also invertible at the points `z i`, then `D_u ξ + ∑ cᵢ yᵢ` and
  the vectors `Φ (z i) (ξ (z i)) ∈ T_{u (z i)} M` can be prescribed at the same time
  (`exists_hamiltonianVariations_forall_exists_continuousValue_eq`).

These are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. They are the counterparts in a
manifold of the statements of
`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Evaluation` for symplectic vector
spaces. No hypothesis is placed on `u` beyond the continuity and invertibility
of the frame over the open set on which the variations are supported; in particular `u` may be
constant there. The data enter only through the essential boundedness of the coefficient field.

**Proof.** A covector field `η` representing a functional on the cokernel which vanishes on `D_u ξ`
only for the `ξ` vanishing at the points `z i` solves the adjoint equation on `U ∖ {z i}`. The
variations force `η = 0` on a nonempty open set, and unique continuation gives `η = 0` on the
connected set `U ∖ {z i}`
(`sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). The general statements for operators together with
evaluation, `TauCeti.ConformalSobolev.topologicalClosure_range_prod_pointEval_sup_prod_bot_eq` and
`TauCeti.ConformalSobolev.range_prod_pointEval_sup_prod_bot_eq`, then give the results.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.4 (transversality of evaluation maps) and Section 8.1
  (perturbed pseudoholomorphic curves).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

noncomputable section

open Function MeasureTheory Set TauCeti.ConformalSobolev
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-! ### Evaluation at finitely many points -/

namespace IsNondegenerate

attribute [local instance] InnerProductSpace.complexToReal

variable [FiniteDimensional ℝ E] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  (hM : MemLp (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ) ∞ (areaMeasure U ρ))
  {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
  (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) O)
  (hΦi : ∀ z ∈ O, (Φ z).IsInvertible) {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z))

include hω hM hO hOne hOU hΦ hΦi hW

variable {κ : Type*} [Finite κ] {z : κ → ℝ × ℝ} (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
  (hpt : p ≠ ∞) (hU : IsPreconnected U) (hz : ∀ i, z i ∈ U)

include hp hpt hU hz

/-- **The universal linearized Floer operator in a manifold, with evaluation, has dense range.** Let
`U` be a connected open set with a weight `ρ` of bounded geometry and let `2 < p < ∞`. Let `u` be a
map into a manifold with a nondegenerate two-form and `Φ` a frame along `u`, and let `D_u` be the
operator on orthonormal jets with the coefficient field
`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`, assumed essentially bounded; it is the
linearized Floer operator along `u` read in the frame when `Φ` is invertible, differentiable and
carries `i` to `J` along `u`. Let the frame be continuous and invertible over a nonempty open set
`O ⊆ U`, let `W` be a neighbourhood of the graph of `u` over `O`, and let `z i` be finitely many
points of `U`, possibly with repetitions. Then the pairs `(D_u ξ + d, (ξ (z i))ᵢ)`, with `d` in the
span of the Hamiltonian variations supported in `W`, are dense in the pairs `(g, a)` for which `a`
agrees at coinciding points, that is, `a.FactorsThrough z`. -/
theorem topologicalClosure_range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_eq :
    ((((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp
        (W1p F U ρ p).subtypeL).prod (pointEval p hρ z)).range ⊔
      (Submodule.span ℝ (ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W)).prod
        ⊥).topologicalClosure =
      (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  topologicalClosure_range_prod_pointEval_sup_prod_bot_eq hρ hp hpt hU hz
    fun _ hΩ hΩc hΩU hUΩ _ hSc hSf hS ↦
      hω.sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem hM hO hOne hOU hΦ
        hΦi hW (ENNReal.one_lt_two.trans hp) hpt hρ.isWeight hΩ hΩc hΩU hUΩ hSc hSf hS

variable (hD : ((jetOperator p (areaMeasure U ρ)
  (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp (W1p F U ρ p).subtypeL).range.CoFG)

include hD

/-- **The universal linearized Floer operator in a manifold, with evaluation, has the largest
possible range.** Under the hypotheses of
`topologicalClosure_range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_eq`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, let the range of
`D_u : W^{1,p}_0(U, F) → Lᵖ(U, ρ ds dt; F)` have finite codimension, as when `D_u` is Fredholm. Then
the pairs `(D_u ξ + d, (ξ (z i))ᵢ)`, with `d` in the span of the Hamiltonian variations supported in
`W`, are exactly the pairs `(g, a)` for which `a` agrees at coinciding points. For distinct points
these are all pairs. -/
theorem range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq :
    (((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp
        (W1p F U ρ p).subtypeL).prod (pointEval p hρ z)).range ⊔
      (Submodule.span ℝ (ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W)).prod ⊥ =
        (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  range_prod_pointEval_sup_prod_bot_eq hρ hp hpt hU hz hD
    fun _ hΩ hΩc hΩU hUΩ _ hSc hSf hS ↦
      hω.sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem hM hO hOne hOU hΦ
        hΦi hW (ENNReal.one_lt_two.trans hp) hpt hρ.isWeight hΩ hΩc hΩU hUΩ hSc hSf hS

/-- **Finitely many Hamiltonian variations suffice for the operator with evaluation in a manifold.**
Under the hypotheses of
`range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, there are finitely many Hamiltonian variations
`d₁, …, dₙ` supported in `W` such that the pairs `(D_u ξ + ∑ cᵢ dᵢ, (ξ (z i))ᵢ)` are exactly the
pairs `(g, a)` for which `a` agrees at coinciding points. -/
theorem exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq :
    ∃ (n : ℕ) (d : Fin n → Lp F p (areaMeasure U ρ)),
      (∀ i, d i ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W) ∧
      (((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp
          (W1p F U ρ p).subtypeL).prod (pointEval p hρ z)).range ⊔
        (Submodule.span ℝ (range d)).prod ⊥ =
          (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  exists_fin_range_prod_pointEval_sup_span_range_prod_bot_eq hρ hp hpt hz hD
    (hω.range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq hM hO hOne
      hOU hΦ hΦi hW hρ hp hpt hU hz hD)

/-- **The linearized equation and the values at marked points can be prescribed together.** Under
the hypotheses of
`range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, let the frame also be invertible at the points `z i`. Then
there are finitely many Hamiltonian variations `d₁, …, dₙ` supported in `W` such that for every
`g ∈ Lᵖ(U, ρ ds dt; F)` and every vector field `v` along `u` there are `ξ ∈ W^{1,p}_0(U, F)` and
weights `c` with `D_u ξ + ∑ cᵢ dᵢ = g` and `Φ (z i) (ξ (z i)) = v (z i)` in `T_{u (z i)} M` for all
`i`. With `g = 0`, this says that evaluation at distinct points maps the solutions `(ξ, c)` of the
universal linearized equation onto `∏ᵢ T_{u (z i)} M`. -/
theorem exists_hamiltonianVariations_forall_exists_continuousValue_eq
    (hΦz : ∀ i, (Φ (z i)).IsInvertible) :
    ∃ (n : ℕ) (d : Fin n → Lp F p (areaMeasure U ρ)),
      (∀ i, d i ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W) ∧
      ∀ (g : Lp F p (areaMeasure U ρ)) (v : ∀ w, TangentSpace I (u w)),
        ∃ (ξ : W1p F U ρ p) (c : Fin n → ℝ),
          jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ) ξ +
            ∑ i, c i • d i = g ∧
          ∀ i, Φ (z i) (continuousValue p hρ ξ (z i)) = v (z i) := by
  obtain ⟨n, d, hd, hspan⟩ :=
    hω.exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq hM hO hOne hOU
      hΦ hΦi hW hρ hp hpt hU hz hD
  refine ⟨n, d, hd, fun g v ↦ ?_⟩
  have hmem : (g, fun i ↦ (Φ (z i)).inverse (v (z i))) ∈
      (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
    ⟨Submodule.mem_top, fun w ↦ (Φ w).inverse (v w), rfl⟩
  rw [← hspan] at hmem
  obtain ⟨_, ⟨ξ, rfl⟩, ⟨y, b⟩, ⟨hy, hb⟩, hsum⟩ := Submodule.mem_sup.1 hmem
  obtain rfl := (Submodule.mem_bot ℝ).1 hb
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  refine ⟨ξ, c, congrArg Prod.fst hsum, fun i ↦ ?_⟩
  have hi : continuousValue p hρ ξ (z i) = (Φ (z i)).inverse (v (z i)) := by
    simpa using congrFun (congrArg Prod.snd hsum) i
  rw [hi, (hΦz i).self_apply_inverse]

end IsNondegenerate

end TauCeti.SmoothTwoForm

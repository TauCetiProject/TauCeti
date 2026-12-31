/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.BalancedProduct.ConnectionTwistedProd
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect
import TauCeti.Geometry.Manifold.GroupAction.BalancedProduct.Action
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
import TauCeti.Geometry.Manifold.Morse.Bott.BalancedProduct
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect.Rational
import TauCeti.Topology.Algebra.ProperAction.Hausdorff

/-!
# Moment map components are perfect on balanced products

Let a torus `T` act on a compact manifold `M` with nondegenerate invariant two-form `σ` and moment
map `μ`, and let `ξ` generate a dense one-parameter subgroup of `T`. The component `μ^ξ` is a
Morse–Bott function whose critical set is the fixed locus `M^T`, and it is perfect over fields of
characteristic zero (`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_sum_of_charZero`). This file
proves the corresponding statement for the balanced products `Y = N ×_T M` with compact free
`T`-manifolds `N` whose orbit manifold `B = N / T` is connected and carries a nondegenerate
two-form: for the critical submanifolds `P a` of `μ^ξ`, of index `λ_a`, and every field `F` of
characteristic zero,

`b_k(N ×_T M; F) = ∑ₐ b_{k - λ_a}(B × P a; F)`

in every degree `k`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.bettiNumber_balancedProduct_eq_sum`).

For `N = (S^{2n+1})^r` and `T` of rank `r`, the orbit manifold is `(ℂPⁿ)^r`, and the spaces
`N ×_T M` are the finite-dimensional approximations of the Borel construction `M_T`. The
approximation `N ×_T P a` of the Borel construction of `P a` is `B × P a`. So the formula says that
`μ^ξ` is equivariantly perfect at every such stage. The passage to the limit `n → ∞` is
not made here.

The function `[n, x] ↦ μ^ξ(x)` on `Y` is itself a component of a moment map: the action of `T` on
`Y` through the second factor (`Manifold.IsSubmersion.exists_mulAction_snd`) preserves the
nondegenerate two-form descended from a connection-twisted product on `N × M`
(`TauCeti.SmoothTwoForm.connectionTwistedProd`), and `[n, x] ↦ μ x` is a moment map
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_isNondegenerate_hamiltonianTorusData`). The
perfection theorem on `Y` therefore applies, and its critical submanifolds are the products
`B × P a` (`TauCeti.IsMorseBottFamily.exists_balancedProduct`). Closedness of `σ` is not used, and
the form on `Y` need not be closed.

## Main results

Both are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `exists_isNondegenerate_hamiltonianTorusData`: the balanced product of Hamiltonian torus data with
  a free action over a base with a nondegenerate two-form carries Hamiltonian torus data for a
  nondegenerate two-form, with moment map `[n, x] ↦ μ x`.
* `bettiNumber_balancedProduct_eq_sum`: generic components of the moment map are perfect on the
  balanced product, over every field of characteristic zero.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, § 5.
* S. Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proceedings of the National Academy of Sciences 74 (1977),
  5253–5254.
-/

public section

universe u

open Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

section Form

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [SigmaCompactSpace N] [MulAction G N] [ContMDiffSMul I IN ∞ G N] [IsCancelSMul G N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {τ : SmoothTwoForm IB B} {ρ : N → B}
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold K ∞ Y] {π : N × M → Y}

/-- **Hamiltonian torus data on a balanced product.** Let the compact commutative group `G` act on
`(M, σ)` with `σ` nondegenerate and moment map `μ`, and freely on `N` with orbit projection
`ρ : N → B`, and let `B` carry a nondegenerate two-form. Let `π : N × M → Y` be the orbit projection
of the diagonal action, and let `G` act on `Y` by `g • π (n, x) = π (n, g • x)`. Then `Y` carries a
nondegenerate two-form for which this action has the moment map `π (n, x) ↦ μ x`. The form need not
be closed. -/
theorem exists_isNondegenerate_hamiltonianTorusData [MulAction G Y] [ContMDiffSMul I K ∞ G Y]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (hρ : IsSubmersion IN IB ∞ ρ) (hρs : Surjective ρ)
    (hρfib : ∀ n n', ρ n = ρ n' ↔ ∃ g : G, g • n = n')
    (hπ : IsSubmersion (IN.prod J) K ∞ π) (hπs : Surjective π)
    (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q)
    (hπsmul : ∀ (g : G) n x, g • π (n, x) = π (n, g • x))
    {μY : Y → Module.Dual ℝ (GroupLieAlgebra I G)} (hμY : ∀ n x, μY (π (n, x)) = μ x) :
    ∃ η : SmoothTwoForm K Y, η.IsNondegenerate ∧ η.HamiltonianTorusData μY := by
  have : ContinuousSMul G N := ContMDiffSMul.continuousSMul (I := I) (I' := IN) ∞
  have : ProperSMul G N := properSMul_of_compactSpace G N
  obtain ⟨A, hAG, hA⟩ :=
    exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg (I := I) (G := G)
      (I' := IN) (M := N) fun n ↦
        Lie.isotropy_eq_bot_of_stabilizer_eq_bot (IsCancelSMul.stabilizer_eq_bot n)
  have hker (n : N) : LinearMap.ker ((SmoothForm.mpullback ρ hρ.contMDiff τ).bilinFormAt n) =
      (InfinitesimalAction.fundamental I G IN N).orbitTangent n :=
    ((isNondegenerate_iff_forall_ker_bilinFormAt_mpullback hρ.contMDiff hρs
      (hρ.surjective_mfderiv (by simp))).1 hτ n).trans
      (ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion I hρ hρfib n)
  obtain ⟨η, ⟨hη, hηn⟩, -⟩ := h.existsUnique_mpullback_eq_connectionTwistedProd hσ hπ hπs hπfib
    hker hA (fun g ↦ (SmoothForm.mpullback_mpullback_of_comp_eq
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) hρ.contMDiff contMDiff_id hρ.contMDiff
      (funext fun n ↦ ((hρfib n (g • n)).2 ⟨g, rfl⟩).symm) τ).trans
        (LinearMap.congr_fun SmoothForm.mpullback_id _))
    -- The adjoint action of the commutative group `G` on `GroupLieAlgebra I G` is the identity. The
    -- coefficients of `A` lie in `E`, which is `GroupLieAlgebra I G` by definition; `mapCoeff`
    -- expects a map of `E`, so the identity is transported along `congrArg` instead of `rw`.
    (fun g ↦ (hAG g).trans ((congrArg (fun L : E →L[ℝ] E ↦ SmoothForm.mapCoeff L A)
      (Lie.adjointContinuousLinearMap_eq_id (I := I) g)).trans
        (LinearMap.congr_fun SmoothForm.mapCoeff_id A)))
  exact ⟨η, hηn, h.of_mpullback_eq_connectionTwistedProd hπ hπs hπsmul hη hμY⟩

end Form

section Perfect

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [CompactSpace N] [MulAction G N] [ContMDiffSMul I IN ∞ G N] [IsCancelSMul G N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless] {B : Type u}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [ConnectedSpace B]
  {τ : SmoothTwoForm IB B} {ρ : N → B}
  {EY : Type u} {HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY} [K.Boundaryless] {Y : Type u}
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold K ∞ Y] {π : N × M → Y}
  {ι : Type*} [Fintype ι] {E₀ H₀ : ι → Type*} [∀ a, NormedAddCommGroup (E₀ a)]
  [∀ a, NormedSpace ℝ (E₀ a)] [∀ a, TopologicalSpace (H₀ a)]
  {J₀ : ∀ a, ModelWithCorners ℝ (E₀ a) (H₀ a)} [∀ a, (J₀ a).Boundaryless] {P : ι → Type u}
  [∀ a, TopologicalSpace (P a)] [∀ a, ChartedSpace (H₀ a) (P a)] [∀ a, IsManifold (J₀ a) ∞ (P a)]
  {i : ∀ a, SmoothEmbedding (J₀ a) J ∞ (P a) M} {ξ : GroupLieAlgebra I G}

/-- **Generic moment map components are perfect on balanced products.** Let the torus `G` act on the
compact manifold `(M, σ)` with `σ` nondegenerate and moment map `μ`, and freely on the compact
manifold `N`, with connected orbit manifold `ρ : N → B` carrying a nondegenerate two-form. Let
`π : N × M → Y` be the orbit projection of the diagonal action. Let `ξ` generate a dense
one-parameter subgroup of `G`, let `i a : P a → M` be a Morse–Bott family of `μ^ξ`, the piece `P a`
having index `λ_a`, and let `F` be a field of characteristic zero. Then
`b_k(Y; F) = ∑ b_{k - λ_a}(B × P a; F)`, the sum running over the pieces of index at most `k`.

Density of the one-parameter subgroup makes `G` connected, so that it is a torus, and makes the
pieces consist of fixed points of `G`. -/
theorem bettiNumber_balancedProduct_eq_sum [T2Space G] [IsTopologicalGroup G]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤) (hi : IsMorseBottFamily i fun x ↦ μ x ξ)
    (hτ : τ.IsNondegenerate) (hρ : IsSubmersion IN IB ∞ ρ) (hρs : Surjective ρ)
    (hρfib : ∀ n n', ρ n = ρ n' ↔ ∃ g : G, g • n = n')
    (hπ : IsSubmersion (IN.prod J) K ∞ π) (hπs : Surjective π)
    (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q)
    (F : Type u) [Field F] [CharZero F] (k : ℕ) :
    bettiNumber F Y k =
      ∑ a with hi.index a ≤ k, bettiNumber F (B × P a) (k - hi.index a) := by
  have : ContinuousSMul G N := ContMDiffSMul.continuousSMul (I := I) (I' := IN) ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have : ProperSMul G N := properSMul_of_compactSpace G N
  have : CompactSpace Y := hπs.compactSpace hπ.contMDiff.continuous
  -- `Y` is the orbit space of the proper diagonal action on `N × M`.
  have : T2Space Y := IsOpenQuotientMap.t2Space_of_properSMul (G := G)
    ⟨hπs, hπ.contMDiff.continuous, hπ.isOpenMap⟩ hπfib
  have := hi.finiteDimensional_pieceModel
  -- The pieces consist of fixed points, since `ξ` generates `G`.
  have hfix (a : ι) (g : G) (s : P a) : g • i a s = i a s := by
    have hs := hi.range_subset_criticalPoints a ⟨s, rfl⟩
    rw [h.toIsMomentMap.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ] at hs
    exact hs g
  obtain ⟨_, hsmul, _⟩ := hπ.exists_mulAction_snd (IL := I) (L := G) hπs hπfib le_rfl
  -- The moment map of `M` descends to `Y`, being invariant.
  let μY : Y → Module.Dual ℝ (GroupLieAlgebra I G) := fun y ↦ μ (surjInv hπs y).2
  have hμY (n : N) (x : M) : μY (π (n, x)) = μ x := by
    obtain ⟨g, hg⟩ := (hπfib _ _).1 (surjInv_eq hπs (π (n, x)))
    exact (h.apply_smul_eq g _).symm.trans (congrArg μ (congrArg Prod.snd hg))
  obtain ⟨η, hη, hημ⟩ := h.exists_isNondegenerate_hamiltonianTorusData hσ hτ hρ hρs hρfib hπ hπs
    hπfib hsmul hμY
  obtain ⟨j, hj, -, hindex⟩ := hi.exists_balancedProduct (I := I) hfix hρ hρs hρfib hπ hπs hπfib
    (F' := fun y ↦ μY y ξ) fun n x ↦ congrArg (· ξ) (hμY n x)
  simpa only [hindex] using hημ.toIsMomentMap.bettiNumber_eq_sum_of_charZero hη
    (fun g y u v ↦ by rw [← SmoothForm.eval₂_mpullback _
      (ContMDiffSMul.contMDiff_const_smul (I := I) g), hημ.mpullback_smul]) hj F k

end Perfect

end SmoothTwoForm.HamiltonianTorusData

end TauCeti

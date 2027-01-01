/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.ReductiveCartanDatum
import TauCeti.Geometry.Lie.RealReductive.Isotropy

/-!
# The Killing metric on `G ⧸ K`

Let `θ` be a Cartan involution of a real Lie group `G` (`TauCeti.Lie.CartanInvolution`) whose Lie
algebra is semisimple, `K = G^θ` its fixed subgroup and `𝔭 = ker (dθ + 1)`. The Killing form `B` is
positive definite on `𝔭` and invariant under `Ad`, so it determines a `G`-invariant Riemannian
metric on `G ⧸ K` (`TauCeti.Lie.CartanInvolution.killingMetric`). This file defines it and proves
that it is Einstein, with `Ric = -1/2` times the metric.

It is the metric of the reductive Cartan datum `TauCeti.Lie.ReductiveCartanDatum.ofKillingForm`,
whose form is `B` (`TauCeti.Lie.ReductiveCartanDatum.form_ofKillingForm`). The lemmas on
`TauCeti.Lie.ReductiveCartanDatum.invariantMetric`, applied to this datum, therefore give its other
properties, and they are not restated here:

* It is the only invariant metric which is `B` on `𝔭`
  (`TauCeti.Lie.ReductiveCartanDatum.eq_invariantMetric`).
* `G ⧸ K` is a Riemannian symmetric space
  (`TauCeti.Lie.ReductiveCartanDatum.isRiemannianSymmetricSpace_invariantMetric`), with symmetry
  `[g] ↦ [θ g]` at the base point
  (`TauCeti.Lie.ReductiveCartanDatum.geodesicSymmetry_invariantMetric_mk_one`).
* The plane spanned by orthonormal `X, Y ∈ 𝔭` has sectional curvature `B(⁅X, Y⁆, ⁅X, Y⁆)`
  (`TauCeti.Lie.ReductiveCartanDatum.sectionalCurvature_invariantMetric_of_orthonormal`), which
  vanishes exactly when `X` and `Y` commute
  (`TauCeti.Lie.ReductiveCartanDatum.sectionalCurvature_invariantMetric_eq_zero_iff`). All sectional
  curvatures of `G ⧸ K` are nonpositive
  (`TauCeti.Lie.ReductiveCartanDatum.sectionalCurvature_invariantMetric_nonpos`).
* The distance between the cosets of `g` and `g'` is `B(Y, Y)^(1/2)` if `g⁻¹ * g' = exp Y * k` with
  `Y ∈ 𝔭` and `k ∈ K` (`TauCeti.Lie.ReductiveCartanDatum.riemannianEDist_invariantMetric_mk_mk`).

Since `G ⧸ K` is contractible (`TauCeti.Lie.CartanInvolution.instContractibleSpaceQuotient`) and the
metric is complete (`TauCeti.Lie.ReductiveCartanDatum.completeSpace_invariantMetric`), `G ⧸ K` is a
Hadamard manifold.

## Main definitions

* `TauCeti.Lie.CartanInvolution.killingMetric`: the `G`-invariant metric on `G ⧸ K` which is `B|𝔭`
  at the base point.

## Main results

* `TauCeti.Lie.CartanInvolution.killingMetric_inner_tangentEquiv`: the metric is `B` on
  `𝔭 = T_o(G ⧸ K)`.
* `TauCeti.Lie.CartanInvolution.ricciTensor_killingMetric`: the Einstein equation.
* `TauCeti.Lie.CartanInvolution.exists_pos_inner_eq_mul_killingMetric_inner`: if the Lie algebra
  of `G` is simple, every `G`-invariant Riemannian metric on `G ⧸ K` is a positive multiple of the
  Killing metric.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §6.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter IV, §§3–4,
  Chapter V, §3 and Chapter VIII, §5.
* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.CartanInvolution

attribute [local instance high] IsContMDiffRiemannianBundle.tangentOneOfInfty
  IsContMDiffRiemannianBundle.tangentTwoOfInfty

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)]
  (D : CartanInvolution I G)

/-- The model with corners of `G ⧸ K`. -/
local notation "𝓘K[" I ", " D "]" =>
  𝓘(ℝ, Subgroup.QuotientModelSpace I (CartanInvolution.fixedSubgroup D))

/-- **The Killing metric on `G ⧸ K`**: the `G`-invariant Riemannian metric which is the Killing form
on `𝔭 = T_o(G ⧸ K)`, for a Cartan involution of a Lie group with semisimple Lie algebra. It is an
abbreviation, so the results for `TauCeti.Lie.ReductiveCartanDatum.invariantMetric` apply to it. -/
abbrev killingMetric :
    ContMDiffRiemannianMetric 𝓘K[I, D] ∞ (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
  (ReductiveCartanDatum.ofKillingForm D).invariantMetric

-- `simp` does not find `ReductiveCartanDatum.invariantMetric_inner_tangentEquiv` here, because that
-- lemma is about `(ofKillingForm D).toCartanInvolution` and this one about `D`.
/-- At the base point the Killing metric is the Killing form on `𝔭`. -/
@[simp]
theorem killingMetric_inner_tangentEquiv (X Y : D.differential.cartanP) :
    D.killingMetric.inner ((1 : G) : G ⧸ D.fixedSubgroup) (D.isSymmetricPair.tangentEquiv X)
      (D.isSymmetricPair.tangentEquiv Y) = killingForm ℝ (LeftInvariantDerivation I G) X Y :=
  (ReductiveCartanDatum.ofKillingForm D).invariantMetric_inner_tangentEquiv X Y

/-- **The Killing metric is Einstein with constant `-1/2`**: its Ricci tensor is `-1/2` times the
metric. -/
theorem ricciTensor_killingMetric :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
        (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      Bundle.instIsContMDiffRiemannianBundle D.killingMetric
    haveI := D.isSymmetricPair.t2Space_quotient
    ∀ (x : G ⧸ D.fixedSubgroup) (u v : TangentSpace 𝓘K[I, D] x),
      (leviCivitaConnection 𝓘K[I, D] (G ⧸ D.fixedSubgroup)).ricciTensor x u v =
        -(inner ℝ u v / 2) := by
  let _ : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    ⟨D.killingMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.killingMetric
  have := D.isSymmetricPair.t2Space_quotient
  intro x u v
  -- By definition, `D.killingMetric` gives the inner products of the Riemannian bundle.
  have h := D.isSymmetricPair.mul_ricciTensor_eq_neg_inner_div_two (c := 1)
    (ReductiveCartanDatum.ofKillingForm D).invariantMetric_inner_mfderiv_smul
    (fun X Y ↦ (D.killingMetric_inner_tangentEquiv X Y).trans (one_mul _).symm) x u v
  rwa [one_mul] at h

end TauCeti.Lie.CartanInvolution

/-! ### Simple Lie algebras -/

namespace TauCeti.Lie.CartanInvolution

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [LieAlgebra.IsSimple ℝ (LeftInvariantDerivation I G)] (D : CartanInvolution I G)

/-- The model with corners of `G ⧸ K`. -/
local notation "𝓘K[" I ", " D "]" =>
  𝓘(ℝ, Subgroup.QuotientModelSpace I (CartanInvolution.fixedSubgroup D))

/-- **The invariant metrics of an irreducible symmetric space are the multiples of the Killing
metric.** If the Lie algebra of `G` is simple, every `G`-invariant Riemannian metric on `G ⧸ K`
is a positive constant multiple of the Killing metric. -/
theorem exists_pos_inner_eq_mul_killingMetric_inner
    (m : RiemannianMetric (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x))
    (hm : ∀ (g : G) (x : G ⧸ D.fixedSubgroup) (v w : TangentSpace 𝓘K[I, D] x),
      m.inner (g • x) (mfderiv 𝓘K[I, D] 𝓘K[I, D] (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x v)
        (mfderiv 𝓘K[I, D] 𝓘K[I, D] (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x w) =
        m.inner x v w) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : G ⧸ D.fixedSubgroup) (v w : TangentSpace 𝓘K[I, D] x),
      m.inner x v w = c * D.killingMetric.inner x v w := by
  set 𝔭 := D.differential.cartanP
  set B := killingForm ℝ (LeftInvariantDerivation I G)
  have hθ := D.isCartanInvolution_differential
  -- the value of `m` at the base point `o`, as a form on `𝔭 ≃ T_o(G ⧸ K)`
  let β : LinearMap.BilinForm ℝ 𝔭 := LinearMap.BilinForm.congr D.isSymmetricPair.tangentEquiv.symm
    (m.inner ((1 : G) : G ⧸ D.fixedSubgroup)).toBilinForm
  have hβ (X Y : 𝔭) : β X Y = m.inner ((1 : G) : G ⧸ D.fixedSubgroup)
      (D.isSymmetricPair.tangentEquiv X) (D.isSymmetricPair.tangentEquiv Y) := by
    rw [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm,
      ContinuousLinearMap.toBilinForm_apply]
  -- `β` is `Ad(K)`-invariant, hence a multiple of `B`
  obtain ⟨c, hc⟩ := D.exists_eq_smul_killingForm_restrict (β := β)
    ⟨fun X Y ↦ by rw [hβ, hβ, m.symm]⟩ fun k hk X Y ↦ by
      have hko : k • ((1 : G) : G ⧸ D.fixedSubgroup) = ((1 : G) : G ⧸ D.fixedSubgroup) := by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
        exact QuotientGroup.eq.2 (by simp [hk])
      have h := hm k _ (D.isSymmetricPair.tangentEquiv X) (D.isSymmetricPair.tangentEquiv Y)
      rw [D.isSymmetricPair.mfderiv_smul_tangentEquiv hk,
        D.isSymmetricPair.mfderiv_smul_tangentEquiv hk, hko] at h
      rw [hβ, hβ, h]
  -- the constant is positive, or can be taken to be `1` when `𝔭 = 0`
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ β = c • B.restrict 𝔭 := by
    by_cases hp : ∃ X : 𝔭, X ≠ 0
    · obtain ⟨X, hX⟩ := hp
      have hmX := m.pos _ _ (D.isSymmetricPair.tangentEquiv.map_ne_zero_iff.2 hX)
      have hBX := hθ.killingForm_restrict_pos le_rfl X hX
      have hcX := LinearMap.congr_fun₂ hc X X
      rw [hβ, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hcX
      exact ⟨c, pos_of_mul_pos_left (hcX ▸ hmX) hBX.le, hc⟩
    · push Not at hp
      exact ⟨1, one_pos, LinearMap.ext₂ fun X Y ↦ by simp [hp X]⟩
  refine ⟨c, hc0, fun x v w ↦ ?_⟩
  -- translate `x`, `v` and `w` to the base point
  let _ : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) := ⟨m⟩
  -- By definition, `m` gives the inner products of the Riemannian bundle, so `hm` applies.
  obtain ⟨g, rfl, -, hsurj⟩ :=
    D.isSymmetricPair.exists_isLocalRiemannianIsometry_smul_mk_one_eq x hm
  obtain ⟨X, rfl⟩ := hsurj v
  obtain ⟨Y, rfl⟩ := hsurj w
  rw [hm, (ReductiveCartanDatum.ofKillingForm D).invariantMetric_inner_mfderiv_smul,
    killingMetric_inner_tangentEquiv, ← hβ, hc]
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply, B]

end TauCeti.Lie.CartanInvolution

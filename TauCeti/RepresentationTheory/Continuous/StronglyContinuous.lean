/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Strong continuity of continuous representations

A continuous representation `π` of a topological monoid is *strongly continuous* when every orbit
`g ↦ π g v` is continuous. This is weaker than continuity of `g ↦ π g` into the continuous linear
endomorphisms, which carry the topology of uniform convergence on bounded sets (the operator norm
topology on a normed space): translation by `ℝ` on `L²(ℝ)` is strongly continuous but not
continuous. In finite dimensions the two notions agree by Mathlib's `continuous_clm_apply`,
which is how finite-dimensional pieces of a strongly continuous representation become genuine
continuous representations.

## Main results

* `ContRepresentation.continuous_subrepresentation_apply` and
  `ContRepresentation.continuous_quotient_apply`: restriction to an invariant submodule and descent
  to the quotient by it preserve strong continuity.
* `ContRepresentation.continuous_restrict_apply`: restriction along a continuous monoid homomorphism
  preserves strong continuity.
* `ContRepresentation.restrictInlIntertwiner` and `ContRepresentation.restrictInrIntertwiner`: in a
  representation of `G × Gf`, the operators of each factor are intertwining maps of the restriction
  to the other factor.
* `ContRepresentation.Equiv.continuous_apply`: strong continuity transfers along an equivalence of
  representations.
* `ContRepresentation.continuous_apply_of_continuous_apply_prod`: a jointly continuous action is
  strongly continuous.
* `ContRepresentation.continuousAt_apply_prod_zero_of_withSeminorms`: if the operators are
  equicontinuous near `g₀` for the seminorms of the space, the action is continuous at `(g₀, 0)`.
* `ContRepresentation.continuous_apply_prod_of_continuousAt`: a representation of a group acts
  jointly continuously if the action is continuous at `(1, 0)` and the orbit maps are continuous
  at `1`.
* `ContRepresentation.continuous_apply_prod_trivial` and `ContRepresentation.continuous_trivial`:
  the trivial representation acts jointly continuously, and is continuous into the operators.
* `ContRepresentation.continuous_apply_prod_of_continuous`: a representation that is continuous in
  the operator norm acts jointly continuously.
* `ContRepresentation.exists_norm_le_of_isCompact_of_continuous_apply_prod`: the operators of a
  representation with jointly continuous action are uniformly bounded on compact sets.
* `ContRepresentation.exists_norm_le_of_isCompact`: the operators of a strongly continuous
  representation on a Banach space are uniformly bounded on compact sets.
* `ContRepresentation.exists_norm_apply_le_of_isCompact`: the same bound in the form
  `‖π g v‖ ≤ C * ‖v‖`, for a real Banach space and any normed scalar field.
* `ContRepresentation.continuous_apply_prod`: a strongly continuous representation of a weakly
  locally compact monoid on a real Banach space is jointly continuous;
  `ContRepresentation.continuous_restrict_apply_prod` is the same for its restriction along a
  continuous homomorphism from such a monoid.
* `ContRepresentation.continuous_subrepresentation_of_finiteDimensional`: the restriction of a
  strongly continuous representation to a finite-dimensional invariant subspace is continuous.
* `ContRepresentation.exists_norm_apply_le_of_isCompact_of_baire`: the application bound
  over a Baire topological group with a possibly incomplete normed target.
* `ContRepresentation.exists_norm_apply_le_of_isCompact_of_dense` and
  `ContRepresentation.continuous_apply_of_dense`: over a Baire group, the application bound follows
  from the continuity of the orbits of a dense set of vectors, and over a locally compact group so
  does strong continuity.

## Attribution

`ContRepresentation.exists_norm_le_of_isCompact_of_continuous_apply_prod` generalises
`New.ThetaKernel.exists_norm_le_of_isCompact` in `src/Lib/Weil/DualPair/ThetaLiftConvergence.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

open scoped ContRepresentation

namespace ContRepresentation

section StrongContinuity

variable {R G V : Type*} [Ring R] [Monoid G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  {π : ContRepresentation R G V} {W : Submodule R V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- A representation whose action `(g, v) ↦ π g v` is jointly continuous is strongly continuous. -/
theorem continuous_apply_of_continuous_apply_prod (hπ : Continuous fun p : G × V ↦ π p.1 p.2)
    (v : V) :
    Continuous fun g ↦ π g v :=
  hπ.comp (continuous_id.prodMk continuous_const)

variable (R G V) in
/-- The trivial representation acts jointly continuously: `(g, v) ↦ v`. -/
theorem continuous_apply_prod_trivial : Continuous fun p : G × V ↦ trivial R G V p.1 p.2 := by
  simpa only [trivial_apply] using continuous_snd

/-- Restricting a strongly continuous representation along a continuous monoid homomorphism gives a
strongly continuous representation. -/
theorem continuous_restrict_apply {H : Type*} [Monoid H] [TopologicalSpace H] {φ : H →* G}
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hφ : Continuous φ) (v : V) :
    Continuous fun h ↦ π.restrict φ h v := by
  simpa only [restrict_apply_apply] using (hπ v).comp' hφ

/-- Restricting a strongly continuous representation to an invariant submodule gives a strongly
continuous representation. -/
theorem continuous_subrepresentation_apply (hπ : ∀ v, Continuous fun g ↦ π g v) (w : W) :
    Continuous fun g ↦ subrepresentation π W hW g w := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  simpa only [Function.comp_def, coe_subrepresentation_apply] using hπ w

/-- Descending a strongly continuous representation to the quotient by an invariant submodule
gives a strongly continuous representation. -/
theorem continuous_quotient_apply (hπ : ∀ v, Continuous fun g ↦ π g v) (x : V ⧸ W) :
    Continuous fun g ↦ quotient π W hW g x := by
  obtain ⟨v, rfl⟩ := W.mkQ_surjective x
  simp only [Submodule.mkQ_apply, quotient_apply_mk]
  exact W.mkQL.continuous.comp (hπ v)

/-- Strong continuity transfers along an equivalence of continuous representations: if `π` is
strongly continuous and `e : π.Equiv ρ`, then so is `ρ`. -/
theorem Equiv.continuous_apply {U : Type*} [AddCommGroup U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [Module R U] {ρ : ContRepresentation R G U} (e : π.Equiv ρ)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (u : U) :
    Continuous fun g ↦ ρ g u :=
  (e.toContinuousLinearEquiv.continuous.comp (hπ (e.symm u))).congr fun g ↦
    (e.toContIntertwiningMap.isIntertwining g (e.symm u)).trans (congrArg _ (e.apply_symm_apply u))

open Filter Topology in
/-- **Continuity at `(g₀, 0)` from equicontinuity.** Let the topology of `V` be given by seminorms
`p i`. If for each `i` the bound `p i (π g v) ≤ q v` holds for all `g` near `g₀` and all `v`, with a
function `q` which tends to `0` at `0`, the action `(g, v) ↦ π g v` is continuous at `(g₀, 0)`. -/
theorem continuousAt_apply_prod_zero_of_withSeminorms {𝕜 ι : Type*} [NormedField 𝕜] [Module 𝕜 V]
    {p : SeminormFamily 𝕜 V ι} (hp : WithSeminorms p) {g₀ : G}
    (h : ∀ i, ∃ q : V → ℝ, Tendsto q (𝓝 0) (𝓝 0) ∧ ∀ᶠ g in 𝓝 g₀, ∀ v, p i (π g v) ≤ q v) :
    ContinuousAt (fun x : G × V ↦ π x.1 x.2) (g₀, 0) := by
  rw [ContinuousAt, map_zero, hp.tendsto_nhds_iff_tendsto_zero]
  intro i
  obtain ⟨q, hq, hle⟩ := h i
  refine squeeze_zero' (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (hq.comp (continuous_snd.tendsto (g₀, 0)))
  filter_upwards [(continuous_fst.tendsto (g₀, (0 : V))).eventually hle] with x hx
  rw [sub_zero]
  exact hx x.2

end StrongContinuity

section RestrictProd

variable {R G Gf V : Type*} [Ring R] [Monoid G] [Monoid Gf] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] (π : ContRepresentation R (G × Gf) V)

/-- The operator `π (g, x)` is the composite of `π (g, 1)` and `π (1, x)`. -/
@[simp]
theorem apply_mk_one_apply_one_mk (g : G) (x : Gf) (v : V) :
    π (g, 1) (π (1, x) v) = π (g, x) v := by
  rw [apply_apply, Prod.mk_mul_mk, mul_one, one_mul]

/-- The operator `π (g, x)` is the composite of `π (1, x)` and `π (g, 1)`. -/
@[simp]
theorem apply_one_mk_apply_mk_one (g : G) (x : Gf) (v : V) :
    π (1, x) (π (g, 1) v) = π (g, x) v := by
  rw [apply_apply, Prod.mk_mul_mk, mul_one, one_mul]

/-- The operators `π (g, 1)` and `π (1, x)` of a representation of a product commute. -/
theorem commute_apply_mk_one_apply_one_mk (g : G) (x : Gf) : Commute (π (g, 1)) (π (1, x)) :=
  ContinuousLinearMap.ext fun v ↦ by simp

/-- The operator `π (1, x)`, as an intertwining map of the restriction of `π` to the first factor
with itself. -/
def restrictInlIntertwiner (x : Gf) : π.restrict (.inl G Gf) →ⁱL π.restrict (.inl G Gf) :=
  ⟨π (1, x), fun g ↦ (π.commute_apply_mk_one_apply_one_mk g x).symm⟩

@[simp]
theorem toContinuousLinearMap_restrictInlIntertwiner (x : Gf) :
    (π.restrictInlIntertwiner x).toContinuousLinearMap = π (1, x) :=
  (rfl)

@[simp]
theorem restrictInlIntertwiner_apply (x : Gf) (v : V) :
    π.restrictInlIntertwiner x v = π (1, x) v :=
  (rfl)

/-- The operator `π (g, 1)`, as an intertwining map of the restriction of `π` to the second factor
with itself. -/
def restrictInrIntertwiner (g : G) : π.restrict (.inr G Gf) →ⁱL π.restrict (.inr G Gf) :=
  ⟨π (g, 1), fun x ↦ π.commute_apply_mk_one_apply_one_mk g x⟩

@[simp]
theorem toContinuousLinearMap_restrictInrIntertwiner (g : G) :
    (π.restrictInrIntertwiner g).toContinuousLinearMap = π (g, 1) :=
  (rfl)

@[simp]
theorem restrictInrIntertwiner_apply (g : G) (v : V) :
    π.restrictInrIntertwiner g v = π (g, 1) v :=
  (rfl)

end RestrictProd

section JointContinuityAtOne

variable {R G V : Type*} [Ring R] [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  {π : ContRepresentation R G V}

open Filter Topology in
/-- **Joint continuity from continuity at the identity.** A representation of a group acts jointly
continuously if the action `(g, v) ↦ π g v` is continuous at `(1, 0)` and every orbit map
`g ↦ π g v` is continuous at `1`. For the first condition see
`ContRepresentation.continuousAt_apply_prod_zero_of_withSeminorms`. -/
theorem continuous_apply_prod_of_continuousAt
    (h₀ : ContinuousAt (fun p : G × V ↦ π p.1 p.2) (1, 0))
    (h₁ : ∀ v, ContinuousAt (fun g ↦ π g v) 1) : Continuous fun p : G × V ↦ π p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, v₀⟩ ↦ ?_
  -- At `(1, v₀)` use `π g v = π g (v - v₀) + π g v₀`, then translate by `g₀`.
  have hone : Tendsto (fun p : G × V ↦ π p.1 p.2) (𝓝 (1, v₀)) (𝓝 v₀) := by
    have hsub : Tendsto (fun p : G × V ↦ (p.1, p.2 - v₀)) (𝓝 (1, v₀)) (𝓝 (1, 0)) :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).tendsto' _ _ (by simp)
    simpa [Function.comp_def] using
      (h₀.tendsto.comp hsub).add ((h₁ v₀).tendsto.comp (continuous_fst.tendsto (1, v₀)))
  have htranslate : Tendsto (fun p : G × V ↦ (g₀⁻¹ • p.1, p.2)) (𝓝 (g₀, v₀)) (𝓝 (1, v₀)) :=
    ((continuous_fst.const_smul g₀⁻¹).prodMk continuous_snd).tendsto' _ _ (by simp)
  refine (((π g₀).continuous.tendsto v₀).comp (hone.comp htranslate)).congr fun p ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul]
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

end JointContinuityAtOne

section Trivial

variable (𝕜 G V : Type*) [NormedField 𝕜] [Monoid G] [TopologicalSpace G] [AddCommGroup V]
  [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- The trivial representation is continuous into the continuous linear endomorphisms: it is the
constant map to the identity. -/
theorem continuous_trivial : Continuous (trivial 𝕜 G V) :=
  (continuous_const (y := (1 : V →L[𝕜] V))).congr fun _ ↦ by ext; simp

end Trivial

section OperatorNorm

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- A representation that is continuous in the operator norm has a jointly continuous action
`(g, v) ↦ π g v`. -/
theorem continuous_apply_prod_of_continuous (hπ : Continuous π) :
    Continuous fun p : G × V ↦ π p.1 p.2 :=
  hπ.fst'.clm_apply continuous_snd

open Filter Topology in
/-- **Local uniform boundedness from joint continuity.** If the action `(g, v) ↦ π g v` is jointly
continuous, the operators `π g` are uniformly bounded on every compact set. Unlike
`ContRepresentation.exists_norm_le_of_isCompact`, this needs no completeness of `V`. -/
theorem exists_norm_le_of_isCompact_of_continuous_apply_prod
    (hπ : Continuous fun p : G × V ↦ π p.1 p.2) {K : Set G} (hK : IsCompact K) :
    ∃ C, ∀ g ∈ K, ‖(π g : V →L[𝕜] V)‖ ≤ C := by
  -- Joint continuity at the points `(g, 0)` and compactness of `K` give `ε > 0` with
  -- `‖π g v‖ < 1` for all `g ∈ K` and `‖v‖ < ε`; rescaling by a scalar `c` with `1 < ‖c‖` then
  -- bounds `‖π g‖` by `‖c‖ / ε`.
  have hev : ∀ᶠ v in 𝓝 (0 : V), ∀ g ∈ K, ‖π g v‖ < 1 :=
    hK.eventually_forall_of_forall_eventually fun g _ ↦ by
      have hlim := ((hπ.comp continuous_swap).tendsto (0, g)).norm
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, map_zero, norm_zero] at hlim
      exact hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc₀ : 0 < ‖c‖ := zero_lt_one.trans hc
  refine ⟨‖c‖ / ε, fun g hg ↦ ContinuousLinearMap.opNorm_le_of_shell hε (by positivity) hc
    fun v hvε hv ↦ ?_⟩
  rw [div_le_iff₀ hc₀] at hvε
  refine (hball (by simpa using hv) g hg).le.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

end OperatorNorm

section LocalBound

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V] {π : ContRepresentation 𝕜 G V}

/-- **Local uniform boundedness.** The operators of a strongly continuous representation on a
Banach space are uniformly bounded on every compact set, by the Banach–Steinhaus theorem. -/
theorem exists_norm_le_of_isCompact (hπ : ∀ v, Continuous fun g ↦ π g v) {K : Set G}
    (hK : IsCompact K) : ∃ C, ∀ y ∈ K, ‖(π y : V →L[𝕜] V)‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun y : K ↦ (π y : V →L[𝕜] V)) fun v ↦ by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hπ v).continuousOn
    exact ⟨C, fun y ↦ hC y y.property⟩
  exact ⟨C, fun y hy ↦ hC ⟨y, hy⟩⟩

end LocalBound

section LocalBoundReal

variable {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
  {π : ContRepresentation 𝕜 G V}

/-- **Local uniform boundedness, over `ℝ`.** The operators of a strongly continuous
representation on a real Banach space are uniformly bounded on every compact set. Unlike
`ContRepresentation.exists_norm_le_of_isCompact`, the scalar field `𝕜` may be any normed field
(for instance a trivially normed one): the operators are bounded as real-linear maps. -/
theorem exists_norm_apply_le_of_isCompact (hπ : ∀ v, Continuous fun g ↦ π g v) {K : Set G}
    (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ g ∈ K, ∀ v, ‖π g v‖ ≤ C * ‖v‖ := by
  -- The continuity proof is stated for the additive map itself, so that the coercion lemma
  -- `AddMonoidHom.coe_toRealLinearMap` applies to `L`.
  let L (g : K) : V →L[ℝ] V :=
    (π g).toLinearMap.toAddMonoidHom.toRealLinearMap (by simpa using (π g).continuous)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := L) fun v ↦ by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hπ v).continuousOn
    exact ⟨C, fun g ↦ hC g g.property⟩
  refine ⟨max C 0, le_max_right _ _, fun g hg v ↦ ?_⟩
  calc ‖π g v‖ = ‖L ⟨g, hg⟩ v‖ := by simp [L]
    _ ≤ ‖L ⟨g, hg⟩‖ * ‖v‖ := (L ⟨g, hg⟩).le_opNorm v
    _ ≤ max C 0 * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((hC ⟨g, hg⟩).trans (le_max_left _ _)) (norm_nonneg v)

open Filter Topology in
/-- **Joint continuity.** A strongly continuous representation of a weakly locally compact monoid
on a real Banach space is jointly continuous: near `(g₀, v₀)`,
`π g v = π g (v - v₀) + π g v₀`, where the first term is small by the local uniform bound
`ContRepresentation.exists_norm_apply_le_of_isCompact` and the second is continuous in `g`. -/
theorem continuous_apply_prod [WeaklyLocallyCompactSpace G] (hπ : ∀ v, Continuous fun g ↦ π g v) :
    Continuous fun p : G × V ↦ π p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, v₀⟩ ↦ ?_
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, -, hC⟩ := exists_norm_apply_le_of_isCompact hπ hKc
  have hsplit : (fun p : G × V ↦ π p.1 p.2) = fun p ↦ π p.1 (p.2 - v₀) + π p.1 v₀ := by
    funext p
    rw [map_sub, sub_add_cancel]
  rw [ContinuousAt, hsplit, ← zero_add (π g₀ v₀)]
  refine Tendsto.add ?_ (((hπ v₀).comp continuous_fst).tendsto (g₀, v₀))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun p : G × V ↦ C * ‖p.2 - v₀‖) (𝓝 (g₀, v₀)) (𝓝 0) := by
    simpa using
      ((continuous_snd.sub (continuous_const (y := v₀))).norm.tendsto (g₀, v₀)).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_of_mem (prod_mem_nhds hK univ_mem) fun p hp ↦ hC p.1 hp.1 _) hlim

/-- The action of a weakly locally compact monoid `K` through a continuous homomorphism to `G` is
jointly continuous, for a strongly continuous representation of `G` on a real Banach space. -/
theorem continuous_restrict_apply_prod {K : Type*} [Monoid K] [TopologicalSpace K]
    [WeaklyLocallyCompactSpace K] {j : K →* G} (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hj : Continuous j) : Continuous fun p : K × V ↦ π.restrict j p.1 p.2 :=
  continuous_apply_prod fun v ↦ (hπ v).comp hj

end LocalBoundReal

section BaireGroupBound
open Set

variable {𝕜 G V : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [BaireSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

/-- **Local uniform boundedness from a dense set of continuous orbits.** The operators of a
representation of a Baire group are uniformly bounded on compact sets as soon as the orbits
`g ↦ π g v` are continuous for `v` in a dense set. The space `V` need not be complete. -/
theorem exists_norm_apply_le_of_isCompact_of_dense {D : Set V} (hD : Dense D)
    (hπ : ∀ v ∈ D, Continuous fun g ↦ π g v) {K : Set G} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ g ∈ K, ∀ v, ‖π g v‖ ≤ C * ‖v‖ := by
  classical
  let L (g : G) : V →L[ℝ] V :=
    (π g).toLinearMap.toAddMonoidHom.toRealLinearMap (by simpa using (π g).continuous)
  have hL (g : G) (v : V) : L g v = π g v := by simp [L]
  let A (n : ℕ) := {g : G | ∀ v, ‖π g v‖ ≤ n * ‖v‖}
  have hclosed (n : ℕ) : IsClosed (A n) := by
    -- By density, the bound defining `A n` only needs to be checked on `D`.
    have hA : A n = ⋂ v ∈ D, {g : G | ‖π g v‖ ≤ n * ‖v‖} := by
      ext g
      simp only [A, mem_ofPred_eq, mem_iInter]
      refine ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
      exact hD.induction (P := fun v ↦ ‖π g v‖ ≤ n * ‖v‖) h
        (isClosed_le (π g).continuous.norm (continuous_const.mul continuous_norm)) v
    rw [hA]
    exact isClosed_biInter fun v hv ↦ isClosed_le (hπ v hv).norm continuous_const
  have hcover : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun g ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖L g‖
    refine mem_iUnion.2 ⟨n, fun v ↦ ?_⟩
    rw [← hL]
    exact (L g).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let U (g : G) := (fun y ↦ x * g⁻¹ * y) ⁻¹' interior (A n)
  have hU (g : G) : IsOpen (U g) :=
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hself (g : G) : g ∈ U g := by simpa [U, mul_assoc] using hx
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU
    (fun g _ ↦ mem_iUnion.2 ⟨g, hself g⟩)
  let C (g : G) := ‖L (g * x⁻¹)‖ * (n : ℝ)
  have hc (g : G) : 0 ≤ C g := by dsimp [C]; positivity
  refine ⟨∑ g ∈ S, C g, Finset.sum_nonneg fun g _ ↦ hc g, fun y hy v ↦ ?_⟩
  obtain ⟨g, hg, hyU⟩ := mem_iUnion₂.1 (hS hy)
  have hA : x * g⁻¹ * y ∈ A n := interior_subset hyU
  have hmul : (g * x⁻¹) * (x * g⁻¹ * y) = y := by simp [mul_assoc]
  calc
    ‖π y v‖ = ‖L (g * x⁻¹) (π (x * g⁻¹ * y) v)‖ := by
      rw [hL, ← mul_apply_eq_comp, ← map_mul, hmul]
    _ ≤ ‖L (g * x⁻¹)‖ * ‖π (x * g⁻¹ * y) v‖ := (L _).le_opNorm _
    _ ≤ ‖L (g * x⁻¹)‖ * ((n : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hA v) (norm_nonneg (L (g * x⁻¹)))
    _ = C g * ‖v‖ := (mul_assoc _ _ _).symm
    _ ≤ (∑ g ∈ S, C g) * ‖v‖ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun z _ ↦ hc z) hg) (norm_nonneg v)

/-- Strongly continuous group representations are norm-bounded on compact sets when the
group is Baire. This uses the topology of the group and also applies to incomplete targets. -/
theorem exists_norm_apply_le_of_isCompact_of_baire
    (hπ : ∀ v, Continuous fun g ↦ π g v) {K : Set G} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ g ∈ K, ∀ v, ‖π g v‖ ≤ C * ‖v‖ :=
  exists_norm_apply_le_of_isCompact_of_dense dense_univ (fun v _ ↦ hπ v) hK

omit [BaireSpace G] in
open Filter Topology in
/-- **Strong continuity from a dense set of continuous orbits.** A representation of a locally
compact group is strongly continuous as soon as the orbits `g ↦ π g v` are continuous for `v` in a
dense set: by Baire's theorem the operators are then uniformly bounded on compact sets. The space
`V` need not be complete. -/
theorem continuous_apply_of_dense [WeaklyLocallyCompactSpace G] {D : Set V} (hD : Dense D)
    (hπ : ∀ v ∈ D, Continuous fun g ↦ π g v) (v : V) : Continuous fun g ↦ π g v := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le_of_isCompact_of_dense hD hπ hKc
  -- The operators, as real-linear maps, are bounded by `C` near `g₀` and converge on `D`.
  let L (g : G) : V →L[ℝ] V :=
    (π g).toLinearMap.toAddMonoidHom.toRealLinearMap (by simpa using (π g).continuous)
  have hL (g : G) (v : V) : L g v = π g v := by simp [L]
  simpa [ContinuousAt, hL] using ContinuousLinearMap.tendsto_apply_of_dense hD (l := 𝓝 g₀)
    (g := L g₀) (eventually_of_mem hK fun g hg ↦
      (L g).opNorm_le_bound hC0 fun v ↦ by simpa [hL] using hC g hg v)
    (fun w hw ↦ by simpa [hL] using (hπ w hw).tendsto g₀) v

end BaireGroupBound

section FiniteDimensional

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {W : Submodule 𝕜 V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- Restricting a strongly continuous representation to a finite-dimensional invariant subspace
gives a representation that is continuous in the operator norm: on a finite-dimensional space,
strong and operator-norm continuity agree. -/
theorem continuous_subrepresentation_of_finiteDimensional (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 W] : Continuous (subrepresentation π W hW) :=
  continuous_clm_apply.2 (continuous_subrepresentation_apply hπ)

end FiniteDimensional

end ContRepresentation

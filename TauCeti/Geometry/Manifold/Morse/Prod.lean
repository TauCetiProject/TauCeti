/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import TauCeti.Analysis.Calculus.Morse.Prod
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Prod
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.Morse.Lemma
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Submersion
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Morse functions on a product manifold

If `f` is a Morse function on `M` and `g` is a Morse function on `N`, the separated sum
`f ∘ Prod.fst + g ∘ Prod.snd` is a Morse function on the product manifold `M × N`. Its critical
points are the pairs `(x, y)` of critical points of `f` and `g`, and its Morse index at such a pair
is the sum of the two indices. This is the classical construction of the standard Morse function
on a product, for instance on a torus `S¹ × S¹` as the sum of two height functions.

A function `g ∘ Prod.snd` of the second factor alone has critical set `M × crit(g)`, and at a point
`(x, y)` its Morse index is that of `g` at `y`, with no regularity assumption on `g`. These are the
critical submanifolds `M × {y}` of the model Morse–Bott functions.

The product chart at `(x, y)` is the product of the preferred charts at `x` and `y`, so all the
statements reduce to the calculus of separated sums on the model space `E × E'`. The Morse
statements need neither boundary nor openness hypotheses, because `IsMorseOn` tests criticality in
the preferred charts, where a function which is Morse on a set has a differentiable coordinate
expression at every point of the set.

Morse charts (`TauCeti.MorseChart`) for the model `𝓘(ℝ, E × E')` are read in the product charts
of `M × N` with values in the normed space `E × E'` (`TauCeti.chartedSpaceProd`, a local
instance). In these charts, Morse charts for `f` at `x` and
for `g` at `y` combine to a Morse chart for the separated sum at `(x, y)`.

## Main declarations

* `TauCeti.comp_fst_add_comp_snd_neg_apply`: the value of the separated sum of `f` and `-g`.
* `TauCeti.isManifoldNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.comp_fst_add_comp_snd`: nondegenerate critical
  points of the separated sum are the pairs of nondegenerate critical points.
* `TauCeti.IsMorseOn.comp_fst_add_comp_snd` and `TauCeti.IsMorse.comp_fst_add_comp_snd`: the
  separated sum of two Morse functions is Morse.
* `TauCeti.criticalHessian_comp_fst_add_comp_snd_apply`: the critical Hessian of the separated
  sum is block diagonal.
* `TauCeti.manifoldMorseIndex_comp_fst_add_comp_snd` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_comp_fst_add_comp_snd`: the
  Morse index of the separated sum is the sum of the indices.
* `TauCeti.MorseChart.prod`: the product of Morse charts for `f` at `x` and `g` at `y` is a Morse
  chart for the separated sum at `(x, y)`, the product of the underlying Morse–Bott charts
  (`TauCeti.MorseBottChart.prod`), with the coordinates of the two charts side by side
  (`TauCeti.MorseBottChart.prodIndexEquiv`).
* `TauCeti.mem_criticalPoints_comp_fst_add_comp_snd_iff_chartedSpaceProd`,
  `TauCeti.criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd` and
  `TauCeti.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd`: the critical set and the
  Morse index of the separated sum, in the product charts with values in `E × E'`.
* `TauCeti.manifoldMorseIndex_comp_fst_add_comp_snd_neg_add_chartedSpaceProd`: the Morse index
  of the separated sum of `f` and `-g` at a pair whose second component is a nondegenerate critical
  point of `g`.
* `TauCeti.MorseChart.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd`: the same
  additivity of the index at the centres of Morse charts, with no further regularity hypothesis.
* `TauCeti.IsMorse.comp_fst_add_comp_snd_chartedSpaceProd`: the separated sum of Morse functions
  is Morse in these charts.
* `TauCeti.criticalCount_comp_fst_add_comp_snd_chartedSpaceProd`: the critical counts of the
  separated sum are the convolution of those of `f` and `g`, so its Morse polynomial is the product
  of theirs.
* `TauCeti.criticalPoints_comp_snd` and `TauCeti.manifoldMorseIndex_comp_snd`: the critical
  points of `(x, y) ↦ g y` on `M × N` are the points over critical points of `g`, and its Morse
  index at `(x, y)` is that of `g` at `y`.
* `TauCeti.ker_criticalHessian_comp_snd`: the kernel of the Hessian of `(x, y) ↦ g y` is the
  preimage under the second projection of the kernel of the Hessian of `g`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {f : M → ℝ} {g : N → ℝ}
  {x : M} {y : N}

/-- The value of `f ∘ Prod.fst + (-g) ∘ Prod.snd`, the separated sum of `f` and `-g`. -/
theorem comp_fst_add_comp_snd_neg_apply {α β : Type*} {f : α → ℝ} {g : β → ℝ} (d : α × β) :
    (f ∘ Prod.fst + (-g) ∘ Prod.snd : α × β → ℝ) d = f d.1 - g d.2 := by
  simp only [Pi.add_apply, Function.comp_apply, Pi.neg_apply]
  ring

/-- In the preferred chart of the product at `(x, y)`, the coordinate expression of a separated
sum is the separated sum of the coordinate expressions of the summands in the preferred charts at
`x` and at `y`. This is not a `simp` lemma: `simp` unfolds `extChartAt` on the left-hand side
before this lemma could fire. -/
theorem comp_fst_add_comp_snd_comp_extChartAt_prod_symm :
    (f ∘ Prod.fst + g ∘ Prod.snd) ∘ (extChartAt (I.prod I') (x, y)).symm =
      (f ∘ (extChartAt I x).symm) ∘ Prod.fst + (g ∘ (extChartAt I' y).symm) ∘ Prod.snd := by
  funext p
  simp only [Function.comp_apply, Pi.add_apply, extChartAt_prod, PartialEquiv.prod_coe_symm]

/-- **Nondegenerate critical points of a separated sum.** The point `(x, y)` is a nondegenerate
critical point of `f ∘ Prod.fst + g ∘ Prod.snd` exactly when `x` is a nondegenerate critical point
of `f` and `y` is one of `g`. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff :
    IsManifoldNondegenerateCriticalPoint (I.prod I') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) ↔
      IsManifoldNondegenerateCriticalPoint I f x ∧
        IsManifoldNondegenerateCriticalPoint I' g y := by
  rw [isManifoldNondegenerateCriticalPoint_iff (I.prod I'),
    isManifoldNondegenerateCriticalPoint_iff I, isManifoldNondegenerateCriticalPoint_iff I',
    comp_fst_add_comp_snd_comp_extChartAt_prod_symm]
  simp only [extChartAt_prod, PartialEquiv.prod_coe]
  exact isNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff

/-- A pair of nondegenerate critical points of `f` and `g` is a nondegenerate critical point of
the separated sum `f ∘ Prod.fst + g ∘ Prod.snd`. -/
theorem IsManifoldNondegenerateCriticalPoint.comp_fst_add_comp_snd
    (hf : IsManifoldNondegenerateCriticalPoint I f x)
    (hg : IsManifoldNondegenerateCriticalPoint I' g y) :
    IsManifoldNondegenerateCriticalPoint (I.prod I') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) :=
  isManifoldNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff.2 ⟨hf, hg⟩

/-- **The separated sum of two Morse functions is Morse on the product of the sets.** A function
which is Morse on a set has a differentiable coordinate expression at every point of the set, so a
critical point of the sum has both components critical. -/
theorem IsMorseOn.comp_fst_add_comp_snd {s : Set M} {t : Set N} (hf : IsMorseOn I f s)
    (hg : IsMorseOn I' g t) : IsMorseOn (I.prod I') (f ∘ Prod.fst + g ∘ Prod.snd) (s ×ˢ t) := by
  refine isMorseOn_iff.2 ⟨(hf.contMDiffOn.comp contMDiffOn_fst fun _ hp ↦ (Set.mem_prod.1 hp).1).add
    (hg.contMDiffOn.comp contMDiffOn_snd fun _ hp ↦ (Set.mem_prod.1 hp).2), ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ hcrit
  rw [comp_fst_add_comp_snd_comp_extChartAt_prod_symm] at hcrit
  simp only [extChartAt_prod, PartialEquiv.prod_coe] at hcrit
  obtain ⟨h₁, h₂⟩ := (fderiv_comp_fst_add_comp_snd_eq_zero_iff
    (hf.differentiableAt_comp_extChartAt_symm hx)
    (hg.differentiableAt_comp_extChartAt_symm hy)).1 hcrit
  exact (hf.isManifoldNondegenerateCriticalPoint hx h₁).comp_fst_add_comp_snd
    (hg.isManifoldNondegenerateCriticalPoint hy h₂)

/-- **The separated sum of two Morse functions is a Morse function on the product manifold.** -/
theorem IsMorse.comp_fst_add_comp_snd (hf : IsMorse I f) (hg : IsMorse I' g) :
    IsMorse (I.prod I') (f ∘ Prod.fst + g ∘ Prod.snd) := by
  rw [← isMorseOn_univ, ← univ_prod_univ]
  exact (hf.isMorseOn univ).comp_fst_add_comp_snd (hg.isMorseOn univ)

/-- **The critical Hessian of a separated sum is block diagonal.** When the coordinate expressions
of `f` at `x` and of `g` at `y` are twice continuously differentiable, the critical Hessian of
`f ∘ Prod.fst + g ∘ Prod.snd` at `(x, y)` pairs the `M`-components through the critical Hessian of
`f` and the `N`-components through that of `g`. -/
theorem criticalHessian_comp_fst_add_comp_snd_apply
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x))
    (hg : ContDiffAt ℝ 2 (g ∘ (extChartAt I' y).symm) (extChartAt I' y y)) (v w : E × E') :
    criticalHessian (I.prod I') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) v w =
      criticalHessian I f x v.1 w.1 + criticalHessian I' g y v.2 w.2 := by
  have hD := congr($(fderiv_fderiv_comp_fst_add_comp_snd hf hg) v w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.coprodEquivL_apply_apply] at hD
  rw [criticalHessian_def, criticalHessian_def, criticalHessian_def,
    comp_fst_add_comp_snd_comp_extChartAt_prod_symm]
  simp only [extChartAt_prod, PartialEquiv.prod_coe]
  -- The tangent spaces at `(x, y)`, `x` and `y` are the model spaces `E × E'`, `E` and `E'`.
  exact hD

/-- **The Morse index of a separated sum is additive.** When the coordinate expressions of `f` at
`x` and of `g` at `y` are twice continuously differentiable, the index of
`f ∘ Prod.fst + g ∘ Prod.snd` at `(x, y)` is the sum of the indices of `f` at `x` and of `g` at
`y`. This is not a `simp` lemma: `simp` unfolds `extChartAt` in the hypotheses, so the lemma could
never discharge them. -/
theorem manifoldMorseIndex_comp_fst_add_comp_snd [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x))
    (hg : ContDiffAt ℝ 2 (g ∘ (extChartAt I' y).symm) (extChartAt I' y y)) :
    manifoldMorseIndex (I.prod I') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) =
      manifoldMorseIndex I f x + manifoldMorseIndex I' g y := by
  rw [manifoldMorseIndex_def, manifoldMorseIndex_def, manifoldMorseIndex_def,
    comp_fst_add_comp_snd_comp_extChartAt_prod_symm]
  simp only [extChartAt_prod, PartialEquiv.prod_coe]
  exact morseIndex_comp_fst_add_comp_snd hf hg

/-- At a pair of nondegenerate critical points, the Morse index of the separated sum is the sum of
the two Morse indices. -/
theorem IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_comp_fst_add_comp_snd
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : IsManifoldNondegenerateCriticalPoint I f x)
    (hg : IsManifoldNondegenerateCriticalPoint I' g y) :
    manifoldMorseIndex (I.prod I') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) =
      manifoldMorseIndex I f x + manifoldMorseIndex I' g y :=
  TauCeti.manifoldMorseIndex_comp_fst_add_comp_snd
    ((isManifoldNondegenerateCriticalPoint_iff I).1 hf).contDiffAt
    ((isManifoldNondegenerateCriticalPoint_iff I').1 hg).contDiffAt

section CompSnd

/-! ### Functions of the second factor

A function `g` on `N` pulls back to the function `(x, y) ↦ g y` on `M × N`, which is constant along
the slices `M × {y}`. Its critical points are the points over critical points of `g`, and its Morse
indices are those of `g`. -/

/-- **Critical points of a function of the second factor.** A point `p` of `M × N` is a critical
point of `(x, y) ↦ g y` exactly when `p.2` is a critical point of `g`. -/
theorem mem_criticalPoints_comp_snd_iff {p : M × N} :
    p ∈ criticalPoints (I.prod I') (g ∘ Prod.snd) ↔ p.2 ∈ criticalPoints I' g := by
  simp only [mem_criticalPoints, ContinuousLinearMap.ext_iff, mvfderiv_comp_snd_apply, zero_apply]
  exact ⟨fun h w ↦ h ((0 : E), w), fun h v ↦ h v.2⟩

/-- The critical set of `(x, y) ↦ g y` on `M × N` is `M` times the critical set of `g`. -/
@[simp]
theorem criticalPoints_comp_snd :
    criticalPoints (I.prod I') (g ∘ Prod.snd) = (univ : Set M) ×ˢ criticalPoints I' g := by
  ext p
  rw [mem_criticalPoints_comp_snd_iff]
  simp

/-- **The Morse index of a function of the second factor** at `p` is the Morse index of `g` at
`p.2`: the slice directions contribute nothing to the Hessian. -/
@[simp]
theorem manifoldMorseIndex_comp_snd [FiniteDimensional ℝ E] (g : N → ℝ) (p : M × N) :
    manifoldMorseIndex (I.prod I') (g ∘ Prod.snd) p = manifoldMorseIndex I' g p.2 := by
  have hchart : (g ∘ Prod.snd) ∘ (extChartAt (I.prod I') p).symm =
      (g ∘ (extChartAt I' p.2).symm) ∘ Prod.snd := by
    funext z
    simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe_symm]
  rw [manifoldMorseIndex_def, manifoldMorseIndex_def, hchart, morseIndex_comp_snd]
  simp only [extChartAt_prod, PartialEquiv.prod_coe]

/-- **The kernel of the Hessian of a function of the second factor.** At a point `p` of `M × N`
over a critical point `p.2` of `g` at which `g` is `C²`, the kernel of the critical Hessian of
`(x, y) ↦ g y` is the preimage under the second projection of the kernel of the critical Hessian
of `g` at `p.2`. -/
theorem ker_criticalHessian_comp_snd [I.Boundaryless] [I'.Boundaryless] {p : M × N}
    (hg : ContMDiffAt I' 𝓘(ℝ) 2 g p.2) (hcrit : p.2 ∈ criticalPoints I' g) :
    (criticalHessian (I.prod I') (g ∘ Prod.snd) p).ker =
      (criticalHessian I' g p.2).ker.comap (mfderiv (I.prod I') I' Prod.snd p).toLinearMap :=
  (isRegularPoint_snd p).ker_criticalHessian_comp hg contMDiffAt_snd hcrit

end CompSnd

end TauCeti

/-! ### Products of Morse charts -/

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N] {f : M → ℝ} {g : N → ℝ}

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace MorseChart

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] {x : M} {y : N}

/-- **The product of two Morse charts.** If `φ` is a Morse chart for `f` at `x` and `ψ` one for `g`
at `y`, then the product chart `φ × ψ`, with the coordinates and weights of `φ` followed by those of
`ψ`, is a Morse chart for the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` at `(x, y)`. -/
noncomputable def prod (φ : MorseChart E f x) (ψ : MorseChart E' g y) :
    MorseChart (E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) :=
  haveI := φ.finiteDimensional
  haveI := ψ.finiteDimensional
  { toMorseBottChart := φ.toMorseBottChart.prod ψ.toMorseBottChart
    weight_eq_neg_one_or_eq_one i := by
      rw [MorseBottChart.prod_weight_apply]
      rcases MorseBottChart.prodIndexEquiv E E' i with j | j
      · exact φ.weight_eq_neg_one_or_eq_one j
      · exact ψ.weight_eq_neg_one_or_eq_one j
    ncard_weight_neg := by
      classical
      -- The index is additive because `f` and `g` are smooth at the centres of their Morse charts.
      rw [modelWithCornersSelf_prod, manifoldMorseIndex_comp_fst_add_comp_snd
        ((φ.contMDiffAt φ.mem_source).contDiffAt_comp_extChartAt_symm.of_le (by simp))
        ((ψ.contMDiffAt ψ.mem_source).contDiffAt_comp_extChartAt_symm.of_le (by simp)),
        ← φ.ncard_weight_neg, ← ψ.ncard_weight_neg]
      simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
        MorseBottChart.prod_weight_apply]
      rw [← Equiv.sum_comp (MorseBottChart.prodIndexEquiv E E').symm, Fintype.sum_sum_type]
      simp }

variable (φ : MorseChart E f x) (ψ : MorseChart E' g y)

/-- The Morse–Bott chart underlying a product of Morse charts is the product of the underlying
Morse–Bott charts. This is not a `simp` lemma: the `simp` lemmas `prod_toChart`,
`prod_coord_apply` and `prod_weight_apply` compute with products of Morse charts directly. -/
theorem toMorseBottChart_prod :
    (φ.prod ψ).toMorseBottChart = φ.toMorseBottChart.prod ψ.toMorseBottChart := by
  rw [prod]

/-- The chart of a product of Morse charts is the product chart. -/
@[simp]
theorem prod_toChart : (φ.prod ψ).toChart = φ.toChart.prod ψ.toChart := by
  rw [toMorseBottChart_prod, MorseBottChart.prod_toChart]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The coordinates of a product of Morse charts are those of the first chart followed by those of
the second. -/
@[simp]
theorem prod_coord_apply (v : E × E') (i : Fin (Module.finrank ℝ (E × E'))) :
    (φ.prod ψ).coord v i =
      Sum.elim (φ.coord v.1) (ψ.coord v.2) (MorseBottChart.prodIndexEquiv E E' i) := by
  rw [toMorseBottChart_prod, MorseBottChart.prod_coord_apply]

/-- A vector of `E × E'` with given coordinates in a product of Morse charts: its components have
the coordinates of `E` and of `E'` respectively. -/
@[simp]
theorem prod_coord_symm_apply (c : Fin (Module.finrank ℝ (E × E')) → ℝ) :
    (φ.prod ψ).coord.symm c =
      (φ.coord.symm fun j ↦ c ((MorseBottChart.prodIndexEquiv E E').symm (Sum.inl j)),
        ψ.coord.symm fun j ↦ c ((MorseBottChart.prodIndexEquiv E E').symm (Sum.inr j))) := by
  rw [toMorseBottChart_prod, MorseBottChart.prod_coord_symm_apply]

/-- The weights of a product of Morse charts are those of the first chart followed by those of the
second. -/
@[simp]
theorem prod_weight_apply (i : Fin (Module.finrank ℝ (E × E'))) :
    (φ.prod ψ).weight i = Sum.elim φ.weight ψ.weight (MorseBottChart.prodIndexEquiv E E' i) := by
  rw [toMorseBottChart_prod, MorseBottChart.prod_weight_apply]

end MorseChart

/-! ### Separated sums in the product charts -/

/-- **The critical points of a separated sum are the pairs of critical points**, in the product
charts with values in `E × E'`. When `f` is differentiable at `p.1` and `g` at `p.2`, the point `p`
is a critical point of `f ∘ Prod.fst + g ∘ Prod.snd` exactly when `p.1` is a critical point of `f`
and `p.2` one of `g`. -/
theorem mem_criticalPoints_comp_fst_add_comp_snd_iff_chartedSpaceProd {p : M × N}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f p.1) (hg : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ) g p.2) :
    p ∈ criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) ↔
      p.1 ∈ criticalPoints 𝓘(ℝ, E) f ∧ p.2 ∈ criticalPoints 𝓘(ℝ, E') g := by
  simp only [mem_criticalPoints]
  exact mvfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd hf hg

/-- **The critical set of a separated sum is the product of the critical sets**, in the product
charts with values in `E × E'`, for differentiable `f` and `g`. -/
theorem criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd
    (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) (hg : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g) :
    criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) =
      criticalPoints 𝓘(ℝ, E) f ×ˢ criticalPoints 𝓘(ℝ, E') g :=
  Set.ext fun _ ↦ mem_criticalPoints_comp_fst_add_comp_snd_iff_chartedSpaceProd (hf _) (hg _)

/-- **The Morse index of a separated sum is additive**, in the product charts with values in
`E × E'`. When `f` is `C²` at `p.1` and `g` at `p.2`, the index of `f ∘ Prod.fst + g ∘ Prod.snd`
at `p` is the index of `f` at `p.1` plus the index of `g` at `p.2`. -/
theorem manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {p : M × N} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f p.1)
    (hg : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ) 2 g p.2) :
    manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) p =
      manifoldMorseIndex 𝓘(ℝ, E) f p.1 + manifoldMorseIndex 𝓘(ℝ, E') g p.2 := by
  rw [modelWithCornersSelf_prod]
  exact manifoldMorseIndex_comp_fst_add_comp_snd hf.contDiffAt_comp_extChartAt_symm
    hg.contDiffAt_comp_extChartAt_symm

/-- **The Morse index of the separated sum of `f` and `-g`**, in the product charts with values in
`E × E'`. When `f` is `C²` at `p.1` and `p.2` is a nondegenerate critical point of `g`, the index
of `f ∘ Prod.fst + (-g) ∘ Prod.snd` at `p` is `ind_f p.1 + (dim E' - ind_g p.2)`: added to the
index of `g` at `p.2`, it is the index of `f` at `p.1` plus the dimension of `E'`. -/
theorem manifoldMorseIndex_comp_fst_add_comp_snd_neg_add_chartedSpaceProd [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {p : M × N} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f p.1)
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E') g p.2) :
    manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + (-g) ∘ Prod.snd) p +
        manifoldMorseIndex 𝓘(ℝ, E') g p.2 =
      manifoldMorseIndex 𝓘(ℝ, E) f p.1 + Module.finrank ℝ E' := by
  rw [manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd hf hp.neg.contMDiffAt, add_assoc,
    hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank]

/-- **The Morse index of a separated sum at the centres of Morse charts is additive**, in the
product charts with values in `E × E'`. Given Morse charts `φ` for `f` at `x` and `ψ` for `g` at
`y`, the index of `f ∘ Prod.fst + g ∘ Prod.snd` at `(x, y)` is the index of `f` at `x` plus the
index of `g` at `y`. -/
theorem MorseChart.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd {x : M} {y : N}
    (φ : MorseChart E f x) (ψ : MorseChart E' g y) :
    manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) =
      manifoldMorseIndex 𝓘(ℝ, E) f x + manifoldMorseIndex 𝓘(ℝ, E') g y :=
  haveI := φ.finiteDimensional
  haveI := ψ.finiteDimensional
  TauCeti.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd (p := (x, y))
    ((φ.contMDiffAt φ.mem_source).of_le (by simp)) ((ψ.contMDiffAt ψ.mem_source).of_le (by simp))

/-- **The separated sum of two Morse functions is a Morse function**, in the product charts with
values in `E × E'`. -/
theorem IsMorse.comp_fst_add_comp_snd_chartedSpaceProd (hf : IsMorse 𝓘(ℝ, E) f)
    (hg : IsMorse 𝓘(ℝ, E') g) :
    IsMorse 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) := by
  rw [modelWithCornersSelf_prod]
  exact hf.comp_fst_add_comp_snd hg

/-- **The critical counts of a separated sum are a convolution**, in the product charts with
values in `E × E'`, for `C²` functions `f` and `g`: the critical points of index `k` of
`f ∘ Prod.fst + g ∘ Prod.snd` are the pairs of critical points of `f` of index `i` and of `g` of
index `j`, for `i + j = k`. So the Morse polynomial `∑ₖ cₖ tᵏ` of the separated sum is the product
of those of `f` and `g`. -/
theorem criticalCount_comp_fst_add_comp_snd_chartedSpaceProd [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ) 2 g) (k : ℕ) :
    criticalCount 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) k =
      ∑ ij ∈ Finset.antidiagonal k,
        criticalCount 𝓘(ℝ, E) f ij.1 * criticalCount 𝓘(ℝ, E') g ij.2 := by
  -- The critical points of index `k` are the disjoint union, over the pairs `(i, j)` with
  -- `i + j = k`, of the products of the critical points of index `i` of `f` and `j` of `g`.
  have hset : {z ∈ criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) |
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) z = k} =
      ⋃ ij ∈ (Finset.antidiagonal k : Set (ℕ × ℕ)),
        {x ∈ criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f x = ij.1} ×ˢ
          {y ∈ criticalPoints 𝓘(ℝ, E') g | manifoldMorseIndex 𝓘(ℝ, E') g y = ij.2} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_coe, Finset.mem_antidiagonal, mem_prod,
      exists_prop, Prod.exists,
      criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd
        (hf.mdifferentiable (by norm_num)) (hg.mdifferentiable (by norm_num)),
      manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd (hf z.1) (hg z.2)]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, rfl⟩
      exact ⟨_, _, rfl, ⟨h₁, rfl⟩, h₂, rfl⟩
    · rintro ⟨i, j, rfl, ⟨h₁, rfl⟩, h₂, rfl⟩
      exact ⟨⟨h₁, h₂⟩, rfl⟩
  rw [criticalCount_def, hset, (Finset.finite_toSet _).encard_biUnion, finsum_mem_coe_finset]
  · simp_rw [encard_prod, criticalCount_def]
  · -- Two pairs `(i, j)` and `(i', j')` with the same sum `k` differ in their first entries.
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' hne
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hij hij'
    refine disjoint_left.2 fun z hz hz' ↦ hne ?_
    have hi : i = i' := hz.1.2.symm.trans hz'.1.2
    simp only [Prod.mk.injEq]
    omega

end TauCeti

end

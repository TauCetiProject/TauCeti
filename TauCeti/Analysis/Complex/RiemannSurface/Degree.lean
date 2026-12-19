/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Order.Lattice.Nat
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalDegree
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The degree of a proper holomorphic map between Riemann surfaces

Let `f : X → Y` be a holomorphic map between Riemann surfaces which is constant near no point of
`X`. Its **fibre sum** at `y : Y` is the number of preimages of `y` counted with local
multiplicities, `TauCeti.RiemannSurface.fiberMultiplicitySum f y = ∑ᶠ x ∈ f ⁻¹' {y},
localMultiplicity f x`. When `f` is proper, for instance when `X` is compact, every fibre is
finite, and the fibre sum is a locally constant function of `y`: the local fibre count
`exists_nhds_localMultiplicity_fiber_sum` gives, at each of the finitely many points of a fibre, a
neighbourhood on which nearby fibres carry exactly the multiplicity of that point, while, since
`f` is a closed map, nearby fibres stay inside these neighbourhoods and so have no further points.
Over a connected `Y` the fibre sum is therefore the same at every point, and this common value is
the **degree** `TauCeti.RiemannSurface.degree f`. Proper maps with noncompact source occur over
the open strip as restrictions of branched covers of a strip by a punctured surface, the setting of
the cylindrical formulation of Heegaard Floer homology. The degree of a proper map to a connected
surface is multiplicative under composition with any holomorphic map, it is one exactly when the
map is injective, and the map is then a biholomorphism. For a compact source, the degree dominates
every local multiplicity even over a disconnected target; when `X` is nonempty (so that some fibre
sum is nonzero) it is positive.
Surjectivity of a proper map onto a connected target, and nonconstancy of the composite of two
maps, come from the open mapping theorem for Riemann surfaces:
`TauCeti.RiemannSurface.surjective_of_isProperMap` and
`TauCeti.RiemannSurface.not_eventuallyConst_comp` in
`TauCeti.Analysis.Complex.RiemannSurface.OpenMapping`.

Nonconstancy is spelled pointwise, as `∀ x, ¬ EventuallyConst f (𝓝 x)`, exactly as in the local
fibre count: this is the hypothesis the arguments use. The degree is defined for every map
`f : X → Y` as the supremum of its fibre sums, so that no point of `Y` needs to be chosen; for a
map with constant fibre sums this is that constant. Whenever the fibre sums are bounded, as
`TauCeti.RiemannSurface.bddAbove_range_fiberMultiplicitySum` gives for holomorphic maps from a
compact surface which are constant near no point, the degree is the largest fibre sum, even over a
disconnected target; the value is junk only when the fibre sums are unbounded.

The bundled carrier `TauCeti.RiemannSurface.FiniteHolomorphicMap X Y` collects a holomorphic map
which takes two distinct values and has finite fibres. Finite fibres give pointwise nonconstancy,
so the results above apply to a finite holomorphic map with no side hypotheses, and between compact
connected Riemann surfaces every nonconstant holomorphic map is a finite holomorphic map, by the
identity theorem (`TauCeti.RiemannSurface.not_eventuallyConst_of_ne` in
`TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem`).

## Main declarations

* `TauCeti.RiemannSurface.finite_preimage_singleton_of_isCompact`: a compact fibre near whose
  points the map is holomorphic and nonconstant is finite, and
  `TauCeti.RiemannSurface.finite_preimage_singleton_of_isProperMap` and
  `TauCeti.RiemannSurface.finite_preimage_singleton`: a proper holomorphic map, for instance one
  from a compact surface, which is constant near no point has finite fibres.
* `TauCeti.RiemannSurface.fiberMultiplicitySum`: the fibre sum of local multiplicities, and
  `TauCeti.RiemannSurface.eventually_fiberMultiplicitySum_eq_of_isProperMap` and
  `TauCeti.RiemannSurface.eventually_fiberMultiplicitySum_eq`, its local constancy for a proper map
  and for a compact source.
* `TauCeti.RiemannSurface.degree`: the degree, with
  `TauCeti.RiemannSurface.fiberMultiplicitySum_eq_degree_of_isProperMap` and
  `TauCeti.RiemannSurface.fiberMultiplicitySum_eq_degree` saying that every fibre sum of a proper
  map, or of a map from a compact surface, over a connected target equals it,
  `TauCeti.RiemannSurface.degree_pos_of_forall_not_eventuallyConst`
  and `TauCeti.RiemannSurface.degree_comp_of_forall_not_eventuallyConst`, for maps carrying the
  pointwise nonconstancy hypothesis.
* `TauCeti.RiemannSurface.fiberMultiplicitySum_comp_of_isProperMap` and
  `TauCeti.RiemannSurface.degree_comp_of_isProperMap`: multiplicativity of the degree of a proper
  map.
* `TauCeti.RiemannSurface.degree_eq_one_iff_injective_of_finite_fiber` and
  `TauCeti.RiemannSurface.degree_eq_one_iff_injective_of_isProperMap`: degree one means injective,
  and `TauCeti.RiemannSurface.biholomorphOfDegreeEqOneOfIsProperMap`, the biholomorphism defined by
  a proper map of degree one.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap`: the bundled finite holomorphic maps, with
  `TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable`,
  `TauCeti.RiemannSurface.FiniteHolomorphicMap.compactSpace_codomain` and
  `TauCeti.RiemannSurface.FiniteHolomorphicMap.comp`, and the degree API on them with no side
  hypotheses: `TauCeti.RiemannSurface.localMultiplicity_pos`,
  `TauCeti.RiemannSurface.degree_eq_fiber_sum`, `TauCeti.RiemannSurface.degree_pos`,
  `TauCeti.RiemannSurface.localMultiplicity_comp`, `TauCeti.RiemannSurface.degree_comp` and
  `TauCeti.RiemannSurface.biholomorphOfDegreeEqOne`, the biholomorphism constructed from a
  degree-one map, `TauCeti.RiemannSurface.degree_eq_one_of_injOn`: a map injective near a
  point which is alone in its fibre has degree one, and
  `TauCeti.RiemannSurface.degree_eq_one_iff_injective`. Conversely a biholomorphism is a finite
  holomorphic map, `Diffeomorph.toFiniteHolomorphicMap`, with local multiplicity and degree one,
  `Diffeomorph.localMultiplicity_eq_one` and `Diffeomorph.degree_eq_one`. For a proper map,
  `TauCeti.RiemannSurface.degree_eq_localMultiplicity_of_preimage_eq_singleton_of_isProperMap`
  says that the degree is the local multiplicity at a point alone in its fibre.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §4, Theorem 4.24.
* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II §4, Proposition 4.8.
-/

public noncomputable section

open Filter Function Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {f : X → Y} {g : Y → Z}

/-! ### The fibre sum -/

/-- The number of preimages of `y` under `f`, counted with local multiplicities: the sum of
`TauCeti.RiemannSurface.localMultiplicity f x` over the fibre `f ⁻¹' {y}`. Over a finite fibre it
is a finite sum (`TauCeti.RiemannSurface.fiberMultiplicitySum_eq_sum`); by the convention for
`finsum`, it is `0` when infinitely many points of the fibre have nonzero local multiplicity.

For a proper holomorphic `f`, for instance one on a compact Riemann surface, which is constant near
no point, this is a locally constant function of `y`
(`TauCeti.RiemannSurface.eventually_fiberMultiplicitySum_eq_of_isProperMap`), and
over a connected target it is the degree of `f`
(`TauCeti.RiemannSurface.fiberMultiplicitySum_eq_degree_of_isProperMap`). -/
def fiberMultiplicitySum (f : X → Y) (y : Y) : ℕ := ∑ᶠ x ∈ f ⁻¹' {y}, localMultiplicity f x

theorem fiberMultiplicitySum_def (f : X → Y) (y : Y) :
    fiberMultiplicitySum f y = ∑ᶠ x ∈ f ⁻¹' {y}, localMultiplicity f x :=
  (rfl)

/-- Over a finite fibre, the fibre sum is a finite sum. -/
theorem fiberMultiplicitySum_eq_sum {y : Y} (hy : (f ⁻¹' {y}).Finite) :
    fiberMultiplicitySum f y = ∑ x ∈ hy.toFinset, localMultiplicity f x :=
  finsum_mem_eq_finite_toFinset_sum _ hy

/-- The projection formula for a finitely supported semiring-valued weight: if every fibre is
finite and has multiplicity sum `d`, summing the pulled-back weight with local-multiplicity
weights multiplies its sum by `d`. -/
theorem finsum_localMultiplicity_mul_comp {R : Type*} [NonAssocSemiring R]
    (f : X → Y) {d : ℕ}
    (hf : ∀ y, (f ⁻¹' {y}).Finite) (hd : ∀ y, fiberMultiplicitySum f y = d)
    {g : Y → R} (hg : (support g).Finite) :
    (∑ᶠ x, (localMultiplicity f x : R) * g (f x)) = d * ∑ᶠ y, g y := by
  let w (x : X) : R := (localMultiplicity f x : R) * g (f x)
  have hw : (support w).Finite := by
    refine (hg.preimage' (fun y _ ↦ hf y)).subset ?_
    intro x hx
    simp only [w, mem_support, mem_preimage] at hx ⊢
    exact right_ne_zero_of_mul hx
  have hfiber (y : Y) : (∑ᶠ x : {x // f x = y}, w x) = d * g y := by
    have : Finite {x // f x = y} := by
      simpa only [Set.preimage_singleton, Set.coe_ofPred] using (hf y).to_subtype
    have hy (x : {x // f x = y}) : f x = y := x.property
    simp_rw [w, hy]
    rw [← finsum_mul' _ _ (Set.toFinite _), ← Nat.cast_finsum]
    have he := hd y
    -- Convert the conditional fibre sum to the subtype sum used by fibrewise regrouping.
    rw [fiberMultiplicitySum_def] at he
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at he
    rw [← finsum_subtype_eq_finsum_cond] at he
    rw [he]
  rw [← TauCeti.finsum_fiberwise f w hw]
  simp_rw [hfiber]
  exact (mul_finsum' _ _ hg).symm

/-- Each local multiplicity at a point of a finite fibre is at most the fibre sum. -/
theorem localMultiplicity_le_fiberMultiplicitySum {x : X} {y : Y} (hy : (f ⁻¹' {y}).Finite)
    (hx : f x = y) : localMultiplicity f x ≤ fiberMultiplicitySum f y := by
  rw [fiberMultiplicitySum_eq_sum hy]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hy.mem_toFinset.2 hx)

/-- The **degree** of a map `f : X → Y` between Riemann surfaces: the supremum of its fibre sums
`TauCeti.RiemannSurface.fiberMultiplicitySum f y`. For `f` holomorphic and constant near no point
of a compact `X`, with `Y` connected, every fibre sum equals the degree
(`TauCeti.RiemannSurface.fiberMultiplicitySum_eq_degree`): the degree is the number of preimages
of any point, counted with local multiplicities. The supremum only avoids choosing a point of
`Y`. Over a disconnected target the degree of such a map is its largest fibre sum
(`TauCeti.RiemannSurface.fiberMultiplicitySum_le_degree`), which still bounds the local
multiplicities (and is multiplicative under composition when the intermediate surface is
connected); the value is junk only when the fibre sums are unbounded. -/
def degree (f : X → Y) : ℕ := ⨆ y, fiberMultiplicitySum f y

theorem degree_def (f : X → Y) : degree f = ⨆ y, fiberMultiplicitySum f y :=
  (rfl)

/-- A map from an empty Riemann surface has degree zero. -/
@[simp]
theorem degree_eq_zero_of_isEmpty [IsEmpty X] (f : X → Y) : degree f = 0 :=
  Nat.eq_zero_of_le_zero (ciSup_le' fun y ↦ by
    simp [fiberMultiplicitySum_def, eq_empty_of_isEmpty])

/-- A constant map has degree zero: every local multiplicity of it vanishes. -/
@[simp]
theorem degree_const (y : Y) : degree (fun _ : X ↦ y) = 0 := by
  have : Nonempty Y := ⟨y⟩
  simp [degree_def, fiberMultiplicitySum_def]

/-- The identity of a nonempty Riemann surface has degree one: each fibre is a single point, of
local multiplicity one. -/
@[simp]
theorem degree_id [Nonempty X] : degree (id : X → X) = 1 := by
  simp [degree_def, fiberMultiplicitySum_def]

/-! ### Finite holomorphic maps -/

/-- A **finite holomorphic map** between Riemann surfaces: a holomorphic map which takes two
distinct values and has finite fibres. It is constant near no point
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.not_eventuallyConst`), so the degree theory of this
file applies to it with no side hypotheses; between compact connected Riemann surfaces every
nonconstant holomorphic map is finite
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable`). -/
structure FiniteHolomorphicMap (X Y : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  /-- The underlying map. -/
  toFun : X → Y
  /-- The map is holomorphic. -/
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  /-- The map takes two distinct values. -/
  nonconstant : ∃ x x', toFun x ≠ toFun x'
  /-- Every fibre of the map is finite. -/
  finite_fiber : ∀ y, (toFun ⁻¹' {y}).Finite

namespace FiniteHolomorphicMap

attribute [coe] toFun

instance : CoeFun (FiniteHolomorphicMap X Y) fun _ ↦ X → Y := ⟨toFun⟩

@[ext]
theorem ext {f g : FiniteHolomorphicMap X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

end FiniteHolomorphicMap

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-! ### Fibre finiteness -/

/-- **Finiteness of compact fibres.** A compact fibre of a map which is holomorphic and constant
near none of its points is finite: each point of the fibre has a neighbourhood containing no other
point of the fibre. -/
theorem finite_preimage_singleton_of_isCompact {y : Y} (hc : IsCompact (f ⁻¹' {y}))
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hne : ∀ x ∈ f ⁻¹' {y}, ¬ EventuallyConst f (𝓝 x)) :
    (f ⁻¹' {y}).Finite := by
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx ↦ ?_)
  obtain ⟨U, hU, -, V, -, hUx, -⟩ :=
    exists_nhds_localMultiplicity_fiber_sum (hf x hx) (hne x hx) univ_mem
  have hfx : f x = y := hx
  rw [hfx] at hUx
  refine ⟨interior U, isOpen_interior, subset_antisymm (fun x' hx' ↦ ?_)
    (singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 hU, hx⟩)⟩
  rw [← hUx]
  exact ⟨hx'.2, interior_subset hx'.1⟩

/-- **Finiteness of fibres.** A holomorphic map from a compact Riemann surface which is constant
near no point has finite fibres. -/
theorem finite_preimage_singleton [CompactSpace X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (y : Y) :
    (f ⁻¹' {y}).Finite :=
  have : T1Space Y := 𝓘(ℂ).t1Space Y
  finite_preimage_singleton_of_isCompact (isClosed_singleton.preimage hf.continuous).isCompact
    (fun _ _ ↦ .of_forall hf) fun x _ ↦ hne x

/-- **Finiteness of the fibres of a proper map.** A proper map which is holomorphic and constant
near no point has finite fibres, since its fibres are compact. -/
theorem finite_preimage_singleton_of_isProperMap (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hp : IsProperMap f) (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (y : Y) :
    (f ⁻¹' {y}).Finite :=
  finite_preimage_singleton_of_isCompact (hp.isCompact_preimage isCompact_singleton)
    (fun _ _ ↦ .of_forall hf) fun x _ ↦ hne x

/-! ### Local constancy of the fibre sum -/

/-- **Local constancy of the fibre sum for a proper map.** For a proper holomorphic map which is
constant near no point, the fibre sum of local multiplicities is the same at every point near `y`
as at `y`. The source need not be compact: for example, the branched covers of a strip by a
punctured surface in the cylindrical formulation of Heegaard Floer homology are proper, and over
the open strip their restriction is a proper map of Riemann surfaces without boundary. -/
theorem eventually_fiberMultiplicitySum_eq_of_isProperMap [T2Space X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (y : Y) :
    ∀ᶠ y' in 𝓝 y, fiberMultiplicitySum f y' = fiberMultiplicitySum f y := by
  have hS : (f ⁻¹' {y}).Finite := finite_preimage_singleton_of_isProperMap hf hp hne y
  -- Pairwise disjoint open neighbourhoods of the finitely many points of the fibre of `y`.
  obtain ⟨O, hO, hOdisj⟩ := hS.t2_separation
  -- The local fibre count at each point of the fibre, inside those neighbourhoods.
  have hloc : ∀ x ∈ f ⁻¹' {y}, ∃ U ∈ 𝓝 x, U ⊆ O x ∧ ∃ V ∈ 𝓝 y, ∀ y' ∈ V,
      (f ⁻¹' {y'} ∩ U).Finite ∧
      (∑ᶠ x' ∈ f ⁻¹' {y'} ∩ U, localMultiplicity f x') = localMultiplicity f x := by
    intro x hx
    have hfx : f x = y := hx
    obtain ⟨U, hU, hUO, V, hV, -, hcount⟩ := exists_nhds_localMultiplicity_fiber_sum
      (.of_forall fun z ↦ hf z) (hne x) ((hO x).2.mem_nhds (hO x).1)
    exact ⟨U, hU, hUO, V, hfx ▸ hV, fun y' hy' ↦ ⟨(hcount y' hy').2.1, (hcount y' hy').2.2⟩⟩
  choose! U hU hUO V hV hcount using hloc
  -- Since `f` is a closed map, the fibres near `y` stay inside the `U x`.
  have hV₀ : ∀ᶠ y' in 𝓝 y, ∀ x' ∈ f ⁻¹' {y'}, x' ∈ ⋃ x ∈ f ⁻¹' {y}, U x :=
    hp.isClosedMap.eventually_nhds_fiber y fun x hx ↦
      Filter.mem_of_superset (hU x hx) fun _ h ↦ mem_iUnion₂.2 ⟨x, hx, h⟩
  filter_upwards [hV₀, (biInter_mem hS).2 hV] with y' hy'₀ hy'V
  have hy'V' : ∀ x ∈ f ⁻¹' {y}, y' ∈ V x := mem_iInter₂.1 hy'V
  -- The fibre of `y'` is the disjoint union of its pieces inside the `U x`.
  have hfib : f ⁻¹' {y'} = ⋃ x ∈ f ⁻¹' {y}, (f ⁻¹' {y'} ∩ U x) := by
    ext x'
    refine ⟨fun hx' ↦ ?_, fun hx' ↦ ?_⟩
    · obtain ⟨x, hx, hx'U⟩ := mem_iUnion₂.1 (hy'₀ x' hx')
      exact mem_iUnion₂.2 ⟨x, hx, hx', hx'U⟩
    · obtain ⟨x, -, hx'⟩ := mem_iUnion₂.1 hx'
      exact hx'.1
  have hdisj : (f ⁻¹' {y}).PairwiseDisjoint fun x ↦ f ⁻¹' {y'} ∩ U x :=
    hOdisj.mono_on fun x hx ↦ inter_subset_right.trans (hUO x hx)
  simp only [fiberMultiplicitySum_def]
  rw [hfib, finsum_mem_biUnion hdisj hS fun x hx ↦ (hcount x hx y' (hy'V' x hx)).1]
  exact finsum_mem_congr rfl fun x hx ↦ (hcount x hx y' (hy'V' x hx)).2

/-- **Local constancy of the fibre sum.** For a holomorphic map from a compact Riemann surface
which is constant near no point, the fibre sum of local multiplicities is the same at every point
near `y` as at `y`. -/
theorem eventually_fiberMultiplicitySum_eq [CompactSpace X] [T2Space X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (y : Y) :
    ∀ᶠ y' in 𝓝 y, fiberMultiplicitySum f y' = fiberMultiplicitySum f y :=
  eventually_fiberMultiplicitySum_eq_of_isProperMap hf hf.continuous.isProperMap hne y

/-- For a proper holomorphic map which is constant near no point, the fibre sum of local
multiplicities is a locally constant function on the target. -/
theorem isLocallyConstant_fiberMultiplicitySum_of_isProperMap [T2Space X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) :
    IsLocallyConstant (fiberMultiplicitySum f) :=
  (IsLocallyConstant.iff_eventually_eq _).2
    (eventually_fiberMultiplicitySum_eq_of_isProperMap hf hp hne)

/-- For a holomorphic map from a compact Riemann surface which is constant near no point, the
fibre sum of local multiplicities is a locally constant function on the target. -/
theorem isLocallyConstant_fiberMultiplicitySum [CompactSpace X] [T2Space X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) :
    IsLocallyConstant (fiberMultiplicitySum f) :=
  isLocallyConstant_fiberMultiplicitySum_of_isProperMap hf hf.continuous.isProperMap hne

/-- **Fibre independence of the degree of a proper map.** For a proper holomorphic map to a
connected Riemann surface which is constant near no point, the number of preimages of any point
counted with local multiplicities is the degree. -/
theorem fiberMultiplicitySum_eq_degree_of_isProperMap [T2Space X] [PreconnectedSpace Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (y : Y) : fiberMultiplicitySum f y = degree f := by
  have h : fiberMultiplicitySum f = fun _ ↦ fiberMultiplicitySum f y :=
    funext fun y' ↦ (isLocallyConstant_fiberMultiplicitySum_of_isProperMap hf hp hne
      ).apply_eq_of_preconnectedSpace y' y
  rw [degree_def, h, ciSup_const (hι := ⟨y⟩)]

/-! ### The degree -/

section Degree

variable [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y]
  (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∀ x, ¬ EventuallyConst f (𝓝 x))
include hf hne

omit [PreconnectedSpace Y] in
/-- The fibre sums of local multiplicities of a holomorphic map from a compact Riemann surface
which is constant near no point are bounded: they are locally constant, vanish off the compact
range of the map, and so take only finitely many values. -/
theorem bddAbove_range_fiberMultiplicitySum : BddAbove (range (fiberMultiplicitySum f)) := by
  have hfin : (range (fiberMultiplicitySum f ∘ f)).Finite :=
    ((isLocallyConstant_fiberMultiplicitySum hf hne).comp_continuous hf.continuous).range_finite
  refine (hfin.insert 0).bddAbove.mono ?_
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    exact Or.inr ⟨x, rfl⟩
  · refine Or.inl ?_
    have hemp : f ⁻¹' {y} = ∅ := preimage_singleton_eq_empty.2 hy
    rw [fiberMultiplicitySum_def, hemp, finsum_mem_empty]

omit [PreconnectedSpace Y] in
/-- Every fibre sum of a holomorphic map from a compact Riemann surface which is constant near no
point is at most the degree. -/
theorem fiberMultiplicitySum_le_degree (y : Y) : fiberMultiplicitySum f y ≤ degree f := by
  rw [degree_def]
  exact le_ciSup (bddAbove_range_fiberMultiplicitySum hf hne) y

omit [PreconnectedSpace Y] in
/-- Some fibre sum of a holomorphic map from a compact Riemann surface to a nonempty target which
is constant near no point equals the degree: the supremum of the bounded fibre sums is attained. -/
theorem exists_fiberMultiplicitySum_eq_degree [Nonempty Y] :
    ∃ y, fiberMultiplicitySum f y = degree f := by
  obtain ⟨y, hy⟩ := Nat.sSup_mem (range_nonempty (fiberMultiplicitySum f))
    (bddAbove_range_fiberMultiplicitySum hf hne)
  exact ⟨y, by rw [degree_def, iSup]; exact hy⟩

/-- **Fibre independence of the degree.** For a holomorphic map from a compact Riemann surface to
a connected Riemann surface which is constant near no point, the number of preimages of any point
counted with local multiplicities is the degree. -/
theorem fiberMultiplicitySum_eq_degree (y : Y) : fiberMultiplicitySum f y = degree f :=
  fiberMultiplicitySum_eq_degree_of_isProperMap hf hf.continuous.isProperMap hne y

omit [PreconnectedSpace Y] in
/-- Every local multiplicity of a holomorphic map from a compact Riemann surface which is constant
near no point is at most the degree. -/
theorem localMultiplicity_le_degree_of_forall_not_eventuallyConst (x : X) :
    localMultiplicity f x ≤ degree f :=
  (localMultiplicity_le_fiberMultiplicitySum (finite_preimage_singleton hf hne (f x)) rfl).trans
    (fiberMultiplicitySum_le_degree hf hne (f x))

omit [PreconnectedSpace Y] in
/-- **Positivity of the degree.** A holomorphic map from a nonempty compact Riemann surface which
is constant near no point has positive degree. -/
theorem degree_pos_of_forall_not_eventuallyConst [Nonempty X] : 0 < degree f :=
  ((localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).2 (hne (Classical.arbitrary X))).trans_le
    (localMultiplicity_le_degree_of_forall_not_eventuallyConst hf hne _)

end Degree

/-! ### Composition -/

variable [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The fibre sum of a composite `g ∘ f` over `z` is the fibre sum of `g` over `z` times the degree
of `f`, for `f` proper and holomorphic to a connected Riemann surface and constant near no point,
and `g` holomorphic. -/
theorem fiberMultiplicitySum_comp_of_isProperMap [IsManifold 𝓘(ℂ) 1 Z] [T2Space X]
    [PreconnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (z : Z) :
    fiberMultiplicitySum (g ∘ f) z = fiberMultiplicitySum g z * degree f := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fiberMultiplicitySum_def, eq_empty_of_isEmpty]
  -- Write both fibre sums as sums of the weight `w` of `g` over `z`, pulled back along `f`.
  let w := (g ⁻¹' {z}).indicator (localMultiplicity g)
  have hcomp : ((g ∘ f) ⁻¹' {z}).indicator (localMultiplicity (g ∘ f)) =
      fun x ↦ localMultiplicity f x * w (f x) := by
    funext x
    by_cases hx : g (f x) = z
    · simp [w, hx, localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall fun y ↦ hg y)
        (.of_forall fun y ↦ hf y), mul_comm]
    · simp [w, hx]
  rw [fiberMultiplicitySum_def, fiberMultiplicitySum_def, finsum_mem_def, finsum_mem_def, hcomp,
    mul_comm]
  by_cases hw : (support w).Finite
  · simpa only [Nat.cast_id] using finsum_localMultiplicity_mul_comp f
      (finite_preimage_singleton_of_isProperMap hf hp hne)
      (fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne) hw
  -- Otherwise both sums have infinite support, since `f` is surjective with positive local
  -- multiplicities.
  have hsupp : support (fun x ↦ localMultiplicity f x * w (f x)) = f ⁻¹' support w := by
    ext x
    simp [((localMultiplicity_pos_iff (.of_forall fun y ↦ hf y)).2 (hne x)).ne']
  rw [finsum_of_infinite_support hw, finsum_of_infinite_support (hsupp ▸ Infinite.preimage hw
    ((surjective_of_isProperMap hf hp hne).range_eq ▸ subset_univ _)), mul_zero]

/-- **Multiplicativity of the degree of a proper map.** For a proper holomorphic map
`f : X → Y` to a connected Riemann surface which is constant near no point and a holomorphic map
`g : Y → Z`, the degree of `g ∘ f` is the product of the degrees. -/
theorem degree_comp_of_isProperMap [IsManifold 𝓘(ℂ) 1 Z] [T2Space X] [PreconnectedSpace Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    degree (g ∘ f) = degree g * degree f := by
  simp_rw [degree_def (g ∘ f), fiberMultiplicitySum_comp_of_isProperMap hf hp hne hg, degree_def g,
    Nat.iSup_mul]

/-- The fibre sum of a composite `g ∘ f` over `z` is the fibre sum of `g` over `z` times the degree
of `f`, for `f` holomorphic from a compact Riemann surface to a connected Riemann surface and
constant near no point, and `g` holomorphic. -/
theorem fiberMultiplicitySum_comp [IsManifold 𝓘(ℂ) 1 Z] [CompactSpace X] [T2Space X] [T2Space Y]
    [PreconnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (z : Z) :
    fiberMultiplicitySum (g ∘ f) z = fiberMultiplicitySum g z * degree f :=
  fiberMultiplicitySum_comp_of_isProperMap hf hf.continuous.isProperMap hne hg z

/-- **Multiplicativity of the degree.** For a holomorphic map `f : X → Y` from a compact Riemann
surface to a connected Riemann surface which is constant near no point and a holomorphic map
`g : Y → Z`, the degree of `g ∘ f` is the product of the degrees. -/
theorem degree_comp_of_forall_not_eventuallyConst [IsManifold 𝓘(ℂ) 1 Z] [CompactSpace X]
    [T2Space X] [T2Space Y] [PreconnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    degree (g ∘ f) = degree g * degree f :=
  degree_comp_of_isProperMap hf hf.continuous.isProperMap hne hg

/-! ### Degree one -/

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- A map from a Riemann surface all of whose fibres are finite is constant near no point, because
neighbourhoods of points of a charted space modelled on `ℂ` are infinite. -/
theorem not_eventuallyConst_of_finite_preimage_singleton (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (x : X) : ¬ EventuallyConst f (𝓝 x) := fun hx ↦ by
  have : Nonempty Y := ⟨f x⟩
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hx
  have := ChartedSpace.t1Space ℂ X
  have := (chartAt ℂ x).nhdsNE_neBot (mem_chart_source ℂ x)
  exact infinite_of_mem_nhds x hc (hfin c)

/-- **Degree one means injective.** A holomorphic map with finite fibres from a nonempty Riemann
surface has degree one exactly when it is injective. -/
theorem degree_eq_one_iff_injective_of_finite_fiber [Nonempty X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) :
    degree f = 1 ↔ Injective f := by
  have hpos (x : X) : 0 < localMultiplicity f x :=
    (localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).2
      (not_eventuallyConst_of_finite_preimage_singleton hfin x)
  refine ⟨fun hd x x' hxx' ↦ ?_, fun hinj ↦ ?_⟩
  · classical
    have hbdd : BddAbove (range (fiberMultiplicitySum f)) := by
      by_contra h
      rw [degree_def, Nat.iSup_of_not_bddAbove h] at hd
      exact zero_ne_one hd
    have hle : fiberMultiplicitySum f (f x) ≤ 1 := hd ▸ le_ciSup hbdd (f x)
    by_contra hne'
    rw [fiberMultiplicitySum_eq_sum (hfin (f x))] at hle
    -- The fibre of `f x` contains the two distinct points `x` and `x'`.
    have hpair : ({x, x'} : Finset X) ⊆ (hfin (f x)).toFinset := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hxx']
    have hsub := Finset.sum_le_sum_of_subset (f := localMultiplicity f) hpair
    rw [Finset.sum_pair hne'] at hsub
    have := hpos x
    have := hpos x'
    omega
  · have hone (x : X) : localMultiplicity f x = 1 :=
      (localMultiplicity_eq_one_iff (.of_forall fun z ↦ hf z)).2 ⟨univ, univ_mem, hinj.injOn⟩
    have hfib (x : X) : f ⁻¹' {f x} = {x} := ext fun x' ↦ ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
    have hle (y : Y) : fiberMultiplicitySum f y ≤ 1 := by
      rw [fiberMultiplicitySum_eq_sum (hfin y), Finset.sum_congr rfl fun x _ ↦ hone x,
        Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_le_one.2 fun a ha b hb ↦ hinj (by simp_all)
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : fiberMultiplicitySum f (f x) = 1 := by
      rw [fiberMultiplicitySum_def, hfib, finsum_mem_singleton, hone]
    exact le_antisymm (ciSup_le' hle) (hx ▸ le_ciSup ⟨1, forall_mem_range.2 hle⟩ (f x))

/-- **Degree one means injective, for a proper map.** A proper holomorphic map from a nonempty
Riemann surface which is constant near no point has degree one exactly when it is injective. -/
theorem degree_eq_one_iff_injective_of_isProperMap [Nonempty X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) : degree f = 1 ↔ Injective f :=
  degree_eq_one_iff_injective_of_finite_fiber hf
    (finite_preimage_singleton_of_isProperMap hf hp hne)

/-- **A proper map of degree one is a biholomorphism.** The biholomorphism, with underlying map
`f`, defined by a proper holomorphic map `f` of degree one to a connected Riemann surface which is
constant near no point. -/
def biholomorphOfDegreeEqOneOfIsProperMap [PreconnectedSpace Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hd : degree f = 1) : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y :=
  have : Nonempty X := not_isEmpty_iff.1 fun _ ↦ by simp at hd
  have hhomeo : IsHomeomorph f :=
    ⟨hf.continuous, isOpenMap_of_forall_not_eventuallyConst hf hne,
      (degree_eq_one_iff_injective_of_isProperMap hf hp hne).1 hd,
      surjective_of_isProperMap hf hp hne⟩
  { toEquiv := (hhomeo.homeomorph f).toEquiv
    contMDiff_toFun := hf.contMDiff
    contMDiff_invFun := (hhomeo.mdifferentiable_symm hf).contMDiff }

@[simp]
theorem coe_biholomorphOfDegreeEqOneOfIsProperMap [PreconnectedSpace Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hd : degree f = 1) :
    ⇑(biholomorphOfDegreeEqOneOfIsProperMap hf hp hne hd) = f :=
  (rfl)

/-! ### The degree of a finite holomorphic map

The results above, restated on `TauCeti.RiemannSurface.FiniteHolomorphicMap` with no side
hypotheses: finiteness of the fibres supplies the pointwise nonconstancy. The
statements about `degree` and `localMultiplicity` keep the names of the theorems they restate and
live in the namespace of that head symbol; the theorems whose head symbol is generic
(`Function.Surjective`, `Filter.EventuallyConst`, the composite) live in the carrier's namespace. -/

section FiniteHolomorphicMap

variable (f : FiniteHolomorphicMap X Y)

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- A finite holomorphic map is constant near no point, its fibres being finite. -/
theorem FiniteHolomorphicMap.not_eventuallyConst (x : X) : ¬ EventuallyConst f (𝓝 x) :=
  not_eventuallyConst_of_finite_preimage_singleton f.finite_fiber x

/-- The local multiplicity of a finite holomorphic map is positive at every point. -/
theorem localMultiplicity_pos (x : X) : 0 < localMultiplicity f x :=
  (localMultiplicity_pos_iff (.of_forall fun z ↦ f.holomorphic z)).2 (f.not_eventuallyConst x)

/-- If a fibre of a proper finite holomorphic map to a connected Riemann surface is a singleton,
its local multiplicity equals the degree. -/
theorem degree_eq_localMultiplicity_of_preimage_eq_singleton_of_isProperMap [T2Space X]
    [PreconnectedSpace Y] (hp : IsProperMap f) {x : X} {y : Y} (hfib : f ⁻¹' {y} = {x}) :
    degree f = localMultiplicity f x := by
  rw [← fiberMultiplicitySum_eq_degree_of_isProperMap f.holomorphic hp f.not_eventuallyConst y,
    fiberMultiplicitySum_def, hfib, finsum_mem_singleton]

/-- A holomorphic map from a compact connected Riemann surface which takes two distinct values is
a finite holomorphic map: its fibres are finite by
`TauCeti.RiemannSurface.finite_preimage_singleton`. -/
def FiniteHolomorphicMap.ofMDifferentiable [CompactSpace X] [PreconnectedSpace X]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∃ x x', f x ≠ f x') :
    FiniteHolomorphicMap X Y where
  toFun := f
  holomorphic := hf
  nonconstant := hne
  finite_fiber :=
    let ⟨_, _, h⟩ := hne
    finite_preimage_singleton hf (not_eventuallyConst_of_ne hf h)

@[simp]
theorem FiniteHolomorphicMap.coe_ofMDifferentiable [CompactSpace X] [PreconnectedSpace X]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∃ x x', f x ≠ f x') :
    ⇑(FiniteHolomorphicMap.ofMDifferentiable hf hne) = f :=
  (rfl)

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- A biholomorphism `ψ : X → Y` of Riemann surfaces, of any smoothness `n ≠ 0`, with `X`
nontrivial is a finite holomorphic map: it is injective, so its fibres have at most one point. Its
local multiplicities and degree are `1` (`Diffeomorph.localMultiplicity_eq_one`,
`Diffeomorph.degree_eq_one`). -/
def _root_.Diffeomorph.toFiniteHolomorphicMap [Nontrivial X] {n : WithTop ℕ∞}
    (ψ : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (hn : n ≠ 0) : FiniteHolomorphicMap X Y where
  toFun := ψ
  holomorphic := ψ.contMDiff.mdifferentiable hn
  nonconstant :=
    let ⟨x, x', h⟩ := exists_pair_ne X
    ⟨x, x', ψ.injective.ne h⟩
  finite_fiber _ := (subsingleton_singleton.preimage ψ.injective).finite

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
@[simp]
theorem _root_.Diffeomorph.coe_toFiniteHolomorphicMap [Nontrivial X] {n : WithTop ℕ∞}
    (ψ : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (hn : n ≠ 0) : ⇑(ψ.toFiniteHolomorphicMap hn) = ψ :=
  (rfl)

/-- A biholomorphism of Riemann surfaces, of any smoothness `n ≠ 0`, has local multiplicity one at
every point, being injective. -/
@[simp]
theorem _root_.Diffeomorph.localMultiplicity_eq_one {n : WithTop ℕ∞} (ψ : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (hn : n ≠ 0) (x : X) : localMultiplicity ψ x = 1 :=
  (localMultiplicity_eq_one_iff (.of_forall fun y ↦ ψ.contMDiff.mdifferentiable hn y)).2
    ⟨univ, univ_mem, ψ.injective.injOn⟩

/-- A biholomorphism of Riemann surfaces, of any smoothness `n ≠ 0`, onto a nonempty surface has
degree one: each fibre is a single point, of local multiplicity one. -/
@[simp]
theorem _root_.Diffeomorph.degree_eq_one [Nonempty Y] {n : WithTop ℕ∞}
    (ψ : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (hn : n ≠ 0) : degree ψ = 1 := by
  have (y : Y) : fiberMultiplicitySum ψ y = 1 := by
    rw [fiberMultiplicitySum_def, show ⇑ψ ⁻¹' {y} = {ψ.symm y} from
      ext fun _ ↦ ψ.toEquiv.eq_symm_apply.symm, finsum_mem_singleton,
      ψ.localMultiplicity_eq_one hn]
  simp_rw [degree_def, this, ciSup_const]

/-- **A finite holomorphic map has degree one exactly when it is injective.** -/
theorem degree_eq_one_iff_injective : degree f = 1 ↔ Injective f :=
  have : Nonempty X := f.nonconstant.nonempty
  degree_eq_one_iff_injective_of_finite_fiber f.holomorphic f.finite_fiber

section Compact

variable [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y]

omit [T2Space X] in
/-- A finite holomorphic map from a compact Riemann surface to a connected Riemann surface is
surjective. -/
theorem FiniteHolomorphicMap.surjective : Surjective f :=
  have : Nonempty X := f.nonconstant.nonempty
  surjective_of_forall_not_eventuallyConst f.holomorphic f.not_eventuallyConst

omit [T2Space X] in
/-- The preconnected codomain of a finite holomorphic map from a compact Riemann surface is
compact, by surjectivity. -/
theorem FiniteHolomorphicMap.compactSpace_codomain (f : FiniteHolomorphicMap X Y) :
    CompactSpace Y :=
  Function.Surjective.compactSpace f.holomorphic.continuous f.surjective

/-- **Fibre independence of the degree**, for a finite holomorphic map from a compact Riemann
surface to a connected Riemann surface: the degree is the sum of the local multiplicities
over any fibre. -/
theorem degree_eq_fiber_sum (y : Y) :
    degree f = ∑ x ∈ (f.finite_fiber y).toFinset, localMultiplicity f x :=
  (fiberMultiplicitySum_eq_degree f.holomorphic f.not_eventuallyConst y).symm.trans
    (fiberMultiplicitySum_eq_sum _)

/-- If a fibre of a finite holomorphic map from a compact Riemann surface to a connected
Riemann surface is a singleton, its local multiplicity equals the degree. -/
theorem degree_eq_localMultiplicity_of_preimage_eq_singleton {x : X} {y : Y}
    (hfib : f ⁻¹' {y} = {x}) : degree f = localMultiplicity f x :=
  degree_eq_localMultiplicity_of_preimage_eq_singleton_of_isProperMap f
    f.holomorphic.continuous.isProperMap hfib

omit [PreconnectedSpace Y] in
/-- Every local multiplicity of a finite holomorphic map from a compact Riemann surface
is at most its degree. -/
theorem localMultiplicity_le_degree (x : X) : localMultiplicity f x ≤ degree f :=
  localMultiplicity_le_degree_of_forall_not_eventuallyConst f.holomorphic f.not_eventuallyConst x

omit [PreconnectedSpace Y] in
/-- **Positivity of the degree** of a finite holomorphic map from a compact Riemann surface. -/
theorem degree_pos : 0 < degree f :=
  have : Nonempty X := f.nonconstant.nonempty
  degree_pos_of_forall_not_eventuallyConst f.holomorphic f.not_eventuallyConst

/-- **A finite holomorphic map with an injective point has degree one.** If a finite holomorphic map
from a compact Riemann surface to a connected one is injective on a neighbourhood of `x`, and no
other point has the image of `x`, then its degree is the local multiplicity at `x`, which is `1`. -/
theorem degree_eq_one_of_injOn {x : X} {t : Set X} (ht : t ∈ 𝓝 x) (hinj : InjOn f t)
    (hfib : ∀ x', f x' = f x → x' = x) : degree f = 1 := by
  have hs : f ⁻¹' {f x} = {x} := by
    ext x'
    exact ⟨hfib x', fun h ↦ h ▸ rfl⟩
  rw [degree_eq_localMultiplicity_of_preimage_eq_singleton f hs]
  exact (localMultiplicity_eq_one_iff (.of_forall fun y ↦ f.holomorphic y)).2 ⟨t, ht, hinj⟩

omit [T2Space X] in
/-- The composite of finite holomorphic maps, for a compact source and a connected
middle surface: the composite takes two distinct values because the first map is surjective, and
its fibres are finite unions of finite fibres. -/
def FiniteHolomorphicMap.comp (g : FiniteHolomorphicMap Y Z) (f : FiniteHolomorphicMap X Y) :
    FiniteHolomorphicMap X Z where
  toFun := g ∘ f
  holomorphic := g.holomorphic.comp f.holomorphic
  nonconstant := by
    obtain ⟨y, y', h⟩ := g.nonconstant
    obtain ⟨x, rfl⟩ := f.surjective y
    obtain ⟨x', rfl⟩ := f.surjective y'
    exact ⟨x, x', h⟩
  finite_fiber z := by
    rw [preimage_comp, ← biUnion_preimage_singleton]
    exact (g.finite_fiber z).biUnion fun y _ ↦ f.finite_fiber y

omit [T2Space X] in
@[simp]
theorem FiniteHolomorphicMap.coe_comp (g : FiniteHolomorphicMap Y Z)
    (f : FiniteHolomorphicMap X Y) : ⇑(g.comp f) = g ∘ f :=
  (rfl)

omit [T2Space X] in
/-- **Multiplicativity of the local multiplicity** for finite holomorphic maps: the local
multiplicity of `g.comp f` at `x` is the product of that of `g` at `f x` and that of `f` at `x`.
The statement for maps, with holomorphy near the two points as hypotheses, is
`TauCeti.RiemannSurface.localMultiplicity_comp_of_eventually_mdifferentiableAt`. -/
theorem localMultiplicity_comp [IsManifold 𝓘(ℂ) 1 Z]
    (g : FiniteHolomorphicMap Y Z) (f : FiniteHolomorphicMap X Y) (x : X) :
    localMultiplicity (g.comp f) x = localMultiplicity g (f x) * localMultiplicity f x :=
  localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall fun y ↦ g.holomorphic y)
    (.of_forall fun y ↦ f.holomorphic y)

/-- **Multiplicativity of the degree** for finite holomorphic maps `f : X → Y` and `g : Y → Z`
with `X` compact and `Y` connected. -/
theorem degree_comp [IsManifold 𝓘(ℂ) 1 Z] (g : FiniteHolomorphicMap Y Z)
    (f : FiniteHolomorphicMap X Y) : degree (g.comp f) = degree g * degree f :=
  degree_comp_of_forall_not_eventuallyConst f.holomorphic f.not_eventuallyConst g.holomorphic

omit [T2Space X] in
/-- **A degree-one map is a biholomorphism**: the biholomorphism, with underlying map `f`, defined
by a finite holomorphic map `f` of degree one from a compact Riemann surface to a connected one. -/
def biholomorphOfDegreeEqOne (f : FiniteHolomorphicMap X Y) (hf : degree f = 1) :
    X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y :=
  biholomorphOfDegreeEqOneOfIsProperMap f.holomorphic f.holomorphic.continuous.isProperMap
    f.not_eventuallyConst hf

omit [T2Space X] in
@[simp]
theorem biholomorphOfDegreeEqOne_toFun (f : FiniteHolomorphicMap X Y) (hf : degree f = 1) :
    ⇑(biholomorphOfDegreeEqOne f hf) = f :=
  (rfl)

end Compact

end FiniteHolomorphicMap

end TauCeti.RiemannSurface

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Short.Basic
public import TauCeti.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Topology.MappingSpace.FreeLoop
public import TauCeti.Topology.Homotopy.Homotopic.With
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Loop length and arclength parametrization

This file defines the length of a free loop as the total variation of its unit-interval
representative and proves that a closed path of finite length can be reparametrized, inside its
free homotopy class, by an `L`-Lipschitz closed path, where `L` is the length of the original
path. The construction uses the cumulative variation function of the path and the factorization of
a bounded-variation curve through its cumulative variation
(`TauCeti.LocallyBoundedVariationOn.exists_lipschitzOnWith_comp_variationOnFromTo_eqOn`).

## Main definitions

* `TauCeti.Manifold.Synge.freeLoopLength`: length of a free loop `C(Circle, M) → ℝ≥0∞` as the
  total variation of its unit-interval representative.
* `TauCeti.Manifold.Synge.closedPathLength`: total variation of a closed unit-interval path.
* `TauCeti.Manifold.Synge.mkLoop`: the free loop associated with a closed unit-interval path.

## Main results

* `TauCeti.Manifold.Synge.exists_lipschitz_reparam_of_finite_length`: a closed path of finite
  length `L` has a reparametrization in the same free homotopy class which is `L`-Lipschitz and
  has length at most `L`.
- `TauCeti.Manifold.Synge.freeLoopLength_eq_closedPathLength`,
  `TauCeti.Manifold.Synge.freeLoopLength_mkLoop`: the two descriptions of the length agree.
-/

public section

open Set Metric Function
open scoped ENNReal NNReal unitInterval Topology

namespace TauCeti.Manifold.Synge

variable {M : Type*} [MetricSpace M]

/-- The length of a closed unit-interval path as its total variation. -/
@[expose] noncomputable def closedPathLength (p : C(I, M)) : ℝ≥0∞ := eVariationOn p univ

/-- The length of a free loop `γ : C(Circle, M)`, as the total variation of the closed path
`γ ∘ unitToCircle : I → M`. -/
@[expose] noncomputable def freeLoopLength (γ : C(Circle, M)) : ℝ≥0∞ :=
  eVariationOn (γ.comp TauCeti.unitToCircle) univ

lemma freeLoopLength_eq_closedPathLength (γ : C(Circle, M)) :
    freeLoopLength γ = closedPathLength (TauCeti.circleMapHomeomorphClosedUnitPath γ).val := by
  rw [freeLoopLength, closedPathLength, TauCeti.coe_circleMapHomeomorphClosedUnitPath]

/-- The free loop associated with a closed unit-interval path. -/
@[expose] noncomputable def mkLoop (p : C(I, M)) (hp : p 0 = p 1) : C(Circle, M) :=
  TauCeti.circleMapHomeomorphClosedUnitPath.symm ⟨p, hp⟩

@[simp] lemma mkLoop_unitToCircle (p : C(I, M)) (hp : p 0 = p 1) (t : I) :
    mkLoop p hp (TauCeti.unitToCircle t) = p t :=
  TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle ⟨p, hp⟩ t

lemma freeLoopLength_mkLoop (p : C(I, M)) (hp : p 0 = p 1) :
    freeLoopLength (mkLoop p hp) = closedPathLength p := by
  rw [freeLoopLength, closedPathLength]
  congr 1
  ext t
  exact mkLoop_unitToCircle p hp t

/-- The closed path `p` read as a loop at its base point `p 0` agrees with `mkLoop p hp` as a map
out of the circle. -/
lemma pathToCircle_eq_mkLoop {p : C(I, M)} (hp : p 0 = p 1) :
    ({ toContinuousMap := p, source' := rfl, target' := hp.symm } : Path (p 0) (p 0)).toCircle =
      mkLoop p hp := by
  apply ContinuousMap.ext_unitToCircle
  intro t
  simp [Path.toCircle_unitToCircle, mkLoop_unitToCircle]

/-- The cumulative variation of a finite-length path at `1` equals its total length. -/
private lemma variationOnFromTo_one {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) :
    variationOnFromTo p univ 0 1 = (eVariationOn p univ).toReal := by
  have hIcc : (Icc (0 : I) 1) = univ := by
    ext t
    simp only [mem_Icc, mem_univ, iff_true]
    exact ⟨t.property.1, t.property.2⟩
  have h01 : (0 : I) ≤ 1 := by simp
  have htop : eVariationOn p univ ≠ ⊤ := ne_of_lt hfin
  have hL : eVariationOn p univ = ENNReal.ofReal (eVariationOn p univ).toReal :=
    (ENNReal.ofReal_toReal htop).symm
  rw [variationOnFromTo.eq_of_le p univ h01, hIcc, inter_univ, hL,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- The cumulative variation of a finite-length path is continuous on the unit interval. -/
private lemma continuous_variationOnFromTo {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) :
    Continuous (variationOnFromTo p univ 0) := by
  let v : I → ℝ := variationOnFromTo p univ 0
  change Continuous v
  have hIcc : (Icc (0 : I) 1) = univ := by
    ext t
    simp only [mem_Icc, mem_univ, iff_true]
    exact ⟨t.property.1, t.property.2⟩
  have htop : eVariationOn p univ ≠ ⊤ := ne_of_lt hfin
  have hbv : BoundedVariationOn p univ := htop
  have hlbv : LocallyBoundedVariationOn p univ := hbv.locallyBoundedVariationOn
  have hvcont : ContinuousOn v (Icc (0 : I) 1) :=
    hlbv.continuousOn_variationOnFromTo_Icc (f := p) (s := univ) (a := 0) (c := 0) (d := 1)
      (mem_univ 0) (subset_univ _) (p.continuous.continuousOn.mono (subset_univ _))
  rw [← continuousOn_univ, ← hIcc]
  exact hvcont

/-- The cumulative variation of a finite-length path takes values between zero and its total
length. -/
private lemma variationOnFromTo_mem_Icc {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) (t : I) :
    variationOnFromTo p univ 0 t ∈ Icc 0 (eVariationOn p univ).toReal := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  change v t ∈ Icc 0 L
  have htop : eVariationOn p univ ≠ ⊤ := ne_of_lt hfin
  have hbv : BoundedVariationOn p univ := htop
  have hlbv : LocallyBoundedVariationOn p univ := hbv.locallyBoundedVariationOn
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_one hfin
  have hvmono : MonotoneOn v univ := variationOnFromTo.monotoneOn hlbv (mem_univ 0)
  constructor
  · calc (0 : ℝ) = v 0 := hv0.symm
      _ ≤ v t := hvmono (mem_univ 0) (mem_univ t) (by
          change (0 : ℝ) ≤ (t : ℝ); exact t.property.1)
  · calc v t ≤ v 1 := hvmono (mem_univ t) (mem_univ 1) (by
          change (t : ℝ) ≤ (1 : ℝ); exact t.property.2)
      _ = L := hv1

/-- The range of the cumulative variation of a finite-length path is the interval from zero to
its total length. -/
private lemma variationOnFromTo_image_eq_Icc {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) :
    variationOnFromTo p univ 0 '' univ = Icc 0 (eVariationOn p univ).toReal := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  change v '' univ = Icc 0 L
  have hIcc : (Icc (0 : I) 1) = univ := by
    ext t
    simp only [mem_Icc, mem_univ, iff_true]
    exact ⟨t.property.1, t.property.2⟩
  have h01 : (0 : I) ≤ 1 := by simp
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_one hfin
  have hvcont : ContinuousOn v (Icc (0 : I) 1) :=
    (continuous_variationOnFromTo hfin).continuousOn
  have hv_mem : ∀ t, v t ∈ Icc 0 L := fun t => variationOnFromTo_mem_Icc hfin t
  apply Set.Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    exact hv_mem t
  · intro u hu
    have hsub : Icc (v 0) (v 1) ⊆ v '' Icc (0 : I) 1 :=
      intermediate_value_Icc h01 hvcont
    rw [hv0, hv1] at hsub
    have := hsub hu
    rwa [hIcc] at this

/-- A finite-length path factors through its cumulative variation by a `1`-Lipschitz map. -/
private lemma exists_lipschitz_factor {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) :
    ∃ g : ℝ → M,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal) ∧
      g 0 = p 0 ∧ g (eVariationOn p univ).toReal = p 1 ∧
      ∀ t : I, g (variationOnFromTo p univ 0 t) = p t := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  have htop : eVariationOn p univ ≠ ⊤ := ne_of_lt hfin
  have hbv : BoundedVariationOn p univ := htop
  have hlbv : LocallyBoundedVariationOn p univ := hbv.locallyBoundedVariationOn
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_one hfin
  have hv_image : v '' univ = Icc 0 L := variationOnFromTo_image_eq_Icc hfin
  obtain ⟨g, hgLip, hgEq⟩ :=
    hlbv.exists_lipschitzOnWith_comp_variationOnFromTo_eqOn (f := p) (s := univ) (a := 0)
      (mem_univ 0)
  have hgLip' : LipschitzOnWith 1 g (Icc 0 L) := by
    rw [← hv_image]
    exact hgLip
  have hg0 : g 0 = p 0 := by
    have h := hgEq (mem_univ (0 : I))
    simpa [v, hv0] using h
  have hgL : g L = p 1 := by
    have h := hgEq (mem_univ (1 : I))
    simpa [v, hv1] using h
  refine ⟨g, hgLip', hg0, hgL, ?_⟩
  intro t
  exact hgEq (mem_univ t)

/-- Given a `1`-Lipschitz factor of a closed path through its cumulative variation, scaling the
factor by the length yields an `L`-Lipschitz closed reparametrization. -/
private lemma exists_lipschitz_reparam_of_factor {p : C(I, M)} (hp : p 0 = p 1)
    {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal))
    (hg0 : g 0 = p 0) (hgL : g (eVariationOn p univ).toReal = p 1) :
    ∃ q : C(I, M), ∃ _hq : q 0 = q 1,
      LipschitzOnWith (NNReal.mk (eVariationOn p univ).toReal ENNReal.toReal_nonneg) q univ ∧
      (∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) := by
  let L : ℝ := (eVariationOn p univ).toReal
  let Lnn : ℝ≥0 := NNReal.mk L ENNReal.toReal_nonneg
  have hLnonneg : 0 ≤ L := ENNReal.toReal_nonneg
  let qfun : I → M := fun t => g (L * (t : ℝ))
  have hq_lip : LipschitzOnWith Lnn qfun univ := by
    have hscale : LipschitzOnWith Lnn (fun t : I => L * (t : ℝ)) univ := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s _ t _
      change |L * (s : ℝ) - L * (t : ℝ)| ≤ (Lnn : ℝ) * |(s : ℝ) - (t : ℝ)|
      rw [← mul_sub, abs_mul, abs_of_nonneg hLnonneg]
      rfl
    have hmaps : MapsTo (fun t : I => L * (t : ℝ)) univ (Icc 0 L) := by
      intro t _
      constructor
      · nlinarith [t.property.1, hLnonneg]
      · nlinarith [t.property.2, hLnonneg]
    have hcomp := hgLip.comp hscale hmaps
    simpa only [qfun, Function.comp_def, one_mul] using hcomp
  have hq_cont : Continuous qfun := by
    rw [← continuousOn_univ]
    exact hq_lip.continuousOn
  let q : C(I, M) := ⟨qfun, hq_cont⟩
  have hq_closed : q 0 = q 1 := by
    change g (L * ((0 : I) : ℝ)) = g (L * ((1 : I) : ℝ))
    simp only [Set.Icc.coe_zero, mul_zero, Set.Icc.coe_one, mul_one]
    rw [hg0, hgL, hp]
  refine ⟨q, hq_closed, hq_lip, ?_⟩
  intro t
  change g (L * (t : ℝ)) = g (L * (t : ℝ))
  rfl

/-- The affine interpolation between the reparametrization and the original path, read through
the cumulative variation factor, is continuous. -/
private lemma continuous_homotopyFun {p : C(I, M)} (hfin : eVariationOn p univ < ⊤)
    {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal)) :
    Continuous fun z : I × I =>
      g ((1 - (z.1 : ℝ)) * ((eVariationOn p univ).toReal * (z.2 : ℝ)) +
        (z.1 : ℝ) * variationOnFromTo p univ 0 z.2) := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  change Continuous fun z : I × I =>
    g ((1 - (z.1 : ℝ)) * (L * (z.2 : ℝ)) + (z.1 : ℝ) * v z.2)
  have hAcont : Continuous fun z : I × I =>
      (1 - (z.1 : ℝ)) * (L * (z.2 : ℝ)) + (z.1 : ℝ) * v z.2 := by
    have : Continuous v := continuous_variationOnFromTo hfin
    fun_prop
  have hAmaps : ∀ z : I × I,
      (1 - (z.1 : ℝ)) * (L * (z.2 : ℝ)) + (z.1 : ℝ) * v z.2 ∈ Icc 0 L := by
    rintro ⟨s, t⟩
    have hs0 : 0 ≤ (s : ℝ) := s.property.1
    have hs1 : (s : ℝ) ≤ 1 := s.property.2
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hLnonneg : 0 ≤ L := ENNReal.toReal_nonneg
    have hvt : v t ∈ Icc 0 L := variationOnFromTo_mem_Icc hfin t
    have hLt0 : 0 ≤ L * (t : ℝ) := mul_nonneg hLnonneg ht0
    have hLt1 : L * (t : ℝ) ≤ L := by nlinarith [hLnonneg, ht0, ht1]
    constructor <;> nlinarith [hLt0, hLt1, hvt.1, hvt.2, hs0, hs1]
  have hHcont : Continuous fun z : I × I =>
      g ((1 - (z.1 : ℝ)) * (L * (z.2 : ℝ)) + (z.1 : ℝ) * v z.2) := by
    have h := hgLip.continuousOn.comp_continuous hAcont hAmaps
    simpa [Function.comp_def] using h
  exact hHcont

/-- The reparametrization built from an arclength factor is homotopic to the original closed path
through closed paths. -/
private lemma homotopicWith_of_factor {p : C(I, M)} (hp : p 0 = p 1)
    (hfin : eVariationOn p univ < ⊤) {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal))
    (hg0 : g 0 = p 0) (hgL : g (eVariationOn p univ).toReal = p 1)
    (hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t)
    (q : C(I, M))
    (hq_eq : ∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) :
    q.HomotopicWith p (fun r : C(I, M) => r 0 = r 1) := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  have hgL' : g L = p 1 := hgL
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_one hfin
  let Hfun : I × I → M :=
    fun z => g ((1 - (z.1 : ℝ)) * (L * (z.2 : ℝ)) + (z.1 : ℝ) * v z.2)
  have hHcont : Continuous Hfun := continuous_homotopyFun hfin hgLip
  have hH0 : ∀ s : I, Hfun (s, 0) = p 0 := by
    intro s
    change g ((1 - (s : ℝ)) * (L * ((0 : I) : ℝ)) + (s : ℝ) * v 0) = p 0
    have hzero : (1 - (s : ℝ)) * (L * ((0 : I) : ℝ)) + (s : ℝ) * v 0 = 0 := by
      rw [hv0, Set.Icc.coe_zero]
      ring
    rw [hzero, hg0]
  have hH1 : ∀ s : I, Hfun (s, 1) = p 1 := by
    intro s
    change g ((1 - (s : ℝ)) * (L * ((1 : I) : ℝ)) + (s : ℝ) * v 1) = p 1
    have hone : (1 - (s : ℝ)) * (L * ((1 : I) : ℝ)) + (s : ℝ) * v 1 = L := by
      rw [hv1, Set.Icc.coe_one, mul_one]
      ring
    rw [hone, hgL']
  have hH_zero : ∀ t : I, Hfun (0, t) = q t := by
    intro t
    change g ((1 - ((0 : I) : ℝ)) * (L * (t : ℝ)) + ((0 : I) : ℝ) * v t) = q t
    rw [hq_eq t]
    simp [L]
  have hH_one : ∀ t : I, Hfun (1, t) = p t := by
    intro t
    change g ((1 - ((1 : I) : ℝ)) * (L * (t : ℝ)) + ((1 : I) : ℝ) * v t) = p t
    simpa using hgEq t
  refine ⟨{
    toFun := Hfun
    continuous_toFun := hHcont
    map_zero_left := hH_zero
    map_one_left := hH_one
    prop' := fun s => by
      change Hfun (s, 0) = Hfun (s, 1)
      rw [hH0 s, hH1 s, hp] }⟩

/-- **Arclength reparametrization.** A closed unit-interval path `p` of finite total variation `L`
has a closed reparametrization `q`, in the same free homotopy class, which is `L`-Lipschitz and has
total variation at most `L`. -/
theorem exists_lipschitz_reparam_of_finite_length {p : C(I, M)} (hp : p 0 = p 1)
    (hfin : eVariationOn p univ < ⊤) :
    ∃ q : C(I, M), ∃ hq : q 0 = q 1,
      eVariationOn q univ ≤ eVariationOn p univ ∧
      LipschitzOnWith
        (NNReal.mk (eVariationOn p univ).toReal ENNReal.toReal_nonneg) q univ ∧
      Joined (mkLoop q hq) (mkLoop p hp) := by
  obtain ⟨g, hgLip, hg0, hgL, hgEq⟩ := exists_lipschitz_factor hfin
  obtain ⟨q, hq_closed, hq_lip, hq_eq⟩ :=
    exists_lipschitz_reparam_of_factor hp hgLip hg0 hgL
  have hhom := homotopicWith_of_factor hp hfin hgLip hg0 hgL hgEq q hq_eq
  have hjoined : Joined (mkLoop q hq_closed) (mkLoop p hp) := by
    have h := (Path.joined_toCircle_iff_homotopicWith
      ({ toContinuousMap := q, source' := rfl, target' := hq_closed.symm } : Path (q 0) (q 0))
      ({ toContinuousMap := p, source' := rfl, target' := hp.symm } : Path (p 0) (p 0))).mpr hhom
    rwa [pathToCircle_eq_mkLoop hq_closed, pathToCircle_eq_mkLoop hp] at h
  refine ⟨q, hq_closed, ?_, hq_lip, hjoined⟩
  have hle : eVariationOn q univ ≤
      (NNReal.mk (eVariationOn p univ).toReal ENNReal.toReal_nonneg : ℝ≥0∞) :=
    LipschitzOnWith.eVariationOn_unitInterval_le (f := q) hq_lip
  have hLnn : (NNReal.mk (eVariationOn p univ).toReal ENNReal.toReal_nonneg : ℝ≥0∞) =
      eVariationOn p univ := by
    calc (NNReal.mk (eVariationOn p univ).toReal ENNReal.toReal_nonneg : ℝ≥0∞)
        = ENNReal.ofReal (eVariationOn p univ).toReal := ENNReal.coe_nnreal_eq _
      _ = eVariationOn p univ := ENNReal.ofReal_toReal (ne_of_lt hfin)
  rwa [hLnn] at hle

end TauCeti.Manifold.Synge

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.LineBundle.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.PointTwist
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.Sections
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.MeromorphicSection
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Functor
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Section.Meromorphic
import TauCeti.Topology.Sheaves.GlobalSections

/-!
# Meromorphic sections and the degree of a holomorphic line bundle

Let `L` be a holomorphic line bundle on a compact connected Hausdorff Riemann surface `X`. This file
shows that `L` has a meromorphic section with a divisor, so that its sheaf of holomorphic sections
is a divisor sheaf `𝒪_D`, and that the degree of `D` depends only on `L`.

A section `s` of `L` is *meromorphic* when its coordinate in the trivialization of `L` at each
point `x` is meromorphic at `x`. If this coordinate has finite order at one point, then it has
finite order everywhere, and the orders vanish off a finite set
(`TauCeti.RiemannSurface.exists_meromorphicOrderAt_trivializationAt_eq`), so they are the
coefficients of a divisor `D`, the divisor of `s`. Indeed the points of order `⊤` are those near
which `s` vanishes; they form a clopen set, and near a point of finite order `s` is holomorphic and
nonzero off that point, so of order `0`.

The point-twist staircase gives `L` a nonzero holomorphic section over the complement of a point
`p` which is meromorphic at `p`
(`TauCeti.RiemannSurface.exists_ne_zero_meromorphicAt_trivializationAt`).
Extended by zero at `p`, it is a meromorphic section with a divisor
(`TauCeti.RiemannSurface.exists_section_meromorphicOrderAt_trivializationAt_eq`), and division by it
identifies `𝒪(L) ≅ 𝒪_D` (`TauCeti.RiemannSurface.exists_divisorSheaf_iso`,
through `TauCeti.RiemannSurface.holomorphicSectionSheafIsoDivisorSheaf`).

Divisors with isomorphic divisor sheaves have the same degree
(`TauCeti.RiemannSurface.degree_eq_of_divisorSheaf_iso`). So the **degree** of `L`
(`TauCeti.RiemannSurface.lineBundleDegree`), the degree of any divisor `D` with `𝒪(L) ≅ 𝒪_D`, is
well defined (`TauCeti.RiemannSurface.lineBundleDegree_eq`); in particular it is the degree of the
divisor of every meromorphic section of `L`
(`TauCeti.RiemannSurface.lineBundleDegree_eq_degree_of_meromorphicOrderAt_eq`). Riemann–Roch for
divisor sheaves becomes Riemann–Roch for line bundles,
`h⁰(L) - h¹(L) = deg L + 1 - g_an`
(`TauCeti.RiemannSurface.finrank_holomorphicSectionSheaf_euler_characteristic`), and each point
twist raises the degree by one (`TauCeti.RiemannSurface.lineBundleDegree_iteratedPointTwist`).
The degree depends only on the sheaf of holomorphic sections
(`TauCeti.RiemannSurface.lineBundleDegree_congr`), so the cancellation `L(-p)(p) ≅ L` shows that
each negative point twist lowers it by one: `deg L(-p) = deg L - 1`
(`TauCeti.RiemannSurface.lineBundleDegree_negPointTwist`), and twisting negatively at the points
`p₀, …, pₖ`, repetitions allowed, gives `deg L(-p₀ - ⋯ - pₖ) = deg L - (k + 1)`
(`TauCeti.RiemannSurface.lineBundleDegree_iteratedNegPointTwist`).
The vanishing theorems for divisor sheaves become vanishing theorems for line bundles: `h⁰(L) = 0`
when `deg L < 0`
(`TauCeti.RiemannSurface.finrank_holomorphicSectionSheaf_eq_zero_of_lineBundleDegree_neg`), and
`H¹(X, L) = 0` when `deg L > 2 g_an - 2`
(`TauCeti.RiemannSurface.subsingleton_holomorphicSectionCechCohomology_one_of_lineBundleDegree_gt`).

## Main declarations

* `TauCeti.RiemannSurface.exists_meromorphicOrderAt_trivializationAt_eq`: the orders of a
  meromorphic section, finite at one point, form a divisor.
* `TauCeti.RiemannSurface.exists_section_meromorphicOrderAt_trivializationAt_eq`: every
  holomorphic line bundle has a meromorphic section with a divisor.
* `TauCeti.RiemannSurface.exists_divisorSheaf_iso`: `𝒪(L) ≅ 𝒪_D` for some divisor `D`.
* `TauCeti.RiemannSurface.lineBundleDegree`: the degree of a holomorphic line bundle, with
  `TauCeti.RiemannSurface.lineBundleDegree_eq`; line bundles with isomorphic sheaves of holomorphic
  sections have the same degree (`TauCeti.RiemannSurface.lineBundleDegree_congr`).
* `TauCeti.RiemannSurface.finrank_holomorphicSectionSheaf_euler_characteristic`: Riemann–Roch
  for holomorphic line bundles.
* `TauCeti.RiemannSurface.lineBundleDegree_iteratedPointTwist`: `deg L((n + 1) p) = deg L + n + 1`.
* `TauCeti.RiemannSurface.lineBundleDegree_negPointTwist` and
  `TauCeti.RiemannSurface.lineBundleDegree_iteratedNegPointTwist`: `deg L(-p) = deg L - 1`, and
  `deg L(-p₀ - ⋯ - pₖ) = deg L - (k + 1)`.
* `TauCeti.RiemannSurface.finrank_holomorphicSectionSheaf_eq_zero_of_lineBundleDegree_neg` and
  `TauCeti.RiemannSurface.subsingleton_holomorphicSectionCechCohomology_one_of_lineBundleDegree_gt`:
  vanishing of `H⁰(X, L)` in negative degree and of `H¹(X, L)` in degree above `2 g_an - 2`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16, 29.
-/

public noncomputable section

open Bundle CategoryTheory Filter Module Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

open _root_.TauCeti.AlgebraicGeometry (WeilDivisor)
open holomorphicSectionSheaf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {L : X → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle ℂ L] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [VectorBundle ℂ ℂ L]
  [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)]

/-! ### The divisor of a meromorphic section -/

/-- **The divisor of a meromorphic section.** On a compact connected Riemann surface, let `s` be a
section of a holomorphic line bundle `L` whose coordinate in the trivialization at each point `x`
is meromorphic at `x`. If this coordinate has finite order at one point, then the orders at all
points are the coefficients of a divisor `D`. -/
theorem exists_meromorphicOrderAt_trivializationAt_eq [CompactSpace X] [PreconnectedSpace X]
    {s : ∀ x, L x} (hs : ∀ x, MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
    {x₀ : X} (h₀ : meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x₀ ⟨z, s z⟩).2) x₀ ≠ ⊤) :
    ∃ D : WeilDivisor X,
      ∀ x, meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = D x := by
  have : PerfectSpace X := ChartedSpace.perfectSpace (H := ℂ)
  have : T1Space X := 𝓘(ℂ).t1Space X
  set o : X → WithTop ℤ :=
    fun x ↦ meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x
  -- near a point of finite order, `s` is holomorphic and nonzero off that point, so of order `0`
  have hzero (x : X) (hx : o x ≠ ⊤) : ∀ᶠ y in 𝓝[≠] x, o y = 0 := by
    filter_upwards [eventually_ne_zero_of_meromorphicOrderAt_ne_top (hs x) hx,
      eventually_contMDiffAt_mk_of_meromorphicAt (hs x)] with y hy hc
    exact meromorphicOrderAt_trivializationAt_eq_zero hc.continuousAt hy
  -- the points of order `⊤`, near which `s` vanishes, form a clopen set
  have hclopen : IsClopen {x | o x = ⊤} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_),
      isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
    · rw [← nhdsNE_sup_pure x, mem_sup]
      exact ⟨(hzero x hx).mono fun y hy ↦ by simp [hy], hx⟩
    · rw [← nhdsNE_sup_pure x, mem_sup]
      refine ⟨?_, hx⟩
      have h := meromorphicOrderAt_trivializationAt_eq_top_iff.1 hx
      rw [← eventually_nhdsNE_eventually_nhds_iff] at h
      filter_upwards [h] with y hy
      exact meromorphicOrderAt_trivializationAt_eq_top_iff.2 (nhdsWithin_le_nhds hy)
  have hfin (x : X) : o x ≠ ⊤ := by
    rcases isClopen_iff.1 hclopen with h | h
    · exact fun hx ↦ eq_empty_iff_forall_notMem.1 h x hx
    · exact absurd (eq_univ_iff_forall.1 h x₀) h₀
  -- by compactness, the orders vanish off a finite set
  have hsupp : (Function.support fun x ↦ (o x).untop (hfin x)).Finite := by
    have h : {x | o x = 0} ∈ Filter.cofinite :=
      cofinite_le_codiscrete (mem_codiscrete_iff_forall_mem_nhdsNE.2 fun x ↦ hzero x (hfin x))
    refine (Filter.mem_cofinite.1 h).subset fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq, WithTop.untop_eq_iff, WithTop.coe_zero] at hx
    exact hx
  exact ⟨Finsupp.ofSupportFinite _ hsupp, fun x ↦ by
    rw [Finsupp.ofSupportFinite_coe, WithTop.coe_untop]⟩

/-- **A holomorphic line bundle has a meromorphic section.** On a compact connected Hausdorff
Riemann surface, every holomorphic line bundle `L` has a section `s` whose coordinate in the
trivialization at each point `x` is meromorphic at `x`, with orders the coefficients of a
divisor `D`, the divisor of `s`. -/
theorem exists_section_meromorphicOrderAt_trivializationAt_eq [CompactSpace X] [T2Space X]
    [ConnectedSpace X] :
    ∃ (s : ∀ x, L x) (D : WeilDivisor X),
      (∀ x, MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x) ∧
        ∀ x, meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = D x := by
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  obtain ⟨t, ht, hp⟩ := exists_ne_zero_meromorphicAt_trivializationAt (F := ℂ) (V := L) p
  -- `t`, extended by zero at `p`, is holomorphic off `p`
  have hhol (x : X) (hx : x ≠ p) : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun z ↦ TotalSpace.mk' ℂ z (extendSectionByZero ⇑t z)) x :=
    (contMDiff_mk_iff_extendSection _).1 (contMDiff t) ⟨x, hx⟩
  have hs (x : X) : MeromorphicAt
      (fun z ↦ (trivializationAt ℂ L x ⟨z, extendSectionByZero ⇑t z⟩).2) x := by
    by_cases hx : x = p
    · exact hx ▸ hp
    · refine meromorphicAt_of_eventually_mdifferentiableAt ?_
      filter_upwards [isOpen_ne.mem_nhds hx, (trivializationAt ℂ L x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℂ L x)] with z hz hzb
      exact (((trivializationAt ℂ L x).contMDiffAt_section_iff hzb).1
        (hhol z hz)).mdifferentiableAt (by simp)
  -- it is nonzero at some point off `p`, where it has order `0`
  obtain ⟨z, hz⟩ : ∃ z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens X), t z ≠ 0 := by
    by_contra! h
    exact ht (holomorphicSectionSheaf.ext fun z ↦
      (h z).trans (holomorphicSectionSheaf.zero_apply _).symm)
  obtain ⟨D, hD⟩ := exists_meromorphicOrderAt_trivializationAt_eq hs (x₀ := z) <| by
    rw [meromorphicOrderAt_trivializationAt_eq_zero (hhol z z.property).continuousAt
      (by rwa [extendSectionByZero_apply_coe])]
    exact WithTop.zero_ne_top
  exact ⟨_, D, hs, hD⟩

/-- **A holomorphic line bundle is a divisor sheaf.** On a compact connected Hausdorff Riemann
surface, the sheaf of holomorphic sections of every holomorphic line bundle `L` is isomorphic to
the divisor sheaf `𝒪_D` of some divisor `D`: the divisor of a meromorphic section of `L`. -/
theorem exists_divisorSheaf_iso [CompactSpace X] [T2Space X] [ConnectedSpace X] :
    ∃ D : WeilDivisor X, Nonempty (holomorphicSectionSheaf 𝓘(ℂ) ℂ L ≅ divisorSheaf D) := by
  obtain ⟨s, D, hs, hD⟩ := exists_section_meromorphicOrderAt_trivializationAt_eq (L := L)
  exact ⟨D, ⟨holomorphicSectionSheafIsoDivisorSheaf s hs hD⟩⟩

/-! ### The degree of a line bundle -/

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

variable (L) in
/-- The **degree** of a holomorphic line bundle `L` on a compact connected Hausdorff Riemann
surface: the degree of a divisor `D` with `𝒪(L) ≅ 𝒪_D`, for instance the divisor of a meromorphic
section of `L`. Every such divisor has this degree (`TauCeti.RiemannSurface.lineBundleDegree_eq`).
-/
def lineBundleDegree : ℤ :=
  WeilDivisor.degree (exists_divisorSheaf_iso (L := L)).choose

/-- Every divisor `D` with `𝒪(L) ≅ 𝒪_D` has the degree of `L`. -/
theorem lineBundleDegree_eq {D : WeilDivisor X}
    (e : holomorphicSectionSheaf 𝓘(ℂ) ℂ L ≅ divisorSheaf D) :
    lineBundleDegree L = WeilDivisor.degree D :=
  degree_eq_of_divisorSheaf_iso ((exists_divisorSheaf_iso (L := L)).choose_spec.some.symm ≪≫ e)

/-- **The degree depends only on the sheaf of holomorphic sections.** Two holomorphic line bundles
whose sheaves of holomorphic sections are isomorphic have the same degree. -/
theorem lineBundleDegree_congr {L' : X → Type} [TopologicalSpace (TotalSpace ℂ L')]
    [∀ x, TopologicalSpace (L' x)] [FiberBundle ℂ L'] [∀ x, AddCommGroup (L' x)]
    [∀ x, Module ℂ (L' x)] [VectorBundle ℂ ℂ L'] [ContMDiffVectorBundle ω ℂ L' 𝓘(ℂ)]
    (e : holomorphicSectionSheaf 𝓘(ℂ) ℂ L ≅ holomorphicSectionSheaf 𝓘(ℂ) ℂ L') :
    lineBundleDegree L = lineBundleDegree L' := by
  obtain ⟨D, ⟨e'⟩⟩ := exists_divisorSheaf_iso (L := L')
  rw [lineBundleDegree_eq (e ≪≫ e'), lineBundleDegree_eq e']

variable (X) in
/-- The trivial holomorphic line bundle has degree zero. -/
@[simp]
theorem lineBundleDegree_trivial : lineBundleDegree (Trivial X ℂ) = 0 := by
  rw [lineBundleDegree_eq
    (holomorphicSectionSheaf.trivialIso 𝓘(ℂ) X ≪≫ (divisorSheafZeroIso X).symm), map_zero]

/-- **The degree of a line bundle is the degree of the divisor of any meromorphic section.** If
the coordinate of a section `s` of `L` in the trivialization at each point `x` is meromorphic at
`x`, of order `D x` for a divisor `D`, then `deg L = deg D`. -/
theorem lineBundleDegree_eq_degree_of_meromorphicOrderAt_eq {s : ∀ x, L x} {D : WeilDivisor X}
    (hs : ∀ x, MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
    (hD : ∀ x, meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = D x) :
    lineBundleDegree L = WeilDivisor.degree D :=
  lineBundleDegree_eq (holomorphicSectionSheafIsoDivisorSheaf s hs hD)

variable (L) in
/-- **Riemann–Roch for holomorphic line bundles.** On a compact connected Hausdorff Riemann
surface, every holomorphic line bundle `L` satisfies `h⁰(L) - h¹(L) = deg L + 1 - g_an`. -/
theorem finrank_holomorphicSectionSheaf_euler_characteristic :
    (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1) =
      lineBundleDegree L + 1 - analyticGenus X := by
  obtain ⟨D, ⟨e⟩⟩ := exists_divisorSheaf_iso (L := L)
  rw [Topology.finrank_obj_top_eq_of_iso e, Topology.finrank_cechCohomology_eq_of_iso e,
    lineBundleDegree_eq e]
  exact finrank_divisorSheaf_euler_characteristic D

/-- **A line bundle of negative degree has no nonzero holomorphic sections.** On a compact
connected Hausdorff Riemann surface, `h⁰(L) = 0` when `deg L < 0`. -/
theorem finrank_holomorphicSectionSheaf_eq_zero_of_lineBundleDegree_neg
    (hL : lineBundleDegree L < 0) :
    finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op ⊤)) = 0 := by
  obtain ⟨D, ⟨e⟩⟩ := exists_divisorSheaf_iso (L := L)
  rw [Topology.finrank_obj_top_eq_of_iso e]
  exact finrank_divisorSheaf_eq_zero_of_degree_neg (lineBundleDegree_eq e ▸ hL)

/-- **A line bundle of degree above `2 g_an - 2` has no first cohomology.** On a compact connected
Hausdorff Riemann surface, `H¹(X, L) = 0` when `deg L > 2 g_an - 2`. -/
theorem subsingleton_holomorphicSectionCechCohomology_one_of_lineBundleDegree_gt
    (hL : 2 * (analyticGenus X : ℤ) - 2 < lineBundleDegree L) :
    Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1) := by
  obtain ⟨D, ⟨e⟩⟩ := exists_divisorSheaf_iso (L := L)
  have := subsingleton_divisorCechCohomology_one_of_degree_gt (lineBundleDegree_eq e ▸ hL)
  exact Module.finrank_zero_iff.1 ((Topology.finrank_cechCohomology_eq_of_iso e 1).trans
    (Module.finrank_zero_iff.2 this))

local instance instIsManifoldAnalyticMeromorphicSection : IsManifold 𝓘(ℂ) ω X :=
  IsManifold.of_ne_zero ω one_ne_zero inferInstance

/-- Twisting a holomorphic line bundle `n + 1` times at a point raises its degree by `n + 1`:
`deg L((n + 1) p) = deg L + n + 1`. -/
@[simp]
theorem lineBundleDegree_iteratedPointTwist (p : X) (n : ℕ) :
    lineBundleDegree (iteratedPointTwistCore ℂ L p n).Fiber = lineBundleDegree L + (n + 1) := by
  have h := holomorphicSectionCechCohomology.finrank_iteratedPointTwist_euler_characteristic ℂ L p n
  rw [finrank_holomorphicSectionSheaf_euler_characteristic,
    finrank_holomorphicSectionSheaf_euler_characteristic, finrank_self, Nat.cast_one,
    mul_one] at h
  linarith

variable (L) in
/-- Twisting a holomorphic line bundle once at a point raises its degree by one:
`deg L(p) = deg L + 1`. -/
@[simp]
theorem lineBundleDegree_pointTwist (p : X) :
    lineBundleDegree (pointTwistCore ℂ L p).Fiber = lineBundleDegree L + 1 := by
  have h := holomorphicSectionCechCohomology.finrank_pointTwist_euler_characteristic ℂ L p
  rw [finrank_holomorphicSectionSheaf_euler_characteristic,
    finrank_holomorphicSectionSheaf_euler_characteristic, finrank_self, Nat.cast_one] at h
  linarith

variable (L) in
/-- The cancellation `L(-p)(p) ≅ L` of opposite point twists, on sheaves of holomorphic sections:
its fibre maps are `TauCeti.signedPointTwistCancelEquiv`, whose total-space maps are holomorphic in
both directions (`TauCeti.signedPointTwistCancelDiffeomorph`). -/
private def pointTwistNegPointTwistSheafIso (p : X) :
    holomorphicSectionSheaf 𝓘(ℂ) ℂ (pointTwistCore ℂ (negPointTwistCore ℂ L p).Fiber p).Fiber ≅
      holomorphicSectionSheaf 𝓘(ℂ) ℂ L :=
  isoOfLinearEquiv (fun z ↦ (signedPointTwistCancelEquiv ℂ L p false z).toLinearEquiv)
    ((signedPointTwistCancelDiffeomorph (n := ω) ℂ L 𝓘(ℂ) p false).contMDiff.congr fun _ ↦
      (signedPointTwistCancelDiffeomorph_apply ..).symm)
    ((signedPointTwistCancelDiffeomorph (n := ω) ℂ L 𝓘(ℂ) p false).symm.contMDiff.congr fun _ ↦
      (signedPointTwistCancelDiffeomorph_symm_apply ..).symm)

variable (L) in
/-- **A negative point twist lowers the degree by one**: `deg L(-p) = deg L - 1`, where `L(-p)`
is the line bundle whose holomorphic sections are the holomorphic sections of `L` vanishing at
`p`. -/
@[simp]
theorem lineBundleDegree_negPointTwist (p : X) :
    lineBundleDegree (negPointTwistCore ℂ L p).Fiber = lineBundleDegree L - 1 := by
  have h := lineBundleDegree_pointTwist (negPointTwistCore ℂ L p).Fiber p
  rw [lineBundleDegree_congr (pointTwistNegPointTwistSheafIso L p)] at h
  omega

variable (L) in
/-- **Iterated negative point twists.** Twisting `L` negatively at `p` and then at the points of
the list `l`, repetitions allowed, lowers the degree by the number `l.length + 1` of twisting
points: `deg L(-p - Σ l) = deg L - (l.length + 1)`. -/
@[simp]
theorem lineBundleDegree_iteratedNegPointTwist (p : X) (l : List X) :
    lineBundleDegree (iteratedNegPointTwistCore ℂ L p l).Fiber =
      lineBundleDegree L - (l.length + 1) := by
  -- `iteratedNegPointTwistCore` unfolds to a negative point twist, matched up to defeq: rewriting
  -- with its equation lemmas would disturb the instance arguments of `lineBundleDegree`.
  induction l with
  | nil => exact (lineBundleDegree_negPointTwist L p).trans (by simp)
  | cons q l ih =>
    have h := lineBundleDegree_negPointTwist (iteratedNegPointTwistCore ℂ L p l).Fiber q
    rw [ih] at h
    rw [List.length_cons, Nat.cast_succ]
    exact h.trans (by ring)

end TauCeti.RiemannSurface

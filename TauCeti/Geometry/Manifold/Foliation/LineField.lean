/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Foliation.Chart
import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.Foliation.Flow
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.LinearAlgebra.Prod.Ker

/-!
# Foliations of rank one

Let `F` be a foliation of rank one of a finite-dimensional real manifold, for instance the one with
a given tangent line field (`TauCeti.Foliation.ofLineField`), and let `v` be a vector field tangent
to `F`. Near every interior point at which `v` does not vanish and near which `v` is at least `C¹`,
there is a *flow box*: a foliation chart with values in `ℝ × Q` that carries `v` to the constant
field `(1, 0)`. The horizontal lines of a flow box, read back in the manifold, are integral curves
of `v` (`PartialDiffeomorph.isMIntegralCurveOn_symm_prodMk`). It follows that on a Hausdorff,
finite-dimensional manifold without boundary the leaves of `F` are exactly the trajectories of `v`,
if `v` is `C¹` and has no zeros. The field `v` need not be complete.

## Main results

* `TauCeti.Foliation.exists_isFoliationChart_mfderiv_eq`: flow boxes, on a finite-dimensional real
  manifold, for a field tangent to a foliation of rank one, at an interior point where the field
  does not vanish and near which it is at least `C¹`.
* `TauCeti.Foliation.leaf_eq_image_flowOf`: on a Hausdorff, finite-dimensional manifold without
  boundary, the leaves of a foliation of rank one are the trajectories of a `C¹` field without zeros
  that is tangent to it.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.22
  (canonical form near a regular point) and Chapter 19 (foliations).
-/

public section

noncomputable section

open Filter Module Set
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (n + 1) M]
  {F : Foliation I n M 1} {v : (x : M) → TangentSpace I x} {x : M}

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- **Flow boxes.** Let `v` be a vector field tangent to a foliation `F` of rank one, `C^m` on a
neighbourhood `U` of an interior point `x`, with `1 ≤ m ≤ n` and `v x ≠ 0`. Then `x` lies in the
domain, contained in `U`, of a `C^m` foliation chart `φ` of `F` with `φ x = 0`, whose target is a
ball of `ℝ × Q` centred at `0`, and which carries `v` to the constant field `(1, 0)`. Here `Q` is
any space of the codimension of `F`. -/
theorem exists_isFoliationChart_mfderiv_eq (F : Foliation I n M 1) {m : ℕ∞} (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) ≤ n) (hQ : finrank ℝ Q + 1 = finrank ℝ E) {U : Set M} (hU : U ∈ 𝓝 x)
    (hv : letI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
      ContMDiffOn I I.tangent m (T% v) U) (hvF : ∀ y ∈ U, v y ∈ F.distribution y)
    (hx : I.IsInteriorPoint x) (hx0 : v x ≠ 0) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × Q) M (ℝ × Q) m) (r : ℝ), F.IsFoliationChart φ ∧
      x ∈ φ.source ∧ φ x = 0 ∧ 0 < r ∧ φ.target = Metric.ball 0 r ∧ φ.source ⊆ U ∧
        ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, ℝ × Q) φ y (v y) = ((1, 0) : ℝ × Q) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : FiniteDimensional ℝ E := .of_finrank_pos (hQ ▸ Nat.succ_pos _)
  have hm0 : (m : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hm : (1 : ℕ∞ω) ≤ m)).ne'
  obtain ⟨Φ₀, u, hxΦ₀, hΦ₀x, hu, hΦ₀⟩ :=
    exists_partialDiffeomorph_mfderiv_eq_const (n := n + 1) hm (by gcongr) hx hv hU hx0
  -- A linear equivalence carrying the constant value `u` to `(1, 0)`.
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] ℝ × Q, L u = (1, 0) := by
    let e : E ≃L[ℝ] ℝ × Q := .ofFinrankEq (by simp [← hQ, add_comm])
    obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (e.map_ne_zero_iff.2 hu) (show ((1, 0) : ℝ × Q) ≠ 0 by simp)
    exact ⟨e.trans A, hA⟩
  let Ψ := Φ₀.trans (L.toPartialDiffeomorph (n := m))
  have hΨs : Ψ.source = Φ₀.source := by simp [Ψ]
  have hLd (w : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Q) (L.toPartialDiffeomorph (n := m)) w =
      (L : E →L[ℝ] ℝ × Q) := by
    rw [ContinuousLinearEquiv.coe_toPartialDiffeomorph, mfderiv_eq_fderiv]
    exact L.fderiv
  have hΨv (y : M) (hy : y ∈ Ψ.source) :
      mfderiv I 𝓘(ℝ, ℝ × Q) Ψ y (v y) = ((1, 0) : ℝ × Q) := by
    rw [Φ₀.mfderiv_trans _ hm0 hy, hLd]
    -- The tangent spaces of `E` and of `ℝ × Q` are `E` and `ℝ × Q` by definition.
    exact (congrArg L (hΦ₀ y (hΨs ▸ hy))).trans hL
  -- Restrict to the interior of `U`, where `v` is tangent to `F`.
  let Φ := Ψ.restrOpen (interior U) isOpen_interior
  have hΦs : Φ.source = Ψ.source ∩ interior U := Ψ.restrOpen_source _
  have hΦ : (Φ : M → ℝ × Q) = Ψ := Ψ.coe_restrOpen _
  have hΦv (y : M) (hy : y ∈ Φ.source) :
      mfderiv I 𝓘(ℝ, ℝ × Q) Φ y (v y) = ((1, 0) : ℝ × Q) :=
    hΦ ▸ hΨv y (hΦs ▸ hy).1
  have hker (y : M) (hy : y ∈ Φ.source) : (F.distribution y).map
      (mfderiv I 𝓘(ℝ, ℝ × Q) Φ y).toLinearMap = LinearMap.ker (LinearMap.snd ℝ ℝ Q) := by
    have hv0 : v y ≠ 0 := fun h ↦ by
      have h0 := hΦv y hy
      rw [h, map_zero] at h0
      -- The tangent space of `ℝ × Q` is `ℝ × Q` by definition, so `h0` says `0 = (1, 0)`.
      exact zero_ne_one (congrArg Prod.fst h0)
    have himage : (mfderiv I 𝓘(ℝ, ℝ × Q) Φ y).toLinearMap '' {v y} = {((1, 0) : ℝ × Q)} := by
      rw [image_singleton]
      -- The tangent space of `ℝ × Q` is `ℝ × Q` by definition.
      exact congrArg _ (hΦv y hy)
    rw [distribution_eq_span_singleton (hvF y (interior_subset (hΦs ▸ hy).2)) hv0,
      Submodule.map_span, himage]
    exact (Submodule.span_singleton_one_zero_eq_fst ℝ Q).trans (LinearMap.ker_snd ℝ ℝ Q).symm
  obtain ⟨φ, r, hφ, hxφ, hr, htarget, hsub, he⟩ :=
    F.exists_isFoliationChart_of_map_mfderiv_eq_ker_snd Φ hker
      (x := x) (hΦs ▸ ⟨hΨs ▸ hxΦ₀, mem_interior_iff_mem_nhds.2 hU⟩)
  have hφx : φ x = 0 := by simp [he, hΦ, Ψ, hΦ₀x]
  exact ⟨φ, r, hφ, hxφ, hφx, hr, hφx ▸ htarget,
    fun y hy ↦ interior_subset (hΦs ▸ hsub hy).2, fun y hy ↦ he ▸ hΦv y (hsub hy)⟩

section Leaf

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- Near each of its parameters, a curve tangent to a foliation of rank one moves along the
trajectory of a tangent field without zeros. -/
private theorem eventually_exists_flowOf_eq (hv :
      letI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
      ContMDiff I I.tangent 1 (T% v))
    (hvF : ∀ y, v y ∈ F.distribution y) (hv0 : ∀ y, v y ≠ 0) {γ : ℝ → M}
    (hγ : F.IsLeafwisePath γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝[Icc 0 1] s, ∃ τ, (τ, γ s) ∈ flowDomain v ∧ flowOf v τ (γ s) = γ t := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hdim : finrank ℝ (Fin (finrank ℝ E - 1) → ℝ) + 1 = finrank ℝ E := by
    have := (finrank_pos_iff_exists_ne_zero (R := ℝ)).2 ⟨v (γ s), hv0 _⟩
    rw [finrank_tangentSpace] at this
    simp only [finrank_fin_fun]
    omega
  obtain ⟨φ, r, hφ, hsφ, hφs, hr, htarget, -, hφv⟩ :=
    F.exists_isFoliationChart_mfderiv_eq (m := 1) le_rfl (by exact_mod_cast F.one_le) hdim
      univ_mem hv.contMDiffOn (fun y _ ↦ hvF y) BoundarylessManifold.isInteriorPoint (hv0 (γ s))
  have hcont : ContinuousWithinAt γ (Icc 0 1) s :=
    (isLeafwisePath_iff.1 hγ).1.continuousOn s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hsφ))
  filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (Metric.ball_mem_nhds s hε)] with t ht
  -- Between `s` and `t` the curve stays in the flow box, so its transverse coordinate is constant.
  have hsub : uIcc s t ⊆ Icc 0 1 := ordConnected_Icc.uIcc_subset hs ht.1
  have hsrc : MapsTo γ (uIcc s t) φ.source := fun u hu ↦ hball
    ⟨(convex_ball s ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) ht.2 hu, hsub hu⟩
  have hsnd : (φ (γ t)).2 = 0 := by
    have h : (φ (γ s)).2 = (φ (γ t)).2 := by
      obtain hst | hts := le_total s t
      · rw [uIcc_of_le hst] at hsub hsrc
        exact hφ.snd_eq_of_isLeafwisePath one_ne_zero hγ hsub hsrc hst
      · rw [uIcc_of_ge hts] at hsub hsrc
        exact (hφ.snd_eq_of_isLeafwisePath one_ne_zero hγ hsub hsrc hts).symm
    rw [← h, hφs, Prod.snd_zero]
  have htφ : γ t ∈ φ.source := hsrc right_mem_uIcc
  have hφt : ((φ (γ t)).1, 0) = φ (γ t) := Prod.ext rfl hsnd.symm
  -- So the two points are joined by a horizontal line of the flow box, a trajectory of `v`.
  have hmem {a : ℝ} (ha : a ∈ uIcc 0 (φ (γ t)).1) : (a, 0) ∈ φ.target := by
    have h1 : (φ (γ t)).1 ∈ Metric.ball (0 : ℝ) r := by
      have h := htarget ▸ φ.map_source htφ
      rw [← Prod.mk_zero_zero, ← ball_prod_same] at h
      exact h.1
    rw [htarget, ← Prod.mk_zero_zero, ← ball_prod_same]
    exact ⟨(convex_ball 0 r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) h1 ha,
      Metric.mem_ball_self hr⟩
  have hcurve := ((φ.isMIntegralCurveOn_symm_prodMk one_ne_zero hφv 0).mono
    fun _ ha ↦ hmem ha).mem_flowDomain_and_flowOf_eq hv (y := γ s)
      (by rw [Prod.mk_zero_zero, ← hφs, φ.symm_apply_apply hsφ])
  exact ⟨_, hcurve.1, hcurve.2.trans (by rw [hφt, φ.symm_apply_apply htφ])⟩

/-- **The leaves of a foliation of rank one are trajectories.** On a Hausdorff, finite-dimensional
manifold without boundary, let `v` be a `C¹` vector field without zeros that is tangent to a
foliation `F` of rank one. Then the leaf of `F` through `x` is the maximal trajectory of `v` through
`x`. The field need not be complete. -/
theorem leaf_eq_image_flowOf (hv :
      letI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
      ContMDiff I I.tangent 1 (T% v))
    (hvF : ∀ y, v y ∈ F.distribution y) (hv0 : ∀ y, v y ≠ 0) (x : M) :
    F.leaf x = (fun t ↦ flowOf v t x) '' {t | (t, x) ∈ flowDomain v} := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- Lying on the same trajectory is an equivalence relation.
  let R (y z : M) : Prop := ∃ t, (t, y) ∈ flowDomain v ∧ flowOf v t y = z
  have hR : Equivalence R := by
    refine ⟨fun y ↦ ⟨0, mem_flowDomain_zero (hv y), flowOf_zero v y⟩, ?_, ?_⟩
    · rintro y _ ⟨t, ht, rfl⟩
      exact ⟨-t, neg_mem_flowDomain_flowOf ht, flowOf_neg_flowOf hv ht⟩
    · rintro y _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      exact ⟨s + t, (flowOf_add hv hs ht).1, (flowOf_add hv hs ht).2.symm⟩
  refine Subset.antisymm (fun y hy ↦ sameLeaf_le hR (fun y z hyz ↦ ?_) x y (mem_leaf.1 hy)) ?_
  · obtain ⟨γ, hγ, rfl, rfl⟩ := joinedByTangentCurve_iff.1 hyz
    exact isPreconnected_Icc.induction₂ (fun s t ↦ R (γ s) (γ t))
      (fun s hs ↦ eventually_exists_flowOf_eq hv hvF hv0 hγ hs)
      (fun _ _ _ _ _ _ ↦ hR.trans) (fun _ _ _ _ ↦ hR.symm)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · rintro _ ⟨t, ht, rfl⟩
    exact flowOf_mem_leaf hv hvF ht

end Leaf

end Foliation

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.Transverse

/-!
# The flow-out of a transverse hypersurface

At time zero, transversality of the field to an immersion is equivalent to injectivity of
the differential of its flow-out. At an interior point this gives a local diffeomorphism in
codimension one. These statements concern local flows on boundaryless Hausdorff manifolds and
need no completeness of the vector field.

Let `v` be a complete `C^n` vector field, `1 ≤ n`, on a finite-dimensional boundaryless manifold
`M`, with flow `ψ`, and let `ι : S → M` be a `C^n` immersion of a boundaryless manifold of one
dimension less, to which `v` is transverse (`TauCeti.IsTransverseAlong`): `v (ι s)` does not lie
in the image of the differential of `ι` at `s`. The **flow-out** of `ι` is the map `Φ : ℝ × S → M`,
`Φ (t, s) = ψₜ (ι s)`. Its differential at `(t, s)` is

`dΦ (a, w) = dψₜ (a v (ι s) + dι w)`

(`TauCeti.mfderiv_globalFlow_comp_apply`), because the flow carries `v` to itself. Transversality
makes this injective, and since source and target have the same dimension, it is invertible. By
the inverse function theorem the flow-out is a `C^n` local diffeomorphism
(`TauCeti.isLocalDiffeomorph_globalFlow_comp`).

This is the flow-out theorem in the form needed to identify the end of a Liouville completion with
the half-symplectization of its boundary: there `ι` is the inclusion of the boundary of a
Liouville domain, `v` is the Liouville field, and transversality is the outward-pointing condition.

## Main results

* `TauCeti.injective_mfderiv_flowOf_comp_zero_iff`: transversality at time zero.
* `TauCeti.isLocalDiffeomorphAt_flowOf_comp_zero`: a local flow-out chart at time zero.
* `TauCeti.isOpen_setOf_notMem_range_mfderiv_of_finrank_add_one_eq`: the points of an immersed
  hypersurface at which a C¹ vector field is transverse to it form an open set.
* `TauCeti.continuous_flowOf_comp`: the flow-out of a continuous map is continuous.
* `TauCeti.mfderiv_globalFlow_comp_apply`: the differential of the flow-out.
* `TauCeti.isLocalDiffeomorph_globalFlow_comp`: the flow-out of a transverse immersed hypersurface
  is a local diffeomorphism.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.20 (the flow-out theorem).
-/

public section

open Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  (hc : IsCompleteVectorField v)
  {ι : S → M}

/-- For a C¹ field on a boundaryless Hausdorff Banach manifold and a map with injective
differential at `s`, the flow-out differential at `(0, s)` is injective exactly when the field is
transverse to the map at `s`. The field need not be complete. -/
theorem injective_mfderiv_flowOf_comp_zero_iff [IsManifold I 1 M] [CompleteSpace E]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {s : S}
    (hι : MDifferentiableAt J I ι s) (himm : Injective (mfderiv J I ι s)) :
    Injective (mfderiv (𝓘(ℝ).prod J) I (fun q : ℝ × S ↦ flowOf v q.1 (ι q.2)) (0, s)) ↔
      v (ι s) ∉ (mfderiv J I ι s).range := by
  rw [← injective_smul_add_mfderiv_iff_notMem_range himm]
  have heq (w : TangentSpace (𝓘(ℝ).prod J) ((0 : ℝ), s)) :
      mfderiv (𝓘(ℝ).prod J) I (fun q : ℝ × S ↦ flowOf v q.1 (ι q.2)) (0, s) w =
        w.1 • v (ι s) + mfderiv J I ι s w.2 := by
    have h := mfderiv_flowOf_comp_apply hv (p := ((0 : ℝ), s)) hι
      (mem_flowDomain_zero (hv _)) w
    rw [show flowOf v 0 = id from funext (flowOf_zero v), mfderiv_id] at h
    exact h
  exact iff_of_eq (congrArg Injective (funext heq))

/-- Let `v` be a Cⁿ field, `1 ≤ n ≤ ∞`, on a finite-dimensional boundaryless Hausdorff
manifold. At an interior point `(0, s)` the flow-out of a map `ι` of class Cⁿ near `s` is a local
diffeomorphism if `ι` is immersive and transverse to `v` there and the dimensions differ by one.
The field need not be complete. -/
theorem isLocalDiffeomorphAt_flowOf_comp_zero {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n S]
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := n) (by exact_mod_cast hn)
      CMDiff n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {s : S}
    (hι : ∀ᶠ y in 𝓝 s, ContMDiffAt J I n ι y) (hs : (𝓘(ℝ).prod J).IsInteriorPoint ((0 : ℝ), s))
    (himm : Injective (mfderiv J I ι s)) (htr : v (ι s) ∉ (mfderiv J I ι s).range)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I n
      (fun q : ℝ × S ↦ flowOf v q.1 (ι q.2)) ((0 : ℝ), s) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ E' := by
    have : FiniteDimensional ℝ (TangentSpace I (ι s)) := inferInstanceAs (FiniteDimensional ℝ E)
    exact FiniteDimensional.of_injective (mfderiv J I ι s).toLinearMap himm
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold I 1 M := IsManifold.of_le (n := n) hn'
  have hv₁ := hv.of_le hn'
  have hdom : ∀ᶠ q : ℝ × S in 𝓝 ((0 : ℝ), s), (q.1, ι q.2) ∈ flowDomain v :=
    (continuousAt_fst.prodMk (hι.self_of_nhds.continuousAt.comp continuousAt_snd)).eventually
      ((isOpen_flowDomain hv₁).eventually_mem (mem_flowDomain_zero (hv₁ _)))
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp (hdom.and (continuousAt_snd.eventually hι))
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (fun q hq ↦ (contMDiffAt_flowOf_comp hn hv contMDiffAt_fst
      ((hU hq).2.comp q contMDiffAt_snd) (hU hq).1).contMDiffWithinAt)
    ho h0 hs hn' ((injective_mfderiv_flowOf_comp_zero_iff hv₁
      (hι.self_of_nhds.mdifferentiableAt (one_pos.trans_le hn').ne') himm).mpr htr)
    (by rw [Module.finrank_prod, finrank_self, ← hdim, add_comm])

/-- **Transversality to a hypersurface is an open condition.** Let `v` be a C¹ field on a
finite-dimensional boundaryless Hausdorff manifold and `ι` a C¹ immersion of a boundaryless
manifold of one dimension less. The points at which `v` is transverse to `ι` form an open set. -/
theorem isOpen_setOf_notMem_range_mfderiv_of_finrank_add_one_eq
    [IsManifold I 1 M] [IsManifold J 1 S] [BoundarylessManifold J S]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hι : ContMDiff J I 1 ι)
    (himm : ∀ s, Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    IsOpen {s | v (ι s) ∉ (mfderiv J I ι s).range} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  refine isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
  have hev := ((continuous_const.prodMk continuous_id).tendsto s).eventually
    (isLocalDiffeomorphAt_flowOf_comp_zero le_rfl hv (Filter.Eventually.of_forall hι)
      BoundarylessManifold.isInteriorPoint (himm s) hs hdim).eventually
  filter_upwards [hev] with s' hs'
  exact (injective_mfderiv_flowOf_comp_zero_iff hv
    (hι.mdifferentiableAt one_ne_zero) (himm s')).mp
      (hs'.isInvertible_mfderiv one_ne_zero).injective

variable [FiniteDimensional ℝ E]

/-- **The differential of the flow-out.** For a complete `C¹` vector field `v` with flow `ψ` and
a map `ι : S → M` differentiable at `s`, the map `(t, s) ↦ ψₜ (ι s)` has differential
`(a, w) ↦ dψₜ (a v (ι s) + dι w)` at `(t, s)`. -/
theorem mfderiv_globalFlow_comp_apply [IsManifold I 1 M] (hv : ContMDiff I I.tangent 1 (T% v))
    (p : ℝ × S) (hι : MDifferentiableAt J I ι p.2) (a : ℝ) (w : TangentSpace J p.2) :
    mfderiv (𝓘(ℝ).prod J) I (fun p : ℝ × S ↦ globalFlow v hv hc p.1 (ι p.2))
        p ((Manifold.tangentSpaceProdEquiv p).symm (a, w)) =
      mfderiv I I (globalFlow v hv hc p.1) (ι p.2) (a • v (ι p.2) + mfderiv J I ι p.2 w) := by
  have hΦ : MDifferentiableAt (𝓘(ℝ).prod J) I
      (fun p : ℝ × S ↦ globalFlow v hv hc p.1 (ι p.2)) p :=
    ((contMDiff_globalFlow_uncurry hc le_rfl hv).mdifferentiableAt one_ne_zero).comp p
      (mdifferentiableAt_fst.prodMk (hι.comp p mdifferentiableAt_snd))
  rw [mfderiv_prod_eq_add_apply hΦ, map_add,
    ContinuousLinearMap.map_smul, mfderiv_globalFlow_apply_self hv hc,
    Manifold.tangentSpaceProdEquiv_symm_apply]
  dsimp only
  congr 1
  · -- The orbit of `ι s` has velocity `v`, so its differential sends `a` to `a • v`.
    rw [(isMIntegralCurve_globalFlow hv hc (ι p.2) p.1).mfderiv]
    -- `smulRight 1 v` sends `a` to `a • v`, reading `TangentSpace 𝓘(ℝ) t` as `ℝ`.
    rfl
  · exact mfderiv_comp_apply (I' := I) p.2
      ((contMDiff_globalFlow_apply hc le_rfl hv p.1).mdifferentiableAt one_ne_zero) hι w

include hc in
/-- The flow-out `(t, s) ↦ ψₜ (ι s)` of a continuous map `ι` along a complete `C¹` vector field
is continuous. -/
theorem continuous_flowOf_comp [IsManifold I 1 M] (hv : ContMDiff I I.tangent 1 (T% v))
    (hι : Continuous ι) : Continuous fun p : ℝ × S ↦ flowOf v p.1 (ι p.2) := by
  rw [flowOf_eq_globalFlow hv hc]
  exact (globalFlow v hv hc).continuous continuous_fst (hι.comp continuous_snd)

variable [BoundarylessManifold J S]

/-- **The flow-out theorem.** Let `v` be a complete `C^n` vector field, `1 ≤ n`, on a
finite-dimensional boundaryless `C^n` manifold `M`, with flow `ψ`, and let `ι : S → M` be a `C^n`
immersion of a boundaryless `C^n` manifold of one dimension less, with `v` transverse to it:
`v (ι s)` is never in the image of `dι` at `s`. Then the flow-out `(t, s) ↦ ψₜ (ι s)` is a `C^n`
local diffeomorphism `ℝ × S → M`. -/
theorem isLocalDiffeomorph_globalFlow_comp {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I 1 M]
    [IsManifold I n M] [IsManifold J n S] (hv : ContMDiff I I.tangent n (T% v))
    (hι : ContMDiff J I n ι) (himm : ∀ s, Injective (mfderiv J I ι s))
    (htr : IsTransverseAlong J v ι)
    (hdim : finrank ℝ E = finrank ℝ E' + 1) :
    IsLocalDiffeomorph (𝓘(ℝ).prod J) I n
      (fun p : ℝ × S ↦ globalFlow v (hv.of_le (by exact_mod_cast hn)) hc p.1 (ι p.2)) := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (one_pos.trans_le hn').ne'
  set ψ := globalFlow v (hv.of_le hn') hc
  have hΦ : ContMDiff (𝓘(ℝ).prod J) I n (fun p : ℝ × S ↦ ψ p.1 (ι p.2)) :=
    (contMDiff_globalFlow_uncurry hc hn hv).comp
      (contMDiff_fst.prodMk (hι.comp contMDiff_snd))
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · exact fun p ↦ isEmptyElim p.2
  -- The tangent space of `S` embeds in that of `M`, so it is finite-dimensional.
  have : FiniteDimensional ℝ E' := by
    have : FiniteDimensional ℝ (TangentSpace I (ι s₀)) := inferInstanceAs (FiniteDimensional ℝ E)
    exact FiniteDimensional.of_injective (mfderiv J I ι s₀).toLinearMap (himm s₀)
  refine isLocalDiffeomorph_of_mfderiv_eq hΦ hn' fun p ↦ ?_
  set L := mfderiv (𝓘(ℝ).prod J) I (fun p : ℝ × S ↦ ψ p.1 (ι p.2)) p
  -- The differential `dψₜ` is injective, since `ψₜ` is a diffeomorphism.
  have hψinj : Injective (mfderiv I I (ψ p.1) (ι p.2)) := by
    have h := (bijective_mfderiv_flowOf (hv.of_le hn') (hc.mem_flowDomain p.1 (ι p.2))).1
    rwa [flowOf_eq_globalFlow (hv.of_le hn') hc] at h
  -- Transversality makes the differential of the flow-out injective.
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx ↦ ?_
    obtain ⟨a, w⟩ := x
    have hL := mfderiv_globalFlow_comp_apply hc (hv.of_le hn') p
      (hι.mdifferentiableAt hn0) a w
    rw [Manifold.tangentSpaceProdEquiv_symm_apply] at hL
    have h0 : a • v (ι p.2) + mfderiv J I ι p.2 w = 0 :=
      hψinj (hL.symm.trans (hx.trans (map_zero _).symm))
    obtain ⟨ha, hw⟩ := htr.eq_zero_of_smul_add_eq_zero (himm p.2) h0
    exact Prod.ext ha hw
  -- Source and target have the same dimension, so the differential is invertible.
  have hfin : finrank ℝ (TangentSpace (𝓘(ℝ).prod J) p) =
      finrank ℝ (TangentSpace I (ψ p.1 (ι p.2))) := by
    -- Both tangent spaces are their model vector spaces, `ℝ × E'` and `E`.
    change finrank ℝ (ℝ × E') = finrank ℝ E
    rw [Module.finrank_prod, finrank_self, hdim, add_comm]
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := L.toLinearMap)).1 hinj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

end TauCeti

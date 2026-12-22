/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorField.Transverse

/-!
# The flow-out of a transverse hypersurface

At each time in the flow domain, transversality to an immersion is equivalent to injectivity of
the differential of its flow-out. At an interior point this gives a local diffeomorphism in
codimension one. These statements concern local flows on boundaryless Hausdorff manifolds and
need no completeness of the vector field.

Let `v` be a `C^n` vector field, `1 ≤ n`, on a finite-dimensional boundaryless manifold
`M`, with flow `ψ`, and let `ι : S → M` be a `C^n` immersion of a boundaryless manifold of one
dimension less, to which `v` is transverse (`TauCeti.IsTransverseAlong`): `v (ι s)` does not lie
in the image of the differential of `ι` at `s`. Suppose the flow is defined for all times through
every `ι s`. The **flow-out** of `ι` is the map `Φ : ℝ × S → M`,
`Φ (t, s) = ψₜ (ι s)`. Its differential at `(t, s)` is

`dΦ (a, w) = dψₜ (a v (ι s) + dι w)`

(`TauCeti.mfderiv_flowOf_comp_apply_eq_mfderiv_flowOf`), because the flow carries `v` to itself.
Transversality makes this injective. Since the dimensions agree, it is invertible. By
the inverse function theorem the flow-out is a `C^n` local diffeomorphism
(`TauCeti.isLocalDiffeomorph_flowOf_comp`).

This is the flow-out theorem in the form needed to identify the end of a Liouville completion with
the half-symplectization of its boundary: there `ι` is the inclusion of the boundary of a
Liouville domain, `v` is the Liouville field, and transversality is the outward-pointing condition.

## Main results

* `TauCeti.injective_mfderiv_flowOf_comp_iff`: transversality characterizes injectivity.
* `TauCeti.isLocalDiffeomorphAt_flowOf_comp_of_notMem_range`: a chart at any time in the domain.
* `TauCeti.isOpen_setOf_notMem_range_mfderiv_of_finrank_add_one_eq`: the points of an immersed
  hypersurface at which a C¹ vector field is transverse to it form an open set.
* `TauCeti.continuous_flowOf_comp`: the flow-out of a continuous map is continuous if defined
  for all times through every point of its image.
* `TauCeti.mfderiv_flowOf_comp_apply_eq_mfderiv_flowOf`: the differential of the flow-out.
* `TauCeti.isLocalDiffeomorph_flowOf_comp`: the flow-out of a transverse immersed hypersurface
  is a local diffeomorphism if defined for all times on that hypersurface.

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
  {ι : S → M}

/-- The differential of a flow-out factors through the differential of the time map
whenever the orbit through `ι s` is defined up to the given time. -/
theorem mfderiv_flowOf_comp_apply_eq_mfderiv_flowOf [IsManifold I 1 M] [CompleteSpace E]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {p : ℝ × S} (ht : (p.1, ι p.2) ∈ flowDomain v) (hι : MDifferentiableAt J I ι p.2)
    (w : TangentSpace (𝓘(ℝ).prod J) p) :
    mfderiv (𝓘(ℝ).prod J) I (fun q : ℝ × S ↦ flowOf v q.1 (ι q.2)) p w =
      mfderiv I I (flowOf v p.1) (ι p.2) (w.1 • v (ι p.2) + mfderiv J I ι p.2 w.2) := by
  rw [mfderiv_flowOf_comp_apply hv hι ht, map_add, ContinuousLinearMap.map_smul,
    mfderiv_flowOf_apply_self hv ht]

/-- For a C¹ field on a boundaryless Hausdorff Banach manifold and a map with injective
differential at `s`, let `t` belong to the time domain through `ι s`. The flow-out differential
at `(t, s)` is injective exactly when the field is transverse to the map at `s`. The field
need not be complete. -/
theorem injective_mfderiv_flowOf_comp_iff [IsManifold I 1 M] [CompleteSpace E]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {t : ℝ} {s : S}
    (ht : (t, ι s) ∈ flowDomain v) (hι : MDifferentiableAt J I ι s)
    (himm : Injective (mfderiv J I ι s)) :
    Injective (mfderiv (𝓘(ℝ).prod J) I (fun q : ℝ × S ↦ flowOf v q.1 (ι q.2)) (t, s)) ↔
      v (ι s) ∉ (mfderiv J I ι s).range := by
  rw [← injective_smul_add_mfderiv_iff_notMem_range himm,
    ← (bijective_mfderiv_flowOf hv ht).1.of_comp_iff]
  refine iff_of_eq (congrArg Injective (funext fun w ↦ ?_))
  exact mfderiv_flowOf_comp_apply_eq_mfderiv_flowOf hv (p := (t, s)) ht hι w

/-- Let `v` be a Cⁿ field, `1 ≤ n ≤ ∞`, on a finite-dimensional boundaryless Hausdorff
manifold. Let `ι` be Cⁿ near `s`, immersive and transverse to `v` there, with dimensions differing
by one. At any interior point `(t, s)` with `(t, ι s)` in the flow domain, the flow-out of `ι` is
a local diffeomorphism. The field need not be complete. -/
theorem isLocalDiffeomorphAt_flowOf_comp_of_notMem_range {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n S]
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := n) (by exact_mod_cast hn)
      CMDiff n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {t : ℝ} {s : S}
    (ht : (t, ι s) ∈ flowDomain v)
    (hι : ∀ᶠ y in 𝓝 s, ContMDiffAt J I n ι y) (hs : (𝓘(ℝ).prod J).IsInteriorPoint (t, s))
    (himm : Injective (mfderiv J I ι s)) (htr : v (ι s) ∉ (mfderiv J I ι s).range)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I n
      (fun q : ℝ × S ↦ flowOf v q.1 (ι q.2)) (t, s) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ E' := by
    have : FiniteDimensional ℝ (TangentSpace I (ι s)) := inferInstanceAs (FiniteDimensional ℝ E)
    exact FiniteDimensional.of_injective (mfderiv J I ι s).toLinearMap himm
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold I 1 M := IsManifold.of_le (n := n) hn'
  have hv₁ := hv.of_le hn'
  have hdom : ∀ᶠ q : ℝ × S in 𝓝 (t, s), (q.1, ι q.2) ∈ flowDomain v :=
    (continuousAt_fst.prodMk (hι.self_of_nhds.continuousAt.comp continuousAt_snd)).eventually
      ((isOpen_flowDomain hv₁).eventually_mem ht)
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp (hdom.and (continuousAt_snd.eventually hι))
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (fun q hq ↦ (contMDiffAt_flowOf_comp hn hv contMDiffAt_fst
      ((hU hq).2.comp q contMDiffAt_snd) (hU hq).1).contMDiffWithinAt)
    ho h0 hs hn' ((injective_mfderiv_flowOf_comp_iff hv₁ ht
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
    (isLocalDiffeomorphAt_flowOf_comp_of_notMem_range le_rfl hv (mem_flowDomain_zero (hv _))
      (Filter.Eventually.of_forall hι)
      BoundarylessManifold.isInteriorPoint (himm s) hs hdim).eventually
  filter_upwards [hev] with s' hs'
  exact (injective_mfderiv_flowOf_comp_iff hv (mem_flowDomain_zero (hv _))
    (hι.mdifferentiableAt one_ne_zero) (himm s')).mp
      (hs'.isInvertible_mfderiv one_ne_zero).injective

/-- The flow-out of a continuous map is continuous if the flow is defined for all
times through the image of the map. -/
theorem continuous_flowOf_comp [IsManifold I 1 M] [CompleteSpace E]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hι : Continuous ι)
    (hdom : ∀ t s, (t, ι s) ∈ flowDomain v) :
    Continuous fun p : ℝ × S ↦ flowOf v p.1 (ι p.2) :=
  (contMDiffOn_flowOf le_rfl hv).continuousOn.comp_continuous
    (continuous_fst.prodMk (hι.comp continuous_snd)) fun p ↦ hdom p.1 p.2

variable [BoundarylessManifold J S]

/-- **The flow-out theorem.** Let `v` be a `C^n` vector field, `1 ≤ n`, on a
finite-dimensional boundaryless `C^n` manifold `M`, with flow `ψ`, and let `ι : S → M` be a `C^n`
immersion of a boundaryless `C^n` manifold of one dimension less, with `v` transverse to it:
`v (ι s)` is never in the image of `dι` at `s`. If the flow is defined at all times through each
`ι s`, then the flow-out `(t, s) ↦ ψₜ (ι s)` is a `C^n` local diffeomorphism `ℝ × S → M`. -/
theorem isLocalDiffeomorph_flowOf_comp {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n S]
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := n) (by exact_mod_cast hn)
      CMDiff n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hι : ContMDiff J I n ι) (himm : ∀ s, Injective (mfderiv J I ι s))
    (htr : IsTransverseAlong J v ι)
    (hdim : finrank ℝ E = finrank ℝ E' + 1) (hdom : ∀ t s, (t, ι s) ∈ flowDomain v) :
    IsLocalDiffeomorph (𝓘(ℝ).prod J) I n (fun p : ℝ × S ↦ flowOf v p.1 (ι p.2)) :=
  fun p ↦ isLocalDiffeomorphAt_flowOf_comp_of_notMem_range hn hv (hdom _ _)
    (Filter.Eventually.of_forall hι) BoundarylessManifold.isInteriorPoint
    (himm p.2) (isTransverseAlong_iff.mp htr p.2) hdim.symm

end TauCeti

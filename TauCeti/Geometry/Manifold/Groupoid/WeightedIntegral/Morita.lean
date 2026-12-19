/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
public import TauCeti.Topology.CategoryTheory.Functor.EssentialEquivalence

import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Topology.CategoryTheory.Functor.Cutoff

/-!
# Invariance of the weighted integral under essential equivalences

Let `C` and `D` be groupoids whose objects and total arrows are Hausdorff manifolds, with source
and target local diffeomorphisms, as for proper étale presentations of orbifolds, and let
`F : C ⥤ D` be a fully faithful functor which is essentially surjective in the topological sense
(`CategoryTheory.Functor.IsTopologicallyEssSurj`) and whose object map is an
orientation-preserving local diffeomorphism. For instance `C` may be the restriction of `D` to an
open set of objects meeting every orbit, or a refinement of `D` along an open cover; two
presentations of the same orbifold are related by a span of such functors. An invariant top form
`ω` on the objects of `D` pulls back to an invariant top form `F^*ω` on the objects of `C`, and

`∫_C F^*ω = ∫_D ω`

for the weighted integrals of `TauCeti.Quiver.weightedIntegral`
(`TauCeti.Quiver.weightedIntegral_mpullback_obj`). So the weighted integral of an orbifold does
not depend on its presentation.

The proof compares cutoff functions `c` on `C` and `d` on `D`. Integrating along the local
diffeomorphism `F.obj` pushes `c` forward to its fibre sums `φ y = ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x`:

`∫_C c • F^*ω = ∫_D φ • ω`

(`IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback`). Since `F` is fully faithful and
essentially surjective, the values of `φ` at the targets of the arrows out of every object sum to
one (`TauCeti.Quiver.IsCutoff.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_one`),
and `φ` is continuous (`TauCeti.Quiver.IsCutoff.continuous_finsum_mem_preimage_obj`). The comparison
`TauCeti.Quiver.integralTopForm_smul_eq_mul_of_isCutoff` then gives `∫_D φ • ω = ∫_D d • ω`
(`TauCeti.Quiver.integralTopForm_smul_mpullback_obj_eq_of_isCutoff`). The function `φ` itself
need not be a cutoff function of `D`.

The pulled-back form is again admissible on `C`:

* if `F` is smooth on total arrows, `F^*ω` is invariant, since `F.obj` intertwines the source and
  target maps of `C` and `D` with the map of `F` on total arrows
  (`TauCeti.Quiver.mpullback_left_mpullback_obj_eq_mpullback_right`);
* if `ω` is supported in the orbit of a compact set `K` of objects of `D`, then `F^*ω` is
  supported in the orbit of a compact set `K'` of objects of `C` with every point of `K` the
  target of an arrow out of the image of a point of `K'`
  (`TauCeti.Quiver.tsupport_mpullback_obj_subset`), and such a `K'` exists
  (`CategoryTheory.Functor.IsTopologicallyEssSurj.exists_isCompact_forall_mem_exists_nonempty_hom`).

## Main results

* `TauCeti.Quiver.integralTopForm_smul_mpullback_obj_eq_of_isCutoff`: `∫_C c • F^*ω = ∫_D d • ω`
  for continuous cutoff functions `c` of `C` and `d` of `D`.
* `TauCeti.Quiver.weightedIntegral_mpullback_obj`: the weighted integral of `F^*ω` over `C` is
  that of `ω` over `D`.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (the volume of a proper étale groupoid is invariant under Morita equivalence).
* M. Crainic and J. N. Mestre, *Measures on differentiable stacks*, J. Noncommut. Geom. 13 (2019),
  1235–1294.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Section 2.1 (integration on orbifolds).
-/

public section

open Set Function CategoryTheory Topology
open scoped Manifold

namespace TauCeti.Quiver

variable {E E' H H' C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [CategoryTheory.Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J 1 (Quiver.Total C)]
  {ED ED' HD HD' D : Type*}
  [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED]
  [TopologicalSpace HD] {ID : ModelWithCorners ℝ ED HD}
  [NormedAddCommGroup ED'] [NormedSpace ℝ ED'] [FiniteDimensional ℝ ED']
  [TopologicalSpace HD'] {JD : ModelWithCorners ℝ ED' HD'}
  [CategoryTheory.Groupoid D] [TopologicalSpace D] [ChartedSpace HD D] [IsManifold ID 1 D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace HD' (Quiver.Total D)]
  [IsManifold JD 1 (Quiver.Total D)] {k : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 1 C]
  [IsManifold J 1 (Quiver.Total C)] [FiniteDimensional ℝ ED] [FiniteDimensional ℝ ED']
  [IsManifold ID 1 D] [IsManifold JD 1 (Quiver.Total D)] in
/-- **Pulling back invariant forms along a smooth functor.** Let `F : C ⥤ D` be a functor whose
maps on objects and on total arrows are differentiable, between groupoids with differentiable
source and target maps. If a form `ω` on the objects of `D` is invariant, `s^*ω = t^*ω`, then so
is its pullback `F^*ω` to the objects of `C`. -/
theorem mpullback_left_mpullback_obj_eq_mpullback_right (F : C ⥤ D)
    (hs : MDifferentiable J I (Quiver.Total.left : Quiver.Total C → C))
    (ht : MDifferentiable J I (Quiver.Total.right : Quiver.Total C → C))
    (hsD : MDifferentiable JD ID (Quiver.Total.left : Quiver.Total D → D))
    (htD : MDifferentiable JD ID (Quiver.Total.right : Quiver.Total D → D))
    (hFo : MDifferentiable I ID F.obj) (hF : MDifferentiable J JD F.toPrefunctor.mapTotal)
    {ω : RoughForm ID D ℝ k}
    (hωinv : mpullback JD ID Quiver.Total.left ω = mpullback JD ID Quiver.Total.right ω) :
    mpullback J I Quiver.Total.left (mpullback I ID F.obj ω) =
      mpullback J I Quiver.Total.right (mpullback I ID F.obj ω) := by
  -- `F.obj` carries the source and target of an arrow to those of its image.
  have hl : F.obj ∘ Quiver.Total.left = Quiver.Total.left ∘ F.toPrefunctor.mapTotal := rfl
  have hr : F.obj ∘ Quiver.Total.right = Quiver.Total.right ∘ F.toPrefunctor.mapTotal := rfl
  rw [← mpullback_comp hs hFo, ← mpullback_comp ht hFo, hl, hr, mpullback_comp hF hsD,
    mpullback_comp hF htD, hωinv]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 1 C]
  [TopologicalSpace (Quiver.Total C)] [IsManifold J 1 (Quiver.Total C)] [FiniteDimensional ℝ ED]
  [FiniteDimensional ℝ ED'] [IsManifold ID 1 D] [TopologicalSpace (Quiver.Total D)]
  [IsManifold JD 1 (Quiver.Total D)] in
/-- **Coarse-compact support of a pullback.** Let `F : C ⥤ D` be a full functor with continuous
object map, and let `ω` be a form on the objects of `D` supported in the orbit of a set `K`. If
every point of `K` is the target of an arrow out of the image of a point of `K'`, then `F^*ω` is
supported in the orbit of `K'`. -/
theorem tsupport_mpullback_obj_subset (F : C ⥤ D) [F.Full] (hFo : Continuous F.obj)
    {ω : RoughForm ID D ℝ k} {K : Set D} {K' : Set C}
    (hKK' : ∀ y ∈ K, ∃ x ∈ K', Nonempty (F.obj x ⟶ y))
    (hωK : _root_.tsupport (α := ED [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (mpullback I ID F.obj ω) ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K') := by
  -- The support of `F^*ω` lies over that of `ω`.
  have hsupp : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (mpullback I ID F.obj ω) ⊆
      F.obj ⁻¹' _root_.tsupport (α := ED [⋀^Fin k]→L[ℝ] ℝ) ω :=
    closure_minimal (fun x hx ↦ subset_tsupport _ fun h ↦ hx (mpullback_apply_eq_zero h))
      ((isClosed_tsupport _).preimage hFo)
  intro x hx
  -- An arrow `a` from a point of `K` to `F x` is preceded by an arrow from the image of a point
  -- `x₀` of `K'`, and the composite is the image of an arrow `x₀ ⟶ x`.
  obtain ⟨a, haK, hax⟩ := hωK (hsupp hx)
  obtain ⟨x₀, hx₀, ⟨u⟩⟩ := hKK' _ haK
  exact ⟨⟨x₀, x, F.preimage (u ≫ Quiver.homOfEq a.hom rfl hax)⟩, hx₀, rfl⟩

variable [T2Space C] [T2Space (Quiver.Total C)] [T2Space D] [T2Space (Quiver.Total D)]
  {n : WithTop ℕ∞}

omit [FiniteDimensional ℝ E'] [ChartedSpace H' (Quiver.Total C)] [IsManifold J 1 (Quiver.Total C)]
  [T2Space (Quiver.Total C)] in
/-- **Cutoff integrals under an essential equivalence.** Let `F : C ⥤ D` be a fully faithful,
topologically essentially surjective functor whose object map is a `C^n` local diffeomorphism,
`n ≠ 0`, preserving orientation from `oC` to `o`. Let `D` be a groupoid whose source and target
are `C^n` local diffeomorphisms of Hausdorff manifolds preserving `o`, and `C` a groupoid on a
Hausdorff manifold of objects whose source is a local homeomorphism and whose target is
continuous. Let `ω` be a continuous invariant top form on the objects of `D` supported in the orbit
of a compact set. Then `∫_C c • F^*ω = ∫_D d • ω` for continuous cutoff functions `c` of `C` and
`d` of `D`. -/
theorem integralTopForm_smul_mpullback_obj_eq_of_isCutoff
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (hsD : IsLocalDiffeomorph JD ID n (Quiver.Total.left : Quiver.Total D → D))
    (htD : IsLocalDiffeomorph JD ID n (Quiver.Total.right : Quiver.Total D → D)) (hn : n ≠ 0)
    {o : Manifold.Orientation ID D (Fin k)} {oT : Manifold.Orientation JD (Quiver.Total D) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    (F : C ⥤ D) [F.Full] [F.Faithful] (hFo : IsLocalDiffeomorph I ID n F.obj)
    {oC : Manifold.Orientation I C (Fin k)}
    (hFor : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oC o F.obj x)
    (hF : F.IsTopologicallyEssSurj)
    {ω : RoughForm ID D ℝ k} (hω : IsSmoothForm ID 0 ω)
    (hωinv : mpullback JD ID Quiver.Total.left ω = mpullback JD ID Quiver.Total.right ω)
    {K : Set D} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := ED [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    {c : C → ℝ} (hc : IsCutoff c) (hcc : Continuous c) {d : D → ℝ} (hd : IsCutoff d)
    (hdc : Continuous d) :
    integralTopForm oC (fun x ↦ c x • mpullback I ID F.obj ω x) =
      integralTopForm o (fun y ↦ d y • ω y) := by
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace D := Manifold.locallyCompact_of_finiteDimensional ID
  have := hF.essSurj
  obtain ⟨K', hK', hKK'⟩ := hF.exists_isCompact_forall_mem_exists_nonempty_hom hK
  have hcω := hc.isCompact_tsupport_smul ht hK'
    (tsupport_mpullback_obj_subset (I := I) F hFo.contMDiff.continuous hKK' hωK)
  -- Integrating along `F.obj` pushes `c` forward to its fibre sums `φ`.
  rw [hFo.integralTopForm_fun_smul_mpullback hn hFor hcc hω hcω]
  set φ : D → ℝ := fun y ↦ ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x
  -- `φ • ω` vanishes off the image of the compact support of `c • F^*ω`.
  have hφω : IsCompact (_root_.tsupport (α := ED [⋀^Fin k]→L[ℝ] ℝ) fun y ↦ φ y • ω y) := by
    have hL := hcω.image hFo.contMDiff.continuous
    refine hL.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy ↦ ?_) hL.isClosed)
    have hy' := mem_support.1 hy
    obtain ⟨x, hx, hcx⟩ := exists_ne_zero_of_finsum_mem_ne_zero (left_ne_zero_of_smul hy')
    refine ⟨x, subset_tsupport _ (mem_support.2 (smul_ne_zero hcx fun h ↦ ?_)), hx⟩
    exact right_ne_zero_of_smul hy'
      (mem_singleton_iff.1 hx ▸ ((hFo x).mpullback_apply_eq_zero_iff hn).1 h)
  -- The values of `φ` at the targets of the arrows out of each object sum to one.
  rw [integralTopForm_smul_eq_mul_of_isCutoff hsD htD hn hos hot hω hωinv
    (hc.continuous_finsum_mem_preimage_obj hcc ht hFo.isLocalHomeomorph hF) hφω
    (fun y _ ↦ hc.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_one hs F y) hd
    hdc, one_mul]

/-- **The weighted integral is invariant under essential equivalences.** Let `F : C ⥤ D` be a
fully faithful, topologically essentially surjective functor, smooth on total arrows, whose object
map is a `C^n` local diffeomorphism, `n ≠ 0`, preserving orientation from `oC` to `o`. The
groupoids have source and target `C^n` local diffeomorphisms of Hausdorff manifolds, preserving
the orientations `oC` and `o` of their objects, and continuous cutoff functions. Then for every
continuous invariant top form `ω` on the objects of `D` supported in the orbit of a compact set,
the weighted integral of `F^*ω` over `C` is the weighted integral of `ω` over `D`. -/
theorem weightedIntegral_mpullback_obj
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C))
    (hsD : IsLocalDiffeomorph JD ID n (Quiver.Total.left : Quiver.Total D → D))
    (htD : IsLocalDiffeomorph JD ID n (Quiver.Total.right : Quiver.Total D → D)) (hn : n ≠ 0)
    {oC : Manifold.Orientation I C (Fin k)}
    {oCT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hosC : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oCT oC Quiver.Total.left a)
    (hotC : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oCT oC Quiver.Total.right a)
    {o : Manifold.Orientation ID D (Fin k)} {oT : Manifold.Orientation JD (Quiver.Total D) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    (F : C ⥤ D) [F.Full] [F.Faithful] (hFo : IsLocalDiffeomorph I ID n F.obj)
    (hFor : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oC o F.obj x)
    (hFT : MDifferentiable J JD F.toPrefunctor.mapTotal) (hF : F.IsTopologicallyEssSurj)
    (hC : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c) (hD : ∃ d : D → ℝ, IsCutoff d ∧ Continuous d)
    {ω : RoughForm ID D ℝ k} (hω : IsSmoothForm ID 0 ω)
    (hωinv : mpullback JD ID Quiver.Total.left ω = mpullback JD ID Quiver.Total.right ω)
    {K : Set D} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := ED [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K)) :
    weightedIntegral oC (mpullback I ID F.obj ω) = weightedIntegral o ω := by
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  have h1n : (0 : WithTop ℕ∞) + 1 ≤ n := by
    rw [zero_add]
    exact ENat.one_le_iff_ne_zero_withTop.2 hn
  obtain ⟨c, hc, hcc⟩ := hC
  obtain ⟨d, hd, hdc⟩ := hD
  obtain ⟨K', hK', hKK'⟩ := hF.exists_isCompact_forall_mem_exists_nonempty_hom hK
  rw [weightedIntegral_eq hs ht hn hosC hotC (hω.mpullback (hFo.contMDiff.of_le h1n))
      (mpullback_left_mpullback_obj_eq_mpullback_right F (hs.contMDiff.mdifferentiable hn)
        (ht.contMDiff.mdifferentiable hn) (hsD.contMDiff.mdifferentiable hn)
        (htD.contMDiff.mdifferentiable hn) (hFo.contMDiff.mdifferentiable hn) hFT hωinv) hK'
      (tsupport_mpullback_obj_subset F hFo.contMDiff.continuous hKK' hωK) hc hcc,
    weightedIntegral_eq hsD htD hn hos hot hω hωinv hK hωK hd hdc]
  exact integralTopForm_smul_mpullback_obj_eq_of_isCutoff hs.isLocalHomeomorph
    ht.contMDiff.continuous hsD htD hn hos hot F hFo hFor hF hω hωinv hK hωK hc hcc hd hdc

end TauCeti.Quiver

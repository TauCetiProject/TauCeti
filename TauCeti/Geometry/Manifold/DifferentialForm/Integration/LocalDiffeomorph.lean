/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.OpenPartialHomeomorph.Support
import TauCeti.Topology.SeparatedMap

/-!
# Integrating pullbacks along local diffeomorphisms against weights

Let `f : M → N` be a local diffeomorphism between oriented manifolds which preserves orientation
at every point, let `ω` be a continuous top form on `N`, and let `g` be a continuous weight on `M`
such that `g • f^*ω` has compact support. Then

$$\int_M g\, f^*\omega = \int_N \Big(\sum_{f(z) = y} g(z)\Big)\, \omega(y)$$

(`IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback`): integrating against `f^*ω`
pushes the weight forward to its sum over the fibres of `f`. Only the points of each fibre where
`g • f^*ω` does not vanish contribute, and there are finitely many of them, since a compact set
meets each fibre of a local homeomorphism in a finite set.

The case of the constant weight on a compact manifold is a count of preimages, as in the integral
formula for the degree (`IsLocalDiffeomorph.integralTopForm_mpullback_eq_ncard_mul`). The weights
allow `f` to be neither proper nor injective, nor `M` compact: the source and target maps of an
étale groupoid are local diffeomorphisms of this kind, and a cutoff function on the objects of a
proper étale groupoid gives such weights on its arrows. This is how the integral of an invariant
form on a proper étale groupoid is shown not to depend on the cutoff function used to define it.

The proof splits `g` by a partition of unity into weights supported in open sets on which `f`
restricts to a partial diffeomorphism. On each of them the fibre sum is the weight composed with
the inverse partial diffeomorphism, and the change of variables formula along an open partial
homeomorphism applies
(`OpenPartialHomeomorph.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt`).

## Main results

* `IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback`: the integral of `g • f^*ω` is
  the integral of the fibre sum of `g` times `ω`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 16 (integration of top forms by partitions of unity, and its invariance
  under orientation-preserving diffeomorphisms).
-/

public section

noncomputable section

open Set Function
open scoped Manifold Topology

namespace TauCeti

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {k : ℕ} {n : WithTop ℕ∞}

/-- **One sheet: change of variables.** Let `e` be an open partial homeomorphism agreeing with an
orientation-preserving local diffeomorphism `f`, and let `g` be a continuous weight with compact
support in its source. Then `g • f^*ω` and the fibre sum of `g` times `ω` are integrable for a
continuous top form `ω`, with the same integral. -/
private theorem integralTopForm_fun_smul_mpullback_of_tsupport_subset [T2Space N]
    {o : Manifold.Orientation I M (Fin k)} {o' : Manifold.Orientation J N (Fin k)} {f : M → N}
    (hf : IsLocalDiffeomorph I J n f) (hn : n ≠ 0)
    (hfo : ∀ z, Manifold.Orientation.IsOrientationPreservingAt o o' f z)
    (e : OpenPartialHomeomorph M N) (hfe : EqOn f e e.source) {g : M → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hge : tsupport g ⊆ e.source) {ω : RoughForm J N ℝ k}
    (hω : IsSmoothForm J 0 ω) :
    IntegrableTopForm (I := I) (fun z ↦ g z • mpullback I J f ω z) ∧
      IntegrableTopForm (I := J) (fun y ↦ (∑ᶠ z ∈ f ⁻¹' {y}, g z) • ω y) ∧
      integralTopForm o (fun z ↦ g z • mpullback I J f ω z) =
        integralTopForm o' (fun y ↦ (∑ᶠ z ∈ f ⁻¹' {y}, g z) • ω y) := by
  set G : N → ℝ := fun y ↦ ∑ᶠ z ∈ f ⁻¹' {y}, g z
  -- On the sheet, the fibre sum of `g` is `g` read in `e.symm` and extended by `0`.
  have hGe : G = e.symm.source.indicator (g ∘ e.symm) :=
    funext (e.finsum_mem_preimage_singleton_eq_indicator hfe ((subset_tsupport g).trans hge))
  have hge' : tsupport g ⊆ e.symm.target := hge
  have hGc : Continuous G := hGe ▸ e.symm.continuous_indicator_comp hg hgc hge'
  have hGs : tsupport G ⊆ e '' tsupport g :=
    hGe ▸ e.symm.tsupport_indicator_comp_subset_image hgc hge'
  have hGK : IsCompact (tsupport G) := (hgc.image_of_continuousOn
    (e.continuousOn.mono hge)).of_isClosed_subset (isClosed_tsupport _) hGs
  have hGt : tsupport G ⊆ e.target :=
    hGs.trans (image_subset_iff.2 fun z hz ↦ e.map_source (hge hz))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ E' := o.card_eq.symm.trans o'.card_eq
  let b := Module.finBasisOfFinrankEq ℝ E' (by simpa using o'.card_eq.symm)
  have hGω_t : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ) (fun y ↦ G y • ω y) ⊆ tsupport G :=
    tsupport_smul_subset_left _ _
  have hGω : IntegrableTopForm (I := J) (fun y ↦ G y • ω y) :=
    (hω.fun_smul (contMDiff_zero_iff.2 hGc)).integrableTopForm
      (hGK.of_isClosed_subset (isClosed_tsupport _) hGω_t) b
  have hψ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (fun z ↦ g z • mpullback I J f ω z) ⊆
      e.source := (tsupport_smul_subset_left _ _).trans hge
  -- On the source of `e`, the weight is the fibre sum read at the image point.
  have hψφ (z : M) (hz : z ∈ e.source) :
      g z • mpullback I J f ω z = mpullback I J f (fun y ↦ G y • ω y) z := by
    rw [mpullback_fun_smul, hGe]
    dsimp only
    rw [e.symm_source, hfe hz, indicator_of_mem (e.map_source hz), Function.comp_apply,
      e.left_inv hz]
  exact ⟨e.integrableTopForm_of_eq_mpullback hfe (fun z _ ↦ hf.mdifferentiable hn z) hdim hGω
      (hGω_t.trans hGt) hψ hψφ, hGω,
    e.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt hfe (fun z _ ↦ hfo z) hGω
      (hGω_t.trans hGt) hψ hψφ⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [FiniteDimensional ℝ E'] [IsManifold J 1 N] in
/-- **Splitting fibre sums.** Let `ρ` be a finite family of functions summing to one on the
support `L` of `g • f^*ω`, a compact set. Then the fibre sum of `g` times `ω` is the sum of the
fibre sums of the `ρ i * g` times `ω`: over a point where `ω` does not vanish, the points of the
fibre where `g` does not vanish lie in `L`, and there are finitely many of them. -/
private theorem finsum_mem_preimage_singleton_smul_eq_sum [T2Space N] {f : M → N}
    (hf : IsLocalDiffeomorph I J n f) (hn : n ≠ 0) {g : M → ℝ} {ω : RoughForm J N ℝ k}
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      (fun z ↦ g z • mpullback I J f ω z)))
    {ι : Type*} [Fintype ι] (ρ : ι → M → ℝ)
    (hρ : ∀ z ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (fun z ↦ g z • mpullback I J f ω z),
      ∑ i, ρ i z = 1) (y : N) :
    (∑ᶠ z ∈ f ⁻¹' {y}, g z) • ω y = ∑ i, (∑ᶠ z ∈ f ⁻¹' {y}, ρ i z * g z) • ω y := by
  classical
  set L := _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (fun z ↦ g z • mpullback I J f ω z)
  rw [← Finset.sum_smul]
  by_cases hy : ω y = 0
  · rw [hy, smul_zero, smul_zero]
  have hS : (f ⁻¹' {y} ∩ L).Finite := hf.isLocalHomeomorph.isLocallyInjective
    |>.finite_preimage_singleton_inter (hc.inter_left (isClosed_singleton.preimage
      hf.contMDiff.continuous))
  -- Sums over the fibre of functions vanishing at its points outside `L` are sums over `L`.
  have hsum (w : M → ℝ) (hw : ∀ z ∈ f ⁻¹' {y}, w z ≠ 0 → z ∈ L) :
      ∑ᶠ z ∈ f ⁻¹' {y}, w z = ∑ z ∈ hS.toFinset, w z := by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hS, ← finsum_mem_inter_support w (f ⁻¹' {y}),
      ← finsum_mem_inter_support w (f ⁻¹' {y} ∩ L)]
    refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext z
    exact ⟨fun ⟨hz, hwz⟩ ↦ ⟨⟨hz, hw z hz hwz⟩, hwz⟩, fun ⟨⟨hz, _⟩, hwz⟩ ↦ ⟨hz, hwz⟩⟩
  have hgL (z : M) (hz : z ∈ f ⁻¹' {y}) (hgz : g z ≠ 0) : z ∈ L := by
    refine subset_tsupport _ (?_ : (g z • mpullback I J f ω z : E [⋀^Fin k]→L[ℝ] ℝ) ≠ 0)
    rw [Ne, smul_eq_zero, not_or, (hf z).mpullback_apply_eq_zero_iff hn, mem_singleton_iff.1 hz]
    exact ⟨hgz, hy⟩
  rw [hsum g hgL, Finset.sum_congr rfl fun i _ ↦ hsum (fun z ↦ ρ i z * g z) fun z hz hgz ↦
    hgL z hz (right_ne_zero_of_mul hgz), Finset.sum_comm]
  refine congrArg (· • ω y) (Finset.sum_congr rfl fun z hz ↦ ?_)
  rw [← Finset.sum_mul, hρ z ((Set.Finite.mem_toFinset hS).1 hz).2, one_mul]

/-- **Fibre sums under integration along a local diffeomorphism.** Let `f : M → N` be a `C^n`
local diffeomorphism, `n ≠ 0`, between Hausdorff manifolds, preserving orientation at every point
from `o` to `o'`. Let `ω` be a continuous top form on `N` and `g` a continuous function on `M`
such that `g • f^*ω` has compact support. Then
`∫_M g • f^*ω = ∫_N (y ↦ ∑ᶠ z ∈ f⁻¹{y}, g z) • ω`. -/
theorem _root_.IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback [T2Space M] [T2Space N]
    {o : Manifold.Orientation I M (Fin k)} {o' : Manifold.Orientation J N (Fin k)} {f : M → N}
    (hf : IsLocalDiffeomorph I J n f) (hn : n ≠ 0)
    (hfo : ∀ z, Manifold.Orientation.IsOrientationPreservingAt o o' f z) {g : M → ℝ}
    (hg : Continuous g) {ω : RoughForm J N ℝ k} (hω : IsSmoothForm J 0 ω)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      (fun z ↦ g z • mpullback I J f ω z))) :
    integralTopForm o (fun z ↦ g z • mpullback I J f ω z) =
      integralTopForm o' (fun y ↦ (∑ᶠ z ∈ f ⁻¹' {y}, g z) • ω y) := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  set L := _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (fun z ↦ g z • mpullback I J f ω z)
  -- Cover `L` by finitely many sheets of `f`, and split `g` by a subordinate partition of unity.
  choose Φ hΦ _ hfΦ using fun z ↦ (hf z).exists_partialDiffeomorph_eqOn isOpen_univ (mem_univ z)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun z ↦ (Φ z).source) (fun z ↦ (Φ z).open_source)
    fun z _ ↦ mem_iUnion.2 ⟨z, hΦ z⟩
  obtain ⟨ρ, hρ, hρc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hc
    (fun i : t ↦ (Φ i).source) (fun _ ↦ (Φ _).open_source) (locallyFinite_of_finite _)
    fun z hz ↦ by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  have hρ1 (z : M) (hz : z ∈ L) : ∑ i, ρ i z = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hz
  -- Each piece `ρ i * g` lives on one sheet.
  have hpiece (i : t) := integralTopForm_fun_smul_mpullback_of_tsupport_subset (o := o) (o' := o')
    hf hn hfo (Φ i).toOpenPartialHomeomorph (hfΦ i) ((ρ i).continuous.mul hg)
    ((hρc i).mul_right) ((tsupport_mul_subset_left).trans (hρ i)) hω
  calc integralTopForm o (fun z ↦ g z • mpullback I J f ω z)
      = integralTopForm o (∑ i, fun z ↦ (ρ i z * g z) • mpullback I J f ω z) := by
        refine congrArg _ ((RoughForm.eq_sum_fun_smul _ (fun i ↦ ρ i) hρ1).trans ?_)
        funext z
        simp only [Finset.sum_apply, mul_smul]
    _ = ∑ i, integralTopForm o (fun z ↦ (ρ i z * g z) • mpullback I J f ω z) :=
        integralTopForm_sum o _ _ fun i _ ↦ (hpiece i).1
    _ = ∑ i, integralTopForm o' (fun y ↦ (∑ᶠ z ∈ f ⁻¹' {y}, ρ i z * g z) • ω y) :=
        Finset.sum_congr rfl fun i _ ↦ (hpiece i).2.2
    _ = integralTopForm o' (∑ i, fun y ↦ (∑ᶠ z ∈ f ⁻¹' {y}, ρ i z * g z) • ω y) :=
        (integralTopForm_sum o' _ _ fun i _ ↦ (hpiece i).2.1).symm
    _ = integralTopForm o' (fun y ↦ (∑ᶠ z ∈ f ⁻¹' {y}, g z) • ω y) := by
        refine congrArg _ (funext fun y ↦ ?_)
        rw [Finset.sum_apply, finsum_mem_preimage_singleton_smul_eq_sum hf hn hc (fun i ↦ ρ i) hρ1]

end TauCeti

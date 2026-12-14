/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Basic
public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.Quotient
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.Groupoid.Cutoff
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Weighted integrals over groupoids presenting a manifold

Let `C` be a groupoid whose objects form a Hausdorff manifold, and let `π : C → Y` be a surjective
local diffeomorphism onto a Hausdorff manifold `Y` whose fibres are the isomorphism classes of `C`:
`π x = π y` exactly when there is an arrow `x ⟶ y`. Then `C` presents `Y`, as the action groupoid
of a free properly discontinuous action presents its orbit manifold, except that the isotropy
groups of `C` need not be trivial; suppose they all have the same finite order `m`. A form `η` on
`Y` pulls back to an invariant form `π^* η` on the objects, and its weighted integral
(`TauCeti.Quiver.weightedIntegral`) is the ordinary integral over `Y`, divided by the order of
the isotropy:

`∫_C π^* η = m⁻¹ ∫_Y η`

(`TauCeti.Quiver.weightedIntegral_mpullback_eq_inv_natCast_mul`).

The proof integrates along `π`. For a cutoff function `c`, the integral of `c • π^* η` is the
integral over `Y` of the fibre sums of `c` times `η`
(`IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback`). The fibre of `π` through `x` is the
isomorphism class of `x`. Each object of the class is the target of exactly `m` arrows out of `x`,
and the values of `c` at the targets of these arrows sum to one, so the values of `c` on the class
sum to `m⁻¹` (`TauCeti.Quiver.IsCutoff.finsum_mem_setOf_nonempty_hom_eq_inv`). This holds for
every cutoff function (`TauCeti.Quiver.integralTopForm_smul_mpullback_eq_inv_natCast_mul`), so
it does not use the invariance of `π^* η`.

Both cases of interest are action groupoids `G ⋉ X` of discrete groups in which every stabilizer
has `m` elements (`TauCeti.ActionGroupoid.weightedIntegral_mpullback_eq_inv_natCast_mul`):

* for `m = 1`, the weighted integral over the action groupoid of a free properly discontinuous
  action is the ordinary integral over the orbit manifold `X ⧸ G`, with its descended orientation
  (`TauCeti.ActionGroupoid.weightedIntegral_mpullback_quotientMk`). This compares orbifold
  integration with integration over a manifold;
* for the groupoid `K × N ⇒ N` of a finite group `K` acting trivially on a manifold `N`, with
  `π` the identity, it is `|K|⁻¹ ∫_N η`: the ineffective isotropy is retained, and changes the
  integral by the factor `|K|⁻¹`.

## Main results

* `TauCeti.Quiver.integralTopForm_smul_mpullback_eq_inv_natCast_mul`: the integral of `c • π^* η`
  is `m⁻¹ ∫_Y η` for every continuous cutoff function `c`.
* `TauCeti.Quiver.weightedIntegral_mpullback_eq_inv_natCast_mul`: the weighted integral of
  `π^* η` is `m⁻¹ ∫_Y η`.
* `TauCeti.ActionGroupoid.weightedIntegral_mpullback_eq_inv_natCast_mul`: the same for the action
  groupoid of a discrete group whose stabilizers all have `m` elements.
* `TauCeti.ActionGroupoid.weightedIntegral_mpullback_quotientMk`: on a free quotient, the weighted
  integral is the integral over the orbit manifold.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (integration on proper étale groupoids with cutoff functions).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Section 2.1 (integration on orbifolds).
-/

public section

noncomputable section

open Set Function CategoryTheory
open scoped ContDiff Manifold Topology

namespace TauCeti.Quiver

variable {E EY H HY C Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  [CategoryTheory.Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)]
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y] [T2Space Y]
  {k : ℕ} {n : WithTop ℕ∞} {π : C → Y}

omit [FiniteDimensional ℝ EY] [IsManifold I 1 C] [T2Space C] [TopologicalSpace (Quiver.Total C)]
  [IsManifold IY 1 Y] [T2Space Y] in
/-- A form pulled back from `Y` along an open map `π` whose fibres are the isomorphism classes has
its support in the orbit of a compact set, if its support in `Y` is compact. -/
private theorem exists_isCompact_tsupport_mpullback_subset (hπ : Continuous π)
    (hπo : IsOpenMap π) (hπs : Surjective π) (hπC : ∀ x y, π x = π y ↔ Nonempty (x ⟶ y))
    {η : RoughForm IY Y ℝ k} (hηc : IsCompact (_root_.tsupport (α := EY [⋀^Fin k]→L[ℝ] ℝ) η)) :
    ∃ K : Set C, IsCompact K ∧ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (mpullback I IY π η) ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K) := by
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKη⟩ := hπo.exists_isCompact_subset_image hηc fun y _ ↦ hπs y
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  obtain ⟨z, hzK, hzx⟩ := hKη (RoughForm.tsupport_mpullback_subset_preimage hπ η hx)
  obtain ⟨f⟩ := (hπC z x).1 hzx
  exact ⟨⟨z, x, f⟩, hzK, rfl⟩

/-- **The integral of a cutoff function times a form pulled back from the orbit manifold.** Let
`C` be a groupoid whose source is a local homeomorphism and whose target is continuous, and let
`π : C → Y` be a surjective orientation-preserving `C^n` local diffeomorphism, `n ≠ 0`, between
Hausdorff manifolds, whose fibres are the isomorphism classes of `C`. If every object has `m`
automorphisms, then for every continuous cutoff function `c` and every continuous compactly
supported top form `η` on `Y`, `∫ c • π^* η = m⁻¹ ∫_Y η`. -/
theorem integralTopForm_smul_mpullback_eq_inv_natCast_mul
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (hπ : IsLocalDiffeomorph I IY n π) (hn : n ≠ 0) (hπs : Surjective π)
    (hπC : ∀ x y, π x = π y ↔ Nonempty (x ⟶ y)) {m : ℕ} (hm : ∀ x : C, Nat.card (x ⟶ x) = m)
    {o : Manifold.Orientation I C (Fin k)} {oY : Manifold.Orientation IY Y (Fin k)}
    (hπo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o oY π x)
    {η : RoughForm IY Y ℝ k} (hη : IsSmoothForm IY 0 η)
    (hηc : IsCompact (_root_.tsupport (α := EY [⋀^Fin k]→L[ℝ] ℝ) η))
    {c : C → ℝ} (hc : IsCutoff c) (hcc : Continuous c) :
    integralTopForm o (fun x ↦ c x • mpullback I IY π η x) =
      (m : ℝ)⁻¹ * integralTopForm oY η := by
  obtain ⟨K, hK, hKη⟩ := exists_isCompact_tsupport_mpullback_subset (I := I)
    hπ.contMDiff.continuous hπ.isOpenMap hπs hπC hηc
  -- Integrate along `π`: the fibre sums of `c` are `m⁻¹`.
  rw [hπ.integralTopForm_fun_smul_mpullback hn hπo hcc hη (hc.isCompact_tsupport_smul ht hK hKη),
    ← integralTopForm_smul]
  refine congrArg _ (funext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := hπs y
  have hfib : π ⁻¹' {π x} = {y | Nonempty (x ⟶ y)} := by
    ext y
    exact eq_comm.trans (hπC x y)
  rw [hfib, hc.finsum_mem_setOf_nonempty_hom_eq_inv hs x, hm x]
  rfl

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [ChartedSpace H' (Quiver.Total C)] [IsManifold J 1 (Quiver.Total C)] [T2Space (Quiver.Total C)]

/-- **The weighted integral of a form pulled back from the orbit manifold.** Let `C` be a groupoid
whose source and target are `C^n` local diffeomorphisms, `n ≠ 0`, of Hausdorff manifolds, with a
continuous cutoff function and an orientation `oT` of the arrows from which the source preserves
the orientation `o` of the objects. Let `π : C → Y` be a surjective `C^n` local diffeomorphism
onto a Hausdorff manifold, preserving orientation from `o` to `oY`, whose fibres are the
isomorphism classes of `C`. If every object has `m` automorphisms, then the weighted integral of
the pullback of a continuous compactly supported top form `η` on `Y` is `m⁻¹ ∫_Y η`. -/
theorem weightedIntegral_mpullback_eq_inv_natCast_mul
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    (hcut : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c)
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hπ : IsLocalDiffeomorph I IY n π) (hπs : Surjective π)
    (hπC : ∀ x y, π x = π y ↔ Nonempty (x ⟶ y)) {m : ℕ} (hm : ∀ x : C, Nat.card (x ⟶ x) = m)
    {oY : Manifold.Orientation IY Y (Fin k)}
    (hπo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o oY π x)
    {η : RoughForm IY Y ℝ k} (hη : IsSmoothForm IY 0 η)
    (hηc : IsCompact (_root_.tsupport (α := EY [⋀^Fin k]→L[ℝ] ℝ) η)) :
    weightedIntegral o (mpullback I IY π η) = (m : ℝ)⁻¹ * integralTopForm oY η := by
  obtain ⟨c, hc, hcc⟩ := hcut
  -- `π` identifies the source and the target of every arrow.
  have hcomp : π ∘ Quiver.Total.left = π ∘ Quiver.Total.right :=
    funext fun a ↦ (hπC a.left a.right).2 ⟨a.hom⟩
  have hot (a : Quiver.Total C) :
      Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a := by
    have h := (hπo a.left).comp (hos a)
    rw [hcomp] at h
    exact (hπo a.right).of_comp h ((ht a).mdifferentiableAt hn)
  have hinv : mpullback J I Quiver.Total.left (mpullback I IY π η) =
      mpullback J I Quiver.Total.right (mpullback I IY π η) := by
    rw [← mpullback_comp (hs.mdifferentiable hn) (hπ.mdifferentiable hn),
      ← mpullback_comp (ht.mdifferentiable hn) (hπ.mdifferentiable hn), hcomp]
  obtain ⟨K, hK, hKη⟩ := exists_isCompact_tsupport_mpullback_subset (I := I)
    hπ.contMDiff.continuous hπ.isOpenMap hπs hπC hηc
  have hη' : IsSmoothForm I 0 (mpullback I IY π η) :=
    hη.mpullback (hπ.contMDiff.of_le (by simpa using ENat.one_le_iff_ne_zero_withTop.mpr hn))
  rw [weightedIntegral_eq hs ht hn hos hot hη' hinv hK hKη hc hcc]
  exact integralTopForm_smul_mpullback_eq_inv_natCast_mul hs.isLocalHomeomorph
    ht.contMDiff.continuous hπ hn hπs hπC hm hπo hη hηc hc hcc

end TauCeti.Quiver

namespace TauCeti.ActionGroupoid

open MulAction

variable {E EY H HY G X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [MulAction G X]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [SecondCountableTopology X]
  [ContMDiffConstSMul I ∞ G X] [ProperSMul G X]
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y] [T2Space Y] {k : ℕ}

/-- **Weighted integrals over the action groupoid of a discrete group with stabilizers of one
order.** Let a discrete group `G` act properly by smooth maps on a second countable manifold `X`,
and let `π : X → Y` be a surjective smooth local diffeomorphism onto a Hausdorff
manifold whose fibres are the `G`-orbits, for instance the projection to the orbit manifold of a
free action. If every stabilizer has `m` elements, then for every orientation
`o` of the objects of `G ⋉ X` from which `π` preserves an orientation `oY` of `Y`, the weighted
integral of the pullback of a continuous compactly supported top form `η` on `Y` is
`m⁻¹ ∫_Y η`. -/
theorem weightedIntegral_mpullback_eq_inv_natCast_mul {π : X → Y}
    (hπ : IsLocalDiffeomorph I IY ∞ π) (hπs : Function.Surjective π)
    (hπG : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) {m : ℕ}
    (hm : ∀ x : X, Nat.card (stabilizer G x) = m)
    {o : Manifold.Orientation I (ActionCategory G X) (Fin k)}
    {oY : Manifold.Orientation IY Y (Fin k)}
    (hπo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o oY
      (fun x : ActionCategory G X ↦ π x.back) x)
    {η : RoughForm IY Y ℝ k} (hη : IsSmoothForm IY 0 η)
    (hηc : IsCompact (_root_.tsupport (α := EY [⋀^Fin k]→L[ℝ] ℝ) η)) :
    Quiver.weightedIntegral o (mpullback I IY (fun x : ActionCategory G X ↦ π x.back) η) =
      (m : ℝ)⁻¹ * integralTopForm oY η := by
  have : T2Space X := t2Space_of_properSMul_of_t1Group (G := G)
  have hs := isLocalDiffeomorph_source I ∞ G X
  have ht := isLocalDiffeomorph_target I ∞ G X
  have : LocallyCompactSpace (ActionCategory G X) :=
    Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨c, hc, hcc⟩ := Quiver.exists_isCutoff_contMDiff (n := ⊤)
    ((isProperMap_source_target_iff G X).2 inferInstance) hs ht
  -- The arrows are oriented by pulling back `o` along the source.
  let oT := o.pullback (hs.contMDiff.of_le (by simp)) (hs.isInvertible_mfderiv (by simp))
    o.card_eq
  have hπ' : IsLocalDiffeomorph I IY ∞ fun x : ActionCategory G X ↦ π x.back := fun x ↦ by
    simpa only [Function.comp_def, objectDiffeomorph_apply] using
      IsLocalDiffeomorphAt.comp (hf := (objectDiffeomorph I ∞ G X).isLocalDiffeomorph x)
        (hg := hπ (objectDiffeomorph I ∞ G X x))
  refine Quiver.weightedIntegral_mpullback_eq_inv_natCast_mul hs ht (by simp)
    ⟨c, hc, hcc.continuous⟩ (oT := oT) (Manifold.Orientation.isOrientationPreservingAt_pullback _ _
      _ _) hπ' (fun y ↦ ?_) (fun x y ↦ ?_) (fun x ↦ ?_) hπo hη hηc
  · obtain ⟨x, rfl⟩ := hπs y
    exact ⟨ActionCategory.objEquiv G X x, rfl⟩
  · obtain ⟨x, rfl⟩ := (ActionCategory.objEquiv G X).surjective x
    obtain ⟨y, rfl⟩ := (ActionCategory.objEquiv G X).surjective y
    rw [ActionCategory.nonempty_hom_iff]
    exact hπG x y
  · obtain ⟨x, rfl⟩ := (ActionCategory.objEquiv G X).surjective x
    rw [← hm x]
    exact (Nat.card_congr ((ActionCategory.stabilizerMulEquivAut G x).toEquiv.trans
      (Aut.isoEquiv.trans (Groupoid.isoEquivHom _ _)))).symm

end TauCeti.ActionGroupoid

namespace TauCeti.ActionGroupoid

open MulAction

variable {E H G X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [MulAction G X]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X] [ContMDiffConstSMul I ∞ G X]
  [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] [IsCancelSMul G X] {k : ℕ}

/-- **On a free quotient the weighted integral is the integral over the orbit manifold.** Let a
discrete group `G` act freely and properly discontinuously by smooth maps on a Hausdorff second
countable manifold `X`, preserving an orientation `oX`. Orient the objects of `G ⋉ X` by `oX`,
through their identification with `X`, and the orbit manifold `X ⧸ G` by the descended
orientation. Then the weighted integral over `G ⋉ X` of the pullback of a continuous compactly
supported top form `η` on `X ⧸ G` is the integral of `η`. -/
theorem weightedIntegral_mpullback_quotientMk {oX : Manifold.Orientation I X (Fin k)}
    (hoX : ∀ (g : G) x, Manifold.Orientation.IsOrientationPreservingAt oX oX (g • ·) x)
    {η : RoughForm I (orbitRel.Quotient G X) ℝ k} (hη : IsSmoothForm I 0 η)
    (hηc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) η)) :
    Quiver.weightedIntegral
        (oX.pullback ((objectDiffeomorph I ∞ G X).contMDiff.of_le (by simp))
          (fun _ ↦ (objectDiffeomorph I ∞ G X).isInvertible_mfderiv (by simp)) oX.card_eq)
        (mpullback I I (fun x : ActionCategory G X ↦ Quotient.mk (orbitRel G X) x.back) η) =
      integralTopForm (oX.quotient hoX) η := by
  have : ProperSMul G X := properlyDiscontinuousSMul_iff_properSMul.1 inferInstance
  have hq := TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := G) (M := X)
  rw [weightedIntegral_mpullback_eq_inv_natCast_mul hq Quotient.mk_surjective (fun x y ↦ ?_)
    (m := 1) (fun x ↦ ?_) (fun x ↦ ?_) hη hηc, Nat.cast_one, inv_one, one_mul]
  · rw [Quotient.eq, orbitRel_apply, mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
      fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩
  · rw [IsCancelSMul.stabilizer_eq_bot, Subgroup.card_bot]
  · have h := (Manifold.Orientation.isOrientationPreservingAt_quotientMk oX hoX
      (objectDiffeomorph I ∞ G X x)).comp
      (Manifold.Orientation.isOrientationPreservingAt_pullback oX
        ((objectDiffeomorph I ∞ G X).contMDiff.of_le (by simp))
        (fun _ ↦ (objectDiffeomorph I ∞ G X).isInvertible_mfderiv (by simp)) oX.card_eq x)
    simpa only [Function.comp_def, objectDiffeomorph_apply] using h

end TauCeti.ActionGroupoid

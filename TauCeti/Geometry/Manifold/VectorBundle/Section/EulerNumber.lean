/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The Euler number as a signed count of transverse zeros

Let `M` be a boundaryless manifold of dimension `n + 1`, modelled on a real normed space `X` and
oriented by a smooth orientation `oM`, and let `E → M` be a real vector bundle of rank `n + 1` with
orientation `o`. At a zero `z` of a section `s` which is differentiable at `z` and whose
linearization `Dₛ(z) : T_z M → E_z` (`TauCeti.sectionLinearization`) is invertible, the local index
of `s` (`TauCeti.VectorBundleOrientation.sectionIndex`, with respect to the homological orientation
of `oM`) is the orientation sign of `Dₛ(z)`: it is `1` if `Dₛ(z)` carries the orientation of `T_z M`
to that of `E_z`, and `-1` otherwise.

Combined with the sum-of-local-indices formula
`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`, this
evaluates the Euler class of `E` on the fundamental class of a compact `M` as the signed count of
the zeros of a continuous section with finitely many zeros, all transverse. Such sections
exist when the bundle is smooth
(`TauCeti.exists_contMDiffSection_regular_finite_zero_of_finrank_eq`).

The proof reads the section in the preferred chart `φ` at `z`, composed with the linear
equivalence `Λ = e_z ∘ Dₛ(z) : X ≃ F` given by the linearization followed by the preferred
trivialization `e` at `z`. In these coordinates the section has derivative the identity at the
image of `z`, so `TauCeti.VectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt`
computes the local index as `1`, once the coordinate chart `Λ ∘ φ` is known to carry the local
orientation of `oM` at `z` to the local orientation of `F` selected by the orientation that `e`
reads on the fibres near `z`. Local orientations selected by oriented charts are defined for charts
in Euclidean spaces, so this is checked for the chart followed by a linear equivalence of `X` with a
Euclidean space
(`TauCeti.localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph`,
`OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart`) and carried over by
a second linear equivalence
(`OpenPartialHomeomorph.localHomologyMap_of_eqOn_continuousLinearEquiv_comp`).

## Main results

* `TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_one` and
  `TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_neg_one`: at a zero
  with invertible linearization, the local index is `1` or `-1` according as the linearization
  preserves or reverses the orientations;
  `TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_ite` combines them at
  a zero with surjective linearization.
* `TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign`: on a compact
  manifold, the Euler class evaluated on the fundamental class is the signed count of the zeros of
  a continuous section with finitely many zeros, all transverse.
* `TauCeti.VectorBundleOrientation.exists_contMDiffSection_eulerClass_eq_sum_sign`:
  a smooth oriented bundle of rank the dimension of a compact oriented manifold has a smooth section
  with finitely many zeros, all transverse, whose signed count is the Euler number.
* `TauCeti.VectorBundleOrientation.sectionIndex_eq_of_linearization_comp_eq`: transverse zeros
  whose linearizations are intertwined by orientation-preserving tangent and fibre equivalences
  have equal local index.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11 and Problem 11-C.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §12.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace VectorBundleOrientation

section LocalIndex

variable {X M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [IsManifold 𝓘(ℝ, X) 1 M] {n : ℕ}
  (hX : finrank ℝ X = n + 1)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (oM : Manifold.Orientation 𝓘(ℝ, X) M (Fin (n + 1))) {s : ∀ x, E x}
  (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))

/-- The preferred chart at `z` followed by a linear equivalence `Λ` to a normed space `F`, centred
at `z`, carries the local orientation at `z` of the homological orientation of `oM` to the local
orientation of `F` at the origin selected by the orientation `ν` of `T_z M` transported along `Λ`.
-/
private theorem localHomologyMap_chartAt_transHomeomorph_toHomologicalOrientation
    {z : M} {ν : _root_.Orientation ℝ X (Fin (n + 1))} (hν : oM.orientationAt z = ν)
    (Λ : X ≃L[ℝ] F) (hz : z ∈ ((chartAt X z).transHomeomorph Λ.toHomeomorph).source) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : ((chartAt X z).transHomeomorph Λ.toHomeomorph).source ↦
            (chartAt X z).transHomeomorph Λ.toHomeomorph x -
              (chartAt X z).transHomeomorph Λ.toHomeomorph z,
          ((chartAt X z).transHomeomorph Λ.toHomeomorph).continuousOn.domRestrict.sub
            continuous_const⟩ : C(((chartAt X z).transHomeomorph Λ.toHomeomorph).source, F))
        (((chartAt X z).transHomeomorph Λ.toHomeomorph).preimage_sub_zero_subset hz) (n + 1)
        ((((chartAt X z).transHomeomorph Λ.toHomeomorph).open_source.isOpenEmbedding_subtypeVal
          |>.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm (oM.toHomologicalOrientation hX z)).val =
      ((ν.map _ Λ.toLinearEquiv).localOrientation hF).val := by
  -- Read the chart in a Euclidean model `K` of `X`, where oriented charts select local
  -- orientations.
  have hK : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  let L : X ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := .ofFinrankEq (hX.trans hK.symm)
  let ψ := (chartAt X z).transHomeomorph ((𝓘(ℝ, X)).toHomeomorph.trans L.toHomeomorph)
  have hzψ : z ∈ ψ.source := mem_chart_source X z
  -- The centred chart, as the composite in the oriented-chart lemma for the identity of `K`.
  have hσ : ((ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ
      (Fin (n + 1))) : _ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))).comp
      ((⟨fun y ↦ y - ψ z, by fun_prop⟩ : C(_, _)).comp ψ.sourceRestrict)) =
      (⟨fun y : ψ.source ↦ ψ y - ψ z, ψ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(ψ.source, EuclideanSpace ℝ (Fin (n + 1)))) :=
    ContinuousMap.ext fun y ↦ congrArg (fun w ↦ w - ψ z) (ψ.sourceRestrict_apply y)
  have hψ := ψ.localHomologyMap_chart_localOrientationOfOrientedChart hzψ
    (ContinuousLinearEquiv.refl ℝ _) (ν.map _ L.toLinearEquiv) hK hK
    (hσ ▸ ψ.preimage_sub_zero_subset hzψ)
  simp only [hσ] at hψ
  have hid : (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toLinearEquiv =
    LinearEquiv.refl ℝ _ := (rfl)
  rw [hid, Orientation.map_refl, Equiv.refl_apply,
    ← localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      oM hX z hν L hK, ← Manifold.Orientation.toHomologicalOrientation_apply] at hψ
  -- The chart followed by `Λ` is `ψ` followed by the linear equivalence `L⁻¹ Λ`.
  have h := ψ.localHomologyMap_of_eqOn_continuousLinearEquiv_comp hzψ (L.symm.trans Λ) _ _ hK hF hψ
    ((chartAt X z).transHomeomorph Λ.toHomeomorph) rfl (fun x _ ↦ by simp [ψ]) hz
  have hL : L.toLinearEquiv.trans (L.symm.trans Λ).toLinearEquiv = Λ.toLinearEquiv := by
    ext v
    simp
  rw [h, ← Orientation.map_trans, hL]

/-- **The local index at an orientation-preserving transverse zero is `1`.** Let `z` be a zero of
a section `s` of an oriented bundle `E` of rank `n + 1` over a manifold oriented by `oM`, at which
`s` is differentiable with invertible linearization `D : T_z M ≃ E_z`. If `D` carries the
orientation of `T_z M` to that of the fibre `E_z`, then the local index of `s` at `z`, with
respect to the homological orientation of `oM`, is `1`. -/
theorem sectionIndex_toHomologicalOrientation_eq_one {z : M} (hz : s z = 0)
    (hsd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (D : TangentSpace 𝓘(ℝ, X) z ≃L[ℝ] E z)
    (hD : (D : TangentSpace 𝓘(ℝ, X) z →L[ℝ] E z) = sectionLinearization (F := F) 𝓘(ℝ, X) id s z)
    (ho : (oM.orientationAt z).map _ D.toLinearEquiv = o z) :
    o.sectionIndex hF (oM.toHomologicalOrientation hX) hs z = 1 := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  set e := trivializationAt F E z
  have hze : z ∈ e.baseSet := mem_baseSet_trivializationAt F E z
  -- The fibre coordinate of `s` in the preferred trivialization is differentiable at `z`.
  have hg : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, F) (fun y ↦ (e ⟨y, s y⟩).2) z :=
    ((mdifferentiableAt_totalSpace_iff 𝓘(ℝ, X) (fun x ↦ TotalSpace.mk' F x (s x))).1 hsd).2
  -- The chart `φ = Λ ∘ chartAt X z`, where `Λ = e_z ∘ D`, in which the section has derivative the
  -- identity at `φ z`.
  let Λ : X ≃L[ℝ] F := D.trans (e.continuousLinearEquivAt ℝ z hze)
  let φ : OpenPartialHomeomorph M F := (chartAt X z).transHomeomorph Λ.toHomeomorph
  have hzφ : z ∈ φ.source := mem_chart_source X z
  have hA := e.hasFDerivAt_comp_chartAt_transHomeomorph_symm_sectionLinearization_id
    hze hz hg Λ fun v ↦ by
    -- `Λ v` is `e_z (D v)` by definition of the composite.
    rw [← hD, ← e.coe_continuousLinearEquivAt_eq hze, ContinuousLinearEquiv.coe_coe]
    exact D.trans_apply _ v
  obtain ⟨U, hUo, hzU, hUz, hUe, hUφ, ho'⟩ := exists_isolating_nhds_of_hasFDerivAt o hF e φ hze hzφ
    hz hA ⟨1, by simpa using AntilipschitzWith.id⟩
  -- The chart carries the manifold orientation to the fibre orientation read in `e`.
  have hmap : (oM.orientationAt z).map _ Λ.toLinearEquiv =
      e.mapOrientation (Fin (n + 1)) hze (o z) := by
    have hΛ : Λ.toLinearEquiv = D.toLinearEquiv.trans (e.linearEquivAt ℝ z hze) := by
      rw [ContinuousLinearEquiv.trans_toLinearEquiv]
      -- `continuousLinearEquivAt.toLinearEquiv` is the same trivialization's `linearEquivAt`;
      -- the former adds continuity fields to the latter, with no change to the linear map.
      rfl
    rw [hΛ]
    refine (Orientation.map_trans D.toLinearEquiv (e.linearEquivAt ℝ z hze)
      (oM.orientationAt z)).trans ?_
    rw [ho, Trivialization.mapOrientation_apply]
  have hφ := localHomologyMap_chartAt_transHomeomorph_toHomologicalOrientation hX hF oM rfl Λ hzφ
  rw [hmap] at hφ
  have hdet : (ContinuousLinearMap.id ℝ F).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rw [sectionIndex_eq_sign_det_of_hasFDerivAt o hF _ hs e φ hUo hzU hUz hz hUe hUφ ho' hφ hA
    (by rw [hdet]; exact one_ne_zero), hdet, sign_one, SignType.coe_one]

/-- **The local index at an orientation-reversing transverse zero is `-1`.** At a zero `z` of `s`
where `s` is differentiable with invertible linearization `D : T_z M ≃ E_z` carrying the
orientation of `T_z M` to the opposite of that of `E_z`, the local index of `s` at `z`, with respect
to the homological orientation of `oM`, is `-1`. -/
theorem sectionIndex_toHomologicalOrientation_eq_neg_one {z : M} (hz : s z = 0)
    (hsd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (D : TangentSpace 𝓘(ℝ, X) z ≃L[ℝ] E z)
    (hD : (D : TangentSpace 𝓘(ℝ, X) z →L[ℝ] E z) = sectionLinearization (F := F) 𝓘(ℝ, X) id s z)
    (ho : (oM.orientationAt z).map _ D.toLinearEquiv = -o z) :
    o.sectionIndex hF (oM.toHomologicalOrientation hX) hs z = -1 := by
  -- For the opposite orientation of the bundle, `D` preserves the orientations.
  have h := sectionIndex_toHomologicalOrientation_eq_one hX (-o) hF oM hs hz hsd D hD
    (by rw [ho, neg_apply])
  rw [sectionIndex_neg] at h
  omega

open Classical in
/-- **The local index at a transverse zero is the orientation sign of the linearization.** At a
zero `z` of `s` where `s` is differentiable with surjective linearization `T_z M → E_z` (hence an
isomorphism, the dimensions being equal), the local index of `s` at `z` is `1` if the linearization
carries the orientation of `T_z M` to that of `E_z`, and `-1` otherwise. -/
theorem sectionIndex_toHomologicalOrientation_eq_ite {z : M} (hz : s z = 0)
    (hsd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (hreg : Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s z)) :
    o.sectionIndex hF (oM.toHomologicalOrientation hX) hs z =
      if ∃ D : TangentSpace 𝓘(ℝ, X) z ≃L[ℝ] E z,
          (D : TangentSpace 𝓘(ℝ, X) z →L[ℝ] E z) = sectionLinearization (F := F) 𝓘(ℝ, X) id s z ∧
            (oM.orientationAt z).map _ D.toLinearEquiv = o z
        then 1 else -1 := by
  split_ifs with h
  · obtain ⟨D, hD, ho⟩ := h
    exact sectionIndex_toHomologicalOrientation_eq_one hX o hF oM hs hz hsd D hD ho
  -- The linearization is a surjection between spaces of the same dimension, hence an
  -- isomorphism, and it reverses the orientations since it does not preserve them.
  have := FiniteDimensional.of_finrank_eq_succ hF
  have := VectorBundle.finiteDimensional ℝ F E z
  obtain ⟨D, hD⟩ : ∃ D : TangentSpace 𝓘(ℝ, X) z ≃L[ℝ] E z,
      (D : TangentSpace 𝓘(ℝ, X) z →L[ℝ] E z) = sectionLinearization (F := F) 𝓘(ℝ, X) id s z :=
    exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective (hX.trans hF.symm) hreg
  rcases Orientation.eq_or_eq_neg ((oM.orientationAt z).map _ D.toLinearEquiv) (o z)
    (by rw [Nat.card_fin, VectorBundle.finrank_eq ℝ F E z, hF]) with ho | ho
  · exact absurd ⟨D, hD, ho⟩ h
  · exact sectionIndex_toHomologicalOrientation_eq_neg_one hX o hF oM hs hz hsd D hD ho

include hs in
open Classical in
/-- **The Euler number is the signed count of transverse zeros.** Let `M` be a compact boundaryless
manifold of dimension `n + 1` oriented by `oM`, and `E → M` a real vector bundle of rank `n + 1`
oriented by `o`. For a section `s` with finitely many zeros, differentiable at each of them with
surjective linearization, the Euler class of `E` evaluated on the fundamental class of `M` is the
number of zeros at which the linearization `T_z M → E_z` preserves the orientations minus the
number at which it reverses them. -/
theorem evalFundamentalClass_eulerClass_eq_sum_sign [CompactSpace M]
    (hsd : ∀ z, s z = 0 → MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (hreg : ∀ z, s z = 0 → Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s z))
    (hZ : {x | s x = 0}.Finite) :
    ((oM.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id M) (o.eulerClass hF)).down =
      ∑ z ∈ hZ.toFinset, if ∃ D : TangentSpace 𝓘(ℝ, X) z ≃L[ℝ] E z,
          (D : TangentSpace 𝓘(ℝ, X) z →L[ℝ] E z) = sectionLinearization (F := F) 𝓘(ℝ, X) id s z ∧
            (oM.orientationAt z).map _ D.toLinearEquiv = o z
        then 1 else -1 := by
  rw [evalFundamentalClass_eulerClass_eq_sum_sectionIndex o hF _ hs hX hZ]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz0 : s z = 0 := hZ.mem_toFinset.1 hz
  exact sectionIndex_toHomologicalOrientation_eq_ite hX o hF oM hs hz0 (hsd z hz0) (hreg z hz0)

open Classical in
/-- **The Euler number is a signed count of zeros of a smooth section.** Let `M` be a compact
boundaryless smooth manifold of dimension `n + 1` oriented by `oM`, and `E → M` a smooth real vector
bundle of rank `n + 1` oriented by `o`. Then `E` has a smooth section with finitely many zeros, at
each of which the linearization `T_z M → E_z` is an isomorphism, and the Euler class of `E`
evaluated on the fundamental class of `M` is the number of zeros at which the linearization
preserves the orientations minus the number at which it reverses them. -/
theorem exists_contMDiffSection_eulerClass_eq_sum_sign [CompactSpace M] [IsManifold 𝓘(ℝ, X) ∞ M]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, X)] :
    ∃ (s : ContMDiffSection 𝓘(ℝ, X) F ∞ E) (hZ : {x | s x = 0}.Finite),
      (∀ z, s z = 0 → Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s z)) ∧
      ((oM.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id M) (o.eulerClass hF)).down =
        ∑ z ∈ hZ.toFinset, if ∃ D : TangentSpace 𝓘(ℝ, X) z ≃L[ℝ] E z,
            (D : TangentSpace 𝓘(ℝ, X) z →L[ℝ] E z) = sectionLinearization (F := F) 𝓘(ℝ, X) id s z ∧
              (oM.orientationAt z).map _ D.toLinearEquiv = o z
          then 1 else -1 := by
  obtain ⟨s, hreg, hZ⟩ := exists_contMDiffSection_regular_finite_zero_of_finrank_eq
    (n := ∞) (X := X) (F := F) (V := E) (hX.trans hF.symm)
  refine ⟨s, hZ, hreg, ?_⟩
  exact evalFundamentalClass_eulerClass_eq_sum_sign hX o hF oM s.contMDiff.continuous
    (fun z _ ↦ (s.contMDiff z).mdifferentiableAt (by simp)) hreg hZ


end LocalIndex

section Comparison

open TauCeti.Manifold

variable {X Y M N F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [IsManifold 𝓘(ℝ, X) 1 M]
  [TopologicalSpace N] [ChartedSpace Y N] [T2Space N] [IsManifold 𝓘(ℝ, Y) 1 N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {W : N → Type}
  [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  {n : ℕ} (hX : finrank ℝ X = n + 1) (hY : finrank ℝ Y = n + 1)
  (hF : finrank ℝ F = n + 1) (hG : finrank ℝ G = n + 1)
  (oM : Manifold.Orientation 𝓘(ℝ, X) M (Fin (n + 1)))
  (oN : Manifold.Orientation 𝓘(ℝ, Y) N (Fin (n + 1)))
  (oE : VectorBundleOrientation F E (Fin (n + 1)))
  (oW : VectorBundleOrientation G W (Fin (n + 1)))
  (s : ∀ x, E x) (t : ∀ x, W x)
  (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
  (ht : Continuous fun y ↦ TotalSpace.mk' G y (t y))

/-- Corresponding transverse zeros have equal local indices when orientation-preserving tangent
and fibre equivalences intertwine the linearizations. -/
theorem sectionIndex_eq_of_linearization_comp_eq {x : M} {y : N}
    (D : TangentSpace 𝓘(ℝ, X) x ≃L[ℝ] TangentSpace 𝓘(ℝ, Y) y)
    (B : E x ≃L[ℝ] W y)
    (hD : (oM.orientationAt x).map _ D.toLinearEquiv = oN.orientationAt y)
    (hB : (oE x).map _ B.toLinearEquiv = oW y)
    (hlin : (sectionLinearization (F := G) 𝓘(ℝ, Y) id t y).comp
      (D : TangentSpace 𝓘(ℝ, X) x →L[ℝ] TangentSpace 𝓘(ℝ, Y) y) =
      (B : E x →L[ℝ] W y).comp (sectionLinearization (F := F) 𝓘(ℝ, X) id s x))
    (hx : s x = 0) (hy : t y = 0)
    (hsd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) x)
    (htd : MDifferentiableAt 𝓘(ℝ, Y) (𝓘(ℝ, Y).prod 𝓘(ℝ, G))
      (fun y ↦ TotalSpace.mk' G y (t y)) y)
    (hreg : Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x)) :
    oE.sectionIndex hF (oM.toHomologicalOrientation hX) hs x =
      oW.sectionIndex hG (oN.toHomologicalOrientation hY) ht y := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  obtain ⟨L, hL⟩ : ∃ L : TangentSpace 𝓘(ℝ, X) x ≃L[ℝ] E x,
      (L : TangentSpace 𝓘(ℝ, X) x →L[ℝ] E x) =
        sectionLinearization (F := F) 𝓘(ℝ, X) id s x :=
    exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective (hX.trans hF.symm) hreg
  let L' := D.symm.trans (L.trans B)
  have hL' : (L' : TangentSpace 𝓘(ℝ, Y) y →L[ℝ] W y) =
      sectionLinearization (F := G) 𝓘(ℝ, Y) id t y := by
    dsimp only [L']
    rw [← ContinuousLinearEquiv.comp_coe, ← ContinuousLinearEquiv.comp_coe, hL,
      ← hlin, ContinuousLinearMap.comp_assoc, D.coe_comp_coe_symm, ContinuousLinearMap.comp_id]
  have ho : (oN.orientationAt y).map _ L'.toLinearEquiv =
      ((oM.orientationAt x).map _ L.toLinearEquiv).map _ B.toLinearEquiv := by
    simp only [L', ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans,
      ContinuousLinearEquiv.toLinearEquiv_symm]
    rw [← hD, _root_.Orientation.map_symm_map]
  rcases _root_.Orientation.eq_or_eq_neg ((oM.orientationAt x).map _ L.toLinearEquiv) (oE x)
    (by rw [Nat.card_fin, VectorBundle.finrank_eq ℝ F E x, hF]) with hoL | hoL
  · rw [sectionIndex_toHomologicalOrientation_eq_one hX oE hF oM hs hx hsd L hL hoL,
      sectionIndex_toHomologicalOrientation_eq_one hY oW hG oN ht hy htd L' hL'
        (ho.trans (by rw [hoL, hB]))]
  · rw [sectionIndex_toHomologicalOrientation_eq_neg_one hX oE hF oM hs hx hsd L hL hoL,
      sectionIndex_toHomologicalOrientation_eq_neg_one hY oW hG oN ht hy htd L' hL'
        (ho.trans (by rw [hoL]; simpa using congrArg Neg.neg hB))]

end Comparison

end VectorBundleOrientation

end TauCeti

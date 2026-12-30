/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.Topology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Manifold.DeRham.CompactSupport.Hausdorff
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.LocallyFiniteBasis

/-!
# The topology of `H¹_c` is the finest locally convex topology

Let `M` be an oriented boundaryless Hausdorff σ-compact manifold of finite dimension `k + 1`,
compact or not. Its first compactly supported cohomology `H¹_c(M)` may be infinite-dimensional; it
carries the quotient topology of the LF topology of the compactly supported closed one-forms
(`TauCeti.compactlySupportedDeRhamCohomology.quotientTopology`). This file shows that every linear
map from `H¹_c(M)` to a locally convex space is continuous
(`TauCeti.compactlySupportedDeRhamCohomology.continuous_linearMap_of_locallyConvexSpace`), and so is
every seminorm (`TauCeti.compactlySupportedDeRhamCohomology.continuous_seminorm`): the quotient
topology is the finest locally convex topology on the vector space `H¹_c(M)`. For linear functionals
this is `TauCeti.compactlySupportedDeRhamCohomology.continuous_linearMap`, which is weaker, because
the weak topology of an infinite-dimensional space also makes all linear functionals continuous.

A linear map `f` out of `H¹_c(M)` gives a linear map on compactly supported closed one-forms. These
carry a subspace topology, so continuity on the forms supported in each compact set is not enough;
it is enough to extend `f` to a linear map `T` on all compactly supported one-forms which is
continuous on each of these stages. Let `b` be a basis of `H¹_c(M)` with a locally finite family of
Poincaré dual closed forms `β i`
(`TauCeti.compactlySupportedDeRhamCohomology.exists_basis_poincarePairing_locallyFinite`). The
extension is `T ψ = ∑ i, (∫_M β i ∧ ψ) f (b i)`, a finite sum with a fixed finite set of indices for
the forms `ψ` supported in a given compact set.

## Main results

* `TauCeti.compactlySupportedForms.exists_continuousLinearMap_eq_finsum_integralTopForm_wedge`:
  locally finite sums of Poincaré functionals are continuous on compactly supported one-forms.
* `TauCeti.compactlySupportedDeRhamCohomology.continuous_linearMap_of_locallyConvexSpace`: every
  linear map from `H¹_c(M)` to a locally convex space is continuous.
* `TauCeti.compactlySupportedDeRhamCohomology.continuous_seminorm`: every seminorm on `H¹_c(M)` is
  continuous.
* `TauCeti.compactlySupportedDeRhamCohomology.quotientTopology_eq_finalLocallyConvexTopology`: the
  quotient topology is the final locally convex topology of every family of continuous linear maps
  into `H¹_c(M)`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (Poincaré duality for noncompact manifolds).
* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III (the inductive limit
  topology of compactly supported smooth functions and sections).
-/

public section

noncomputable section

open Bundle Set Topology ContMDiffSection
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]

namespace compactlySupportedForms

/-- If `β` vanishes on a set outside which the one-form of the bundle test `s` vanishes, then
`∫_M β ∧ ψ = 0` for the one-form `ψ` of `s`. -/
private theorem integralTopFormWedgeₗ_eq_zero (o : Manifold.Orientation I M (Fin (k + 1)))
    {β : SmoothForm I M ℝ k} {K : Set M} (hβ : ∀ x ∈ K, β.val x = 0)
    {s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)}
    (hs : ∀ x ∉ K, s x = 0) : integralTopFormWedgeₗ o β s = 0 := by
  have h (x : M) : (SmoothForm.wedge β
      ((cotangentTestEquiv I M).symm s : SmoothForm I M ℝ 1)).val x = 0 := by
    rw [SmoothForm.wedge_val_apply]
    by_cases hx : x ∈ K
    · rw [hβ x hx, ContinuousAlternatingMap.pairedWedge_zero_left]
    · have hψ : ((cotangentTestEquiv I M).symm s : SmoothForm I M ℝ 1).val x = 0 :=
        ContinuousAlternatingMap.ext fun v ↦ by
          rw [show v = fun _ ↦ v 0 from funext fun i ↦ congrArg v (Subsingleton.elim i 0),
            cotangentTestEquiv_symm_apply_apply, hs x hx, zero_apply, zero_apply]
      rw [hψ, ContinuousAlternatingMap.pairedWedge_zero_right]
  rw [integralTopFormWedgeₗ_apply, ← SmoothForm.coe_wedge]
  exact (congrArg (integralTopForm o) (funext h)).trans (integralTopForm_zero o)

/-- **Locally finite sums of Poincaré functionals are continuous.** On an oriented manifold of
dimension `k + 1`, let `β i` be smooth `k`-forms, only finitely many of which are nonzero somewhere
on a given compact set, and let `v i` be vectors of a locally convex space. Then
`∑ i, (∫_M β i ∧ ψ) v i` is a finite sum for every compactly supported one-form `ψ`, and it is a
continuous linear function of `ψ` for the LF topology of bundle tests, although infinitely many of
the `β i` may be nonzero. -/
theorem exists_continuousLinearMap_eq_finsum_integralTopForm_wedge
    (o : Manifold.Orientation I M (Fin (k + 1))) {ι : Type*} {β : ι → SmoothForm I M ℝ k}
    (hβ : ∀ K : Set M, IsCompact K → {i | ∃ x ∈ K, (β i).val x ≠ 0}.Finite) (v : ι → F) :
    ∃ T : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) →L[ℝ] F, ∀ s,
      T s = ∑ᶠ i, integralTopForm o (RoughForm.wedge (β i).val
        ((cotangentTestEquiv I M).symm s : SmoothForm I M ℝ 1).val) • v i := by
  let ℓ (i : ι) := integralTopFormWedgeₗ o (β i)
  have hzero {K : Set M} {i : ι} (hi : i ∉ {i | ∃ x ∈ K, (β i).val x ≠ 0})
      {s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)}
      (hs : ∀ x ∉ K, s x = 0) : ℓ i s = 0 :=
    integralTopFormWedgeₗ_eq_zero o (fun x hx ↦ by_contra fun h ↦ hi ⟨x, hx, h⟩) hs
  have hfin (s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) :
      (Function.support fun i ↦ ℓ i s • v i).Finite :=
    (hβ _ s.isCompact_tsupport).subset fun i hi ↦ by_contra fun h ↦
      hi (smul_eq_zero_of_left (hzero h fun x hx ↦ by_contra fun hx' ↦ hx (subset_closure hx')) _)
  let T : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] F :=
    { toFun := fun s ↦ ∑ᶠ i, ℓ i s • v i
      map_add' := fun s t ↦ by
        simp only [map_add, add_smul]
        exact finsum_add_distrib (hfin s) (hfin t)
      map_smul' := fun c s ↦ by
        simp only [map_smul, smul_assoc, RingHom.id_apply]
        exact (smul_finsum c _).symm }
  refine ⟨⟨T, (BundleTest.continuous_iff_continuous_comp T).2 fun K ↦ ?_⟩, fun s ↦ ?_⟩
  · -- On the forms supported in `K` the sum runs over a fixed finite set of indices.
    let := frameTopology (I := I) (n := ∞)
      (fun x : M ↦ trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
      (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x).open_baseSet⟩) fun _ ↦ subset_rfl
    have hℓ (i : ι) : Continuous fun σ ↦
        ℓ i (BundleTest.ofCompactlySupported I _ _ (ofSupportedIn K σ)) :=
      ((continuous_integralTopForm_wedge_cotangentTestEquiv_symm o (β i)).comp
        (BundleTest.continuous_ofSupportedIn K)).congr
        fun _ ↦ (integralTopFormWedgeₗ_apply o (β i) _).symm
    refine (continuous_finsetSum (hβ K K.isCompact).toFinset fun i _ ↦
      (hℓ i).smul (continuous_const (y := v i))).congr fun σ ↦ ?_
    refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
    by_contra h
    refine hi (smul_eq_zero_of_left (hzero (K := K) (by simpa using h) fun x hx ↦ ?_) _)
    rw [BundleTest.coe_ofCompactlySupported, ofSupportedIn_apply]
    exact by_contra fun h ↦ hx (mem_supportedIn.1 σ.property (σ.val.mem_tsupport_of_ne_zero h))
  · exact finsum_congr fun i ↦ by rw [← integralTopFormWedgeₗ_apply]

end compactlySupportedForms

namespace compactlySupportedDeRhamCohomology

open compactlySupportedClosedForms

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- **Every linear map from `H¹_c(M)` to a locally convex space is continuous.** On an oriented
boundaryless Hausdorff σ-compact manifold, every linear map from the first compactly supported de
Rham cohomology, with its quotient topology, to a locally convex real topological vector space is
continuous. So the quotient topology is the finest locally convex topology on `H¹_c(M)`. -/
theorem continuous_linearMap_of_locallyConvexSpace (o : Manifold.Orientation I M (Fin (k + 1)))
    (f : compactlySupportedDeRhamCohomology I M 1 →ₗ[ℝ] F) :
    letI := quotientTopology I M
    Continuous f := by
  let := testTopology I M
  let := quotientTopology I M
  obtain ⟨s, b, β, hβ, hfin⟩ := exists_basis_poincarePairing_locallyFinite (l := 1) o
  obtain ⟨T, hT⟩ :=
    compactlySupportedForms.exists_continuousLinearMap_eq_finsum_integralTopForm_wedge o
      (β := fun i ↦ (β i).val) hfin fun i ↦ f (b i)
  rw [continuous_iff_continuous_comp_mk]
  refine (T.continuous.comp isInducing_toCotangentTest.continuous).congr fun φ ↦ ?_
  rw [Function.comp_apply, hT, Function.comp_apply]
  simp only [coe_cotangentTestEquiv_symm_toCotangentTest, ← poincarePairing_mk, hβ]
  -- The coordinates of a class with respect to `b` have finite support.
  rw [finsum_eq_sum_of_support_subset (s := (b.repr (mk I 1 φ)).support) _ fun i hi ↦
    Finsupp.mem_support_iff.2 fun h ↦ hi (by rw [h, zero_smul])]
  conv_rhs => rw [← b.linearCombination_repr (mk I 1 φ), Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  simp only [map_smul]

/-- **Every seminorm on `H¹_c(M)` is continuous.** On an oriented boundaryless Hausdorff σ-compact
manifold, every real seminorm on the first compactly supported de Rham cohomology is continuous for
the quotient topology. -/
theorem continuous_seminorm (o : Manifold.Orientation I M (Fin (k + 1)))
    (p : Seminorm ℝ (compactlySupportedDeRhamCohomology I M 1)) :
    letI := quotientTopology I M
    Continuous p := by
  -- The identity is a continuous linear map to `H¹_c(M)` with the topology `t` defined by `p`, so
  -- the quotient topology is finer than `t`.
  let q : SeminormFamily ℝ (compactlySupportedDeRhamCohomology I M 1) Unit := fun _ ↦ p
  let t := q.moduleFilterBasis.topology
  have hq : WithSeminorms q := ⟨rfl⟩
  have := hq.isTopologicalAddGroup
  have := hq.continuousSMul
  have := hq.toLocallyConvexSpace
  have hid := continuous_linearMap_of_locallyConvexSpace o
    (LinearMap.id (R := ℝ) (M := compactlySupportedDeRhamCohomology I M 1))
  rw [LinearMap.id_coe] at hid
  have hle : quotientTopology I M ≤ t := continuous_id_iff_le.1 hid
  exact continuous_le_dom hle (hq.continuous_seminorm ())

/-- **The quotient topology on `H¹_c(M)` is the final locally convex topology of every family of
continuous linear maps into it.** On an oriented boundaryless Hausdorff σ-compact manifold, let
`f i` be linear maps into `H¹_c(M)`, continuous for the quotient topology. No joint surjectivity is
needed, because the quotient topology is already the finest locally convex topology. -/
theorem quotientTopology_eq_finalLocallyConvexTopology
    (o : Manifold.Orientation I M (Fin (k + 1))) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, TopologicalSpace (V i)]
    (f : ∀ i, V i →ₗ[ℝ] compactlySupportedDeRhamCohomology I M 1)
    (hf : letI := quotientTopology I M; ∀ i, Continuous (f i)) :
    quotientTopology I M = finalLocallyConvexTopology f := by
  refine le_antisymm ?_ ?_
  · let := finalLocallyConvexTopology f
    exact continuous_id_iff_le.1 (continuous_linearMap_of_locallyConvexSpace o
      (LinearMap.id (R := ℝ) (M := compactlySupportedDeRhamCohomology I M 1)))
  · let := quotientTopology I M
    have := isTopologicalAddGroup_quotientTopology (I := I) (M := M)
    have := continuousSMul_quotientTopology (I := I) (M := M)
    have := locallyConvexSpace_quotientTopology (I := I) (M := M)
    exact (FinalLocallyConvexTopology.le_iff f _).2 hf

end compactlySupportedDeRhamCohomology

end TauCeti

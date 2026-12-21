/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.PrescribedDerivative.Distribution
import TauCeti.Geometry.Contact.Interpolation.Isotropic.Distribution
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential

/-!
# Contact structures: isotropic neighbourhood germs with prescribed differential

Let `ξ` be a contact structure on a manifold `M` and `ξ'` a smooth hyperplane field on a manifold
`N`, given by their hyperplanes alone, so that the contact lines `TM ⧸ ξ` and `TN ⧸ ξ'` may be
nontrivial line bundles. Let `i : Q → M` be a smooth embedding with closed image which is
isotropic for `ξ`, let `g : Q → N` be a smooth map inducing the topology of `Q`, and let
`A q : T_{i q} M → T_{g q} N` be linear isomorphisms, smooth in tangent coordinates, with
`A q ∘ d i_q = d g_q`, which carry the first-order data of `ξ` to those of `ξ'`: `ξ (i q)` is the
preimage of `ξ' (g q)` under `A q`, and `A q` carries the Levi form of `ξ` to that of `ξ'` through
the map of contact lines it induces. Then `g` extends to a partial diffeomorphism `φ` from a
neighbourhood of `i(Q)`, `φ ∘ i = g`, whose differential carries `ξ` onto `ξ'` at every point of
its source, and whose differential at `i q` **is** `A q` on the contact hyperplane `ξ (i q)`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq`).
Neither `Q` nor `M` need be compact.

For an arbitrary embedding, the construction of
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq` only controls the map
induced on the contact lines: there `A` is realized as the differential of a partial
diffeomorphism `Ψ` (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`), which is then
corrected by relative Gray stability on its source, and the Gray isotopy may act nontrivially on
the contact hyperplanes along `i(Q)`. For an isotropic embedding with closed image the correction
can be chosen with the identity as differential on the contact hyperplanes along `i(Q)`
(`TauCeti.IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`),
so the composite keeps the differential `A q` there. This correction step holds for any partial
diffeomorphism `Ψ` whose differential along `i(Q)` carries the first-order data of `ξ` to those of
`ξ'` (`PartialDiffeomorph.exists_eqOn_map_mfderiv_eq_mfderiv_apply_eq`).

In particular `φ` induces on the conformal symplectic normal spaces of `i(Q)`, which are
subquotients of `ξ`, the same map as `A`. This is the version for contact structures of
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq`,
which needs global defining forms. For a point, whose conformal symplectic normal space is the whole
contact hyperplane, the statement that every linear identification of contact hyperplanes which is
conformally symplectic for the Levi forms is the differential of a contactomorphism germ is a
first-order form of Darboux's theorem. At interior points it needs no global topology
(`TauCeti.IsContactDistribution.exists_partialDiffeomorph_mkQ_mfderiv_eq_of_isInteriorPoint`,
and `TauCeti.IsContactDistribution.exists_partialDiffeomorph_mkQ_mfderiv_eq` on boundaryless
manifolds).

## Main results

* `PartialDiffeomorph.exists_eqOn_map_mfderiv_eq_mfderiv_apply_eq`: a partial diffeomorphism
  carrying the first-order data of `ξ` to those of `ξ'` along a closed isotropic embedding agrees
  along it with a partial diffeomorphism carrying `ξ` onto `ξ'`, with the same differential on the
  contact hyperplanes there.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq`: an
  identification of the first-order data of `ξ` and `ξ'` along a closed isotropic embedding extends
  to a partial diffeomorphism carrying `ξ` onto `ξ'`, with the given differential on the contact
  hyperplanes along the submanifold.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, Theorem 2.5.8, and its proof).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Set Function TopologicalSpace Module
open scoped Manifold Topology ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {K : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [IsManifold K ∞ N]
  {ξ : Π x : M, Submodule ℝ (TangentSpace I x)} {ξ' : Π y : N, Submodule ℝ (TangentSpace K y)}
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]

namespace PartialDiffeomorph

open TauCeti

variable [CompleteSpace F]

/-- **Correcting a partial diffeomorphism along a closed isotropic submanifold, keeping its
differential on the contact hyperplanes.** Let `Ψ` be a partial diffeomorphism from `M` to `N`,
with `M` finite-dimensional, boundaryless, Hausdorff and second countable, let `ξ` be a contact
structure on `M` and `ξ'` a smooth hyperplane field on `N`, and let `i : Q → M` be a smooth
embedding with closed image in the source of `Ψ`, isotropic for `ξ`. Suppose that at every point
`x` of `i(Q)` the differential of `Ψ` carries the first-order data of `ξ` to those of `ξ'`: `ξ x`
is the preimage of `ξ' (Ψ x)` under `dΨ_x`, and `L_ξ' (dΨ u, dΨ v)` is the image of `L_ξ (u, v)`
under the map of contact lines induced by `dΨ_x`, for `u` and `v` in `ξ x`. Then there is a
partial diffeomorphism `φ` from `M` to `N` whose source contains `i(Q)`, which agrees with `Ψ` on
`i(Q)` and whose differential carries `ξ` onto `ξ'` at every point of its source. At every point
`i q` its differential induces the same map of contact lines as that of `Ψ`, and agrees with it on
the contact hyperplane `ξ (i q)`. -/
theorem exists_eqOn_map_mfderiv_eq_mfderiv_apply_eq (Ψ : PartialDiffeomorph I K M N ∞)
    (hξ : IsContactDistribution I ∞ ξ) (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i)) (hiξ : IsHorizontalMap J ξ i)
    (hS : range i ⊆ Ψ.source)
    (hΨξ : ∀ x ∈ range i, ξ x = (ξ' (Ψ x)).comap (mfderiv I K Ψ x).toLinearMap)
    (hΨL : ∀ x (hx : x ∈ range i) (u v : ξ x),
      distributionLeviForm ξ' (Ψ x) ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le u)
          ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le v) =
        (ξ x).mapQ (ξ' (Ψ x)) (mfderiv I K Ψ x).toLinearMap (hΨξ x hx).le
          (distributionLeviForm ξ x u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ (∀ q, φ (i q) = Ψ (i q)) ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      (∀ q v, (ξ' (Ψ (i q))).mkQ (mfderiv I K φ (i q) v) =
        (ξ' (Ψ (i q))).mkQ (mfderiv I K Ψ (i q) v)) ∧
      ∀ q, ∀ v ∈ ξ (i q), mfderiv I K φ (i q) v = mfderiv I K Ψ (i q) v := by
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q₀⟩⟩
  · exact ⟨Ψ.restrOpen ∅ isOpen_empty, by simp [range_eq_empty], fun q ↦ isEmptyElim q,
      fun x hx ↦ by simp at hx, fun q ↦ isEmptyElim q, fun q ↦ isEmptyElim q⟩
  -- The differential of `Ψ` at a point of `i(Q)` identifies `E` with `F`.
  obtain ⟨e, -⟩ := Ψ.isInvertible_mfderiv (by simp) (hS (mem_range_self q₀))
  have hEF : finrank ℝ F = finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  -- On the source `U` of `Ψ`, the restriction `ξ|_U` and the pullback of `ξ'` along `Ψ ∘ ι`, where
  -- `ι : U → M` is the inclusion, agree to first order along `i(Q)`.
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have hK (z : U) (hz : (z : M) ∈ range i) := comap_mfderiv_comp_subtypeVal_eq (hΨξ z hz)
  have hL (z : U) (hz : (z : M) ∈ range i) := Ψ.distributionLeviForm_comap_mfderiv_comp_subtypeVal
    (hξ.isContMDiffDistribution.of_le (by simp)) (hξ'.of_le (by simp)) (by simp) (hΨξ z hz)
    (hΨL z hz) (hK z hz)
  -- Write `i` as its corestriction `iU` to `U` followed by the inclusion of `U`.
  set iU := i.codRestrict U fun q ↦ hS (mem_range_self q)
  have hmem (q : Q) : ((iU q : U) : M) ∈ range i := ⟨q, (i.val_codRestrict_apply U _ q).symm⟩
  have hpre : Subtype.val ⁻¹' range i = range iU := i.preimage_val_range_eq_range_codRestrict U _
  have hΨξ' (x : M) (hx : x ∈ range i) := (hΨξ x hx).le
  rw [show (⇑i : Q → M) = Subtype.val ∘ iU from (SmoothEmbedding.val_comp_codRestrict i U _).symm]
    at hi hiξ hpre hS hΨξ' ⊢
  simp only [comp_apply]
  -- On `U`, a contactomorphism `Θ` from `ξ|_U` to the pullback of `ξ'`, fixing `i(Q)`, with the
  -- identity as differential on the contact hyperplanes there.
  obtain ⟨Θ, hΘs, -, hΘfix, hΘ, hΘi, hΘd⟩ :=
    IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self
      (hξ.comap_mfderiv_subtypeVal (by simp) U)
      (hEF ▸ Ψ.isContMDiffDistribution_comap_mfderiv_comp_subtypeVal hξ' (by simp)) iU
      (hpre ▸ hi.preimage continuous_subtypeVal)
      (by simpa only [Submodule.comap_mfderiv_subtype_val] using
        isHorizontalMap_subtypeVal_comp_iff.1 hiξ)
      (fun q ↦ hK _ (hmem q)) fun q ↦ hL _ (hmem q)
  -- Read `Θ` in `M`, and correct `Ψ` to `φ = Ψ ∘ Θ`.
  obtain ⟨φ, hφS, hφΨ, hφ, hφL, hφd⟩ := Ψ.exists_eqOn_map_mfderiv_eq_of_opens hS hΨξ' Θ
    (by rw [hpre]; exact hΘs) (by rw [hpre]; rintro _ ⟨q, rfl⟩; exact hΘfix q) hΘ
    (by rw [hpre]; rintro _ ⟨q, rfl⟩; exact hΘi q)
  refine ⟨φ, hφS, fun q ↦ hφΨ (mem_range_self q), hφ, fun q ↦ hφL _ (mem_range_self q),
    fun q v hv ↦ ?_⟩
  rw [hφd (iU q) ⟨q, rfl⟩ v]
  exact congrArg (mfderiv I K Ψ _) (hΘd q v (Submodule.mem_comap.2
    ((congrArg (· ∈ ξ (iU q : M)) (Manifold.mfderiv_subtype_val_apply (iU q) v)).mpr hv)))

end PartialDiffeomorph

namespace TauCeti.SmoothEmbedding

variable [Nonempty Q] [FiniteDimensional ℝ F] [K.Boundaryless] [T2Space N]
  [SecondCountableTopology N]

/-- **Contact neighbourhood germs of a closed isotropic submanifold with prescribed differential
on the contact hyperplanes.** Let `i : Q → M` be a smooth embedding of a nonempty manifold with
closed image, isotropic for a contact structure `ξ` on `M`, and let `g : Q → N` be a smooth map
inducing the topology of `Q`, where `Q`, `M` and `N` are finite-dimensional and boundaryless, and
`M` and `N` are Hausdorff and second countable. Let `ξ'` be a smooth hyperplane field on `N`, and
let `A q : T_{i q} M → T_{g q} N` be linear isomorphisms, smooth in tangent coordinates, with
`A q ∘ d i_q = d g_q`, such that `ξ (i q)` is the preimage of `ξ' (g q)` under `A q` and
`L_ξ' (A q u, A q v)` is the image of `L_ξ (u, v)` under the map of contact lines induced by
`A q`, for `u` and `v` in `ξ (i q)`. Then there is a partial diffeomorphism `φ` from `M` to `N`
whose source contains `i(Q)`, with `φ ∘ i = g`, whose differential carries `ξ` onto `ξ'` at every
point of its source, which induces the map of contact lines given by `A` along `i(Q)`, and whose
differential at `i q` agrees with `A q` on the contact hyperplane `ξ (i q)`. No contact form,
coorientation or compactness is needed. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i)) (hξ : IsContactDistribution I ∞ ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') (hiξ : IsHorizontalMap J ξ i)
    {g : Q → N} (hg : ContMDiff J K ∞ g) (hgi : Topology.IsInducing g)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q)
    (hAinv : ∀ q, (A q).IsInvertible)
    (hAi : ∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q)
    (hAξ : ∀ q, ξ (i q) = (ξ' (g q)).comap (A q).toLinearMap)
    (hAL : ∀ q (u v : ξ (i q)),
      distributionLeviForm ξ' (g q) ((A q).toLinearMap.restrict (hAξ q).le u)
          ((A q).toLinearMap.restrict (hAξ q).le v) =
        (ξ (i q)).mapQ (ξ' (g q)) (A q).toLinearMap (hAξ q).le
          (distributionLeviForm ξ (i q) u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      (∀ q v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = (ξ' (g q)).mkQ (A q v)) ∧
      ∀ q, ∀ v ∈ ξ (i q), mfderiv I K φ (i q) v = A q v := by
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  obtain ⟨φ, hφS, hφΨ, hφ, hφL, hφd⟩ := Ψ.exists_eqOn_map_mfderiv_eq_mfderiv_apply_eq hξ hξ' i hi
    hiξ hsrc (by rintro _ ⟨q, rfl⟩; exact hAξ q) (by rintro _ ⟨q, rfl⟩ u v; exact hAL q u v)
  exact ⟨φ, hφS, funext hφΨ, hφ, hφL, hφd⟩

end TauCeti.SmoothEmbedding

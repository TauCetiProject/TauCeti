/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Domain
public import TauCeti.Geometry.Symplectic.Liouville.Embedding
import TauCeti.Geometry.Symplectic.Liouville.Flow.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Liouville subdomains

Let `φ` be an exact codimension-zero embedding of a Liouville domain `(W, α)` into a Liouville
domain `(W', α')` (`TauCeti.IsExactLiouvilleEmbedding`), with primitive `h`: near `W`,
`φ^* α' = α + dh`. Viterbo's transfer map `SH(W') → SH(W)` is built from Hamiltonians on `W'`
that are functions of a radial coordinate of the Liouville field of `α'` near the boundary of
`φ(W)`. For these to exist, `φ(W)` has to be a *Liouville subdomain* of `W'`: a Liouville domain
for the same one-form `α'`, so that the Liouville field of `α'` points out of `φ(W)`. This file
shows that this can always be arranged without changing `ω'` or `W'`.

* If the primitive is `0`, then `φ(W)` is a Liouville domain for `α'`
  (`TauCeti.IsExactLiouvilleEmbedding.isLiouvilleDomain_image`). Near `W`, `φ` pulls back both
  `ω' = dα'` and `α'` to `ω = dα` and `α`, so it carries the Liouville field `Z` of `α` to the
  Liouville field `Z'` of `α'`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_apply_eq_of_interior_eq`). A function cutting
  out `W` with `Z` pointing outwards along its level, read through the inverse of `φ` and cut off
  away from `φ(W)`, then cuts out `φ(W)` with `Z'` pointing outwards along its level.
* Replacing `α'` by `α' - dk`, for a smooth function `k` supported in the interior of `W'`,
  keeps `W'` a Liouville domain (`TauCeti.IsLiouvilleDomain.sub_mextDerivₗ`): it does not change
  `ω' = dα'`, it changes the Liouville field by the Hamiltonian vector field of `k`, and that
  field vanishes along the boundary of `W'`, which the support of `k` does not meet.
* It changes the primitive of `φ` to `h - k ∘ φ`
  (`TauCeti.IsExactLiouvilleEmbedding.sub_mextDerivₗ`). Taking `k` equal to `h ∘ φ⁻¹` near
  `φ(W)`, cut off inside `φ(U) ∩ interior W'` for a neighbourhood `U` of `W` on which `φ` is
  injective, makes the primitive `0` near `W`. Hence, for this `k`, `W'` and `φ(W)` are both
  Liouville domains for `α' - dk`, and `φ` is an exact embedding with primitive `0`
  (`TauCeti.IsExactLiouvilleEmbedding.exists_isLiouvilleDomain_image`).

## Main results

* `TauCeti.IsLiouvilleDomain.sub_mextDerivₗ`: changing the primitive by the differential of a
  function supported in the interior keeps a Liouville domain.
* `TauCeti.IsLiouvilleDomain.mpullback`: a Liouville domain contained in the image of an injective
  local diffeomorphism pulls back to a Liouville domain.
* `TauCeti.IsExactLiouvilleEmbedding.isLiouvilleDomain_image`: the image of an exact embedding
  with primitive `0` is a Liouville subdomain.
* `TauCeti.IsExactLiouvilleEmbedding.exists_isLiouvilleDomain_image`: after changing the
  primitive of the target by the differential of a function supported in its interior, the image
  of any exact embedding is a Liouville subdomain, and the embedding has primitive `0`.

## References

* C. Viterbo, *Functors and computations in Floer homology with applications. I*, Geom. Funct.
  Anal. 9 (1999), Sections 1 and 2 (exact embeddings and the transfer map).
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 7 (Viterbo functoriality).
-/

public section

open Set Filter Function
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' (⊤ : ℕ∞) M']
  {ω : SmoothTwoForm I M} {ω' : SmoothTwoForm I' M'}
  {α : SmoothForm I M ℝ 1} {W : Set M} {α' : SmoothForm I' M' ℝ 1} {W' : Set M'} {φ : M → M'}
  {h : M → ℝ}

/-- **Changing the primitive of a Liouville domain inside the domain.** If `W` is a Liouville
domain for the primitive `α` and `k` is a smooth function supported in the interior of `W`, then
`W` is a Liouville domain for `α - dk`. Its Liouville field is `Z - X_k`, which agrees with the
Liouville field `Z` of `α` along the boundary. -/
theorem IsLiouvilleDomain.sub_mextDerivₗ [FiniteDimensional ℝ E] (hW : IsLiouvilleDomain ω α W)
    (k : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) (hk : tsupport k ⊆ interior W) :
    IsLiouvilleDomain ω (α - mextDerivₗ I 0 (SmoothForm.ofFunction k)) W := by
  refine ⟨hW.isNondegenerate, ?_, hW.isCompact, hW.subset_interior, ?_⟩
  · -- `d(α - dk) = dα - ddk = ω`, computed with the linear map `d`.
    rw [← mextDerivₗ_apply, map_sub, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ]
    simpa using hW.mextDeriv_eq
  obtain ⟨Z, hZs, hZα, f, c, hf, rfl, hout⟩ := hW.exists_liouville_outward
  set X := ω.hamiltonianVectorField k
  have hX : RoughForm.interior X ω.val = mextDeriv (RoughForm.ofFunction I k) :=
    SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.1
      (hW.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField k)
  refine ⟨Z - X, hZs.sub_section (hW.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl
    (k.contMDiff.of_le (by simp))), ?_, f, c, hf, rfl, fun x hx ↦ ?_⟩
  · -- `ι_{Z - X_k} ω = ι_Z ω - ι_{X_k} ω = α - dk`.
    rw [RoughForm.interior_sub_field, hZα, hX, AddSubgroupClass.coe_sub, mextDerivₗ_apply,
      SmoothForm.coe_ofFunction]
  -- Along the level, `k` vanishes near `x`, so `X_k x = 0`.
  have hxk : x ∉ tsupport k := fun hxk ↦ by
    have hcrit := mem_criticalPoints.1 (mem_criticalPoints_of_mem_interior_setOf_le
      (hx ▸ hk hxk) (hW.subset_interior (interior_subset (hk hxk))))
    simpa [hcrit] using (hout x hx).2
  have hX0 : X x = 0 := ω.hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0)
    (notMem_tsupport_iff_eventuallyEq.1 hxk)
  simpa [hX0] using hout x hx

/-- **Liouville domains pull back along open embeddings.** Let `φ : M → M'` be an injective local
diffeomorphism, such as the inclusion of an open subset, whose image contains the Liouville domain
`W'` for `ω'` with primitive `α'`. Then `φ⁻¹(W')` is a Liouville domain for `φ^* ω'`, with primitive
`φ^* α'`. -/
theorem IsLiouvilleDomain.mpullback [CompleteSpace E] (hW' : IsLiouvilleDomain ω' α' W')
    (hφ : IsLocalDiffeomorph I I' (⊤ : ℕ∞) φ) (hinj : Injective φ) (hr : W' ⊆ range φ) :
    IsLiouvilleDomain (SmoothForm.mpullback φ hφ.contMDiff ω')
      (SmoothForm.mpullback φ hφ.contMDiff α') (φ ⁻¹' W') := by
  obtain ⟨Z', hZ's, hZ'α, f, c, hf, rfl, hout⟩ := hW'.exists_liouville_outward
  -- The Liouville field `Z'` is `φ`-related to a unique smooth vector field `Z` on `M`.
  have hinv (x : M) := hφ.isInvertible_mfderiv (by simp) x
  obtain ⟨Z, ⟨hZs, hZ⟩, -⟩ := hφ.contMDiff.existsUnique_vectorField_mfderiv_eq (m := (⊤ : ℕ∞))
    (by simp) (fun x ↦ .of_isInvertible (hinv x)) hZ's fun x ↦ (hinv x).surjective _
  refine ⟨hW'.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph hφ, ?_,
    (hφ.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).isInducing.isCompact_preimage'
      hW'.isCompact hr, ?_, Z, hZs, ?_, f ∘ φ, c, hf.comp hφ.contMDiff.continuous, rfl,
    fun x hx ↦ ⟨(hout (φ x) hx).1.comp x hφ.contMDiff.contMDiffAt, ?_⟩⟩
  · rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback, mextDerivₗ_apply, hW'.mextDeriv_eq]
  · rw [← hφ.preimage_interior (by simp)]
    exact preimage_mono hW'.subset_interior
  · funext x
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [show v = ![v 0] from List.ofFn_inj.1 rfl, RoughForm.interior_apply,
      SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_apply_pair, mpullback_apply_one,
      hZ, ← hZ'α, RoughForm.interior_apply]
  · -- `d(f ∘ φ)(Z) = df(Z') > 0`.
    rw [mvfderiv_comp_apply x ((hout (φ x) hx).1.mdifferentiableAt (by simp))
      (hφ.contMDiff.mdifferentiable (by simp) x), hZ]
    exact (hout (φ x) hx).2

namespace IsExactLiouvilleEmbedding

variable [T2Space M'] [FiniteDimensional ℝ E']

/-- **The image of an exact embedding with primitive `0` is a Liouville subdomain.** If `φ` is an
exact codimension-zero embedding of the Liouville domain `(W, α)` into the Liouville domain
`(W', α')` with `φ^* α' = α` near `W`, then `φ(W)` is a Liouville domain for `α'`. -/
theorem isLiouvilleDomain_image (hφ : IsExactLiouvilleEmbedding α W α' W' φ 0)
    (hW : IsLiouvilleDomain ω α W) (hW' : IsLiouvilleDomain ω' α' W') :
    IsLiouvilleDomain ω' α' (φ '' W) := by
  refine ⟨hW'.isNondegenerate, hW'.mextDeriv_eq, hW.isCompact.image hφ.contMDiff.continuous,
    image_subset_iff.2 fun x hx ↦ hW'.subset_interior (interior_subset (hφ.mapsTo_interior hx)),
    ?_⟩
  obtain ⟨Z', hZ's, hZ'α, -⟩ := hW'.exists_liouville_outward
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨Z', hZ's, hZ'α, fun _ ↦ 1, 0, continuous_const, ?_, fun y hy ↦ by norm_num at hy⟩
    rw [eq_empty_of_isEmpty W, image_empty]
    ext y
    norm_num
  obtain ⟨Z, -, hZα, f, c, hf, rfl, hout⟩ := hW.exists_liouville_outward
  obtain ⟨U, hUo, hWU, hinj, hloc⟩ := hφ.exists_isOpen_injOn hW.isCompact
  obtain ⟨f', hf'c, hf'W, hf'eq, hf'loc⟩ :=
    hloc.exists_image_setOf_le_eq hUo hinj hf hW.isCompact hWU
  refine ⟨Z', hZ's, hZ'α, f', c, hf'c, hf'W, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ : y ∈ φ '' {x | f x ≤ c} := hf'W ▸ hy.le
  have hfx : f x = c := (hf'eq x hx).symm.trans hy
  have hψ : ContMDiffAt I' I (⊤ : ℕ∞) (invFunOn φ U) (φ x) :=
    (hloc.contMDiffOn_invFunOn hUo hinj).contMDiffAt
      ((hloc.isLocalHomeomorphOn.isOpen_image hUo).mem_nhds (mem_image_of_mem φ (hWU hx)))
  have hf's : ContMDiffAt I' 𝓘(ℝ) (⊤ : ℕ∞) f' (φ x) :=
    ((hout x hfx).1.comp_of_eq hψ (hinj.leftInvOn_invFunOn (hWU hx))).congr_of_eventuallyEq
      (hf'loc x hfx)
  -- Near `x`, `f' ∘ φ = f`, so `df'(Z') = df'(dφ Z) = df(Z) > 0` at `φ x`.
  have hcomp : f' ∘ φ =ᶠ[𝓝 x] f := by
    filter_upwards [hφ.contMDiff.continuous.continuousAt.eventually (hf'loc x hfx),
      hUo.mem_nhds (hWU hx)] with x' hx' hx'U
    rw [comp_apply, hx', comp_apply, hinj.leftInvOn_invFunOn hx'U]
  have hZφ : mfderiv I I' φ x (Z x) = Z' (φ x) := by
    refine hW'.isNondegenerate.mfderiv_apply_eq_of_interior_eq
      ((hφ.isLocalDiffeomorphOn ⟨x, hx⟩).isInvertible_mfderiv (by simp)).surjective ?_ ?_
      (congrFun hZα x) (congrFun hZ'α (φ x))
    · have := hφ.eventually_mpullback_mextDeriv_eq.self_of_nhdsSet x hx
      rwa [hW.mextDeriv_eq, hW'.mextDeriv_eq] at this
    · simpa [mextDeriv_ofFunction_zero] using hφ.eventually_mpullback_eq.self_of_nhdsSet x hx
  refine ⟨hf's, ?_⟩
  have hpos := (hout x hfx).2
  rwa [← hcomp.mvfderiv_eq, mvfderiv_comp_apply x (hf's.mdifferentiableAt (by simp))
    (hφ.contMDiff.mdifferentiable (by simp) x), hZφ] at hpos

/-- **Every exact embedding is a Liouville subdomain after a change of primitive.** If `φ` is an
exact codimension-zero embedding of the Liouville domain `(W, α)` into the Liouville domain
`(W', α')`, with primitive `h`, then there is a smooth function `k`, supported in the interior of
`W'` and equal to `h ∘ φ⁻¹` near `φ(W)`, such that for the one-form `α' - dk`, which has the same
differential `ω'` as `α'`:
* `W'` is a Liouville domain;
* `φ` is an exact codimension-zero embedding with primitive `0`;
* `φ(W)` is a Liouville domain. -/
theorem exists_isLiouvilleDomain_image (hφ : IsExactLiouvilleEmbedding α W α' W' φ h)
    (hW : IsLiouvilleDomain ω α W) (hW' : IsLiouvilleDomain ω' α' W') :
    ∃ k : C^(⊤ : ℕ∞)⟮I', M'; ℝ⟯, tsupport k ⊆ interior W' ∧ (∀ᶠ x in 𝓝ˢ W, k (φ x) = h x) ∧
      IsLiouvilleDomain ω' (α' - mextDerivₗ I' 0 (SmoothForm.ofFunction k)) W' ∧
      IsExactLiouvilleEmbedding α W (α' - mextDerivₗ I' 0 (SmoothForm.ofFunction k)) W' φ 0 ∧
      IsLiouvilleDomain ω' (α' - mextDerivₗ I' 0 (SmoothForm.ofFunction k)) (φ '' W) := by
  obtain ⟨k, hkW', hk⟩ : ∃ k : C^(⊤ : ℕ∞)⟮I', M'; ℝ⟯, tsupport k ⊆ interior W' ∧
      ∀ᶠ x in 𝓝ˢ W, k (φ x) = h x := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, by simp, Eventually.of_forall fun x ↦ isEmptyElim x⟩
    -- `k = σ · (h ∘ φ⁻¹)` for a cutoff `σ` equal to `1` near `φ(W)` and supported in
    -- `φ(U) ∩ interior W'`, where `U` is a neighbourhood of `W` on which `φ` is injective.
    obtain ⟨U, hUo, hWU, hinj, hloc⟩ := hφ.exists_isOpen_injOn hW.isCompact
    have hψs := hloc.contMDiffOn_invFunOn hUo hinj
    have hUo' : IsOpen (φ '' U) := hloc.isLocalHomeomorphOn.isOpen_image hUo
    obtain ⟨σ, hσs, hσ1, -, hσO, -⟩ :=
      (hW.isCompact.image hφ.contMDiff.continuous).exists_contMDiff_one_nhds_tsupport_subset I'
        (hUo'.inter isOpen_interior)
        (subset_inter (image_mono hWU) (image_subset_iff.2 hφ.mapsTo_interior))
    have hks : ContMDiff I' 𝓘(ℝ) (⊤ : ℕ∞) fun y ↦ σ y * h (invFunOn φ U y) :=
      contMDiff_of_tsupport fun y hy ↦ (hσs y).mul ((hφ.contMDiff_primitive _).comp y
        (hψs.contMDiffAt (hUo'.mem_nhds (hσO (tsupport_mul_subset_left hy)).1)))
    refine ⟨⟨_, hks⟩, (tsupport_mul_subset_left.trans hσO).trans inter_subset_right, ?_⟩
    filter_upwards [(hφ.contMDiff.continuous.tendsto_nhdsSet (mapsTo_image φ W)).eventually hσ1,
      hUo.mem_nhdsSet.2 hWU] with x hx hxU
    simp only [ContMDiffMap.coeFn_mk, hx, one_mul, hinj.leftInvOn_invFunOn hxU]
  have hW'' := hW'.sub_mextDerivₗ k hkW'
  have hφ' := (hφ.sub_mextDerivₗ k).congr_primitive (h' := 0)
    (hk.mono fun x hx ↦ by simp [hx]) contMDiff_const
  exact ⟨k, hkW', hk, hW'', hφ', hφ'.isLiouvilleDomain_image hW hW''⟩

end IsExactLiouvilleEmbedding

end TauCeti

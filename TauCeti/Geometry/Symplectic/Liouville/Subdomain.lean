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
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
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

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- A point of the level `f⁻¹(c)` along which a vector field `Z` crosses outwards, `df(Z) > 0`,
is not in the interior of the sublevel set `{f ≤ c}`, provided it is an interior point of the
manifold: there it would be a local maximum of `f`, hence a critical point. -/
private theorem notMem_interior_setOf_le {f : M → ℝ} {c : ℝ} {Z : (x : M) → TangentSpace I x}
    {x : M} (hx : f x = c) (hxI : I.IsInteriorPoint x) (hpos : 0 < mvfderiv I f x (Z x)) :
    x ∉ interior {y | f y ≤ c} := fun hxint ↦ by
  have hmax : IsLocalMax f x := by
    filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
    exact hx ▸ interior_subset hy
  rw [mem_criticalPoints.1 (hmax.mem_criticalPoints hxI)] at hpos
  exact lt_irrefl _ hpos

/-- **Changing the primitive of a Liouville domain inside the domain.** If `W` is a Liouville
domain for the primitive `α` and `k` is a smooth function supported in the interior of `W`, then
`W` is a Liouville domain for `α - dk`. Its Liouville field is `Z - X_k`, which agrees with the
Liouville field `Z` of `α` along the boundary. -/
theorem IsLiouvilleDomain.sub_mextDerivₗ [FiniteDimensional ℝ E] (hW : IsLiouvilleDomain ω α W)
    (k : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) (hk : tsupport k ⊆ interior W) :
    IsLiouvilleDomain ω (α - mextDerivₗ I 0 (SmoothForm.ofFunction k)) W := by
  refine ⟨hW.isNondegenerate, ?_, hW.isCompact, hW.subset_interior, ?_⟩
  · rw [← mextDerivₗ_apply, map_sub, AddSubgroupClass.coe_sub, mextDerivₗ_apply,
      mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv, sub_zero,
      hW.mextDeriv_eq]
  obtain ⟨Z, hZs, hZα, f, c, hf, rfl, hout⟩ := hW.exists_liouville_outward
  set X := ω.hamiltonianVectorField k
  have hX := SmoothTwoForm.isHamiltonianVectorField_iff.1
    (hW.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField k)
  refine ⟨Z - X, hZs.sub_section (hW.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl
    (k.contMDiff.of_le (by simp))), ?_, f, c, hf, rfl, fun x hx ↦ ?_⟩
  · -- `ι_{Z - X_k} ω = ι_Z ω - ι_{X_k} ω = α - dk`.
    ext x v
    have hv : v = ![v 0] := by
      rw [Matrix.vec_single_eq_const]
      exact funext fun i ↦ congrArg v (Subsingleton.elim i 0)
    rw [AddSubgroupClass.coe_sub, Pi.sub_apply, sub_apply, ← congrFun hZα x,
      RoughForm.interior_apply, RoughForm.interior_apply, hv, mextDerivₗ_zero_apply,
      SmoothForm.ofFunction_apply_zero, ← SmoothBundleForm.eval₂_apply,
      ← SmoothBundleForm.eval₂_apply, ← SmoothTwoForm.flat_apply, ← SmoothTwoForm.flat_apply,
      Pi.sub_apply, map_sub, sub_apply, SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply,
      hX x (v 0)]
  -- Along the level, `k` vanishes near `x`, so `X_k x = 0`.
  have hxk : x ∉ tsupport k := fun hxk ↦ notMem_interior_setOf_le hx
    (hW.subset_interior (interior_subset (hk hxk))) (hout x hx).2 (hk hxk)
  have hk0 : mvfderiv I k x = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.1 hxk).mvfderiv_eq, mvfderiv_zero]
  have hX0 : X x = 0 := (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hW.isNondegenerate)
    x _ fun w ↦ by rw [hX x w, hk0, zero_apply]
  simpa [hX0] using hout x hx

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- The function cutting out the image of a sublevel set `{f ≤ c}` under a map `φ` injective and
a local diffeomorphism on a neighbourhood `U` of it: `f` read through the inverse of `φ` on
`φ(U)`, truncated at `c + 1` and cut off to the constant `c + 1` away from the image. It agrees
with `f ∘ φ⁻¹` near the image of the level. -/
private theorem exists_image_setOf_le_eq [T2Space M'] [FiniteDimensional ℝ E'] [Nonempty M]
    {U : Set M} {f : M → ℝ} {c : ℝ} (hf : Continuous f) (hK : IsCompact {x | f x ≤ c})
    (hUo : IsOpen U) (hKU : {x | f x ≤ c} ⊆ U) (hinj : InjOn φ U)
    (hloc : IsLocalDiffeomorphOn I I' (⊤ : ℕ∞) φ U) :
    ∃ f' : M' → ℝ, Continuous f' ∧ φ '' {x | f x ≤ c} = {y | f' y ≤ c} ∧
      (∀ x, f x ≤ c → f' (φ x) = f x) ∧
      ∀ x, f x = c → f' =ᶠ[𝓝 (φ x)] f ∘ invFunOn φ U := by
  set ψ := invFunOn φ U
  have hψφ : ∀ x ∈ U, ψ (φ x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hψc : ContinuousOn ψ (φ '' U) := (hloc.contMDiffOn_invFunOn hUo hinj).continuousOn
  have hUo' : IsOpen (φ '' U) := hloc.isLocalHomeomorphOn.isOpen_image hUo
  have hφK : IsCompact (φ '' {x | f x ≤ c}) :=
    hK.image_of_continuousOn (hloc.contMDiffOn.continuousOn.mono hKU)
  obtain ⟨σ, hσs, hσ1, -, hσU, hσI⟩ :=
    hφK.exists_contMDiff_one_nhds_tsupport_subset I' hUo' (image_mono hKU)
  have hσK : ∀ x, f x ≤ c → σ (φ x) = 1 := fun x hx ↦
    hσ1.self_of_nhdsSet _ (mem_image_of_mem φ hx)
  set f' : M' → ℝ := fun y ↦ c + 1 - σ y * (c + 1 - min (f (ψ y)) (c + 1)) with hf'
  have hf'K : ∀ x, f x ≤ c → f' (φ x) = f x := fun x hx ↦ by
    simp only [hf', hσK x hx, hψφ x (hKU hx), one_mul, min_eq_left (by linarith : f x ≤ c + 1)]
    ring
  -- Outside the image, either `σ = 0` or `f ∘ ψ > c`, and in both cases `f' > c`.
  have hf'le : ∀ y, f' y ≤ c → y ∈ φ '' {x | f x ≤ c} := fun y hy ↦ by
    by_contra hyK
    by_cases hyU : y ∈ φ '' U
    · obtain ⟨x, hxU, rfl⟩ := hyU
      have hmin : c < min (f x) (c + 1) :=
        lt_min (lt_of_not_ge fun h ↦ hyK (mem_image_of_mem φ h)) (by linarith)
      simp only [hf', hψφ x hxU] at hy
      nlinarith [(hσI (φ x)).1, (hσI (φ x)).2, min_le_right (f x) (c + 1)]
    · simp only [hf', image_eq_zero_of_notMem_tsupport fun h ↦ hyU (hσU h), zero_mul,
        sub_zero] at hy
      linarith
  refine ⟨f', continuous_const.sub (ContinuousOn.continuous_of_tsupport_subset ?_ hUo'
      (tsupport_mul_subset_left.trans hσU)), Set.ext fun y ↦ ⟨?_, hf'le y⟩, hf'K, ?_⟩
  · exact hσs.continuous.continuousOn.mul (continuousOn_const.sub (continuous_min.comp_continuousOn
      ((hf.comp_continuousOn hψc).prodMk continuousOn_const)))
  · rintro ⟨x, hx, rfl⟩
    exact (hf'K x hx).le.trans hx
  · intro x hx
    have hxU := hKU hx.le
    have hfψ : ContinuousAt (f ∘ ψ) (φ x) :=
      hf.continuousAt.comp (hψc.continuousAt (hUo'.mem_nhds (mem_image_of_mem φ hxU)))
    have hlt : (f ∘ ψ) (φ x) < c + 1 := by simp [hψφ x hxU, hx]
    filter_upwards [hσ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem φ hx.le)),
      hfψ.eventually (gt_mem_nhds hlt)] with y hσy hlt'
    rw [comp_apply] at hlt' ⊢
    simp only [hf', hσy, one_mul, min_eq_left hlt'.le]
    ring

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
    exists_image_setOf_le_eq hf hW.isCompact hUo hWU hinj hloc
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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.LocallyFiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Integral pairings with properly supported operators between bundles

Let `M` be a manifold modelled on `ℝⁿ` with a measure `μ`, and let `E`, `F`, `E'` and `F'` be
smooth complex vector bundles over `M`, with fibrewise biadditive pairings `βE x : E x × E' x → G`
and `β x : F x × F' x → G` into a real normed space `G`. Transposes (complex-bilinear pairings) and
formal adjoints (real inner products) of operators `P : Γ(E) → Γ(F)` are operators
`Q : Γ(F') → Γ(E')` with

`∫ β (P u) v dμ = ∫ βE u (Q v) dμ`

for compactly supported sections `u` and `v`. This file collects the parts of their theory that
only use the additivity of the pairings, so that both are built from the same lemmas. A bilinear
pairing `β x` enters them as the biadditive map
`LinearMap.toAddMonoidHom'.comp (β x).toAddMonoidHom`, which applies as `β x` by definition, so
facts stated with `β x` are passed to them as they are.

## Main results

* `TauCeti.integral_eq_of_forall_isCompact_integral_eq`: for properly supported `P` and `Q`, the
  identity on compactly supported `u` and `v` already gives it for all `u`.
* `TauCeti.exists_isSectionProperlySupported_forall_isCompact_integral_eq_of_partition`: given a
  locally finite partition of unity `gᵢ` with compact supports, if every nonzero piece
  `u ↦ gᵢ P (gⱼ u)` of a properly supported `P` has such a `Q` with outputs in `supp gⱼ`, only
  depending on `gᵢ v`, then their locally finite sum is a properly supported `Q` for `P`.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {β : ∀ x, F x →+ F' x →+ G} {βE : ∀ x, E x →+ E' x →+ G} [MeasurableSpace M] {μ : Measure M}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Pairings with properly supported operators.** If `P : Γ(E) → Γ(F)` and `Q : Γ(F') → Γ(E')`
are properly supported and `∫ β (P u) v dμ = ∫ βE u (Q v) dμ` for all compactly supported smooth
sections `u` and `v`, then the identity holds for every smooth section `u` and every compactly
supported `v`. -/
theorem integral_eq_of_forall_isCompact_integral_eq [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    (hP : IsSectionProperlySupported P) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hv : IsCompact v.tsupport) :
    ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  -- `P u` on `supp v` only depends on `u` near `K₁`, and `Q v` is supported in `K₂`.
  obtain ⟨K₁, hK₁, -, hP₂⟩ := isSectionProperlySupported_iff.1 hP _ hv
  obtain ⟨K₂, hK₂, hQ₁, -⟩ := isSectionProperlySupported_iff.1 hQ _ hv
  -- A compactly supported cutoff `h`, equal to `1` near `K₁ ∪ K₂`, and `u' = h u`.
  obtain ⟨σ, hσc, hσ1⟩ :=
    (hK₁.union hK₂).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  set h := ContMDiffMap.ofReal σ
  have hh : HasCompactSupport h := ContMDiffMap.hasCompactSupport_ofReal.2 hσc
  have hhx {x : M} (hx : σ x = 1) : (h • u) x = u x := by
    rw [ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply, hx,
      Complex.ofReal_one, one_smul]
  have hP' (x : M) : β x (P u x) (v x) = β x (P (h • u) x) (v x) := by
    by_cases hx : x ∈ v.tsupport
    · have h0 := hP₂ (u - h • u) ((hσ1.filter_mono (nhdsSet_mono subset_union_left)).mono
        fun y hy ↦ by rw [ContMDiffSection.coe_sub, Pi.sub_apply, hhx hy, sub_self]) x hx
      rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
      rw [h0]
    · simp [v.eq_zero_of_notMem_tsupport hx]
  have hQ' (x : M) : βE x (u x) (Q v x) = βE x ((h • u) x) (Q v x) := by
    by_cases hx : x ∈ K₂
    · rw [hhx ((hσ1.filter_mono (nhdsSet_mono subset_union_right)).self_of_nhdsSet x hx)]
    · simp [(Q v).eq_zero_of_notMem_tsupport fun h ↦ hx (hQ₁ v subset_rfl h)]
  simp_rw [hP', hQ']
  exact hPQ _ v
    (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hh u)
    hv

omit [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- **Splitting a pairing along a partition of unity.** If the functions `gᵢ` add up to `1` and the
compactly supported sections `u`, `v` are met only by the supports of the `gⱼ` with `j ∈ Fᵤ` and of
the `gᵢ` with `i ∈ Fᵥ`, then `∫ β (P u) v dμ = ∑_{i ∈ Fᵥ} ∑_{j ∈ Fᵤ} ∫ β (gᵢ P (gⱼ u)) v dμ`. -/
private theorem integral_eq_sum_sum_smul_comp_comp_smul
    (hβμ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact v.tsupport →
        Integrable (fun x ↦ β x (w x) (v x)) μ)
    {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg1 : ∀ x, ∑ᶠ i, g i x = 1)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hv : IsCompact v.tsupport) {Fu Fv : Finset ι}
    (hFu : ∀ i, ∀ x ∈ u.tsupport, g i x ≠ 0 → i ∈ Fu)
    (hFv : ∀ i, ∀ x ∈ v.tsupport, g i x ≠ 0 → i ∈ Fv) :
    ∫ x, β x (P u x) (v x) ∂μ = ∑ i ∈ Fv, ∑ j ∈ Fu,
      ∫ x, β x ((g i • (P ∘ₗ (g j • LinearMap.id))) u x) (v x) ∂μ := by
  -- On a compact set `K`, the `gᵢ` with `i` in a finite set containing all those not vanishing on
  -- `K` add up to `1`.
  have hsum {F : Finset ι} {K : Set M} (hF : ∀ i, ∀ x ∈ K, g i x ≠ 0 → i ∈ F) {x : M}
      (hx : x ∈ K) : ∑ i ∈ F, g i x = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun i hi ↦ hF i x hx hi, hg1 x]
  -- `u = ∑_{j ∈ Fᵤ} gⱼ u` and, pointwise, `β (P u) v = ∑_{i ∈ Fᵥ} β (gᵢ P u) v`.
  have hu : u = ∑ j ∈ Fu, g j • u := ContMDiffSection.ext fun x ↦ by
    by_cases hx : x ∈ u.tsupport
    · simp [ContMDiffSection.smul_apply_of_normedAlgebra, ← Finset.sum_smul, hsum hFu hx]
    · simp [u.eq_zero_of_notMem_tsupport hx]
  have hPu (x : M) : β x (P u x) (v x) = ∑ i ∈ Fv, β x ((g i • P u) x) (v x) := by
    by_cases hx : x ∈ v.tsupport
    · simp [ContMDiffSection.smul_apply_of_normedAlgebra, ← AddMonoidHom.finsetSum_apply,
        ← map_sum, ← Finset.sum_smul, hsum hFv hx]
    · simp [v.eq_zero_of_notMem_tsupport hx]
  rw [integral_congr_ae (.of_forall hPu), integral_finsetSum _ fun i _ ↦ hβμ _ v hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hPgu : g i • P u = ∑ j ∈ Fu, (g i • (P ∘ₗ (g j • LinearMap.id))) u := by
    conv_lhs => rw [hu]
    simp [Finset.smul_sum]
  rw [hPgu]
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum, AddMonoidHom.finsetSum_apply]
  rw [integral_finsetSum _ fun j _ ↦ hβμ _ v hv]

/-- **Assembling from pieces.** Let `gᵢ` add up to `1`, with supports in sets `Bᵢ` forming a
locally finite family, and let `Q'ᵢⱼ` satisfy `∫ β (gᵢ P (gⱼ u)) v dμ = ∫ βE u (Q'ᵢⱼ v) dμ` on
compactly supported sections, with outputs in `Bⱼ` and only seeing their inputs on `Bᵢ`. Then the
locally finite sum of the `Q'ᵢⱼ` satisfies the identity for `P` on compactly supported sections. -/
private theorem integral_eq_integral_locallyFiniteSum
    (hβμ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact v.tsupport →
        Integrable (fun x ↦ β x (w x) (v x)) μ)
    (hβEμ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯), IsCompact u.tsupport →
        Integrable (fun x ↦ βE x (u x) (w x)) μ)
    {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {B : ι → Set M}
    (hB : LocallyFinite B) (hgB : ∀ i, tsupport (g i) ⊆ B i) (hg1 : ∀ x, ∑ᶠ i, g i x = 1)
    {Q' : ι × ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    {hQ' : ∀ v, LocallyFinite fun p ↦ {x | Q' p v x ≠ 0}}
    (hadj : ∀ i j (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x ((g i • (P ∘ₗ (g j • LinearMap.id))) u x) (v x) ∂μ =
          ∫ x, βE x (u x) (Q' (i, j) v x) ∂μ)
    (hQ'B : ∀ p v x, Q' p v x ≠ 0 → x ∈ B p.2 ∧ ∃ y ∈ B p.1, v y ≠ 0)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hu : IsCompact u.tsupport) (hv : IsCompact v.tsupport) :
    ∫ x, β x (P u x) (v x) ∂μ =
      ∫ x, βE x (u x) (ContMDiffSection.locallyFiniteSum Q' hQ' v x) ∂μ := by
  -- Only the pieces with `Bᵢ` meeting the support of `v` and `Bⱼ` meeting that of `u` contribute.
  have hmem {K : Set M} (hK : IsCompact K) {i : ι} {x : M} (hxB : x ∈ B i) (hxK : x ∈ K) :
      i ∈ (hB.finite_nonempty_inter_compact hK).toFinset :=
    (hB.finite_nonempty_inter_compact hK).mem_toFinset.2 ⟨x, hxB, hxK⟩
  set Fu := (hB.finite_nonempty_inter_compact hu).toFinset
  set Fv := (hB.finite_nonempty_inter_compact hv).toFinset
  have hF (p : ι × ι) (x : M) (hx : x ∈ u.tsupport) (hp : Q' p v x ≠ 0) : p ∈ Fv ×ˢ Fu := by
    obtain ⟨hxB, y, hyB, hy⟩ := hQ'B p v x hp
    exact Finset.mem_product.2 ⟨hmem hv hyB (v.mem_tsupport_of_ne_zero hy), hmem hu hxB hx⟩
  -- At the points of the support of `u`, the locally finite sum is the sum over `Fᵥ × Fᵤ`.
  have hR : ∫ x, βE x (u x) (ContMDiffSection.locallyFiniteSum Q' hQ' v x) ∂μ =
      ∑ p ∈ Fv ×ˢ Fu, ∫ x, βE x (u x) (Q' p v x) ∂μ := by
    rw [← integral_finsetSum _ fun p _ ↦ hβEμ u _ hu]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ u.tsupport
    · rw [ContMDiffSection.locallyFiniteSum_apply,
        finsum_eq_sum_of_support_subset _ fun p hp ↦ hF p x hx hp, map_sum]
    · simp [u.eq_zero_of_notMem_tsupport hx]
  rw [hR, Finset.sum_product, integral_eq_sum_sum_smul_comp_comp_smul hβμ hg1 hv
    (fun i x hx hgx ↦ hmem hu (hgB i (subset_tsupport _ hgx)) hx)
    (fun i x hx hgx ↦ hmem hv (hgB i (subset_tsupport _ hgx)) hx)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hadj i j u v hu hv

/-- **Assembling from a partition of unity.** Let `gᵢ` add up to `1`, with supports in compact sets
`Bᵢ` forming a locally finite family. If every nonzero piece `u ↦ gᵢ P (gⱼ u)` of a properly
supported operator `P` has an operator `Q'ᵢⱼ` with `∫ β (gᵢ P (gⱼ u)) v dμ = ∫ βE u (Q'ᵢⱼ v) dμ` on
compactly supported sections, with outputs in `supp gⱼ` and only depending on `gᵢ v`, then `P` has
a properly supported `Q` with `∫ β (P u) v dμ = ∫ βE u (Q v) dμ` on compactly supported sections:
the locally finite sum of the `Q'ᵢⱼ`, taking `Q'ᵢⱼ = 0` for the zero pieces. For complex-bilinear
pairings this assembles transposes, and for real inner products formal adjoints, from those of the
pieces. -/
theorem exists_isSectionProperlySupported_forall_isCompact_integral_eq_of_partition [T2Space M]
    (hβμ : ∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact v.tsupport →
        Integrable (fun x ↦ β x (w x) (v x)) μ)
    (hβEμ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯), IsCompact u.tsupport →
        Integrable (fun x ↦ βE x (u x) (w x)) μ)
    {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {B : ι → Set M}
    (hB : LocallyFinite B) (hBc : ∀ i, IsCompact (B i)) (hgB : ∀ i, tsupport (g i) ⊆ B i)
    (hg1 : ∀ x, ∑ᶠ i, g i x = 1) (hP : IsSectionProperlySupported P)
    (hpair : ∀ i j, g i • (P ∘ₗ (g j • LinearMap.id)) ≠ 0 →
      ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
        (∀ v, (Q v).tsupport ⊆ tsupport (g j)) ∧ (∀ v, g i • v = 0 → Q v = 0) ∧
          ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
            IsCompact u.tsupport → IsCompact v.tsupport →
              ∫ x, β x ((g i • (P ∘ₗ (g j • LinearMap.id))) u x) (v x) ∂μ =
                ∫ x, βE x (u x) (Q v x) ∂μ) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      IsSectionProperlySupported Q ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          IsCompact u.tsupport → IsCompact v.tsupport →
            ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  -- Choose `Q'ᵢⱼ = 0` for the zero pieces.
  have hpair' (i j : ι) : ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      (∀ v, (Q v).tsupport ⊆ tsupport (g j)) ∧ (∀ v, g i • v = 0 → Q v = 0) ∧
        (∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          IsCompact u.tsupport → IsCompact v.tsupport →
            ∫ x, β x ((g i • (P ∘ₗ (g j • LinearMap.id))) u x) (v x) ∂μ =
              ∫ x, βE x (u x) (Q v x) ∂μ) ∧
        (g i • (P ∘ₗ (g j • LinearMap.id)) = 0 → Q = 0) := by
    by_cases hT : g i • (P ∘ₗ (g j • LinearMap.id)) = 0
    · exact ⟨0, fun v ↦ by simp [ContMDiffSection.tsupport_zero], fun _ _ ↦ rfl,
        fun u v _ _ ↦ by simp [hT], fun _ ↦ rfl⟩
    · obtain ⟨Q, hQ₁, hQ₂, hQ₃⟩ := hpair i j hT
      exact ⟨Q, hQ₁, hQ₂, hQ₃, fun h ↦ (hT h).elim⟩
  choose Q' hQ'supp hQ'loc hQ'adj hQ'0 using hpair'
  obtain ⟨hQ', hprop, hQ'B⟩ :=
    exists_isSectionProperlySupported_locallyFiniteSum hB hBc hgB hP hQ'supp hQ'loc hQ'0
  exact ⟨_, hprop, fun u v hu hv ↦ integral_eq_integral_locallyFiniteSum hβμ hβEμ hB hgB hg1
    hQ'adj hQ'B hu hv⟩

end TauCeti

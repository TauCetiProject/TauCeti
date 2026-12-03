/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocallyFiniteSum

/-!
# Locally finite sums of pseudodifferential operators between bundles

Let `M` be a manifold modelled on `ℝⁿ`, which need not be compact, and let `E`, `F` be smooth
complex vector bundles over `M` with model fibres `V` and `W`. A classical pseudodifferential
operator `Γ(E) → Γ(F)` on a noncompact manifold is typically assembled from infinitely many local
pieces, one for each member of a locally finite cover. This file shows that such a **locally
finite sum** `s ↦ ∑ᵢ Pᵢ s` (`ContMDiffSection.locallyFiniteSum`) of classical pseudodifferential
operators `Pᵢ` of order `m` is again one, when each `Pᵢ` has its outputs supported in a compact set
`Sᵢ` and only sees its input near `Sᵢ`, the sets `Sᵢ` forming a locally finite family
(`TauCeti.locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators`), and that its
principal symbol is the sum of the principal symbols of the `Pᵢ`
(`TauCeti.sectionClassicalPrincipalSymbol_locallyFiniteSum`). These are the bundle versions of
`TauCeti.locallyFiniteSum_mem_classicalPseudodifferentialOperators` and
`TauCeti.classicalPrincipalSymbol_locallyFiniteSum`.

The sum is properly supported (`TauCeti.isSectionProperlySupported_locallyFiniteSum`): over a
compact set `K` only the finitely many `Pᵢ` with `Sᵢ` meeting `K` act, and a section supported in
`K` is only seen by those. Its matrix entries `f ↦ χ ℓ(t' (∑ᵢ Pᵢ (f ψ t⁻¹ v)))` in cut-off frames
(`TauCeti.sectionEntry`) are the locally finite sums of the entries of the `Pᵢ`
(`TauCeti.sectionEntry_locallyFiniteSum_apply`), so they are classical by the scalar theorem. The
principal symbol is local (`TauCeti.sectionClassicalPrincipalSymbol_eq_of_eventually_apply_eq`),
and near a point the sum is the finite sum of the `Pᵢ` whose sets `Sᵢ` come close.

Such sums arise by splitting a properly supported operator `Q` along a locally finite family of
compactly supported functions `gᵢ` into the pieces `s ↦ gᵢ Q (gⱼ s)`. Only finitely many of these
pieces are nonzero near each compact set
(`IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero`):
the bundle form of the scalar statement for `TauCeti.IsProperlySupported`.

## Main results

* `TauCeti.isSectionProperlySupported_locallyFiniteSum`: a locally finite sum of operators with
  outputs in compact sets `Sᵢ`, each only seeing its input near `Sᵢ`, is properly supported.
* `TauCeti.sectionEntry_locallyFiniteSum_apply`: the matrix entries of a locally finite sum are the
  locally finite sums of the matrix entries.
* `locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators_of_isSectionProperlySupported`:
  a properly supported locally finite sum of classical pseudodifferential operators of order `m`
  between bundles, with outputs in the sets `Sᵢ` of a locally finite family, is one.
* `TauCeti.locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators`: such a locally finite
  sum with compact sets `Sᵢ`, each `Pᵢ` only seeing its input near `Sᵢ`, is one.
* `TauCeti.sectionClassicalPrincipalSymbol_locallyFiniteSum`: its principal symbol is the locally
  finite sum of the principal symbols.
* `IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero`: the
  nonzero pieces `gᵢ Q gⱼ` of a properly supported operator along a locally finite family are
  locally finite.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles, and their construction from
  local pieces by a locally finite partition of unity).
-/

public section

noncomputable section

open Bundle Filter Set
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
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] {ι : Type*}
  {P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {hP : ∀ s, LocallyFinite fun i ↦ {x | P i s x ≠ 0}} {S : ι → Set M}

/-- **Locally finite sums are properly supported.** A locally finite sum of operators `Pᵢ` between
bundles, with outputs supported in compact sets `Sᵢ` forming a locally finite family and each only
seeing its input near `Sᵢ`, is properly supported. -/
theorem isSectionProperlySupported_locallyFiniteSum [T2Space M] (hS : LocallyFinite S)
    (hSc : ∀ i, IsCompact (S i)) (hsupp : ∀ i s, (P i s).tsupport ⊆ S i)
    (hloc : ∀ i s, (∀ᶠ y in 𝓝ˢ (S i), s y = 0) → P i s = 0) :
    IsSectionProperlySupported (ContMDiffSection.locallyFiniteSum P hP) := by
  refine isSectionProperlySupported_iff.2 fun K hK ↦ ?_
  -- Only the finitely many `Pᵢ` with `Sᵢ` meeting `K` see sections supported in `K` or act at
  -- points of `K`, so `K'` is the union of their sets `Sᵢ`.
  set I := (hS.finite_nonempty_inter_compact hK).toFinset
  refine ⟨⋃ i ∈ I, S i, I.isCompact_biUnion fun i _ ↦ hSc i, fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
  · refine (ContMDiffSection.tsupport_subset_iff
      (I.finite_toSet.isClosed_biUnion fun i _ ↦ (hSc i).isClosed)).2 fun x hx ↦ ?_
    rw [ContMDiffSection.locallyFiniteSum_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    by_cases hiI : i ∈ I
    · exact (P i s).eq_zero_of_notMem_tsupport fun h ↦ hx (mem_biUnion hiI (hsupp i s h))
    -- `s` vanishes off `K`, so `Pᵢ s = 0` when `Sᵢ` does not meet `K`.
    rw [hloc i s ?_, ContMDiffSection.coe_zero, Pi.zero_apply]
    refine mem_of_superset (hK.isClosed.isOpen_compl.mem_nhdsSet.2 fun y hy hyK ↦
      hiI ((hS.finite_nonempty_inter_compact hK).mem_toFinset.2 ⟨y, hy, hyK⟩)) fun y hy ↦ ?_
    exact s.eq_zero_of_notMem_tsupport fun h ↦ hy (hs h)
  · rw [ContMDiffSection.locallyFiniteSum_apply_eq_sum hS hsupp hK s hx]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hloc i s (hs.filter_mono (nhdsSet_mono (subset_biUnion_of_mem hi))),
      ContMDiffSection.coe_zero, Pi.zero_apply]

section Entry

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)

/-- **The entries of a locally finite sum.** The matrix entry of a locally finite sum of operators
between bundles is, pointwise, the locally finite sum of their matrix entries. -/
theorem sectionEntry_locallyFiniteSum_apply (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (x : M) :
    sectionEntry t ψ hψ v t' χ hχ ℓ (ContMDiffSection.locallyFiniteSum P hP) f x =
      ∑ᶠ i, sectionEntry t ψ hψ v t' χ hχ ℓ (P i) f x := by
  have hfin := (hP (f • t.cutoffFrameSection ψ hψ v)).point_finite x
  simp only [sectionEntry_apply, ContMDiffSection.locallyFiniteSum_apply]
  rw [← smul_finsum' _ (hfin.subset fun i hi h ↦ hi (by simp [h]))]
  congr 1
  exact map_finsum ((ℓ ∘L t'.continuousLinearMapAt ℂ x : F x →L[ℂ] ℂ) : F x →+ ℂ) hfin

/-- **Properly supported locally finite sums of pseudodifferential operators between bundles.**
Let `Pᵢ` be classical pseudodifferential operators of order `m` from `Γ(E)` to `Γ(F)` whose outputs
are supported in the sets `Sᵢ` of a locally finite family. If their locally finite sum
`s ↦ ∑ᵢ Pᵢ s` is properly supported, it is a classical pseudodifferential operator of order `m`. -/
theorem
    locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators_of_isSectionProperlySupported
    [T2Space M] {m : ℝ} (hS : LocallyFinite S)
    (hPm : ∀ i, P i ∈ sectionClassicalPseudodifferentialOperators m)
    (hsupp : ∀ i s, (P i s).tsupport ⊆ S i)
    (hprop : IsSectionProperlySupported (ContMDiffSection.locallyFiniteSum P hP)) :
    ContMDiffSection.locallyFiniteSum P hP ∈ sectionClassicalPseudodifferentialOperators m := by
  refine mem_sectionClassicalPseudodifferentialOperators_iff.2
    ⟨hprop, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  -- The entries of `Pᵢ` have outputs supported in `Sᵢ`, since those of `Pᵢ` are.
  have hsuppE (i : ι) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      tsupport (sectionEntry t ψ hψ v t' χ hχ ℓ (P i) f) ⊆ S i := by
    have h : Function.support (sectionEntry t ψ hψ v t' χ hχ ℓ (P i) f) ⊆
        {x | P i (f • t.cutoffFrameSection ψ hψ v) x ≠ 0} := fun x hx h ↦ hx (by simp [h])
    exact (closure_mono h).trans ((P i _).tsupport_def ▸ hsupp i _)
  have hE (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      LocallyFinite fun i ↦ Function.support (sectionEntry t ψ hψ v t' χ hχ ℓ (P i) f) :=
    hS.subset fun i ↦ subset_closure.trans (hsuppE i f)
  -- The entry of the sum is the locally finite sum of the entries.
  have heq : sectionEntry t ψ hψ v t' χ hχ ℓ (ContMDiffSection.locallyFiniteSum P hP) =
      ContMDiffMap.locallyFiniteSum (fun i ↦ sectionEntry t ψ hψ v t' χ hχ ℓ (P i)) hE :=
    LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ by
      rw [sectionEntry_locallyFiniteSum_apply, ContMDiffMap.locallyFiniteSum_apply]
  rw [heq]
  exact locallyFiniteSum_mem_classicalPseudodifferentialOperators_of_isProperlySupported hS
    (fun i ↦ (mem_sectionClassicalPseudodifferentialOperators_iff.1 (hPm i)).2 t ψ hψ v t' χ hχ ℓ)
    hsuppE (heq ▸ hprop.sectionEntry t ψ hψ v t' χ hχ ℓ)

/-- **Locally finite sums of pseudodifferential operators between bundles.** Let `Pᵢ` be classical
pseudodifferential operators of order `m` from `Γ(E)` to `Γ(F)`, and `Sᵢ` compact sets forming a
locally finite family, such that the outputs of `Pᵢ` are supported in `Sᵢ` and `Pᵢ s = 0` whenever
`s` vanishes near `Sᵢ`. Then the locally finite sum `s ↦ ∑ᵢ Pᵢ s` is a classical
pseudodifferential operator of order `m`. -/
theorem locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators [T2Space M] {m : ℝ}
    (hS : LocallyFinite S) (hSc : ∀ i, IsCompact (S i))
    (hPm : ∀ i, P i ∈ sectionClassicalPseudodifferentialOperators m)
    (hsupp : ∀ i s, (P i s).tsupport ⊆ S i)
    (hloc : ∀ i s, (∀ᶠ y in 𝓝ˢ (S i), s y = 0) → P i s = 0) :
    ContMDiffSection.locallyFiniteSum P hP ∈ sectionClassicalPseudodifferentialOperators m :=
  locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators_of_isSectionProperlySupported
    hS hPm hsupp (isSectionProperlySupported_locallyFiniteSum hS hSc hsupp hloc)

end Entry

/-- **The principal symbol of a locally finite sum.** Let `Pᵢ` be classical pseudodifferential
operators of order `m` between bundles whose outputs are supported in the sets `Sᵢ` of a locally
finite family. If their locally finite sum `s ↦ ∑ᵢ Pᵢ s` is a classical pseudodifferential operator
of order `m`, as `TauCeti.locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators`
provides, its principal symbol is the (locally finite) sum of the principal symbols of the `Pᵢ`. -/
theorem sectionClassicalPrincipalSymbol_locallyFiniteSum [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {m : ℝ} (hS : LocallyFinite S)
    (hsupp : ∀ i s, (P i s).tsupport ⊆ S i)
    (hPm : ∀ i, P i ∈ sectionClassicalPseudodifferentialOperators m)
    (hF : ContMDiffSection.locallyFiniteSum P hP ∈ sectionClassicalPseudodifferentialOperators m)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (ContMDiffSection.locallyFiniteSum P hP) x ξ =
      ∑ᶠ i, sectionClassicalPrincipalSymbol m (P i) x ξ := by
  classical
  -- On a neighbourhood `U` of `x`, only the finitely many `Pᵢ` with `Sᵢ` meeting `U` act.
  obtain ⟨U, hU, hfin⟩ := hS x
  have hzero (i : ι) (hi : i ∉ hfin.toFinset) (s) {y : M} (hy : y ∈ U) : P i s y = 0 :=
    (P i s).eq_zero_of_notMem_tsupport fun h ↦ hi (hfin.mem_toFinset.2 ⟨y, hsupp i s h, hy⟩)
  have hsum : sectionClassicalPrincipalSymbol m (ContMDiffSection.locallyFiniteSum P hP) x ξ =
      sectionClassicalPrincipalSymbol m (∑ i ∈ hfin.toFinset, P i) x ξ :=
    sectionClassicalPrincipalSymbol_eq_of_eventually_apply_eq hF
      (Submodule.sum_mem _ fun i _ ↦ hPm i) (mem_of_superset hU fun y hy s ↦ by
        rw [ContMDiffSection.locallyFiniteSum_apply, LinearMap.coe_sum, Finset.sum_apply,
          ContMDiffSection.coe_sum, Finset.sum_apply]
        exact finsum_eq_sum_of_support_subset _ fun i hi ↦
          by_contra fun h ↦ hi (hzero i h s hy)) ξ
  -- The other `Pᵢ` vanish near `x`, so their principal symbols vanish at `x`.
  rw [hsum, sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ hPm i]
  refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun h ↦ hi ?_).symm
  rw [sectionClassicalPrincipalSymbol_eq_of_eventually_apply_eq (hPm i) (zero_mem _)
    (mem_of_superset hU fun y hy s ↦ by simp [hzero i h s hy]),
    sectionClassicalPrincipalSymbol_zero]

/-! ### Pieces of a properly supported operator along a locally finite family -/

section Pieces

variable {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **Only finitely many pieces `gᵢ Q gⱼ` with `j` fixed are nonzero.** If `Q` is properly
supported and the supports of the functions `gᵢ` form a locally finite family, then for every `j`
with `gⱼ` compactly supported, `gᵢ Q gⱼ ≠ 0` for only finitely many `i`: the outputs of `Q` on
sections supported in `supp gⱼ` lie in a compact set, which meets only finitely many `supp gᵢ`.
This is `TauCeti.IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_right` for
operators between bundles. -/
theorem IsSectionProperlySupported.finite_setOf_smul_comp_comp_smul_ne_zero_right
    (hQ : IsSectionProperlySupported Q) (hg : LocallyFinite fun i ↦ tsupport (g i)) {j : ι}
    (hgj : HasCompactSupport (g j)) :
    {i | g i • (Q ∘ₗ (g j • LinearMap.id)) ≠ 0}.Finite := by
  obtain ⟨K', hK', hsupp, -⟩ := isSectionProperlySupported_iff.1 hQ _ hgj
  refine (hg.finite_nonempty_inter_compact hK').subset fun i hi ↦ ?_
  by_contra hiK
  refine hi (LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_)
  -- At a point of `supp gᵢ`, which misses `K'`, the output `Q (gⱼ s)` vanishes.
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, LinearMap.zero_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ tsupport (g i)
  · rw [(Q (g j • s)).eq_zero_of_notMem_tsupport fun h ↦ hiK ⟨x, hx, hsupp _
      ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
        inter_subset_left) h⟩, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **Only finitely many pieces `gᵢ Q gⱼ` with `i` fixed are nonzero.** If `Q` is properly
supported and the supports of the functions `gⱼ` form a locally finite family, then for every `i`
with `gᵢ` compactly supported, `gᵢ Q gⱼ ≠ 0` for only finitely many `j`: the values of `Q` on
`supp gᵢ` only depend on its input near a compact set, which meets only finitely many `supp gⱼ`.
This is `TauCeti.IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_left` for
operators between bundles. -/
theorem IsSectionProperlySupported.finite_setOf_smul_comp_comp_smul_ne_zero_left
    (hQ : IsSectionProperlySupported Q) (hg : LocallyFinite fun j ↦ tsupport (g j)) {i : ι}
    (hgi : HasCompactSupport (g i)) :
    {j | g i • (Q ∘ₗ (g j • LinearMap.id)) ≠ 0}.Finite := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨K', hK', -, hloc⟩ := isSectionProperlySupported_iff.1 hQ _ hgi
  obtain ⟨L, hL, hK'L⟩ := exists_compact_superset hK'
  refine (hg.finite_nonempty_inter_compact hL).subset fun j hj ↦ ?_
  by_contra hjL
  refine hj (LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, LinearMap.zero_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ tsupport (g i)
  · -- `gⱼ s` vanishes on `interior L`, a neighbourhood of `K'` which misses `supp gⱼ`.
    rw [hloc _ (mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK'L) fun y hy ↦ ?_) x hx,
      smul_zero]
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hjL ⟨y, h, interior_subset hy⟩]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **The nonzero pieces `gᵢ Q gⱼ` are locally finite.** If `Q` is properly supported and the
compactly supported functions `gᵢ` have supports in sets `Bᵢ` forming a locally finite family, then
the sets `Bᵢ ∪ Bⱼ`, over the pairs `(i, j)` with `gᵢ Q gⱼ ≠ 0`, form a locally finite family. This
is `TauCeti.IsProperlySupported.locallyFinite_setOf_mem_union_and_mulLeft_comp_comp_mulLeft_ne_zero`
for operators between bundles. -/
theorem IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero
    (hQ : IsSectionProperlySupported Q) {B : ι → Set M} (hB : LocallyFinite B)
    (hgB : ∀ i, tsupport (g i) ⊆ B i) (hgc : ∀ i, HasCompactSupport (g i)) :
    LocallyFinite fun p : ι × ι ↦
      {x | x ∈ B p.1 ∪ B p.2 ∧ g p.1 • (Q ∘ₗ (g p.2 • LinearMap.id)) ≠ 0} := by
  have hgf : LocallyFinite fun i ↦ tsupport (g i) := hB.subset hgB
  intro x
  obtain ⟨U, hU, hUf⟩ := hB x
  -- A pair whose set meets `U` has a first or second index among the finitely many with `Bᵢ`
  -- meeting `U`, and then finitely many choices of the other index.
  refine ⟨U, hU, ((hUf.biUnion fun i _ ↦
    ((hQ.finite_setOf_smul_comp_comp_smul_ne_zero_left hgf (hgc i)).image
      fun j ↦ (i, j))).union (hUf.biUnion fun j _ ↦
    ((hQ.finite_setOf_smul_comp_comp_smul_ne_zero_right hgf (hgc j)).image
      fun i ↦ (i, j)))).subset ?_⟩
  rintro ⟨i, j⟩ ⟨y, ⟨hyB | hyB, hT⟩, hyU⟩
  · exact Or.inl (mem_biUnion ⟨y, hyB, hyU⟩ ⟨j, hT, rfl⟩)
  · exact Or.inr (mem_biUnion ⟨y, hyB, hyU⟩ ⟨i, hT, rfl⟩)

end Pieces

end TauCeti

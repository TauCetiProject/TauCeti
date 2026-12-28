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

## Main results

* `TauCeti.locallyFinite_smul_apply_ne_zero`: operators multiplied on the left by functions with
  locally finite supports have locally finite sums.
* `TauCeti.isSectionProperlySupported_locallyFiniteSum`: a locally finite sum of operators with
  outputs in compact sets `Sᵢ`, each only seeing its input near `Sᵢ`, is properly supported.
* `TauCeti.exists_isSectionProperlySupported_locallyFiniteSum`: operators attached to the pieces
  `u ↦ gᵢ T (gⱼ u)` of a properly supported operator `T`, with outputs in `supp gⱼ` and only seeing
  their inputs on `supp gᵢ`, have a properly supported locally finite sum.
* `TauCeti.sectionEntry_locallyFiniteSum_apply`: the matrix entries of a locally finite sum are the
  locally finite sums of the matrix entries.
* `locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators_of_isSectionProperlySupported`:
  a properly supported locally finite sum of classical pseudodifferential operators of order `m`
  between bundles, with outputs in the sets `Sᵢ` of a locally finite family, is one.
* `TauCeti.locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators`: such a locally finite
  sum with compact sets `Sᵢ`, each `Pᵢ` only seeing its input near `Sᵢ`, is one.
* `TauCeti.sectionClassicalPrincipalSymbol_locallyFiniteSum`: its principal symbol is the locally
  finite sum of the principal symbols.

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

/-- Operators `Tᵢ` between bundles multiplied on the left by functions `gᵢ` with locally finite
supports have locally finite sums: the sets where `(gᵢ Tᵢ) s` does not vanish form a locally finite
family. -/
theorem locallyFinite_smul_apply_ne_zero {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : LocallyFinite fun i ↦ tsupport (g i))
    (T : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    LocallyFinite fun i ↦ {x | (g i • T i) s x ≠ 0} :=
  hg.subset fun i x hx ↦ subset_tsupport _ fun h ↦ hx <| by
    rw [LinearMap.smul_apply, ContMDiffSection.smul_apply_of_normedAlgebra, h, zero_smul]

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

section Pieces

variable [T2Space M] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']

/-- **Locally finite sums of operators attached to the pieces of a properly supported operator.**
Let the functions `gᵢ` have supports in compact sets `Bᵢ` forming a locally finite family, and let
`T : Γ(E) → Γ(F)` be properly supported. Let `Q'ᵢⱼ : Γ(F') → Γ(E')` be operators with outputs
supported in `supp gⱼ`, vanishing on the sections `v` with `gᵢ v = 0`, and zero when the piece
`u ↦ gᵢ T (gⱼ u)` is. Then the locally finite sum of the `Q'ᵢⱼ` is defined and properly supported,
and `Q'ᵢⱼ v x ≠ 0` only at points `x` of `Bⱼ`, for sections `v` not vanishing on `Bᵢ`. This
assembles transposes and formal adjoints of `T` from those of its pieces. -/
theorem exists_isSectionProperlySupported_locallyFiniteSum
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {B : ι → Set M} (hB : LocallyFinite B)
    (hBc : ∀ i, IsCompact (B i)) (hgB : ∀ i, tsupport (g i) ⊆ B i)
    {T : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hT : IsSectionProperlySupported T)
    {Q' : ι → ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    (hsupp : ∀ i j v, (Q' i j v).tsupport ⊆ tsupport (g j))
    (hloc : ∀ i j v, g i • v = 0 → Q' i j v = 0)
    (h0 : ∀ i j, g i • (T ∘ₗ (g j • LinearMap.id)) = 0 → Q' i j = 0) :
    ∃ hQ' : ∀ v, LocallyFinite fun p : ι × ι ↦ {x | Q' p.1 p.2 v x ≠ 0},
      IsSectionProperlySupported
          (ContMDiffSection.locallyFiniteSum (fun p : ι × ι ↦ Q' p.1 p.2) hQ') ∧
        ∀ (p : ι × ι) v x, Q' p.1 p.2 v x ≠ 0 → x ∈ B p.2 ∧ ∃ y ∈ B p.1, v y ≠ 0 := by
  set U := fun i j ↦ g i • (T ∘ₗ (g j • LinearMap.id))
  -- The nonzero pieces sit over the sets `Bᵢ ∪ Bⱼ`, which form a locally finite family.
  set S := fun p : ι × ι ↦ {x | x ∈ B p.1 ∪ B p.2 ∧ U p.1 p.2 ≠ 0}
  have hS : LocallyFinite S := hT.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero
    hB hgB fun i ↦ (hBc i).of_isClosed_subset (isClosed_tsupport _) (hgB i)
  have hsuppS (p : ι × ι) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) :
      (Q' p.1 p.2 v).tsupport ⊆ S p := by
    by_cases hU : U p.1 p.2 = 0
    · simp [h0 _ _ hU, ContMDiffSection.tsupport_zero]
    · exact fun x hx ↦ ⟨Or.inr (hgB _ (hsupp _ _ v hx)), hU⟩
  -- `Q'ᵢⱼ v` vanishes when `v` vanishes on `Bᵢ`.
  have hvanish (p : ι × ι) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
      (hv : ∀ y ∈ B p.1, v y = 0) : Q' p.1 p.2 v = 0 :=
    hloc _ _ v <| ContMDiffSection.ext fun x ↦ by
      by_cases hx : x ∈ tsupport (g p.1)
      · simp [hv x (hgB _ hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
  have hQ' (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) :
      LocallyFinite fun p : ι × ι ↦ {x | Q' p.1 p.2 v x ≠ 0} :=
    hS.subset fun p x hx ↦ hsuppS p v ((Q' p.1 p.2 v).mem_tsupport_of_ne_zero hx)
  refine ⟨hQ', isSectionProperlySupported_locallyFiniteSum hS (fun p ↦ ?_) hsuppS
    fun p v hv ↦ ?_, fun p v x hx ↦
      ⟨hgB _ (hsupp _ _ v ((Q' p.1 p.2 v).mem_tsupport_of_ne_zero hx)), by_contra fun h ↦ hx <| by
        rw [hvanish p v fun y hy ↦ by_contra fun hy' ↦ h ⟨y, hy, hy'⟩,
          ContMDiffSection.coe_zero, Pi.zero_apply]⟩⟩
  · by_cases hU : U p.1 p.2 = 0
    · simp [S, hU]
    · simpa [S, hU] using (hBc p.1).union (hBc p.2)
  · by_cases hU : U p.1 p.2 = 0
    · simp [h0 _ _ hU]
    · exact hvanish p v fun y hy ↦ hv.self_of_nhdsSet y ⟨Or.inl hy, hU⟩

end Pieces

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

end TauCeti

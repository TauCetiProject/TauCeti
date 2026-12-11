/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ConstantNullity
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Fredholm.StabilizedPerturbation
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.Complement
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Stabilizing a Fredholm family over a compact set of parameters

Let `T x : E →L[𝕜] F` be a family of Fredholm operators between Banach spaces, continuous in a
parameter `x`. Near one parameter a single finite-dimensional subspace `S` of the target makes the
stabilized operators `(e, σ) ↦ T x e + σ` onto
(`ContinuousLinearMap.IsFredholm.exists_stabilization_kernel_coordinates`). This file makes one
stabilizer work over a whole compact set `K` of parameters, by summing the stabilizers of finitely
many parameters whose neighbourhoods cover `K`. Enlarging a stabilizer keeps the stabilized
operators onto (`ContinuousLinearMap.surjective_coprod_of_comp`), so the sum works near every
point of `K`. The kernels and cokernels of the operators `T x` themselves may jump in dimension
across `K`; no constant-rank hypothesis is made. The same covering argument chooses, among
stabilizing vectors that move continuously with the parameter, one finite family that spans the
cokernels near all of `K`
(`ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top`); this is how one
finite family of perturbations is chosen over a compact moduli space.

Over such a stabilizer:

* **Uniform perturbation radius.** The stabilized operators have bounded right inverses whose norms
  are bounded over `K` by one constant `C`
  (`ContinuousLinearMap.exists_eventually_nhdsSet_rightInverse_norm_le`). Over `ℝ` or `ℂ`, the
  perturbation theorem `ContinuousLinearMap.IsFredholm.isFredholm_and_index_eq_of_norm_sub_mul_lt`
  then gives one radius `ε > 0` such that every operator within `ε` of some `T x`, `x ∈ K`, is
  Fredholm with the index of `T x`.
* **Kernel bundles.** On a set of parameters where the index is a constant `k`, the stabilized
  operators are onto with kernels of dimension `k + dim S`, so these kernels have continuous local
  frames (`TauCeti.hasLocalSubbundleFrames_ker_coprod_of_surjective`), and over `ℝ` or `ℂ` they
  form a vector bundle of rank `k + dim S`, a subbundle of the trivial bundle with fibre `E × S`
  (`TauCeti.HasLocalSubbundleFrames.vectorBundle`). For a compact
  set of parameters of constant index, the bundle is defined on an open neighbourhood of it.

Over a compact parameter family these give the finite-dimensional stabilized kernels, and the
uniform bounds, that the determinant lines of Fredholm families and the stabilized gluing of
Cauchy–Riemann operators are read from.

## Main results

* `ContinuousLinearMap.exists_stabilization_of_isCompact`: one finite-dimensional stabilizer,
  inside any dense subspace of the target, makes the stabilized operators onto near a compact set
  of Fredholm parameters.
* `ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top`: if at each point
  of a compact set of parameters finitely many vectors from a family depending continuously on the
  parameter span the target together with the range, then one finite subfamily does so near the
  whole compact set.
* `ContinuousLinearMap.exists_pos_isFredholm_and_index_eq_of_isCompact`: over `ℝ` or `ℂ`, a
  perturbation radius for Fredholmness and the index, uniform over a compact set of parameters.
* `ContinuousLinearMap.exists_stabilization_hasLocalSubbundleFrames_of_isCompact`: for a compact
  set of parameters of constant index, one stabilizer whose stabilized kernels form a bundle on an
  open neighbourhood of the set.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix A.2 (stabilization of Fredholm families over compact parameter spaces, and the
  determinant line bundle).
-/

public section

open Bundle Filter Function Module Set Topology

namespace ContinuousLinearMap

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [TopologicalSpace X] {T : X → E →L[𝕜] F} {K : Set X}

/-- **One stabilizer for a compact family of Fredholm operators.** Let `T` be continuous at each
point of a compact set `K`, with `T x` Fredholm for every `x ∈ K`. Then there is one
finite-dimensional subspace `S` of the target, inside any prescribed dense subspace `D`, such that
near `K` every `T x` is Fredholm and the stabilized operator `(e, σ) ↦ T x e + σ` is onto. -/
theorem exists_stabilization_of_isCompact (hK : IsCompact K) (hT : ∀ x ∈ K, ContinuousAt T x)
    (hfred : ∀ x ∈ K, IsFredholm (T x)) {D : Submodule 𝕜 F} (hD : Dense (D : Set F)) :
    ∃ S : Submodule 𝕜 F, S ≤ D ∧ FiniteDimensional 𝕜 S ∧
      ∀ᶠ x in 𝓝ˢ K, IsFredholm (T x) ∧ Surjective ((T x).coprod S.subtypeL) := by
  -- Near each point of `K`, the stabilizer of that point works.
  have hloc (x : X) (hx : x ∈ K) : ∃ S : Submodule 𝕜 F, S ≤ D ∧ FiniteDimensional 𝕜 S ∧
      ∀ᶠ y in 𝓝 x, IsFredholm (T y) ∧ Surjective ((T y).coprod S.subtypeL) := by
    obtain ⟨S, hSD, -, hS, Q, hQ⟩ :=
      (hfred x hx).exists_le_isTopCompl_rightInverse_coprod_of_dense hD
    have : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
    refine ⟨S, hSD, hS, ((hT x hx).eventually (hfred x hx).eventually_nhds).and ?_⟩
    filter_upwards [eventually_exists_rightInverse_norm_le (A := fun y ↦ (T y).coprod S.subtypeL)
      ((hT x hx).continuousLinearMapCoprod continuousAt_const) hQ] with y hy
    obtain ⟨Q', hQ', -⟩ := hy
    exact (rightInverse_of_comp hQ').surjective
  choose S hSD hS hev using hloc
  -- Finitely many of these neighbourhoods cover `K`; their stabilizers sum to one stabilizer.
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover_nhdsSet' _ hev
  have : ∀ x : K, FiniteDimensional 𝕜 (S x x.property) := fun x ↦ hS x x.property
  refine ⟨t.sup fun x ↦ S x x.property, Finset.sup_le fun x _ ↦ hSD x x.property, inferInstance,
    mem_of_superset ht fun y hy ↦ ?_⟩
  obtain ⟨x, hxt, hy, hsurj⟩ := mem_iUnion₂.1 hy
  exact ⟨hy, surjective_coprod_of_comp (ι := Submodule.inclusion (Finset.le_sup hxt))
    (fun _ ↦ rfl) hsurj⟩

/-- **One finite family of moving stabilizing vectors for a compact family.** Let `T` be continuous
at each point of a compact set `K`, and let `v i : X → F`, for indices `i` in a set `s`, be vectors
of the target depending on the parameter continuously at each point of `K`. Suppose that at each
`x ∈ K` finitely many of the vectors `v i x`, `i ∈ s`, span the target together with the range of
`T x`. Then one finite set `t ⊆ s` of indices does so at every parameter near `K`. Unlike in
`ContinuousLinearMap.exists_stabilization_of_isCompact`, the stabilizing vectors move with the
parameter, and no Fredholm hypothesis is made. -/
theorem exists_finset_eventually_nhdsSet_range_sup_span_eq_top {ι : Type*} {s : Set ι}
    {v : ι → X → F} (hK : IsCompact K) (hT : ∀ x ∈ K, ContinuousAt T x)
    (hv : ∀ i ∈ s, ∀ x ∈ K, ContinuousAt (v i) x)
    (hspan : ∀ x ∈ K, ∃ t : Finset ι, ↑t ⊆ s ∧
      LinearMap.range (T x : E →ₗ[𝕜] F) ⊔ Submodule.span 𝕜 ((fun i ↦ v i x) '' t) = ⊤) :
    ∃ t : Finset ι, ↑t ⊆ s ∧ ∀ᶠ x in 𝓝ˢ K,
      LinearMap.range (T x : E →ₗ[𝕜] F) ⊔ Submodule.span 𝕜 ((fun i ↦ v i x) '' t) = ⊤ := by
  classical
  -- Near each point of `K`, the finite family of that point works: with the vectors `v i y`,
  -- `i ∈ t`, as one operator `L y : 𝕜^t → F`, the condition is surjectivity of
  -- `(e, a) ↦ T y e + L y a`, an open condition on an operator continuous in `y`.
  have hloc (x : X) (hx : x ∈ K) : ∃ t : Finset ι, ↑t ⊆ s ∧ ∀ᶠ y in 𝓝 x,
      LinearMap.range (T y : E →ₗ[𝕜] F) ⊔ Submodule.span 𝕜 ((fun i ↦ v i y) '' t) = ⊤ := by
    obtain ⟨t, hts, ht⟩ := hspan x hx
    set L : X → (t → 𝕜) →L[𝕜] F :=
      fun y ↦ ∑ i : t, (toSpanSingleton 𝕜 (v i y)).comp (proj (R := 𝕜) (φ := fun _ : t ↦ 𝕜) i)
    have hL (y : X) : LinearMap.range (L y : (t → 𝕜) →ₗ[𝕜] F) =
        Submodule.span 𝕜 ((fun i ↦ v i y) '' t) := by
      have : (L y : (t → 𝕜) →ₗ[𝕜] F) = Fintype.linearCombination 𝕜 fun i : t ↦ v i y := by
        ext a
        simp [L, Fintype.linearCombination_apply]
      rw [this, Fintype.range_linearCombination, Set.image_eq_range]
      -- The subtypes of `t` as a finset and as a set agree: `Finset.mem_coe` is `Iff.rfl`.
      rfl
    have hLc : ContinuousAt L x := by
      refine tendsto_finsetSum _ fun i _ ↦ ContinuousAt.clm_comp ?_ continuousAt_const
      exact (toSpanSingletonCLE (𝕜 := 𝕜) (E := F)).continuous.continuousAt.comp
        (hv i (hts i.property) x hx)
    have hiff (y : X) : Surjective ((T y).coprod (L y)) ↔
        LinearMap.range (T y : E →ₗ[𝕜] F) ⊔ Submodule.span 𝕜 ((fun i ↦ v i y) '' t) = ⊤ := by
      rw [surjective_coprod_iff, hL]
    refine ⟨t, hts, ?_⟩
    filter_upwards [((hT x hx).continuousLinearMapCoprod hLc).preimage_mem_nhds
      (TauCeti.isOpen_setOf_surjective_of_completeSpace.mem_nhds ((hiff x).2 ht))] with y hy
    exact (hiff y).1 hy
  choose t hts ht using hloc
  -- Finitely many of these neighbourhoods cover `K`; their index sets unite to one finite set.
  obtain ⟨u, hu⟩ := hK.elim_nhds_subcover_nhdsSet' _ ht
  refine ⟨u.biUnion fun x ↦ t x x.property, by simpa using fun x hx _ ↦ hts x hx,
    mem_of_superset hu fun y hy ↦ ?_⟩
  obtain ⟨x, hxu, hy⟩ := mem_iUnion₂.1 hy
  refine eq_top_iff.2 (hy.ge.trans (sup_le_sup_left (Submodule.span_mono (image_mono ?_)) _))
  exact_mod_cast Finset.subset_biUnion_of_mem (fun x : K ↦ t x x.property) hxu

/-- **A uniform perturbation radius over a compact family.** Over `ℝ` or `ℂ`, let `T` be
continuous at each point of a compact set `K`, with `T x` Fredholm for every `x ∈ K`. Then there is
one radius `ε > 0` such that, for every `x` near `K`, every operator within `ε` of `T x` is Fredholm
with the index of `T x`. -/
theorem exists_pos_isFredholm_and_index_eq_of_isCompact [IsRCLikeNormedField 𝕜]
    (hK : IsCompact K) (hT : ∀ x ∈ K, ContinuousAt T x) (hfred : ∀ x ∈ K, IsFredholm (T x)) :
    ∃ ε > 0, ∀ᶠ x in 𝓝ˢ K, ∀ T' : E →L[𝕜] F, ‖T' - T x‖ < ε →
      IsFredholm T' ∧ T'.index = (T x).index := by
  -- The radius comes from a single stabilizer of the family over `K`, whose stabilized operators
  -- have right inverses bounded uniformly over `K`.
  obtain ⟨S, -, hS, hev⟩ := exists_stabilization_of_isCompact hK hT hfred (D := ⊤) (by simp)
  have : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
  -- The stabilized operators have right inverses bounded by `C` near `K`.
  obtain ⟨C, hC⟩ := exists_eventually_nhdsSet_rightInverse_norm_le (A := fun x ↦ (T x).coprod
    S.subtypeL) hK (fun x hx ↦ (hT x hx).continuousLinearMapCoprod continuousAt_const)
    fun x hx ↦ by
      obtain ⟨hfx, hsurj⟩ := hev.self_of_nhdsSet x hx
      obtain ⟨Q, hQ⟩ := ((T x).coprod S.subtypeL).exists_rightInverse_iff_closedComplemented_ker
        (isQuotientMap _ hsurj) |>.2
          (hfx.coprod_of_finiteDimensional S.subtypeL).closedComplemented_ker
      exact ⟨Q, ContinuousLinearMap.ext hQ⟩
  set C' := max C 0 + 1
  have hC' : 0 < C' := by positivity
  refine ⟨1 / (2 * C'), by positivity, ?_⟩
  filter_upwards [hC, hev] with x hCx hx T' hT'
  obtain ⟨Q, hQ, hQC⟩ := hCx
  refine hx.1.isFredholm_and_index_eq_of_norm_sub_mul_lt hQ ?_
  calc ‖T' - T x‖ * ‖Q‖ ≤ ‖T' - T x‖ * C' :=
        mul_le_mul_of_nonneg_left (hQC.trans ((le_max_left C 0).trans (by simp [C'])))
          (norm_nonneg _)
    _ < 1 / (2 * C') * C' := mul_lt_mul_of_pos_right hT' hC'
    _ = 1 / 2 := by field_simp

/-- **Stabilized kernel bundles over a compact family.** Let `T` be continuous on an open set `W`
containing a compact set `K`, with `T x` Fredholm of index `k` for every `x ∈ K`. Then there are a
finite-dimensional subspace `S` of the target, inside any prescribed dense subspace `D`, and an open
set `U` with `K ⊆ U ⊆ W`, such that for every `x ∈ U` the operator `T x` is Fredholm of index `k`
and the stabilized operator `(e, σ) ↦ T x e + σ` is onto. The kernels of the stabilized operators
over `U` have continuous local frames with `k + dim S` members, as subspaces of the fibres of the
trivial bundle `U × (E × S)`; over `ℝ` or `ℂ` they form a vector bundle of rank `k + dim S`
(`TauCeti.HasLocalSubbundleFrames.vectorBundle`). -/
theorem exists_stabilization_hasLocalSubbundleFrames_of_isCompact (hK : IsCompact K)
    {W : Set X} (hW : IsOpen W) (hKW : K ⊆ W) (hT : ContinuousOn T W) {k : ℤ}
    (hfred : ∀ x ∈ K, IsFredholm (T x)) (hk : ∀ x ∈ K, (T x).index = k) {D : Submodule 𝕜 F}
    (hD : Dense (D : Set F)) :
    ∃ S : Submodule 𝕜 F, S ≤ D ∧ FiniteDimensional 𝕜 S ∧ ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      U ⊆ W ∧ (∀ x ∈ U, IsFredholm (T x) ∧ (T x).index = k ∧
        Surjective ((T x).coprod S.subtypeL)) ∧
      letI : TopologicalSpace (TotalSpace (E × S) (Trivial U (E × S))) :=
        Trivial.topologicalSpace U (E × S)
      TauCeti.HasLocalSubbundleFrames (E × S) (Fin (k + finrank 𝕜 S).toNat)
        (E := Trivial U (E × S)) fun x : U ↦ ((T x).coprod S.subtypeL).ker := by
  have hTK (x : X) (hx : x ∈ K) : ContinuousAt T x := hT.continuousAt (hW.mem_nhds (hKW hx))
  obtain ⟨S, hSD, hS, hev⟩ := exists_stabilization_of_isCompact hK hTK hfred hD
  have := hS
  -- Near `K`, the operators stay Fredholm of index `k`.
  have hind : ∀ᶠ x in 𝓝ˢ K, IsFredholm (T x) ∧ (T x).index = k :=
    eventually_nhdsSet_iff_forall.2 fun x hx ↦ ((hTK x hx).eventually
      (hfred x hx).eventually_isFredholm_and_index_eq).mono fun _ h ↦ ⟨h.1, h.2.trans (hk x hx)⟩
  obtain ⟨U, hU, hKU, hUs⟩ := mem_nhdsSet_iff_exists.1 ((hev.and hind).and (hW.mem_nhdsSet.2 hKW))
  have hUW : U ⊆ W := fun x hx ↦ (hUs hx).2
  have hUP (x : X) (hx : x ∈ U) : IsFredholm (T x) ∧ (T x).index = k ∧
      Surjective ((T x).coprod S.subtypeL) :=
    ⟨(hUs hx).1.2.1, (hUs hx).1.2.2, (hUs hx).1.1.2⟩
  refine ⟨S, hSD, hS, U, hU, hKU, hUW, hUP,
    TauCeti.hasLocalSubbundleFrames_ker_coprod_of_surjective hT hW hUW (fun x hx ↦ (hUP x hx).1)
      (fun x hx ↦ (hUP x hx).2.2) fun x hx ↦ ?_⟩
  -- The stabilized kernels have dimension `k + dim S ≥ 0`.
  have := (hUP x hx).1.finite_ker
  rw [← (hUP x hx).2.1, ← finrank_ker_coprod_eq_index_add_of_surjective _ _ (hUP x hx).2.2,
    Int.toNat_natCast]

end ContinuousLinearMap

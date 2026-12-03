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
across `K`; no constant-rank hypothesis is made.

Over such a stabilizer:

* **Uniform perturbation radius.** The stabilized operators have bounded right inverses whose norms
  are bounded over `K` by one constant `C`
  (`ContinuousLinearMap.exists_eventually_nhdsSet_rightInverse_norm_le`). The perturbation theorem
  `ContinuousLinearMap.IsFredholm.isFredholm_and_index_eq_of_norm_sub_mul_lt` then gives one
  radius `ε > 0` such that every operator within `ε` of some `T x`, `x ∈ K`, is Fredholm with the
  index of `T x`.
* **Kernel bundles.** On a set of parameters where the index is a constant `k`, the stabilized
  operators are onto with kernels of dimension `k + dim S`, so these kernels have continuous local
  frames, and over `ℝ` or `ℂ` they form a vector bundle of rank `k + dim S`, a subbundle of the
  trivial bundle with fibre `E × S` (`TauCeti.HasLocalSubbundleFrames.vectorBundle`). For a compact
  set of parameters of constant index, the bundle is defined on an open neighbourhood of it.

Over a compact parameter family these give the finite-dimensional stabilized kernels, and the
uniform bounds, that the determinant lines of Fredholm families and the stabilized gluing of
Cauchy–Riemann operators are read from.

## Main results

* `ContinuousLinearMap.exists_stabilization_of_isCompact`: one finite-dimensional stabilizer,
  inside any dense subspace of the target, makes the stabilized operators onto near a compact set
  of Fredholm parameters.
* `ContinuousLinearMap.exists_pos_isFredholm_and_index_eq_of_isCompact`: a perturbation radius
  for Fredholmness and the index, uniform over a compact set of parameters.
* `TauCeti.hasLocalSubbundleFrames_ker_coprod_of_surjective`: where the stabilized operators are
  onto and the index is constant, their kernels have continuous local frames.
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

/-- **A uniform perturbation radius over a compact family.** Let `T` be continuous at each point of
a compact set `K`, with `T x` Fredholm for every `x ∈ K`. Then there is one radius `ε > 0` such
that, for every `x` near `K`, every operator within `ε` of `T x` is Fredholm with the index of
`T x`.

The radius comes from a single stabilizer of the family over `K`
(`ContinuousLinearMap.exists_stabilization_of_isCompact`), whose stabilized operators have right
inverses bounded uniformly over `K`. -/
theorem exists_pos_isFredholm_and_index_eq_of_isCompact [IsRCLikeNormedField 𝕜]
    (hK : IsCompact K) (hT : ∀ x ∈ K, ContinuousAt T x) (hfred : ∀ x ∈ K, IsFredholm (T x)) :
    ∃ ε > 0, ∀ᶠ x in 𝓝ˢ K, ∀ T' : E →L[𝕜] F, ‖T' - T x‖ < ε →
      IsFredholm T' ∧ T'.index = (T x).index := by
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

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [TopologicalSpace X] {T : X → E →L[𝕜] F}

/-- **Stabilized kernels of constant index have local frames.** Let `T` be continuous on an open
set `W`, and let `s ⊆ W` be a set of parameters at which `T x` is Fredholm, the stabilized operator
`(e, σ) ↦ T x e + σ` by a finite-dimensional subspace `S` is onto, and the index of `T x` plus
`dim S` is `r`. Then the kernels of the stabilized operators, which have dimension `r`, have
continuous local frames with `r` members near every point of `s`, as subspaces of the fibres of
the trivial bundle `s × (E × S)`. Over `ℝ` or `ℂ` they form a vector bundle of rank `r`
(`TauCeti.HasLocalSubbundleFrames.vectorBundle`), although the kernels of `T x` may jump. -/
theorem hasLocalSubbundleFrames_ker_coprod_of_surjective {S : Submodule 𝕜 F}
    [FiniteDimensional 𝕜 S] {W s : Set X} (hT : ContinuousOn T W) (hW : IsOpen W) (hsW : s ⊆ W)
    {r : ℕ} (hfred : ∀ x ∈ s, IsFredholm (T x))
    (hsurj : ∀ x ∈ s, Surjective ((T x).coprod S.subtypeL))
    (hr : ∀ x ∈ s, (T x).index + finrank 𝕜 S = r) :
    -- The total space carries the topology of the trivial bundle, not that of a product of two
    -- bundles, which instance search would otherwise find for the fibre `E × S`.
    letI : TopologicalSpace (TotalSpace (E × S) (Trivial s (E × S))) :=
      Trivial.topologicalSpace s (E × S)
    HasLocalSubbundleFrames (E × S) (Fin r) (E := Trivial s (E × S))
      fun x : s ↦ ((T x).coprod S.subtypeL).ker := by
  have : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
  refine hasLocalSubbundleFrames_ker_of_isFredholm (T := fun x ↦ (T x).coprod S.subtypeL)
    (hT.continuousLinearMapCoprod continuousOn_const) hW hsW
    (fun x hx ↦ (hfred x hx).coprod_of_finiteDimensional _) fun x hx ↦ ?_
  have := (hfred x hx).finite_ker
  have hind := index_eq_finrank_ker_coprod_sub_of_surjective _ _ (hsurj x hx)
  have := hr x hx
  omega

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [TopologicalSpace X] {T : X → E →L[𝕜] F} {K : Set X}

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
  have hk' := index_eq_finrank_ker_coprod_sub_of_surjective _ _ (hUP x hx).2.2
  rw [(hUP x hx).2.1] at hk' ⊢
  omega

end ContinuousLinearMap

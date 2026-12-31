/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Locally finite sums of operators into smooth sections

Let `Pᵢ` be linear maps from a module `X` into the `C^n` sections of a vector bundle `V → M`, such
that for every `f` the nonzero loci of the sections `Pᵢ f` form a locally finite family. Then
`f ↦ ∑ᶠ i, Pᵢ f` is again a linear map into the `C^n` sections
(`ContMDiffSection.locallyFiniteSum`): the sum is smooth because near every point only finitely
many terms are nonzero (`ContMDiff.finsum_section_of_locallyFinite`). Such sums glue operators
between sections along a partition of unity; this is the bundle version of
`ContMDiffMap.locallyFiniteSum`.

The operators are linear over a normed field `𝕜'` extending the field `𝕜` of the base, acting on
the sections through `ContMDiffSection.instModuleOfNormedAlgebra`. This covers complex bundles over
a real manifold, the setting of pseudodifferential operators between bundles.

## Main results

* `ContMDiffSection.locallyFiniteSum`: the locally finite sum `f ↦ ∑ᶠ i, Pᵢ f` of linear maps into
  the `C^n` sections.
* `ContMDiffSection.locallyFiniteSum_apply_eq_sum`: at a point of a compact set `K`, the sum is
  the finite sum over the indices whose output supports `Sᵢ` meet `K`.
* `ContMDiffSection.locallyFinite_smul_apply_ne_zero`: linear maps into the `C^n` sections,
  multiplied by functions with locally finite supports, have locally finite sums.
-/

public section

noncomputable section

open Set Bundle
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module 𝕜' (V x)]
  [VectorBundle 𝕜 F V] [VectorBundle 𝕜' F V]
  {X : Type*} [AddCommMonoid X] [Module 𝕜' X] {ι : Type*}

/-- The **locally finite sum** `f ↦ ∑ᶠ i, Pᵢ f` of linear maps `Pᵢ` into the `C^n` sections of a
vector bundle, when for every `f` the nonzero loci of the sections `Pᵢ f` form a locally finite
family. -/
def locallyFiniteSum (P : ι → X →ₗ[𝕜'] Cₛ^n⟮I; F, V⟯)
    (hP : ∀ f, LocallyFinite fun i ↦ {x | P i f x ≠ 0}) : X →ₗ[𝕜'] Cₛ^n⟮I; F, V⟯ where
  toFun f := ⟨fun x ↦ ∑ᶠ i, P i f x,
    ContMDiff.finsum_section_of_locallyFinite (hP f) fun i ↦ (P i f).contMDiff⟩
  map_add' f g := by
    ext x
    simp only [map_add, coeFn_mk, coe_add, Pi.add_apply]
    exact finsum_add_distrib ((hP f).point_finite x) ((hP g).point_finite x)
  map_smul' c f := by
    ext x
    simp only [map_smul, coeFn_mk, coe_smul_of_normedAlgebra, Pi.smul_apply, RingHom.id_apply]
    exact (smul_finsum' c ((hP f).point_finite x)).symm

variable {P : ι → X →ₗ[𝕜'] Cₛ^n⟮I; F, V⟯} {hP : ∀ f, LocallyFinite fun i ↦ {x | P i f x ≠ 0}}

/-- Linear maps `Tᵢ` into the `C^n` sections, multiplied by `C^n` functions `gᵢ` with locally finite
supports, have locally finite sums: for every `f` the sets where `(gᵢ Tᵢ) f` does not vanish form a
locally finite family. -/
theorem locallyFinite_smul_apply_ne_zero [ContMDiffRing 𝓘(𝕜, 𝕜') n 𝕜']
    {g : ι → C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯} (hg : LocallyFinite fun i ↦ _root_.tsupport (g i))
    (T : ι → X →ₗ[𝕜'] Cₛ^n⟮I; F, V⟯) (f : X) :
    LocallyFinite fun i ↦ {x | (g i • T i) f x ≠ 0} :=
  hg.subset fun i x hx ↦ subset_tsupport _ fun h ↦ hx <| by
    rw [LinearMap.smul_apply, smul_apply_of_normedAlgebra, h, zero_smul]

/-- A locally finite sum of operators is evaluated pointwise as a `finsum`. -/
@[simp]
theorem locallyFiniteSum_apply (f : X) (x : M) :
    locallyFiniteSum P hP f x = ∑ᶠ i, P i f x :=
  (rfl)

/-- At a point of a compact set `K`, a locally finite sum of operators with outputs supported in
the sets `Sᵢ` is the finite sum over the indices with `Sᵢ` meeting `K`. -/
theorem locallyFiniteSum_apply_eq_sum {S : ι → Set M} (hS : LocallyFinite S)
    (hsupp : ∀ i f, (P i f).tsupport ⊆ S i) {K : Set M} (hK : IsCompact K) (f : X) {x : M}
    (hx : x ∈ K) :
    locallyFiniteSum P hP f x =
      ∑ i ∈ (hS.finite_nonempty_inter_compact hK).toFinset, P i f x :=
  finsum_eq_sum_of_support_subset _ fun i hi ↦
    (hS.finite_nonempty_inter_compact hK).mem_toFinset.2
      ⟨x, hsupp i f ((P i f).mem_tsupport_of_ne_zero hi), hx⟩

end ContMDiffSection

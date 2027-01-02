/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Properly supported operators between vector bundles

Let `E` and `F` be smooth complex vector bundles over a manifold `M` modelled on `ℝⁿ`. An operator
`P` from the smooth sections of `E` to those of `F` is **properly supported**
(`TauCeti.IsSectionProperlySupported`) when for every compact set `K` there is a compact set `K'`
such that `P s` is supported in `K'` whenever `s` is supported in `K`, and `P s` vanishes on `K`
whenever `s` vanishes on a neighbourhood of `K'`. This is `TauCeti.IsProperlySupported` for
operators between bundles, and the first condition in the definition of the pseudodifferential
operators between bundles (`TauCeti.sectionClassicalPseudodifferentialOperators`).

A family `(Pᵢ)` of such operators is **uniformly properly supported**
(`TauCeti.IsSectionUniformlyProperlySupported`) when `K'` can be chosen independently of `i`. This
is the form needed for operators depending on a parameter, such as resolvent parametrices, whose
estimates have to be uniform in the parameter. An operator is properly supported exactly when the
corresponding constant family is uniformly properly supported
(`TauCeti.isSectionProperlySupported_iff_isSectionUniformlyProperlySupported_const`).

Both notions are stated more generally along a linear map `j` from a space of inputs to the smooth
sections (`TauCeti.IsSectionProperlySupportedAlong`,
`TauCeti.IsSectionUniformlyProperlySupportedAlong`), which also covers operators defined only on
compactly supported sections.

## Main definitions

* `TauCeti.IsSectionProperlySupported`: proper support of an operator between bundles.
* `TauCeti.IsSectionUniformlyProperlySupported`: uniform proper support of a family of operators
  between bundles.
* `TauCeti.IsSectionProperlySupportedAlong`, `TauCeti.IsSectionUniformlyProperlySupportedAlong`:
  the same conditions for operators whose inputs are only mapped linearly to smooth sections.

## Main results

* `TauCeti.IsSectionUniformlyProperlySupported.comp`, `TauCeti.IsSectionProperlySupported.comp`:
  compositions of (uniformly) properly supported operators are (uniformly) properly supported.
* `TauCeti.IsSectionUniformlyProperlySupported.exists_isCompact_forall_eqOn`,
  `TauCeti.IsSectionProperlySupported.exists_isCompact_forall_eqOn`: near a compact set, (uniformly)
  properly supported operators only see their input on a compact set.
* `TauCeti.IsSectionUniformlyProperlySupported.exists_hasCompactSupport_smul_comp_comp_smul_eq`,
  `TauCeti.IsSectionProperlySupported.exists_hasCompactSupport_smul_comp_comp_smul_eq`: for a
  compactly supported `f`, there is a compactly supported `θ` with `f P θ = f P`, the same for all
  members `P` of a uniformly properly supported family.
* `TauCeti.isSectionUniformlyProperlySupported_smul_comp_comp_smul`,
  `TauCeti.isSectionProperlySupported_smul_comp_comp_smul`: compressions `s ↦ f · P (g s)` by
  compactly supported functions are (uniformly) properly supported.
* `TauCeti.IsSectionUniformlyProperlySupported.of_local`,
  `TauCeti.IsSectionProperlySupported.of_local`: (families of) local operators are (uniformly)
  properly supported.
* `IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero`:
  the nonzero pieces `gᵢ Q gⱼ` of a properly supported operator along a locally finite family are
  locally finite.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (properly
  supported operators, and operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

namespace TauCeti

/-- Let `X` be a complex vector space of inputs with a linear map `j` to the smooth sections of `E`.
A family `(Aᵢ)` of operators from `X` to the smooth sections of `F` is **uniformly properly
supported along `j`** when for every compact set `K` there is a compact set `K'`, the same for all
`i`, such that `Aᵢ s` is supported in `K'` whenever `j s` is supported in `K`, and `Aᵢ s` vanishes
on `K` whenever `j s` vanishes on a neighbourhood of `K'`. For one operator this is
`TauCeti.IsSectionProperlySupportedAlong`
(`TauCeti.IsSectionProperlySupportedAlong.isSectionUniformlyProperlySupportedAlong_const`). -/
def IsSectionUniformlyProperlySupportedAlong {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {ι : Type*}
    (A : ι → X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
    (∀ i s, (j s).tsupport ⊆ K → (A i s).tsupport ⊆ K') ∧
      ∀ i s, (∀ᶠ y in 𝓝ˢ K', j s y = 0) → ∀ x ∈ K, A i s x = 0

/-- Let `X` be a complex vector space of inputs with a linear map `j` to the smooth sections of `E`.
An operator `A` from `X` to the smooth sections of `F` is **properly supported along `j`** when for
every compact set `K` there is a compact set `K'` such that `A s` is supported in `K'` whenever
`j s` is supported in `K`, and `A s` vanishes on `K` whenever `j s` vanishes on a neighbourhood of
`K'`. With `j` the identity this is `TauCeti.IsSectionProperlySupported`; with `j` the inclusion of
the compactly supported sections it is proper support of an operator defined only on those. -/
def IsSectionProperlySupportedAlong {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (A : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
    (∀ s, (j s).tsupport ⊆ K → (A s).tsupport ⊆ K') ∧
      ∀ s, (∀ᶠ y in 𝓝ˢ K', j s y = 0) → ∀ x ∈ K, A s x = 0

section Along

variable {X : Type*} [AddCommMonoid X] [Module ℂ X]
  {j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {A B : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {ι : Type*}
  {P Q : ι → X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem isSectionUniformlyProperlySupportedAlong_iff :
    IsSectionUniformlyProperlySupportedAlong j P ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M,
      IsCompact K' ∧ (∀ i s, (j s).tsupport ⊆ K → (P i s).tsupport ⊆ K') ∧
        ∀ i s, (∀ᶠ y in 𝓝ˢ K', j s y = 0) → ∀ x ∈ K, P i s x = 0 :=
  Iff.rfl

theorem isSectionProperlySupportedAlong_iff :
    IsSectionProperlySupportedAlong j A ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ s, (j s).tsupport ⊆ K → (A s).tsupport ⊆ K') ∧
        ∀ s, (∀ᶠ y in 𝓝ˢ K', j s y = 0) → ∀ x ∈ K, A s x = 0 :=
  Iff.rfl

/-- Every member of a family uniformly properly supported along `j` is properly supported along
`j`. -/
theorem IsSectionUniformlyProperlySupportedAlong.isSectionProperlySupportedAlong
    (hP : IsSectionUniformlyProperlySupportedAlong j P) (i : ι) :
    IsSectionProperlySupportedAlong j (P i) := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := hP K hK
  ⟨K', hK', h₁ i, h₂ i⟩

/-- A constant family is uniformly properly supported along `j` when its value is properly
supported along `j`. -/
theorem IsSectionProperlySupportedAlong.isSectionUniformlyProperlySupportedAlong_const
    (hA : IsSectionProperlySupportedAlong j A) :
    IsSectionUniformlyProperlySupportedAlong j fun _ : ι ↦ A := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := hA K hK
  ⟨K', hK', fun _ ↦ h₁, fun _ ↦ h₂⟩

theorem isSectionProperlySupportedAlong_zero :
    IsSectionProperlySupportedAlong j (0 : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  fun K hK ↦ ⟨K, hK, fun _ _ ↦ by simp [ContMDiffSection.tsupport_zero], fun _ _ _ _ ↦ by simp⟩

theorem IsSectionUniformlyProperlySupportedAlong.add
    (hP : IsSectionUniformlyProperlySupportedAlong j P)
    (hQ : IsSectionUniformlyProperlySupportedAlong j Q) :
    IsSectionUniformlyProperlySupportedAlong j (P + Q) := by
  intro K hK
  obtain ⟨K₁, hK₁, hP₁, hP₂⟩ := hP K hK
  obtain ⟨K₂, hK₂, hQ₁, hQ₂⟩ := hQ K hK
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun i s hs ↦ ?_, fun i s hs x hx ↦ ?_⟩
  · rw [Pi.add_apply, LinearMap.add_apply]
    exact (ContMDiffSection.tsupport_add_subset _ _).trans
      (union_subset_union (hP₁ i s hs) (hQ₁ i s hs))
  · rw [Pi.add_apply, LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply,
      hP₂ i s (hs.filter_mono (nhdsSet_mono subset_union_left)) x hx,
      hQ₂ i s (hs.filter_mono (nhdsSet_mono subset_union_right)) x hx, add_zero]

/-- Reindexing a family uniformly properly supported along `j` keeps it uniformly properly supported
along `j`. -/
theorem IsSectionUniformlyProperlySupportedAlong.comp_index {κ : Type*}
    (hP : IsSectionUniformlyProperlySupportedAlong j P) (g : κ → ι) :
    IsSectionUniformlyProperlySupportedAlong j fun k ↦ P (g k) := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := hP K hK
  ⟨K', hK', fun k ↦ h₁ (g k), fun k ↦ h₂ (g k)⟩

/-- Multiplying a family uniformly properly supported along `j` on the left by a complex-valued
smooth function `g` keeps it uniformly properly supported along `j`. -/
theorem IsSectionUniformlyProperlySupportedAlong.smul_left
    (hP : IsSectionUniformlyProperlySupportedAlong j P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsSectionUniformlyProperlySupportedAlong j fun i ↦ g • P i := by
  intro K hK
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP K hK
  refine ⟨K', hK', fun i s hs ↦ ?_, fun i s hs x hx ↦ ?_⟩
  · rw [LinearMap.smul_apply]
    exact (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra g (P i s)).trans
      (inter_subset_right.trans (hP₁ i s hs))
  · simp [hP₂ i s hs x hx]

theorem IsSectionUniformlyProperlySupportedAlong.smul
    (hP : IsSectionUniformlyProperlySupportedAlong j P) (c : ℂ) :
    IsSectionUniformlyProperlySupportedAlong j (c • P) := by
  have hc : c • P = fun i ↦
      (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • P i :=
    funext fun i ↦ LinearMap.ext fun s ↦
      (ContMDiffSection.const_smul_of_normedAlgebra c (P i s)).symm
  rw [hc]
  exact hP.smul_left _

theorem IsSectionUniformlyProperlySupportedAlong.sub
    (hP : IsSectionUniformlyProperlySupportedAlong j P)
    (hQ : IsSectionUniformlyProperlySupportedAlong j Q) :
    IsSectionUniformlyProperlySupportedAlong j (P - Q) := by
  simpa [sub_eq_add_neg] using hP.add (hQ.smul (-1))

theorem IsSectionProperlySupportedAlong.add (hA : IsSectionProperlySupportedAlong j A)
    (hB : IsSectionProperlySupportedAlong j B) : IsSectionProperlySupportedAlong j (A + B) :=
  (hA.isSectionUniformlyProperlySupportedAlong_const.add
    (hB.isSectionUniformlyProperlySupportedAlong_const (ι := Unit))).isSectionProperlySupportedAlong
      ()

/-- Multiplying an operator properly supported along `j` on the left by a complex-valued smooth
function `g` gives an operator properly supported along `j`. -/
theorem IsSectionProperlySupportedAlong.smul_left (hA : IsSectionProperlySupportedAlong j A)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsSectionProperlySupportedAlong j (g • A) :=
  ((hA.isSectionUniformlyProperlySupportedAlong_const (ι := Unit)).smul_left
    g).isSectionProperlySupportedAlong ()

theorem IsSectionProperlySupportedAlong.smul (hA : IsSectionProperlySupportedAlong j A) (c : ℂ) :
    IsSectionProperlySupportedAlong j (c • A) :=
  ((hA.isSectionUniformlyProperlySupportedAlong_const (ι := Unit)).smul
    c).isSectionProperlySupportedAlong ()

theorem IsSectionProperlySupportedAlong.sub (hA : IsSectionProperlySupportedAlong j A)
    (hB : IsSectionProperlySupportedAlong j B) : IsSectionProperlySupportedAlong j (A - B) :=
  (hA.isSectionUniformlyProperlySupportedAlong_const.sub
    (hB.isSectionUniformlyProperlySupportedAlong_const (ι := Unit))).isSectionProperlySupportedAlong
      ()

end Along

/-- A family `(Pᵢ)` of operators from the smooth sections of `E` to those of `F` is **uniformly
properly supported** when for every compact set `K` there is a compact set `K'`, the same for all
`i`, such that `Pᵢ s` is supported in `K'` whenever `s` is supported in `K`, and `Pᵢ s` vanishes on
`K` whenever `s` vanishes on a neighbourhood of `K'`. This is the form of proper support needed for
operators depending on a parameter, whose estimates have to be uniform in the parameter. For one
operator it is `TauCeti.IsSectionProperlySupported`
(`TauCeti.isSectionProperlySupported_iff_isSectionUniformlyProperlySupported_const`). This is
`TauCeti.IsUniformlyProperlySupported` for operators between bundles. -/
def IsSectionUniformlyProperlySupported {ι : Type*}
    (P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Prop :=
  IsSectionUniformlyProperlySupportedAlong LinearMap.id P

/-- An operator `P` from the smooth sections of `E` to those of `F` is **properly supported** when
for every compact set `K` there is a compact set `K'` such that `P s` is supported in `K'` whenever
`s` is supported in `K`, and `P s` vanishes on `K` whenever `s` vanishes on a neighbourhood of
`K'`. This is `TauCeti.IsProperlySupported` for operators between bundles. -/
def IsSectionProperlySupported
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Prop :=
  IsSectionProperlySupportedAlong LinearMap.id P

section Uniform

variable {ι : Type*}
  {P Q : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem isSectionUniformlyProperlySupported_iff :
    IsSectionUniformlyProperlySupported P ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M,
      IsCompact K' ∧ (∀ i, ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        s.tsupport ⊆ K → (P i s).tsupport ⊆ K') ∧
        ∀ i, ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, P i s x = 0 :=
  Iff.rfl

/-- Uniform proper support is uniform proper support along the identity, so the lemmas about
`TauCeti.IsSectionUniformlyProperlySupportedAlong` apply to uniformly properly supported
families. -/
theorem isSectionUniformlyProperlySupported_iff_along :
    IsSectionUniformlyProperlySupported P ↔
      IsSectionUniformlyProperlySupportedAlong LinearMap.id P :=
  Iff.rfl

/-- Every member of a uniformly properly supported family is properly supported. -/
theorem IsSectionUniformlyProperlySupported.isSectionProperlySupported
    (hP : IsSectionUniformlyProperlySupported P) (i : ι) : IsSectionProperlySupported (P i) :=
  IsSectionUniformlyProperlySupportedAlong.isSectionProperlySupportedAlong hP i

/-- Reindexing a uniformly properly supported family keeps it uniformly properly supported. -/
theorem IsSectionUniformlyProperlySupported.comp_index {κ : Type*}
    (hP : IsSectionUniformlyProperlySupported P) (g : κ → ι) :
    IsSectionUniformlyProperlySupported fun k ↦ P (g k) :=
  IsSectionUniformlyProperlySupportedAlong.comp_index hP g

/-- A constant family is uniformly properly supported when its value is properly supported. -/
theorem IsSectionProperlySupported.isSectionUniformlyProperlySupported_const
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionProperlySupported P) :
    IsSectionUniformlyProperlySupported fun _ : ι ↦ P :=
  IsSectionProperlySupportedAlong.isSectionUniformlyProperlySupportedAlong_const hP

/-- An operator between bundles is properly supported exactly when the family with this operator as
its only member is uniformly properly supported. -/
theorem isSectionProperlySupported_iff_isSectionUniformlyProperlySupported_const
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} :
    IsSectionProperlySupported P ↔ IsSectionUniformlyProperlySupported fun _ : Unit ↦ P :=
  ⟨IsSectionProperlySupported.isSectionUniformlyProperlySupported_const,
    fun h ↦ h.isSectionProperlySupported ()⟩

/-- On a compact manifold every family of operators between bundles is uniformly properly
supported, with `K' = M`: a section vanishing near all of `M` is zero. -/
theorem isSectionUniformlyProperlySupported_of_compactSpace [CompactSpace M]
    (P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    IsSectionUniformlyProperlySupported P := fun _ _ ↦
  ⟨univ, isCompact_univ, fun _ _ _ ↦ subset_univ _, fun i s hs x _ ↦ by
    have hs0 : s = 0 := ContMDiffSection.ext fun y ↦ hs.self_of_nhdsSet y (mem_univ y)
    simp [hs0]⟩

/-- **Compressions by compactly supported functions are uniformly properly supported.** For
complex-valued smooth functions `f` and `g` with compact supports, the family `s ↦ f · Pᵢ (g s)` is
uniformly properly supported, whatever the `Pᵢ` are, with `K' = supp f ∪ supp g`. -/
theorem isSectionUniformlyProperlySupported_smul_comp_comp_smul
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g)
    (P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    IsSectionUniformlyProperlySupported fun i ↦ f • (P i ∘ₗ (g • LinearMap.id)) :=
  isSectionUniformlyProperlySupported_iff.2 fun _ _ ↦ ⟨tsupport f ∪ tsupport g,
    hf.isCompact.union hg.isCompact, fun _ s _ ↦
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra f _).trans
      (inter_subset_left.trans subset_union_left), fun _ s hs x _ ↦ by
    -- `g s = 0`, since `s` vanishes near the support of `g`.
    have hgs : g • s = 0 := by
      ext y
      rw [ContMDiffSection.smul_apply_of_normedAlgebra]
      by_cases hy : y ∈ tsupport g
      · simp [hs.self_of_nhdsSet y (subset_union_right hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp [hgs]⟩

/-- A family of **local** operators between bundles, ones such that `Pᵢ s` vanishes at every point
near which `s` vanishes, is uniformly properly supported, with `K' = K`. -/
theorem IsSectionUniformlyProperlySupported.of_local [T2Space M]
    (hP : ∀ i s x, (∀ᶠ y in 𝓝 x, s y = 0) → P i s x = 0) :
    IsSectionUniformlyProperlySupported P := by
  refine fun K hK ↦ ⟨K, hK, fun i s hs ↦ ?_,
    fun i s hs x hx ↦ hP i s x (hs.filter_mono (nhds_le_nhdsSet hx))⟩
  refine (ContMDiffSection.tsupport_subset_iff hK.isClosed).2 fun x hxK ↦ hP i s x ?_
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
  exact s.eq_zero_of_notMem_tsupport fun h ↦ hy (hs h)

theorem IsSectionUniformlyProperlySupported.add (hP : IsSectionUniformlyProperlySupported P)
    (hQ : IsSectionUniformlyProperlySupported Q) :
    IsSectionUniformlyProperlySupported (P + Q) :=
  IsSectionUniformlyProperlySupportedAlong.add hP hQ

/-- Multiplying a uniformly properly supported family on the left by a complex-valued smooth
function `g` keeps it uniformly properly supported. -/
theorem IsSectionUniformlyProperlySupported.smul_left (hP : IsSectionUniformlyProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsSectionUniformlyProperlySupported fun i ↦ g • P i :=
  IsSectionUniformlyProperlySupportedAlong.smul_left hP g

theorem IsSectionUniformlyProperlySupported.smul (hP : IsSectionUniformlyProperlySupported P)
    (c : ℂ) : IsSectionUniformlyProperlySupported (c • P) :=
  IsSectionUniformlyProperlySupportedAlong.smul hP c

theorem IsSectionUniformlyProperlySupported.sub (hP : IsSectionUniformlyProperlySupported P)
    (hQ : IsSectionUniformlyProperlySupported Q) :
    IsSectionUniformlyProperlySupported (P - Q) :=
  IsSectionUniformlyProperlySupportedAlong.sub hP hQ

/-- **A uniformly properly supported family only sees its input on a compact set.** For a uniformly
properly supported family `(Pᵢ)` and a compact set `K`, there is a compact set `K'` such that, for
every `i`, `Pᵢ u` and `Pᵢ v` agree on `K` whenever the sections `u` and `v` agree on `K'`. -/
theorem IsSectionUniformlyProperlySupported.exists_isCompact_forall_eqOn
    (hP : IsSectionUniformlyProperlySupported P) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ i, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ x ∈ K', u x = v x) → ∀ x ∈ K, P i u x = P i v x := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨K₁, hK₁, -, hP₂⟩ := hP K hK
  -- `u - v` vanishes on the interior of `K'`, a neighbourhood of `K₁`.
  obtain ⟨K', hK', hK₁K'⟩ := exists_compact_superset hK₁
  refine ⟨K', hK', fun i u v huv x hx ↦ ?_⟩
  have h := hP₂ i (u - v) (Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK₁K')
    fun y hy ↦ by simp [huv y (interior_subset hy)]) x hx
  simpa [sub_eq_zero] using h

/-- **Composition.** If `(Rᵢ)` is a uniformly properly supported family of operators between
bundles and `(Aᵢ)` a family uniformly properly supported along `j`, the compositions `Rᵢ ∘ Aᵢ` are
uniformly properly supported along `j`. -/
theorem IsSectionUniformlyProperlySupported.comp_along {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    {X : Type*} [AddCommMonoid X] [Module ℂ X] {j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {A : ι → X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hR : IsSectionUniformlyProperlySupported R)
    (hA : IsSectionUniformlyProperlySupportedAlong j A) :
    IsSectionUniformlyProperlySupportedAlong j fun i ↦ R i ∘ₗ A i := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  intro K hK
  obtain ⟨K₁, hK₁, hA₁, -⟩ := hA K hK
  obtain ⟨K₂, hK₂, hR₁, -⟩ := hR K₁ hK₁
  obtain ⟨K₃, hK₃, -, hR₂⟩ := hR K hK
  -- `Aᵢ s` has to vanish on a neighbourhood `L` of `K₃`.
  obtain ⟨L, hL, hK₃L⟩ := exists_compact_superset hK₃
  obtain ⟨K₄, hK₄, -, hA₂⟩ := hA L hL
  refine ⟨K₂ ∪ K₄, hK₂.union hK₄, fun i s hs ↦ (hR₁ i _ (hA₁ i s hs)).trans subset_union_left,
    fun i s hs ↦ hR₂ i (A i s) ?_⟩
  have hAs := hA₂ i s (hs.filter_mono (nhdsSet_mono subset_union_right))
  exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK₃L) fun y hy ↦
    hAs y (interior_subset hy)

/-- **Composition.** The compositions `Rᵢ ∘ Pᵢ` of two uniformly properly supported families of
operators between bundles are uniformly properly supported. -/
theorem IsSectionUniformlyProperlySupported.comp {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : IsSectionUniformlyProperlySupported R) (hP : IsSectionUniformlyProperlySupported P) :
    IsSectionUniformlyProperlySupported fun i ↦ R i ∘ₗ P i :=
  hR.comp_along hP

end Uniform

variable {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem isSectionProperlySupported_iff :
    IsSectionProperlySupported P ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, s.tsupport ⊆ K → (P s).tsupport ⊆ K') ∧
        ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, P s x = 0 :=
  Iff.rfl

/-- Proper support is proper support along the identity, so the lemmas about
`TauCeti.IsSectionProperlySupportedAlong` apply to properly supported operators. -/
theorem isSectionProperlySupported_iff_along :
    IsSectionProperlySupported P ↔ IsSectionProperlySupportedAlong LinearMap.id P :=
  Iff.rfl

theorem isSectionProperlySupported_zero :
    IsSectionProperlySupported (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  isSectionProperlySupportedAlong_zero

theorem isSectionProperlySupported_id :
    IsSectionProperlySupported (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :=
  fun K hK ↦ ⟨K, hK, fun _ hs ↦ hs, fun _ hs x hx ↦ hs.self_of_nhdsSet x hx⟩

theorem IsSectionProperlySupported.add (hP : IsSectionProperlySupported P)
    (hQ : IsSectionProperlySupported Q) : IsSectionProperlySupported (P + Q) :=
  IsSectionProperlySupportedAlong.add hP hQ

/-- Multiplying a properly supported operator between bundles on the left by a complex-valued
smooth function `g` gives a properly supported operator. -/
theorem IsSectionProperlySupported.smul_left (hP : IsSectionProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : IsSectionProperlySupported (g • P) :=
  IsSectionProperlySupportedAlong.smul_left hP g

/-- Multiplying a uniformly properly supported family on the right by a complex-valued smooth
function `g` keeps it uniformly properly supported. -/
theorem IsSectionUniformlyProperlySupported.comp_smul {ι : Type*}
    {P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionUniformlyProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsSectionUniformlyProperlySupported fun i ↦ P i ∘ₗ (g • LinearMap.id) :=
  hP.comp (isSectionProperlySupported_id.smul_left g).isSectionUniformlyProperlySupported_const

theorem IsSectionProperlySupported.smul (hP : IsSectionProperlySupported P) (c : ℂ) :
    IsSectionProperlySupported (c • P) :=
  IsSectionProperlySupportedAlong.smul hP c

theorem IsSectionProperlySupported.sub (hP : IsSectionProperlySupported P)
    (hQ : IsSectionProperlySupported Q) : IsSectionProperlySupported (P - Q) :=
  IsSectionProperlySupportedAlong.sub hP hQ

/-- **Compressions by compactly supported functions are properly supported.** For complex-valued
smooth functions `f` and `g` with compact supports, the operator `s ↦ f · P (g s)` is properly
supported, whatever `P` is, with `K' = supp f ∪ supp g`. This is
`TauCeti.isProperlySupported_mulLeft_comp_comp_mulLeft` for operators between bundles. -/
theorem isSectionProperlySupported_smul_comp_comp_smul
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    IsSectionProperlySupported (f • (P ∘ₗ (g • LinearMap.id))) :=
  (isSectionUniformlyProperlySupported_smul_comp_comp_smul hf hg fun _ : Unit ↦
    P).isSectionProperlySupported ()

/-- **A properly supported operator between bundles only sees its input on a compact set.** For a
properly supported operator `P` and a compact set `K`, there is a compact set `K'` such that `P u`
and `P v` agree on `K` whenever the sections `u` and `v` agree on `K'`. This is
`TauCeti.IsProperlySupported.exists_isCompact_forall_eqOn` for operators between bundles. -/
theorem IsSectionProperlySupported.exists_isCompact_forall_eqOn
    (hP : IsSectionProperlySupported P) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ x ∈ K', u x = v x) → ∀ x ∈ K, P u x = P v x :=
  let ⟨K', hK', h⟩ :=
    (hP.isSectionUniformlyProperlySupported_const (ι := Unit)).exists_isCompact_forall_eqOn hK
  ⟨K', hK', h ()⟩

/-- **Composition.** A properly supported operator between bundles composed with an operator
properly supported along `j` is properly supported along `j`. -/
theorem IsSectionProperlySupported.comp_along {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
    [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    {X : Type*} [AddCommMonoid X] [Module ℂ X] {j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {A : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hR : IsSectionProperlySupported R) (hA : IsSectionProperlySupportedAlong j A) :
    IsSectionProperlySupportedAlong j (R ∘ₗ A) :=
  (hR.isSectionUniformlyProperlySupported_const.comp_along
    (hA.isSectionUniformlyProperlySupportedAlong_const (ι := Unit))).isSectionProperlySupportedAlong
      ()

/-- **Composition.** The composition of two properly supported operators between bundles is
properly supported. -/
theorem IsSectionProperlySupported.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
    [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : IsSectionProperlySupported R) (hP : IsSectionProperlySupported P) :
    IsSectionProperlySupported (R ∘ₗ P) :=
  hR.comp_along hP

/-- A **local** operator between bundles, one such that `P s` vanishes at every point near which
`s` vanishes, is properly supported, with `K' = K`. -/
theorem IsSectionProperlySupported.of_local [T2Space M]
    (hP : ∀ s x, (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0) : IsSectionProperlySupported P :=
  (IsSectionUniformlyProperlySupported.of_local (P := fun _ : Unit ↦ P) fun _ ↦
    hP).isSectionProperlySupported ()

/-- An operator between bundles which is linear over the complex-valued smooth functions, that is,
a smooth bundle map, is properly supported. -/
theorem IsSectionProperlySupported.of_map_smul [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hP : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, P (f • s) = f • P s) :
    IsSectionProperlySupported P :=
  of_local fun _ _ hs ↦ apply_eq_zero_of_map_smul hP hs

/-- On a compact manifold every operator between bundles is properly supported, with `K' = M`: a
section vanishing near all of `M` is zero. -/
theorem IsSectionProperlySupported.of_compactSpace [CompactSpace M]
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    IsSectionProperlySupported P :=
  (isSectionUniformlyProperlySupported_of_compactSpace fun _ : Unit ↦ P).isSectionProperlySupported
    ()

/-! #### Pieces of a properly supported operator along a locally finite family -/

/-- The piece `s ↦ f Q (g s)` of an operator `Q` between bundles, evaluated at a point. -/
theorem smul_comp_comp_smul_apply (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    (f • (Q ∘ₗ (g • LinearMap.id))) s x = f x • Q (g • s) x := by
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]

/-- **A uniformly properly supported family localized on the left sees a compactly supported part of
its input.** If `(Pᵢ)` is uniformly properly supported and `f` is a compactly supported smooth
function, there is a compactly supported smooth function `θ` with `f Pᵢ θ = f Pᵢ` for every `i`: on
the support of `f`, the outputs of the `Pᵢ` only depend on the inputs on a compact set, and `θ`
equals `1` near it. This is
`TauCeti.IsUniformlyProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq` for
operators between bundles. -/
theorem IsSectionUniformlyProperlySupported.exists_hasCompactSupport_smul_comp_comp_smul_eq
    {ι : Type*} [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionUniformlyProperlySupported P)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f) :
    ∃ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport θ ∧
      ∀ i, f • (P i ∘ₗ (θ • LinearMap.id)) = f • P i := by
  obtain ⟨K', hK', hPK'⟩ := hP.exists_isCompact_forall_eqOn hf.isCompact
  obtain ⟨θ, hθ, hθ1⟩ := hK'.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  refine ⟨θ, hθ, fun i ↦ LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_⟩
  rw [smul_comp_comp_smul_apply, LinearMap.smul_apply, ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ tsupport f
  · rw [hPK' i (θ • s) s (fun y hy ↦ by simp [hθ1.self_of_nhdsSet y hy]) x hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **A properly supported operator between bundles localized on the left sees a compactly
supported part of its input.** If `P` is properly supported and `f` is a compactly supported
smooth function, there is a compactly supported smooth function `θ` with `f P θ = f P`. This is
`TauCeti.IsProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq` for operators
between bundles. -/
theorem IsSectionProperlySupported.exists_hasCompactSupport_smul_comp_comp_smul_eq [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : IsSectionProperlySupported P)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f) :
    ∃ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport θ ∧
      f • (P ∘ₗ (θ • LinearMap.id)) = f • P :=
  let ⟨θ, hθ, h⟩ := (hP.isSectionUniformlyProperlySupported_const
    (ι := Unit)).exists_hasCompactSupport_smul_comp_comp_smul_eq hf
  ⟨θ, hθ, h ()⟩

variable {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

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
  rw [smul_comp_comp_smul_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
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
  obtain ⟨L, hL, hloc⟩ := hQ.exists_isCompact_forall_eqOn hgi.isCompact
  refine (hg.finite_nonempty_inter_compact hL).subset fun j hj ↦ ?_
  by_contra hjL
  refine hj (LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_)
  rw [smul_comp_comp_smul_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ tsupport (g i)
  · -- `gⱼ s` vanishes on `L`, which misses `supp gⱼ`.
    rw [hloc (g j • s) 0 (fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hjL ⟨y, h, hy⟩]) x hx,
      map_zero, ContMDiffSection.coe_zero, Pi.zero_apply, smul_zero]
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
      {x | x ∈ B p.1 ∪ B p.2 ∧ g p.1 • (Q ∘ₗ (g p.2 • LinearMap.id)) ≠ 0} :=
  hB.setOf_mem_union_and
    (fun i ↦ hQ.finite_setOf_smul_comp_comp_smul_ne_zero_left (hB.subset hgB) (hgc i))
    fun j ↦ hQ.finite_setOf_smul_comp_comp_smul_ne_zero_right (hB.subset hgB) (hgc j)

end TauCeti

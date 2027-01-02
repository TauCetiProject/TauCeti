/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator
import TauCeti.Geometry.Manifold.VectorBundle.Section.Semilinear
import TauCeti.Analysis.Pseudodifferential.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Square

/-!
# Pseudodifferential operators between bundles under diffeomorphisms

Let `Φ : M → N` be a diffeomorphism of manifolds modelled on `ℝⁿ`, let `E`, `F` be smooth
complex vector bundles of finite rank over `M` and `E'`, `F'` smooth complex vector bundles over
`N`. A smooth bundle map `F → F'` covering `Φ`, with fibre maps `β_x : F_x → F'_{Φ x}`, acts on
sections by `(B h)(y) = β_{Φ⁻¹ y} (h (Φ⁻¹ y))`, and a smooth bundle map `E' → E` covering `Φ⁻¹`,
with fibre maps `α_x : E'_{Φ x} → E_x`, acts by `(A s)(x) = α_x (s (Φ x))`. Such maps are
semilinear over the composition with `Φ`:

`B (f h) = (f ∘ Φ⁻¹) B h` and `A (g s) = (g ∘ Φ) A s`

for complex-valued smooth functions `f` on `M` and `g` on `N`; the pullback of sections along `Φ`
satisfies the second law (`ContMDiffSection.pullback_smul_function_of_normedAlgebra`). This file
shows that these laws alone carry the classical pseudodifferential operators of order `m` from
`Γ(E) → Γ(F)` to `Γ(E') → Γ(F')`: if `P` is one, so is `B ∘ P ∘ A`
(`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul`). When `A` and
`B` are invertible, `B ∘ P ∘ A` is a classical pseudodifferential operator of order `m` exactly
when `P` is (`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_iff`). For `Φ` the
identity these are compositions with operators of order `0`
(`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators`). This is the bundle form of
the invariance of the scalar operators under the pushforward `P ↦ (u ↦ P (u ∘ Φ) ∘ Φ⁻¹)`
(`TauCeti.pushforwardOperator_mem_classicalPseudodifferentialOperators`), on which it rests.

So a finite group `G` acting on `M` by diffeomorphisms, and on `E` and `F` by smooth bundle maps
covering this action, acts on the classical pseudodifferential operators of every order, by
`g • P = g ∘ P ∘ g⁻¹`; averaging over this action is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Averaging`.

## The argument

The semilinearity laws make `A` and `B` local: if `s` vanishes on an open set `U ⊆ N`, then `A s`
vanishes on `Φ⁻¹(U)` (`TauCeti.apply_eq_zero_of_isOpen_of_map_smul`), and `A` moves supports by
`Φ⁻¹` (`TauCeti.tsupport_subset_preimage_of_map_smul`). So `B ∘ P ∘ A` is properly supported
when `P` is (`TauCeti.IsSectionProperlySupported.comp_comp_of_map_smul`), uniformly for a family of
operators `P`.

A matrix entry `f ↦ χ ℓ(t' (B (P (A (f ψ t⁻¹ v)))))` of `B ∘ P ∘ A` is
`f ↦ χ ℓ(t' (B (P ((f ∘ Φ) s))))` for the section `s = A (ψ t⁻¹ v)` of `E`. On the functions `f`
supported in a compact set `K ⊆ N`, the sections `P ((f ∘ Φ) s)` are supported in a compact set
`K' ⊆ M`, over which they expand in cut-off frames `gᵢ tᵢ⁻¹ bⱼ` of `F` with `∑ᵢ gᵢ² = 1`. By the
semilinearity of `B` and of the cut-off frame coefficient, the entry agrees there with the
pushforward along `Φ` of the operator
(`TauCeti.exists_forall_sectionEntry_comp_comp_eq_pushforwardOperator`)

`u ↦ ∑ᵢⱼ (χ ℓ(t' (B (gᵢ tᵢ⁻¹ bⱼ))) ∘ Φ) · gᵢ bⱼ*(tᵢ (P (u s)))`

on `M`. Each summand reads `P` along the section `s` through a cut-off frame coefficient, so it is
a classical pseudodifferential operator of order `m`
(`TauCeti.cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`),
and so is its pushforward (`TauCeti.pushforwardOperator_mem_classicalPseudodifferentialOperators`).

The frames and the functions `gᵢ` and `χ ℓ(t' (B (gᵢ tᵢ⁻¹ bⱼ))) ∘ Φ` only depend on `P` through
`K'`, so they are the same for all members of a uniformly properly supported family.

## Main results

* `TauCeti.IsSectionProperlySupported.comp_comp_of_map_smul`,
  `TauCeti.IsSectionUniformlyProperlySupported.comp_comp_of_map_smul`: maps of sections semilinear
  over a diffeomorphism preserve proper support, and uniform proper support of families.
* `TauCeti.exists_forall_sectionEntry_comp_comp_eq_pushforwardOperator`: the matrix entries of
  `B ∘ P ∘ A` are pushforwards of combinations of readings of `P`.
* `TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul`: they preserve
  the classical pseudodifferential operators of order `m`.
* `TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_iff`: for invertible maps,
  `B ∘ P ∘ A` has order `m` exactly when `P` has.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and the discussion after Definition 18.1.20 (invariance under diffeomorphisms and
  bundle maps).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} {N : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : N → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ y, AddCommGroup (E' y)]
  [∀ y, Module ℝ (E' y)] [∀ y, Module ℂ (E' y)] [∀ y, TopologicalSpace (E' y)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : N → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℝ (F' y)] [∀ y, Module ℂ (F' y)] [∀ y, TopologicalSpace (F' y)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}

/-! ### Proper support -/

/-- **Uniform proper support under diffeomorphisms.** Let `Φ : M → N` be a diffeomorphism, `A` a
map from the sections of `E'` over `N` to those of `E` over `M` with `A (g s) = (g ∘ Φ) A s`, and
`B` a map from the sections of `F` over `M` to those of `F'` over `N` with
`B (f h) = (f ∘ Φ⁻¹) B h`. If the operators `Pᵢ : Γ(E) → Γ(F)` are uniformly properly supported,
then so are the operators `B ∘ Pᵢ ∘ A`. -/
theorem IsSectionUniformlyProperlySupported.comp_comp_of_map_smul {ι : Type*} [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    {P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionUniformlyProperlySupported P)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    IsSectionUniformlyProperlySupported fun i ↦ B ∘ₗ P i ∘ₗ A := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) N
  refine isSectionUniformlyProperlySupported_iff.2 fun K hK ↦ ?_
  obtain ⟨K₁, hK₁, hP₁, -⟩ := isSectionUniformlyProperlySupported_iff.1 hP (Φ ⁻¹' K)
    (Φ.toHomeomorph.isCompact_preimage.2 hK)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨K₂, hK₂, -, hP₂⟩ := isSectionUniformlyProperlySupported_iff.1 hP (Φ ⁻¹' L)
    (Φ.toHomeomorph.isCompact_preimage.2 hL)
  -- The compact sets for the `Pᵢ` are carried to `N` by `Φ`.
  refine ⟨Φ '' (K₁ ∪ K₂), (hK₁.union hK₂).image Φ.continuous, fun i s hs ↦ ?_,
    fun i s hs y hy ↦ ?_⟩
  · have hAs : (A s).tsupport ⊆ Φ ⁻¹' K :=
      (tsupport_subset_preimage_of_map_smul hA s).trans (preimage_mono hs)
    refine (tsupport_subset_preimage_of_map_smul hB _).trans fun y hy ↦ ?_
    exact ⟨Φ.symm y, Or.inl (hP₁ i _ hAs hy), Φ.apply_symm_apply y⟩
  · -- `s` vanishes on an open set `U ⊇ Φ(K₂)`, so `A s` vanishes on the open set `Φ⁻¹(U) ⊇ K₂`
    -- and `Pᵢ (A s)` vanishes on `Φ⁻¹(L)`, a neighbourhood of `Φ⁻¹(y)`.
    obtain ⟨U, hU, hKU, hsU⟩ := eventually_nhdsSet_iff_exists.1 hs
    have hAs : ∀ᶠ x in 𝓝ˢ K₂, A s x = 0 := eventually_nhdsSet_iff_exists.2
      ⟨Φ ⁻¹' U, hU.preimage Φ.continuous,
        fun x hx ↦ hKU ⟨x, Or.inr hx, rfl⟩,
        fun x hx ↦ apply_eq_zero_of_isOpen_of_map_smul hA hU hsU hx⟩
    have hPAs := hP₂ i (A s) hAs
    refine apply_eq_zero_of_isOpen_of_map_smul hB
      (isOpen_interior.preimage Φ.continuous) (fun x hx ↦ hPAs x (interior_subset (s := L) hx)) ?_
    simpa using hKL hy

/-- **Proper support under diffeomorphisms.** Let `Φ : M → N` be a diffeomorphism, `A` a map from
the sections of `E'` over `N` to those of `E` over `M` with `A (g s) = (g ∘ Φ) A s`, and `B` a map
from the sections of `F` over `M` to those of `F'` over `N` with `B (f h) = (f ∘ Φ⁻¹) B h`. If
`P : Γ(E) → Γ(F)` is properly supported, then so is `B ∘ P ∘ A`. -/
theorem IsSectionProperlySupported.comp_comp_of_map_smul [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (hP : IsSectionProperlySupported P)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    IsSectionProperlySupported (B ∘ₗ P ∘ₗ A) :=
  (hP.isSectionUniformlyProperlySupported_const.comp_comp_of_map_smul Φ hA
    hB).isSectionProperlySupported ()

/-! ### Classical pseudodifferential operators -/

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}

omit [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **Matrix entries under diffeomorphisms.** Let `F` have finite-dimensional fibres, let
`Φ : M → N` be a diffeomorphism, and let `A` and `B` be maps of sections semilinear over the
compositions with `Φ` and `Φ⁻¹`. For a set `K ⊆ N` and a compact set `K' ⊆ M`, there are finitely
many cut-off frame coefficients `gᵢ bⱼ*(tᵢ ·)` of `F` and smooth functions `hᵢⱼ` on `M` such that,
for every operator `P : Γ(E) → Γ(F)` sending the sections supported in `Φ⁻¹(K)` to sections
supported in `K'`, the matrix entry of `B ∘ P ∘ A` along `ψ t⁻¹ v` agrees on the functions
supported in `K` with the pushforward along `Φ` of the operator
`u ↦ ∑ᵢⱼ hᵢⱼ · gᵢ bⱼ*(tᵢ (P (u · A (ψ t⁻¹ v))))` on the functions on `M`. -/
theorem exists_forall_sectionEntry_comp_comp_eq_pushforwardOperator [FiniteDimensional ℂ W]
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h)
    (t : Trivialization V' (π V' E')) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V')
    (t' : Trivialization W' (π W' F')) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W' →L[ℂ] ℂ)
    (K : Set N) {K' : Set M} (hK' : IsCompact K') :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hg : ∀ i, tsupport (g i) ⊆ (trivializationAt W F (c i)).baseSet)
      (h : ι → Fin (Module.finrank ℂ W) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        (∀ s, s.tsupport ⊆ Φ ⁻¹' K → (P s).tsupport ⊆ K') →
        ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯, tsupport f ⊆ K →
          sectionEntry t ψ hψ v t' χ hχ ℓ (B ∘ₗ P ∘ₗ A) f =
            Φ.pushforwardOperator (∑ i, ∑ j, LinearMap.mulLeft ℂ (h i j) ∘ₗ
              (trivializationAt W F (c i)).cutoffFrameCoeff (g i) (hg i)
                ((Module.finBasis ℂ W).coord j).toContinuousLinearMap ∘ₗ
              P ∘ₗ (LinearMap.toSpanSingleton _ _
                (A (t.cutoffFrameSection ψ hψ v))).restrictScalars ℂ) f := by
  set s := A (t.cutoffFrameSection ψ hψ v)
  set C := t'.cutoffFrameCoeff χ hχ ℓ
  -- Sections supported in `K'` expand in cut-off frames `gᵢ tᵢ⁻¹ bⱼ` of `F` with `∑ᵢ gᵢ² = 1`.
  obtain ⟨ι, _, c, g, hg, hg1⟩ :=
    hK'.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) W F
  set b := Module.finBasis ℂ W
  have hg' (i : ι) : tsupport (g i) ⊆ (trivializationAt W F (c i)).baseSet := (hg i).2
  refine ⟨ι, inferInstance, c, g, hg', fun i j ↦ Φ.compRightComplexAlgEquiv
    (C (B ((trivializationAt W F (c i)).cutoffFrameSection (g i) (hg' i) (b j)))),
    fun P hPK' f hf ↦ ?_⟩
  -- On `f` supported in `K`, the entry is `C (B (P ((f ∘ Φ) s)))`, and `P ((f ∘ Φ) s)` expands in
  -- the cut-off frames.
  have hfs : (Φ.compRightComplexAlgEquiv f • s).tsupport ⊆ Φ ⁻¹' K := by
    refine (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ s).trans
      (inter_subset_left.trans ?_)
    rw [Φ.coe_compRightComplexAlgEquiv_apply f, ← Φ.coe_toHomeomorph, tsupport_comp_eq_preimage]
    exact preimage_mono hf
  have hPs (x : M) (hx : P (Φ.compRightComplexAlgEquiv f • s) x ≠ 0) : ∑ i, g i x ^ 2 = 1 :=
    hg1 x (hPK' _ hfs (by rw [ContMDiffSection.tsupport_def]; exact subset_closure hx))
  have hexp :=
    (P (Φ.compRightComplexAlgEquiv f • s)).eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection
      _ g hg' hPs b
  have hentry : sectionEntry t ψ hψ v t' χ hχ ℓ (B ∘ₗ P ∘ₗ A) f =
      C (B (P (Φ.compRightComplexAlgEquiv f • s))) := by
    rw [sectionEntry_apply_eq_cutoffFrameCoeff, LinearMap.comp_apply, LinearMap.comp_apply, hA]
  rw [hentry, hexp]
  ext y
  simp only [map_sum, hB, C, Bundle.Trivialization.cutoffFrameCoeff_smul_of_normedAlgebra,
    Diffeomorph.pushforwardOperator_apply_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    Diffeomorph.compRightComplexAlgEquiv_apply, Φ.apply_symm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Diffeomorphism invariance of the pseudodifferential operators between bundles.** Let
`Φ : M → N` be a diffeomorphism, `A` a map from the sections of `E'` over `N` to those of `E` over
`M` with `A (g s) = (g ∘ Φ) A s`, and `B` a map from the sections of `F` over `M` to those of `F'`
over `N` with `B (f h) = (f ∘ Φ⁻¹) B h`, for all complex-valued smooth functions `f` on `M` and
`g` on `N`; for instance, the actions on sections of smooth bundle maps `E' → E` and `F → F'`
covering `Φ⁻¹` and `Φ`. If `E` and `F` have finite-dimensional fibres and `P : Γ(E) → Γ(F)` is a
classical pseudodifferential operator of order `m`, then so is `B ∘ P ∘ A : Γ(E') → Γ(F')`. -/
theorem comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    B ∘ₗ P ∘ₗ A ∈ sectionClassicalPseudodifferentialOperators m := by
  have hPs := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
  have hBPA := hPs.comp_comp_of_map_smul Φ hA hB
  refine mem_sectionClassicalPseudodifferentialOperators_iff.2 ⟨hBPA, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    mem_classicalPseudodifferentialOperators_iff_forall_isCompact.2
      ⟨hBPA.sectionEntry t ψ hψ v t' χ hχ ℓ, fun K hK ↦ ?_⟩⟩
  -- On the functions supported in `K`, the entry is the pushforward of a sum of readings of `P`.
  obtain ⟨K', hK', hPK', -⟩ := isSectionProperlySupported_iff.1 hPs (Φ ⁻¹' K)
    (Φ.toHomeomorph.isCompact_preimage.2 hK)
  obtain ⟨ι, _, c, g, hg, h, hentry⟩ :=
    exists_forall_sectionEntry_comp_comp_eq_pushforwardOperator Φ hA hB t ψ hψ v t' χ hχ ℓ K hK'
  exact ⟨_, pushforwardOperator_mem_classicalPseudodifferentialOperators Φ
    (sum_mem fun i _ ↦ sum_mem fun j _ ↦ mulLeft_comp_mem_classicalPseudodifferentialOperators
      (cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators _ _ _ _
        hP _) _), hentry P hPK'⟩

/-- **Invariance under bundle isomorphisms covering a diffeomorphism.** Let `Φ : M → N` be a
diffeomorphism, `A : Γ(E') ≃ Γ(E)` with `A (g s) = (g ∘ Φ) A s` and `B : Γ(F) ≃ Γ(F')` with
`B (f h) = (f ∘ Φ⁻¹) B h`, for instance the actions on sections of smooth bundle isomorphisms
covering `Φ⁻¹` and `Φ`. If all four bundles have finite-dimensional fibres, `B ∘ P ∘ A` is a
classical pseudodifferential operator of order `m` exactly when `P` is. -/
theorem comp_comp_mem_sectionClassicalPseudodifferentialOperators_iff [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    B.toLinearMap ∘ₗ P ∘ₗ A.toLinearMap ∈ sectionClassicalPseudodifferentialOperators m ↔
      P ∈ sectionClassicalPseudodifferentialOperators m := by
  refine ⟨fun h ↦ ?_, fun hP ↦
    comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul Φ hP hA hB⟩
  -- The inverses are semilinear over `Φ⁻¹`, and they undo `A` and `B`.
  have hP := comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul Φ.symm h
    (A := A.symm.toLinearMap) (B := B.symm.toLinearMap)
    (A.symm_map_smul_compRightComplexAlgEquiv hA)
    (B.symm_map_smul_compRightComplexAlgEquiv (Ψ := Φ.symm) hB)
  convert hP using 1
  ext s x
  simp

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Restrict.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Density.OpenSubset
import TauCeti.Geometry.Manifold.Density.OpenSubset
import TauCeti.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.ExtendByZero
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Density transposes of restricted differential operators

Let `V` and `W` be smooth real vector bundles over a finite-dimensional Hausdorff manifold `M`, and
let `U ⊆ M` be open. A linear operator `Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` between the
dual-density bundles is a density transpose of `P : Γ(V) → Γ(W)` when

`∫ σ(P s) = ∫ (Q σ)(s)`

for all smooth sections `s` of `V` and `σ` of `Hom(W, |Λ|)` one of which has compact support
(`LinearMap.IsDensityTranspose`). On `U`, the dual-density bundle of `V|_U` is `Hom(V|_U, |Λ|_U)`,
built from the density line of `U` itself; it is identified with the restriction of
`Hom(V, |Λ|)` to `U`, on smooth sections by `TauCeti.DensityBundle.openHomSectionEquiv`. So a
differential operator `Q` between the dual-density bundles of `M` restricts to an operator between
those of `U`: restrict `Q` to `U` (`TopologicalSpace.Opens.restrictSectionDifferentialOperators`)
and read it through these identifications.

This file proves that density transposition commutes with restriction to open subsets: if the
differential operator `Q` is a density transpose of the differential operator `P`, then the
restriction of `Q` is a density transpose of `P|_U`
(`LinearMap.IsDensityTranspose.restrictSectionDifferentialOperators`). Density transposes are
unique on σ-compact manifolds, so the density transpose of `P|_U` is the restriction of that of
`P` (`LinearMap.IsDensityTranspose.densityTranspose_restrictSectionDifferentialOperators`), and
without boundary, where every differential operator has a density transpose, `(P|_U)ᵗ = (Pᵗ)|_U`
(`LinearMap.densityTranspose_restrictSectionDifferentialOperators`). Thus the density transpose of
a global operator, through which it acts on distributional sections, can be computed on chart
domains and in local frames.

## Proof

Suppose that `s` has compact support in `U`. Its extension by zero `S` is a compactly supported
smooth section of `V`, and some compactly supported smooth section `T` of `Hom(W, |Λ|)`, with
support in `U`, agrees with `σ` near the support of `s`. Differential operators are local, so the
densities `σ(P|_U s)` and `(Q|_U σ)(s)` on `U` are the restrictions of the densities `T(P S)` and
`(Q T)(S)` on `M`, which vanish off `U`. A density on `M` supported in `U` has the same integral
over `U` as over `M` (`TauCeti.RoughDensity.integralDensity_restrict`), so the identity on `U`
follows from the identity `∫ T(P S) = ∫ (Q T)(S)` on `M`. When `σ` has compact support, the roles
are exchanged: extend `σ` by zero and choose `S` agreeing with `s` near the support of `σ`.

## Main results

* `LinearMap.IsDensityTranspose.restrictSectionDifferentialOperators`: the restriction of a
  density transpose is a density transpose of the restriction.
* `LinearMap.IsDensityTranspose.densityTranspose_restrictSectionDifferentialOperators`: on a
  σ-compact manifold, the density transpose of the restriction is the restriction of a density
  transpose.
* `LinearMap.densityTranspose_restrictSectionDifferentialOperators`: without boundary,
  `(P|_U)ᵗ = (Pᵗ)|_U`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities, and the transpose of a differential operator on a
  manifold).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §19 (locality of linear differential operators).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open TauCeti.DensityBundle (openHomBundle pullbackAmbientHomBundle openHomSectionEquiv
  openHomSectionEquiv_apply openHomSectionEquiv_symm_apply tsupport_openHomSectionEquiv)
open scoped ContDiff Manifold Topology

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]
  {U : Opens M} {m k : ℕ}

omit [T2Space M] [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I] in
/-- The density obtained by pairing a section of `Hom(W, |Λ|)` with a section of `W` vanishes
wherever the first factor does. -/
private theorem tsupport_apply_subset_left
    (τ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯) (t : ∀ x, W x) :
    _root_.tsupport (α := Density E (Module.finrank ℝ E)) (fun x ↦ τ x (t x)) ⊆ τ.tsupport := by
  rw [τ.tsupport_def]
  refine closure_mono fun x hx ↦ ?_
  rw [mem_ofPred_eq]
  rintro hτ
  exact Function.mem_support.1 hx (by rw [hτ]; exact zero_apply _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- The density obtained by pairing a section of `Hom(V, |Λ|)` with a section of `V` vanishes
wherever the second factor does. This is `ContMDiffSection.tsupport_clm_apply_subset` for the
fibrewise varying density lines. -/
private theorem tsupport_apply_subset_right (τ : ∀ x, V x →L[ℝ] DensityBundle I M x)
    (t : Cₛ^∞⟮I; F, V⟯) :
    _root_.tsupport (α := Density E (Module.finrank ℝ E)) (fun x ↦ τ x (t x)) ⊆ t.tsupport := by
  rw [t.tsupport_def]
  refine closure_mono fun x hx ↦ ?_
  rw [mem_ofPred_eq]
  rintro ht
  exact Function.mem_support.1 hx (by rw [ht]; exact map_zero _)

variable {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}
  {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
    Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ k}

/-- The integration by parts identity for the restrictions to `U`, when `s` has compact
support. -/
private theorem integralDensity_restrict_eq_of_isCompact_left
    (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsDensityTranspose Q)
    {s : Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯}
    (σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, openHomBundle (I := I) (V := W) (U := U)⟯)
    (hs : IsCompact s.tsupport) :
    integralDensity (fun x ↦ σ x ((U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯) s x)) =
      integralDensity (fun x ↦ (openHomSectionEquiv.symm
        ((U.restrictSectionDifferentialOperators k Q :
          Cₛ^∞⟮I; F' →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := W) (U := U)⟯ →ₗ[ℝ]
            Cₛ^∞⟮I; F →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := V) (U := U)⟯)
          (openHomSectionEquiv σ))) x (s x)) := by
  set P₀ := (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯)
  set Q₀ := (Q : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯)
  -- `S` is the extension of `s` by zero, and `T` a global section agreeing with `σ` near the
  -- support of `s` and supported in `U`.
  set S : Cₛ^∞⟮I; F, V⟯ :=
    ContMDiffSection.extendByZero ⟨s, ContMDiffSection.mem_compactlySupported.2 hs⟩
  obtain ⟨T, -, hTU, hTσ⟩ :=
    ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset_of_opens
      (openHomSectionEquiv σ) hs
  have hS (x : U) : S x = s x := ContMDiffSection.extendByZero_apply_of_mem _ x
  have hSU : S.tsupport ⊆ U := by
    rw [ContMDiffSection.tsupport_extendByZero]
    exact Subtype.coe_image_subset _ _
  have hSc : IsCompact S.tsupport := ContMDiffSection.mem_compactlySupported.1
    (ContMDiffSection.extendByZero_mem_compactlySupported _)
  -- `P|_U s = P S` on `U`, and `Q|_U σ = Q T` near the support of `s`, since `P` and `Q` are local.
  have hP (x : U) := Opens.restrictSectionDifferentialOperators_apply_of_eventuallyEq P
    (x := x) (.of_forall hS)
  have hT (x : U) (hx : x ∈ s.tsupport) := eventually_nhdsSet_iff_forall.1 hTσ x hx
  -- Both integrands are restrictions of densities on `M` supported in `U`.
  refine (RoughDensity.integralDensity_eq_of_forall_eq (μ := fun x ↦ T x (P₀ S x))
    ((tsupport_apply_subset_left T _).trans hTU) fun x ↦ ?_).trans <|
    (h.integralDensity_eq S T (.inl hSc)).trans
      (RoughDensity.integralDensity_eq_of_forall_eq (μ := fun x ↦ Q₀ T x (S x))
        ((tsupport_apply_subset_right _ S).trans hSU) fun x ↦ ?_).symm
  · by_cases hx : x ∈ s.tsupport
    · rw [hP x, (hT x hx).self_of_nhds, openHomSectionEquiv_apply]
      -- Both sides evaluate `σ x` on `(P S) x`, in the fibres of `W|_U` and `W` over `x`.
      rfl
    · -- `P|_U s` vanishes off the support of `s`, since `P|_U` is local.
      rw [← hP x, ContMDiffSection.eq_zero_of_notMem_tsupport _ fun h ↦ hx <|
        tsupport_differentialOperators_section_apply_subset
          (U.restrictSectionDifferentialOperators m P).property s h]
      -- The zero of the fibre of `W|_U` over `x` is the zero of the fibre of `W`.
      exact (map_zero _).trans (map_zero _).symm
  · rw [openHomSectionEquiv_symm_apply]
    by_cases hx : x ∈ s.tsupport
    · rw [Opens.restrictSectionDifferentialOperators_apply_of_eventuallyEq Q (hT x hx), hS x]
      -- Both sides evaluate `(Q T) x` on `s x`, in the fibres of `V|_U` and `V` over `x`.
      rfl
    · rw [hS x, s.eq_zero_of_notMem_tsupport hx]
      -- The zero of the fibre of `V|_U` over `x` is the zero of the fibre of `V`.
      exact (map_zero _).trans (map_zero _).symm

/-- The integration by parts identity for the restrictions to `U`, when `σ` has compact
support. -/
private theorem integralDensity_restrict_eq_of_isCompact_right
    (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsDensityTranspose Q)
    (s : Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯)
    {σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, openHomBundle (I := I) (V := W) (U := U)⟯}
    (hσ : IsCompact σ.tsupport) :
    integralDensity (fun x ↦ σ x ((U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯) s x)) =
      integralDensity (fun x ↦ (openHomSectionEquiv.symm
        ((U.restrictSectionDifferentialOperators k Q :
          Cₛ^∞⟮I; F' →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := W) (U := U)⟯ →ₗ[ℝ]
            Cₛ^∞⟮I; F →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := V) (U := U)⟯)
          (openHomSectionEquiv σ))) x (s x)) := by
  set P₀ := (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯)
  set Q₀ := (Q : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯)
  -- `T` is the extension of `σ` by zero, and `S` a global section agreeing with `s` near the
  -- support of `σ` and supported in `U`.
  have hσ' : IsCompact (openHomSectionEquiv σ).tsupport := by
    rwa [tsupport_openHomSectionEquiv]
  set T : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ :=
    ContMDiffSection.extendByZero
      ⟨openHomSectionEquiv σ, ContMDiffSection.mem_compactlySupported.2 hσ'⟩
  obtain ⟨S, -, -, hSs⟩ :=
    ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset_of_opens s hσ
  have hT (x : U) : T x = openHomSectionEquiv σ x := ContMDiffSection.extendByZero_apply_of_mem _ x
  have hTsupp : T.tsupport = (↑) '' σ.tsupport := by
    rw [ContMDiffSection.tsupport_extendByZero, tsupport_openHomSectionEquiv]
  have hTU : T.tsupport ⊆ U := hTsupp.trans_subset (Subtype.coe_image_subset _ _)
  have hTc : IsCompact T.tsupport := ContMDiffSection.mem_compactlySupported.1
    (ContMDiffSection.extendByZero_mem_compactlySupported _)
  -- `Q|_U σ = Q T` on `U`, and `P|_U s = P S` near the support of `σ`, since `P` and `Q` are local.
  have hQ (x : U) := Opens.restrictSectionDifferentialOperators_apply_of_eventuallyEq Q
    (x := x) (.of_forall hT)
  have hS (x : U) (hx : x ∈ σ.tsupport) := eventually_nhdsSet_iff_forall.1 hSs x hx
  have hQT (x : U) (hx : x ∉ σ.tsupport) : Q₀ T x = 0 :=
    ContMDiffSection.eq_zero_of_notMem_tsupport _ fun h ↦ hx <| by
      obtain ⟨y, hy, hyx⟩ :=
        hTsupp ▸ tsupport_differentialOperators_section_apply_subset Q.property T h
      rwa [← Subtype.val_injective hyx]
  -- Both integrands are restrictions of densities on `M` supported in `U`.
  refine (RoughDensity.integralDensity_eq_of_forall_eq (μ := fun x ↦ T x (P₀ S x))
    ((tsupport_apply_subset_left T _).trans hTU) fun x ↦ ?_).trans <|
    (h.integralDensity_eq S T (.inr hTc)).trans
      (RoughDensity.integralDensity_eq_of_forall_eq (μ := fun x ↦ Q₀ T x (S x))
        ((tsupport_apply_subset_left (Q₀ T) _).trans
          ((tsupport_differentialOperators_section_apply_subset Q.property T).trans hTU))
        fun x ↦ ?_).symm
  · rw [hT x, openHomSectionEquiv_apply]
    by_cases hx : x ∈ σ.tsupport
    · rw [Opens.restrictSectionDifferentialOperators_apply_of_eventuallyEq P (hS x hx)]
      -- Both sides evaluate `σ x` on `(P S) x`, in the fibres of `W|_U` and `W` over `x`.
      rfl
    · rw [σ.eq_zero_of_notMem_tsupport hx]
      -- Both sides evaluate the zero functional.
      rfl
  · rw [openHomSectionEquiv_symm_apply, hQ x]
    by_cases hx : x ∈ σ.tsupport
    · rw [(hS x hx).self_of_nhds]
      -- Both sides evaluate `(Q T) x` on `s x`, in the fibres of `V|_U` and `V` over `x`.
      rfl
    · rw [hQT x hx]
      -- Both sides evaluate the zero functional.
      rfl

/-- **Density transposes commute with restriction to open subsets.** If the differential operator
`Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` is a density transpose of the differential operator
`P : Γ(V) → Γ(W)`, then on an open subset `U` the restriction `Q|_U`, read on the dual-density
bundles `Hom(W|_U, |Λ|_U)` and `Hom(V|_U, |Λ|_U)` of `U`, is a density transpose of `P|_U`. -/
theorem IsDensityTranspose.restrictSectionDifferentialOperators
    (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsDensityTranspose Q) (U : Opens M) :
    (U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯).IsDensityTranspose
      ((openHomSectionEquiv (I := I) (V := V) (U := U)).symm.toLinearMap ∘ₗ
        (U.restrictSectionDifferentialOperators k Q :
          Cₛ^∞⟮I; F' →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := W) (U := U)⟯ →ₗ[ℝ]
            Cₛ^∞⟮I; F →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := V) (U := U)⟯) ∘ₗ
        (openHomSectionEquiv (I := I) (V := W) (U := U)).toLinearMap) := by
  rw [isDensityTranspose_iff]
  rintro s σ (hs | hσ)
  · exact integralDensity_restrict_eq_of_isCompact_left h σ hs
  · exact integralDensity_restrict_eq_of_isCompact_right h s hσ

/-- **The density transpose of a restriction.** On a σ-compact manifold, if the differential
operator `Q` is a density transpose of the differential operator `P`, then the density transpose
of the restriction `P|_U` to an open subset `U` is the restriction `Q|_U`, read on the
dual-density bundles of `U`. -/
theorem IsDensityTranspose.densityTranspose_restrictSectionDifferentialOperators
    [SigmaCompactSpace M] (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsDensityTranspose Q)
    (U : Opens M) :
    (U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯).densityTranspose =
      (openHomSectionEquiv (I := I) (V := V) (U := U)).symm.toLinearMap ∘ₗ
        (U.restrictSectionDifferentialOperators k Q :
          Cₛ^∞⟮I; F' →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := W) (U := U)⟯ →ₗ[ℝ]
            Cₛ^∞⟮I; F →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := V) (U := U)⟯) ∘ₗ
        (openHomSectionEquiv (I := I) (V := W) (U := U)).toLinearMap := by
  have := Manifold.sigmaCompactSpace_opens I U
  exact (h.restrictSectionDifferentialOperators U).densityTranspose_eq

/-- **Density transposition agrees with restriction.** On a σ-compact boundaryless manifold, the
density transpose of the restriction `P|_U` of a differential operator to an open subset `U` is the
restriction of the density transpose of `P`, read on the dual-density bundles of `U`:
`(P|_U)ᵗ = (Pᵗ)|_U`. -/
theorem densityTranspose_restrictSectionDifferentialOperators [I.Boundaryless]
    [SigmaCompactSpace M] (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (U : Opens M) :
    (U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯).densityTranspose =
      (openHomSectionEquiv (I := I) (V := V) (U := U)).symm.toLinearMap ∘ₗ
        (U.restrictSectionDifferentialOperators m
            ⟨_, densityTranspose_mem_differentialOperators P.property⟩ :
          Cₛ^∞⟮I; F' →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := W) (U := U)⟯ →ₗ[ℝ]
            Cₛ^∞⟮I; F →L[ℝ] ℝ, pullbackAmbientHomBundle (I := I) (V := V) (U := U)⟯) ∘ₗ
        (openHomSectionEquiv (I := I) (V := W) (U := U)).toLinearMap :=
  IsDensityTranspose.densityTranspose_restrictSectionDifferentialOperators
    (Q := ⟨_, densityTranspose_mem_differentialOperators P.property⟩)
    (isDensityTranspose_densityTranspose_of_mem_differentialOperators P.property) U

end LinearMap

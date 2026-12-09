/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Derivative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

/-!
# Maps read in an oriented chart act on local orientations by the sign of their Jacobian

Let `φ` be a chart of a `T₁` space `N` with values in a real normed space `F` of dimension `n + 1`,
and let `u` be a local orientation of `N` at `z` which `φ`, followed by the translation taking
`φ z` to the origin, carries to the local orientation of `F` at the origin selected by an
orientation `ω` of `F`. A continuous map `σ : U → F` on an open neighbourhood `U` of `z` inside the
source of `φ`, vanishing at `z` and nowhere else in `U`, whose reading in `φ` is differentiable at
`φ z` with derivative `A` of nonzero determinant, carries `u` to `sign (det A)` times the local
orientation selected by `ω`
(`TauCeti.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`). This is the Euclidean
computation `TauCeti.localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt` transported
along the chart.

## Main results

* `OpenPartialHomeomorph.preimage_sub_zero_subset`: the translated chart `x ↦ φ x - φ z` on the
  source of `φ` vanishes only at `z`, so it is a map of pairs into `(F, F ∖ {0})`.
* `TauCeti.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`: a map into `F` with an
  isolated zero acts on local homology at a regular zero by the sign of its Jacobian in an oriented
  chart.

## References

* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (local intersection numbers at transverse intersection points).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology

universe w

namespace OpenPartialHomeomorph

variable {N F : Type w} [TopologicalSpace N] [NormedAddCommGroup F]

/-- The chart `φ` on its source, translated so that `φ z` goes to the origin, vanishes only at
`z`. -/
theorem preimage_sub_zero_subset (φ : OpenPartialHomeomorph N F) {z : N} (hz : z ∈ φ.source) :
    (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
      C(φ.source, F)) ⁻¹' {0} ⊆ {⟨z, hz⟩} := fun x hx ↦
  Subtype.ext (φ.injOn x.property hz (sub_eq_zero.1 hx))

end OpenPartialHomeomorph

namespace TauCeti

variable {N F : Type w} [TopologicalSpace N] [T1Space N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ}

omit [T1Space N] in
/-- A map `σ : U → F` read in a chart `φ` as `H`, with `H` differentiable at `φ z` with derivative
`A` of nonzero determinant, acts on local homology at `z` as `sign (det A)` times the chart `φ`,
translated so that `φ z` goes to the origin and restricted to `U`. -/
private theorem localHomologyMap_eq_sign_det_smul_localHomologyMap_comp_inclusion
    (hF : finrank ℝ F = n + 1) (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U)
    (hz : z ∈ U) (hUφ : U ⊆ φ.source) (σ : C(U, F)) (hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩})
    (hσ0 : σ ⟨z, hz⟩ = 0) {H : F → F} (hH : ∀ x : U, H (φ x) = σ x) {A : F →L[ℝ] F}
    (hA : HasFDerivAt H A (φ z)) (hdet : A.det ≠ 0)
    (hUz : ContinuousMap.inclusion hUφ ⁻¹' {⟨z, hUφ hz⟩} ⊆ {⟨z, hz⟩}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) σ hσz (n + 1) =
      (SignType.sign A.det : ℤ) • localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        ((⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)).comp (ContinuousMap.inclusion hUφ))
        ((preimage_mono (φ.preimage_sub_zero_subset (hUφ hz))).trans hUz) (n + 1) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  -- The image `V = φ U` of the neighbourhood, on which `σ` reads as `H`, which is continuous there
  -- because `H ∘ φ` is `σ` on `U`.
  set V := φ '' U
  have hVo : IsOpen V := φ.isOpen_image_of_subset_source hU hUφ
  have hzV : φ z ∈ V := mem_image_of_mem φ hz
  have hHV : ContinuousOn H V := by
    rw [φ.continuousOn_iff_continuousOn_comp_right
      (image_subset_iff.2 fun x hx ↦ φ.map_source (hUφ hx)), inter_comm,
      φ.injOn.preimage_image_inter hUφ]
    exact continuousOn_iff_continuous_domRestrict.2 (σ.continuous.congr fun x ↦ (hH x).symm)
  have hf0 : H (φ z) = 0 := (hH ⟨z, hz⟩).trans hσ0
  have hfx : ∀ y ∈ V, H y = 0 → y = φ z := by
    rintro _ ⟨x, hx, rfl⟩ h0
    have hxz : (⟨x, hx⟩ : U) ∈ ({⟨z, hz⟩} : Set U) :=
      hσz (mem_singleton_iff.2 ((hH ⟨x, hx⟩).symm.trans h0))
    rw [show x = z from congrArg Subtype.val hxz]
  let g : C(V, F) := ⟨V.domRestrict H, hHV.domRestrict⟩
  let φU : C(U, V) := ⟨fun x ↦ ⟨φ x, mem_image_of_mem φ x.property⟩,
    ((φ.continuousOn.mono hUφ).domRestrict).subtype_mk _⟩
  have hφU : φU ⁻¹' {⟨φ z, hzV⟩} ⊆ {⟨z, hz⟩} := fun x hx ↦
    Subtype.ext (φ.injOn (hUφ x.property) (hUφ hz) (congrArg Subtype.val hx :))
  have hg : g ⁻¹' {0} ⊆ {⟨φ z, hzV⟩} := fun y hy ↦ Subtype.ext (hfx y y.property hy)
  -- The action of `H` on local homology at `φ z`, with target the value `c = H (φ z)`. That value
  -- enters the morphism types and the proofs of the preimage conditions, so neither `rw` nor
  -- `simp` can replace it by `0` after the fact; it is generalized and substituted instead.
  have key : ∀ {c : F} (hc : H (φ z) = c),
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) g (S := {⟨φ z, hzV⟩}) (T := {c})
          (fun y hy ↦ Subtype.ext (hfx y y.property ((hy : H y = c).trans (hc.symm.trans hf0))))
          (n + 1) =
        (SignType.sign A.det : ℤ) • localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
          (⟨fun y : V ↦ c + (y - φ z), by fun_prop⟩ : C(V, F)) (S := {⟨φ z, hzV⟩}) (T := {c})
          (by
            rintro y hy
            exact Subtype.ext (sub_eq_zero.1 (add_eq_left.1 hy))) (n + 1) := by
    rintro _ rfl
    exact localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt _ (hVo.mem_nhds hzV) hHV hA
      hdet (fun y hy h ↦ hfx y hy (h.trans hf0)) (n + 1)
  -- The map `σ` is `g ∘ φU`, which acts as `key` composed with `φU`, since `φU` followed by the
  -- translation by `-φ z` is the translated chart on `U`.
  obtain rfl : σ = g.comp φU := ContinuousMap.ext fun x ↦ (hH x).symm
  have hτ : (⟨fun y : V ↦ (0 : F) + (y - φ z), by fun_prop⟩ : C(V, F)).comp φU =
      (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(φ.source, F)).comp (ContinuousMap.inclusion hUφ) :=
    ContinuousMap.ext fun _ ↦ zero_add _
  rw [← localHomologyMap_comp _ φU g hφU hg, key hf0, Preadditive.comp_zsmul]
  -- The composite produced by `key` does not match `localHomologyMap_comp` syntactically.
  erw [localHomologyMap_comp]
  -- `hτ` also rewrites the map inside the dependent preimage condition, which `rw` cannot.
  simp only [hτ]

/-- **A map read in an oriented chart acts on local homology by the sign of its Jacobian.** Let
`φ` be a chart of `N` with values in `F` which, followed by the translation taking `φ z` to the
origin, carries a local orientation `u` of `N` at `z` to the local orientation of `F` selected by
an orientation `ω`, and let `σ : U → F` be a continuous map on an open neighbourhood `U` of `z`
inside the source of `φ`, vanishing at `z` and nowhere else in `U`. If `σ` read in `φ`, a map
`H : F → F` with `H (φ x) = σ x` for `x ∈ U`, is differentiable at `φ z` with derivative `A` of
nonzero determinant, then `σ : (U, U ∖ {z}) ⟶ (F, F ∖ {0})` carries `u`, read in `U` through
excision, to `sign (det A)` times the local orientation of `F` at the origin selected by `ω`. -/
theorem localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul (hF : finrank ℝ F = n + 1)
    (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUφ : U ⊆ φ.source) (u : LocalOrientation N z (n + 1)) {ω : Orientation ℝ F (Fin (n + 1))}
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (φ.preimage_sub_zero_subset (hUφ hz)) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hUφ hz⟩
          (n + 1)).symm u).val =
      (ω.localOrientation hF).val)
    (σ : C(U, F)) (hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩}) (hσ0 : σ ⟨z, hz⟩ = 0) {H : F → F}
    (hH : ∀ x : U, H (φ x) = σ x) {A : F →L[ℝ] F} (hA : HasFDerivAt H A (φ z))
    (hdet : A.det ≠ 0) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) σ hσz (n + 1)
        ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm u).val =
      (SignType.sign A.det : ℤ) • (ω.localOrientation hF).val := by
  have hUz : ContinuousMap.inclusion hUφ ⁻¹' {⟨z, hUφ hz⟩} ⊆ {⟨z, hz⟩} := fun x hx ↦
    Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hx) :)
  -- On local homology `σ` is `sign (det A)` times the translated chart restricted to `U`. The
  -- inclusion of `U` into the source of `φ` carries the local orientation of `U` at `z` to that of
  -- the source, which the translated chart carries to the one selected by `ω`.
  rw [localHomologyMap_eq_sign_det_smul_localHomologyMap_comp_inclusion hF φ hU hz hUφ σ hσz hσ0
      hH hA hdet hUz, ← localHomologyMap_comp _ _ _ hUz (φ.preimage_sub_zero_subset (hUφ hz))]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply,
    φ.open_source.localHomologyMap_inclusion_localOrientationEquiv_symm hU hUφ hz u hUz, hφ]

end TauCeti

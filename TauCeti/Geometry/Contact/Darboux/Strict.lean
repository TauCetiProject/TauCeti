/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Contact.Contactization
import TauCeti.Geometry.Contact.Family
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Contact.Slice
import TauCeti.Geometry.Contact.Standard.Contactization
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Liouville.Standard
import TauCeti.Geometry.Symplectic.Manifold.Darboux

/-!
# The strict contact Darboux theorem

Let `M` be a smooth manifold with finite-dimensional real model space `E`, and let `α` be a
one-form, smooth on an open set `U`, which is a contact form at an interior point `x₀ ∈ U`
(`TauCeti.IsContactFormAt`). Whereas the contact Darboux theorem of
`TauCeti/Geometry/Contact/Darboux/Basic.lean` pulls the standard contact form
`α_std = dz - Σᵢ pᵢ dqᵢ` (`TauCeti.innerProductContactForm`) back to a positive multiple `g α`,
**the strict contact Darboux theorem**
(`TauCeti.IsContactFormAt.exists_strictDarbouxChart_of_isInteriorPoint`) eliminates the conformal
factor `g`: there are `n` with `dim E = 2 n + 1` and a smooth partial diffeomorphism `chart` from
`M` to `ℝⁿ × ℝⁿ × ℝ` with `x₀ ∈ chart.source ⊆ U` and `chart x₀ = 0` such that for every
`x ∈ chart.source` and `v : T_x M`,

`α_std (chart x) (d chart_x v) = α x v`.

The proof follows the geometric Reeb-slice construction rather than the contact Moser deformation
of `TauCeti/Geometry/Contact/Darboux/Basic.lean`:

1. Read `α` in the preferred extended chart at `x₀`, where openness of the pointwise contact
   condition (`TauCeti.SmoothForm.isOpen_setOf_isContactFormAt`) gives an open neighbourhood `W₀`
   on which the coordinate one-form `α₀` is a smooth contact form.
2. Choose the affine slice through `y₀` along the contact hyperplane `K = ker α₀(y₀)`, which has
   codimension one and is transverse to the Reeb vector field `R_{α₀}(y₀)`. The local Reeb flow map
   out of this slice is a local diffeomorphism at `(0, 0)`
   (`TauCeti.SmoothForm.IsContactForm.isLocalDiffeomorphAt_flowOf_reebVectorField_comp`) and pulls
   `α₀` back to the contactization form `dt + β` (`(-β).contactization`), where `β` is the
   restriction of `α₀` to the slice (`TauCeti.mpullback_flowOf_comp_apply_eq_contactization`).
3. Because `dβ` is closed and nondegenerate at the origin of the slice, the symplectic Darboux
   theorem (`TauCeti.SmoothTwoForm.exists_standardDarbouxChart_of_nondegenerate_of_isInteriorPoint`)
   provides slice coordinates `ψ` into `ℝⁿ × ℝⁿ` pulling the standard symplectic form
   `Σᵢ dqᵢ ∧ dpᵢ` back to `dβ`.
4. On the open submanifold `ψ.target` of `ℝⁿ × ℝⁿ`, the pushed-forward one-form `β_t = (ψ⁻¹)^* β`
   and the standard Liouville form `⟪p, dq⟫` (`TauCeti.innerProductLiouvilleForm`) have opposite
   exterior derivatives, so `β_t + ⟪p, dq⟫` is closed. The Poincaré lemma
   (`TauCeti.exists_contMDiff_isPrimitiveOn`) supplies a smooth primitive on an open neighbourhood
   `B ⊆ ψ.target` of `0` vanishing at `0`. Absorbing this primitive into the Reeb-time coordinate
   via `TauCeti.contactizationShift` (`TauCeti.mpullback_contactizationShift_contactization`) and
   reassociating `(ℝⁿ × ℝⁿ) × ℝ ≃ ℝⁿ × ℝⁿ × ℝ`
   (`TauCeti.mpullback_prodAssocSymmSelf_symm_innerProductContactForm`) pulls `dz - Σᵢ pᵢ dqᵢ` back
   to `dt + β`, completing the chart.

## Main results

* `TauCeti.IsContactFormAt.exists_partialDiffeomorph_mpullback_innerProductContactForm_eq`,
  `IsContactFormAt.exists_partialDiffeomorph_mpullback_innerProductContactForm_eq_of_finrank_eq`:
  strict Darboux partial diffeomorphisms on finite-dimensional real normed spaces.
* `TauCeti.IsContactFormAt.exists_strictDarbouxChart_of_isInteriorPoint`,
  `TauCeti.IsContactFormAt.exists_strictDarbouxChart_of_finrank_eq_of_isInteriorPoint`: strict
  Darboux charts for a locally defined one-form which is contact at an interior point.
* `TauCeti.IsContactFormAt.exists_strictDarbouxChart`,
  `TauCeti.IsContactFormAt.exists_strictDarbouxChart_of_finrank_eq`: the same on boundaryless
  manifolds.
* `TauCeti.SmoothForm.IsContactForm.exists_strictDarbouxChart_of_isInteriorPoint`,
  `TauCeti.SmoothForm.IsContactForm.exists_strictDarbouxChart_of_finrank_eq_of_isInteriorPoint`,
  `TauCeti.SmoothForm.IsContactForm.exists_strictDarbouxChart`,
  `TauCeti.SmoothForm.IsContactForm.exists_strictDarbouxChart_of_finrank_eq`: global counterparts
  for smooth contact forms.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Theorem 2.5.1.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Theorem 3.5.14.
-/

public section

noncomputable section

open Set Filter Bundle Module TopologicalSpace
open scoped ContDiff Manifold Topology InnerProductSpace

namespace TauCeti

/-! ### Strict Contact Darboux on finite-dimensional normed spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Shrink an open set `W` around `y₀` to an open subset `W₀ : Opens E` on which a smooth flat
one-form `η` restricts to a smooth contact form `α₀`. -/
private theorem exists_opens_isContactForm {η : E → E [⋀^Fin 1]→L[ℝ] ℝ} {W : Set E} {y₀ : E}
    (hc : IsContactFormAt (I := 𝓘(ℝ, E)) η y₀) (hW : IsOpen W) (hy₀W : y₀ ∈ W)
    (hη : ContDiffOn ℝ ∞ η W) :
    ∃ (W₀ : Opens E) (p₀ : W₀) (α₀ : SmoothForm 𝓘(ℝ, E) W₀ ℝ 1),
      (p₀ : E) = y₀ ∧ (W₀ : Set E) ⊆ W ∧ α₀.IsContactForm ∧
      ∀ (p : W₀) (v : TangentSpace 𝓘(ℝ, E) p),
        α₀.val p ![v] =
          η p.val ![NormedSpace.fromTangentSpace p.val
            (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p v)] := by
  let ηR : RoughForm 𝓘(ℝ, E) E ℝ 1 := η
  let U : Opens E := ⟨W, hW⟩
  have hη_md (x : U) : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (ηR y)) (x : E) :=
    contMDiffAt_form_modelSpace_iff (φ := ηR).2 (hη.contDiffAt (hW.mem_nhds x.property))
  have hsmooth_U :
      IsSmoothForm 𝓘(ℝ, E) ∞ (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) ηR) :=
    (isSmoothForm_def (I := 𝓘(ℝ, E)) ∞ _).2 fun x ↦
      (hη_md x).mpullback_form (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (n := ∞) (x := x)) (by simp)
  let α_U : SmoothForm 𝓘(ℝ, E) U ℝ 1 := ⟨_, hsmooth_U.mem_smoothBundleForms⟩
  let S : Set U := {p : U | IsContactFormAt α_U.val p}
  have hS : IsOpen S := SmoothForm.isOpen_setOf_isContactFormAt α_U
  let W₀ : Opens E := ⟨Subtype.val '' S, hW.isOpenEmbedding_subtypeVal.isOpenMap S hS⟩
  have hW₀U : W₀ ≤ U := by rintro _ ⟨p, -, rfl⟩; exact p.property
  have hy₀_mem : (⟨y₀, hy₀W⟩ : U) ∈ S :=
    (isContactFormAt_mpullback_iff
      ((contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt.of_le (by simp))
      ((hη_md ⟨y₀, hy₀W⟩).of_le (by simp)) (bijective_mfderiv_subtype_val ⟨y₀, hy₀W⟩)).2 hc
  let p₀ : W₀ := ⟨y₀, ⟨y₀, hy₀W⟩, hy₀_mem, rfl⟩
  let α₀ : SmoothForm 𝓘(ℝ, E) W₀ ℝ 1 :=
    SmoothForm.mpullback (Opens.inclusion hW₀U) (contMDiff_inclusion hW₀U) α_U
  have hα₀ : α₀.IsContactForm :=
    SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun x ↦ by
      obtain ⟨p, hpS, hpx⟩ := x.property
      have hinc_eq : Opens.inclusion hW₀U x = p := Subtype.ext hpx.symm
      rw [SmoothForm.coe_mpullback, isContactFormAt_mpullback_iff
        (contMDiff_inclusion (n := 2) hW₀U).contMDiffAt
        (α_U.contMDiff.of_le (by simp) _) (bijective_mfderiv_inclusion hW₀U x), hinc_eq]
      exact hpS
  refine ⟨W₀, p₀, α₀, rfl, hW₀U, hα₀, fun p v ↦ ?_⟩
  simp only [α₀, α_U, SmoothForm.coe_mpullback, mpullback_inclusion_mpullback_subtype_val,
    mpullback_apply_one, Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply]
  -- `ηR` is `let`-bound to `η`, so both sides coincide.
  rfl

/-- Construct standard Euclidean symplectic Darboux coordinates `ψ : S_K → ℝⁿ × ℝⁿ` around a point
`s₀` of an open subset `S_K : Opens K` where `dβ` is nondegenerate. -/
private theorem exists_symplecticSliceDarboux_opens {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [FiniteDimensional ℝ K] {S_K : Opens K} {s₀ : S_K}
    {β : SmoothForm 𝓘(ℝ, K) S_K ℝ 1}
    (hnd₀ : ((mextDerivₗ 𝓘(ℝ, K) 1 β).bilinFormAt s₀).Nondegenerate) :
    ∃ (n : ℕ) (ψ : PartialDiffeomorph 𝓘(ℝ, K)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) S_K
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      finrank ℝ K = 2 * n ∧ s₀ ∈ ψ.source ∧ ψ s₀ = 0 ∧
      ∀ z ∈ ψ.target,
        ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z,
          (mextDerivₗ 𝓘(ℝ, K) 1 β).eval₂ (ψ.symm z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, K) ψ.symm z u)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, K) ψ.symm z w) =
            stdSymplecticForm (NormedSpace.fromTangentSpace z u)
              (NormedSpace.fromTangentSpace z w) := by
  obtain ⟨n, ψ, hs₀, h0, hchart⟩ :=
    SmoothTwoForm.exists_standardDarbouxChart_of_nondegenerate_of_isInteriorPoint
      (SmoothForm.isClosed_mextDerivₗ β) hnd₀ BoundarylessManifold.isInteriorPoint
  have hdim : finrank ℝ K = 2 * n := by
    have hL := (ψ.isLocalDiffeomorphAt _ _ _ hs₀).finrank_eq (by simp)
    rw [finrank_prod, finrank_euclideanSpace_fin] at hL
    omega
  refine ⟨n, ψ, hdim, hs₀, h0, fun z hz u w ↦ ?_⟩
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  have hinv_d (a : TangentSpace J z) :
      mvfderiv 𝓘(ℝ, K) ψ (ψ.symm z) (mfderiv J 𝓘(ℝ, K) ψ.symm z a) =
        NormedSpace.fromTangentSpace z a := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hz,
      NormedSpace.fromTangentSpace_apply]
  have key := hchart (ψ.symm z) (ψ.map_target hz) (mfderiv J 𝓘(ℝ, K) ψ.symm z u)
    (mfderiv J 𝓘(ℝ, K) ψ.symm z w)
  rwa [hinv_d u, hinv_d w] at key

/-- Given slice Darboux coordinates `ψ : S_K → ℝⁿ × ℝⁿ` around `s₀` whose inverse `ψ.symm` pulls
`dβ` back to `stdSymplecticForm`, there exists a smooth partial diffeomorphism
`Ω : S_K × ℝ → ℝⁿ × ℝⁿ × ℝ` sending `(s₀, 0)` to `0` that pulls `innerProductContactForm` back to
`(-β).contactization` on `Ω.source`. -/
private theorem exists_contactizationToInnerProductChart {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] {S_K : Opens K} {s₀ : S_K} {β : SmoothForm 𝓘(ℝ, K) S_K ℝ 1} {n : ℕ}
    {ψ : PartialDiffeomorph 𝓘(ℝ, K)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) S_K
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞}
    (hs₀ψ : s₀ ∈ ψ.source) (hψs₀ : ψ s₀ = 0)
    (hψ_symp : ∀ z ∈ ψ.target,
      ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z,
        (mextDerivₗ 𝓘(ℝ, K) 1 β).eval₂ (ψ.symm z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, K) ψ.symm z u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, K) ψ.symm z w) =
          stdSymplecticForm (NormedSpace.fromTangentSpace z u)
            (NormedSpace.fromTangentSpace z w)) :
    ∃ Ω : PartialDiffeomorph (𝓘(ℝ, K).prod 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) (S_K × ℝ)
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      (s₀, (0 : ℝ)) ∈ Ω.source ∧ Ω (s₀, 0) = 0 ∧
      ∀ q ∈ Ω.source, ∀ u : TangentSpace (𝓘(ℝ, K).prod 𝓘(ℝ)) q,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (Ω q)
          ![mvfderiv (𝓘(ℝ, K).prod 𝓘(ℝ)) Ω q u] = (-β).contactization.val q ![u] := by
  let V := EuclideanSpace ℝ (Fin n)
  let U_t : Opens (V × V) := ⟨ψ.symm.source, ψ.symm.open_source⟩
  let β_t : SmoothForm 𝓘(ℝ, V × V) U_t ℝ 1 :=
    SmoothForm.mpullback ψ.symm.toDiffeomorphSourceTarget
      ψ.symm.toDiffeomorphSourceTarget.contMDiff
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal β)
  let θ_t : SmoothForm 𝓘(ℝ, V × V) U_t ℝ 1 :=
    SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (innerProductLiouvilleForm V)
  have h_opp : mextDeriv β_t.val = -mextDeriv θ_t.val :=
    ψ.symm.mextDeriv_mpullback_toDiffeomorphSourceTarget_eq_neg_subtype_val
      fun z hz u w ↦ by
        rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply]
        simpa [mextDeriv_innerProductLiouvilleForm_apply] using hψ_symp z hz u w
  let x₀ : U_t := ⟨0, hψs₀ ▸ ψ.map_source hs₀ψ⟩
  obtain ⟨B, hBU, h0B, g, hg, hg0, hshift_eq⟩ :=
    exists_local_primitive_of_opposite_mextDeriv (I := 𝓘(ℝ, V × V)) (r := ⊤) (by simp) x₀
      β_t.isSmoothForm θ_t.isSmoothForm h_opp
  let β_B : SmoothForm 𝓘(ℝ, V × V) B ℝ 1 :=
    SmoothForm.mpullback (Opens.inclusion hBU) (contMDiff_inclusion hBU) β_t
  have hshift_coe : (-β_B).val =
      (SmoothForm.mpullback (Subtype.val : B → V × V) contMDiff_subtypeVal
        (innerProductLiouvilleForm V)).val + mextDeriv (RoughForm.ofFunction 𝓘(ℝ, V × V) g) := by
    simpa [β_B, θ_t] using hshift_eq
  let Ω₀ := ψ.prodContactizationShift ⟨⟨0, h0B⟩⟩ hg
  let assoc := (Diffeomorph.prodAssocSymmSelf ℝ V V ℝ ∞).symm
  let Ω := Ω₀.trans assoc.toPartialDiffeomorph
  have hs₀Ω : (s₀, (0 : ℝ)) ∈ Ω.source := by
    rw [PartialDiffeomorph.trans_source, Diffeomorph.toPartialDiffeomorph_toPartialEquiv,
      Equiv.toPartialEquiv_source, Set.preimage_univ, Set.inter_univ,
      PartialDiffeomorph.prodContactizationShift_source]
    exact ⟨⟨hs₀ψ, by simpa [hψs₀] using h0B⟩, Set.mem_univ _⟩
  have hΩ₀ : Ω (s₀, 0) = 0 := by
    have hg0' : g ⟨0, h0B⟩ = 0 := hg0
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_toPartialDiffeomorph,
      ψ.prodContactizationShift_apply ⟨⟨0, h0B⟩⟩ hg (by simpa [hψs₀] using h0B),
      Diffeomorph.prodAssocSymmSelf_symm_apply]
    simp only [hψs₀, Prod.fst_zero, Prod.snd_zero, hg0', sub_zero]
    rfl
  let sv_B := PartialDiffeomorph.subtypeVal 𝓘(ℝ, V × V) ∞ B ⟨⟨0, h0B⟩⟩
  let ψ_B := ψ.trans sv_B.symm
  let W_ψ : Opens S_K := ⟨ψ_B.source, ψ_B.open_source⟩
  let e_B : W_ψ → B := fun x ↦ ψ_B x.val
  have he_B : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V × V) ∞ e_B :=
    ψ_B.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property
  have hx_mem (x : W_ψ) : x.val ∈ ψ.source ∧ ψ x.val ∈ (B : Set (V × V)) := by
    have hx := x.property
    simpa [W_ψ, ψ_B, sv_B] using hx
  have he_coe (x : W_ψ) : (e_B x : V × V) = ψ x.val :=
    congrArg Subtype.val
      (PartialDiffeomorph.subtypeVal_symm_apply B ⟨⟨0, h0B⟩⟩ (hx_mem x).2)
  have hΩ_comp : ⇑Ω ∘ Prod.map (Subtype.val : W_ψ → S_K) (id : ℝ → ℝ) =
      ⇑assoc ∘ Prod.map Subtype.val id ∘ contactizationShift 𝓘(ℝ, V × V) hg ∘ Prod.map e_B id := by
    rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph, Function.comp_assoc,
      ψ.prodContactizationShift_comp_prodMap ⟨⟨0, h0B⟩⟩ hg he_coe]
  have hF_pull : SmoothForm.mpullback
      (⇑assoc ∘ Prod.map (Subtype.val : B → V × V) id ∘ contactizationShift 𝓘(ℝ, V × V) hg ∘
        Prod.map e_B id)
      (assoc.contMDiff.comp ((contMDiff_subtypeVal.prodMap contMDiff_id).comp
        ((contactizationShift 𝓘(ℝ, V × V) hg).contMDiff.comp (he_B.prodMap contMDiff_id))))
      (innerProductContactForm V) =
      SmoothForm.mpullback (Prod.map (Subtype.val : W_ψ → S_K) id)
        (contMDiff_subtypeVal.prodMap contMDiff_id) (-β).contactization := by
    rw [SmoothForm.mpullback_comp _ _
        ((contMDiff_subtypeVal.prodMap contMDiff_id).comp
          ((contactizationShift 𝓘(ℝ, V × V) hg).contMDiff.comp (he_B.prodMap contMDiff_id)))
        assoc.contMDiff,
      LinearMap.comp_apply, mpullback_prodAssocSymmSelf_symm_innerProductContactForm V,
      SmoothForm.mpullback_comp _ _
        ((contactizationShift 𝓘(ℝ, V × V) hg).contMDiff.comp (he_B.prodMap contMDiff_id))
        (contMDiff_subtypeVal.prodMap contMDiff_id),
      LinearMap.comp_apply, SmoothForm.mpullback_prodMap_id_contactization _ contMDiff_subtypeVal,
      SmoothForm.mpullback_comp _ _ (he_B.prodMap contMDiff_id)
        (contactizationShift 𝓘(ℝ, V × V) hg).contMDiff,
      LinearMap.comp_apply, mpullback_contactizationShift_contactization hg hshift_coe,
      SmoothForm.mpullback_prodMap_id_contactization (-β_B) he_B,
      SmoothForm.mpullback_prodMap_id_contactization (-β) contMDiff_subtypeVal]
    congr 1
    rw [map_neg, map_neg,
      SmoothForm.mpullback_inclusion_mpullback_toDiffeomorphSourceTarget hBU he_B
        (fun x ↦ by rw [he_coe x]; exact ψ.left_inv (hx_mem x).1) β]
  refine ⟨Ω, hs₀Ω, hΩ₀, fun q hq u ↦ ?_⟩
  have hqΩ₀ : q ∈ Ω₀.source := (PartialDiffeomorph.trans_source (Φ := Ω₀)
    (Ψ := assoc.toPartialDiffeomorph) ▸ hq).1
  have hqW : q.1 ∈ (W_ψ : Set S_K) := by
    have hq' : q ∈ (ψ.source ∩ ψ ⁻¹' (B : Set (V × V))) ×ˢ Set.univ := by
      simpa [Ω₀] using hqΩ₀
    simpa [W_ψ, ψ_B, sv_B] using hq'.1
  let inc_W : W_ψ × ℝ → S_K × ℝ := Prod.map Subtype.val id
  let q_W : W_ψ × ℝ := (⟨q.1, hqW⟩, q.2)
  have hpull_eq : mpullback (𝓘(ℝ, K).prod 𝓘(ℝ)) (𝓘(ℝ, K).prod 𝓘(ℝ)) inc_W
      (mpullback (𝓘(ℝ, K).prod 𝓘(ℝ)) 𝓘(ℝ, V × V × ℝ) Ω (innerProductContactForm V).val) q_W =
      mpullback (𝓘(ℝ, K).prod 𝓘(ℝ)) (𝓘(ℝ, K).prod 𝓘(ℝ)) inc_W (-β).contactization.val q_W := by
    rw [← mpullback_comp_at (((contMDiff_subtypeVal (n := ∞)).prodMap contMDiff_id).mdifferentiable
        (by simp) q_W) (Ω.mdifferentiableAt (n := ∞) (by simp) hq), hΩ_comp]
    simpa only [SmoothForm.coe_mpullback] using congrFun (congrArg Subtype.val hF_pull) q_W
  have hsurj : Function.Surjective
      (mfderiv (𝓘(ℝ, K).prod 𝓘(ℝ)) (𝓘(ℝ, K).prod 𝓘(ℝ)) inc_W q_W) :=
    (((isLocalDiffeomorph_subtype_val.prodMap
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph) q_W).isInvertible_mfderiv
      (by simp)).surjective
  have heval :=
    congrArg (fun A ↦ A ![u]) ((mpullback_apply_eq_mpullback_apply_iff hsurj).1 hpull_eq)
  rwa [mpullback_apply_one, ← mvfderiv_apply_eq_mfderiv_apply] at heval

/-- **The strict contact Darboux theorem on normed spaces.** Let `η` be a smooth one-form on an
open subset `W` of a finite-dimensional real normed space `E`, which is a contact form at `y₀ ∈ W`.
Then there are `n` with `dim E = 2 n + 1` and a smooth partial diffeomorphism `Φ` from `E` to
`ℝⁿ × ℝⁿ × ℝ` with `y₀ ∈ Φ.source ⊆ W` and `Φ y₀ = 0` which pulls the standard contact form
`dz - Σᵢ pᵢ dqᵢ` back to `η` on `Φ.source`. -/
theorem IsContactFormAt.exists_partialDiffeomorph_mpullback_innerProductContactForm_eq
    {η : E → E [⋀^Fin 1]→L[ℝ] ℝ} {W : Set E} {y₀ : E}
    (hc : IsContactFormAt (I := 𝓘(ℝ, E)) η y₀) (hW : IsOpen W) (hy₀W : y₀ ∈ W)
    (hη : ContDiffOn ℝ ∞ η W) :
    ∃ (n : ℕ) (Φ : PartialDiffeomorph 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) E
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ y₀ ∈ Φ.source ∧ Φ.source ⊆ W ∧ Φ y₀ = 0 ∧
      ∀ y ∈ Φ.source, ∀ v : E,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (Φ y) ![fderiv ℝ Φ y v] =
          η y ![v] := by
  obtain ⟨W₀, p₀, α₀, hp₀_eq, hW₀W, hα₀, hα₀_coe⟩ := exists_opens_isContactForm hc hW hy₀W hη
  obtain ⟨K, S_K, s₀, β, Ψ, hdimK, hnd₀, hp₀Ψ, hΨp₀, hΨ_pull⟩ :=
    exists_reebSliceChart_opens p₀ hα₀
  obtain ⟨n, ψ, hdim₂, hs₀ψ, hψs₀, hψ_symp⟩ := exists_symplecticSliceDarboux_opens hnd₀
  obtain ⟨Ω, hs₀Ω, hΩ₀, hΩ_pull⟩ :=
    exists_contactizationToInnerProductChart hs₀ψ hψs₀ hψ_symp
  have hp₀Ξ : p₀ ∈ (Ψ.trans Ω).source := by
    rw [PartialDiffeomorph.trans_source]; exact ⟨hp₀Ψ, by simpa [hΨp₀] using hs₀Ω⟩
  obtain ⟨Φ, hp₀Φ, hΦW₀, hΦp₀, -, -, hΦ⟩ := (Ψ.trans Ω).exists_ambient_of_opens hp₀Ξ
  have hΦy₀ : Φ y₀ = 0 := by
    rw [← hp₀_eq, hΦp₀, PartialDiffeomorph.coe_trans, Function.comp_apply, hΨp₀, hΩ₀]
  refine ⟨n, Φ, by omega, hp₀_eq ▸ hp₀Φ, hΦW₀.trans hW₀W, hΦy₀, fun y hy v ↦ ?_⟩
  obtain ⟨hyW, hpΞ, hΦy, hchain⟩ := hΦ y hy
  let p : W₀ := ⟨y, hyW⟩
  have ⟨hpΨ, hpΩ⟩ : p ∈ Ψ.source ∩ Ψ ⁻¹' Ω.source :=
    PartialDiffeomorph.trans_source (Φ := Ψ) (Ψ := Ω) ▸ hpΞ
  let v_p : TangentSpace 𝓘(ℝ, E) p := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v
  have hchain_v : fderiv ℝ Φ y v =
      mvfderiv (𝓘(ℝ, K).prod 𝓘(ℝ)) Ω (Ψ p) (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, K).prod 𝓘(ℝ)) Ψ p v_p) := by
    have hmf := hchain v_p
    rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply] at hmf
    conv_lhs at hmf => simp only [v_p, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [hmf, PartialDiffeomorph.coe_trans, ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_comp_apply p
      (Ω.mdifferentiableAt (n := ∞) (by simp) hpΩ) (Ψ.mdifferentiableAt (n := ∞) (by simp) hpΨ)]
  refine (innerProductContactForm_apply _ (Φ y) (fderiv ℝ Φ y v)).trans ?_
  rw [hΦy, PartialDiffeomorph.coe_trans, Function.comp_apply, hchain_v]
  refine (innerProductContactForm_apply _ (Ω (Ψ p)) _).symm.trans ?_
  rw [hΩ_pull (Ψ p) hpΩ, hΨ_pull p hpΨ, hα₀_coe p v_p, Manifold.tangentSpaceOpenEquiv_apply p v_p]
  dsimp only [v_p, p]
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
/-- **The strict contact Darboux theorem on normed spaces, in dimension `2 n + 1`.** -/
theorem IsContactFormAt.exists_partialDiffeomorph_mpullback_innerProductContactForm_eq_of_finrank_eq
    {η : E → E [⋀^Fin 1]→L[ℝ] ℝ} {W : Set E} {y₀ : E}
    (hc : IsContactFormAt (I := 𝓘(ℝ, E)) η y₀) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (hW : IsOpen W) (hy₀W : y₀ ∈ W) (hη : ContDiffOn ℝ ∞ η W) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) E
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      y₀ ∈ Φ.source ∧ Φ.source ⊆ W ∧ Φ y₀ = 0 ∧
      ∀ y ∈ Φ.source, ∀ v : E,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (Φ y) ![fderiv ℝ Φ y v] =
          η y ![v] := by
  have : FiniteDimensional ℝ E := finite_of_finrank_pos (by omega)
  obtain ⟨m, Φ, hm, hy₀, hsub, h0, hΦ⟩ :=
    hc.exists_partialDiffeomorph_mpullback_innerProductContactForm_eq hW hy₀W hη
  obtain rfl : m = n := by omega
  exact ⟨Φ, hy₀, hsub, h0, hΦ⟩

end NormedSpace

/-! ### Strict Contact Darboux charts on manifolds -/

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **Coordinate reduction and chart lifting for local contact forms at an interior point.**
Given a one-form `α` smooth on an open set `U` and contact at an interior point `x₀ ∈ U`, this
produces an open neighbourhood `W` of `extChartAt I x₀ x₀` on which `α.inChartAt x₀` is smooth
and contact at `extChartAt I x₀ x₀`, together with a lifting map sending any model-space partial
diffeomorphism `Φ` on `W` with `Φ (extChartAt I x₀ x₀) = 0` to a manifold partial diffeomorphism
`chart` with `x₀ ∈ chart.source ⊆ U`, `chart x₀ = 0`, and the chain-rule identification of
`mvfderiv I chart` and `α`. -/
private theorem exists_isOpen_contDiffOn_inChartAt_and_lift {α : RoughForm I M ℝ 1} {U : Set M}
    {x₀ : M} (hc : IsContactFormAt α x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I x₀ x₀ ∈ W ∧
      ContDiffOn ℝ ∞ (α.inChartAt x₀) W ∧
      IsContactFormAt (I := 𝓘(ℝ, E)) (α.inChartAt x₀) (extChartAt I x₀ x₀) ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞),
        extChartAt I x₀ x₀ ∈ Φ.source → Φ.source ⊆ W → Φ (extChartAt I x₀ x₀) = 0 →
        ∃ chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞,
          x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
          ∀ x ∈ chart.source, extChartAt I x₀ x ∈ Φ.source ∧
            chart x = Φ (extChartAt I x₀ x) ∧
            ∀ v : TangentSpace I x,
              mvfderiv I chart x v =
                fderiv ℝ Φ (extChartAt I x₀ x) (mvfderiv I (extChartAt I x₀) x v) ∧
              α x ![v] = α.inChartAt x₀ (extChartAt I x₀ x)
                ![mvfderiv I (extChartAt I x₀) x v] := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  set e := extChartAt I x₀
  set W : Set E := interior e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W :=
    ((continuousOn_extChartAt_symm x₀).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hU
  have hy₀W : e x₀ ∈ W :=
    ⟨I.isInteriorPoint_iff.1 hx₀, by rw [mem_preimage, extChartAt_to_inv]; exact hx₀U⟩
  refine ⟨W, hW, hy₀W, α.contDiffOn_inChartAt_of_contMDiffOn hU hα x₀,
    (isContactFormAt_inChartAt_iff hx₀).2 hc, fun Φ hy₀Φ hΦW hΦ₀ ↦ ?_⟩
  obtain ⟨chart, hsrc, hcoe, hmvf⟩ :=
    exists_partialDiffeomorph_comp_extChartAt I ∞ x₀ hW inter_subset_left (by simp) Φ
  have hx₀_src : x₀ ∈ chart.source := hsrc ▸ ⟨mem_extChartAt_source x₀, hy₀W, hy₀Φ⟩
  refine ⟨chart, hx₀_src, fun x hx ↦ ?_, by rw [hcoe, hΦ₀], fun x hx ↦ ?_⟩
  · rw [hsrc] at hx
    have hU' := (hΦW hx.2.2).2
    rwa [mem_preimage, e.left_inv hx.1] at hU'
  · have hxS := hsrc ▸ hx
    refine ⟨hxS.2.2, hcoe x, fun v ↦ ⟨hmvf x hx v, ?_⟩⟩
    rw [RoughForm.apply_eq_inChartAt_mvfderiv α hxS.1]
    simp only [Matrix.vec_single_eq_const, e]

/-- **The strict contact Darboux theorem** for a locally defined one-form. Let `α` be a one-form on
`M` which is smooth on an open set `U` and is a contact form at an interior point `x₀ ∈ U`. Then
there are `n` with `dim E = 2 n + 1` and a smooth partial diffeomorphism `chart` from `M` to
`ℝⁿ × ℝⁿ × ℝ` with `x₀ ∈ chart.source ⊆ U` and `chart x₀ = 0` which pulls the standard contact
form `dz - Σᵢ pᵢ dqᵢ` back to `α` on `chart.source`. -/
theorem IsContactFormAt.exists_strictDarbouxChart_of_isInteriorPoint {α : RoughForm I M ℝ 1}
    {U : Set M} {x₀ : M} (hc : IsContactFormAt α x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α x ![v] := by
  obtain ⟨W, hW, hy₀W, hη, hc_in, hlift⟩ :=
    exists_isOpen_contDiffOn_inChartAt_and_lift hc hU hx₀U hα hx₀
  obtain ⟨n, Φ, hdim, hy₀Φ, hΦW, hΦ₀, hΦ⟩ :=
    hc_in.exists_partialDiffeomorph_mpullback_innerProductContactForm_eq hW hy₀W hη
  obtain ⟨chart, hx₀_src, hsubU, hchart_x₀, hchart⟩ := hlift Φ hy₀Φ hΦW hΦ₀
  refine ⟨n, chart, hdim, hx₀_src, hsubU, hchart_x₀, fun x hx v ↦ ?_⟩
  obtain ⟨hxΦ, hcx, hmvf⟩ := hchart x hx
  rw [hcx, (hmvf v).1, hΦ _ hxΦ, (hmvf v).2]

omit [FiniteDimensional ℝ E] in
/-- **The strict contact Darboux theorem at an interior point, in dimension `2 n + 1`.** On a
manifold of dimension `2 n + 1`, the strict contact Darboux chart of a local contact form at an
interior point lands in `ℝⁿ × ℝⁿ × ℝ` for this `n`. -/
theorem IsContactFormAt.exists_strictDarbouxChart_of_finrank_eq_of_isInteriorPoint
    {α : RoughForm I M ℝ 1} {U : Set M} {x₀ : M} (hc : IsContactFormAt α x₀) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α x ![v] := by
  have : FiniteDimensional ℝ E := finite_of_finrank_pos (by omega)
  obtain ⟨m, chart, hm, hx₀', h⟩ := hc.exists_strictDarbouxChart_of_isInteriorPoint hU hx₀U hα hx₀
  obtain rfl : m = n := by omega
  exact ⟨chart, hx₀', h⟩

/-- **The strict contact Darboux theorem at an interior point.** Around any interior point `x₀` of
a manifold with a smooth contact form `α`, there are `n` with `dim E = 2 n + 1` and a smooth
partial diffeomorphism `chart` from `M` to `ℝⁿ × ℝⁿ × ℝ` with `x₀ ∈ chart.source` and
`chart x₀ = 0` which pulls the standard contact form `dz - Σᵢ pᵢ dqᵢ` back to `α` on
`chart.source`. -/
theorem SmoothForm.IsContactForm.exists_strictDarbouxChart_of_isInteriorPoint
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α.val x ![v] := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨n, chart, hdim, hx₀', -, h0, hchart⟩ :=
    (SmoothForm.isContactForm_iff_forall_isContactFormAt.1 hα
      x₀).exists_strictDarbouxChart_of_isInteriorPoint isOpen_univ (mem_univ x₀)
      α.contMDiff.contMDiffOn hx₀
  exact ⟨n, chart, hdim, hx₀', h0, hchart⟩

omit [FiniteDimensional ℝ E] in
/-- **The strict contact Darboux theorem at an interior point, in dimension `2 n + 1`.** On a
manifold of dimension `2 n + 1` with a smooth contact form, the strict contact Darboux chart at an
interior point lands in `ℝⁿ × ℝⁿ × ℝ` for this `n`. -/
theorem SmoothForm.IsContactForm.exists_strictDarbouxChart_of_finrank_eq_of_isInteriorPoint
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α.val x ![v] := by
  have : FiniteDimensional ℝ E := finite_of_finrank_pos (by omega)
  obtain ⟨m, chart, hm, hx₀', h⟩ := hα.exists_strictDarbouxChart_of_isInteriorPoint hx₀
  obtain rfl : m = n := by omega
  exact ⟨chart, hx₀', h⟩

section Boundaryless

variable [BoundarylessManifold I M]

/-- **The strict contact Darboux theorem** for a locally defined one-form on a boundaryless
manifold. -/
theorem IsContactFormAt.exists_strictDarbouxChart {α : RoughForm I M ℝ 1} {U : Set M} {x₀ : M}
    (hc : IsContactFormAt α x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α x ![v] :=
  hc.exists_strictDarbouxChart_of_isInteriorPoint hU hx₀U hα BoundarylessManifold.isInteriorPoint

omit [FiniteDimensional ℝ E] in
/-- **The strict contact Darboux theorem in dimension `2 n + 1`** for a locally defined one-form on
a boundaryless manifold. -/
theorem IsContactFormAt.exists_strictDarbouxChart_of_finrank_eq {α : RoughForm I M ℝ 1} {U : Set M}
    {x₀ : M} (hc : IsContactFormAt α x₀) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (hU : IsOpen U)
    (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U) :
    ∃ chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α x ![v] :=
  hc.exists_strictDarbouxChart_of_finrank_eq_of_isInteriorPoint hn hU hx₀U hα
    BoundarylessManifold.isInteriorPoint

/-- **The strict contact Darboux theorem.** Around every point `x₀` of a boundaryless manifold with
a smooth contact form `α`, there are `n` with `dim E = 2 n + 1` and a smooth partial diffeomorphism
`chart` from `M` to `ℝⁿ × ℝⁿ × ℝ` with `x₀ ∈ chart.source` and `chart x₀ = 0` which pulls the
standard contact form `dz - Σᵢ pᵢ dqᵢ` back to `α` on `chart.source`. -/
theorem SmoothForm.IsContactForm.exists_strictDarbouxChart {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x₀ : M) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α.val x ![v] :=
  hα.exists_strictDarbouxChart_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

omit [FiniteDimensional ℝ E] in
/-- **The strict contact Darboux theorem in dimension `2 n + 1`.** On a boundaryless manifold of
dimension `2 n + 1` with a smooth contact form, the strict contact Darboux chart lands in
`ℝⁿ × ℝⁿ × ℝ` for this `n`. -/
theorem SmoothForm.IsContactForm.exists_strictDarbouxChart_of_finrank_eq {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (x₀ : M) :
    ∃ chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = α.val x ![v] :=
  hα.exists_strictDarbouxChart_of_finrank_eq_of_isInteriorPoint hn
    BoundarylessManifold.isInteriorPoint

end Boundaryless

end Manifold

end TauCeti

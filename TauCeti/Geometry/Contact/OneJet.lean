/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# One-jets of functions

Let `θ` be a one-form on a manifold `W`, and give `W × ℝ` the contactization form `dz - θ`
(`TauCeti.SmoothForm.contactization`). For smooth maps `ι : L → W` and `h : L → ℝ`, the map
`x ↦ (ι x, h x)` is horizontal for the distribution `ker (dz - θ)`, a contact structure when
`-dθ` is nondegenerate, exactly when `ι^* θ = dh`
(`TauCeti.SmoothForm.isHorizontalMap_contactization_iff`, in
`TauCeti.Geometry.Contact.Contactization`).

For the cotangent bundle `W = T*Q` with its Liouville form `λ`, the contactization `dz - λ` is the
standard contact form of the space of one-jets `J¹Q = T*Q × ℝ`. A smooth one-form `α` and a smooth
function `g` on `Q` give the section `q ↦ (α_q, g q)` of `J¹Q → Q`. Since `λ` is tautological,
this section is horizontal for `ker (dz - λ)` exactly when `α = dg`
(`TauCeti.CotangentBundle.isHorizontalMap_contactization_liouvilleForm_iff`). For any contact
form on `J¹Q`, such a section is a Legendrian embedding exactly when it is horizontal
(`TauCeti.CotangentBundle.isLegendrianEmbedding_iff_isHorizontalMap`). The **one-jet**
`j¹g : q ↦ (dg_q, g q)` of a smooth function is therefore a Legendrian embedding of `Q`
(`TauCeti.CotangentBundle.isLegendrianEmbedding_contactization_liouvilleForm`), the Legendrian
lift of the exact Lagrangian graph of `dg`.

The **one-jet lift** `(p, z) ↦ (T^* ψ p, z)` of a diffeomorphism `ψ : Q → Q'` is a strict
contactomorphism `J¹Q → J¹Q'`: it pulls `dz - λ'` back to `dz - λ`, since the cotangent lift
preserves the Liouville forms
(`Diffeomorph.mpullback_prodCongr_cotangent_contactization_liouvilleForm`).

## Main results

* `TauCeti.CotangentBundle.isHorizontalMap_contactization_liouvilleForm_iff`: the graph criterion
  in `J¹Q`.
* `TauCeti.CotangentBundle.isLegendrianEmbedding_iff_isHorizontalMap`: for any contact form on
  `J¹Q`, a section is a Legendrian embedding exactly when it is horizontal.
* `TauCeti.CotangentBundle.isLegendrianEmbedding_contactization_liouvilleForm`: one-jets of smooth
  functions are Legendrian embeddings.
* `TauCeti.CotangentBundle.contactization_liouvilleForm_apply_zeroSection`,
  `TauCeti.CotangentBundle.mextDeriv_contactization_liouvilleForm_apply`: the value of `dz - λ`
  over zero covectors, and its exterior derivative, the canonical symplectic form of `T*M`.
* `Diffeomorph.mpullback_prodCongr_cotangent_contactization_liouvilleForm`: the one-jet lift of a
  diffeomorphism is a strict contactomorphism of one-jet spaces.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Chapter 2 (the space of one-jets and Legendrian submanifolds).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer (1989), Appendix 4 (contact structures, Legendre submanifolds and the
  space of one-jets).
-/

public section

noncomputable section

open Bundle Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-! ### One-jets of functions -/

namespace CotangentBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {g : M → ℝ}

/-- **The graph criterion in `J¹Q`.** For a smooth one-form `α` and a smooth function `g` on `M`,
the section `q ↦ (α_q, g q)` of the one-jet space `T*M × ℝ` is horizontal for the kernel of the
contact form `dz - λ` exactly when `α = dg`. -/
theorem isHorizontalMap_contactization_liouvilleForm_iff (α : SmoothForm I M ℝ 1)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsHorizontalMap I (liouvilleForm I M).contactization.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) ↔
      α.val = mextDeriv (RoughForm.ofFunction I g) := by
  rw [SmoothForm.isHorizontalMap_contactization_iff _ (SmoothForm.degreeOneEquiv α).contMDiff hg,
    mpullback_liouvilleForm]

/-- **The one-jet form along the zero section.** At a point `(0_q, s)` of `J¹M = T*M × ℝ` over a
zero covector, the form `dz - λ` evaluates a tangent vector to its `z`-component, since the
Liouville form vanishes at zero covectors. -/
theorem contactization_liouvilleForm_apply_zeroSection (q : M) (s : ℝ)
    (w : TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q, s)) :
    (liouvilleForm I M).contactization.val
        (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q, s) ![w] = w.2 := by
  rw [SmoothForm.contactization_apply, liouvilleForm_apply, Manifold.tangentSpaceProdEquiv_apply]
  -- The Liouville form at the zero covector is the zero covector applied to `dπ w.1`.
  simp only [NormedSpace.fromTangentSpace_apply, zeroSection_snd, zero_apply,
    sub_zero]

/-- **The exterior derivative of the one-jet form.** At a point `p` of `J¹M = T*M × ℝ`, read in the
preferred chart at `p` itself, the exterior derivative of `dz - λ` is the negated canonical
symplectic form `-ω = -dλ` on the cotangent components: it pairs `v` and `w` to
`w₁₂(v₁₁) - v₁₂(w₁₁)`, where
`v = ((v₁₁, v₁₂), v₂)` with `v₁₁` a base coordinate and `v₁₂` a covector coordinate. -/
theorem mextDeriv_contactization_liouvilleForm_apply (p : CotangentBundle I M × ℝ)
    (v w : TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) p) :
    mextDeriv (liouvilleForm I M).contactization.val p ![v, w] = w.1.2 v.1.1 - v.1.2 w.1.1 := by
  rw [SmoothForm.mextDeriv_contactization_apply, ← symplecticForm_eq_mextDerivₗ,
    SmoothBundleForm.eval₂_neg, eval₂_symplecticForm, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply, strongDualCotangentSymplecticForm_apply (V := E) v.1 w.1,
    neg_sub]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Horizontal sections of the one-jet space are Legendrian.** For a contact form `θ` on the
one-jet space `T*M × ℝ`, a smooth one-form `α` and a smooth function `g` on `M`, the section
`q ↦ (α_q, g q)` is a Legendrian embedding for `ker θ` exactly when it is horizontal: the base
projection is a smooth left inverse, and the dimensions match. -/
theorem isLegendrianEmbedding_iff_isHorizontalMap
    {θ : SmoothForm ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (CotangentBundle I M × ℝ) ℝ 1}
    (hθ : θ.IsContactForm) (α : SmoothForm I M ℝ 1) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsLegendrianEmbedding I θ.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) ↔
      IsHorizontalMap I θ.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) := by
  refine ⟨fun h ↦ h.isHorizontalMap, fun h ↦ ?_⟩
  -- The kernel of `θ` is a `C¹` contact structure, which needs a `C²` manifold structure.
  have : IsManifold ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (1 + 1) (CotangentBundle I M × ℝ) :=
    .of_le (n := ∞) (by norm_num)
  -- The base projection of `T*M × ℝ` is a smooth left inverse of the section.
  have hemb := ((SmoothForm.degreeOneEquiv α).contMDiff.prodMk hg).isSmoothEmbedding_of_leftInverse
    (by simp) ((contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).comp contMDiff_fst)
    (g := fun p ↦ p.1.proj) fun _ ↦ rfl
  refine (isLegendrianEmbedding_iff_of_isSmoothEmbedding hemb).2
    ⟨hθ.isContactDistribution_kerDistribution, hemb.isImmersion, h, ?_⟩
  rw [finrank_prod, finrank_prod, finrank_self, ContinuousLinearMap.dual_finrank_eq, two_mul]

/-- For a smooth function `g`, the section `q ↦ (α_q, g q)` of the one-jet space defined by a
smooth one-form `α` is a Legendrian embedding exactly when `α = dg`. -/
theorem isLegendrianEmbedding_contactization_liouvilleForm_iff (α : SmoothForm I M ℝ 1)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsLegendrianEmbedding I (liouvilleForm I M).contactization.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) ↔
      α.val = mextDeriv (RoughForm.ofFunction I g) :=
  (isLegendrianEmbedding_iff_isHorizontalMap isContactForm_contactization_liouvilleForm α hg).trans
    (isHorizontalMap_contactization_liouvilleForm_iff α hg)

/-- **One-jets of functions are Legendrian.** For a smooth function `g` on `M` with differential
`α = dg`, the one-jet `j¹g : q ↦ (dg_q, g q)` is a Legendrian embedding of `M` into the one-jet
space `T*M × ℝ` with its contact form `dz - λ`. -/
theorem isLegendrianEmbedding_contactization_liouvilleForm (α : SmoothForm I M ℝ 1)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hα : α.val = mextDeriv (RoughForm.ofFunction I g)) :
    IsLegendrianEmbedding I (liouvilleForm I M).contactization.kerDistribution
      (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) :=
  (isLegendrianEmbedding_contactization_liouvilleForm_iff α hg).2 hα

end CotangentBundle

end TauCeti

/-! ### One-jet lifts of diffeomorphisms -/

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H Λ E' H' Λ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Λ'] [ChartedSpace H' Λ'] [IsManifold I' ∞ Λ']

/-- **One-jet lifts are strict contactomorphisms.** For a diffeomorphism `ψ : Λ → Λ'`, the one-jet
lift `(p, z) ↦ (T^* ψ p, z)` of `ψ`, the cotangent lift of `ψ` times the identity of `ℝ`, pulls the
contact form `dz - λ'` of `J¹Λ' = T^* Λ' × ℝ` back to the contact form `dz - λ` of `J¹Λ`. -/
theorem mpullback_prodCongr_cotangent_contactization_liouvilleForm (ψ : Λ ≃ₘ⟮I, I'⟯ Λ') :
    SmoothForm.mpullback (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞))
        (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff
        (liouvilleForm I' Λ').contactization =
      (liouvilleForm I Λ).contactization := by
  rw [SmoothForm.mpullback_congr _ (ψ.cotangent.contMDiff.prodMap contMDiff_id)
      (by rw [coe_prodCongr, coe_refl]),
    SmoothForm.mpullback_prodMap_contactization ψ.cotangent.contMDiff,
    mpullback_cotangent_liouvilleForm]

end Diffeomorph

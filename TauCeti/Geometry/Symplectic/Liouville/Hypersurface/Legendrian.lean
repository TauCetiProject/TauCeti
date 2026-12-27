/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.Normal
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain
public import TauCeti.Geometry.Symplectic.Liouville.Hypersurface.Basic
import TauCeti.Geometry.Contact.Legendrian.Neighborhood
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph
import TauCeti.Geometry.Manifold.SmoothEmbedding.PartialDiffeomorph
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Symplectic.Liouville.Hypersurface.Contactization

/-!
# The Liouville hypersurface of a Legendrian

Let `Λ` be a compact Legendrian submanifold of a contact manifold `(M, ker α)`. By the Legendrian
neighbourhood theorem, a neighbourhood of `Λ` in `M` is a neighbourhood of the zero section in the
one-jet space `T^* Λ × ℝ` with the contact form `dz - λ`. The slice `z = 0` of the model is `T^* Λ`,
on which `dz - λ` restricts to `-λ`, the primitive of the canonical symplectic form `ω = -dλ` for
which the codisc bundles are Liouville domains. Hence a codisc bundle of `Λ` of small radius embeds
in `M` as a Liouville hypersurface containing `Λ` as its zero section, and its skeleton is `Λ`
(`TauCeti.SmoothEmbedding.exists_isLiouvilleHypersurface_codiscBundle`).

The embedding is defined on an open neighbourhood `U` of the zero section of `T^* Λ`, and it pulls
`α` back to `-λ` on `U`. The skeleton is that of the Liouville field on `U`: the points of `U` whose
forward trajectory stays in a compact subset of `U`.

## Main results

* `TauCeti.CotangentBundle.liouvilleSkeleton_of_interior_eq_neg_liouvilleForm`: the skeleton of the
  Liouville field of `-λ` on a neighbourhood `U` of the zero section of a cotangent bundle is the
  zero section.
* `TauCeti.SmoothEmbedding.exists_mpullback_eq_neg_liouvilleForm`: a neighbourhood of the zero
  section of `T^* Λ` embeds in `M`, taking `Λ` to a Legendrian and `-λ` to the restriction of `α`,
  and Liouville domains to Liouville hypersurfaces.
* `TauCeti.SmoothEmbedding.exists_isLiouvilleHypersurface_codiscBundle`: small codisc bundles of a
  compact Legendrian are Liouville hypersurfaces with skeleton the Legendrian.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 2.14 and Example 2.15.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (neighbourhoods of Legendrian submanifolds).
-/

public section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H Λ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]

/-- **The skeleton of a neighbourhood of the zero section.** Let `U` be an open subset of the
cotangent bundle `T^* Λ` and `Z` the Liouville field on `U` of the restriction of `-λ`, that is
`ι_Z ω = -λ`. The skeleton of `Z` consists of the zero covectors in `U`. -/
theorem CotangentBundle.liouvilleSkeleton_of_interior_eq_neg_liouvilleForm [CompleteSpace E]
    [T2Space Λ] {U : Opens (CotangentBundle I Λ)}
    {Z : (x : U) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x}
    (hZ : RoughForm.interior Z
      (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal (symplecticForm I Λ)).val =
        (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
          (-liouvilleForm I Λ)).val) :
    liouvilleSkeleton Z = {x : U | x.val.snd = 0} := by
  have hloc : IsLocalDiffeomorph (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (Subtype.val : U → CotangentBundle I Λ) := isLocalDiffeomorph_subtype_val
  have hnd := (isSymplectic_symplecticForm (I := I) (M := Λ)).isNondegenerate
  -- The inclusion of `U` carries `Z` to the radial field `p ∂_p`.
  have hrel (x : U) : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Subtype.val : U → CotangentBundle I Λ) x (Z x) = vectorBundleEulerField I x.val :=
    hloc.mfderiv_apply_eq_of_interior_eq hnd rfl (SmoothForm.coe_mpullback _ _ _).symm hZ
      symplecticForm_interior_vectorBundleEulerField_eq_coe_neg x
  have hZs : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent 1 (T% Z) :=
    fun x ↦ hloc.contMDiff.contMDiffAt.vectorField_of_mfderiv (by simp)
      (.of_isInvertible (hloc.isInvertible_mfderiv (by simp) x)) <| by
        simp only [hrel]
        exact (contMDiff_vectorBundleEulerField.comp contMDiff_subtypeVal) x
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have h := (hloc.mdifferentiable (by simp)).mapsTo_liouvilleSkeleton hZs
      contMDiff_vectorBundleEulerField hrel hx
    rwa [liouvilleSkeleton_vectorBundleEulerField] at h
  · refine (hZs x).mem_liouvilleSkeleton_of_eq_zero
      ((hloc.isInvertible_mfderiv (by simp) x).injective ?_)
    rw [hrel, map_zero, show x.val = ⟨x.val.proj, 0⟩ from TotalSpace.ext rfl (heq_of_eq hx),
      vectorBundleEulerField_zero]

namespace SmoothEmbedding

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M] {α : SmoothForm J M ℝ 1}

/-- **Liouville hypersurfaces through a Legendrian.** Let `ι : Λ → M` be a smooth embedding of a
nonempty manifold which is Legendrian for `ker α`. There are an open neighbourhood `U` of the zero
section of `T^* Λ` and a smooth embedding `j : U → M` with `j(0_q) = ι q` for every `q ∈ Λ` and
`j^* α = -λ`, where `λ` is the Liouville form of `T^* Λ`. It maps every Liouville domain `W ⊆ U` for
the canonical symplectic form of `T^* Λ`, with primitive `-λ`, to a Liouville hypersurface of
`ker α` with contact form `α`. Compactness of `Λ` is not needed. -/
theorem exists_mpullback_eq_neg_liouvilleForm [FiniteDimensional ℝ E] [Nonempty Λ]
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I α.kerDistribution ι) :
    ∃ (U : Opens (CotangentBundle I Λ)) (j : SmoothEmbedding (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ U M),
      (∀ z : CotangentBundle I Λ, z.snd = 0 → z ∈ U) ∧
      (∀ x : U, x.val.snd = 0 → j x = ι x.val.proj) ∧
      SmoothForm.mpullback j j.contMDiff α =
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (-CotangentBundle.liouvilleForm I Λ) ∧
      ∀ W ⊆ (U : Set (CotangentBundle I Λ)), IsLiouvilleDomain (CotangentBundle.symplecticForm I Λ)
        (-CotangentBundle.liouvilleForm I Λ) W →
          IsLiouvilleHypersurface α.kerDistribution α j (Subtype.val ⁻¹' W) := by
  obtain ⟨φ, hφ0, hφι, hφα⟩ := ι.exists_partialDiffeomorph_mpullback_eq_contactization hι
  -- The slice `z = 0` of the one-jet space, and the part `U` of it in the source of `φ`.
  have hs : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) ∞
      (fun z : CotangentBundle I Λ ↦ (z, (0 : ℝ))) := contMDiff_id.prodMk contMDiff_const
  let s := ofIsSmoothEmbedding _ (contMDiff_const (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (M := CotangentBundle I Λ) (I' := 𝓘(ℝ)) (n := ∞) (c := (0 : ℝ))).isSmoothEmbedding_graph
  have hsv (z) : s z = (z, 0) := ofIsSmoothEmbedding_apply _ _ z
  let U : Opens (CotangentBundle I Λ) :=
    ⟨s ⁻¹' φ.source, φ.open_source.preimage s.contMDiff.continuous⟩
  have hU (x : U) : s.restrictOpens U x ∈ φ.source := by
    rw [restrictOpens_apply]
    exact x.property
  let j := ofIsSmoothEmbedding _
    (φ.isSmoothEmbedding_comp (s.restrictOpens U).isSmoothEmbedding (by simp) hU)
  have hj (x : U) : j x = φ (s.restrictOpens U x) := ofIsSmoothEmbedding_apply _ _ x
  have h0 (z : CotangentBundle I Λ) (hz : z.snd = 0) :
      s z = (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) z.proj, 0) := by
    rw [hsv]
    exact Prod.ext (TotalSpace.ext rfl (heq_of_eq hz)) rfl
  have hU0 (z : CotangentBundle I Λ) (hz : z.snd = 0) : z ∈ U :=
    show s z ∈ φ.source from h0 z hz ▸ hφ0 z.proj
  refine ⟨U, j, hU0, fun x hx ↦ by rw [hj, restrictOpens_apply, h0 _ hx, hφι], ?_,
    fun W hWU hW ↦ ?_⟩
  · rw [SmoothForm.mpullback_eq_mpullback_of_partialDiffeomorph (by simp) φ hφα
      (s.restrictOpens U).contMDiff j.contMDiff hU hj,
      SmoothForm.mpullback_congr (s.restrictOpens U).contMDiff (hs.comp contMDiff_subtypeVal)
        (funext fun x ↦ (s.restrictOpens_apply U x).trans (hsv x)),
      ← SmoothForm.mpullback_mpullback _ _ contMDiff_subtypeVal hs,
      SmoothForm.mpullback_slice_contactization]
  · -- `W` is a Liouville hypersurface of the one-jet space, and `φ` preserves the contact forms.
    rw [CotangentBundle.symplecticForm_eq_neg_mextDerivₗ] at hW
    have : Nonempty U := ⟨⟨⟨Classical.arbitrary Λ, 0⟩, hU0 _ rfl⟩⟩
    exact (((isLiouvilleHypersurface_contactization_slice_iff hsv).2 hW).restrictOpens
      hWU).of_partialDiffeomorph φ hU hφα j hj

/-- **The codisc bundle of a Legendrian is a Liouville hypersurface with skeleton the Legendrian.**
Let `ι : Λ → M` be a smooth embedding of a nonempty compact Riemannian manifold which is Legendrian
for `ker α`. There are an open subset `U` of `T^* Λ` containing the codisc bundle of some radius
`ε > 0`, and a smooth embedding `j : U → M` with `j(0_q) = ι q` for every `q ∈ Λ` and
`j^* α = -λ`, where `λ` is the Liouville form of `T^* Λ`, with the following properties. For every
`0 < c ≤ ε`, the image of the codisc bundle of radius `c` is a Liouville hypersurface of `ker α`,
with contact form `α`. The skeleton of the Liouville field `Z` of `j^* α` is mapped by `j` onto
`ι(Λ)`. -/
theorem exists_isLiouvilleHypersurface_codiscBundle [Nonempty Λ] [CompactSpace Λ]
    [RiemannianBundle (fun x : Λ ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : Λ ↦ TangentSpace I x)]
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I α.kerDistribution ι) :
    ∃ (U : Opens (CotangentBundle I Λ)) (j : SmoothEmbedding (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ U M)
      (ε : ℝ), 0 < ε ∧ {z : CotangentBundle I Λ | ‖z.snd‖ ≤ ε} ⊆ U ∧
      (∀ x : U, x.val.snd = 0 → j x = ι x.val.proj) ∧
      SmoothForm.mpullback j j.contMDiff α =
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (-CotangentBundle.liouvilleForm I Λ) ∧
      (∀ c, 0 < c → c ≤ ε → IsLiouvilleHypersurface α.kerDistribution α j {x | ‖x.val.snd‖ ≤ c}) ∧
      ∀ Z : (x : U) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x,
        RoughForm.interior Z
            (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (SmoothForm.mpullback j j.contMDiff α)).val =
          (SmoothForm.mpullback j j.contMDiff α).val → j '' liouvilleSkeleton Z = range ι := by
  have : T2Space Λ := ι.isEmbedding.t2Space
  have : FiniteDimensional ℝ E := .of_locallyCompact_manifold I (M := Λ)
  obtain ⟨U, j, hU0, hjι, hjα, hjW⟩ := ι.exists_mpullback_eq_neg_liouvilleForm hι
  obtain ⟨ε, hε, hεU⟩ := CotangentBundle.exists_pos_setOf_norm_snd_le_subset U.isOpen hU0
  refine ⟨U, j, ε, hε, hεU, hjι, hjα, fun c hc hcε ↦
    hjW {z | ‖z.snd‖ ≤ c} (Subset.trans (ofPred_subset_ofPred.2 fun _ hz ↦ hz.trans hcε) hεU)
      (CotangentBundle.isLiouvilleDomain_setOf_norm_snd_le hc), fun Z hZ ↦ ?_⟩
  rw [hjα, SmoothForm.mextDerivₗ_mpullback, map_neg,
    ← CotangentBundle.symplecticForm_eq_neg_mextDerivₗ (I := I) (M := Λ)] at hZ
  rw [CotangentBundle.liouvilleSkeleton_of_interior_eq_neg_liouvilleForm hZ]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (hjι x hx).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨⟨q, 0⟩, hU0 _ rfl⟩, rfl, hjι ⟨⟨q, 0⟩, hU0 _ rfl⟩ rfl⟩

end SmoothEmbedding

end TauCeti

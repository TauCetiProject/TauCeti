/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Interpolation.Distribution
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Contact.Gray.Isotropic.Distribution
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Contact structures agreeing to first order along an isotropic submanifold

Let `ξ₀` be a contact structure and `ξ₁` a smooth hyperplane field on a Hausdorff, second
countable, finite-dimensional manifold `M` without boundary, given by their hyperplanes alone, so
that the contact lines `TM ⧸ ξ₀` may be nontrivial, and let `i : Q → M` be a smooth embedding with
closed image which is isotropic for `ξ₀`. Suppose that `ξ₀` and `ξ₁` agree to first order along
`i(Q)`: their hyperplanes agree at every point `i q`, and so do their Levi forms, read in the common
contact line. Then there is a partial diffeomorphism `φ` fixing `i(Q)` and carrying `ξ₀` onto
`ξ₁`, which induces the identity on the contact lines along `i(Q)` and whose differential at every
point of `i(Q)` is the identity on the contact hyperplane
(`TauCeti.IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`).
Neither `Q` nor `M` need be compact. This is the version for contact structures of
`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_eq_smul`, which
needs global contact forms, and the correcting step of the isotropic neighbourhood theorem for
contact structures with nontrivial contact lines.

Near `i(Q)` the two hyperplane fields are joined by a smooth family `ξ_t` of contact structures
which, near every point `i q`, is cut out by one-forms whose values at `i q`, and whose exterior
derivatives there on `ξ₀ (i q)`, do not depend on the time
(`TauCeti.IsContMDiffDistribution.exists_isContactDistributionFamily_of_distributionLeviForm_eq`).
Gray's isotopy of this family, corrected along `i(Q)` by a contact flow
(`exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`, in the namespace
`TauCeti.IsContactDistributionFamily`), read in `M`, is the required map.

## Main results

* `TauCeti.IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`:
  a contact structure and a hyperplane field agreeing to first order along a closed isotropic
  submanifold are related near it by a partial diffeomorphism fixing it, with the identity as
  differential on the contact hyperplanes along it.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (the isotropic neighbourhood theorem).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Set TopologicalSpace Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Contact structures agreeing to first order along an isotropic submanifold, related with
identity differential on the contact hyperplanes.** Let `ξ₀` be a contact structure and `ξ₁` a
smooth hyperplane field on a Hausdorff, second countable, finite-dimensional manifold `M` without
boundary, given by their hyperplanes alone, and let `i : Q → M` be a smooth embedding with closed
image, isotropic for `ξ₀`. Suppose that `ξ₀` and `ξ₁` agree to first order along `i(Q)`: their
hyperplanes agree at every point `i q`, and so do their Levi forms, read in the common contact
line. Then there is a partial diffeomorphism `φ` of `M`, whose source and target contain `i(Q)`,
which fixes every point of `i(Q)`, whose differential carries `ξ₀` onto `ξ₁` at every point of its
source, and whose differential at `i q` induces the identity on the contact line
`T_{i q} M ⧸ ξ₀ (i q)` and is the identity on the contact hyperplane `ξ₀ (i q)`. Neither `Q` nor
`M` need be compact, and the contact lines may be nontrivial. -/
theorem IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace Q]
    [ChartedSpace H' Q] [IsManifold J ∞ Q] [SecondCountableTopology M]
    {ξ₀ ξ₁ : Π x : M, Submodule ℝ (TangentSpace I x)} (hξ₀ : IsContactDistribution I ∞ ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) (i : SmoothEmbedding J I ∞ Q M)
    (hi : IsClosed (range i)) (hiD : IsHorizontalMap J ξ₀ i) (hK : ∀ q, ξ₁ (i q) = ξ₀ (i q))
    (hL : ∀ q (u v : ξ₀ (i q)),
      distributionLeviForm ξ₁ (i q) (Submodule.inclusion (hK q).ge u)
          (Submodule.inclusion (hK q).ge v) =
        Submodule.factor (hK q).ge (distributionLeviForm ξ₀ (i q) u v)) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, (ξ₀ x).map (mfderiv I I φ x).toLinearMap = ξ₁ (φ x)) ∧
      (∀ q v, (ξ₀ (i q)).mkQ (mfderiv I I φ (i q) v) = (ξ₀ (i q)).mkQ v) ∧
      ∀ q, ∀ v ∈ ξ₀ (i q), mfderiv I I φ (i q) v = v := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨(Diffeomorph.refl I M ∞).toPartialDiffeomorph, fun x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x, fun q ↦ isEmptyElim (i q), fun x ↦ isEmptyElim x,
      fun q ↦ isEmptyElim (i q), fun q ↦ isEmptyElim (i q)⟩
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hE : 0 < finrank ℝ E := by
    have := hξ₀.finrank_sub_one_add_one
    omega
  -- The interpolating family of contact structures on a neighbourhood `W` of `i(Q)`.
  obtain ⟨W, hKW, ξ, hfam, h0, h1, -, hloc⟩ :=
    hξ₀.isContMDiffDistribution.exists_isContactDistributionFamily_of_distributionLeviForm_eq hξ₁
      (K := range i) (by rintro _ ⟨q, rfl⟩; exact hξ₀.bijective_distributionLeviForm (i q))
      (by rintro _ ⟨q, rfl⟩; exact hK q) (by rintro _ ⟨q, rfl⟩ u v; exact hL q u v) hE
  -- Write `i` as its corestriction `iW` to `W` followed by the inclusion of `W`.
  set iW := i.codRestrict W fun q ↦ hKW (mem_range_self q)
  have hloc' (q : Q) := hloc (iW q) ⟨q, (i.val_codRestrict_apply W _ q).symm⟩
  have hpre : Subtype.val ⁻¹' range i = range iW := i.preimage_val_range_eq_range_codRestrict W _
  rw [show (⇑i : Q → M) = Subtype.val ∘ iW from (SmoothEmbedding.val_comp_codRestrict i W _).symm]
    at hi hiD hpre ⊢
  simp only [Function.comp_apply]
  -- On `W`, Gray's isotopy of the family, corrected to the identity on `ξ₀` along `iW`. Near
  -- `iW q` the family is cut out by one-forms which do not move at `iW q`, with kernel `ξ₀ (iW q)`.
  have hξW : ξ 0 = fun y : W ↦ ξ₀ y := funext h0
  obtain ⟨φ, hsrc, -, hfix, hφ, hφi, hφd⟩ :=
    hfam.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self
      (hξW ▸ hξ₀.comp_subtypeVal (by simp) W) iW (hpre ▸ hi.preimage continuous_subtypeVal)
      (hξW ▸ isHorizontalMap_subtypeVal_comp_iff.1 hiD) fun q ↦ by
        obtain ⟨U, hqU, α, hα, hval, hd⟩ := hloc' q
        have hker := (SmoothForm.kerDistribution_eq_ker _ _).symm.trans ((hα 0 _ hqU).2.trans
          (h0 (iW q)))
        exact ⟨U, U.isOpen, hqU, α, fun _ ↦ 1, hα, fun u ↦ (hval u).trans (one_smul ℝ _).symm,
          fun u v hv w hw ↦ (hd u v (hker ▸ hv) w (hker ▸ hw)).trans (one_mul _).symm⟩
  -- Read `φ` in `M`; its statement about forms, not needed here, is taken with real coefficients.
  obtain ⟨Φ, hsrcΦ, htgtΦ, hfixΦ, hΦ⟩ :=
    exists_partialDiffeomorph_mpullback_apply_eq_of_opens.{_, _, _, 0} (W := W)
      (K := range (Subtype.val ∘ iW)) (by rintro _ ⟨q, rfl⟩; exact (iW q).property) φ
      (by rw [hpre]; exact hsrc) (by rw [hpre]; rintro _ ⟨q, rfl⟩; exact hfix q)
  -- Along `i(Q)` the differential of `Φ` is that of `φ`.
  have hΦi (q : Q) (v : TangentSpace I (iW q : M)) :
      mfderiv I I Φ (iW q) v = mfderiv I I φ (iW q) v := by
    obtain ⟨y, -, hy, -, hΦd, -⟩ := hΦ _ (hsrcΦ (mem_range_self q))
    obtain rfl : y = iW q := Subtype.ext hy
    exact hΦd v
  refine ⟨Φ, hsrcΦ, htgtΦ, fun q ↦ hfixΦ _ (mem_range_self q), fun x hx ↦ ?_,
    fun q v ↦ (congrArg _ (hΦi q v)).trans (h0 (iW q) ▸ hφi q v),
    fun q v hv ↦ (hΦi q v).trans (hφd q v ((h0 (iW q)).symm ▸ hv))⟩
  obtain ⟨y, hy, rfl, -, hΦd, hΦy⟩ := hΦ x hx
  rw [hΦy, ← h1, ← hφ y hy, ← h0]
  exact congrArg (Submodule.map · (ξ 0 y)) (LinearMap.ext hΦd)

end TauCeti

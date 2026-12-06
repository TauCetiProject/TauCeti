/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Isotropic.Neighborhood
public import TauCeti.Geometry.Contact.ConformalSymplecticNormal
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator
import TauCeti.Geometry.Contact.Coorientation
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.Distribution.Levi.Opens
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Isotropic neighbourhoods of a contact structure with trivial contact line

Let `D` be a contact structure on a manifold `M`, given by its hyperplanes alone, and let
`i : Q → M` be an embedding which is isotropic for `D`. The contact structure need not be
coorientable, so there may be no contact form with kernel `D` on all of `M`. Suppose that the
contact line `TM ⧸ D` is trivial along `Q`, in the form of a smooth choice of nonzero covectors
`σ q` annihilating `D (i q)`. Let `D'`, `j : Q → N` and `σ'` be data of the same kind.

The first-order data of the isotropic neighbourhood theorem are then a smooth field of linear maps
`C q : T_(i q) M → T_(j q) N` which maps the Levi orthogonal `(T_q Q)^⊥ ⊆ D (i q)` of the tangent
image of `i` (`TauCeti.leviOrthogonal`) into that of `j`, conformally for the Levi forms of `D` and
`D'` (`TauCeti.distributionLeviForm`) and the isomorphism of contact lines which is multiplication
by a smooth positive function `c` in the trivializations `σ` and `σ'`:

`σ'(L_D'(C v, C w)) = c q σ(L_D(v, w))`.

A lift to the Levi orthogonals of a conformally symplectic isomorphism of conformal symplectic
normal bundles over the identity of `Q` is such a `C`. An orientation-reversing identification of
the contact lines is covered by replacing `σ'` with `-σ'`.

This file proves the **isotropic neighbourhood theorem** in this setting
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_comap_mfderiv_of_isHorizontalMap`):
there is a partial diffeomorphism `φ` from a neighbourhood of `i(Q)` in `M` to `N` with
`φ ∘ i = j`, whose differential carries `D` onto `D'` at every point of its source, and which pulls
`σ' q` back to a positive multiple of `σ q` at `i q`, so that it induces the given identification
of contact lines along `Q` up to a positive factor. Neither compactness of `Q` nor closedness of
its images is assumed. As in the theorem for contact forms that it rests on, the map induced by `φ`
on conformal symplectic normal spaces is not claimed to be the one given by `C`.

The proof reduces to the theorem for contact forms
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isHorizontalMap`).
The trivialization `σ` gives a contact form `α` with kernel `D` on an open neighbourhood `W` of
`i(Q)` which is a positive multiple of `σ` along `i`
(`TauCeti.IsContactDistribution.exists_opens_isContactForm_pos_smul`). The factor is smooth: along
`i`, `α = k⁻¹ σ` for the function `k = σ(R_α)`, where `R_α` is the Reeb vector field of `α`, since
`α(R_α) = 1`. On `W` the Levi orthogonal of `i` is `{v | α(v) = 0, dα(di ·, v) = 0}`
(`TauCeti.mem_leviOrthogonal_iff_of_ker_eq`, `TauCeti.leviOrthogonal_comp_subtypeVal`), and `α`
carries the Levi form of `D` to `dα`. So `C` is conformal for `dα` and `dβ`, with factor
`c k / k'`, and the theorem for contact forms on `W` and `W'` gives `φ`, read in `M` and `N`
through the inclusions of `W` and `W'` (`PartialDiffeomorph.liftOpens`).

## Main results

* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_comap_mfderiv_of_isHorizontalMap`:
  the isotropic neighbourhood theorem for contact structures whose contact lines are trivial along
  the isotropic submanifold.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, which compares two contact structures
  after identifying their first-order data along the submanifold).
-/

public section

noncomputable section

open Bundle Set Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothEmbedding

variable {E E' H H' M Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- One side of the isotropic neighbourhood theorem: a contact form `α` defining `D` near the
image of an isotropic embedding `i`, read on an open neighbourhood `W` of that image, together with
the smooth positive function `k = σ(R_α)` with `α = k⁻¹ σ` along `i`, and the description of the
Levi orthogonal and of the Levi form of `D` along `i` by `α`. -/
private theorem exists_isContactForm_eq_inv_mul (hD : IsContactDistribution I ∞ D)
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsHorizontalMap J D i)
    {σ : Π q : Q, TangentSpace I (i q) →L[ℝ] ℝ}
    (hσ : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (i q) (σ q))
    (hσ₀ : ∀ q, σ q ≠ 0) (hσD : ∀ q, σ q ∈ CotangentBundle.annihilatorSpace I D (i q)) :
    ∃ (W : Opens M) (i' : SmoothEmbedding J I ∞ Q W) (α : SmoothForm I W ℝ 1) (k : Q → ℝ),
      Subtype.val ∘ i' = i ∧ IsHorizontalMap J α.kerDistribution i' ∧
      (∀ q, IsContactFormAt α.val (i' q)) ∧ (∀ y, RoughForm.ker α.val y = D y) ∧
      ContMDiff J 𝓘(ℝ) ∞ k ∧ (∀ q, 0 < k q) ∧
      (∀ q v, α.val (i' q) ![v] = (k q)⁻¹ * σ q v) ∧
      (∀ q v, (α.val (i' q) ![v] = 0 ∧
          ∀ t, mextDeriv α.val (i' q) ![mfderiv J I i' q t, v] = 0) ↔
        v ∈ leviOrthogonal J D (Subtype.val ∘ i') q) ∧
      ∀ q (v w : D (i' q)) (u : TangentSpace I (i' q)),
        (D (i' q)).mkQ u = distributionLeviForm D (i' q) v w →
          α.val (i' q) ![u] = mextDeriv α.val (i' q)
            ![(v : TangentSpace I (i' q : M)), (w : TangentSpace I (i' q : M))] := by
  obtain ⟨W, hiW, α, hαc, hαD, hασ⟩ :=
    hD.exists_opens_isContactForm_pos_smul i.isEmbedding.isInducing hσ.continuous hσ₀ hσD
  have hiW' (q : Q) : i q ∈ W := hiW ⟨q, rfl⟩
  set i' := i.codRestrict W hiW'
  have hi' : Subtype.val ∘ i' = i := i.val_comp_codRestrict W hiW'
  have hi'q (q : Q) : i' q = ⟨i q, hiW' q⟩ := Subtype.ext (i.val_codRestrict_apply W hiW' q)
  have hDW : IsContactDistribution I ∞ (fun y : W ↦ D y) := hD.comp_subtypeVal (by simp) W
  have hαD' (y : W) : RoughForm.ker α.val y = D y :=
    (SmoothForm.kerDistribution_eq_ker α y).symm.trans (congrFun hαD y)
  have hα (q : Q) : IsContactFormAt α.val (i' q) :=
    SmoothForm.isContactForm_iff_forall_isContactFormAt.1 hαc (i' q)
  -- `i'` is horizontal for the restriction of `D` to `W`, which is the kernel of `α`.
  have hi'D : IsHorizontalMap J (fun y : W ↦ D y) i' := isHorizontalMap_iff.2 fun q v ↦ by
    have h := hi.mfderiv_mem q v
    rw [← hi', Manifold.mfderiv_subtype_val_comp_apply] at h
    exact h
  -- The Reeb vector of `α` along `i`, read on the ambient manifold, is smooth.
  set k : Q → ℝ := fun q ↦ σ q (α.reebVectorField (i' q))
  have hR : ContMDiff J (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ (⟨i q, α.reebVectorField (i' q)⟩ : TangentBundle I M)) := fun q ↦ by
    have h := Manifold.contMDiffAt_tangentBundle_opens_iff.1
      (SmoothForm.contMDiff_reebVectorField_comp i'.contMDiff hα q)
    have he : (fun q ↦ (⟨(i' q : M), α.reebVectorField (i' q)⟩ : TangentBundle I M)) =
        fun q ↦ ⟨i q, α.reebVectorField (i' q)⟩ := funext fun q ↦ by rw [hi'q]
    rwa [he] at h
  -- Along `i`, `α` is the positive multiple `k⁻¹ σ` of `σ`, where `k = σ (R_α)`.
  have hαk (q : Q) : 0 < k q ∧ ∀ v, α.val (i' q) ![v] = (k q)⁻¹ * σ q v := by
    obtain ⟨c, hc, hce⟩ := hασ q (hiW' q)
    have hv (v : TangentSpace I (i q)) : α.val (i' q) ![v] = c * σ q v := by
      rw [hi'q]
      refine (SmoothForm.degreeOneEquiv_apply_apply_vec α ⟨i q, hiW' q⟩ v).symm.trans ?_
      rw [hce]; rfl
    have hk : k q = c⁻¹ := eq_inv_of_mul_eq_one_right
      ((hv _).symm.trans (SmoothForm.apply_reebVectorField_of_isContactFormAt (hα q)))
    exact ⟨hk ▸ inv_pos.2 hc, fun v ↦ by rw [hk, inv_inv]; exact hv v⟩
  refine ⟨W, i', α, k, hi', by rwa [hαD], hα, hαD', fun q ↦ ?_, fun q ↦ (hαk q).1,
    fun q ↦ (hαk q).2, fun q v ↦ ?_, fun q v w u hu ↦ ?_⟩
  · exact (hσ q).clm_bundle_apply_scalar (hR q)
  · exact (mem_leviOrthogonal_iff_of_ker_eq (hDW.isContMDiffDistribution.of_le (m := 1)
      (by simp)) hi'D (.of_forall hαD')).symm.trans (SetLike.ext_iff.1
        (leviOrthogonal_comp_subtypeVal hD.isContMDiffDistribution (by simp) W i' q) v)
  · obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.1
      (hDW.isContMDiffDistribution.of_le (n := ∞) (m := 1) (by simp)) (i' q)
    exact RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm hX (hU.mem_nhds hxU)
      (α.contMDiff.mdifferentiableAt (by simp)) (.of_forall fun y ↦ (hαD' y).ge)
      (hu.trans (distributionLeviForm_comp_subtypeVal hD.isContMDiffDistribution (by simp)
        (i' q) v w).symm)

end SmoothEmbedding

namespace SmoothEmbedding

variable {E E' F H H' G M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K ∞ N] [T2Space N] [SecondCountableTopology N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [Nonempty Q]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace K y)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [I.Boundaryless]
  [J.Boundaryless] [K.Boundaryless] [T2Space M] [SecondCountableTopology M] [T2Space N]
  [SecondCountableTopology N] [IsManifold J ∞ Q] [Nonempty Q] in
/-- A field of linear maps `C q : T_(i q) M → T_(j q) N`, smooth on the bundle pulled back along
`i`, stays smooth when `i` and `j` are read as maps `i'` and `j'` into open subsets `W` and `W'`. -/
private theorem contMDiff_pullback_codRestrict {W : Opens M} {W' : Opens N}
    (i : SmoothEmbedding J I ∞ Q M) (i' : SmoothEmbedding J I ∞ Q W) (hi' : Subtype.val ∘ i' = i)
    {j : Q → N} {j' : Q → W'} (hj' : Subtype.val ∘ j' = j)
    {C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N))) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
        (⟨j' p.proj, C p.proj p.snd⟩ : TangentBundle K W')) := by
  -- The identity of the common fibres, from the bundle pulled back along `i'` to that along `i`.
  have hid : ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, p.snd⟩ : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)))) := by
    refine (Bundle.Pullback.contMDiff_iff i i.contMDiff).2 ⟨contMDiff_proj _, fun p ↦ ?_⟩
    have h := Manifold.contMDiffAt_tangentBundle_opens_iff.1
      (Bundle.Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i' i'.contMDiff p)
    have he : (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
        (⟨(i' p.proj : M), p.snd⟩ : TangentBundle I M)) =
        fun p ↦ (⟨i p.proj, p.snd⟩ : TangentBundle I M) := funext fun p ↦ by
      rw [← congrFun hi' p.proj, Function.comp_apply]
    rw [he] at h
    exact h
  have he : (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
      (⟨(j' p.proj : N), C p.proj p.snd⟩ : TangentBundle K N)) =
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N)) ∘
        fun p ↦ (⟨p.proj, p.snd⟩ : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I))) :=
    funext fun p ↦ by rw [Function.comp_apply, ← congrFun hj' p.proj, Function.comp_apply]
  intro p
  refine Manifold.contMDiffAt_tangentBundle_opens_iff.2 ?_
  rw [he]
  exact (hC.comp hid) p

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [I.Boundaryless]
  [J.Boundaryless] [K.Boundaryless] [T2Space M] [SecondCountableTopology M] [T2Space N]
  [SecondCountableTopology N] [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] in
/-- A partial diffeomorphism `φ₀` between open subsets `W ⊆ M` and `W' ⊆ N`, pulling a contact
form `β` defining `D'` on `W'` back to positive multiples of a contact form `α` defining `D` on
`W`, carries `D` onto `D'` when read in `M` and `N`. If moreover `φ₀ ∘ i' = j'` and `α`, `β` are
positive multiples of `σ`, `σ'` along `i'`, `j'`, then it pulls `σ'` back to a positive multiple
of `σ` along `i`. -/
private theorem exists_partialDiffeomorph_of_opens {W : Opens M} {W' : Opens N}
    {i : Q → M} {i' : Q → W} (hi' : Subtype.val ∘ i' = i) {j : Q → N} {j' : Q → W'}
    (hj' : Subtype.val ∘ j' = j) {α : SmoothForm I W ℝ 1} {β : SmoothForm K W' ℝ 1}
    (hαD : ∀ y, RoughForm.ker α.val y = D y) (hβD : ∀ y, RoughForm.ker β.val y = D' y)
    {σ : Π q : Q, TangentSpace I (i q) →L[ℝ] ℝ} {σ' : Π q : Q, TangentSpace K (j q) →L[ℝ] ℝ}
    {k k' : Q → ℝ} (hk₀ : ∀ q, 0 < k q) (hk'₀ : ∀ q, 0 < k' q)
    (hαk : ∀ q v, α.val (i' q) ![v] = (k q)⁻¹ * σ q v)
    (hβk : ∀ q v, β.val (j' q) ![v] = (k' q)⁻¹ * σ' q v)
    (φ₀ : PartialDiffeomorph I K W W' ∞) (hsrc : range i' ⊆ φ₀.source) (hφi : ⇑φ₀ ∘ i' = j')
    (hφ : ∀ x ∈ φ₀.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ₀ β.val x = h • α.val x) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = j ∧
      (∀ x ∈ φ.source, D x = (D' (φ x)).comap (mfderiv I K φ x).toLinearMap) ∧
      ∀ q, ∃ a : ℝ, 0 < a ∧ ∀ v, σ' q (mfderiv I K φ (i q) v) = a * σ q v := by
  have hW : Nonempty W := ⟨i' (Classical.arbitrary Q)⟩
  have hW' : Nonempty W' := ⟨j' (Classical.arbitrary Q)⟩
  -- `φ₀` pulls `β` back to `h α` with `h > 0`.
  have hβα (y : W) (hy : y ∈ φ₀.source) : ∃ h : ℝ, 0 < h ∧ ∀ v,
      β.val (φ₀ y) ![mfderiv I K φ₀ y v] = h * α.val y ![v] := by
    obtain ⟨h, hh, hpb⟩ := hφ y hy
    exact ⟨h, hh, fun v ↦ ((TauCeti.mpullback_apply_one (⇑φ₀) β.val y v).symm.trans
      (DFunLike.congr_fun hpb ![v])).trans (smul_apply _ _ _)⟩
  refine ⟨φ₀.liftOpens hW hW', ?_, ?_, fun x hx ↦ ?_, fun q ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.liftOpens_source]
    exact ⟨i' q, hsrc ⟨q, rfl⟩, congrFun hi' q⟩
  · rw [← hi', ← hj', ← Function.comp_assoc, PartialDiffeomorph.liftOpens_comp_subtypeVal,
      Function.comp_assoc, hφi]
  · rw [PartialDiffeomorph.liftOpens_source] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h, hh, e⟩ := hβα y hy
    ext v
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      PartialDiffeomorph.mfderiv_liftOpens_apply_coe, PartialDiffeomorph.liftOpens_apply_coe,
      ← hαD y, ← hβD (φ₀ y)]
    refine RoughForm.mem_ker.trans (Iff.trans ?_ RoughForm.mem_ker.symm)
    exact ⟨fun h₀ ↦ (e v).trans (by rw [h₀, mul_zero]),
      fun h₀ ↦ (mul_eq_zero.1 ((e v).symm.trans h₀)).resolve_left hh.ne'⟩
  · obtain ⟨h, hh, e⟩ := hβα (i' q) (hsrc ⟨q, rfl⟩)
    refine ⟨k' q * h * (k q)⁻¹, by have := hk₀ q; have := hk'₀ q; positivity,
      fun (v : TangentSpace I (i' q)) ↦ ?_⟩
    -- Along `i`, the differential of the lift is that of `φ₀`, and `σ'` is `k' β` along `j`.
    have hd (x : M) (hx : (i' q : M) = x) (w : TangentSpace I x) :
        mfderiv I K (φ₀.liftOpens hW hW') x w = mfderiv I K φ₀ (i' q) w := by
      subst hx
      exact PartialDiffeomorph.mfderiv_liftOpens_apply_coe φ₀ hW hW' (i' q) w
    have hσβ (y : W') (hy : y = j' q) (w : TangentSpace K y) :
        σ' q w = k' q * β.val y ![w] := by
      subst hy
      rw [hβk, ← mul_assoc, mul_inv_cancel₀ (hk'₀ q).ne', one_mul]
    rw [hd (i q) (congrFun hi' q) v, hσβ (φ₀ (i' q)) (congrFun hφi q), e, hαk q v]
    ring

/-- **The isotropic neighbourhood theorem for contact structures with trivial contact lines.**
Let `D` and `D'` be contact structures on Hausdorff second-countable boundaryless manifolds `M` and
`N` of the same finite dimension, and let `i : Q → M` and `j : Q → N` be smooth embeddings of a
nonempty manifold, isotropic for `D` and `D'`. Suppose the contact lines are trivial along `Q`:
`σ q` and `σ' q` are nonzero covectors annihilating `D (i q)` and `D' (j q)`, smooth in `q`. Let
`C q : T_(i q) M → T_(j q) N` be linear maps, smooth on the pulled-back tangent bundle, which map
the Levi orthogonal of the tangent image of `i` into that of `j` and are conformal there for the
Levi forms read in these trivializations: `σ'(L_D'(C v, C w)) = c q σ(L_D(v, w))` for a smooth
positive function `c`. Then there is a partial diffeomorphism `φ` from `M` to `N`, whose source
contains `i(Q)`, with `φ ∘ i = j`, whose differential carries `D` onto `D'` at every point of its
source, and which pulls `σ' q` back to a positive multiple of `σ q` at `i q`. Neither `Q` nor `M`
need be compact, and `D` and `D'` need not be coorientable away from the images. -/
theorem exists_partialDiffeomorph_comp_eq_comap_mfderiv_of_isHorizontalMap
    (hD : IsContactDistribution I ∞ D) (hD' : IsContactDistribution K ∞ D')
    (i : SmoothEmbedding J I ∞ Q M) (j : SmoothEmbedding J K ∞ Q N)
    (hi : IsHorizontalMap J D i) (hj : IsHorizontalMap J D' j)
    (hdim : finrank ℝ E = finrank ℝ F)
    {σ : Π q : Q, TangentSpace I (i q) →L[ℝ] ℝ}
    (hσ : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (i q) (σ q))
    (hσ₀ : ∀ q, σ q ≠ 0) (hσD : ∀ q, σ q ∈ CotangentBundle.annihilatorSpace I D (i q))
    {σ' : Π q : Q, TangentSpace K (j q) →L[ℝ] ℝ}
    (hσ' : ContMDiff J (K.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun y : N ↦ TangentSpace K y →L[ℝ] ℝ) (j q) (σ' q))
    (hσ'₀ : ∀ q, σ' q ≠ 0) (hσ'D : ∀ q, σ' q ∈ CotangentBundle.annihilatorSpace K D' (j q))
    {c : Q → ℝ} (hc : ContMDiff J 𝓘(ℝ) ∞ c) (hc₀ : ∀ q, 0 < c q)
    {C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N)))
    (hCL : ∀ q, ∀ v ∈ leviOrthogonal J D i q, C q v ∈ leviOrthogonal J D' j q)
    (hCω : ∀ q (v w : D (i q)) (hv : C q v ∈ D' (j q)) (hw : C q w ∈ D' (j q))
      (u : TangentSpace I (i q)) (u' : TangentSpace K (j q)),
      (v : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      (w : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      (D (i q)).mkQ u = distributionLeviForm D (i q) v w →
      (D' (j q)).mkQ u' = distributionLeviForm D' (j q) ⟨C q v, hv⟩ ⟨C q w, hw⟩ →
        σ' q u' = c q * σ q u) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = j ∧
      (∀ x ∈ φ.source, D x = (D' (φ x)).comap (mfderiv I K φ x).toLinearMap) ∧
      ∀ q, ∃ a : ℝ, 0 < a ∧ ∀ v, σ' q (mfderiv I K φ (i q) v) = a * σ q v := by
  obtain ⟨W, i', α, k, hi', hi'α, hα, hαD, hk, hk₀, hαk, hαL, hαd⟩ :=
    exists_isContactForm_eq_inv_mul hD i hi hσ hσ₀ hσD
  obtain ⟨W', j', β, k', hj', hj'β, hβ, hβD, hk', hk'₀, hβk, hβL, hβd⟩ :=
    exists_isContactForm_eq_inv_mul hD' j hj hσ' hσ'₀ hσ'D
  rw [← hi'] at hCL hCω
  rw [← hj'] at hCL hCω
  -- `C` maps the Levi orthogonals of `α` to those of `β`, conformally with factor `c k / k'`.
  have hCL' (q : Q) (v : TangentSpace I (i' q)) (hv₀ : α.val (i' q) ![v] = 0)
      (hv₁ : ∀ t, mextDeriv α.val (i' q) ![mfderiv J I i' q t, v] = 0) :
      β.val (j' q) ![C q v] = 0 ∧ ∀ t, mextDeriv β.val (j' q) ![mfderiv J K j' q t, C q v] = 0 :=
    (hβL q (C q v)).2 (hCL q v ((hαL q v).1 ⟨hv₀, hv₁⟩))
  have hCω' (q : Q) (v w : TangentSpace I (i' q)) (hv₀ : α.val (i' q) ![v] = 0)
      (hv₁ : ∀ t, mextDeriv α.val (i' q) ![mfderiv J I i' q t, v] = 0)
      (hw₀ : α.val (i' q) ![w] = 0)
      (hw₁ : ∀ t, mextDeriv α.val (i' q) ![mfderiv J I i' q t, w] = 0) :
      mextDeriv β.val (j' q) ![C q v, C q w] =
        c q * k q / k' q * mextDeriv α.val (i' q) ![v, w] := by
    have hv := (hαL q v).1 ⟨hv₀, hv₁⟩
    have hw := (hαL q w).1 ⟨hw₀, hw₁⟩
    have hCv := leviOrthogonal_le (hCL q v hv)
    have hCw := leviOrthogonal_le (hCL q w hw)
    -- Representatives of the two Levi forms in the contact lines.
    obtain ⟨u, hu⟩ := (D ((Subtype.val ∘ i') q)).mkQ_surjective
      (distributionLeviForm D ((Subtype.val ∘ i') q) ⟨v, leviOrthogonal_le hv⟩
        ⟨w, leviOrthogonal_le hw⟩)
    obtain ⟨u', hu'⟩ := (D' ((Subtype.val ∘ j') q)).mkQ_surjective
      (distributionLeviForm D' ((Subtype.val ∘ j') q) ⟨C q v, hCv⟩ ⟨C q w, hCw⟩)
    have hσu : σ' q u' = c q * σ q u :=
      hCω q ⟨v, leviOrthogonal_le hv⟩ ⟨w, leviOrthogonal_le hw⟩ hCv hCw u u' hv hw hu hu'
    have hα' : mextDeriv α.val (i' q) ![v, w] = (k q)⁻¹ * σ q u :=
      (hαd q _ _ u hu).symm.trans (hαk q u)
    have hβ' : mextDeriv β.val (j' q) ![C q v, C q w] = (k' q)⁻¹ * σ' q u' :=
      (hβd q _ _ u' hu').symm.trans (hβk q u')
    rw [hα', hβ', hσu]
    field_simp [(hk₀ q).ne', (hk'₀ q).ne']
  obtain ⟨φ₀, hsrc, hφi, hφ⟩ :=
    exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isHorizontalMap i' j' hi'α hj'β hα hβ
      hdim ((hc.mul hk).div₀ hk' fun q ↦ (hk'₀ q).ne')
      (fun q ↦ div_pos (mul_pos (hc₀ q) (hk₀ q)) (hk'₀ q))
      (contMDiff_pullback_codRestrict i i' hi' hj' hC) hCL' hCω'
  exact exists_partialDiffeomorph_of_opens hi' hj' hαD hβD hk₀ hk'₀ hαk hβk φ₀ hsrc hφi hφ

end SmoothEmbedding

end TauCeti

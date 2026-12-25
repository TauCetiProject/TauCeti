/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Isotropic.Glue
public import TauCeti.Geometry.Contact.Isotropic.Neighborhood
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Isotropic neighbourhoods of contact structures

Let `D` and `D'` be contact structures on manifolds `M` and `N` of the same dimension, given by
their hyperplanes alone, and let `i : Q → M` and `j : Q → N` be embeddings which are isotropic for
`D` and `D'`. The contact lines `TM ⧸ D` and `TN ⧸ D'` may be nontrivial, even along `Q`, so there
need not be any contact form defining `D` near all of `i(Q)`.

The first-order data are a smooth field of linear maps `C q : T_(i q) M → T_(j q) N` which induces
injective maps `c q : T_(i q) M ⧸ D (i q) → T_(j q) N ⧸ D' (j q)` of contact lines, and which maps
the Levi orthogonal `(T_q Q)^⊥ ⊆ D (i q)` of the tangent image of `i` (`TauCeti.leviOrthogonal`)
into that of `j`, conformally for the line-valued Levi forms
(`TauCeti.distributionLeviForm`) and `c q`:

`L_D'(C v, C w) = c q (L_D(v, w))`  for `v, w ∈ (T_q Q)^⊥`.

This file proves the **isotropic neighbourhood theorem** in this setting
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isHorizontalMap`):
there is a partial diffeomorphism `φ` from a neighbourhood of `i(Q)` in `M` to `N` with
`φ ∘ i = j` whose differential carries `D` onto `D'` at every point of its source and which
induces `c q` on contact lines at each point `i q`. Neither compactness of `Q` nor closedness of its
images is assumed, and neither contact structure need be coorientable, even along `Q`.

**Local data from local contact forms.** By the gluing principle for isotropic germs
(`exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_local_leviOrthogonal`, in the namespace
`TauCeti.SmoothEmbedding`), it suffices to give, near every point of `Q`, admissible first-order
data `A q` which agree on the Levi orthogonal with one global field `B q`. Fix Riemannian metrics
`g_M` and `g_N`, and let `B q l = C s + dj_q (P l - P' (C s))`, where `s` is the `g_M`-normal part
of `l` along `i` and `P` and `P'` are the tangential parts along `i` and `j`. Near `q₀ ∈ Q` choose
one-forms `α` and `β` on `M` and `N` which are contact forms with kernels `D` and `D'` near `i q₀`
and `j q₀` (`TauCeti.IsContactDistribution.exists_smoothForm_ker_eq_isContactFormAt`), and
restrict `i` and `j` to the open set `U` of points of `Q` where they apply. Since `C` maps `D` into
`D'`, `β ∘ C = k α` along `U` for the smooth function `k = β(C R_α)`, where `R_α` is the Reeb
vector field of `α`, and `C` is conformal for `dα` and `dβ` on the Levi orthogonals, with factor
`k`. The ambient extension of the contact-form theorem
(`TauCeti.SmoothEmbedding.exists_ambientExtension_of_isHorizontalMap`) then gives data `A q` over
`U` with `A q ∘ di_q = dj_q`, `β ∘ A q = k α` and `dβ(A q ·, A q ·) = k dα` on `ker α`; read
through `α` and `β`, these say that `A q` induces `c q` on contact lines and carries the Levi form
of `D` to that of `D'` through `c q`. On the Levi orthogonal `A q` is `B q`, which involves neither
`α` nor `β`, so the local data agree there.

As the local data induce `c` on contact lines, so does `φ`, by the gluing principle.

**The conformal symplectic normal map.** When `i(Q)` is closed in `M` and `C` maps the tangent
image of `i` into that of `j`, as a lift of a map of conformal symplectic normal bundles does, `φ`
can moreover be chosen so that `dφ_(i q) v - C q v` lies in the tangent image of `j` for every `v`
in the Levi orthogonal of `i`
(`exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_add_of_isHorizontalMap`,
in the namespace `TauCeti.SmoothEmbedding`). So `φ` induces exactly the map
`(T_q Q)^⊥ ⧸ di_q(T_q Q) → (T_q Q)^⊥' ⧸ dj_q(T_q Q)` given by `C` on conformal symplectic normal
spaces, and not only a map homotopic to it, even when the contact lines are nontrivial along `Q`.
For a closed isotropic embedding the gluing principle gives the germ the differential `B q` on the
Levi orthogonal, through Gray's isotopy corrected to have identity differential on the contact
hyperplanes along `i(Q)`
(`TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`).
Writing `s = v - di_q (P v)` for the normal part of `v` and `C (di_q (P v)) = dj_q t'`, the value
`B q v = C s + dj_q (P v - P' (C s))` is `C q v + dj_q (P v - t' - P' (C s))`. For a point, whose
conformal symplectic normal space is the whole contact hyperplane, the corresponding statement is
the Darboux theorem with a prescribed conformally symplectic linear identification of contact
hyperplanes (`TauCeti.IsContactDistribution.exists_partialDiffeomorph_mkQ_mfderiv_eq`). For a
Legendrian `i` the conformal symplectic normal spaces vanish
(`TauCeti.isLegendrianImmersion_iff_forall_subsingleton_conformalSymplecticNormal`), and the
conclusion about them follows from `φ ∘ i = j`.

## Main results

* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isHorizontalMap`:
  the isotropic neighbourhood theorem for contact structures, with possibly nontrivial contact
  lines, inducing the prescribed map of contact lines.
* `exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_add_of_isHorizontalMap`,
  in the namespace `TauCeti.SmoothEmbedding`: for a closed isotropic embedding, the germ can be
  chosen to induce the map of conformal symplectic normal spaces given by `C` as well.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, which compares two contact structures
  after identifying their first-order data along the submanifold).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Bundle Set Function Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothEmbedding

variable {E E' F H H' G M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K ∞ N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace K y)}

/-! ### Restricting an embedding to an open subset of its source -/

section RestrictOpens

variable {α : SmoothForm I M ℝ 1} (i : SmoothEmbedding J I ∞ Q M) (U : Opens Q) (q : U)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The conditions describing the Levi orthogonal through a one-form `α` are the same for `i` and
for its restriction to an open subset of `Q`. -/
private theorem restrictOpens_leviOrthogonal_iff (v : TangentSpace I (i q)) :
    (α.val (i.restrictOpens U q) ![v] = 0 ∧
        ∀ t, mextDeriv α.val (i.restrictOpens U q) ![mfderiv J I (i.restrictOpens U) q t, v] = 0) ↔
      α.val (i q) ![v] = 0 ∧ ∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0 :=
  -- The binders range over `TangentSpace J q` and `TangentSpace J ↑q`, both the model space.
  Iff.of_eq <| i.apply_restrictOpens_mfderiv U q fun x L ↦
    α.val x ![v] = 0 ∧ ∀ t, mextDeriv α.val x ![L t, v] = 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The values of a one-form on the tangent image are the same for `i` and for its restriction to
an open subset of `Q`. -/
private theorem apply_mfderiv_restrictOpens (t : TangentSpace J q) :
    α.val (i.restrictOpens U q) ![mfderiv J I (i.restrictOpens U) q t] =
      α.val (i q) ![mfderiv J I i q t] :=
  i.apply_restrictOpens_mfderiv U q fun x L ↦ α.val x ![L t]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- If `i` is horizontal for `D` and `α` has kernel `D` along `i(U)`, the restriction of `i` to `U`
is horizontal for the kernel of `α`. -/
private theorem isHorizontalMap_kerDistribution_restrictOpens (hi : IsHorizontalMap J D i)
    (hα : ∀ q : U, RoughForm.ker α.val (i q) = D (i q)) :
    IsHorizontalMap J α.kerDistribution (i.restrictOpens U) :=
  isHorizontalMap_iff.2 fun q t ↦ SmoothForm.mem_kerDistribution.2 <|
    (apply_mfderiv_restrictOpens i U q t).trans <| RoughForm.mem_ker.1 <| by
      rw [hα q]
      exact hi.mfderiv_mem q t

omit [FiniteDimensional ℝ E'] in
/-- The Levi orthogonal of the tangent image of `i`, described through a one-form `α` defining `D`
near `i q` and the restriction of `i` to `U`. -/
private theorem mem_leviOrthogonal_iff_restrictOpens {k : ℕ} (hD : IsContMDiffDistribution I 1 k D)
    (hi : IsHorizontalMap J D i) (hα : ∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z)
    (v : TangentSpace I (i q)) :
    v ∈ leviOrthogonal J D i q ↔ α.val (i.restrictOpens U q) ![v] = 0 ∧
      ∀ t, mextDeriv α.val (i.restrictOpens U q) ![mfderiv J I (i.restrictOpens U) q t, v] = 0 :=
  (mem_leviOrthogonal_iff_of_ker_eq hD hi hα).trans (restrictOpens_leviOrthogonal_iff i U q v).symm

end RestrictOpens

/-! ### Local first-order data -/

section Local

variable [T2Space M] [T2Space N] (hD : IsContactDistribution I ∞ D)
  (hD' : IsContactDistribution K ∞ D') (i : SmoothEmbedding J I ∞ Q M)
  (j : SmoothEmbedding J K ∞ Q N)
  (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
  {C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
  (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
    (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
      (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N)))
  (hCc : ∀ q v, (D' (j q)).mkQ (C q v) = c q ((D (i q)).mkQ v))

omit [FiniteDimensional ℝ E'] in
include hD hD' hC hCc in
/-- **Local contact forms along `Q`.** Every point `q₀` of `Q` lies in an open set `U` over which
`D` and `D'` are defined near `i(U)` and `j(U)` by one-forms `α` and `β` that are contact forms
there, and `β ∘ C = k α` along `U` for a smooth function `k`. -/
private theorem exists_opens_contactForms (q₀ : Q) :
    ∃ (U : Opens Q) (α : SmoothForm I M ℝ 1) (β : SmoothForm K N ℝ 1) (k : U → ℝ), q₀ ∈ U ∧
      (∀ q : U, IsContactFormAt α.val (i q) ∧ ∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z) ∧
      (∀ q : U, IsContactFormAt β.val (j q) ∧ ∀ᶠ z in 𝓝 (j q), RoughForm.ker β.val z = D' z) ∧
      ContMDiff J 𝓘(ℝ) ∞ k ∧ ∀ (q : U) v, β.val (j q) ![C q v] = k q * α.val (i q) ![v] := by
  obtain ⟨W, hW, hxW, α, hα⟩ := hD.exists_smoothForm_ker_eq_isContactFormAt (i q₀)
  obtain ⟨W', hW', hyW', β, hβ⟩ := hD'.exists_smoothForm_ker_eq_isContactFormAt (j q₀)
  let U : Opens Q := ⟨i ⁻¹' W ∩ j ⁻¹' W',
    (hW.preimage i.contMDiff.continuous).inter (hW'.preimage j.contMDiff.continuous)⟩
  have hαU (q : U) :
      IsContactFormAt α.val (i q) ∧ ∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z :=
    ⟨(hα _ q.property.1).2,
      Filter.eventually_of_mem (hW.mem_nhds q.property.1) fun z hz ↦ (hα z hz).1⟩
  have hβU (q : U) :
      IsContactFormAt β.val (j q) ∧ ∀ᶠ z in 𝓝 (j q), RoughForm.ker β.val z = D' z :=
    ⟨(hβ _ q.property.2).2,
      Filter.eventually_of_mem (hW'.mem_nhds q.property.2) fun z hz ↦ (hβ z hz).1⟩
  -- `k = β(C R_α)` is smooth along `U`, since the Reeb vectors of `α` along `i` are.
  have hR := SmoothForm.contMDiff_reebVectorField_comp (α := α) (i.restrictOpens U).contMDiff
    fun q ↦ by rw [restrictOpens_apply]; exact (hαU q).1
  have hRs : ContMDiff J (J.prod 𝓘(ℝ, E)) ∞ (fun q : U ↦ (⟨q, α.reebVectorField
      (i.restrictOpens U q)⟩ : TotalSpace E ((i.restrictOpens U : U → M) *ᵖ (TangentSpace I)))) :=
    (Bundle.Pullback.contMDiff_iff _ (i.restrictOpens U).contMDiff).2 ⟨contMDiff_id, hR⟩
  have hCR := (Manifold.contMDiff_pullback_comp_subtypeVal i.contMDiff
    (i.restrictOpens U).contMDiff (coe_restrictOpens i U) (coe_restrictOpens j U) hC).comp hRs
  have hk : ContMDiff J 𝓘(ℝ) ∞ fun q : U ↦ SmoothForm.degreeOneEquiv β (j.restrictOpens U q)
      (C q (α.reebVectorField (i.restrictOpens U q))) := fun q ↦
    (SmoothForm.contMDiff_degreeOneEquiv_comp β (j.restrictOpens U).contMDiff
      q).clm_bundle_apply_scalar (hCR q)
  refine ⟨U, α, β, fun q ↦ β.val (j q) ![C q (α.reebVectorField (i q))], ⟨hxW, hyW'⟩, hαU, hβU,
    hk.congr fun q ↦ ?_, fun q v ↦ ?_⟩
  · -- The base points `i.restrictOpens U q = i q` and `j.restrictOpens U q = j q` agree only
    -- propositionally, so they are identified by congruence.
    exact (SmoothForm.degreeOneEquiv_apply_apply_vec β _ _).symm.trans
      (congrArg₂ (fun x y ↦ SmoothForm.degreeOneEquiv β y (C q (α.reebVectorField x)))
        (restrictOpens_apply i U q) (restrictOpens_apply j U q)).symm
  · -- `C q` maps `ker α = D` into `D' = ker β`, so `β ∘ C q` vanishes on `ker α`.
    have hCD (w) (hw : w ∈ D (i q)) : C q w ∈ D' (j q) := by
      simpa [(Submodule.Quotient.mk_eq_zero _).2 hw] using hCc q w
    have h := SmoothForm.apply_eq_apply_reebVectorField_mul_of_isContactFormAt (hαU q).1
      (φ := (RoughForm.evalL β.val (j q)).comp (C q)) (fun w hw ↦ by
        rw [ContinuousLinearMap.comp_apply, RoughForm.evalL_apply, ← RoughForm.mem_ker,
          (hβU q).2.self_of_nhds]
        exact hCD w ((hαU q).2.self_of_nhds ▸ RoughForm.mem_ker.2 hw)) v
    simpa only [ContinuousLinearMap.comp_apply, RoughForm.evalL_apply] using h

omit [T2Space M] [T2Space N] in
include hCc in
/-- **Admissible data from the ambient extension.** Let `q ∈ U`, let `α` and `β` define `D` and
`D'` near `i q` and `j q`, with `β ∘ C q = k α`. A linear map `A`, between the tangent spaces at
the points `i q` and `j q` read through the restrictions of `i` and `j` to `U`, which extends
`dj_q ∘ di_q⁻¹`, carries `β` to `k α` and `dβ` to `k dα` on `ker α`, and has the value
`C s + dj_q (P l - P' (C s))` on the Levi orthogonal, is admissible: it induces `c q` on contact
lines and carries the Levi form of `D` to that of `D'` through `c q`. -/
private theorem admissible_of_restrictOpens {k₁ k₂ : ℕ} (hD : IsContMDiffDistribution I 1 k₁ D)
    (hD' : IsContMDiffDistribution K 1 k₂ D')
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y)) {U : Opens Q}
    {α : SmoothForm I M ℝ 1} {β : SmoothForm K N ℝ 1} (q : U)
    (hα : ∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z)
    (hβ : ∀ᶠ z in 𝓝 (j q), RoughForm.ker β.val z = D' z) {k : ℝ}
    (hβC : ∀ v, β.val (j q) ![C q v] = k * α.val (i q) ![v])
    {A : TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hAi : A.comp (mfderiv J I (i.restrictOpens U) q) = mfderiv J K (j.restrictOpens U) q)
    (hAβ : ∀ v, β.val (j.restrictOpens U q) ![A v] = k * α.val (i.restrictOpens U q) ![v])
    (hAω : ∀ v w, α.val (i.restrictOpens U q) ![v] = 0 → α.val (i.restrictOpens U q) ![w] = 0 →
      mextDeriv β.val (j.restrictOpens U q) ![A v, A w] =
        k * mextDeriv α.val (i.restrictOpens U q) ![v, w])
    {C₀ : TangentSpace I (i.restrictOpens U q) →L[ℝ] TangentSpace K (j.restrictOpens U q)}
    (hC₀ : ∀ x, C₀ x = C q x)
    (hAL : ∀ v ∈ leviOrthogonal J D i q, A v = C₀ ((i.restrictOpens U).normalPart gM q v) +
      mfderiv J K (j.restrictOpens U) q ((i.restrictOpens U).tangentialPart gM q v) -
        mfderiv J K (j.restrictOpens U) q
          ((j.restrictOpens U).tangentialPart gN q (C₀ ((i.restrictOpens U).normalPart gM q v)))) :
    A.comp (mfderiv J I i q) = mfderiv J K j q ∧
      (∀ v, (D' (j q)).mkQ (A v) = c q ((D (i q)).mkQ v)) ∧
      (∀ (u v : D (i q)) (hu : A u ∈ D' (j q)) (hv : A v ∈ D' (j q)),
        distributionLeviForm D' (j q) ⟨A u, hu⟩ ⟨A v, hv⟩ =
          c q (distributionLeviForm D (i q) u v)) ∧
      ∀ v ∈ leviOrthogonal J D i q, A v = C q (i.normalPart gM q v) +
        mfderiv J K j q (i.tangentialPart gM q v) -
          mfderiv J K j q (j.tangentialPart gN q (C q (i.normalPart gM q v))) := by
  refine ⟨ContinuousLinearMap.ext fun t ↦ ?_, fun v ↦ ?_, fun u v hu hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h : A (mfderiv J I (i.restrictOpens U) q t) = mfderiv J K (j.restrictOpens U) q t :=
      DFunLike.congr_fun hAi t
    rw [mfderiv_restrictOpens_apply i U q t, mfderiv_restrictOpens_apply j U q t] at h
    exact h
  · rw [← hCc, RoughForm.mkQ_eq_mkQ_iff_of_ker_eq hβ.self_of_nhds, hβC]
    have h := hAβ v
    rw [restrictOpens_apply, restrictOpens_apply] at h
    exact h
  · refine (distributionLeviForm_eq_iff_mextDeriv_eq hD hD' hα hβ (hCc q) hβC u v ⟨_, hu⟩
      ⟨_, hv⟩).2 ?_
    have hα₀ (w : D (i q)) : α.val (i.restrictOpens U q) ![w.val] = 0 := by
      rw [restrictOpens_apply, ← RoughForm.mem_ker, hα.self_of_nhds]
      exact w.property
    have h := hAω u.val v.val (hα₀ u) (hα₀ v)
    rw [restrictOpens_apply, restrictOpens_apply] at h
    exact h
  · refine (hAL v hv).trans ?_
    -- The restricted normal and tangential parts and differentials are those of `i` and `j`.
    -- The vectors live in tangent spaces at the base points `i.restrictOpens U q = i q` and
    -- `j.restrictOpens U q = j q`, equal only propositionally, so the identity is assembled by
    -- congruence rather than by rewriting.
    have h₁ := normalPart_restrictOpens i gM U q v
    have h₂ := tangentialPart_restrictOpens i gM U q v
    have h₃ := tangentialPart_restrictOpens j gN U q (C q (i.normalPart gM q v))
    have h₄ := mfderiv_restrictOpens_apply j U q (i.tangentialPart gM q v)
    have h₅ := mfderiv_restrictOpens_apply j U q
      (j.tangentialPart gN q (C q (i.normalPart gM q v)))
    have h₆ := (congrArg C₀ h₁).trans (hC₀ _)
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·) h₆
      ((congrArg (mfderiv J K (j.restrictOpens U) q) h₂).trans h₄))
      ((congrArg (mfderiv J K (j.restrictOpens U) q)
        ((congrArg ((j.restrictOpens U).tangentialPart gN q) h₆).trans h₃)).trans h₅)

include hD hD' hC hCc in
/-- **Local first-order data.** Near every point of `Q` there are admissible first-order data,
smooth in tangent coordinates, which agree on the Levi orthogonal of the tangent image of `i` with
the field `C s + dj (P l - P' (C s))` built from `C` and the metrics `gM` and `gN`. -/
private theorem exists_local_data (hi : IsHorizontalMap J D i) (hj : IsHorizontalMap J D' j)
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))
    (hCL : ∀ q, ∀ v ∈ leviOrthogonal J D i q, C q v ∈ leviOrthogonal J D' j q)
    (hCω : ∀ q (v w : D (i q)) (hv : C q v ∈ D' (j q)) (hw : C q w ∈ D' (j q)),
      (v : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      (w : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      distributionLeviForm D' (j q) ⟨C q v, hv⟩ ⟨C q w, hw⟩ =
        c q (distributionLeviForm D (i q) v w)) (q₀ : Q) :
    ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧ ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q),
      (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i j A q) q) ∧
      ∀ q ∈ U, (A q).comp (mfderiv J I i q) = mfderiv J K j q ∧
        (∀ v, (D' (j q)).mkQ (A q v) = c q ((D (i q)).mkQ v)) ∧
        (∀ (u v : D (i q)) (hu : A q u ∈ D' (j q)) (hv : A q v ∈ D' (j q)),
          distributionLeviForm D' (j q) ⟨A q u, hu⟩ ⟨A q v, hv⟩ =
            c q (distributionLeviForm D (i q) u v)) ∧
        ∀ v ∈ leviOrthogonal J D i q, A q v = C q (i.normalPart gM q v) +
          mfderiv J K j q (i.tangentialPart gM q v) -
            mfderiv J K j q (j.tangentialPart gN q (C q (i.normalPart gM q v))) := by
  classical
  obtain ⟨U, α, β, k, hq₀, hα, hβ, hk, hβC⟩ := exists_opens_contactForms hD hD' i j c hC hCc q₀
  have hD₁ : IsContMDiffDistribution I 1 (finrank ℝ E - 1) D :=
    hD.isContMDiffDistribution.of_le (by simp)
  have hD'₁ : IsContMDiffDistribution K 1 (finrank ℝ F - 1) D' :=
    hD'.isContMDiffDistribution.of_le (by simp)
  have hLα (q : U) := mem_leviOrthogonal_iff_restrictOpens i U q hD₁ hi (hα q).2
  have hLβ (q : U) := mem_leviOrthogonal_iff_restrictOpens j U q hD'₁ hj (hβ q).2
  -- The ambient extension along the restrictions of `i` and `j` to `U`, for `α`, `β` and `k`.
  obtain ⟨A₀, hA₀s, hA₀i, hA₀β, hA₀ω, hA₀L⟩ := exists_ambientExtension_of_isHorizontalMap gM gN
    (i := i.restrictOpens U) (j := j.restrictOpens U) (C := fun q : U ↦ C q)
    (isHorizontalMap_kerDistribution_restrictOpens i U hi fun q ↦ (hα q).2.self_of_nhds)
    (isHorizontalMap_kerDistribution_restrictOpens j U hj fun q ↦ (hβ q).2.self_of_nhds)
    (fun q ↦ by rw [restrictOpens_apply]; exact (hα q).1)
    (fun q ↦ by rw [restrictOpens_apply]; exact (hβ q).1)
    (fun q v hv hv' ↦ (hLβ q _).1 (hCL q v ((hLα q v).2 ⟨hv, hv'⟩)))
    (fun q v w hv hv' hw hw' ↦ by
      have hvL := (hLα q v).2 ⟨hv, hv'⟩
      have hwL := (hLα q w).2 ⟨hw, hw'⟩
      rw [restrictOpens_apply, restrictOpens_apply]
      exact (distributionLeviForm_eq_iff_mextDeriv_eq hD₁ hD'₁ (hα q).2 (hβ q).2 (hCc q) (hβC q)
        ⟨v, leviOrthogonal_le hvL⟩ ⟨w, leviOrthogonal_le hwL⟩
        ⟨C q v, leviOrthogonal_le (hCL q v hvL)⟩ ⟨C q w, leviOrthogonal_le (hCL q w hwL)⟩).1
          (hCω q ⟨v, leviOrthogonal_le hvL⟩ ⟨w, leviOrthogonal_le hwL⟩ _ _ hvL hwL))
    hk (Manifold.contMDiff_pullback_comp_subtypeVal i.contMDiff (i.restrictOpens U).contMDiff
      (coe_restrictOpens i U) (coe_restrictOpens j U) hC)
  -- Extend the data on `U` by zero to all of `Q`.
  obtain ⟨A, hA⟩ : ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q),
      ∀ q : U, A q = A₀ q :=
    ⟨fun q ↦ if h : q ∈ U then A₀ ⟨q, h⟩ else 0, fun q ↦ dite_eq_left q.property⟩
  refine ⟨U, U.isOpen, hq₀, A, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · lift q to U using hq
    refine contMDiffAt_subtype_iff.1 ((hA₀s q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_))
    rw [Manifold.inTangentCoordinates_eq_inCoordinates_of_comp_subtypeVal (coe_restrictOpens i U)
      (coe_restrictOpens j U), ← hA x]
    -- `inTangentCoordinates` is by definition this `inCoordinates` expression.
    simp only [inTangentCoordinates]
  · lift q to U using hq
    rw [hA q]
    exact admissible_of_restrictOpens i j c hCc hD₁ hD'₁ gM gN q (hα q).2 (hβ q).2 (hβC q)
      (hA₀i q) (hA₀β q) (hA₀ω q) (C₀ := C q) (fun _ ↦ rfl)
      fun v hv ↦ hA₀L q v ((hLα q v).1 hv).1 ((hLα q v).1 hv).2

include hD hD' hC hCc in
/-- **Local first-order data agreeing with one field on the Levi orthogonal.** There is a field
`B` of linear maps `T_(i q) M → T_(j q) N` such that near every point of `Q` there are admissible
first-order data, smooth in tangent coordinates, which agree with `B` on the Levi orthogonal of the
tangent image of `i`. If `C` maps the tangent image of `i` into that of `j`, then `B q v - C q v`
lies in the tangent image of `j` for every `v`. -/
private theorem exists_local_data_eq_on_leviOrthogonal [SecondCountableTopology M]
    [SecondCountableTopology N] (hi : IsHorizontalMap J D i) (hj : IsHorizontalMap J D' j)
    (hCL : ∀ q, ∀ v ∈ leviOrthogonal J D i q, C q v ∈ leviOrthogonal J D' j q)
    (hCω : ∀ q (v w : D (i q)) (hv : C q v ∈ D' (j q)) (hw : C q w ∈ D' (j q)),
      (v : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      (w : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      distributionLeviForm D' (j q) ⟨C q v, hv⟩ ⟨C q w, hw⟩ =
        c q (distributionLeviForm D (i q) v w)) :
    ∃ B : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q),
      (∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
        ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q),
          (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i j A q) q) ∧
          ∀ q ∈ U, (A q).comp (mfderiv J I i q) = mfderiv J K j q ∧
            (∀ v, (D' (j q)).mkQ (A q v) = c q ((D (i q)).mkQ v)) ∧
            (∀ (u v : D (i q)) (hu : A q u ∈ D' (j q)) (hv : A q v ∈ D' (j q)),
              distributionLeviForm D' (j q) ⟨A q u, hu⟩ ⟨A q v, hv⟩ =
                c q (distributionLeviForm D (i q) u v)) ∧
            ∀ v ∈ leviOrthogonal J D i q, A q v = B q v) ∧
      ((∀ q t, ∃ t', C q (mfderiv J I i q t) = mfderiv J K j q t') →
        ∀ q v, ∃ t, B q v = C q v + mfderiv J K j q t) := by
  -- Auxiliary smooth Riemannian metrics on `M` and `N`.
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := K.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  obtain ⟨gN⟩ := nonempty_contMDiffRiemannianMetric (IB := K) (n := ⊤) (F := F)
    (E := fun y : N ↦ TangentSpace K y)
  -- The field `B` built from `C`.
  refine ⟨fun q ↦ (C q).comp (i.normalPart gM q) + (mfderiv J K j q).comp (i.tangentialPart gM q) -
    (mfderiv J K j q).comp ((j.tangentialPart gN q).comp ((C q).comp (i.normalPart gM q))),
    fun q₀ ↦ ?_, fun hCi q v ↦ ?_⟩
  · obtain ⟨U, hU, hq₀, A, hAs, hA⟩ := exists_local_data hD hD' i j c hC hCc hi hj gM gN hCL hCω q₀
    exact ⟨U, hU, hq₀, A, hAs, fun q hq ↦ ⟨(hA q hq).1, (hA q hq).2.1, (hA q hq).2.2.1,
      fun v hv ↦ ((hA q hq).2.2.2 v hv).trans (by simp)⟩⟩
  -- `B q v = C q v + dj (P v - t' - P' (C (v - di (P v))))`, where `C (di (P v)) = dj t'`.
  obtain ⟨t', ht'⟩ := hCi q (i.tangentialPart gM q v)
  have hn : C q (i.normalPart gM q v) = C q v - mfderiv J K j q t' := by
    rw [i.normalPart_apply, map_sub, ht']
  refine ⟨i.tangentialPart gM q v - t' - j.tangentialPart gN q (C q (i.normalPart gM q v)), ?_⟩
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  rw [hn]
  simp only [map_sub]
  abel

end Local

/-! ### The isotropic neighbourhood theorem -/

/-- **The isotropic neighbourhood theorem for contact structures.** Let `D` and `D'` be contact
structures on Hausdorff second-countable boundaryless manifolds `M` and `N` of the same finite
dimension, given by their hyperplanes alone, and let `i : Q → M` and `j : Q → N` be smooth
embeddings of a nonempty boundaryless manifold, isotropic for `D` and `D'`. Let
`C q : T_(i q) M → T_(j q) N` be linear maps, smooth on the pulled-back tangent bundle, which
induce injective maps `c q` of contact lines, `[C q v] = c q [v]`, map the Levi orthogonal of the
tangent image of `i` into that of `j`, and are conformal there for the Levi forms and `c q`:
`L_D'(C q v, C q w) = c q (L_D(v, w))`. Then there is a partial diffeomorphism `φ` from `M` to `N`
whose source contains `i(Q)`, with `φ ∘ i = j`, whose differential carries `D` onto `D'` at every
point of its source, and which induces `c` on contact lines along `i(Q)`:
`dφ_(i q) v = c q [v]` modulo `D' (j q)`. Neither `Q` nor `M` need be compact, and the contact
lines may be nontrivial along `Q`. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isHorizontalMap [I.Boundaryless]
    [J.Boundaryless] [K.Boundaryless] [T2Space M] [SecondCountableTopology M] [T2Space N]
    [SecondCountableTopology N] [Nonempty Q] (hD : IsContactDistribution I ∞ D)
    (hD' : IsContactDistribution K ∞ D') (i : SmoothEmbedding J I ∞ Q M)
    (j : SmoothEmbedding J K ∞ Q N) (hi : IsHorizontalMap J D i) (hj : IsHorizontalMap J D' j)
    (hdim : finrank ℝ E = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
    (hc : ∀ q, Injective (c q)) {C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N)))
    (hCc : ∀ q v, (D' (j q)).mkQ (C q v) = c q ((D (i q)).mkQ v))
    (hCL : ∀ q, ∀ v ∈ leviOrthogonal J D i q, C q v ∈ leviOrthogonal J D' j q)
    (hCω : ∀ q (v w : D (i q)) (hv : C q v ∈ D' (j q)) (hw : C q w ∈ D' (j q)),
      (v : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      (w : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      distributionLeviForm D' (j q) ⟨C q v, hv⟩ ⟨C q w, hw⟩ =
        c q (distributionLeviForm D (i q) v w)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = j ∧
      (∀ x ∈ φ.source, (D x).map (mfderiv I K φ x).toLinearMap = D' (φ x)) ∧
      ∀ q v, (D' (j q)).mkQ (mfderiv I K φ (i q) v) = c q ((D (i q)).mkQ v) := by
  -- Glue the local data, which agree on the Levi orthogonals with a field `B` built from `C`.
  obtain ⟨B, hloc, -⟩ := exists_local_data_eq_on_leviOrthogonal hD hD' i j c hC hCc hi hj hCL hCω
  exact i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_local_leviOrthogonal hD
    hD'.isContMDiffDistribution j.contMDiff hj j.isEmbedding.isInducing hdim c hc B hloc

/-- **The isotropic neighbourhood theorem for contact structures, realizing the conformal
symplectic normal map.** In the setting of
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isHorizontalMap`,
suppose moreover that `i(Q)` is closed in `M` and that `C q` maps the tangent image of `i` into that
of `j`, as every lift of a map of conformal symplectic normal bundles does. Then `φ` can moreover
be chosen so that `dφ_(i q) v - C q v` lies in the tangent image of `j` for every `v` in the Levi
orthogonal of the tangent image of `i`: it induces on the conformal symplectic normal spaces exactly
the map given by `C`, and not only a map homotopic to it. The contact lines may be nontrivial, even
along `Q`, and neither `Q` nor `M` need be compact. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_add_of_isHorizontalMap
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] [T2Space M] [SecondCountableTopology M]
    [T2Space N] [SecondCountableTopology N] [Nonempty Q] (hD : IsContactDistribution I ∞ D)
    (hD' : IsContactDistribution K ∞ D') (i : SmoothEmbedding J I ∞ Q M)
    (j : SmoothEmbedding J K ∞ Q N) (hic : IsClosed (range i)) (hi : IsHorizontalMap J D i)
    (hj : IsHorizontalMap J D' j) (hdim : finrank ℝ E = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
    (hc : ∀ q, Injective (c q)) {C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N)))
    (hCc : ∀ q v, (D' (j q)).mkQ (C q v) = c q ((D (i q)).mkQ v))
    (hCL : ∀ q, ∀ v ∈ leviOrthogonal J D i q, C q v ∈ leviOrthogonal J D' j q)
    (hCω : ∀ q (v w : D (i q)) (hv : C q v ∈ D' (j q)) (hw : C q w ∈ D' (j q)),
      (v : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      (w : TangentSpace I (i q)) ∈ leviOrthogonal J D i q →
      distributionLeviForm D' (j q) ⟨C q v, hv⟩ ⟨C q w, hw⟩ =
        c q (distributionLeviForm D (i q) v w))
    (hCi : ∀ q t, ∃ t', C q (mfderiv J I i q t) = mfderiv J K j q t') :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = j ∧
      (∀ x ∈ φ.source, (D x).map (mfderiv I K φ x).toLinearMap = D' (φ x)) ∧
      (∀ q v, (D' (j q)).mkQ (mfderiv I K φ (i q) v) = c q ((D (i q)).mkQ v)) ∧
      ∀ q, ∀ v ∈ leviOrthogonal J D i q,
        ∃ t, mfderiv I K φ (i q) v = C q v + mfderiv J K j q t := by
  -- Glue the local data, which agree on the Levi orthogonals with a field `B` built from `C`;
  -- along the closed image of `i` the germ has the differential `B` there, and `B q v - C q v` lies
  -- in the tangent image of `j`.
  obtain ⟨B, hloc, hB⟩ := exists_local_data_eq_on_leviOrthogonal hD hD' i j c hC hCc hi hj hCL hCω
  obtain ⟨φ, hsrc, hφi, hφD, hφc, hφd⟩ :=
    i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_of_local_leviOrthogonal hic
      hD hD'.isContMDiffDistribution j.contMDiff hj j.isEmbedding.isInducing hdim c hc B hloc
  refine ⟨φ, hsrc, hφi, hφD, hφc, fun q v hv ↦ ?_⟩
  obtain ⟨t, ht⟩ := hB hCi q v
  exact ⟨t, (hφd q v hv).trans ht⟩

end SmoothEmbedding

end TauCeti

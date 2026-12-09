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

A lift to the Levi orthogonals of a conformally symplectic isomorphism of conformal symplectic
normal bundles over the identity of `Q`, with respect to an isomorphism of contact lines, is such a
`C`. This file proves the **isotropic neighbourhood theorem** in this setting
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isHorizontalMap`):
there is a partial diffeomorphism `φ` from a neighbourhood of `i(Q)` in `M` to `N` with
`φ ∘ i = j` whose differential carries `D` onto `D'` at every point of its source. Neither
compactness of `Q` nor closedness of its images is assumed, and neither contact structure need be
coorientable, even along `Q`.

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

As in the gluing principle, the map induced by `φ` on contact lines and on conformal symplectic
normal spaces along `i(Q)` is not claimed to be `c` or the one given by `C`.

## Main results

* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isHorizontalMap`:
  the isotropic neighbourhood theorem for contact structures, with possibly nontrivial contact
  lines.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, which compares two contact structures
  after identifying their first-order data along the submanifold).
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

/-! ### Contact lines read through local contact forms -/

section Pointwise

variable {x : M} {y : N} {α : SmoothForm I M ℝ 1} {β : SmoothForm K N ℝ 1}

omit [FiniteDimensional ℝ F] in
/-- If `β` defines `D'` at `y`, two vectors have the same class in the contact line at `y` exactly
when `β` takes the same value on them. -/
private theorem mkQ_eq_mkQ_iff (hβD : RoughForm.ker β.val y = D' y) {a b : TangentSpace K y} :
    (D' y).mkQ a = (D' y).mkQ b ↔ β.val y ![a] = β.val y ![b] := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hβD, RoughForm.mem_ker,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, sub_eq_zero,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]

omit [FiniteDimensional ℝ F] in
/-- If contact forms `α` and `β` define `D` at `x` and `D'` at `y`, and `C` induces a map of
contact lines, then `β ∘ C` is the multiple `β(C R_α) α` of `α`, where `R_α` is the Reeb vector of
`α`. -/
private theorem apply_eq_mul_apply_reebVectorField (hα : IsContactFormAt α.val x)
    (hαD : RoughForm.ker α.val x = D x) (hβD : RoughForm.ker β.val y = D' y)
    {C : TangentSpace I x →L[ℝ] TangentSpace K y}
    {c : (TangentSpace I x ⧸ D x) →ₗ[ℝ] TangentSpace K y ⧸ D' y}
    (hCc : ∀ v, (D' y).mkQ (C v) = c ((D x).mkQ v)) (v : TangentSpace I x) :
    β.val y ![C v] = β.val y ![C (α.reebVectorField x)] * α.val x ![v] := by
  -- The projection of `v` along the Reeb vector lies in `D x`, which `C` maps into `D' y`.
  have hmem : α.reebProj x v ∈ D x :=
    hαD ▸ RoughForm.mem_ker.2 (SmoothForm.apply_reebProj_of_isContactFormAt hα v)
  have hd : β.val y ![C (α.reebProj x v)] = 0 := by
    have h := (mkQ_eq_mkQ_iff hβD (a := C (α.reebProj x v)) (b := 0)).1 (by
      rw [hCc, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hmem, map_zero, map_zero])
    rwa [← SmoothForm.degreeOneEquiv_apply_apply_vec β y 0, map_zero] at h
  conv_lhs => rw [← SmoothForm.reebProj_add_smul_reebVectorField (α := α) x v]
  rw [map_add, map_smul, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_add, map_smul,
    SmoothForm.degreeOneEquiv_apply_apply_vec, hd, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_eq_mul, zero_add, mul_comm]

/-- **Levi forms read through local contact forms.** Let `α` and `β` define the hyperplane fields
`D` and `D'` near `x` and `y`, and let `C` induce the map `c` of contact lines, so that
`β ∘ C = k α`. For `u, v ∈ D x` and `a, b ∈ D' y`, the line-valued identity
`L_D'(a, b) = c (L_D(u, v))` holds exactly when `dβ(a, b) = k dα(u, v)`. -/
private theorem distributionLeviForm_eq_iff {k₁ k₂ : ℕ} (hD : IsContMDiffDistribution I 1 k₁ D)
    (hD' : IsContMDiffDistribution K 1 k₂ D') (hαD : ∀ᶠ z in 𝓝 x, RoughForm.ker α.val z = D z)
    (hβD : ∀ᶠ z in 𝓝 y, RoughForm.ker β.val z = D' z)
    {C : TangentSpace I x →L[ℝ] TangentSpace K y}
    {c : (TangentSpace I x ⧸ D x) →ₗ[ℝ] TangentSpace K y ⧸ D' y}
    (hCc : ∀ v, (D' y).mkQ (C v) = c ((D x).mkQ v)) {k : ℝ}
    (hβC : ∀ v, β.val y ![C v] = k * α.val x ![v]) (u v : D x) (a b : D' y) :
    distributionLeviForm D' y a b = c (distributionLeviForm D x u v) ↔
      mextDeriv β.val y ![(a : TangentSpace K y), b] =
        k * mextDeriv α.val x ![(u : TangentSpace I x), v] := by
  -- Representatives of the two Levi forms, on which `α` and `β` are `dα` and `dβ`.
  obtain ⟨w, hw⟩ := (D x).mkQ_surjective (distributionLeviForm D x u v)
  obtain ⟨w', hw'⟩ := (D' y).mkQ_surjective (distributionLeviForm D' y a b)
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.1 hD x
  obtain ⟨U', hU', hyU', X', hX'⟩ := isContMDiffDistribution_iff.1 hD' y
  have hα := RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm hX (hU.mem_nhds hxU)
    (α.contMDiff.mdifferentiableAt (by simp)) (hαD.mono fun _ h ↦ h.ge) hw
  have hβ := RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm hX' (hU'.mem_nhds hyU')
    (β.contMDiff.mdifferentiableAt (by simp)) (hβD.mono fun _ h ↦ h.ge) hw'
  rw [← hw, ← hw', ← hCc, mkQ_eq_mkQ_iff hβD.self_of_nhds, hβC, ← hα, ← hβ]

end Pointwise

/-! ### Restricting an embedding to an open subset of its source -/

section RestrictOpens

variable {α : SmoothForm I M ℝ 1} (i : SmoothEmbedding J I ∞ Q M) (U : Opens Q) (q : U)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The conditions describing the Levi orthogonal through a one-form `α` are the same for `i` and
for its restriction to an open subset of `Q`. -/
private theorem restrictOpens_leviOrthogonal_iff (v : TangentSpace I (i q)) :
    (α.val (i.restrictOpens U q) ![v] = 0 ∧
        ∀ t, mextDeriv α.val (i.restrictOpens U q) ![mfderiv J I (i.restrictOpens U) q t, v] = 0) ↔
      α.val (i q) ![v] = 0 ∧ ∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0 := by
  -- The base points `i.restrictOpens U q = i q` agree only propositionally, so the point and the
  -- differential are generalized before being identified.
  have e (x : M) (hx : x = i q) (L : TangentSpace J q →L[ℝ] TangentSpace I x)
      (hL : ∀ t, L t = mfderiv J I i q t) :
      (α.val x ![v] = 0 ∧ ∀ t, mextDeriv α.val x ![L t, v] = 0) ↔
        α.val (i q) ![v] = 0 ∧ ∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0 := by
    subst hx
    simp only [hL]
    -- The binders range over `TangentSpace J q` and `TangentSpace J ↑q`, both the model space.
    exact Iff.rfl
  exact e _ (restrictOpens_apply i U q) _ (mfderiv_restrictOpens_apply i U q)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The values of a one-form on the tangent image are the same for `i` and for its restriction to
an open subset of `Q`. -/
private theorem apply_mfderiv_restrictOpens (t : TangentSpace J q) :
    α.val (i.restrictOpens U q) ![mfderiv J I (i.restrictOpens U) q t] =
      α.val (i q) ![mfderiv J I i q t] := by
  -- As above, the point and the differential are generalized before being identified.
  have e (x : M) (hx : x = i q) (L : TangentSpace J q →L[ℝ] TangentSpace I x)
      (hL : L t = mfderiv J I i q t) : α.val x ![L t] = α.val (i q) ![mfderiv J I i q t] := by
    subst hx
    rw [hL]
  exact e _ (restrictOpens_apply i U q) _ (mfderiv_restrictOpens_apply i U q t)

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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] in
/-- Tangent coordinates along the restrictions of `i` and `j` to an open subset of `Q` are the
coordinates along `i` and `j`. -/
private theorem inTangentCoordinates_restrictOpens (j : SmoothEmbedding J K ∞ Q N)
    (A : ∀ q : U, TangentSpace I (i.restrictOpens U q) →L[ℝ] TangentSpace K (j.restrictOpens U q))
    (x : U) :
    inTangentCoordinates I K (i.restrictOpens U) (j.restrictOpens U) A q x =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) F (TangentSpace K) (i q) (i x) (j q)
        (j x) (A x) := by
  -- The four base points agree only propositionally, so they are generalized first.
  have e (a b : M) (ha : a = i q) (hb : b = i x) (y z : N) (hy : y = j q) (hz : z = j x) :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) F (TangentSpace K) a b y z (A x) =
        ContinuousLinearMap.inCoordinates E (TangentSpace I) F (TangentSpace K) (i q) (i x) (j q)
          (j x) (A x) := by
    subst ha hb hy hz
    rfl
  exact e _ _ (restrictOpens_apply i U q) (restrictOpens_apply i U x) _ _
    (restrictOpens_apply j U q) (restrictOpens_apply j U x)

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
    -- propositionally, so they are generalized before being identified.
    have e (x : M) (hx : x = i q) (y : N) (hy : y = j q) :
        β.val (j q) ![C q (α.reebVectorField (i q))] =
          SmoothForm.degreeOneEquiv β y (C q (α.reebVectorField x)) := by
      subst hx hy
      exact (SmoothForm.degreeOneEquiv_apply_apply_vec β _ _).symm
    exact e _ (restrictOpens_apply i U q) _ (restrictOpens_apply j U q)
  · exact apply_eq_mul_apply_reebVectorField (hαU q).1 (hαU q).2.self_of_nhds
      (hβU q).2.self_of_nhds (hCc q) v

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
  · rw [← hCc, mkQ_eq_mkQ_iff hβ.self_of_nhds, hβC]
    have h := hAβ v
    rw [restrictOpens_apply, restrictOpens_apply] at h
    exact h
  · refine (distributionLeviForm_eq_iff hD hD' hα hβ (hCc q) hβC u v ⟨_, hu⟩ ⟨_, hv⟩).2 ?_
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
      exact (distributionLeviForm_eq_iff hD₁ hD'₁ (hα q).2 (hβ q).2 (hCc q) (hβC q)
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
    rw [inTangentCoordinates_restrictOpens, ← hA x]
    rfl
  · lift q to U using hq
    rw [hA q]
    exact admissible_of_restrictOpens i j c hCc hD₁ hD'₁ gM gN q (hα q).2 (hβ q).2 (hβC q)
      (hA₀i q) (hA₀β q) (hA₀ω q) (C₀ := C q) (fun _ ↦ rfl)
      fun v hv ↦ hA₀L q v ((hLα q v).1 hv).1 ((hLα q v).1 hv).2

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
point of its source. Neither `Q` nor `M` need be compact, and the contact lines may be nontrivial
along `Q`. -/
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
      ∀ x ∈ φ.source, (D x).map (mfderiv I K φ x).toLinearMap = D' (φ x) := by
  -- Auxiliary smooth Riemannian metrics on `M` and `N`.
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := K.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  obtain ⟨gN⟩ := nonempty_contMDiffRiemannianMetric (IB := K) (n := ⊤) (F := F)
    (E := fun y : N ↦ TangentSpace K y)
  -- Glue the local data, which agree on the Levi orthogonals with the field `B` built from `C`.
  refine i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_local_leviOrthogonal hD
    hD'.isContMDiffDistribution j.contMDiff hj j.isEmbedding.isInducing hdim c hc
    (fun q ↦ (C q).comp (i.normalPart gM q) + (mfderiv J K j q).comp (i.tangentialPart gM q) -
      (mfderiv J K j q).comp ((j.tangentialPart gN q).comp ((C q).comp (i.normalPart gM q))))
    fun q₀ ↦ ?_
  obtain ⟨U, hU, hq₀, A, hAs, hA⟩ := exists_local_data hD hD' i j c hC hCc hi hj gM gN hCL hCω q₀
  exact ⟨U, hU, hq₀, A, hAs, fun q hq ↦ ⟨(hA q hq).1, (hA q hq).2.1, (hA q hq).2.2.1,
    fun v hv ↦ ((hA q hq).2.2.2 v hv).trans (by simp)⟩⟩

end SmoothEmbedding

end TauCeti

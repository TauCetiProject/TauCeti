/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Interpolation.Distribution
public import TauCeti.Geometry.Contact.VectorField.PrescribedLinearization
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Geometry.Contact.Gray.Stationary
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.Distribution.Levi.Opens
import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint.Linearization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Gray's isotopy of contact structures along an isotropic submanifold, corrected to first order

Let `ξ_t` be a smooth family of contact structures on a Hausdorff, second countable,
finite-dimensional manifold `M` without boundary, given by their hyperplanes alone, so that the
contact lines `TM ⧸ ξ_t` may be nontrivial, and let `i : Q → M` be a smooth embedding with closed
image which is isotropic for `ξ_0`. Suppose that `ξ_t` does not move to first order along `i(Q)`:
near every point `i q`, `ξ_t` has a local defining family of contact forms whose value at `i q`, and
whose exterior derivative at `i q` on `ξ_0 (i q)`, do not depend on `t`. Gray's partial isotopy
(`TauCeti.IsContactDistributionFamily.grayPartialDiffeomorph`) then fixes `i(Q)` and carries `ξ_0`
onto `ξ_1`, but its differential along `i(Q)` need not be the identity on the contact hyperplanes.
This file corrects it so that it is
(`exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`, in the namespace
`TauCeti.IsContactDistributionFamily`). Neither `Q` nor `M` need be compact.

**The correcting flow.** Let `φ_{s,t}` be the flow of the Gray vector field `Y_t` of `ξ`, so that
Gray's partial isotopy is `Θ = φ_{0,1}`. The field `Y_t` vanishes along `i(Q)`, and its
linearization `Λ_t` at `i q`, read in a chart, takes values in `ξ_0 (i q)`, is symmetric for the
Levi form of `ξ_0` there, kills the tangent space of `Q`, and is jointly smooth in `t` and `q` in
tangent coordinates
(`TauCeti.contMDiffAt_inTangentCoordinates_neg_fderiv_mpullbackWithin_comp_of_forall_eq_zero`).
Let `P q` be projections of `T_{i q} M` onto `ξ_0 (i q)`, smooth in `q`: near each point the
projections along the Reeb field of a local defining form, glued by a partition of unity. Then the
family `L u = -Λ_{1-u} ∘ P` takes values in the Levi orthogonal of the tangent image of `i` and is
Levi-symmetric, so the contact flow with prescribed linearization
(`TauCeti.IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_eq`) gives a
partial diffeomorphism `Γ` fixing `i(Q)`, preserving `ξ_0`, inducing the identity on the contact
lines along `i(Q)`, with differential `A(1)` at `i q` for the solution of `A' = L A`, `A(0) = 1`.
That solution is `A(u) = dφ_{1,1-u} ∘ P + (1 - P)`, so on `ξ_0` the differential of `Γ` is that of
`φ_{1,0}`, the inverse of `dΘ`, and the composite `Θ ∘ Γ` has the identity as differential on the
contact hyperplanes along `i(Q)`.

Two hyperplane fields on `M` which agree to first order along `i(Q)`, with the first a contact
structure, are joined near `i(Q)` by such a family
(`TauCeti.IsContMDiffDistribution.exists_isContactDistributionFamily_of_distributionLeviForm_eq`),
which gives the same correction for them
(`exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`, in the namespace
`TauCeti.IsContactDistribution`). This is the correcting step of the isotropic neighbourhood
theorem for contact structures with nontrivial contact lines; its version for global contact forms
is `exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_eq_smul`, in the namespace
`TauCeti.SmoothForm`.

## Main results

* `exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`, in the namespace
  `TauCeti.IsContactDistributionFamily`: for a family of contact structures not moving to first
  order along a closed isotropic embedding, a partial diffeomorphism fixing the submanifold,
  carrying `ξ_0` onto `ξ_1`, with the identity as differential on the contact hyperplanes along the
  submanifold.
* `exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`, in the namespace
  `TauCeti.IsContactDistribution`: the same for a contact structure and a hyperplane field agreeing
  to first order along the submanifold.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (the isotropic neighbourhood theorem).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Set Filter TopologicalSpace Module
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ξ : ℝ → (x : M) → Submodule ℝ (TangentSpace I x)}

namespace IsContactDistributionFamily

/-! ### Gray's isotopy where a local defining family does not move to first order -/

section Stationary

variable (hξ : IsContactDistributionFamily ξ) {U : Opens M} {x : M} (hxU : x ∈ U)
  {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1} (hα : ∀ t, IsLocalContactFormFamily ξ U α t)
  (hx : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val
      ⟨x, hxU⟩ =
    (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val ⟨x, hxU⟩)
include hξ hα hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] hξ in
/-- Where a local defining family of `ξ` at all times does not move, neither does `ξ`. -/
private theorem eq_of_forall_apply_eq (u : ℝ) : ξ u x = ξ 0 x := by
  have h (t : ℝ) (v : TangentSpace I x) : v ∈ ξ t x ↔
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val ⟨x, hxU⟩
        ![v] = 0 :=
    ((hα t).mem_kerDistribution_iff (z := ⟨x, hxU⟩)).symm.trans SmoothForm.mem_kerDistribution
  ext v
  rw [h u v, h 0 v, hx u]

/-- **The linearization of the Gray vector field is local.** At a point `x` where a local defining
family of `ξ` at all times does not move, the linearization at `x` of the Gray vector field of `ξ`,
read in the preferred chart of `M`, is that of the Gray vector field of the family, read in the
preferred chart of its open set. -/
private theorem fderiv_mpullbackWithin_distributionGrayVectorField_eq (τ : ℝ) :
    (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) : E →L[ℝ] E) =
      fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I (⟨x, hxU⟩ : U)).symm
        (α.grayVectorField τ) (range I)) (extChartAt I (⟨x, hxU⟩ : U) ⟨x, hxU⟩) := by
  have hc (u : ℝ) := (hα u).isContactForm
  have hX := hξ.contMDiff_distributionGrayVectorField
  -- On `U`, the Gray vector field of `ξ` is the Gray vector field of `α`, at all times.
  have hZ : (fun u (z : U) ↦ distributionGrayVectorField ξ u z) = α.grayVectorField :=
    funext fun u ↦ funext fun z ↦ ((hα u).grayVectorField_eq_distributionGrayVectorField z).symm
  have hz := SmoothForm.grayVectorField_eq_zero_of_forall_apply_eq hc hx
  -- The differentials at `x` of the flows on `M` and on `U` agree at all times.
  have hd : (fun u ↦ (mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) τ u) x :
      E →L[ℝ] E)) = fun u ↦ mfderiv I I (timeDependentFlowOf α.grayVectorField τ u) ⟨x, hxU⟩ := by
    refine funext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hdom : ((τ, u), (⟨x, hxU⟩ : U)) ∈ timeDependentFlowDomain (I := I) (M := U)
        (fun u (z : U) ↦ distributionGrayVectorField ξ u z) := by
      rw [hZ]
      exact mem_timeDependentFlowDomain_of_forall_eq_zero hz τ u
    have h := mfderiv_timeDependentFlowOf_restrict_opens_apply (hX.of_le (by simp)) hdom v
    rwa [hZ] at h
  have h₁ := hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero (hX.of_le (by simp))
    (hξ.distributionGrayVectorField_eq_zero_of_forall_eq (eq_of_forall_apply_eq hxU hα hx)) τ
  rw [hd] at h₁
  exact h₁.unique (hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero
    ((SmoothForm.contMDiff_grayVectorField hc).of_le (by simp)) hz τ)

/-- **The linearization of the Gray vector field takes values in the contact hyperplane** at a point
where a local defining family of `ξ` at all times does not move. -/
private theorem fderiv_mpullbackWithin_distributionGrayVectorField_mem (τ : ℝ) (v : E) :
    fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
      (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) v ∈ ξ 0 x := by
  rw [fderiv_mpullbackWithin_distributionGrayVectorField_eq hξ hxU hα hx τ]
  exact (hα 0).mem_kerDistribution_iff.1 (SmoothForm.mem_kerDistribution.2
    (SmoothForm.apply_fderiv_mpullbackWithin_grayVectorField_of_forall_apply_eq_smul
      (fun u ↦ (hα u).isContactForm) (f := fun _ ↦ 1) (fun u ↦ (hx u).trans (one_smul ℝ _).symm)
      τ v))

/-- **The linearization of the Gray vector field is Levi-symmetric** at a point where a local
defining family of `ξ` at all times does not move, and neither do the exterior derivatives of its
slices on the contact hyperplane: `L_ξ(Λ a, b) = L_ξ(Λ b, a)` for `a` and `b` in `ξ_0`. -/
private theorem distributionLeviForm_fderiv_mpullbackWithin_comm
    (hD : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) (ξ 0))
    (hd : ∀ u, ∀ v ∈ ξ 0 x, ∀ w ∈ ξ 0 x,
      mextDeriv (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val
          ⟨x, hxU⟩ ![v, w] =
        mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
          ⟨x, hxU⟩ ![v, w])
    (τ : ℝ) (a b : ξ 0 x) :
    distributionLeviForm (ξ 0) x
        ⟨_, fderiv_mpullbackWithin_distributionGrayVectorField_mem hξ hxU hα hx τ a.val⟩ b =
      distributionLeviForm (ξ 0) x
        ⟨_, fderiv_mpullbackWithin_distributionGrayVectorField_mem hξ hxU hα hx τ b.val⟩ a := by
  have hker (v : TangentSpace I x) : v ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val ⟨x, hxU⟩ ↔
        v ∈ ξ 0 x :=
    RoughForm.mem_ker.trans (SmoothForm.mem_kerDistribution.symm.trans
      ((hα 0).mem_kerDistribution_iff (z := ⟨x, hxU⟩)))
  -- The linearization is infinitesimally symplectic for `dα_0` on `ξ_0`.
  have hsymp := SmoothForm.mextDeriv_fderiv_mpullbackWithin_grayVectorField_add_eq_zero
    (fun u ↦ (hα u).isContactForm) (f := fun _ ↦ 1) (fun u ↦ (hx u).trans (one_smul ℝ _).symm)
    (fun u v hv w hw ↦ (hd u v ((hker v).1 hv) w ((hker w).1 hw)).trans (one_mul _).symm) τ
    ((hker a).2 a.property) ((hker b).2 b.property)
  rw [← fderiv_mpullbackWithin_distributionGrayVectorField_eq hξ hxU hα hx τ] at hsymp
  -- On `U`, the Levi form of the restriction of `ξ_0` is read in `dα_0`; it is that of `ξ_0`.
  have hαD : ∀ᶠ z in 𝓝 (⟨x, hxU⟩ : U), RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val z =
        (ξ 0 z).comap (mfderiv I I (Subtype.val : U → M) z).toLinearMap := .of_forall fun z ↦ by
    rw [← SmoothForm.kerDistribution_eq_ker]
    exact (isLocalContactFormFamily_iff.1 (hα 0)).self_of_nhds.2 z
  have hDU := (hD.comap_mfderiv_subtypeVal U).of_le (m := 1) (by simp)
  set e := distributionOpensEquiv (ξ 0) (⟨x, hxU⟩ : U)
  have he (w : ξ 0 x) : (e.symm w).val = w.val :=
    coe_distributionOpensEquiv_symm_apply (D := ξ 0) (⟨x, hxU⟩ : U) w
  have h := (distributionLeviForm_eq_iff_mextDeriv_eq hDU hDU hαD hαD
    (C := ContinuousLinearMap.id ℝ _) (c := LinearMap.id) (fun _ ↦ rfl) (k := 1)
    (fun _ ↦ (one_mul _).symm)
    (e.symm ⟨_, fderiv_mpullbackWithin_distributionGrayVectorField_mem hξ hxU hα hx τ b.val⟩)
    (e.symm a)
    (e.symm ⟨_, fderiv_mpullbackWithin_distributionGrayVectorField_mem hξ hxU hα hx τ a.val⟩)
    (e.symm b)).2 (by
      simp only [he, one_mul]
      linarith [mextDeriv_apply_swap
        (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val ⟨x, hxU⟩
        (a : TangentSpace I x)
        (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) b.val)])
  have h' := congrArg (quotientOpensEquiv (ξ 0) (⟨x, hxU⟩ : U)) h
  rw [LinearMap.id_apply, ← distributionLeviForm_distributionOpensEquiv hD (by simp),
    ← distributionLeviForm_distributionOpensEquiv hD (by simp)] at h'
  have hee (w : ξ 0 x) : distributionOpensEquiv (ξ 0) (⟨x, hxU⟩ : U) (e.symm w) = w :=
    e.apply_symm_apply w
  simpa only [hee] using h'

end Stationary

/-! ### The generator of the correcting flow -/

section Generator

variable {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H' Q] [IsManifold J ∞ Q]

omit [I.Boundaryless] [J.Boundaryless] in
/-- **Smooth projections onto a contact structure along a map.** For a contact structure `D` and a
smooth map `i` from a Hausdorff σ-compact manifold, there are linear projections `P q` of
`T_{i q} M` onto `D (i q)`, smooth in `q` in tangent coordinates. Near each point they are the
projections along the Reeb vector field of a local contact form defining `D`, glued by a partition
of unity. -/
private theorem exists_projection [T2Space Q] [SigmaCompactSpace Q]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D)
    {i : Q → M} (hi : ContMDiff J I ∞ i) :
    ∃ P : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace I (i q),
      (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] E) ∞ (inTangentCoordinates I I i i P q) q) ∧
      ∀ q, (∀ v, P q v ∈ D (i q)) ∧ ∀ v ∈ D (i q), P q v = v := by
  refine exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local
    (S := fun q ↦ {P | (∀ v, P v ∈ D (i q)) ∧ ∀ v ∈ D (i q), P v = v}) (fun q ↦ ?_) fun q₀ ↦ ?_
  · rintro P ⟨hP₁, hP₂⟩ P' ⟨hP'₁, hP'₂⟩ a b - - hab
    refine ⟨fun v ↦ add_mem (Submodule.smul_mem _ a (hP₁ v)) (Submodule.smul_mem _ b (hP'₁ v)),
      fun v hv ↦ ?_⟩
    simp [hP₂ v hv, hP'₂ v hv, ← add_smul, hab]
  -- Near `i q₀`, the projections along the Reeb vector field of a local contact form.
  obtain ⟨W, hW, hxW, β, hβ⟩ := hD.exists_smoothForm_ker_eq_isContactFormAt (i q₀)
  let V : Opens Q := ⟨i ⁻¹' W, hW.preimage hi.continuous⟩
  refine ⟨V, V.isOpen, hxW, fun q ↦ β.reebProj (i q), fun q hq ↦ ?_,
    fun q hq ↦ ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩⟩
  · lift q to V using hq
    have h := SmoothForm.contMDiffAt_inTangentCoordinates_reebProj_comp
      (b := i ∘ (Subtype.val : V → Q)) (hi.comp contMDiff_subtypeVal)
      (fun y ↦ (hβ _ y.property).2) q
    refine contMDiffAt_subtype_iff.1 (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_))
    rw [Manifold.inTangentCoordinates_eq_inCoordinates_of_comp_subtypeVal rfl rfl]
    simp only [inTangentCoordinates, Function.comp_apply]
  · rw [← (hβ _ hq).1]
    exact RoughForm.mem_ker.2 (SmoothForm.apply_reebProj_of_isContactFormAt (hβ _ hq).2 v)
  · rw [← (hβ _ hq).1] at hv
    exact SmoothForm.reebProj_of_apply_eq_zero (RoughForm.mem_ker.1 hv)

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] in
/-- **Composing with a projection makes a Levi-symmetric map Levi-orthogonal.** Let `Λ` be an
endomorphism of `T_{i q} M` with values in `D (i q)`, Levi-symmetric on `D (i q)`, which kills the
tangent image of `i`, and let `P` be a projection onto `D (i q)`. Then `-Λ ∘ P`
takes values in the Levi orthogonal of the tangent image of `i`, and is Levi-symmetric on
`D (i q)`. -/
private theorem neg_comp_mem_leviOrthogonal_and_comm {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {i : Q → M} {q : Q}
    {Λ P : TangentSpace I (i q) →L[ℝ] TangentSpace I (i q)} (hΛD : ∀ v, Λ v ∈ D (i q))
    (hΛS : ∀ a b : D (i q),
      distributionLeviForm D (i q) ⟨Λ a, hΛD a⟩ b = distributionLeviForm D (i q) ⟨Λ b, hΛD b⟩ a)
    (hΛi : ∀ t, Λ (mfderiv J I i q t) = 0) (hPD : ∀ v, P v ∈ D (i q))
    (hP : ∀ v ∈ D (i q), P v = v) :
    ∃ hL : ∀ v, (-Λ).comp P v ∈ leviOrthogonal J D i q, ∀ a b : D (i q),
      distributionLeviForm D (i q) ⟨(-Λ).comp P a, leviOrthogonal_le (hL a)⟩ b =
        distributionLeviForm D (i q) ⟨(-Λ).comp P b, leviOrthogonal_le (hL b)⟩ a := by
  -- On `D (i q)`, `-Λ ∘ P` is `-Λ`.
  have hneg (a : D (i q)) (h : (-Λ).comp P a ∈ D (i q)) :
      (⟨(-Λ).comp P a, h⟩ : D (i q)) = -⟨Λ a, hΛD a⟩ :=
    Subtype.ext (by simp [hP a a.property])
  refine ⟨fun v ↦ mem_leviOrthogonal_iff.2 ⟨neg_mem (hΛD (P v)), fun w ⟨t, ht⟩ ↦ ?_⟩,
    fun a b ↦ ?_⟩
  · -- Pair with a tangent vector `w = d i_q t`, which `Λ` kills.
    have hw : (⟨Λ w, hΛD w⟩ : D (i q)) = 0 := Subtype.ext (by
      rw [ZeroMemClass.coe_zero, ← ht]
      exact hΛi t)
    have h := hΛS ⟨P v, hPD v⟩ w
    rw [hw, map_zero, LinearMap.zero_apply] at h
    have he : (⟨(-Λ).comp P v, neg_mem (hΛD (P v))⟩ : D (i q)) = -⟨Λ (P v), hΛD (P v)⟩ := rfl
    rw [he, map_neg, distributionLeviForm_swap, h, neg_zero, neg_zero]
  · rw [hneg, hneg, LinearMap.map_neg₂, LinearMap.map_neg₂, hΛS]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] in
/-- **The inverse of the linearized Gray isotopy solves the correcting equation on `ξ_0`.** At a
point `x` where `ξ` does not move, let `P` be a projection onto `ξ_0 x`. The solution of
`A' = L A`, `A(0) = 1`, for the generator `L u = -Λ_{1-u}(x) ∘ P`, where `Λ_τ(x)` is the
linearization of the Gray vector field at its zero `x`, agrees on `ξ_0 x` with the differential of
the Gray flow from `1` to `0`: it is `A u = dφ_{1,1-u}(x) ∘ P + (1 - P)`, as `dφ_{1,τ}(x)` preserves
`ξ_0 x`. -/
private theorem exists_hasDerivAt_neg_comp (hξ : IsContactDistributionFamily ξ) {x : M}
    (hx : ∀ u, ξ u x = ξ 0 x) {P : E →L[ℝ] E} (hPD : ∀ v, P v ∈ ξ 0 x)
    (hP : ∀ v ∈ ξ 0 x, P v = v) :
    ∃ A : ℝ → E →L[ℝ] E, (∀ u, HasDerivAt A
      (((-((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (distributionGrayVectorField ξ (1 - u)) (range I)) (extChartAt I x x) : E →L[ℝ] E) :
          TangentSpace I x →L[ℝ] TangentSpace I x)).comp P : E →L[ℝ] E).comp (A u)) u) ∧
      A 0 = 1 ∧ ∀ v ∈ ξ 0 x,
        A 1 v = mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 0) x v := by
  have hX := hξ.contMDiff_distributionGrayVectorField
  have hz := hξ.distributionGrayVectorField_eq_zero_of_forall_eq hx
  -- Name the linearizations and the linearized flow as operators on `E`.
  obtain ⟨K, hK⟩ : ∃ K : ℝ → E →L[ℝ] E, K = fun τ ↦ fderiv ℝ (VectorField.mpullbackWithin
      𝓘(ℝ, E) I (extChartAt I x).symm (distributionGrayVectorField ξ τ) (range I))
      (extChartAt I x x) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → E →L[ℝ] E,
      G = fun τ ↦ mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 τ) x :=
    ⟨_, rfl⟩
  have hGd (τ : ℝ) : HasDerivAt G ((K τ).comp (G τ)) τ := by
    subst hG hK
    exact hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero (hX.of_le (by simp)) hz 1 τ
  have hG₁ : G 1 = 1 := by
    subst hG
    exact mfderiv_timeDependentFlowOf_self _ 1 x
  -- `P` is a projection, and the differentials of the flow preserve its range `ξ_0 x`.
  have hGP (τ : ℝ) (w : E) : P (G τ (P w)) = G τ (P w) := by
    refine hP _ ?_
    have h := hξ.mfderiv_timeDependentFlowOf_mem (mem_timeDependentFlowDomain_of_forall_eq_zero hz
      1 τ) (v := P w) (by rw [hx 1]; exact hPD w)
    rw [timeDependentFlowOf_eq_self_of_forall_eq_zero (hX.of_le (by simp)) hz, hx τ] at h
    subst hG
    exact h
  refine ⟨fun u ↦ (G (1 - u)).comp P + (1 - P), fun u ↦ ?_, ?_, fun v hv ↦ ?_⟩
  · have hL : ((-((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (distributionGrayVectorField ξ (1 - u)) (range I)) (extChartAt I x x) : E →L[ℝ] E) :
          TangentSpace I x →L[ℝ] TangentSpace I x)).comp P : E →L[ℝ] E) = (-K (1 - u)).comp P := by
      -- The two sides differ only in reading the tangent space at `x` as the model space `E`.
      subst hK
      rfl
    rw [hL]
    exact (hGd (1 - u)).clm_comp_add_one_sub (fun w ↦ hP _ (hPD w)) (hGP (1 - u))
  · ext w
    simp [hG₁]
  · have key (w : E) (hw : P w = w) : ((G (1 - 1)).comp P + (1 - P)) w = G 0 w := by
      rw [sub_self]
      simp [hw]
    subst hG
    exact key v (hP v hv)

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [TopologicalSpace Q] [IsManifold J ∞ Q] in
/-- Composing Gray's partial isotopy `Θ = φ_{0,1}` with a contactomorphism `Γ` of `ξ_0` which fixes
`i(Q)`, induces the identity on the contact lines along it, and whose differential at `i q` agrees
on `ξ_0` with that of the flow `φ_{1,0}`, gives a partial diffeomorphism carrying `ξ_0` onto `ξ_1`
with the same properties, and with identity differential on `ξ_0` along `i(Q)`. -/
private theorem exists_trans_grayPartialDiffeomorph (hξ : IsContactDistributionFamily ξ)
    {i : Q → M} (hK : ∀ q u, ξ u (i q) = ξ 0 (i q))
    (hΘi : ∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I (hξ.grayPartialDiffeomorph 0 1) (i q) v) =
      (ξ 0 (i q)).mkQ v)
    {Γ : PartialDiffeomorph I I M M ∞} (hΓs : range i ⊆ Γ.source) (hΓt : range i ⊆ Γ.target)
    (hΓfix : ∀ q, Γ (i q) = i q)
    (hΓ : ∀ x ∈ Γ.source, (ξ 0 x).map (mfderiv I I Γ x).toLinearMap = ξ 0 (Γ x))
    (hΓi : ∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I Γ (i q) v) = (ξ 0 (i q)).mkQ v)
    (hΓd : ∀ q, ∀ v ∈ ξ 0 (i q), mfderiv I I Γ (i q) v =
      mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 0) (i q) v) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, (ξ 0 x).map (mfderiv I I φ x).toLinearMap = ξ 1 (φ x)) ∧
      (∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I φ (i q) v) = (ξ 0 (i q)).mkQ v) ∧
      ∀ q, ∀ v ∈ ξ 0 (i q), mfderiv I I φ (i q) v = v := by
  set Θ := hξ.grayPartialDiffeomorph 0 1
  have hΘs (q : Q) : i q ∈ Θ.source := hξ.mem_grayPartialDiffeomorph_source (hK q) 0 1
  have hΘfix (q : Q) : Θ (i q) = i q := hξ.grayPartialDiffeomorph_apply_eq_self (hK q) 0 1
  have hsrc (q : Q) : i q ∈ (Γ.trans Θ).source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hΓs (mem_range_self q), by rw [mem_preimage, hΓfix]; exact hΘs q⟩
  -- At `Γ (i q) = i q`, the differential of `Θ` is that at `i q`.
  have hΘd (q : Q) (y : M) (hy : y = i q) (w : TangentSpace I y) :
      mfderiv I I Θ y w = mfderiv I I Θ (i q) w := by
    subst hy
    rfl
  refine ⟨Γ.trans Θ, ?_, ?_, fun q ↦ ?_, fun x hx ↦ ?_, fun q v ↦ ?_, fun q v hv ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hsrc q
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.trans_target]
    have hsymm : Θ.symm (i q) = i q := by
      conv_lhs => rw [← hΘfix q]
      exact Θ.left_inv (hΘs q)
    exact ⟨hξ.mem_grayPartialDiffeomorph_target (hK q) 0 1,
      by rw [mem_preimage, hsymm]; exact hΓt (mem_range_self q)⟩
  · rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hΓfix, hΘfix]
  · have hx' := hx
    rw [PartialDiffeomorph.trans_source] at hx'
    rw [PartialDiffeomorph.mfderiv_trans Γ Θ (by simp) hx, ContinuousLinearMap.toLinearMap_comp]
    exact (Submodule.map_comp _ _ _).trans ((congrArg _ (hΓ x hx'.1)).trans
      (hξ.map_mfderiv_grayPartialDiffeomorph hx'.2))
  · rw [PartialDiffeomorph.mfderiv_trans Γ Θ (by simp) (hsrc q)]
    exact (congrArg (ξ 0 (i q)).mkQ (hΘd q _ (hΓfix q) _)).trans ((hΘi q _).trans (hΓi q v))
  · -- At `i q`, the differential is `dφ_{0,1} ∘ dφ_{1,0} = dφ_{1,1} = 1` on `ξ_0`.
    rw [PartialDiffeomorph.mfderiv_trans Γ Θ (by simp) (hsrc q)]
    have h := mfderiv_timeDependentFlowOf_eq_comp_of_forall_eq_zero
      (hξ.contMDiff_distributionGrayVectorField.of_le (by simp))
      (hξ.distributionGrayVectorField_eq_zero_of_forall_eq (hK q)) 1 0 1
    rw [mfderiv_timeDependentFlowOf_self] at h
    have hΘ : mfderiv I I Θ (i q) =
        mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 0 1) (i q) := by
      rw [hξ.coe_grayPartialDiffeomorph]
    exact (hΘd q _ (hΓfix q) _).trans ((congrArg (fun T ↦ T (mfderiv I I Γ (i q) v)) hΘ).trans
      ((congrArg
      (mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 0 1) (i q))
        (hΓd q v hv)).trans (congrArg (fun T ↦ T v) h).symm))

end Generator

/-- **Gray's isotopy along an isotropic submanifold, corrected to the identity on the contact
hyperplanes.** Let `ξ_t` be a smooth family of contact structures on a Hausdorff, second
countable, finite-dimensional manifold `M` without boundary, with `ξ_0` a contact structure, and
let `i : Q → M` be a smooth embedding with closed image, isotropic for `ξ_0`. Suppose that near
every point `i q` the hyperplanes `ξ_t` have, at all times, a local defining family of contact forms
whose value at `i q` does not depend on the time, and whose exterior derivatives at `i q` do not
depend on the time on the contact hyperplane `ξ_0 (i q)`. Then there is a partial diffeomorphism
`φ` of `M`, whose source and target contain `i(Q)`, which fixes every point of `i(Q)`, whose
differential carries `ξ_0` onto `ξ_1` at every point of its source, and whose differential at
`i q` induces the identity on the contact line `T_{i q} M ⧸ ξ_0 (i q)` and is the identity on the
contact hyperplane `ξ_0 (i q)`. Neither `Q` nor `M` need be compact, and the contact lines may be
nontrivial. -/
theorem exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace Q]
    [ChartedSpace H' Q] [IsManifold J ∞ Q] [SecondCountableTopology M]
    (hξ : IsContactDistributionFamily ξ) (hD : IsContactDistribution I ∞ (ξ 0))
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i)) (hiD : IsHorizontalMap J (ξ 0) i)
    (hloc : ∀ q, ∃ U : Opens M, ∃ hU : i q ∈ U,
      ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1, (∀ t, IsLocalContactFormFamily ξ U α t) ∧
        (∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val
            ⟨i q, hU⟩ =
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
            ⟨i q, hU⟩) ∧
        ∀ u, ∀ v ∈ ξ 0 (i q), ∀ w ∈ ξ 0 (i q),
          mextDeriv (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val
              ⟨i q, hU⟩ ![v, w] =
            mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id)
              α).val ⟨i q, hU⟩ ![v, w]) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, (ξ 0 x).map (mfderiv I I φ x).toLinearMap = ξ 1 (φ x)) ∧
      (∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I φ (i q) v) = (ξ 0 (i q)).mkQ v) ∧
      ∀ q, ∀ v ∈ ξ 0 (i q), mfderiv I I φ (i q) v = v := by
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional J
  choose U hU α hα hval hd using hloc
  have hK (q : Q) := eq_of_forall_apply_eq (hU q) (hα q) (hval q)
  have hX := hξ.contMDiff_distributionGrayVectorField
  have hz (u : ℝ) (q : Q) := hξ.distributionGrayVectorField_eq_zero_of_forall_eq (hK q) u
  -- The linearization `Λ τ q` of the Gray vector field at `i q` takes values in `ξ_0`, is
  -- Levi-symmetric on it, and kills the tangent space of `Q`; so `L u q = -Λ (1 - u) q ∘ P q` is
  -- admissible for a projection `P` onto `ξ_0`.
  obtain ⟨P, hPs, hP⟩ := exists_projection hD i.contMDiff
  have hL (u : ℝ) (q : Q) := neg_comp_mem_leviOrthogonal_and_comm
    (fderiv_mpullbackWithin_distributionGrayVectorField_mem hξ (hU q) (hα q) (hval q) (1 - u))
    (distributionLeviForm_fderiv_mpullbackWithin_comm hξ (hU q) (hα q) (hval q)
      hD.isContMDiffDistribution (hd q) (1 - u))
    (fun t ↦ fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero (hX.of_le (by simp))
      (i.contMDiff.mdifferentiableAt (by simp)) hz (1 - u) t) (hP q).1 (hP q).2
  choose hLD hLS using hL
  -- The contact flow with linearization `L` along `i(Q)`, followed by Gray's partial isotopy.
  obtain ⟨Γ, hΓs, hΓt, hΓfix, hΓ, hΓi, hΓd⟩ :=
    hD.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_eq i hi hiD _
      (contMDiffAt_inTangentCoordinates_neg_fderiv_mpullbackWithin_comp_of_forall_eq_zero hX
        i.contMDiff hz hPs) hLD hLS 0 1
  refine exists_trans_grayPartialDiffeomorph hξ hK
    (fun q v ↦ hξ.mkQ_mfderiv_grayPartialDiffeomorph (hU q) (hα q) (hval q) 0 1 v) hΓs hΓt hΓfix
    hΓ hΓi fun q v hv ↦ ?_
  obtain ⟨A, hA, hA₀, hA₁⟩ := exists_hasDerivAt_neg_comp hξ (hK q) (hP q).1 (hP q).2
  rw [hΓd q A hA hA₀]
  exact hA₁ v hv

end IsContactDistributionFamily

/-! ### Hyperplane fields agreeing to first order along an isotropic submanifold -/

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
  -- On `W`, Gray's isotopy of the family, corrected to the identity on `ξ₀` along `iW`.
  obtain ⟨φ, hsrc, -, hfix, hφ, hφi, hφd⟩ :=
    hfam.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self
      ((funext h0).symm ▸ hξ₀.comp_subtypeVal (by simp) W) iW
      (hpre ▸ hi.preimage continuous_subtypeVal)
      (isHorizontalMap_iff.2 fun q t ↦ by
        have h := hiD.mfderiv_mem q t
        rw [Manifold.mfderiv_subtype_val_comp_apply] at h
        rw [h0]
        exact h)
      fun q ↦ by
        obtain ⟨U, hU, α, hα, hval, hd⟩ := hloc' q
        exact ⟨U, hU, α, hα, hval, fun u v hv w hw ↦ hd u v (h0 _ ▸ hv) w (h0 _ ▸ hw)⟩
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

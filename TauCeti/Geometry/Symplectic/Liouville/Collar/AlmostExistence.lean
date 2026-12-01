/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.Basic
public import TauCeti.Geometry.Symplectic.Liouville.ClosedCharacteristic
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Symplectic.Liouville.ContactType

/-!
# From almost existence to a closed Reeb orbit on a hypersurface of contact type

Let `σ` be a nondegenerate two-form on `M` and `ι : S → M` a hypersurface, with a vector field `Z`
which near the hypersurface is the Liouville field of a primitive `α` of `σ`: `dα = σ` and
`ι_Z σ = α` on an open set `U`, so that `L_Z σ = σ` there
(`TauCeti.mlieDerivForm_apply_eq_self_of_eventually_interior_eq`). Nothing is assumed of `Z` away
from `U`, and its maximal flow `φ` need not be complete. Suppose that for some `ε > 0` the flow
sweeps out the levels of a function `F` near `0`: `φₜ(ι s)` is defined and lies in `U` with
`F(φₜ(ι s)) = t` for `|t| < ε`, and every point with `|F| < ε` is of this form. In other words,
the levels `F⁻¹(t)`, `|t| < ε`, are the hypersurfaces `φₜ(Σ)` swept out of `Σ = ι(S)` by the
Liouville flow, and near `Σ` the function `F` is the time coordinate of the Liouville collar
`(t, s) ↦ φₜ(ι s)` of `Σ`.

**The contact-type step** of Hofer and Zehnder turns almost existence into existence on `Σ`: if
the level `F⁻¹(0) = Σ` has the contractible almost existence property in `M`, then it carries a
closed characteristic contractible in `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_of_apply_flowOf_eq`).
Indeed the flow translates `F` across the band `|F| < ε`, and on this band `φₜ^* σ = eᵗ σ`, so
`φₜ` carries the characteristic foliation of `F⁻¹(t')` onto that of `F⁻¹(t' + t)`; a closed
characteristic on a nearby level, contractible in `M`, is flowed back to `Σ` along a homotopy
(`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_of_mlieDerivForm_eq`).
Only the Liouville identity on the band enters, not a global or complete Liouville field.

When `ι` is an injective immersion of a compact manifold of one dimension less, the field `Z` is
transverse to `Σ`, since `dF(Z) = 1` along it while `F` vanishes on `Σ`. So `ι^* α` is a contact
form and its Reeb vector field spans the characteristic line field of `Σ`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isMIntegralCurve_reebVectorField_comp_eq`). The
closed characteristic is therefore a closed Reeb orbit of `ι^* α` whose loop `ι ∘ γ`, run at
another speed, is contractible in `M`
(`exists_isMIntegralCurve_reebVectorField_of_hasContractibleAlmostExistence` in
`TauCeti.SmoothTwoForm.IsNondegenerate`).

This is how almost existence for the hypersurfaces near a hypersurface of contact type in a
cotangent bundle gives a contractible closed Reeb orbit on the hypersurface itself, in the
remark of Barraud, Damian, Humilière and Oancea before their Corollary E. It reaches only the
contact form `ι^* α` of the given Liouville field; other contact forms with the same kernel are
reached through Liouville graphs
(`TauCeti.IsLiouvilleDomain.exists_isMIntegralCurve_reebVectorField_of_kerDistribution_eq`).

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_of_apply_flowOf_eq`:
  almost existence gives a contractible closed characteristic on a hypersurface whose
  neighbouring levels are swept out of it by a field that is Liouville there.
* `exists_isMIntegralCurve_reebVectorField_of_hasContractibleAlmostExistence` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`: on a compact hypersurface with a Liouville field
  defined near it, almost existence gives a closed Reeb orbit of the restricted primitive,
  contractible in the ambient manifold.

## References

* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Section 4.2 (existence of closed characteristics on hypersurfaces of contact type from the
  almost existence theorem).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, the remark before Corollary E.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {σ : SmoothTwoForm I M} {Z : (x : M) → TangentSpace I x} {F : M → ℝ} {S : Type*} {ι : S → M}
  {ε : ℝ}

omit [FiniteDimensional ℝ E] in
/-- On the band `|F| < ε` swept out of `ι` by the flow, with `F(φₜ(ι s)) = t`, the flow translates
`F`: whenever `F x` and `F x + t` lie in the band, `φₜ x` is defined and `F(φₜ x) = F x + t`. -/
private theorem mem_flowDomain_and_apply_flowOf_eq_add (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hFι : ∀ s, ∀ t ∈ Ioo (-ε) ε, (t, ι s) ∈ flowDomain Z ∧ F (flowOf Z t (ι s)) = t)
    (hFlev : ∀ x, F x ∈ Ioo (-ε) ε → ∃ s, flowOf Z (F x) (ι s) = x) {x : M} {t : ℝ}
    (hx : F x ∈ Ioo (-ε) ε) (hxt : F x + t ∈ Ioo (-ε) ε) :
    (t, x) ∈ flowDomain Z ∧ F (flowOf Z t x) = F x + t := by
  obtain ⟨s, hs⟩ := hFlev x hx
  have ha := (hFι s _ hx).1
  have hd : (t, flowOf Z (F x) (ι s)) ∈ flowDomain Z :=
    (mem_flowDomain_flowOf_iff hZ ha).2 (hFι s _ hxt).1
  have hadd := (flowOf_add hZ ha hd).2
  rw [hs] at hd hadd
  exact ⟨hd, by rw [hadd, (hFι s _ hxt).2]⟩

namespace IsNondegenerate

/-- **The contact-type step.** Let `σ` be a nondegenerate two-form and `Z` a `C¹` vector field, not
necessarily complete, with maximal flow `φ`. Suppose that for some `ε > 0` the flow sweeps out the
levels of `F` near `0` from `ι`: for `|t| < ε`, `φₜ(ι s)` is defined, `F(φₜ(ι s)) = t` and
`L_Z σ = σ` there, and every point with `|F| < ε` is of this form. Let `F` be differentiable on
this band. If the level `F⁻¹(0)`, the image of `ι`, has the contractible almost existence property
in `M`, then it carries a closed characteristic contractible in `M`. -/
theorem hasContractibleClosedCharacteristic_of_apply_flowOf_eq (hσ : σ.IsNondegenerate)
    (hZ : ContMDiff I I.tangent 1 (T% Z)) (hε : 0 < ε)
    (hZσ : ∀ s, ∀ t ∈ Ioo (-ε) ε,
      mlieDerivForm Z σ.val (flowOf Z t (ι s)) = σ.val (flowOf Z t (ι s)))
    (hFι : ∀ s, ∀ t ∈ Ioo (-ε) ε, (t, ι s) ∈ flowDomain Z ∧ F (flowOf Z t (ι s)) = t)
    (hFlev : ∀ x, F x ∈ Ioo (-ε) ε → ∃ s, flowOf Z (F x) (ι s) = x)
    (hF : ∀ x, F x ∈ Ioo (-ε) ε → MDifferentiableAt I 𝓘(ℝ) F x)
    (h : σ.HasContractibleAlmostExistence univ F 0) :
    σ.HasContractibleClosedCharacteristic univ F 0 := by
  have hband : Ioo (0 - ε) (0 + ε) = Ioo (-ε) ε := by rw [zero_sub, zero_add]
  refine hσ.hasContractibleClosedCharacteristic_of_mlieDerivForm_eq hZ hε (fun x hx ↦ ?_)
    (fun x hx ↦ hF x (hband ▸ hx))
    (fun x t hx hxt ↦ mem_flowDomain_and_apply_flowOf_eq_add hZ hFι hFlev (hband ▸ hx)
      (hband ▸ hxt))
    (fun _ _ _ _ _ ↦ mem_univ _) h
  rw [hband] at hx
  obtain ⟨s, hs⟩ := hFlev x hx
  exact hs ▸ hZσ s _ hx

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [BoundarylessManifold J S] [CompactSpace S]

omit [IsManifold J ∞ S] [CompactSpace S] [BoundarylessManifold J S] in
/-- A hypersurface `ι` from which the flow of `Z` sweeps out the levels of a `C¹` function `F` near
`0` is the regular level `F⁻¹(0)`, transverse to `Z`: the tangent images of `ι` are the kernels of
`dF`, and `dF(Z) = 1` along `ι`. -/
private theorem range_mfderiv_eq_ker_and_mvfderiv_apply_eq_one
    (hZ : ContMDiff I I.tangent 1 (T% Z)) (hιs : ∀ s, Injective (mfderiv J I ι s))
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) (hε : 0 < ε)
    (hFι : ∀ s, ∀ t ∈ Ioo (-ε) ε, (t, ι s) ∈ flowDomain Z ∧ F (flowOf Z t (ι s)) = t)
    (hFlev : ∀ x, F x ∈ Ioo (-ε) ε → ∃ s, flowOf Z (F x) (ι s) = x)
    (hF : ContMDiff I 𝓘(ℝ) 1 F) (s : S) :
    (mfderiv J I ι s).range = (mvfderiv I F (ι s)).ker ∧ mvfderiv I F (ι s) (Z (ι s)) = 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hFι0 (s : S) : F (ι s) = 0 := by simpa [flowOf_zero] using (hFι s 0 h0).2
  have hreg : IsRegularValue I 𝓘(ℝ) F 0 :=
    isRegularValue_of_apply_flowOf_eq_add hZ (a := -ε) (b := ε)
      (fun x _ ↦ (hF x).mdifferentiableAt one_ne_zero)
      (fun x t hx hxt ↦ (mem_flowDomain_and_apply_flowOf_eq_add hZ hFι hFlev hx hxt).2) h0
  refine ⟨?_, mvfderiv_apply_eq_one_of_eventually_apply_flowOf_eq_add hZ
    ((hF _).mdifferentiableAt one_ne_zero) ?_⟩
  · rw [ker_mvfderiv]
    exact (hreg.isRegularPoint (hFι0 s)).range_mfderiv_eq_ker_mfderiv
      (Eventually.of_forall hFι0) (hιs s) (by simpa using hdim)
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with t ht
    rw [hFι0, zero_add]
    exact (hFι s t ht).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- On an open set where `dα = σ` and `ι_Z σ = α`, the form `σ` is closed and `Z` is a Liouville
field of it. -/
private theorem mlieDerivForm_apply_eq_self_of_mem {α : SmoothForm I M ℝ 1}
    (hZ : ContMDiff I I.tangent 1 (T% Z)) {U : Set M} (hU : IsOpen U)
    (hdα : ∀ x ∈ U, mextDeriv α.val x = σ.val x)
    (hZα : ∀ x ∈ U, RoughForm.interior Z σ.val x = α.val x) {x : M} (hx : x ∈ U) :
    mlieDerivForm Z σ.val x = σ.val x := by
  have hdσ : mextDeriv σ.val x = 0 := by
    rw [← mextDeriv_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hx) hdα),
      SmoothForm.mextDeriv_mextDeriv, Pi.zero_apply]
  exact mlieDerivForm_apply_eq_self_of_eventually_interior_eq (σ.mdifferentiable x)
    (hZ.mdifferentiable one_ne_zero x) hdσ (hdα x hx) (eventually_of_mem (hU.mem_nhds hx) hZα)

/-- **The contact-type step, with a closed Reeb orbit.** Let `σ` be a nondegenerate two-form, and
`ι : S → M` a smooth injective immersion of a compact manifold of one dimension less. Let `Z` be a
`C¹` vector field which on an open set `U` is the Liouville field of a primitive `α` of `σ`:
`dα = σ` and `ι_Z σ = α` on `U`. Suppose that for some `ε > 0` the maximal flow `φ` of `Z` sweeps
out the levels of a `C²` function `F` near `0` from `ι` inside `U`: for `|t| < ε`, `φₜ(ι s)` is
defined, lies in `U` and has `F(φₜ(ι s)) = t`, and every point with `|F| < ε` is of this form.

If the level `F⁻¹(0)`, the image of `ι`, has the contractible almost existence property in `M`,
then the contact form `ι^* α` has a closed Reeb orbit `γ` whose loop `ι ∘ γ` on the hypersurface,
run at another speed, is contractible in `M`. -/
theorem exists_isMIntegralCurve_reebVectorField_of_hasContractibleAlmostExistence
    (hσ : σ.IsNondegenerate) {α : SmoothForm I M ℝ 1} (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hι : ContMDiff J I ∞ ι) (hιi : Injective ι) (hιs : ∀ s, Injective (mfderiv J I ι s))
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) {U : Set M} (hU : IsOpen U)
    (hdα : ∀ x ∈ U, mextDeriv α.val x = σ.val x)
    (hZα : ∀ x ∈ U, RoughForm.interior Z σ.val x = α.val x) (hε : 0 < ε)
    (hFι : ∀ s, ∀ t ∈ Ioo (-ε) ε,
      (t, ι s) ∈ flowDomain Z ∧ flowOf Z t (ι s) ∈ U ∧ F (flowOf Z t (ι s)) = t)
    (hFlev : ∀ x, F x ∈ Ioo (-ε) ε → ∃ s, flowOf Z (F x) (ι s) = x)
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (h : σ.HasContractibleAlmostExistence univ F 0) :
    ∃ γ : ℝ → S, IsMIntegralCurve γ (SmoothForm.mpullback ι hι α).reebVectorField ∧
      (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧ ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
        ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t)) := by
  have hFι' (s : S) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      (t, ι s) ∈ flowDomain Z ∧ F (flowOf Z t (ι s)) = t :=
    ⟨(hFι s t ht).1, (hFι s t ht).2.2⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hιU (s : S) : ι s ∈ U := by simpa [flowOf_zero] using (hFι s 0 h0).2.1
  -- The level `F⁻¹(0)` carries a closed characteristic `δ` contractible in `M`.
  have hcc := hσ.hasContractibleClosedCharacteristic_of_apply_flowOf_eq hZ hε
    (fun s t ht ↦ mlieDerivForm_apply_eq_self_of_mem hZ hU hdα hZα (hFι s t ht).2.1) hFι' hFlev
    (fun x _ ↦ (hF x).mdifferentiableAt (by simp)) h
  -- The tangent images of `ι` are the kernels of `dF`, and `Z` is transverse to them. So `ι^* α`
  -- and `ι^* (-α)` are contact forms, with `d(-α) = -σ` along `ι`.
  have hKZ := range_mfderiv_eq_ker_and_mvfderiv_apply_eq_one hZ hιs hdim hε hFι' hFlev
    (hF.of_le (by norm_num))
  have hα : (SmoothForm.mpullback ι hι α).IsContactForm :=
    hσ.isContactForm_mpullback_of_interior_eq hι hιs hdim (fun s ↦ hdα _ (hιU s))
      (z := fun s ↦ Z (ι s)) (fun s hz ↦ one_ne_zero (by
        rwa [(hKZ s).1, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, (hKZ s).2] at hz))
      fun s v ↦ by
        simpa only [RoughForm.interior_apply] using congrArg (fun a ↦ a ![v]) (hZα _ (hιU s))
  have hαneg : (SmoothForm.mpullback ι hι (-α)).IsContactForm :=
    (SmoothForm.isContactForm_mpullback_neg_iff hι α).2 hα
  have hdθ (s : S) : mextDeriv (-α).val (ι s) = -σ.val (ι s) := by
    rw [NegMemClass.coe_neg, mextDeriv_neg, Pi.neg_apply, hdα _ (hιU s)]
  -- The closed characteristic starts on the image of `ι`, so it is a closed Reeb orbit of
  -- `ι^* (-α)` run at another speed.
  obtain ⟨T, δ, hT, hδ, hper, -, hδF, g, hg, hgδ⟩ := hasContractibleClosedCharacteristic_iff.1 hcc
  have hδ₀ : δ 0 ∈ range ι := by
    obtain ⟨s, hs⟩ := hFlev (δ 0) (by rw [hδF]; exact h0)
    rw [hδF, flowOf_zero] at hs
    exact ⟨s, hs⟩
  obtain ⟨γ, hγ, ⟨τ, hτ, hγτ⟩, ψ, -, hδeq⟩ := hσ.exists_isMIntegralCurve_reebVectorField_comp_eq
    hι hιi hαneg hF hdθ (fun s ↦ (hKZ s).1) hδ hδ₀ hT.ne' hper
  -- Reversing time turns it into a closed Reeb orbit of `ι^* α`.
  refine ⟨γ ∘ (· * -1), ?_, ⟨τ / -1, by simpa using hτ, hγτ.mul_const' (-1)⟩, T,
    ψ.trans (Homeomorph.neg ℝ), hT, (ContinuousMap.mk Subtype.val continuous_subtypeVal).comp g,
    hg.comp_right _, fun t ↦ ?_⟩
  · refine (isMIntegralCurve_congr_vectorField fun t ↦ ?_).1 (hγ.comp_mul (-1))
    rw [Pi.smul_apply, map_neg, hα.reebVectorField_neg, neg_one_smul, neg_neg]
  · simp [hgδ, hδeq]

end IsNondegenerate

end SmoothTwoForm

end TauCeti

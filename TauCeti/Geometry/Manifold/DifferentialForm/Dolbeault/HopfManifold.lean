/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
public import TauCeti.Geometry.Manifold.Instances.HopfManifold
import TauCeti.Analysis.Complex.Hartogs
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Contraction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars

/-!
# Hopf manifolds have no holomorphic forms

Let `E` be a complex vector space of dimension at least two and `c` a nonzero complex number with
`‖c‖ ≠ 1`. The Hopf manifold `(E ∖ {0}) / ⟨c⟩` carries no nonzero holomorphic `p`-form for
`p ≥ 1`: a smooth form of type `(p,0)` whose `∂bar` vanishes is zero
(`TauCeti.SmoothForm.IsOfType.eq_zero_of_delBar_eq_zero_hopfManifold`). Hence the Dolbeault
groups `H^(p,0)` vanish (`TauCeti.dolbeaultCohomology.subsingleton_hopfManifold`). For the primary
Hopf surface `(ℂ² ∖ {0}) / (z ↦ 2z)` this gives `H^(1,0) = H^(2,0) = 0`
(`TauCeti.dolbeaultCohomology.instSubsingletonHopfSurface`), in particular the Hodge number
`h^(1,0) = 0` (`TauCeti.dolbeaultCohomology.finrank_hopfSurface_one_zero`). On a compact Kähler
surface `h^(1,0) = h^(0,1)`, while the Hopf surface has `h^(0,1) = 1`, which is not proved here;
the vanishing of `h^(1,0)` is one half of this failure of Hodge symmetry.

The proof pulls a holomorphic `p`-form `α` back to `E ∖ {0}` along the orbit projection. There it
becomes a holomorphic form `∑ f_I dz_I` whose coefficients `f_I`, the values on constant vectors,
are holomorphic (`TauCeti.SmoothForm.IsOfType.mdifferentiable_apply_of_delBar_eq_zero`). Since
the projection is invariant under `z ↦ c z`, these satisfy `f(z) = cᵖ f(c z)`. By Hartogs'
theorem each coefficient has a limit at `0`. Iterating the relation with whichever of `c` and
`c⁻¹` has norm less than one, `f(z) = dⁿᵖ f(dⁿ z)` with `dⁿ z → 0`, so `f(z) = 0`. As the
projection is a local biholomorphism, its derivatives are onto, and `α = 0`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6 and Example 1.3.5 (Hopf manifolds).
* W. Barth, K. Hulek, C. Peters and A. Van de Ven, *Compact Complex Surfaces*, 2nd ed.,
  Springer, 2004, Chapter V, Section 18 (Hopf surfaces).
-/

public section

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] {c : ℂˣ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace HopfManifold

/-! ### The orbit projection on the open set of nonzero vectors -/

variable (E) in
/-- The nonzero vectors of `E`, as an open subset of `E`. -/
private def nonzeroOpens : Opens E :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

variable (E) in
/-- The open subset of nonzero vectors is biholomorphic to the manifold of nonzero vectors. -/
private def nonzeroOpensDiffeomorph :
    nonzeroOpens E ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ {v : E // v ≠ 0} where
  toFun z := ⟨z.val, z.property⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_nonZero_iff.2 contMDiff_subtypeVal
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_val_nonZero

variable (c) in
/-- The orbit projection, extended to all of `E` by sending `0` to an arbitrary point. -/
private def proj (v : E) : HopfManifold E c := by
  classical
  exact if h : v ≠ 0 then mk E c ⟨v, h⟩ else mk E c (Classical.arbitrary _)

private theorem proj_of_ne_zero {v : E} (h : v ≠ 0) : proj c v = mk E c ⟨v, h⟩ := by
  rw [proj, dite_eq_left h]

/-- The projection is invariant under the dilations `v ↦ cᵏ v`. -/
private theorem proj_zpow_smul (k : ℤ) (v : E) : proj c (((c ^ k : ℂˣ) : ℂ) • v) = proj c v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [smul_zero]
  rw [proj_of_ne_zero (smul_ne_zero (Units.ne_zero _) hv), proj_of_ne_zero hv]
  exact mk_zpow_smul k ⟨v, hv⟩

variable [FiniteDimensional ℂ E] [Fact (‖(c : ℂ)‖ ≠ 1)]

/-- On the open set of nonzero vectors, the projection is a local biholomorphism. -/
private theorem isLocalDiffeomorph_proj_comp_val :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (proj c ∘ (Subtype.val : nonzeroOpens E → E)) := by
  have h : proj c ∘ (Subtype.val : nonzeroOpens E → E) = mk E c ∘ nonzeroOpensDiffeomorph E :=
    funext fun z ↦ proj_of_ne_zero z.property
  rw [h]
  exact fun z ↦ IsLocalDiffeomorphAt.comp (hf := (nonzeroOpensDiffeomorph E).isLocalDiffeomorph z)
    (hg := isLocalDiffeomorph_mk _)

private theorem contMDiff_proj_comp_val :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (proj c ∘ (Subtype.val : nonzeroOpens E → E)) :=
  (isLocalDiffeomorph_proj_comp_val.restrictScalars ℝ).contMDiff

private theorem isPseudoholomorphic_proj_comp_val :
    IsPseudoholomorphic (ofComplexManifold E (nonzeroOpens E))
      (ofComplexManifold E (HopfManifold E c)) (proj c ∘ (Subtype.val : nonzeroOpens E → E)) :=
  isPseudoholomorphic_ofComplexManifold_iff.2
    (isLocalDiffeomorph_proj_comp_val.contMDiff.mdifferentiable (by simp))

private theorem mdifferentiableAt_proj {v : E} (hv : v ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (proj c) v :=
  (Manifold.mdifferentiableAt_comp_subtype_val_iff (x := (⟨v, hv⟩ : nonzeroOpens E))).1
    ((contMDiff_proj_comp_val (c := c) _).mdifferentiableAt (by simp))

/-- At a nonzero vector, the derivative of the projection is onto. -/
private theorem surjective_mfderiv_proj {v : E} (hv : v ≠ 0) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (proj c) v) := by
  have h := ((isLocalDiffeomorph_proj_comp_val (c := c)).restrictScalars ℝ
    (⟨v, hv⟩ : nonzeroOpens E)).isInvertible_mfderiv (by simp)
  intro u
  obtain ⟨w, hw⟩ := h.surjective u
  exact ⟨w, (Manifold.mfderiv_comp_subtype_val_apply w).symm.trans hw⟩

/-- The derivative of the projection is invariant under the dilations `v ↦ cᵏ v`. -/
private theorem mfderiv_proj_zpow_smul (k : ℤ) {v : E} (hv : v ≠ 0) (w : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (proj c) (((c ^ k : ℂˣ) : ℂ) • v) (((c ^ k : ℂˣ) : ℂ) • w) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (proj c) v w := by
  set a : ℂ := ((c ^ k : ℂˣ) : ℂ)
  have hcomp : proj c ∘ (fun x : E ↦ a • x) = proj c := funext (proj_zpow_smul k)
  have hL : HasFDerivAt (fun x : E ↦ a • x) (a • ContinuousLinearMap.id ℝ E) v :=
    (hasFDerivAt_id v).const_smul a
  have h := mfderiv_comp v (mdifferentiableAt_proj (c := c) (smul_ne_zero (Units.ne_zero _) hv))
    hL.differentiableAt.mdifferentiableAt
  rw [hcomp] at h
  have hD : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : E ↦ a • x) v w = a • w := by
    rw [mfderiv_eq_fderiv, hL.fderiv]
    -- The tangent spaces of `E` are `E` itself.
    rfl
  rw [h]
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (proj c) (a • v)) hD).symm

/-! ### The coefficients of a holomorphic form -/

/-- The coefficient of a form on the Hopf manifold on constant vectors `w`: the value at `v` of its
pullback along the projection. -/
private def coeff {p : ℕ} (α : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) F p) (w : Fin p → E)
    (v : E) : F :=
  α.val (proj c v) fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (proj c) v (w i)

/-- On nonzero vectors the coefficients are the values of the pullback of the form to the open
set of nonzero vectors. -/
private theorem coeff_eq_mpullback {p : ℕ} (α : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) F p)
    (w : Fin p → E) (z : nonzeroOpens E) :
    coeff α w z = (SmoothForm.mpullback _ contMDiff_proj_comp_val α).val z w :=
  (SmoothForm.mpullback_comp_subtypeVal_apply contMDiff_proj_comp_val α z w).symm

variable {p : ℕ} {α : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) F p}

/-- The coefficients of a holomorphic form are holomorphic off the origin. -/
private theorem differentiableAt_coeff
    (hα : α.IsOfType (ofComplexManifold E (HopfManifold E c)) p 0)
    (hd : (ofComplexManifold E (HopfManifold E c)).delBar α = 0) (w : Fin p → E) {v : E}
    (hv : v ≠ 0) : DifferentiableAt ℂ (coeff α w) v := by
  have hβ := hα.mpullback contMDiff_proj_comp_val isPseudoholomorphic_proj_comp_val
  have hdβ : (ofComplexManifold E (nonzeroOpens E)).delBar
      (SmoothForm.mpullback _ contMDiff_proj_comp_val α) = 0 := by
    rw [← (ofComplexManifold E (nonzeroOpens E)).mpullback_delBar contMDiff_proj_comp_val
      isPseudoholomorphic_proj_comp_val, hd, map_zero]
  have h := hβ.mdifferentiable_apply_of_delBar_eq_zero hdβ w ⟨v, hv⟩
  rw [← funext (coeff_eq_mpullback α w)] at h
  exact mdifferentiableAt_iff_differentiableAt.1
    ((Manifold.mdifferentiableAt_comp_subtype_val_iff (x := (⟨v, hv⟩ : nonzeroOpens E))).1 h)

/-- **Dilation invariance of the coefficients.** The coefficients of a form of type `(p,0)`
satisfy `f(v) = aᵖ f(a v)` for every power `a` of `c`. -/
private theorem coeff_eq_pow_smul_coeff_zpow_smul
    (hα : α.IsOfType (ofComplexManifold E (HopfManifold E c)) p 0) (w : Fin p → E) (k : ℤ)
    {v : E} (hv : v ≠ 0) :
    coeff α w v = ((c ^ k : ℂˣ) : ℂ) ^ p • coeff α w (((c ^ k : ℂˣ) : ℂ) • v) := by
  have hav : ((c ^ k : ℂˣ) : ℂ) • v ≠ 0 := smul_ne_zero (Units.ne_zero _) hv
  -- First, `f(v) = α(a v)(a w)`, by invariance of the projection and of its derivative.
  have h₁ : coeff α w v = coeff α (fun i ↦ ((c ^ k : ℂˣ) : ℂ) • w i) (((c ^ k : ℂˣ) : ℂ) • v) := by
    simp only [coeff, mfderiv_proj_zpow_smul k hv]
    exact congrArg (fun x ↦ α.val x fun i ↦
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (proj c) v (w i) : E)) (proj_zpow_smul k v).symm
  -- Then `α(a v)(a w) = aᵖ α(a v)(w)`, as the pulled-back form has type `(p,0)`.
  have key (φ : E [⋀^Fin p]→L[ℝ] F) (hφ : φ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p 0) :
      φ (fun i ↦ ((c ^ k : ℂˣ) : ℂ) • w i) = ((c ^ k : ℂˣ) : ℂ) ^ p • φ w := by
    rw [hφ.map_smul_univ (fun _ ↦ ((c ^ k : ℂˣ) : ℂ)) w, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hβ := (hα.mpullback contMDiff_proj_comp_val isPseudoholomorphic_proj_comp_val).apply
    (⟨_, hav⟩ : nonzeroOpens E)
  rw [toEndomorphism_ofComplexManifold] at hβ
  rw [h₁, coeff_eq_mpullback α _ ⟨_, hav⟩, coeff_eq_mpullback α _ ⟨_, hav⟩]
  -- The fibre of the pullback is read in its model space `E [⋀^Fin p]→L[ℝ] F`.
  exact key _ hβ

/-- Iterating the dilation invariance: `f(v) = (aᵖ)ⁿ f(aⁿ v)` for every power `a` of `c`. -/
private theorem coeff_eq_pow_pow_smul_coeff_pow_smul
    (hα : α.IsOfType (ofComplexManifold E (HopfManifold E c)) p 0) (w : Fin p → E) (k : ℤ)
    {v : E} (hv : v ≠ 0) (n : ℕ) :
    coeff α w v = (((c ^ k : ℂˣ) : ℂ) ^ p) ^ n • coeff α w (((c ^ k : ℂˣ) : ℂ) ^ n • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, coeff_eq_pow_smul_coeff_zpow_smul hα w k
      (smul_ne_zero (pow_ne_zero n (Units.ne_zero _)) hv), smul_smul, smul_smul, ← pow_succ,
      ← pow_succ']

/-- Either `c` or `c⁻¹` has norm less than one. -/
private theorem exists_norm_zpow_lt_one : ∃ k : ℤ, ‖((c ^ k : ℂˣ) : ℂ)‖ < 1 := by
  rcases (Fact.out : ‖(c : ℂ)‖ ≠ 1).lt_or_gt with h | h
  · exact ⟨1, by simpa using h⟩
  · refine ⟨-1, ?_⟩
    rw [zpow_neg_one, Units.val_inv_eq_inv_val, norm_inv]
    exact inv_lt_one_of_one_lt₀ h

/-- The coefficients of a holomorphic form vanish off the origin when `p ≠ 0`. -/
private theorem coeff_eq_zero (hE : 2 ≤ Module.finrank ℂ E) (hp : p ≠ 0)
    (hα : α.IsOfType (ofComplexManifold E (HopfManifold E c)) p 0)
    (hd : (ofComplexManifold E (HopfManifold E c)).delBar α = 0) (w : Fin p → E) {v : E}
    (hv : v ≠ 0) : coeff α w v = 0 := by
  obtain ⟨k, hk⟩ := exists_norm_zpow_lt_one (c := c)
  set d : ℂ := ((c ^ k : ℂˣ) : ℂ)
  -- As `n → ∞`, `dⁿ v → 0` off `0`, where `f`, read in the completion of `F`, has a limit by
  -- Hartogs' theorem, and `(dᵖ)ⁿ → 0`.
  let ι : F →L[ℂ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hlim := tendsto_limUnder_of_eventually_differentiableAt hE (f := ι ∘ coeff α w)
    (eventually_nhdsWithin_of_forall fun z hz ↦
      ι.differentiableAt.comp z (differentiableAt_coeff hα hd w hz))
  have hdn : Tendsto (fun n : ℕ ↦ d ^ n • v) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
      smul_ne_zero (pow_ne_zero n (Units.ne_zero _)) hv⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hk).smul_const v
  have hpow : Tendsto (fun n : ℕ ↦ (d ^ p) ^ n) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hk hp
  have h := hpow.smul (hlim.comp hdn)
  rw [zero_smul] at h
  -- The constant sequence `f(v) = (dᵖ)ⁿ f(dⁿ v)` tends to `0`.
  have h0 : ι (coeff α w v) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ by
      rw [comp_apply, comp_apply, ← map_smul,
        ← coeff_eq_pow_pow_smul_coeff_pow_smul hα w k hv n]) h
  refine UniformSpace.Completion.coe_injective F ?_
  rw [UniformSpace.Completion.coe_zero, ← UniformSpace.Completion.coe_toComplL (S := ℂ)]
  exact h0

end HopfManifold

open HopfManifold

variable [FiniteDimensional ℂ E] [Fact (‖(c : ℂ)‖ ≠ 1)]

namespace SmoothForm

/-- **Hopf manifolds have no holomorphic forms.** On the Hopf manifold `(E ∖ {0}) / ⟨c⟩` of a
complex vector space `E` of dimension at least two, with `‖c‖ ≠ 1`, a smooth form of type `(p,0)`
with `p ≠ 0` whose `∂bar` vanishes is zero. The coefficients may lie in any complex normed
space. -/
theorem IsOfType.eq_zero_of_delBar_eq_zero_hopfManifold (hE : 2 ≤ Module.finrank ℂ E)
    {p : ℕ} (hp : p ≠ 0)
    {α : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) F p}
    (hα : α.IsOfType (ofComplexManifold E (HopfManifold E c)) p 0)
    (hd : (ofComplexManifold E (HopfManifold E c)).delBar α = 0) : α = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  obtain ⟨v, hv, rfl⟩ : ∃ v, v ≠ 0 ∧ proj c v = x := by
    obtain ⟨⟨v, hv⟩, rfl⟩ := mk_surjective x
    exact ⟨v, hv, proj_of_ne_zero hv⟩
  ext u
  -- Every tangent vector at `[v]` is the derivative of the projection on a vector of `E`.
  choose w hw using fun i ↦ surjective_mfderiv_proj (c := c) hv (u i)
  have h := coeff_eq_zero hE hp hα hd w hv
  simp only [coeff, hw] at h
  exact h

end SmoothForm

namespace dolbeaultCohomology

open Dolbeault

/-- **`H^(p,0)` of a Hopf manifold vanishes for `p ≠ 0`.** On the Hopf manifold `(E ∖ {0}) / ⟨c⟩`
of a complex vector space `E` of dimension at least two, with `‖c‖ ≠ 1`, every holomorphic
`p`-form with `p ≠ 0` is zero. -/
theorem subsingleton_hopfManifold (hE : 2 ≤ Module.finrank ℂ E) {p : ℕ} (hp : p ≠ 0) :
    Subsingleton (dolbeaultCohomology E (HopfManifold E c) F p 0) := by
  have : Subsingleton (closedForms E (HopfManifold E c) F p 0) := by
    refine subsingleton_of_forall_eq 0 fun φ ↦ Subtype.ext (Subtype.ext ?_)
    exact ((ofComplexManifold E _).mem_typeForms p 0 φ.val.val |>.1 φ.val.property)
      |>.eq_zero_of_delBar_eq_zero_hopfManifold hE hp ((mem_closedForms p 0 φ.val).1 φ.property)
  exact (mkZeroEquiv p).symm.toEquiv.subsingleton

/-- **The primary Hopf surface has no holomorphic forms.** On `(ℂ² ∖ {0}) / (z ↦ 2z)`, the
Dolbeault groups `H^(p+1,0)` vanish. -/
instance instSubsingletonHopfSurface (p : ℕ) :
    Subsingleton (dolbeaultCohomology (EuclideanSpace ℂ (Fin 2)) HopfSurface F (p + 1) 0) :=
  subsingleton_hopfManifold (by simp) p.succ_ne_zero

/-- **The Hodge number `h^(1,0)` of the primary Hopf surface is zero.** -/
theorem finrank_hopfSurface_one_zero :
    Module.finrank ℂ (dolbeaultCohomology (EuclideanSpace ℂ (Fin 2)) HopfSurface ℂ 1 0) = 0 :=
  Module.finrank_zero_of_subsingleton

end dolbeaultCohomology

end TauCeti

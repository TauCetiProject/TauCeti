/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.FDeriv
public import TauCeti.Analysis.Holder.OpenSet.Zero
public import TauCeti.Analysis.Holder.Postcomposition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry
import TauCeti.Analysis.Calculus.ContDiff.IsOpen

/-!
# Nonlinear first-order operators on `C^{1,α}(Ω)`

Let `Ω` be a bounded convex open set of a finite-dimensional real normed space `E`, let
`0 < α ≤ 1`, and let `F` be finite-dimensional. A function `N (p, x, y, A)` of a parameter `p`, a
point `x`, a value `y : F` and a derivative `A : E →L[ℝ] F` defines the nonlinear first-order
operator

`(p, u) ↦ (x ↦ N (p, x, u x, Du x))`.

This file shows that it is a smooth map from `P × C^{1,α}(Ω, F)` to `C^{0,α}(Ω, G)` near a given
`(p₀, u₀)`, as soon as `N` is smooth near the values of the first jet of `u₀`. This is the form in
which the implicit function theorem applies to nonlinear equations such as the perturbed
Cauchy–Riemann equation. The operator is the postcomposition operator of `N` on
`C^{0,α}` (`TauCeti.HolderSpace.exists_contDiff_eventually_apply_eq`) after the affine map which
sends `(p, u)` to the field `x ↦ (p, x, u x, Du x)`.

It also shows that a change of the dependent variable `u ↦ Φ ∘ u` is a smooth map
`C^{1,α}(Ω, F) → C^{1,α}(Ω, G)` near `u₀`: both components `Φ ∘ u` and `DΦ(u) ∘ Du` of its first
jet are operators of the first kind, and the first jet embeds `C^{1,α}` as a closed subspace of
`C^{0,α}`.

## Main declarations

* `TauCeti.CkHolderSpaceOn.firstJetL`: the first jet `u ↦ (x ↦ (u x, Du x))`, a continuous linear
  map `C^{1,α}(Ω, F) → C^{0,α}(Ω, F × (E →L[ℝ] F))`, bounded below by
  `TauCeti.CkHolderSpaceOn.norm_le_two_mul_norm_firstJetL`.
* `TauCeti.CkHolderSpaceOn.exists_contDiff_firstOrder`: smoothness of the nonlinear first-order
  operator, with its derivative at `(p₀, u₀)`.
* `TauCeti.CkHolderSpaceOn.exists_contDiffAt_comp`: smoothness of `u ↦ Φ ∘ u` on `C^{1,α}`.

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics 95, Cambridge University Press, 1990, Chapter 7.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 17.2 (differentiability of nonlinear operators between Hölder spaces).
-/

public section

noncomputable section

namespace TauCeti.CkHolderSpaceOn

open Filter Set TopologicalSpace
open scoped ContDiff NNReal Topology

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### The first jet -/

/-- The **first jet** `u ↦ (x ↦ (u x, Du x))`, as a continuous linear map from `C^{1,α}(Ω, F)` to
the bounded `α`-Hölder functions on `Ω`. -/
def firstJetL (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1) :
    CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace α Ω (F × (E →L[ℝ] F)) :=
  HolderSpace.prodMkL ∘L
    ((zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap ∘L
        inclusionSuccL (k := 0) hconv hα).prod
      (zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap ∘L fderivL 0 α Ω F))

/-- The first jet of `u` at `x` consists of the value and the derivative of `u` at `x`. -/
@[simp]
theorem firstJetL_apply (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1) (u : CkHolderSpaceOn 1 α Ω F)
    (x : Ω) : firstJetL hconv hα u x = (u x, fderiv ℝ u.extend x) := by
  simp [firstJetL]

/-- The first jet is bounded below, so it embeds `C^{1,α}(Ω, F)` in `C^{0,α}`. -/
theorem norm_le_two_mul_norm_firstJetL (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1)
    (u : CkHolderSpaceOn 1 α Ω F) : ‖u‖ ≤ 2 * ‖firstJetL hconv hα u‖ := by
  have h₁ : ‖u.toBoundedContinuousFunction‖ ≤ ‖firstJetL hconv hα u‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ by
      have h := (firstJetL hconv hα u).norm_apply_le x
      rw [firstJetL_apply] at h
      simpa using (norm_fst_le _).trans h
  have h₂ : ‖fderivL 0 α Ω F u‖ ≤ ‖firstJetL hconv hα u‖ := by
    have h : zeroEquivHolderSpace (fderivL 0 α Ω F u) =
        HolderSpace.compLeftL (.snd ℝ F (E →L[ℝ] F)) (firstJetL hconv hα u) := by
      ext1 x
      simp
    rw [← zeroEquivHolderSpace.norm_map, h]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (HolderSpace.norm_compLeftL_le _).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simpa using norm_snd_le y)
  rw [norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL]
  linarith

/-- A map into `C^{1,α}(Ω, G)` is `C^n` at a point if its first jet is. -/
private theorem contDiffAt_of_firstJetL_comp [CompleteSpace G] (hconv : Convex ℝ (Ω : Set E))
    (hα : α ≤ 1) {n : ℕ} {T : P → CkHolderSpaceOn 1 α Ω G} {p : P}
    (hT : ContDiffAt ℝ n (fun q ↦ firstJetL hconv hα (T q)) p) : ContDiffAt ℝ n T p := by
  set J := firstJetL (F := G) hconv hα
  have hJ : AntilipschitzWith 2 J :=
    J.antilipschitz_of_bound fun u ↦ norm_le_two_mul_norm_firstJetL hconv hα u
  have hcl : IsClosed (range J) := hJ.isClosed_range J.uniformContinuous
  let e := J.equivRange hJ.injective hcl
  -- `Subtype.val ∘ e` is `J` by definition of `ContinuousLinearMap.equivRange`, so `hT` is the
  -- hypothesis of `ContDiffAt.of_subtypeVal_comp` up to unfolding, with the order `n` cast to
  -- `WithTop ℕ∞` through `ℕ∞`.
  have h : ContDiffAt ℝ (n : ℕ∞) (fun q ↦ e (T q)) p :=
    ContDiffAt.of_subtypeVal_comp (S := J.range) hcl hT
  have h' := e.symm.contDiff.contDiffAt.comp p h
  simp only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] at h'
  exact_mod_cast h'

/-! ### Nonlinear first-order operators -/

/-- The position `x ↦ x` as a bounded `α`-Hölder function on a bounded convex open set. -/
private theorem exists_holderSpace_apply_eq_coe (hconv : Convex ℝ (Ω : Set E))
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α) (hα : α ≤ 1) :
    ∃ f : HolderSpace α Ω E, ∀ x : Ω, f x = x := by
  obtain ⟨C, hC⟩ := hΩ.exists_norm_le
  obtain ⟨f, hf⟩ := exists_apply_eq_of_differentiableOn_of_holderOnWith (Ω := Ω) (g := id)
    (g' := fun _ ↦ .id ℝ E) (K := 0) hα₀ hΩ differentiableOn_id ⟨C, hC⟩
    (fun x _ y _ ↦ by simp) fun x _ ↦ fderiv_id
  exact ⟨zeroEquivHolderSpace (inclusionSuccL (k := 0) hconv hα f), fun x ↦ by simp [hf]⟩

/-- The affine map `(p, u) ↦ (x ↦ (p, x, u x, Du x))` into Hölder functions on `Ω`. -/
private theorem exists_contDiff_apply_eq_prodMk (hconv : Convex ℝ (Ω : Set E))
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α) (hα : α ≤ 1) :
    ∃ A : P × CkHolderSpaceOn 1 α Ω F → HolderSpace α Ω (P × E × F × (E →L[ℝ] F)),
      ContDiff ℝ ⊤ A ∧ (∀ q x, A q x = (q.1, (x : E), q.2 x, fderiv ℝ q.2.extend x)) ∧
      ∀ q h x, fderiv ℝ A q h x = (h.1, 0, h.2 x, fderiv ℝ h.2.extend x) := by
  obtain ⟨f, hf⟩ := exists_holderSpace_apply_eq_coe hconv hΩ hα₀ hα
  let L : P × CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace α Ω (P × E × F × (E →L[ℝ] F)) :=
    HolderSpace.prodMkL ∘L ((HolderSpace.constL ∘L .fst ℝ _ _).prod
      (HolderSpace.prodMkL ∘L ((0 : _ →L[ℝ] HolderSpace α Ω E).prod
        (firstJetL hconv hα ∘L .snd ℝ _ _))))
  let c : HolderSpace α Ω (P × E × F × (E →L[ℝ] F)) :=
    HolderSpace.prodMkL (0, HolderSpace.prodMkL (f, 0))
  refine ⟨fun q ↦ L q + c, L.contDiff.add contDiff_const, fun q x ↦ ?_, fun q h x ↦ ?_⟩
  · simp [L, c, hf]
  · rw [fderiv_add_const, L.fderiv]
    simp [L]

/-- **Nonlinear first-order operators are smooth.** Let `Ω` be a bounded convex open set and
`0 < α ≤ 1`. If `N` is `C^(n+2)` at every point of the closure of the values
`(p₀, x, u₀ x, Du₀ x)`, `x ∈ Ω`, then for `(p, u)` near `(p₀, u₀)` in `P × C^{1,α}(Ω, F)` the
operator `(p, u) ↦ (x ↦ N (p, x, u x, Du x))` is given by a `C^n` map `T` into `C^{0,α}(Ω, G)`. For
`n ≠ 0` its derivative at `(p₀, u₀)` is the linearized operator
`(p, h) ↦ (x ↦ DN(p₀, x, u₀ x, Du₀ x) (p, 0, h x, Dh x))`. -/
theorem exists_contDiff_firstOrder [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ P] (hconv : Convex ℝ (Ω : Set E)) (hΩ : Bornology.IsBounded (Ω : Set E))
    (hα₀ : 0 < α) (hα : α ≤ 1) {n : ℕ} {N : P × E × F × (E →L[ℝ] F) → G} {p₀ : P}
    {u₀ : CkHolderSpaceOn 1 α Ω F}
    (hN : ∀ y ∈ closure (range fun x : Ω ↦ (p₀, (x : E), u₀ x, fderiv ℝ u₀.extend x)),
      ContDiffAt ℝ (n + 2 : ℕ) N y) :
    ∃ T : P × CkHolderSpaceOn 1 α Ω F → HolderSpace α Ω G, ContDiff ℝ n T ∧
      (∀ᶠ q in 𝓝 (p₀, u₀), ∀ x : Ω, T q x = N (q.1, x, q.2 x, fderiv ℝ q.2.extend x)) ∧
      (n ≠ 0 → ∀ h (x : Ω), fderiv ℝ T (p₀, u₀) h x =
        fderiv ℝ N (p₀, x, u₀ x, fderiv ℝ u₀.extend x)
          (h.1, 0, h.2 x, fderiv ℝ h.2.extend x)) := by
  obtain ⟨A, hA, hAv, hAd⟩ := exists_contDiff_apply_eq_prodMk (P := P) (F := F) hconv hΩ hα₀ hα
  have hr : (⇑(A (p₀, u₀)) : Ω → _) = fun x : Ω ↦ (p₀, (x : E), u₀ x, fderiv ℝ u₀.extend x) :=
    funext fun x ↦ hAv _ x
  rw [← hr] at hN
  obtain ⟨T, hT, hTN⟩ := (A (p₀, u₀)).exists_contDiff_eventually_apply_eq hN
  refine ⟨fun q ↦ T (A q), hT.comp (hA.of_le le_top), ?_, fun hn h x ↦ ?_⟩
  · filter_upwards [hA.continuous.continuousAt.eventually hTN] with q hq x
    rw [hq, hAv]
  · have hTd := hT.differentiable (by simpa using hn)
    rw [fderiv_fun_comp _ hTd.differentiableAt (hA.differentiable (by simp)).differentiableAt,
      ContinuousLinearMap.comp_apply, HolderSpace.fderiv_apply_of_eventually_apply_eq
        hTd.differentiableAt hTN ((hN _ (subset_closure (mem_range_self x))).differentiableAt
          (by simp)), hAd, hAv]

/-! ### Change of the dependent variable -/

/-- If `Φ` is differentiable at the values of `u ∈ C^{1,α}(Ω, F)` and the first jet
`(Φ ∘ u, DΦ(u) ∘ Du)` of `Φ ∘ u` is a bounded `α`-Hölder function `R`, then `Φ ∘ u` is an element of
`C^{1,α}(Ω, G)` with first jet `R`. -/
private theorem firstJetL_eq_of_apply_eq (hconv : Convex ℝ (Ω : Set E))
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α) (hα : α ≤ 1) {Φ : F → G}
    {u : CkHolderSpaceOn 1 α Ω F} (hΦ : ∀ x, DifferentiableAt ℝ Φ (u x))
    {R : HolderSpace α Ω (G × (E →L[ℝ] G))}
    (hR : ∀ x : Ω, R x = (Φ (u x), fderiv ℝ Φ (u x) ∘L fderiv ℝ u.extend x)) :
    (∃ w : CkHolderSpaceOn 1 α Ω G, ∀ x, w x = Φ (u x)) ∧
      ∀ w : CkHolderSpaceOn 1 α Ω G, (∀ x, w x = Φ (u x)) → firstJetL hconv hα w = R := by
  have hd (x : Ω) : HasFDerivAt (fun y ↦ Φ (u.extend y))
      (fderiv ℝ Φ (u x) ∘L fderiv ℝ u.extend x) x := by
    have h := (hΦ x).hasFDerivAt
    rw [← u.extend_apply x] at h ⊢
    exact h.comp (x : E) (u.differentiableAt_extend x.property).hasFDerivAt
  refine ⟨?_, fun w hw ↦ ?_⟩
  · obtain ⟨w, hw⟩ := exists_apply_eq_of_differentiableOn_of_holderOnWith (Ω := Ω)
      (g := fun y ↦ Φ (u.extend y)) (g' := fun y ↦ fderiv ℝ (fun y ↦ Φ (u.extend y)) y)
      (K := nnHolderNorm α R) hα₀ hΩ
      (fun x hx ↦ (hd ⟨x, hx⟩).differentiableAt.differentiableWithinAt)
      ⟨‖R‖, fun x hx ↦ by
        have h := (norm_fst_le _).trans (R.norm_apply_le ⟨x, hx⟩)
        rwa [hR, ← extend_apply] at h⟩
      (fun x hx y hy ↦ by
        have h := R.holderWith ⟨x, hx⟩ ⟨y, hy⟩
        rw [hR, hR, Prod.edist_eq, ← (hd ⟨x, hx⟩).fderiv, ← (hd ⟨y, hy⟩).fderiv] at h
        exact (le_max_right _ _).trans h) fun _ _ ↦ rfl
    exact ⟨w, fun x ↦ by rw [hw, extend_apply]⟩
  · ext1 x
    rw [firstJetL_apply, hR, hw, ← (hd x).fderiv]
    congr 1
    refine (eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) fun y hy ↦ ?_).fderiv_eq
    rw [extend_apply_of_mem _ hy, extend_apply_of_mem _ hy, hw]

/-- **Postcomposition is smooth on `C^{1,α}`.** Let `Ω` be a bounded convex open set and
`0 < α ≤ 1`. If `Φ` is `C^(n+3)` at every point of the closure of the values of
`u₀ ∈ C^{1,α}(Ω, F)`, then for `u` near `u₀` the composite `Φ ∘ u` belongs to `C^{1,α}(Ω, G)` and
depends in a `C^n` way on `u`. -/
theorem exists_contDiffAt_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace G]
    (hconv : Convex ℝ (Ω : Set E)) (hΩ : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α)
    (hα : α ≤ 1) {n : ℕ} {Φ : F → G} {u₀ : CkHolderSpaceOn 1 α Ω F}
    (hΦ : ∀ y ∈ closure (range u₀), ContDiffAt ℝ (n + 3 : ℕ) Φ y) :
    ∃ T : CkHolderSpaceOn 1 α Ω F → CkHolderSpaceOn 1 α Ω G, ContDiffAt ℝ n T u₀ ∧
      ∀ᶠ u in 𝓝 u₀, ∀ x, T u x = Φ (u x) := by
  classical
  -- The first jet of `Φ ∘ u` is a smooth function of the first jet of `u`.
  let N : F × (E →L[ℝ] F) → G × (E →L[ℝ] G) := fun y ↦ (Φ y.1, fderiv ℝ Φ y.1 ∘L y.2)
  set J := firstJetL (F := F) hconv hα
  have hfst : ∀ y ∈ closure (range (J u₀)), y.1 ∈ closure (range u₀) := fun y hy ↦
    map_mem_closure continuous_fst hy (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, by simp [J]⟩)
  have hN : ∀ y ∈ closure (range (J u₀)), ContDiffAt ℝ (n + 2 : ℕ) N y := fun y hy ↦ by
    have h := hΦ y.1 (hfst y hy)
    refine ((h.of_le (by norm_cast; omega)).comp y contDiffAt_fst).prodMk ?_
    exact ((h.fderiv_right (by norm_cast)).comp y contDiffAt_fst).clm_comp contDiffAt_snd
  obtain ⟨R, hR, hRN⟩ := (J u₀).exists_contDiff_eventually_apply_eq hN
  -- Near `u₀` the values of `u` stay where `Φ` is differentiable.
  obtain ⟨V, hV, hKV, hΦV⟩ := exists_isOpen_superset_contDiffOn
    ((by simp : ∀ m : ℕ, (m : ℕ∞ω) ≠ ∞) (n + 3)) hΦ
  have hmem : ∀ᶠ u in 𝓝 u₀, ∀ x, (J u x).1 ∈ V :=
    J.continuous.continuousAt.eventually ((J u₀).eventually_forall_apply_mem
      ((hV.preimage continuous_fst).mem_nhdsSet.2 fun y hy ↦ hKV (hfst y hy)))
  let T : CkHolderSpaceOn 1 α Ω F → CkHolderSpaceOn 1 α Ω G := fun u ↦
    if h : ∃ w : CkHolderSpaceOn 1 α Ω G, ∀ x, w x = Φ (u x) then h.choose else 0
  have key : ∀ᶠ u in 𝓝 u₀, (∀ x, T u x = Φ (u x)) ∧ firstJetL hconv hα (T u) = R (J u) := by
    filter_upwards [hmem, J.continuous.continuousAt.eventually hRN] with u huV huR
    have hd (x : Ω) : DifferentiableAt ℝ Φ (u x) :=
      (hΦV.contDiffAt (hV.mem_nhds (by simpa [J] using huV x))).differentiableAt (by simp)
    obtain ⟨hex, hjet⟩ := firstJetL_eq_of_apply_eq hconv hΩ hα₀ hα hd (R := R (J u)) fun x ↦ by
      rw [huR x]
      simp [N, J]
    have hT : ∀ x, T u x = Φ (u x) := by
      simp only [T, dite_eq_left hex]
      exact hex.choose_spec
    exact ⟨hT, hjet _ hT⟩
  refine ⟨T, contDiffAt_of_firstJetL_comp hconv hα ?_, key.mono fun u hu ↦ hu.1⟩
  exact (hR.comp J.contDiff).contDiffAt.congr_of_eventuallyEq (key.mono fun u hu ↦ hu.2)

end TauCeti.CkHolderSpaceOn

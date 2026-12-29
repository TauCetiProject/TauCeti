/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
import TauCeti.Analysis.Calculus.FDeriv.Prod.Difference
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod.Bijective
import TauCeti.Topology.Compactness.Injectivity

/-!
# Perturbing an immersion to have transverse double points

Let `u : E → F` be a map between finite-dimensional real vector spaces with
`dim F = 2 * dim E`, such as a surface in a four-manifold read in charts. A *double point* of `u`
in a set `K` is a pair `(z, w)` of distinct points of `K` with `u z = u w`. It is *transverse* when
the images of the derivatives of `u` at `z` and at `w` are complementary, that is when
`(a, b) ↦ du(z) a + du(w) b` is a bijection `E × E → F`.

This file proves that an immersion of class `C¹` near a compact set `K` can be changed by an
arbitrarily `C¹`-small smooth map `h`, supported in a prescribed neighbourhood of the points of `K`
involved in double points, so that all double points of `u + h` in `K` are transverse
(`TauCeti.exists_contDiff_forall_bijective_coprod_fderiv`). The double points of `u` itself are
arbitrary: they may be tangencies of any order, or fail to be isolated. Transverse double points in
a compact set are finitely many (`IsCompact.finite_doublePoints_of_injective_coprod_fderiv`).

If `u` has only finitely many double points in `K`, the derivative of the perturbation can moreover
be made to vanish at the points involved in the double points of `u + h`
(`TauCeti.exists_contDiff_forall_bijective_coprod_fderiv_of_finite`). So `u + h` has the same
tangent planes there as `u`: for instance, if `u` is holomorphic near its double points, the
derivatives of `u + h` at its double points are complex linear.

Near a double point `(a, b)` of `u`, translate the sheet through `a` by a small vector `y`, cut off
away from `a`. The new double points near `(a, b)` are the solutions of `u z - u w = - y`, so by
Sard's theorem in equal dimensions they are transverse for almost every `y`. Transversality on a
compact set of pairs is an open condition on the perturbation, so finitely many such translations
can be made one after the other, and the uniform local injectivity of immersions shows that no other
double points appear.

## Main results

* `IsCompact.finite_doublePoints_of_injective_coprod_fderiv`: double points in a compact set at
  which the two derivatives have independent images, transverse ones in particular, are finitely
  many.
* `IsCompact.exists_pos_forall_mem_of_add_eq_add`: the double points of a `C¹`-small perturbation of
  an immersion are close to the old ones.
* `TauCeti.exists_contDiff_forall_bijective_coprod_fderiv`: a small perturbation of an immersion
  has only transverse double points.
* `TauCeti.exists_contDiff_forall_bijective_coprod_fderiv_of_finite`: if the immersion has finitely
  many double points, the derivative of the perturbation can be made to vanish at the new ones.

## References

* H. Whitney, *The self-intersections of a smooth `n`-manifold in `2n`-space*, Ann. of Math. 45
  (1944), 220–246, §2.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §2.
-/

public section

open Filter Function Metric Module Set Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {K : Set E}

variable [FiniteDimensional ℝ E]

/-- The double points of an immersion in a compact set form a compact set. -/
theorem _root_.IsCompact.isCompact_doublePoints (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (himm : ∀ z ∈ K, Injective (fderiv ℝ u z)) :
    IsCompact {q ∈ K.offDiag | u q.1 = u q.2} := by
  convert hK.isCompact_setOf_apply_eq_and_ne
    (fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_ using 1
  · ext q
    simp only [mem_offDiag, mem_ofPred_eq]
    tauto
  · obtain ⟨t, ht, hinj⟩ := (hu z hz).contDiffWithinAt.exists_nhdsWithin_injOn one_ne_zero
      convex_univ (mem_univ z) uniqueDiffWithinAt_univ (by simpa using himm z hz)
    exact ⟨t, mem_nhdsWithin_of_mem_nhds (by simpa using ht), hinj⟩

/-- **Transverse double points in a compact set are finitely many.** Let `u` be `C¹` at the points
of the compact set `K` and immersive there. If at every double point `(z, w)` of `u` in `K` the map
`(a, b) ↦ du(z) a + du(w) b` is injective, as it is at a transverse double point, there are finitely
many double points of `u` in `K`. -/
theorem _root_.IsCompact.finite_doublePoints_of_injective_coprod_fderiv (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (himm : ∀ z ∈ K, Injective (fderiv ℝ u z))
    (h : ∀ q ∈ K.offDiag, u q.1 = u q.2 →
      Injective ((fderiv ℝ u q.1).coprod (fderiv ℝ u q.2))) :
    {q ∈ K.offDiag | u q.1 = u q.2}.Finite := by
  have hd {z : E} (hz : z ∈ K) := (hu z hz).hasStrictFDerivAt_fderiv one_ne_zero
  set D : Set (E × E) := {q ∈ K.offDiag | u q.1 = u q.2}
  have hc : IsCompact D := hK.isCompact_doublePoints hu himm
  have hS : D ∩ (fun p : E × E ↦ u p.1 - u p.2) ⁻¹' {0} = D :=
    inter_eq_left.2 fun q (hq : q ∈ D) ↦ sub_eq_zero.2 hq.2
  rw [← hS] at hc ⊢
  refine hc.finite_inter_preimage_of_hasFDerivAt
    (f' := fun q ↦ (fderiv ℝ u q.1).coprod (-fderiv ℝ u q.2))
    (fun q (hq : q ∈ D ∩ _) ↦
      ((hd hq.1.1.1).comp_fst_sub_comp_snd (hd hq.1.1.2.1)).hasFDerivAt)
    fun q (hq : q ∈ D ∩ _) ↦ ?_
  obtain ⟨C, -, hC⟩ := (LinearMap.injective_iff_antilipschitz _).1
    ((ContinuousLinearMap.injective_coprod_neg_iff _ _).2 (h q hq.1.1 hq.1.2))
  exact ⟨C, hC⟩

/-! ### Double points of a small perturbation -/

/-- **The double points of a `C¹`-small perturbation are close to the old ones.** Let `u` be `C¹` at
the points of the compact set `K` and immersive there, and let `Ω` be an open set of pairs
containing the double points of `u` in `K`. If `h` and its derivative are small enough, then `Ω`
also contains the double points of `u + h` in `K`. -/
theorem _root_.IsCompact.exists_pos_forall_mem_of_add_eq_add (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (himm : ∀ z ∈ K, Injective (fderiv ℝ u z))
    {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hD : ∀ q ∈ K.offDiag, u q.1 = u q.2 → q ∈ Ω) :
    ∃ δ > 0, ∀ h : E → F, Differentiable ℝ h → (∀ z, ‖h z‖ ≤ δ) → (∀ z, ‖fderiv ℝ h z‖ ≤ δ) →
      ∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 → q ∈ Ω := by
  suffices H : ∃ δ > 0, ∀ h : E → F, Differentiable ℝ h → (∀ z, ‖h z‖ ≤ δ) →
      (∀ z, ‖fderiv ℝ h z‖ ≤ δ) → ∀ q ∈ (K ×ˢ K) \ Ω, u q.1 + h q.1 = u q.2 + h q.2 → q.1 = q.2 by
    obtain ⟨δ, hδ, H⟩ := H
    exact ⟨δ, hδ, fun h hh h₀ h₁ q hq hq' ↦ by_contra fun hqΩ ↦
      hq.2.2 (H h hh h₀ h₁ q ⟨⟨hq.1, hq.2.1⟩, hqΩ⟩ hq')⟩
  refine ((hK.prod hK).diff hΩ).induction_on ⟨1, one_pos, by simp⟩ ?_ ?_ fun q hq ↦ ?_
  · rintro s t hst ⟨δ, hδ, H⟩
    exact ⟨δ, hδ, fun h hh h₀ h₁ q hq ↦ H h hh h₀ h₁ q (hst hq)⟩
  · rintro s t ⟨δ, hδ, H⟩ ⟨δ', hδ', H'⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun h hh h₀ h₁ q hq ↦ hq.elim ?_ ?_⟩
    · exact H h hh (fun z ↦ (h₀ z).trans (min_le_left _ _))
        (fun z ↦ (h₁ z).trans (min_le_left _ _)) q
    · exact H' h hh (fun z ↦ (h₀ z).trans (min_le_right _ _))
        (fun z ↦ (h₁ z).trans (min_le_right _ _)) q
  · by_cases hne : u q.1 = u q.2
    · -- Near the diagonal use local injectivity.
      have hq' : q.1 = q.2 := by_contra fun h ↦ hq.2 (hD q ⟨hq.1.1, hq.1.2, h⟩ hne)
      obtain ⟨t, ht, δ, hδ, H⟩ := ((hu _ hq.1.1).hasStrictFDerivAt_fderiv
        one_ne_zero).exists_mem_nhds_forall_injOn_add (himm _ hq.1.1)
      exact ⟨t ×ˢ t, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds ht (hq' ▸ ht)), δ, hδ,
        fun h hh _ h₁ p hp ↦ H h
          (lipschitzWith_of_nnNorm_fderiv_le hh fun z ↦ mod_cast h₁ z).lipschitzOnWith hp.1 hp.2⟩
    · -- Elsewhere the two values of `u` are a definite distance apart.
      have hpos : 0 < ‖u q.1 - u q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hc : ContinuousAt (fun p : E × E ↦ ‖u p.1 - u p.2‖) q :=
        (((hu _ hq.1.1).continuousAt.comp continuousAt_fst).sub
          ((hu _ hq.1.2).continuousAt.comp continuousAt_snd)).norm
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hc.eventually_const_lt (half_lt_self hpos)),
        ‖u q.1 - u q.2‖ / 4, by positivity, fun h _ h₀ _ p hp hp' ↦ ?_⟩
      have h₁ : ‖u p.1 - u p.2‖ = ‖h p.2 - h p.1‖ := by
        rw [sub_eq_sub_iff_add_eq_add.2 (hp'.trans (add_comm _ _))]
      have h₂ := norm_sub_le (h p.2) (h p.1)
      have h₃ : ‖u q.1 - u q.2‖ / 2 < ‖u p.1 - u p.2‖ := hp
      linarith [h₀ p.1, h₀ p.2]

/-! ### Transversality in a family -/

/-- **Transversality on a compact set of pairs is an open condition.** Let `(x, z) ↦ Φ x z` be `C¹`
at `(x₀, z)` and `(x₀, w)` for the pairs `(z, w)` in a compact set `Q`. If the double points of
`Φ x₀` in `Q` are transverse, so are those of `Φ x` for `x` near `x₀`. -/
private theorem eventually_forall_injective_coprod_fderiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Φ : X → E → F} {x₀ : X} {Q : Set (E × E)} (hQ : IsCompact Q)
    (hΦ : ∀ q ∈ Q, ContDiffAt ℝ 1 (uncurry Φ) (x₀, q.1) ∧ ContDiffAt ℝ 1 (uncurry Φ) (x₀, q.2))
    (h₀ : ∀ q ∈ Q, Φ x₀ q.1 = Φ x₀ q.2 →
      Injective ((fderiv ℝ (Φ x₀) q.1).coprod (fderiv ℝ (Φ x₀) q.2))) :
    ∀ᶠ x in 𝓝 x₀, ∀ q ∈ Q, Φ x q.1 = Φ x q.2 →
      Injective ((fderiv ℝ (Φ x) q.1).coprod (fderiv ℝ (Φ x) q.2)) := by
  refine hQ.eventually_forall_of_forall_eventually fun q hq ↦ ?_
  have hfst : ContinuousAt (fun p : X × E × E ↦ (p.1, p.2.1)) (x₀, q) := by fun_prop
  have hsnd : ContinuousAt (fun p : X × E × E ↦ (p.1, p.2.2)) (x₀, q) := by fun_prop
  by_cases hne : Φ x₀ q.1 = Φ x₀ q.2
  · have hcont : ContinuousAt (fun p : X × E × E ↦
        (fderiv ℝ (Φ p.1) p.2.1).coprod (fderiv ℝ (Φ p.1) p.2.2)) (x₀, q) :=
      (ContinuousLinearMap.coprodEquivL ℝ).continuous.continuousAt.comp
        ((((hΦ q hq).1.fderiv_slice (m := 0) (by simp)).continuousAt.comp_of_eq hfst rfl).prodMk
          (((hΦ q hq).2.fderiv_slice (m := 0) (by simp)).continuousAt.comp_of_eq hsnd rfl))
    exact (hcont.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (h₀ q hq hne))).mono
      fun _ h _ ↦ h
  · exact ((((hΦ q hq).1.continuousAt.comp_of_eq hfst rfl).prodMk
      ((hΦ q hq).2.continuousAt.comp_of_eq hsnd rfl)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)).mono fun _ h h' ↦ absurd h' h

variable [FiniteDimensional ℝ F]

/-- **Transversality is dense in the translations of one sheet.** Let `b : E → ℝ` be a cutoff with
`b z - b w = 1` for `(z, w)` near each pair in `Q`. Then the double points in `Q` of the map
`z ↦ v z + b z • y` are transverse for a dense set of `y`. -/
private theorem dense_setOf_forall_injective_coprod_fderiv (hdim : 2 * finrank ℝ E = finrank ℝ F)
    {v : E → F} {b : E → ℝ} {Q : Set (E × E)}
    (hv : ∀ q ∈ Q, ContDiffAt ℝ 1 v q.1 ∧ ContDiffAt ℝ 1 v q.2)
    (hb : ContDiff ℝ 1 b) (hQ : ∀ q ∈ Q, ∀ᶠ p in 𝓝 q, b p.1 - b p.2 = 1) :
    Dense {y : F | ∀ q ∈ Q, v q.1 + b q.1 • y = v q.2 + b q.2 • y →
      Injective ((fderiv ℝ (fun z ↦ v z + b z • y) q.1).coprod
        (fderiv ℝ (fun z ↦ v z + b z • y) q.2))} := by
  borelize E F
  have hfin : finrank ℝ (E × E) = finrank ℝ F := by rw [finrank_prod, ← hdim, two_mul]
  let G' : E × E → E × E →L[ℝ] F := fun q ↦ (fderiv ℝ v q.1).coprod (-fderiv ℝ v q.2)
  have hG {q : E × E} (hq : q ∈ Q) : HasFDerivAt (fun p : E × E ↦ v p.1 - v p.2) (G' q) q :=
    (((hv q hq).1.hasStrictFDerivAt_fderiv one_ne_zero).comp_fst_sub_comp_snd
      ((hv q hq).2.hasStrictFDerivAt_fderiv one_ne_zero)).hasFDerivAt
  -- By Sard's theorem a dense set of `y` are regular values of the difference map, up to sign.
  refine (dense_setOf_forall_surjective_fderiv (s := Q)
    (fun q hq ↦ (hG hq).fun_neg.differentiableAt) hfin).mono fun y hy q hq h ↦ ?_
  -- At a double point of the translated map, `y` is minus the difference of `v`.
  have hy' : -(v q.1 - v q.2) = y := by
    have h₁ : (b q.1 - b q.2) • y = y := by rw [(hQ q hq).self_of_nhds, one_smul]
    rw [sub_smul] at h₁
    rw [← h₁, neg_sub, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  have hsurj : Surjective (-G' q) := (hG hq).fun_neg.fderiv ▸ hy q hq hy'
  -- Near `q` the two difference maps differ by the constant `y`, so their derivatives agree.
  have hw {z : E} (hz : ContDiffAt ℝ 1 v z) :
      HasStrictFDerivAt (fun z ↦ v z + b z • y) (fderiv ℝ (fun z ↦ v z + b z • y) z) z :=
    (hz.add (hb.contDiffAt.smul contDiffAt_const)).hasStrictFDerivAt_fderiv one_ne_zero
  have hD := ((hw (hv q hq).1).comp_fst_sub_comp_snd (hw (hv q hq).2)).hasFDerivAt.unique
    (((hG hq).add_const y).congr_of_eventuallyEq ((hQ q hq).mono fun p hp ↦ by
      have h₁ : (b p.1 - b p.2) • y = y := by rw [hp, one_smul]
      rw [sub_smul] at h₁
      simp only [add_sub_add_comm, h₁]))
  have hinj : Injective (-G' q) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := ((-G' q : E × E →L[ℝ] F) : E × E →ₗ[ℝ] F))).2 hsurj
  refine ((ContinuousLinearMap.bijective_coprod_neg_iff _ _).1 ?_).injective
  rw [hD]
  exact ⟨fun a b hab ↦ hinj (by simpa using hab), fun x ↦ (hsurj (-x)).imp fun a ha ↦ by
    simpa [neg_eq_iff_eq_neg] using ha⟩

/-- A smooth cutoff separating two points `a ≠ b`: it is supported in a compact subset of a given
neighbourhood `N` of `a`, it is locally constant near a given finite set `A`, and
`β z - β w = 1` for `(z, w)` near a compact neighbourhood of `(a, b)`. -/
private theorem exists_contDiff_sub_eq_one {a b : E} (hab : a ≠ b) {N A : Set E} (hN : N ∈ 𝓝 a)
    (hA : A.Finite) :
    ∃ (β : E → ℝ) (W : Set E) (Q : Set (E × E)),
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ N ∧
      IsOpen W ∧ A ⊆ W ∧ (∀ z ∈ W, fderiv ℝ β z = 0) ∧
      Q ∈ 𝓝 (a, b) ∧ IsCompact Q ∧ ∀ q ∈ Q, ∀ᶠ p in 𝓝 q, β p.1 - β p.2 = 1 := by
  obtain ⟨r, hr, hrN⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hN
    (((hA.sdiff (t := {a})).insert b).isClosed.isOpen_compl.mem_nhds (x := a) (by simp [hab])))
  let β : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβ₀ : ∀ p ∈ (closedBall a r)ᶜ, β p = 0 := fun p hp ↦ β.zero_of_le_dist (not_le.1 hp).le
  have hW : IsOpen (ball a (r / 2) ×ˢ (closedBall a r)ᶜ) :=
    isOpen_ball.prod isClosed_closedBall.isOpen_compl
  obtain ⟨Q, hQ, hQW, hQc⟩ := local_compact_nhds
    (hW.mem_nhds (x := (a, b)) ⟨mem_ball_self (half_pos hr), fun h ↦ (hrN h).2 (by simp)⟩)
  refine ⟨β, ball a (r / 2) ∪ (closedBall a r)ᶜ, Q, β.contDiff, β.hasCompactSupport,
    β.tsupport_eq ▸ hrN.trans inter_subset_left,
    isOpen_ball.union isClosed_closedBall.isOpen_compl, fun x hx ↦ ?_, ?_, hQ, hQc, fun q hq ↦ ?_⟩
  · by_cases hxa : x = a
    · exact Or.inl (hxa ▸ mem_ball_self (half_pos hr))
    · exact Or.inr fun h ↦ (hrN h).2 (Or.inr ⟨hx, hxa⟩)
  · rintro z (hz | hz)
    · exact (β.eventuallyEq_one_of_mem_ball hz).fderiv_eq.trans (fderiv_const_apply _)
    · exact (eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hz)
        hβ₀).fderiv_eq.trans (fderiv_const_apply _)
  · filter_upwards [hW.mem_nhds (hQW hq)] with p hp
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hp.1), hβ₀ _ hp.2, sub_zero]

/-- **Transverse double points for a dense set of parameters.** Let `Q i` be finitely many compact
sets of pairs of points of `K`, and `β i` smooth cutoffs with `β i z - β i w = 1` near `Q i`. For a
dense set of `c` the double points of `z ↦ u z + ∑ i, β i z • c i` in all the `Q i` are
transverse. -/
private theorem dense_setOf_forall_sum_smul (hdim : 2 * finrank ℝ E = finrank ℝ F)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) {ι : Type*} [Fintype ι] {β : ι → E → ℝ}
    (hβ : ∀ i, ContDiff ℝ ∞ (β i)) {Q : ι → Set (E × E)} (hQc : ∀ i, IsCompact (Q i))
    (hQK : ∀ i, Q i ⊆ K ×ˢ K) (hQ : ∀ i, ∀ q ∈ Q i, ∀ᶠ p in 𝓝 q, β i p.1 - β i p.2 = 1) :
    Dense {c : ι → F | ∀ i, ∀ q ∈ Q i,
      u q.1 + ∑ j, β j q.1 • c j = u q.2 + ∑ j, β j q.2 • c j →
        Injective ((fderiv ℝ (fun z ↦ u z + ∑ j, β j z • c j) q.1).coprod
          (fderiv ℝ (fun z ↦ u z + ∑ j, β j z • c j) q.2))} := by
  classical
  have hΦ (c : ι → F) {z : E} (hz : z ∈ K) :
      ContDiffAt ℝ 1 (uncurry fun (c : ι → F) z ↦ u z + ∑ j, β j z • c j) (c, z) :=
    ((hu z hz).comp (c, z) contDiffAt_snd).add
      ((contDiff_uncurry_sum_smul hβ).of_le (by simp)).contDiffAt
  have := FiniteDimensional.completeSpace ℝ F
  rw [ofPred_forall]
  refine dense_iInter_of_isOpen (fun i ↦ isOpen_iff_eventually.2 fun c hc ↦
    eventually_forall_injective_coprod_fderiv (hQc i)
      (fun q hq ↦ ⟨hΦ c (hQK i hq).1, hΦ c (hQK i hq).2⟩) hc) fun i ↦ ?_
  -- Vary only the `i`-th vector.
  have hv (c : ι → F) {z : E} (hz : z ∈ K) :
      ContDiffAt ℝ 1 (fun z ↦ u z + ∑ j, β j z • c j) z :=
    (hΦ c hz).comp z (contDiffAt_const.prodMk contDiffAt_id)
  refine fun c ↦ mem_closure_iff_nhds.2 fun V hV ↦ ?_
  have hcont : Continuous fun y : F ↦ c + Pi.single i y :=
    continuous_const.add (continuous_single (A := fun _ : ι ↦ F) i)
  obtain ⟨y, hy, hyV⟩ := (dense_setOf_forall_injective_coprod_fderiv hdim
    (fun q hq ↦ ⟨hv c (hQK i hq).1, hv c (hQK i hq).2⟩) ((hβ i).of_le (by simp))
    (hQ i)).inter_nhds_nonempty (hcont.continuousAt (x := 0) (by simpa using hV))
  have hsum (z : E) : u z + ∑ j, β j z • (c + Pi.single i y : ι → F) j =
      u z + ∑ j, β j z • c j + β i z • y := by
    simp [Pi.single_apply, smul_add, Finset.sum_add_distrib, add_assoc]
  refine ⟨_, hyV, ?_⟩
  simpa only [mem_ofPred_eq, hsum] using hy

/-! ### The perturbation -/

/-- The perturbation theorem, with a perturbation which is locally constant on a neighbourhood `W`
of a given finite set. The neighbourhood does not depend on the size of the perturbation. -/
private theorem exists_isOpen_forall_exists_contDiff (hdim : 2 * finrank ℝ E = finrank ℝ F)
    (hK : IsCompact K) (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z)
    (himm : ∀ z ∈ K, Injective (fderiv ℝ u z)) {N A : Set E}
    (hN : ∀ q ∈ K.offDiag, u q.1 = u q.2 → N ∈ 𝓝 q.1) (hA : A.Finite) :
    ∃ W, IsOpen W ∧ A ⊆ W ∧ ∀ δ > 0, ∃ h : E → F,
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧
      (∀ z, ‖h z‖ < δ ∧ ‖fderiv ℝ h z‖ < δ) ∧ (∀ z ∈ W, fderiv ℝ h z = 0) ∧
      (∀ z ∈ K, Injective (fderiv ℝ (fun z ↦ u z + h z) z)) ∧
      ∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 →
        Bijective ((fderiv ℝ (fun z ↦ u z + h z) q.1).coprod
          (fderiv ℝ (fun z ↦ u z + h z) q.2)) := by
  -- Choose cutoffs and compact neighbourhoods for finitely many double points covering them all.
  choose! β W Q hβ hβc hβN hWo hAW hW hQ hQc hQβ using fun (p : E × E)
    (hp : p ∈ {q ∈ K.offDiag | u q.1 = u q.2}) ↦
      exists_contDiff_sub_eq_one hp.1.2.2 (hN p hp.1 hp.2) hA
  obtain ⟨t, htD, htc⟩ := (hK.isCompact_doublePoints hu himm).elim_nhds_subcover
    (fun p ↦ interior (Q p)) fun p hp ↦ interior_mem_nhds.2 (hQ p hp)
  have hβt (i : t) : ContDiff ℝ ∞ (β i) := hβ i (htD i i.property)
  refine ⟨⋂ p ∈ t, W p, isOpen_biInter_finset fun p hp ↦ hWo p (htD p hp),
    subset_iInter₂ fun p hp ↦ hAW p (htD p hp), fun δ hδ ↦ ?_⟩
  -- For small `c` the perturbation is immersive, with no double point outside the neighbourhoods.
  have himm' : ∀ᶠ c in 𝓝 (0 : t → F), ∀ z ∈ K,
      Injective (fderiv ℝ (fun z ↦ u z + ∑ i : t, β i z • c i) z) := by
    refine hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hΦ : ContDiffAt ℝ 1 (uncurry fun (c : t → F) z ↦ u z + ∑ i : t, β i z • c i) (0, z) :=
      ((hu z hz).comp ((0 : t → F), z) contDiffAt_snd).add
        ((contDiff_uncurry_sum_smul hβt).of_le (by simp)).contDiffAt
    refine (hΦ.fderiv_slice (m := 0) (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    simpa using himm z hz
  obtain ⟨δ', hδ', hoff⟩ := hK.exists_pos_forall_mem_of_add_eq_add hu himm
    (isOpen_biUnion fun p (_ : p ∈ t) ↦ isOpen_interior (s := Q p)) fun q hq h ↦ htc ⟨hq, h⟩
  -- A generic small `c` makes the double points in the neighbourhoods transverse.
  obtain ⟨c, hc, hsmall, hinj⟩ := (dense_setOf_forall_sum_smul hdim hu hβt
    (fun i : t ↦ (hQc i (htD i i.property)).inter (hK.prod hK)) (fun i ↦ inter_subset_right)
    fun i q hq ↦ hQβ i (htD i i.property) q hq.1).inter_nhds_nonempty
      ((eventually_forall_norm_sum_smul_lt (fun i ↦ (hβt i).of_le (by simp))
        (fun i : t ↦ hβc i (htD i i.property))
        (lt_min hδ hδ')).and himm')
  have hsupp : support (fun z ↦ ∑ i : t, β i z • c i) ⊆ ⋃ i : t, tsupport (β i) := fun z hz ↦ by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact mem_iUnion.2 ⟨i, subset_tsupport _ fun h ↦ hi (by simp [h])⟩
  have hcomp : IsCompact (⋃ i : t, tsupport (β i)) :=
    isCompact_iUnion fun i ↦ hβc i (htD i i.property)
  have hsm : ContDiff ℝ ∞ fun z ↦ ∑ i : t, β i z • c i :=
    (contDiff_uncurry_sum_smul hβt).comp (contDiff_prodMk_right c)
  refine ⟨fun z ↦ ∑ i : t, β i z • c i, hsm, .of_support_subset_isCompact hcomp hsupp,
    (closure_minimal hsupp hcomp.isClosed).trans (iUnion_subset fun i ↦ hβN i (htD i i.property)),
    fun z ↦ ⟨(hsmall z).1.trans_le (min_le_left _ _), (hsmall z).2.trans_le (min_le_left _ _)⟩,
    fun z hz ↦ ?_, hinj, fun q hq h ↦ ?_⟩
  · rw [fderiv_sum_smul fun i ↦ (hβt i).differentiable (by simp) z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hW i (htD i i.property) z (mem_iInter₂.1 hz i i.property),
      ContinuousLinearMap.zero_smulRight]
  · obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hoff _ (hsm.differentiable (by simp))
      (fun z ↦ (hsmall z).1.le.trans (min_le_right _ _))
      (fun z ↦ (hsmall z).2.le.trans (min_le_right _ _)) q hq h)
    have hi := hc ⟨p, hp⟩ q ⟨interior_subset hqp, hq.1, hq.2.1⟩ h
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod, ← hdim, two_mul])).1 hi⟩

/-- **Immersions have transverse double points after a small perturbation** (Whitney). Let
`dim F = 2 * dim E`, let `u : E → F` be `C¹` at the points of a compact set `K` and immersive there,
and let `N` be a neighbourhood of every point of `K` which has the same image as another point of
`K`. Then there is a smooth map `h`, supported in a compact subset of `N` and arbitrarily small
together with its derivative, such that `u + h` is immersive on `K` and all its double points in `K`
are transverse. By `IsCompact.finite_doublePoints_of_injective_coprod_fderiv` there are finitely
many of them. -/
theorem exists_contDiff_forall_bijective_coprod_fderiv (hdim : 2 * finrank ℝ E = finrank ℝ F)
    (hK : IsCompact K) (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z)
    (himm : ∀ z ∈ K, Injective (fderiv ℝ u z)) {N : Set E}
    (hN : ∀ q ∈ K.offDiag, u q.1 = u q.2 → N ∈ 𝓝 q.1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E → F, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧
      (∀ z, ‖h z‖ < δ ∧ ‖fderiv ℝ h z‖ < δ) ∧
      (∀ z ∈ K, Injective (fderiv ℝ (fun z ↦ u z + h z) z)) ∧
      ∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 →
        Bijective ((fderiv ℝ (fun z ↦ u z + h z) q.1).coprod
          (fderiv ℝ (fun z ↦ u z + h z) q.2)) := by
  obtain ⟨W, -, -, H⟩ := exists_isOpen_forall_exists_contDiff hdim hK hu himm hN finite_empty
  obtain ⟨h, h₁, h₂, h₃, h₄, -, h₅⟩ := H δ hδ
  exact ⟨h, h₁, h₂, h₃, h₄, h₅⟩

/-- **Perturbing finitely many double points, with vanishing derivative at the new ones.** If the
immersion `u` has only finitely many double points in `K`, the perturbation `h` of
`TauCeti.exists_contDiff_forall_bijective_coprod_fderiv` can be chosen with vanishing derivative at
the double points of `u + h`. So the two sheets of `u + h` at a double point have the same tangent
spaces as `u` at the same two points of the source; for instance, tangent planes of `u` which are
complex lines stay complex lines there. -/
theorem exists_contDiff_forall_bijective_coprod_fderiv_of_finite
    (hdim : 2 * finrank ℝ E = finrank ℝ F) (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (himm : ∀ z ∈ K, Injective (fderiv ℝ u z))
    (hfin : {q ∈ K.offDiag | u q.1 = u q.2}.Finite) {N : Set E}
    (hN : ∀ q ∈ K.offDiag, u q.1 = u q.2 → N ∈ 𝓝 q.1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E → F, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧
      (∀ z, ‖h z‖ < δ ∧ ‖fderiv ℝ h z‖ < δ) ∧
      (∀ z ∈ K, Injective (fderiv ℝ (fun z ↦ u z + h z) z)) ∧
      ∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 →
        fderiv ℝ h q.1 = 0 ∧ fderiv ℝ h q.2 = 0 ∧
        Bijective ((fderiv ℝ u q.1).coprod (fderiv ℝ u q.2)) := by
  obtain ⟨W, hWo, hW, H⟩ := exists_isOpen_forall_exists_contDiff hdim hK hu himm hN
    ((hfin.image Prod.fst).union (hfin.image Prod.snd))
  obtain ⟨δ', hδ', hoff⟩ := hK.exists_pos_forall_mem_of_add_eq_add hu himm (hWo.prod hWo)
    fun q hq h ↦ ⟨hW (Or.inl ⟨q, ⟨hq, h⟩, rfl⟩), hW (Or.inr ⟨q, ⟨hq, h⟩, rfl⟩)⟩
  obtain ⟨h, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := H (min δ δ') (lt_min hδ hδ')
  have hd := h₁.differentiable (by simp)
  refine ⟨h, h₁, h₂, h₃,
    fun z ↦ ⟨(h₄ z).1.trans_le (min_le_left _ _), (h₄ z).2.trans_le (min_le_left _ _)⟩, h₆,
    fun q hq hq' ↦ ?_⟩
  obtain ⟨hq₁, hq₂⟩ := hoff h hd (fun z ↦ (h₄ z).1.le.trans (min_le_right _ _))
    (fun z ↦ (h₄ z).2.le.trans (min_le_right _ _)) q hq hq'
  have hadd {z : E} (hz : z ∈ K) (hzW : z ∈ W) :
      fderiv ℝ (fun z ↦ u z + h z) z = fderiv ℝ u z := by
    rw [fderiv_fun_add ((hu z hz).differentiableAt one_ne_zero) (hd z), h₅ z hzW, add_zero]
  exact ⟨h₅ _ hq₁, h₅ _ hq₂, hadd hq.1 hq₁ ▸ hadd hq.2.1 hq₂ ▸ h₇ q hq hq'⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Geometry.Symplectic.Complex.HolomorphicGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Calculus.DoublePoints
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
import TauCeti.Analysis.Calculus.FDeriv.Prod.Difference
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod.Bijective
import TauCeti.Topology.Separation.Hausdorff

/-!
# The signed count of double points under perturbation

Let `u : E → V` be an immersion near a compact set `K`, with `dim V = 2 * dim E`. The local
intersection number of its two sheets at a double point `(z, w)`, `z ≠ w`, `u z = u w`, is the local
index there of the difference map `F (z, w) = u z - u w`. This file shows that the sum of these
numbers over the double points in `K` is not changed by `C¹`-small perturbations of `u`, as long as
no double point of `u` involves a boundary point of `K`
(`TauCeti.HomologicalOrientation.exists_pos_forall_finsum_localIndex_eq`). Both `(z, w)` and
`(w, z)` are counted.

By `TauCeti.exists_contDiff_forall_bijective_coprod_fderiv` a small perturbation makes all double
points transverse, and then each of them counts `1` or `-1`
(`TauCeti.HomologicalOrientation.localIndex_eq_one_or_eq_neg_one_of_bijective_coprod`). So
the local intersection numbers of `u`, which may be tangent to itself, are computed by counting
transverse crossings with signs.

For a curve `u : ℂ → ℂ²` which is holomorphic near its double points there is no cancellation. The
perturbation can be chosen with vanishing derivative at the new double points, so the derivatives of
the sheets there are those of the holomorphic `u` and are complex linear, and all crossings of the
perturbed curve count `1`. Thus a holomorphic curve with self-tangencies has arbitrarily small
perturbations with only transverse positive double points, whose number is the sum of the local
intersection numbers of the original curve
(`TauCeti.HomologicalOrientation.exists_contDiff_ncard_doublePoints_eq`). If the curve is moreover
symplectic for the standard form `ω ⊕ ω` of `ℂ²`, a small enough perturbation keeps it symplectic
(`HomologicalOrientation.exists_contDiff_prod_stdComplexSymplecticForm_pos_ncard_doublePoints_eq`).

## Main results

* `TauCeti.HomologicalOrientation.exists_pos_forall_finsum_localIndex_eq`: invariance of the signed
  count of double points under `C¹`-small perturbations.
* `TauCeti.HomologicalOrientation.localIndex_eq_one_or_eq_neg_one_of_bijective_coprod`: a
  transverse double point counts `1` or `-1`.
* `TauCeti.HomologicalOrientation.exists_contDiff_ncard_doublePoints_eq`: the perturbation of a
  holomorphic curve into one with transverse positive double points.
* `HomologicalOrientation.exists_contDiff_prod_stdComplexSymplecticForm_pos_ncard_doublePoints_eq`:
  the same perturbation of a symplectic curve, which stays symplectic.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix E.2 (the perturbation of a curve in a four-manifold into an
  immersed one with transverse self-intersections).
* H. Whitney, *The self-intersections of a smooth `n`-manifold in `2n`-space*, Ann. of Math. 45
  (1944), 220–246.
-/

public section

noncomputable section

open Filter Function Module Set Topology TopologicalSpace
open scoped ContDiff

namespace TauCeti

namespace HomologicalOrientation

section Real

/-- **A transverse double point counts `1` or `-1`.** Let `u₁` and `u₂` have strict derivatives `A`
at `q.1` and `B` at `q.2` such that `(a, b) ↦ A a + B b` is bijective. If `F` agrees near `q` with
the difference map `(a, b) ↦ u₁ a - u₂ b`, its local index at `q` is `1` or `-1`. With `u₁ = u₂` a
`C¹` map, this applies at a transverse double point. -/
theorem localIndex_eq_one_or_eq_neg_one_of_bijective_coprod {E E' V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (o : HomologicalOrientation (E × E') (E × E') n)
    (o' : HomologicalOrientation V V n) (hV : finrank ℝ V = n) {u₁ : E → V} {u₂ : E' → V}
    {q : E × E'} {A : E →L[ℝ] V} {B : E' →L[ℝ] V} (h₁ : HasStrictFDerivAt u₁ A q.1)
    (h₂ : HasStrictFDerivAt u₂ B q.2) (hq : Bijective (A.coprod B)) {F : C(E × E', V)}
    (hF : ∀ᶠ p in 𝓝 q, F p = u₁ p.1 - u₂ p.2) :
    o.localIndex o' F q = 1 ∨ o.localIndex o' F q = -1 := by
  have hbij := (ContinuousLinearMap.bijective_coprod_neg_iff _ _).2 hq
  have := FiniteDimensional.completeSpace ℝ (E × E')
  have := FiniteDimensional.completeSpace ℝ V
  let e : (E × E') ≃L[ℝ] V := .ofBijective (A.coprod (-B)) (LinearMap.ker_eq_bot.2 hbij.injective)
    (LinearMap.range_eq_top.2 hbij.surjective)
  have hd : HasStrictFDerivAt F (e : E × E' →L[ℝ] V) q := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (h₁.comp_fst_sub_comp_snd h₂).congr_of_eventuallyEq (hF.mono fun _ hp ↦ hp.symm)
  exact o.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o' hV (s := {q})
    (fun p hp ↦ ⟨hd.toOpenPartialHomeomorph F, mem_singleton_iff.1 hp ▸
      hd.mem_toOpenPartialHomeomorph_source, hd.toOpenPartialHomeomorph_coe.symm⟩)
    (mem_singleton q)

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  (o : HomologicalOrientation (E × E) (E × E) n) (o' : HomologicalOrientation V V n)
  {u : E → V} {K : Set E}

/-- The local intersection numbers of `u` at its double points in `K` add up to the local degree at
`0` of the difference map on an open set `Ω` which contains exactly these pairs. -/
private theorem finsum_localIndex_eq_localDegree (hE : finrank ℝ (E × E) = n)
    (hV : finrank ℝ V = n) {Ω : Opens (E × E)} (hΩK : (Ω : Set (E × E)) ⊆ K.offDiag)
    (hD : ∀ q ∈ K.offDiag, u q.1 = u q.2 → q ∈ Ω)
    (hfin : {q ∈ K.offDiag | u q.1 = u q.2}.Finite) {F : C(E × E, V)}
    (hF : ∀ q ∈ K ×ˢ K, F q = u q.1 - u q.2) :
    ∑ᶠ q ∈ {q ∈ K.offDiag | u q.1 = u q.2}, o.localIndex o' F q =
      (o.comap Ω.isOpenEmbedding').localDegree o' hE (F.restrict Ω) 0 := by
  have hS : F ⁻¹' {0} ∩ Ω = {q ∈ K.offDiag | u q.1 = u q.2} := by
    ext q
    constructor
    · rintro ⟨h, hq⟩
      have hqK := hΩK hq
      exact ⟨hqK, sub_eq_zero.1 ((hF q ⟨hqK.1, hqK.2.1⟩).symm.trans h)⟩
    · rintro ⟨hq, h⟩
      exact ⟨(hF q ⟨hq.1, hq.2.1⟩).trans (sub_eq_zero.2 h), hD q hq h⟩
  rw [o.localDegree_restrict_eq_sum_localIndex o' hE hV (hS ▸ hfin),
    ← finsum_mem_eq_finite_toFinset_sum, hS]

/-- **The signed count of double points is invariant under `C¹`-small perturbations.** Let `u` be
`C¹` at the points of the compact set `K` and immersive there, with finitely many double points in
`K`, none of which involves a boundary point of `K`. For every small enough `h`, with small
derivative, for which `u + h` also has finitely many double points in `K`, the local intersection
numbers at the double points of `u + h` in `K` have the same sum as those of `u`. -/
theorem exists_pos_forall_finsum_localIndex_eq (hE : finrank ℝ (E × E) = n)
    (hV : finrank ℝ V = n) (hK : IsCompact K) (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z)
    (himm : ∀ z ∈ K, Injective (fderiv ℝ u z))
    (hint : ∀ q ∈ K.offDiag, u q.1 = u q.2 → K ∈ 𝓝 q.1)
    (hfin : {q ∈ K.offDiag | u q.1 = u q.2}.Finite) :
    ∃ δ > 0, ∀ h : E → V, Differentiable ℝ h → (∀ z, ‖h z‖ ≤ δ) → (∀ z, ‖fderiv ℝ h z‖ ≤ δ) →
      {q ∈ K.offDiag | u q.1 + h q.1 = u q.2 + h q.2}.Finite →
      ∀ F G : C(E × E, V), (∀ q ∈ K ×ˢ K, F q = u q.1 - u q.2) →
        (∀ q ∈ K ×ˢ K, G q = u q.1 + h q.1 - (u q.2 + h q.2)) →
        ∑ᶠ q ∈ {q ∈ K.offDiag | u q.1 + h q.1 = u q.2 + h q.2}, o.localIndex o' G q =
          ∑ᶠ q ∈ {q ∈ K.offDiag | u q.1 = u q.2}, o.localIndex o' F q := by
  -- An isolating open set for the double points of `u`, away from the diagonal.
  obtain ⟨Ω, hΩ, hDΩ, hΩK, hΩc⟩ := exists_open_between_and_isCompact_closure hfin.isCompact
    (isOpen_interior (s := K)).offDiag fun q hq ↦ ⟨mem_interior_iff_mem_nhds.2 (hint q hq.1 hq.2),
      mem_interior_iff_mem_nhds.2 (hint q.swap ⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩ hq.2.symm),
      hq.1.2.2⟩
  replace hΩK : closure Ω ⊆ K.offDiag := hΩK.trans (offDiag_mono interior_subset)
  obtain ⟨δ, hδ, hoff⟩ := hK.exists_pos_forall_mem_of_add_eq_add hu himm hΩ
    fun q hq h ↦ hDΩ ⟨hq, h⟩
  -- On its frontier the two values of `u` are a definite distance `b` apart.
  have hfr : IsCompact (frontier Ω) := hΩc.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hfrK : ∀ q ∈ frontier Ω, q ∈ K.offDiag := fun q hq ↦ hΩK (frontier_subset_closure hq)
  have hc : ContinuousOn (fun q : E × E ↦ ‖u q.1 - u q.2‖) (frontier Ω) := fun q hq ↦
    (((hu _ (hfrK q hq).1).continuousAt.comp continuousAt_fst).sub
      ((hu _ (hfrK q hq).2.1).continuousAt.comp continuousAt_snd)).norm.continuousWithinAt
  obtain ⟨b, hb, hbu⟩ := hfr.exists_forall_le' hc (a := 0) fun q hq ↦
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ (hΩ.frontier_eq ▸ hq).2 (hDΩ ⟨hfrK q hq, h⟩))
  refine ⟨min δ (b / 3), lt_min hδ (by positivity), fun h hh h₀ h₁ hfin' F G hF hG ↦ ?_⟩
  have hsub : (⟨Ω, hΩ⟩ : Opens (E × E)) ≤ (K.offDiag : Set (E × E)) := subset_closure.trans hΩK
  rw [o.finsum_localIndex_eq_localDegree o' hE hV (Ω := ⟨Ω, hΩ⟩) (u := fun z ↦ u z + h z) hsub
      (hoff h hh (fun z ↦ (h₀ z).trans (min_le_left _ _))
        fun z ↦ (h₁ z).trans (min_le_left _ _)) hfin' hG,
    o.finsum_localIndex_eq_localDegree o' hE hV (Ω := ⟨Ω, hΩ⟩) hsub
      (fun q hq h ↦ hDΩ ⟨hq, h⟩) hfin hF]
  -- The two difference maps are close on the frontier, so Rouché's principle applies.
  refine (o.localDegree_restrict_eq_of_norm_sub_lt o' hE hV (U := ⟨Ω, hΩ⟩) hΩc
    fun q hq ↦ ?_).symm
  have hqK := hfrK q hq
  have hle (z : E) : ‖h z‖ ≤ b / 3 := (h₀ z).trans (min_le_right _ _)
  have hdiff : G q - F q = h q.1 - h q.2 := by
    rw [hG q ⟨hqK.1, hqK.2.1⟩, hF q ⟨hqK.1, hqK.2.1⟩]
    abel
  have hFq : b ≤ ‖F q - 0‖ := by
    rw [sub_zero, hF q ⟨hqK.1, hqK.2.1⟩]
    exact hbu q hq
  rw [hdiff]
  linarith [norm_sub_le (h q.1) (h q.2), hle q.1, hle q.2, norm_nonneg (G q - 0)]

end Real

section Holomorphic

variable {n : ℕ} (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n)
  (hn : finrank ℝ (ℂ × ℂ) = n) {u : ℂ → ℂ × ℂ} {K : Set ℂ}

include hn in
/-- For a small perturbation `h` whose derivative vanishes at a transverse double point of `u + h`,
this double point counts `1` if `u` is holomorphic near the points involved in its double points. -/
private theorem exists_pos_forall_localIndex_eq_one (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (himm : ∀ z ∈ K, Injective (fderiv ℝ u z))
    (hint : ∀ q ∈ K.offDiag, u q.1 = u q.2 → K ∈ 𝓝 q.1)
    (hhol : ∀ q ∈ K.offDiag, u q.1 = u q.2 → ∀ᶠ z in 𝓝 q.1, DifferentiableAt ℂ u z) :
    ∃ δ > 0, ∀ h : ℂ → ℂ × ℂ, ContDiff ℝ 1 h → (∀ z, ‖h z‖ ≤ δ) → (∀ z, ‖fderiv ℝ h z‖ ≤ δ) →
      ∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 → fderiv ℝ h q.1 = 0 → fderiv ℝ h q.2 = 0 →
        Injective ((fderiv ℝ u q.1).coprod (fderiv ℝ u q.2)) →
        ∀ G : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ K ×ˢ K, G q = u q.1 + h q.1 - (u q.2 + h q.2)) →
          o.localIndex o G q = 1 := by
  -- The new double points are pairs of interior points of `K` at which `u` is holomorphic.
  let S : Set ℂ := interior K ∩ interior {z | DifferentiableAt ℂ u z}
  have hS : ∀ q ∈ K.offDiag, u q.1 = u q.2 → q.1 ∈ S := fun q hq h ↦
    ⟨mem_interior_iff_mem_nhds.2 (hint q hq h), mem_interior_iff_mem_nhds.2 (hhol q hq h)⟩
  have hSo : IsOpen S := isOpen_interior.inter isOpen_interior
  obtain ⟨δ, hδ, hoff⟩ := hK.exists_pos_forall_mem_of_add_eq_add hu himm (hSo.prod hSo)
    fun q hq h ↦ ⟨hS q hq h, hS q.swap ⟨hq.2.1, hq.1, hq.2.2.symm⟩ h.symm⟩
  refine ⟨δ, hδ, fun h hh h₀ h₁ q hq hq' hq₁ hq₂ hb G hG ↦ ?_⟩
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  obtain ⟨⟨hK₁, hS₁⟩, hK₂, hS₂⟩ := hoff h hd h₀ h₁ q hq hq'
  have hS₁ : DifferentiableAt ℂ u q.1 := interior_subset hS₁
  have hS₂ : DifferentiableAt ℂ u q.2 := interior_subset hS₂
  have hsum {z : ℂ} (hz : DifferentiableAt ℂ u z) (hz' : fderiv ℝ h z = 0) :
      HasFDerivAt (fun z ↦ u z + h z) (fderiv ℂ u z) z :=
    hasFDerivAt_of_restrictScalars ℝ
      ((hz.hasFDerivAt.restrictScalars ℝ).fun_add (hd z).hasFDerivAt) (by rw [hz', add_zero])
  rw [hS₁.fderiv_restrictScalars ℝ, hS₂.fderiv_restrictScalars ℝ] at hb
  exact o.localIndex_eq_one_of_apply_eq_sub_of_injective_coprod hn
    (eventually_of_mem (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hK₁)
      (mem_interior_iff_mem_nhds.1 hK₂)) hG) (hsum hS₁ hq₁) (hsum hS₂ hq₂) hb

include hn in
/-- **Holomorphic self-tangencies split into transverse positive double points.** Let `u : ℂ → ℂ²`
be `C¹` at the points of the compact set `K` and immersive there, with finitely many double points
in `K`, none of which involves a boundary point of `K`, and complex differentiable near the points
involved. For every neighbourhood `N` of these points there are arbitrarily `C¹`-small smooth maps
`h`, supported in a compact subset of `N`, such that `u + h` is immersive on `K` and has finitely
many double points in `K`, all of them transverse and with local intersection number `1`. Their
number is the sum of the local intersection numbers of `u` at its double points in `K`. -/
theorem exists_contDiff_ncard_doublePoints_eq (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (himm : ∀ z ∈ K, Injective (fderiv ℝ u z))
    (hint : ∀ q ∈ K.offDiag, u q.1 = u q.2 → K ∈ 𝓝 q.1)
    (hhol : ∀ q ∈ K.offDiag, u q.1 = u q.2 → ∀ᶠ z in 𝓝 q.1, DifferentiableAt ℂ u z)
    (hfin : {q ∈ K.offDiag | u q.1 = u q.2}.Finite) {N : Set ℂ}
    (hN : ∀ q ∈ K.offDiag, u q.1 = u q.2 → N ∈ 𝓝 q.1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℂ → ℂ × ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧
      (∀ z, ‖h z‖ < δ ∧ ‖fderiv ℝ h z‖ < δ) ∧
      (∀ z ∈ K, Injective (fderiv ℝ (fun z ↦ u z + h z) z)) ∧
      {q ∈ K.offDiag | u q.1 + h q.1 = u q.2 + h q.2}.Finite ∧
      (∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 →
        Bijective ((fderiv ℝ (fun z ↦ u z + h z) q.1).coprod
          (fderiv ℝ (fun z ↦ u z + h z) q.2))) ∧
      ∀ F G : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ K ×ˢ K, F q = u q.1 - u q.2) →
        (∀ q ∈ K ×ˢ K, G q = u q.1 + h q.1 - (u q.2 + h q.2)) →
        (∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 → o.localIndex o G q = 1) ∧
        ({q ∈ K.offDiag | u q.1 + h q.1 = u q.2 + h q.2}.ncard : ℤ) =
          ∑ᶠ q ∈ {q ∈ K.offDiag | u q.1 = u q.2}, o.localIndex o F q := by
  obtain ⟨δ₁, hδ₁, hone⟩ := o.exists_pos_forall_localIndex_eq_one hn hK hu himm hint hhol
  obtain ⟨δ₂, hδ₂, hcount⟩ :=
    o.exists_pos_forall_finsum_localIndex_eq o hn hn hK hu himm hint hfin
  obtain ⟨h, hh, hc, hsupp, hsmall, himm', htrans⟩ :=
    exists_contDiff_forall_bijective_coprod_fderiv_of_finite (by rw [finrank_prod, two_mul]) hK hu
      himm hfin hN (lt_min hδ (lt_min hδ₁ hδ₂))
  have hle₁ : min δ (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₂ : min δ (min δ₁ δ₂) ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by simp)
  have hfd {z : ℂ} (hz : z ∈ K) (hz' : fderiv ℝ h z = 0) :
      fderiv ℝ (fun z ↦ u z + h z) z = fderiv ℝ u z := by
    rw [fderiv_fun_add ((hu z hz).differentiableAt one_ne_zero) (hd z), hz', add_zero]
  have htrans' : ∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 →
      Bijective ((fderiv ℝ (fun z ↦ u z + h z) q.1).coprod
        (fderiv ℝ (fun z ↦ u z + h z) q.2)) := fun q hq hq' ↦ by
    obtain ⟨h₁, h₂, hb⟩ := htrans q hq hq'
    rwa [hfd hq.1 h₁, hfd hq.2.1 h₂]
  have hfin' := hK.finite_doublePoints_of_injective_coprod_fderiv
    (fun z hz ↦ (hu z hz).add hh₁.contDiffAt) himm' fun q hq hq' ↦ (htrans' q hq hq').injective
  refine ⟨h, hh, hc, hsupp, fun z ↦ (hsmall z).imp (·.trans_le (min_le_left _ _))
    (·.trans_le (min_le_left _ _)), himm', hfin', htrans', fun F G hF hG ↦ ?_⟩
  have hG₁ : ∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 → o.localIndex o G q = 1 :=
    fun q hq hq' ↦
      have ⟨h₁, h₂, hb⟩ := htrans q hq hq'
      hone h hh₁ (fun z ↦ (hsmall z).1.le.trans hle₁) (fun z ↦ (hsmall z).2.le.trans hle₁) q hq hq'
        h₁ h₂ hb.injective G hG
  refine ⟨hG₁, ?_⟩
  rw [← hcount h hd (fun z ↦ (hsmall z).1.le.trans hle₂) (fun z ↦ (hsmall z).2.le.trans hle₂)
    hfin' F G hF hG, finsum_mem_eq_finite_toFinset_sum _ hfin', ncard_eq_toFinset_card _ hfin',
    Finset.sum_congr rfl fun q hq ↦
      have hq := hfin'.mem_toFinset.1 hq
      hG₁ q hq.1 hq.2]
  simp

include hn in
/-- **Symplectic self-tangencies split into transverse positive double points.** Let `u : ℂ → ℂ²`
be `C¹`, with the standard symplectic form `ω ⊕ ω` of `ℂ²` positive on the images of the oriented
frame `(1, I)` under its derivative at every point. Let `u` have finitely many double points in the
compact set `K`, none of which involves a boundary point of `K`, and be complex differentiable near
the points involved. For every neighbourhood `N` of these points there are arbitrarily `C¹`-small
smooth maps `h`, supported in a compact subset of `N`, such that `u + h` is still symplectic in this
sense and has finitely many double points in `K`, all of them transverse and with local intersection
number `1`. Their number is the sum of the local intersection numbers of `u` at its double points
in `K`. -/
theorem exists_contDiff_prod_stdComplexSymplecticForm_pos_ncard_doublePoints_eq
    (hu : ContDiff ℝ 1 u) (hpos : ∀ z, 0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)) (hK : IsCompact K)
    (hint : ∀ q ∈ K.offDiag, u q.1 = u q.2 → K ∈ 𝓝 q.1)
    (hhol : ∀ q ∈ K.offDiag, u q.1 = u q.2 → ∀ᶠ z in 𝓝 q.1, DifferentiableAt ℂ u z)
    (hfin : {q ∈ K.offDiag | u q.1 = u q.2}.Finite) {N : Set ℂ}
    (hN : ∀ q ∈ K.offDiag, u q.1 = u q.2 → N ∈ 𝓝 q.1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℂ → ℂ × ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧
      (∀ z, ‖h z‖ < δ ∧ ‖fderiv ℝ h z‖ < δ) ∧
      (∀ z, 0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (fderiv ℝ (fun z ↦ u z + h z) z 1) (fderiv ℝ (fun z ↦ u z + h z) z Complex.I)) ∧
      {q ∈ K.offDiag | u q.1 + h q.1 = u q.2 + h q.2}.Finite ∧
      (∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 →
        Bijective ((fderiv ℝ (fun z ↦ u z + h z) q.1).coprod
          (fderiv ℝ (fun z ↦ u z + h z) q.2))) ∧
      ∀ F G : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ K ×ˢ K, F q = u q.1 - u q.2) →
        (∀ q ∈ K ×ˢ K, G q = u q.1 + h q.1 - (u q.2 + h q.2)) →
        (∀ q ∈ K.offDiag, u q.1 + h q.1 = u q.2 + h q.2 → o.localIndex o G q = 1) ∧
        ({q ∈ K.offDiag | u q.1 + h q.1 = u q.2 + h q.2}.ncard : ℤ) =
          ∑ᶠ q ∈ {q ∈ K.offDiag | u q.1 = u q.2}, o.localIndex o F q := by
  -- Positivity is an open condition on the derivative, so it survives perturbations supported in
  -- `K` with small derivative.
  obtain ⟨η, hη, hsymp⟩ := hK.exists_pos_forall_fderiv_add_mem hu
    isOpen_setOf_prod_stdComplexSymplecticForm_pos (S := univ) (fun z _ ↦ hpos z) (subset_univ K)
  obtain ⟨h, hh, hc, hsupp, hsmall, -, hfin', htrans, hidx⟩ :=
    o.exists_contDiff_ncard_doublePoints_eq hn hK (fun z _ ↦ hu.contDiffAt)
      (fun z _ ↦ (stdComplexSymplecticForm.prod stdComplexSymplecticForm).isAlt
        |>.injective_of_apply_one_I_ne_zero (L := (fderiv ℝ u z : ℂ →ₗ[ℝ] ℂ × ℂ)) (hpos z).ne')
      hint hhol hfin (N := N ∩ K) (fun q hq h ↦ inter_mem (hN q hq h) (hint q hq h))
      (lt_min hδ hη)
  exact ⟨h, hh, hc, hsupp.trans inter_subset_left,
    fun z ↦ (hsmall z).imp (·.trans_le (min_le_left _ _)) (·.trans_le (min_le_left _ _)),
    fun z ↦ hsymp h (hh.differentiable (by simp)) (hsupp.trans inter_subset_right)
      (fun z ↦ (hsmall z).2.trans_le (min_le_right _ _)) z (mem_univ z),
    hfin', htrans, hidx⟩

end Holomorphic

end HomologicalOrientation

end TauCeti

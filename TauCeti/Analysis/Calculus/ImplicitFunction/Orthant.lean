/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Retraction
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Within
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# The implicit function theorem at a boundary point of an orthant

Let `Q = {z | ∀ i ∈ S, 0 ≤ z i}`, for a set `S` of coordinates of `ℝ^ι`: the orthant `[0, ∞)^ι` when
`S` is everything, a half-space when `S` is one coordinate, and `[0, ∞)^S × ℝ^(ι ∖ S)` in general.
We call it the orthant of `S`. Let `f` be a `C^n` map, `1 ≤ n ≤ ω`, on a relatively open subset of
`Q`, with derivative `D` within `Q` at a point `x`. The coordinates in `S` that vanish at `x` cut
out the stratum of `Q` through `x`, whose tangent space is `{v | ∀ i ∈ S, x i = 0 → v i = 0}`. If
`D` maps this space onto the target, then `f` is, near `x` in `Q`, the affine map
`z ↦ f x + D (z - x)` up to a `C^n` change of coordinates that preserves `Q` and fixes the
coordinates in `S` that vanish at `x`
(`ContDiffOn.exists_openPartialHomeomorph_orthant`). So in the new coordinates the fibre of `f`
through `x` is, near `x`, the intersection of `Q` with the affine subspace `x + ker D`, which is
transverse to all the faces of `Q` through `x`.

Surjectivity of `D` on the whole space does not give this transversality: on the quadrant `[0, ∞)²`
the linear form `z₀ + z₁` is surjective, but its kernel meets the quadrant in the corner only.

The change of coordinates is `z ↦ z + P (f z - f x - D (z - x))`, for a right inverse `P` of `D`
with values in the tangent space of the stratum. Its derivative at `x` is the identity
(`HasFDerivWithinAt.id_add_comp_remainder`), so the inverse function theorem on a convex set with a
Lipschitz retraction applies to it.

## Main results

* `OpenPartialHomeomorph.exists_isImage_restrOpen_orthant`: a homeomorphism that fixes the
  coordinates in `S` vanishing at `x` preserves the orthant of `S` near `x`.
* `ContDiffOn.exists_openPartialHomeomorph_orthant`: the normal form.
-/

public section

open Function Set Topology
open scoped ContDiff

/-- Let `e` be a homeomorphism between open subsets of `ℝ^ι` that fixes a point `x` of the orthant
`{z | ∀ i ∈ S, 0 ≤ z i}` and the coordinates in `S` that vanish at `x`. On some neighbourhood of `x`
it preserves the orthant: the other coordinates in `S` stay positive. -/
theorem OpenPartialHomeomorph.exists_isImage_restrOpen_orthant {ι : Type*} [Finite ι]
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) {S : Set ι}
    {x : EuclideanSpace ℝ ι} (hxe : x ∈ e.source) (hx : ∀ i ∈ S, 0 ≤ x i) (hex : e x = x)
    (hfix : ∀ z ∈ e.source, ∀ i ∈ S, x i = 0 → e z i = z i) :
    ∃ (W : Set (EuclideanSpace ℝ ι)) (hW : IsOpen W), x ∈ W ∧
      (e.restrOpen W hW).IsImage {z | ∀ i ∈ S, 0 ≤ z i} {z | ∀ i ∈ S, 0 ≤ z i} := by
  let V : Set (EuclideanSpace ℝ ι) := {z | ∀ i ∈ S, x i ≠ 0 → 0 < z i}
  have hV : IsOpen V := by
    simp only [V, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hxV : x ∈ V := fun i hiS hi => (hx i hiS).lt_of_ne' hi
  refine ⟨V ∩ (e.source ∩ e ⁻¹' V), hV.inter (e.isOpen_inter_preimage hV),
    ⟨hxV, hxe, by rwa [mem_preimage, hex]⟩, fun z hz => forall₂_congr fun i hiS => ?_⟩
  by_cases hi : x i = 0
  · exact iff_of_eq (congrArg (0 ≤ ·) (hfix z hz.1 i hiS hi))
  · exact iff_of_true (hz.2.2.2 i hiS hi).le (hz.2.1 i hiS hi).le

/-- If `D` maps the vectors whose coordinates in `S` vanish wherever those of `x` do onto the
target, then it has a right inverse with values in these vectors. -/
private theorem exists_rightInverse_forall_eq_zero {ι G : Type*} [Finite ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set ι} {x : EuclideanSpace ℝ ι}
    {D : EuclideanSpace ℝ ι →L[ℝ] G} (hD : SurjOn D {v | ∀ i ∈ S, x i = 0 → v i = 0} univ) :
    ∃ P : G →L[ℝ] EuclideanSpace ℝ ι, RightInverse P D ∧ ∀ w, ∀ i ∈ S, x i = 0 → P w i = 0 := by
  have := Fintype.ofFinite ι
  let T : Submodule ℝ (EuclideanSpace ℝ ι) :=
    { carrier := {v | ∀ i ∈ S, x i = 0 → v i = 0}
      add_mem' := fun hv hw i hiS hi => by simp [hv i hiS hi, hw i hiS hi]
      zero_mem' := fun i _ _ => by simp
      smul_mem' := fun c v hv i hiS hi => by simp [hv i hiS hi] }
  have : FiniteDimensional ℝ G := .of_surjective D.toLinearMap fun w =>
    let ⟨v, _, hv⟩ := hD (mem_univ w); ⟨v, hv⟩
  exact D.exists_rightInverse_mem_of_surjOn (T := T) hD

/-- The orthant of `S` has unique derivatives, is complete and is convex: it is the preimage of
`[0, ∞)^S` under the projection to the coordinates in `S`, which is surjective. -/
private theorem uniqueDiffOn_isComplete_convex_orthant {ι : Type*} [Finite ι] (S : Set ι) :
    UniqueDiffOn ℝ {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} ∧
      IsComplete {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} ∧
      Convex ℝ {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} := by
  have := Fintype.ofFinite ι
  let q : EuclideanSpace ℝ ι →L[ℝ] S → ℝ := .pi fun i => EuclideanSpace.proj i.val
  have hQq : {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} = q ⁻¹' Ici 0 := by
    ext z
    simp [q, Pi.le_def]
  have hq : Surjective q := fun u =>
    ⟨WithLp.toLp 2 (extend Subtype.val u 0),
      funext fun i => Subtype.val_injective.extend_apply u 0 i⟩
  rw [hQq]
  exact ⟨TauCeti.uniqueDiffOn_preimage_Ici_of_surjective hq 0,
    (isClosed_Ici.preimage q.continuous).isComplete,
    (convex_Ici (0 : S → ℝ)).linear_preimage q.toLinearMap⟩

/-- **The implicit function theorem at a point of an orthant.** Let `f` be `C^n`, `n ≠ 0`, on the
part of the orthant `{z | ∀ i ∈ S, 0 ≤ z i}` in the open set `U`, and let its derivative `D` within
the orthant at `x` map the vectors whose coordinates in `S` vanish wherever those of `x` do onto the
target. Then there is a homeomorphism `e` between open subsets of `ℝ^ι`, defined near `x` and fixing
`x`, that preserves the orthant, is `C^n` with `C^n` inverse on it, fixes the coordinates in `S`
that vanish at `x`, and in which `f` is affine: `f z = f x + D (e z - x)`. -/
theorem ContDiffOn.exists_openPartialHomeomorph_orthant {ι G : Type*} [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω} {S : Set ι} {U : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → G} {x : EuclideanSpace ℝ ι} {D : EuclideanSpace ℝ ι →L[ℝ] G}
    (hf : ContDiffOn ℝ n f ({z | ∀ i ∈ S, 0 ≤ z i} ∩ U)) (hn : n ≠ 0) (hU : IsOpen U)
    (hxU : x ∈ U) (hx : ∀ i ∈ S, 0 ≤ x i) (hD : HasFDerivWithinAt f D {z | ∀ i ∈ S, 0 ≤ z i} x)
    (hsurj : SurjOn D {v | ∀ i ∈ S, x i = 0 → v i = 0} univ) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = x ∧
      e.IsImage {z | ∀ i ∈ S, 0 ≤ z i} {z | ∀ i ∈ S, 0 ≤ z i} ∧
      ContDiffOn ℝ n e (e.source ∩ {z | ∀ i ∈ S, 0 ≤ z i}) ∧
      ContDiffOn ℝ n e.symm (e.target ∩ {z | ∀ i ∈ S, 0 ≤ z i}) ∧
      (∀ z ∈ e.source, ∀ i ∈ S, x i = 0 → e z i = z i) ∧
      ∀ z ∈ e.source, (∀ i ∈ S, 0 ≤ z i) → f z = f x + D (e z - x) := by
  set Q : Set (EuclideanSpace ℝ ι) := {z | ∀ i ∈ S, 0 ≤ z i}
  obtain ⟨hQd, hQc, hQconv⟩ : UniqueDiffOn ℝ Q ∧ IsComplete Q ∧ Convex ℝ Q :=
    uniqueDiffOn_isComplete_convex_orthant S
  obtain ⟨P, hDP, hPT⟩ := exists_rightInverse_forall_eq_zero hsurj
  -- The change of coordinates on the orthant.
  let φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z => z + P (f z - f x - D (z - x))
  have hφx : φ x = x := by simp [φ]
  have hφc : ContDiffOn ℝ n φ (Q ∩ U) :=
    contDiffOn_id.add (P.contDiff.comp_contDiffOn ((hf.sub contDiffOn_const).sub
      (D.contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const))))
  have hφ' : HasFDerivWithinAt φ
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι) : _ →L[ℝ] _) Q x := by
    rw [ContinuousLinearEquiv.coe_refl]
    exact hD.id_add_comp_remainder P
  -- The metric projection onto the orthant is a Lipschitz retraction.
  have hQne : Q.Nonempty := ⟨x, hx⟩
  obtain ⟨e, hxe, heU, he, hinv⟩ := hφc.exists_openPartialHomeomorph_eq_comp_retraction
    hn hU hxU hQconv hQd (hQc.lipschitzWith_one_metricProj hQconv).lipschitzOnWith
    (fun y _ => TauCeti.metricProj_mem hQne hQc hQconv y)
    (TauCeti.metricProj_eq_self_of_mem hx) hφ'
  have heφ : ∀ z ∈ e.source, z ∈ Q → e z = φ z := fun z hz hzQ => by
    simp [he z hz, TauCeti.metricProj_eq_self_of_mem hzQ]
  have hex : e x = x := (heφ x hxe hx).trans hφx
  have hfix : ∀ z ∈ e.source, ∀ i ∈ S, x i = 0 → e z i = z i := fun z hz i hiS hi => by
    have hP : ∀ w, P w i = 0 := fun w => hPT w i hiS hi
    simp [he z hz, φ, hP]
  obtain ⟨W, hW, hxW, himage⟩ := e.exists_isImage_restrOpen_orthant hxe hx hex hfix
  have hsub : (e.restrOpen _ hW).source ∩ Q ⊆ Q ∩ U := fun z hz => ⟨hz.2, heU hz.1.1⟩
  have hcont : ContDiffOn ℝ n (e.restrOpen _ hW) ((e.restrOpen _ hW).source ∩ Q) :=
    (hφc.mono hsub).congr fun z hz => heφ z hz.1.1 hz.2
  refine ⟨e.restrOpen _ hW, ⟨hxe, hxW⟩, fun z hz => heU hz.1, hex,
    himage, hcont, himage.contDiffOn_symm hQd hcont fun z hz => ?_,
    fun z hz => hfix z hz.1, fun z hz hzQ => ?_⟩
  · have heq : e =ᶠ[𝓝[Q] z] φ :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin Q (e.open_source.mem_nhds hz.1.1))
        fun w hw => heφ w hw.2 hw.1
    have h : fderivWithin ℝ e Q z = fderivWithin ℝ φ Q z :=
      heq.fderivWithin_eq (heφ z hz.1.1 hz.2)
    exact h ▸ hinv z ⟨hz.2, hz.1.1⟩
  · have h : D (e z - x) = f z - f x := by
      rw [heφ z hz.1 hzQ, add_sub_right_comm, map_add, hDP, add_sub_cancel]
    exact (add_sub_cancel (f x) (f z)).symm.trans (congrArg (f x + ·) h.symm)

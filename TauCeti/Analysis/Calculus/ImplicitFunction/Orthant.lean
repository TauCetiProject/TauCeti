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
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Retraction
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Within
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# The implicit function theorem at a boundary point of an orthant

Let `Q = [0, ∞)^ι` and let `f` be a `C^n` map, `n ≥ 1`, on a relatively open subset of `Q`, with
derivative `D` within `Q` at a point `x`. The coordinates that vanish at `x` cut out the stratum of
`Q` through `x`, whose tangent space is `{v | ∀ i, x i = 0 → v i = 0}`. If `D` maps this space onto
the target, then `f` is, near `x` in `Q`, the affine map `z ↦ f x + D (z - x)` up to a `C^n` change
of coordinates that preserves `Q` and fixes the coordinates that vanish at `x`
(`ContDiffOn.exists_openPartialHomeomorph_orthant`). So in the new coordinates the fibre of `f`
through `x` is, near `x`, the intersection of `Q` with the affine subspace `x + ker D`, which is
transverse to all the faces of `Q` through `x`.

Surjectivity of `D` on the whole space does not give this transversality: on the quadrant `[0, ∞)²`
the linear form `z₀ + z₁` is surjective, but its kernel meets the quadrant in the corner only.

The change of coordinates is `z ↦ z + P (f z - f x - D (z - x))`, for a right inverse `P` of `D`
with values in the tangent space of the stratum. Its derivative at `x` is the identity, so the
inverse function theorem on a convex set with a Lipschitz retraction applies to it.

## Main results

* `EuclideanSpace.convex_setOf_forall_nonneg`, `EuclideanSpace.uniqueDiffOn_setOf_forall_nonneg`:
  the orthant is convex and a set of unique differentiability.
* `ContinuousLinearMap.exists_rightInverse_mem_of_surjOn`: right inverses with values in a subspace.
* `HasFDerivWithinAt.id_add_comp_remainder`: the derivative of the change of coordinates.
* `OpenPartialHomeomorph.exists_isImage_restrOpen_orthant`: a homeomorphism that fixes the
  coordinates vanishing at `x` preserves the orthant near `x`.
* `ContDiffOn.exists_openPartialHomeomorph_orthant`: the normal form.
-/

public section

open Function Set Topology
open scoped ContDiff

namespace EuclideanSpace

variable {ι : Type*}

/-- The orthant `[0, ∞)^ι` is convex. -/
theorem convex_setOf_forall_nonneg : Convex ℝ {z : EuclideanSpace ℝ ι | ∀ i, 0 ≤ z i} :=
  (convex_Ici (0 : ι → ℝ)).linear_preimage (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- The orthant `[0, ∞)^ι` is a set of unique differentiability. -/
theorem uniqueDiffOn_setOf_forall_nonneg [Finite ι] :
    UniqueDiffOn ℝ {z : EuclideanSpace ℝ ι | ∀ i, 0 ≤ z i} := by
  have := Fintype.ofFinite ι
  refine uniqueDiffOn_convex convex_setOf_forall_nonneg ⟨WithLp.toLp 2 fun _ => 1, ?_⟩
  have hopen : IsOpen {z : EuclideanSpace ℝ ι | ∀ i, 0 < z i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hsub : {z : EuclideanSpace ℝ ι | ∀ i, 0 < z i} ⊆ {z | ∀ i, 0 ≤ z i} :=
    fun z hz i => (hz i).le
  exact interior_maximal hsub hopen fun _ => by simp

end EuclideanSpace

/-- A linear map that maps a subspace of a finite-dimensional space onto its target has a continuous
linear right inverse with values in the subspace. -/
theorem ContinuousLinearMap.exists_rightInverse_mem_of_surjOn {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {D : E →L[𝕜] F}
    {T : Submodule 𝕜 E} (hD : SurjOn D T univ) :
    ∃ P : F →L[𝕜] E, RightInverse P D ∧ ∀ w, P w ∈ T := by
  have hsurj : Surjective (D.toLinearMap.comp T.subtype) := fun w => by
    obtain ⟨v, hv, rfl⟩ := hD (mem_univ w)
    exact ⟨⟨v, hv⟩, rfl⟩
  have : FiniteDimensional 𝕜 F := .of_surjective _ hsurj
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hsurj)
  exact ⟨(T.subtype.comp g).toContinuousLinearMap, fun w => LinearMap.congr_fun hg w,
    fun w => (g w).property⟩

/-- If `f` has derivative `D` within `s` at `x`, then `z ↦ z + P (f z - f x - D (z - x))` has the
identity as derivative there, for every continuous linear map `P`. -/
theorem HasFDerivWithinAt.id_add_comp_remainder {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    {D : E →L[𝕜] F} {s : Set E} {x : E} (hf : HasFDerivWithinAt f D s x) (P : F →L[𝕜] E) :
    HasFDerivWithinAt (fun z => z + P (f z - f x - D (z - x))) (.id 𝕜 E) s x := by
  have hlin : HasFDerivWithinAt (fun z => D (z - x)) D s x :=
    (D.hasFDerivAt.comp_hasFDerivWithinAt x
      ((hasFDerivWithinAt_id x s).sub_const x)).congr_fderiv D.comp_id
  refine ((hasFDerivWithinAt_id x s).add (P.hasFDerivAt.comp_hasFDerivWithinAt x
    ((hf.sub_const (f x)).sub hlin))).congr_fderiv ?_
  ext v : 1
  simp

/-- Let `e` be a homeomorphism between open subsets of `ℝ^ι` that fixes a point `x` of the orthant
and the coordinates that vanish at `x`. On some neighbourhood of `x` it preserves the orthant: the
other coordinates stay positive. -/
theorem OpenPartialHomeomorph.exists_isImage_restrOpen_orthant {ι : Type*} [Finite ι]
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) {x : EuclideanSpace ℝ ι}
    (hxe : x ∈ e.source) (hx : ∀ i, 0 ≤ x i) (hex : e x = x)
    (hfix : ∀ z ∈ e.source, ∀ i, x i = 0 → e z i = z i) :
    ∃ (W : Set (EuclideanSpace ℝ ι)) (hW : IsOpen W), x ∈ W ∧
      (e.restrOpen W hW).IsImage {z | ∀ i, 0 ≤ z i} {z | ∀ i, 0 ≤ z i} := by
  let V : Set (EuclideanSpace ℝ ι) := {z | ∀ i, x i ≠ 0 → 0 < z i}
  have hV : IsOpen V := by
    simp only [V, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hxV : x ∈ V := fun i hi => (hx i).lt_of_ne' hi
  refine ⟨V ∩ (e.source ∩ e ⁻¹' V), hV.inter (e.isOpen_inter_preimage hV),
    ⟨hxV, hxe, by rwa [mem_preimage, hex]⟩, fun z hz => forall_congr' fun i => ?_⟩
  by_cases hi : x i = 0
  · exact iff_of_eq (congrArg (0 ≤ ·) (hfix z hz.1 i hi))
  · exact iff_of_true (hz.2.2.2 i hi).le (hz.2.1 i hi).le

/-- If `D` maps the vectors whose coordinates vanish wherever those of `x` do onto the target, then
it has a right inverse with values in these vectors. -/
private theorem exists_rightInverse_forall_eq_zero {ι G : Type*} [Finite ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : EuclideanSpace ℝ ι}
    {D : EuclideanSpace ℝ ι →L[ℝ] G} (hD : SurjOn D {v | ∀ i, x i = 0 → v i = 0} univ) :
    ∃ P : G →L[ℝ] EuclideanSpace ℝ ι, RightInverse P D ∧ ∀ w i, x i = 0 → P w i = 0 := by
  have := Fintype.ofFinite ι
  let T : Submodule ℝ (EuclideanSpace ℝ ι) :=
    { carrier := {v | ∀ i, x i = 0 → v i = 0}
      add_mem' := fun hv hw i hi => by simp [hv i hi, hw i hi]
      zero_mem' := fun i _ => by simp
      smul_mem' := fun c v hv i hi => by simp [hv i hi] }
  exact D.exists_rightInverse_mem_of_surjOn (T := T) hD

/-- Correcting `z` by the image under a right inverse of `D` of the error `w - D (z - x)` gives a
vector `y` with `D (y - x) = w`. -/
private theorem map_add_remainder_sub {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {D : E →L[𝕜] F} {P : F →L[𝕜] E} (h : RightInverse P D) (z x : E) (w : F) :
    D (z + P (w - D (z - x)) - x) = w := by
  rw [add_sub_right_comm, map_add, h, add_sub_cancel]

/-- **The implicit function theorem at a point of an orthant.** Let `f` be `C^n`, `n ≠ 0`, on the
part of the orthant `[0, ∞)^ι` in the open set `U`, and let its derivative `D` within the orthant at
`x` map the vectors whose coordinates vanish wherever those of `x` do onto the target. Then there is
a homeomorphism `e` between open subsets of `ℝ^ι`, defined near `x` and fixing `x`, that preserves
the orthant, is `C^n` with `C^n` inverse on it, fixes the coordinates that vanish at `x`, and in
which `f` is affine: `f z = f x + D (e z - x)`. -/
theorem ContDiffOn.exists_openPartialHomeomorph_orthant {ι G : Type*} [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞} {U : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → G} {x : EuclideanSpace ℝ ι} {D : EuclideanSpace ℝ ι →L[ℝ] G}
    (hf : ContDiffOn ℝ n f ({z | ∀ i, 0 ≤ z i} ∩ U)) (hn : n ≠ 0) (hU : IsOpen U) (hxU : x ∈ U)
    (hx : ∀ i, 0 ≤ x i) (hD : HasFDerivWithinAt f D {z | ∀ i, 0 ≤ z i} x)
    (hsurj : SurjOn D {v | ∀ i, x i = 0 → v i = 0} univ) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = x ∧
      e.IsImage {z | ∀ i, 0 ≤ z i} {z | ∀ i, 0 ≤ z i} ∧
      ContDiffOn ℝ n e (e.source ∩ {z | ∀ i, 0 ≤ z i}) ∧
      ContDiffOn ℝ n e.symm (e.target ∩ {z | ∀ i, 0 ≤ z i}) ∧
      (∀ z ∈ e.source, ∀ i, x i = 0 → e z i = z i) ∧
      ∀ z ∈ e.source, (∀ i, 0 ≤ z i) → f z = f x + D (e z - x) := by
  set Q : Set (EuclideanSpace ℝ ι) := {z | ∀ i, 0 ≤ z i}
  have hQd : UniqueDiffOn ℝ Q := EuclideanSpace.uniqueDiffOn_setOf_forall_nonneg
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
  have hQc : IsComplete Q := (isClosed_Ici.preimage (PiLp.continuous_ofLp 2 _)).isComplete
  have hQconv : Convex ℝ Q := EuclideanSpace.convex_setOf_forall_nonneg
  obtain ⟨e, hxe, heU, he, hinv⟩ := hφc.exists_openPartialHomeomorph_eq_comp_retraction
    (mod_cast hn) hU hxU hQconv hQd hx (hQc.lipschitzWith_one_metricProj hQconv)
    (TauCeti.metricProj_mem hQne hQc hQconv) (fun _ => TauCeti.metricProj_eq_self_of_mem) hφ'
  have heφ : ∀ z ∈ e.source, z ∈ Q → e z = φ z := fun z hz hzQ => by
    simp [he z hz, TauCeti.metricProj_eq_self_of_mem hzQ]
  have hex : e x = x := (heφ x hxe hx).trans hφx
  have hfix : ∀ z ∈ e.source, ∀ i, x i = 0 → e z i = z i := fun z hz i hi => by
    have hP : ∀ w, P w i = 0 := fun w => hPT w i hi
    simp [he z hz, φ, hP]
  obtain ⟨W, hW, hxW, himage⟩ := e.exists_isImage_restrOpen_orthant hxe hx hex hfix
  have hsub : (e.restrOpen _ hW).source ∩ Q ⊆ Q ∩ U := fun z hz => ⟨hz.2, heU hz.1.1⟩
  have hcont : ContDiffOn ℝ n (e.restrOpen _ hW) ((e.restrOpen _ hW).source ∩ Q) :=
    (hφc.mono hsub).congr fun z hz => heφ z hz.1.1 hz.2
  refine ⟨e.restrOpen _ hW, ⟨hxe, hxW⟩, fun z hz => heU hz.1, hex,
    himage, hcont, himage.contDiffOn_symm hQd hQd hcont fun z hz => ?_,
    fun z hz => hfix z hz.1, fun z hz hzQ => ?_⟩
  · have heq : e =ᶠ[𝓝[Q] z] φ :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin Q (e.open_source.mem_nhds hz.1.1))
        fun w hw => heφ w hw.2 hw.1
    have h : fderivWithin ℝ e Q z = fderivWithin ℝ φ Q z :=
      heq.fderivWithin_eq (heφ z hz.1.1 hz.2)
    exact h ▸ hinv z ⟨hz.2, hz.1.1⟩
  · have h : D (e z - x) = f z - f x := by
      rw [heφ z hz.1 hzQ]
      exact map_add_remainder_sub hDP z x _
    exact (add_sub_cancel (f x) (f z)).symm.trans (congrArg (f x + ·) h.symm)

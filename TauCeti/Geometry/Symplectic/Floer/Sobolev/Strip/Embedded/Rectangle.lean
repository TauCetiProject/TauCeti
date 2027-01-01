/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.AnalyticCorner
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Rectangle
public import TauCeti.Topology.JordanCurve.Basic
public import TauCeti.Topology.Sym.Basic
import TauCeti.Analysis.Complex.Conformal.Strip.Basic
import TauCeti.Analysis.Complex.Conformal.Strip.CornerAsymptotics
import TauCeti.Analysis.Complex.Conformal.Strip.Extension
import TauCeti.Analysis.Complex.StripEnd
import TauCeti.Analysis.Polynomial.SimpleRoots.Sheets
import TauCeti.Data.Sym.Pair
import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Plane
import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Geometry.Manifold.SymmetricPower.Rectangle
import TauCeti.RingTheory.Polynomial.SymmetricPower.Pair
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Topology.Sym.Configuration

/-!
# Embedded rectangles are regular

Let `Ω ⊆ ℂ` be a Jordan domain with corners `x 0`, `y 0`, `x 1`, `y 1` in cyclic order. The
conformal double cover `u` of the strip `0 < Im z < 1` by `Ω` has unordered fibres `v z = u⁻¹(z)`,
which form a holomorphic map from the strip to `Sym² ℂ` running from `{x 0, x 1}` to `{y 0, y 1}`
(`TauCeti.exists_contMDiffOn_sym_two_of_isJordanCurve_frontier`). Suppose that `Ω` has analytic
corners (`TauCeti.HasAnalyticCornerAt`) of openings in `(0, π)` at the four corners, and that its
frontier is an analytic arc near every other point. This file shows that `v` extends past the
boundary lines of the strip to a holomorphic rectangle
(`TauCeti.StripSobolev.IsHolomorphicRectangle`). So the disc of an embedded rectangle with analytic
corners and sides is regular: the linearization of the Cauchy–Riemann equation at `v` is onto, and
its kernel is the line spanned by the derivative of `v`.

The result is stated for every map `v` from the closed strip to `Sym² ℂ` with the properties of the
unordered fibres which the proof uses; the double cover `u` does not occur in it.

**The proof.** Near a pair of distinct points the two points of an unordered pair are holomorphic
functions of its elementary symmetric coordinates, so `v` consists of two sheets near every point of
the boundary lines and near the ends. No point lies in two of the pairs, so the sheets are
injective, and each is a conformal map into `Ω` which sends the boundary lines to the frontier.

* Near a point of a boundary line, each sheet continues to a disc, because `Ω` is one side of an
  analytic arc near its value (`TauCeti.HasAnalyticCornerAt.exists_eqOn_ball_deriv_ne_zero`).
* Near an end, each sheet extends to a wider half-strip, with derivative comparable to
  `exp (-θ |Re z|)` for the opening `θ` of its corner
  (`TauCeti.exists_eqOn_halfStrip_bounds_deriv_of_hasAnalyticCornerAt`).

The sheets are not functions on the strip, as they are exchanged around the branch parameter, but
the coordinates of `v` are, and the extensions of the coordinates agree with one another
(`TauCeti.exists_eqOn_closedStrip_differentiableOn_of_forall_ball`). Outside the open strip the
extension consists of two distinct sheets with nowhere vanishing derivatives, so it stays off the
diagonal and is transverse to the divisors `V_w` of the pairs containing a point `w`. On the open
strip the transversality holds because `v` meets `V_w` with total multiplicity one.

The curves are assumed to be straight in a holomorphic coordinate near the corners. For a Heegaard
diagram this is a condition on the complex structure near the intersection points of the curves.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `exists_eqOn_isHolomorphicRectangle`: strips of pairs in an embedded domain with analytic corners
  extend to holomorphic rectangles.
* `exists_isHolomorphicRectangle_of_isJordanCurve_frontier`: the holomorphic rectangle of a Jordan
  rectangle with analytic corners and sides.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §3.
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10** (2006),
  955–1097, §13.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3.
-/

public section

open Filter Function Metric Set
open scoped Manifold Polynomial Real Topology

namespace TauCeti.StripSobolev

/-! ### Sheets -/

/-- The coordinates of the pair of two holomorphic functions are holomorphic. -/
private theorem differentiableAt_coeffEquiv_pair {a b : ℂ → ℂ} {z : ℂ}
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z) :
    DifferentiableAt ℂ (fun t ↦ Sym.coeffEquiv ℂ 2 (a t ::ₛ b t ::ₛ .nil)) z :=
  (Sym.hasDerivAt_coeffEquiv_pair ha.hasDerivAt hb.hasDerivAt).differentiableAt

/-- **Sheets near a pair of distinct points.** Where a family `v` of unordered pairs on the closed
strip tends to a pair of distinct points `a 0` and `a 1`, it consists of two sheets, which are
continuous, and holomorphic on the open strip, when `v` is. -/
private theorem exists_sheets {v : ℂ → Sym ℂ 2} (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ 2 (v z)) {z | z.im ∈ Ioo 0 1})
    {l : Filter ℂ} {a : Fin 2 → ℂ} (ha : a 0 ≠ a 1)
    (hl : Tendsto v (l ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (a 0 ::ₛ a 1 ::ₛ .nil))) :
    ∃ W ∈ l, ∃ q : Fin 2 → ℂ → ℂ, (∀ z ∈ W, z.im ∈ Icc 0 1 → v z = q 0 z ::ₛ q 1 z ::ₛ .nil) ∧
      ∀ i, Tendsto (q i) (l ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (a i)) ∧
        ContinuousOn (q i) (W ∩ {z | z.im ∈ Icc 0 1}) ∧
        DifferentiableOn ℂ (q i) (W ∩ {z | z.im ∈ Ioo 0 1}) := by
  have hinj : Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij ha | exact absurd hij.symm ha
  obtain ⟨U, Ψ, hUo, haU, hΨa, hΨ, hU⟩ := Sym.exists_analyticOnNhd_ofFn_eq hinj
  rw [← Sym.ofFn_two] at hl
  have hcoeff : Continuous (Sym.coeffEquiv ℂ 2) :=
    (Sym.coeffHomeomorph ℂ 2).continuous.congr (Sym.coeffHomeomorph_apply ℂ 2)
  have hlU := (hcoeff.tendsto _).comp hl
  obtain ⟨W, hW, hWU⟩ : ∃ W ∈ l, ∀ z ∈ W, z.im ∈ Icc (0 : ℝ) 1 → Sym.coeffEquiv ℂ 2 (v z) ∈ U :=
    ⟨_, mem_inf_principal.1 (hlU (hUo.mem_nhds haU)), fun _ hz ↦ hz⟩
  have hsub : {z : ℂ | z.im ∈ Ioo 0 1} ⊆ {z | z.im ∈ Icc 0 1} := fun _ hz ↦ Ioo_subset_Icc_self hz
  refine ⟨W, hW, fun i z ↦ Ψ (Sym.coeffEquiv ℂ 2 (v z)) i, fun z hz hzi ↦ ?_, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hU _ (hWU z hz hzi)).trans (Sym.ofFn_two _)
  · have h := (hΨ _ haU).continuousAt.tendsto.comp hlU
    rw [hΨa] at h
    exact (tendsto_pi_nhds.1 h) i
  · have h := hΨ.continuousOn.comp (hcoeff.comp_continuousOn (hvc.mono inter_subset_right))
      fun z (hz : z ∈ W ∩ {z | z.im ∈ Icc 0 1}) ↦ hWU z hz.1 hz.2
    exact continuousOn_pi.1 h i
  · have h := hΨ.differentiableOn.comp (hvd.mono inter_subset_right)
      fun z (hz : z ∈ W ∩ {z | z.im ∈ Ioo 0 1}) ↦ hWU z hz.1 (hsub hz.2)
    exact differentiableOn_pi.1 h i

/-- Where a pair consists of two distinct sheets with nowhere vanishing derivatives, it is
transverse to the divisors `V_w` of the pairs containing a given point `w`. -/
private theorem deriv_eval_toMonic_pair_ne_zero {q : Fin 2 → ℂ → ℂ} {z w : ℂ}
    (hne : q 0 z ≠ q 1 z) (hq : ∀ i, DifferentiableAt ℂ (q i) z ∧ deriv (q i) z ≠ 0)
    (hw : w ∈ q 0 z ::ₛ q 1 z ::ₛ (.nil : Sym ℂ 0)) :
    deriv (fun t ↦ (Sym.toMonic (q 0 t ::ₛ q 1 t ::ₛ .nil) : ℂ[X]).eval w) z ≠ 0 := by
  have heval (t : ℂ) : (Sym.toMonic (q 0 t ::ₛ q 1 t ::ₛ .nil) : ℂ[X]).eval w =
      (w - q 0 t) * (w - q 1 t) := by
    rw [Sym.eval_toMonic_two, Sym.coeffEquiv_pair]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd := ((hq 0).1.hasDerivAt.const_sub w).mul ((hq 1).1.hasDerivAt.const_sub w)
  simp only [heval]
  rw [show (fun t ↦ (w - q 0 t) * (w - q 1 t)) = (fun t ↦ w - q 0 t) * fun t ↦ w - q 1 t from rfl,
    hd.deriv]
  simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simpa [sub_eq_zero] using ⟨(hq 0).2, hne⟩
  · simpa [sub_eq_zero] using ⟨hne.symm, (hq 1).2⟩

/-! ### Strips of pairs in an embedded domain -/

/-- A family `v` of unordered pairs on the closed strip `0 ≤ Im z ≤ 1`, holomorphic on the open
strip, with values in the pairs of points of `Ω`, on the boundary lines in the pairs of points near
which `Ω` is one side of an analytic arc, each point occurring in at most one pair, with a double
point only at `ζ`, and with limits at the ends the pairs `x` and `y` of vertices of analytic
corners. -/
private structure IsCornerPairStrip (Ω : Set ℂ) (θ φ : Fin 2 → ℝ) (x y : Fin 2 → ℂ)
    (v : ℂ → Sym ℂ 2) (ζ : ℂ) : Prop where
  left_mem (i : Fin 2) : θ i ∈ Ioo 0 π
  right_mem (i : Fin 2) : φ i ∈ Ioo 0 π
  left_corner (i : Fin 2) : HasAnalyticCornerAt Ω (θ i) (x i)
  right_corner (i : Fin 2) : HasAnalyticCornerAt Ω (φ i) (y i)
  left_ne : x 0 ≠ x 1
  right_ne : y 0 ≠ y 1
  continuousOn : ContinuousOn v {z | z.im ∈ Icc 0 1}
  differentiableOn : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ 2 (v z)) {z | z.im ∈ Ioo 0 1}
  mem (z : ℂ) (hz : z.im ∈ Ioo 0 1) (w : ℂ) (hw : w ∈ v z) : w ∈ Ω
  edge (z : ℂ) (hz : z.im = 0 ∨ z.im = 1) (w : ℂ) (hw : w ∈ v z) : HasAnalyticCornerAt Ω π w
  eq_of_mem (z : ℂ) (hz : z.im ∈ Icc 0 1) (z' : ℂ) (hz' : z'.im ∈ Icc 0 1) (w : ℂ) (hw : w ∈ v z)
    (hw' : w ∈ v z') : z = z'
  notMem (z : ℂ) (hz : z.im ∈ Icc 0 1) (i : Fin 2) : x i ∉ v z ∧ y i ∉ v z
  branch_mem : ζ.im ∈ Ioo 0 1
  nodup_iff (z : ℂ) (hz : z.im ∈ Icc 0 1) : (v z : Multiset ℂ).Nodup ↔ z ≠ ζ
  tendsto_left :
    Tendsto v (comap Complex.re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x 0 ::ₛ x 1 ::ₛ .nil))
  tendsto_right :
    Tendsto v (comap Complex.re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y 0 ::ₛ y 1 ::ₛ .nil))

/-- On `U` the pairs `v z` extend from the closed strip to pairs of distinct values of two
holomorphic functions with nowhere vanishing derivatives. -/
private def HasSheetsOn (v : ℂ → Sym ℂ 2) (U : Set ℂ) : Prop :=
  ∃ q : Fin 2 → ℂ → ℂ,
    (∀ z ∈ U, q 0 z ≠ q 1 z ∧ ∀ i, DifferentiableAt ℂ (q i) z ∧ deriv (q i) z ≠ 0) ∧
    ∀ z ∈ U, z.im ∈ Icc 0 1 → v z = q 0 z ::ₛ q 1 z ::ₛ .nil

/-- Sheets on `U` restrict to the subsets of `U`. -/
private theorem HasSheetsOn.mono {v : ℂ → Sym ℂ 2} ⦃U V : Set ℂ⦄ (hVU : V ⊆ U)
    (h : HasSheetsOn v U) : HasSheetsOn v V := by
  obtain ⟨q, hq, hv⟩ := h
  exact ⟨q, fun z hz ↦ hq z (hVU hz), fun z hz ↦ hv z (hVU hz)⟩

/-- Sheets of the reflected family give sheets of the family. -/
private theorem HasSheetsOn.of_reflect {v : ℂ → Sym ℂ 2} (p : ℂ) (r : ℝ)
    (h : HasSheetsOn (fun z ↦ v (Complex.I - z)) (ball (Complex.I - p) r)) :
    HasSheetsOn v (ball p r) := by
  obtain ⟨q, hq, hv⟩ := h
  have hmem {z : ℂ} (hz : z ∈ ball p r) : Complex.I - z ∈ ball (Complex.I - p) r := by
    rwa [mem_ball, dist_sub_left]
  refine ⟨fun i z ↦ q i (Complex.I - z), fun z hz ↦ ⟨(hq _ (hmem hz)).1, fun i ↦
    ⟨((hq _ (hmem hz)).2 i).1.comp z (by fun_prop), ?_⟩⟩, fun z hz hzi ↦ ?_⟩
  · rw [deriv_comp_const_sub, neg_ne_zero]
    exact ((hq _ (hmem hz)).2 i).2
  · simpa using hv _ (hmem hz) (bijOn_I_sub_closedStrip.mapsTo hzi)

namespace IsCornerPairStrip

variable {Ω : Set ℂ} {θ φ : Fin 2 → ℝ} {x y : Fin 2 → ℂ} {v : ℂ → Sym ℂ 2} {ζ : ℂ}

/-- The reflection `z ↦ I - z` exchanges the two boundary lines and the two ends. -/
private theorem reflect (h : IsCornerPairStrip Ω θ φ x y v ζ) :
    IsCornerPairStrip Ω φ θ y x (fun z ↦ v (Complex.I - z)) (Complex.I - ζ) where
  left_mem := h.right_mem
  right_mem := h.left_mem
  left_corner := h.right_corner
  right_corner := h.left_corner
  left_ne := h.right_ne
  right_ne := h.left_ne
  continuousOn := h.continuousOn.comp (by fun_prop) bijOn_I_sub_closedStrip.mapsTo
  differentiableOn := h.differentiableOn.comp (by fun_prop) bijOn_I_sub_strip.mapsTo
  mem z hz := h.mem _ (bijOn_I_sub_strip.mapsTo hz)
  edge z hz := h.edge _ (by rcases hz with hz | hz <;> simp [hz])
  eq_of_mem z hz z' hz' w hw hw' := sub_right_injective (h.eq_of_mem _
    (bijOn_I_sub_closedStrip.mapsTo hz) _ (bijOn_I_sub_closedStrip.mapsTo hz') w hw hw')
  notMem z hz i := (h.notMem _ (bijOn_I_sub_closedStrip.mapsTo hz) i).symm
  branch_mem := bijOn_I_sub_strip.mapsTo h.branch_mem
  nodup_iff z hz := (h.nodup_iff _ (bijOn_I_sub_closedStrip.mapsTo hz)).trans
    (not_congr ⟨fun hz ↦ by rw [← hz, sub_sub_cancel], fun hz ↦ by rw [hz, sub_sub_cancel]⟩)
  tendsto_left := h.tendsto_right.comp (tendsto_comap_re_inf_principal (by simp)
    bijOn_I_sub_closedStrip.mapsTo tendsto_neg_atBot_atTop)
  tendsto_right := h.tendsto_left.comp (tendsto_comap_re_inf_principal (by simp)
    bijOn_I_sub_closedStrip.mapsTo tendsto_neg_atTop_atBot)

/-- A sheet of the family over a part `D` of the closed strip is injective, avoids the corners, and
takes the open strip to `Ω` and the boundary lines to the frontier of `Ω`. -/
private theorem sheet (h : IsCornerPairStrip Ω θ φ x y v ζ) {q : ℂ → ℂ} {D : Set ℂ}
    (hD : D ⊆ {z | z.im ∈ Icc 0 1}) (hq : ∀ z ∈ D, q z ∈ v z) :
    InjOn q D ∧ MapsTo q (D ∩ {z | z.im ∈ Ioo 0 1}) Ω ∧
      (∀ z ∈ D, z.im = 0 ∨ z.im = 1 → q z ∈ frontier Ω) ∧ ∀ z ∈ D, ∀ i, q z ≠ x i :=
  ⟨fun z hz z' hz' hzz' ↦ h.eq_of_mem z (hD hz) z' (hD hz') _ (hq z hz) (hzz' ▸ hq z' hz'),
    fun z hz ↦ h.mem z hz.2 _ (hq z hz.1),
    fun z hz hzi ↦ (h.edge z hzi _ (hq z hz)).mem_frontier ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩,
    fun z hz i hzi ↦ (h.notMem z (hD hz) i).1 (hzi ▸ hq z hz)⟩

/-- **The sheets at the negative end.** Near the negative end the pairs consist of two sheets, which
extend holomorphically to `-1/4 < Im z < 5/4`, stay bounded and apart, and have derivatives
comparable to `exp (θ i Re z)`. -/
private theorem exists_end (h : IsCornerPairStrip Ω θ φ x y v ζ) :
    ∃ R : ℝ, ∃ E : Fin 2 → ℂ → ℂ,
      (∀ z : ℂ, z.re < R → z.im ∈ Icc 0 1 → v z = E 0 z ::ₛ E 1 z ::ₛ .nil) ∧
      ∃ c > 0, ∃ B : ℝ, ∀ z : ℂ, z.re < R → z.im ∈ Ioo (-1 / 4) (5 / 4) → c ≤ ‖E 0 z - E 1 z‖ ∧
        ∀ i, DifferentiableAt ℂ (E i) z ∧ ‖E i z‖ ≤ B ∧
          c * rexp (θ i * z.re) ≤ ‖deriv (E i) z‖ ∧
          ‖deriv (E i) z‖ ≤ B * rexp (θ i * z.re) := by
  obtain ⟨W, hW, q, hvq, hq⟩ :=
    exists_sheets h.continuousOn h.differentiableOn h.left_ne h.tendsto_left
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, {z : ℂ | z.re < R₀} ⊆ W := by
    obtain ⟨T, hT, hTW⟩ := mem_comap.1 hW
    obtain ⟨R₀, hR₀⟩ := mem_atBot_sets.1 hT
    exact ⟨R₀, fun z hz ↦ hTW (hR₀ _ (le_of_lt hz))⟩
  have hsub : {z : ℂ | z.re < R₀ ∧ z.im ∈ Ioo 0 1} ⊆ {z | z.re < R₀ ∧ z.im ∈ Icc 0 1} :=
    fun z hz ↦ ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hend (i : Fin 2) := by
    obtain ⟨hinj, hΩ, hfr, hne⟩ := h.sheet (q := q i) (D := {z | z.re < R₀ ∧ z.im ∈ Icc 0 1})
      (fun z hz ↦ hz.2) fun z hz ↦ by
        rw [hvq z (hR₀ hz.1) hz.2]
        fin_cases i <;> simp
    exact exists_eqOn_halfStrip_bounds_deriv_of_hasAnalyticCornerAt
      (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]) (h.left_mem i)) (h.left_corner i)
      ((hq i).2.1.mono fun z hz ↦ ⟨hR₀ hz.1, hz.2⟩) ((hq i).2.2.mono fun z hz ↦ ⟨hR₀ hz.1, hz.2⟩)
      hinj (fun z hz ↦ hΩ ⟨hsub hz, hz.2⟩)
      (fun z hz hzi ↦ hfr z ⟨hz, by rcases hzi with hzi | hzi <;> simp [hzi]⟩ hzi)
      (fun z hz hzi ↦ hne z ⟨hz, hzi⟩ i) (hq i).1
  choose R c hc C E hE hElim hE' using hend
  -- far out, the sheets are near their limits
  have hd : 0 < ‖x 0 - x 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h.left_ne)
  obtain ⟨T, hT, hTE⟩ := mem_comap.1 (((((hElim 0).sub (hElim 1)).norm.eventually
    (lt_mem_nhds (half_lt_self hd))).and (((hElim 0).norm.eventually (gt_mem_nhds
      (lt_add_one ‖x 0‖))).and ((hElim 1).norm.eventually (gt_mem_nhds (lt_add_one ‖x 1‖))))))
  obtain ⟨R₁, hR₁⟩ := mem_atBot_sets.1 hT
  have hlim (z : ℂ) (hz : z.re < R₁) := hTE (hR₁ _ hz.le)
  set B := max (max (‖x 0‖ + 1) (‖x 1‖ + 1)) (max (C 0) (C 1))
  have hxB (i : Fin 2) : ‖x i‖ + 1 ≤ B ∧ C i ≤ B := by fin_cases i <;> simp [B]
  set d := min (‖x 0 - x 1‖ / 2) (min (c 0) (c 1))
  have hdc (i : Fin 2) : d ≤ c i := by fin_cases i <;> simp [d]
  refine ⟨min (min R₀ R₁) (min (R 0) (R 1)), E, fun z hz hzi ↦ ?_, d,
    lt_min (half_pos hd) (lt_min (hc 0) (hc 1)), B, fun z hz hzi ↦ ?_⟩
  all_goals
    obtain ⟨⟨hz₀, hz₁⟩, hzR₀, hzR₁⟩ := (lt_min_iff.1 hz).imp lt_min_iff.1 lt_min_iff.1
  · rw [hvq z (hR₀ hz₀) hzi, hE 0 ⟨hzR₀, hzi⟩, hE 1 ⟨hzR₁, hzi⟩]
  · obtain ⟨h₁, h₂, h₃⟩ := hlim z hz₁
    refine ⟨(min_le_left _ _).trans h₁.le, fun i ↦ ?_⟩
    have hi := hE' i z (by fin_cases i <;> assumption) hzi
    have hn : ‖E i z‖ < ‖x i‖ + 1 := by fin_cases i <;> assumption
    exact ⟨hi.1, hn.le.trans (hxB i).1,
      (mul_le_mul_of_nonneg_right (hdc i) (Real.exp_pos _).le).trans hi.2.1,
      hi.2.2.trans (mul_le_mul_of_nonneg_right (hxB i).2 (Real.exp_pos _).le)⟩

/-- Near the negative end, the pairs have sheets past the boundary lines. -/
private theorem exists_hasSheetsOn_left (h : IsCornerPairStrip Ω θ φ x y v ζ) :
    ∃ R : ℝ, HasSheetsOn v ({z | z.re < R} ∩ Complex.im ⁻¹' Ioo (-(1 / 4)) (1 + 1 / 4)) := by
  obtain ⟨R, E, hvE, c, hc, B, hE⟩ := h.exists_end
  refine ⟨R, E, fun z hz ↦ ?_, fun z hz hzi ↦ hvE z hz.1 hzi⟩
  obtain ⟨h₁, h₂⟩ := hE z hz.1 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  exact ⟨sub_ne_zero.1 (norm_pos_iff.1 (hc.trans_le h₁)), fun i ↦ ⟨(h₂ i).1, norm_pos_iff.1
    ((mul_pos hc (Real.exp_pos _)).trans_le (h₂ i).2.2.1)⟩⟩

/-- The pairs have sheets on a disc about every point of the lower boundary line. -/
private theorem exists_hasSheetsOn_lower (h : IsCornerPairStrip Ω θ φ x y v ζ) (a : ℝ) :
    ∃ r > 0, HasSheetsOn v (ball (a : ℂ) r) := by
  have ha : (a : ℂ).im ∈ Icc (0 : ℝ) 1 := by simp
  -- the pair at `a` consists of distinct points
  obtain ⟨b, c, hbc⟩ := Sym.exists_eq_pair (v a)
  have hne : b ≠ c := by
    have := (h.nodup_iff a ha).2 fun hζ ↦ by simpa [← hζ] using h.branch_mem.1
    simpa [hbc, Sym.coe_cons] using this
  obtain ⟨W, hW, q, hvq, hq⟩ := exists_sheets h.continuousOn h.differentiableOn (l := 𝓝 (a : ℂ))
    (a := ![b, c]) hne (by
      have := h.continuousOn a ha
      rwa [ContinuousWithinAt, hbc] at this)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (ball_mem_nhds (a : ℂ) one_pos))
  have him {z : ℂ} (hz : z ∈ ball (a : ℂ) r) : z.im < 1 := by
    have h₁ := (Complex.abs_im_le_norm (z - a)).trans_lt
      (by simpa [dist_eq_norm] using (hrW hz).2)
    simpa using (le_abs_self _).trans_lt h₁
  have hcl : ball (a : ℂ) r ∩ {z | 0 ≤ z.im} ⊆ W ∩ {z | z.im ∈ Icc 0 1} :=
    fun z hz ↦ ⟨(hrW hz.1).1, hz.2, (him hz.1).le⟩
  have hop : ball (a : ℂ) r ∩ {z | 0 < z.im} ⊆ W ∩ {z | z.im ∈ Ioo 0 1} :=
    fun z hz ↦ ⟨(hrW hz.1).1, hz.2, him hz.1⟩
  have hmem (i : Fin 2) (z : ℂ) (hz : z ∈ W ∩ {z | z.im ∈ Icc 0 1}) : q i z ∈ v z := by
    rw [hvq z hz.1 hz.2]
    fin_cases i <;> simp
  have hG (i : Fin 2) := by
    obtain ⟨hinj, hΩ, hfr, -⟩ := h.sheet (D := W ∩ {z | z.im ∈ Icc 0 1}) (fun z hz ↦ hz.2) (hmem i)
    exact (h.edge a (by simp) _ (hmem i a ⟨mem_of_mem_nhds hW, ha⟩)).exists_eqOn_ball_deriv_ne_zero
      hr ((hq i).2.1.mono hcl) ((hq i).2.2.mono hop) (hinj.mono hcl)
      (fun z hz ↦ hΩ ⟨⟨(hop hz).1, Ioo_subset_Icc_self (hop hz).2⟩, (hop hz).2⟩)
      fun z hz hzi _ ↦ hfr z (hcl ⟨hz, hzi.ge⟩) (.inl hzi)
  choose s hs G hG hGq using hG
  have hGa (i : Fin 2) : G i a = q i a := hGq i ⟨mem_ball_self (hs i), by simp⟩
  have hGne : G 0 a ≠ G 1 a := by
    have := hvq a (mem_of_mem_nhds hW) ha
    rw [hGa, hGa]
    rw [hbc] at this
    have hnd : ((q 0 a ::ₛ q 1 a ::ₛ .nil : Sym ℂ 2) : Multiset ℂ).Nodup :=
      this ▸ by simpa [Sym.coe_cons] using hne
    simpa [Sym.coe_cons] using hnd
  have hcont (i : Fin 2) := (hG i a (mem_ball_self (hs i))).1.continuousAt
  obtain ⟨t, ht, htG⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (((hcont 0).sub (hcont 1)).eventually_ne (sub_ne_zero.2 hGne)) (inter_mem (ball_mem_nhds _ hr)
      (inter_mem (ball_mem_nhds _ (hs 0)) (ball_mem_nhds _ (hs 1)))))
  have hts (i : Fin 2) {z : ℂ} (hz : z ∈ ball (a : ℂ) t) : z ∈ ball (a : ℂ) (s i) := by
    fin_cases i
    exacts [(htG hz).2.2.1, (htG hz).2.2.2]
  refine ⟨t, ht, G, fun z hz ↦ ⟨sub_ne_zero.1 (htG hz).1, fun i ↦ hG i z (hts i hz)⟩,
    fun z hz hzi ↦ ?_⟩
  rw [hGq 0 ⟨hts 0 hz, hzi.1⟩, hGq 1 ⟨hts 1 hz, hzi.1⟩]
  exact hvq z (hrW (htG hz).2.1).1 hzi

/-- The pairs have sheets on the discs of one radius about the points of the boundary lines. -/
private theorem exists_forall_hasSheetsOn (h : IsCornerPairStrip Ω θ φ x y v ζ) :
    ∃ δ > 0, ∀ p : ℂ, p.im = 0 ∨ p.im = 1 → HasSheetsOn v (ball p δ) := by
  exact exists_pos_forall_strip_boundary_ball HasSheetsOn.mono HasSheetsOn.mono
    HasSheetsOn.of_reflect (by norm_num) h.exists_hasSheetsOn_left
    h.reflect.exists_hasSheetsOn_left h.exists_hasSheetsOn_lower h.reflect.exists_hasSheetsOn_lower

/-- A holomorphic extension of the pairs past the boundary lines has two convex corners at the
negative end. -/
private theorem exists_isCornerEnd_left (h : IsCornerPairStrip Ω θ φ x y v ζ) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4 : ℝ)) {V : ℂ → Sym ℂ 2} (hVv : EqOn V v {z | z.im ∈ Icc 0 1})
    (hV : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ 2 (V z))
      (Complex.im ⁻¹' Ioo (-ε) (1 + ε))) :
    ∃ R p, IsCornerEnd V {z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) | z.re < -R} p θ := by
  obtain ⟨R, E, hvE, c, hc, B, hE⟩ := h.exists_end
  have hsub : Ioo (-ε) (1 + ε) ⊆ Ioo (-1 / 4) (5 / 4) :=
    Ioo_subset_Ioo (by linarith [hε.2]) (by linarith [hε.2])
  have heq := eqOn_re_lt_inter_strip (R := R) hε.1 (hV.mono inter_subset_right)
    (g := fun z ↦ Sym.coeffEquiv ℂ 2 (E 0 z ::ₛ E 1 z ::ₛ .nil))
    (fun z hz ↦ (differentiableAt_coeffEquiv_pair ((hE z hz.1 (hsub hz.2)).2 0).1
      ((hE z hz.1 (hsub hz.2)).2 1).1).differentiableWithinAt)
    fun z hz ↦ by
      simp only [hVv (Ioo_subset_Icc_self hz.2), hvE z hz.1 (Ioo_subset_Icc_self hz.2)]
  refine ⟨max 0 (-R), E, h.left_mem, fun z hz ↦ ?_, c, hc, B, fun z hz ↦ ?_⟩ <;>
    have hzR : z.re < R := by linarith [hz.2, le_max_right 0 (-R)]
  · exact (Sym.coeffEquiv ℂ 2).injective (heq ⟨hzR, hz.1⟩)
  · have hz₀ : z.re < 0 := by linarith [hz.2, le_max_left 0 (-R)]
    obtain ⟨h₁, h₂⟩ := hE z hzR (hsub hz.1)
    refine ⟨h₁, fun i ↦ ?_⟩
    rw [abs_of_neg hz₀, mul_neg, neg_neg]
    exact (h₂ i).2

/-- A holomorphic extension of the pairs past the boundary lines has two convex corners at the
positive end. -/
private theorem exists_isCornerEnd_right (h : IsCornerPairStrip Ω θ φ x y v ζ) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4 : ℝ)) {V : ℂ → Sym ℂ 2} (hVv : EqOn V v {z | z.im ∈ Icc 0 1})
    (hV : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ 2 (V z))
      (Complex.im ⁻¹' Ioo (-ε) (1 + ε))) :
    ∃ R p, IsCornerEnd V {z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) | R < z.re} p φ := by
  have hmaps : MapsTo (fun z ↦ Complex.I - z) (Complex.im ⁻¹' Ioo (-ε) (1 + ε))
      (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :=
    fun z hz ↦ ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
  obtain ⟨R, p, -, hp, c, hc, B, hb⟩ := h.reflect.exists_isCornerEnd_left hε
    (V := fun z ↦ V (Complex.I - z)) (fun z hz ↦ hVv (bijOn_I_sub_closedStrip.mapsTo hz))
    (hV.comp (by fun_prop) hmaps)
  have hmem {z : ℂ} (hz : z ∈ {z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) | R < z.re}) :
      Complex.I - z ∈ {z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) | z.re < -R} :=
    ⟨hmaps hz.1, by simpa using hz.2⟩
  refine ⟨R, fun i z ↦ p i (Complex.I - z), h.right_mem, fun z hz ↦ by simpa using hp _ (hmem hz),
    c, hc, B, fun z hz ↦ ?_⟩
  simpa [deriv_comp_const_sub] using hb _ (hmem hz)

/-- **Extension to a holomorphic rectangle.** If the pairs are transverse to the divisors `V_w` on
the open strip, then they extend past the boundary lines to a holomorphic rectangle. -/
private theorem exists_isHolomorphicRectangle (h : IsCornerPairStrip Ω θ φ x y v ζ)
    (htrans : ∀ z : ℂ, z.im ∈ Ioo 0 1 → ∀ w ∈ v z,
      deriv (fun t ↦ (Sym.toMonic (v t) : ℂ[X]).eval w) z ≠ 0) :
    ∃ ε V, EqOn V v {z | z.im ∈ Icc 0 1} ∧ IsHolomorphicRectangle V ε ζ := by
  obtain ⟨δ, hδ, hv⟩ := h.exists_forall_hasSheetsOn
  choose! q hq hvq using fun p hp ↦
    (hv p hp).mono (ball_subset_ball (min_le_left δ (1 / 4)))
  obtain ⟨ε, hε, g, hgv, hg, hgq⟩ := exists_eqOn_closedStrip_differentiableOn_of_forall_ball
    h.differentiableOn (lt_min hδ (by norm_num))
    (F := fun p z ↦ Sym.coeffEquiv ℂ 2 (q p 0 z ::ₛ q p 1 z ::ₛ .nil))
    (fun p hp z hz ↦ (differentiableAt_coeffEquiv_pair ((hq p hp z hz).2 0).1
      ((hq p hp z hz).2 1).1).differentiableWithinAt)
    fun p hp z hz ↦ congrArg _ (hvq p hp z hz.1 hz.2).symm
  set V : ℂ → Sym ℂ 2 := fun z ↦ (Sym.coeffEquiv ℂ 2).symm (g z)
  have hVv : EqOn V v {z | z.im ∈ Icc 0 1} := fun z hz ↦ by simp [V, hgv hz]
  have hV : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ 2 (V z))
      (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) := by simpa [V] using hg
  have hε' : ε ∈ Ioc 0 (1 / 4 : ℝ) := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  -- outside the open strip, `V` consists of two distinct sheets near every point
  have hsheets (z : ℂ) (hz : z.im ∈ Ioo (-ε) (1 + ε)) (hz' : z.im ∉ Ioo (0 : ℝ) 1) :
      ∃ q : Fin 2 → ℂ → ℂ, V =ᶠ[𝓝 z] (fun t ↦ q 0 t ::ₛ q 1 t ::ₛ .nil) ∧ q 0 z ≠ q 1 z ∧
        ∀ i, DifferentiableAt ℂ (q i) z ∧ deriv (q i) z ≠ 0 := by
    obtain ⟨p, hp, hzp⟩ := exists_mem_ball_of_im_notMem_Ioo hz hz'
    refine ⟨q p, ?_, hq p hp z (ball_subset_ball hε.2 hzp)⟩
    filter_upwards [isOpen_ball.mem_nhds hzp] with t ht
    simp [V, hgq p hp ht]
  obtain ⟨R, p, hp⟩ := h.exists_isCornerEnd_left hε' hVv hV
  obtain ⟨R', p', hp'⟩ := h.exists_isCornerEnd_right hε' hVv hV
  refine ⟨ε, V, hVv, hε.1, hV, h.branch_mem, fun z hz ↦ ?_, fun z hz w hw ↦ ?_, ⟨R, p, θ, hp⟩,
    ⟨R', p', φ, hp'⟩⟩ <;> by_cases hzi : z.im ∈ Ioo (0 : ℝ) 1
  · rw [hVv (Ioo_subset_Icc_self hzi)]
    exact h.nodup_iff z (Ioo_subset_Icc_self hzi)
  · obtain ⟨q, hVq, hne, -⟩ := hsheets z hz hzi
    rw [hVq.eq_of_nhds]
    exact iff_of_true (by simpa [Sym.coe_cons] using hne) fun hζ ↦ hzi (hζ ▸ h.branch_mem)
  · have hVv' : V =ᶠ[𝓝 z] v := hVv.eventuallyEq_of_mem (mem_of_superset
      ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hzi) fun t ht ↦ Ioo_subset_Icc_self ht)
    have heq : (fun t ↦ (Sym.toMonic (V t) : ℂ[X]).eval w) =ᶠ[𝓝 z]
        fun t ↦ (Sym.toMonic (v t) : ℂ[X]).eval w := hVv'.mono fun t ht ↦ by simp only [ht]
    rw [heq.deriv_eq]
    exact htrans z hzi w (hVv'.eq_of_nhds ▸ hw)
  · obtain ⟨q, hVq, hne, hd⟩ := hsheets z hz hzi
    have heq : (fun t ↦ (Sym.toMonic (V t) : ℂ[X]).eval w) =ᶠ[𝓝 z]
        fun t ↦ (Sym.toMonic (q 0 t ::ₛ q 1 t ::ₛ .nil) : ℂ[X]).eval w :=
      hVq.mono fun t ht ↦ by simp only [ht]
    rw [heq.deriv_eq]
    exact deriv_eval_toMonic_pair_ne_zero hne hd (hVq.eq_of_nhds ▸ hw)

end IsCornerPairStrip

/-! ### Embedded rectangles -/

/-- **Strips of pairs in an embedded domain are holomorphic rectangles.** Let `v` be a continuous
family of unordered pairs on the closed strip `0 ≤ Im z ≤ 1`, holomorphic on the open strip, such
that

* the points of `v z` are in `Ω` for `z` in the open strip, and for `z` on the boundary lines `Ω`
  is one side of an analytic arc near them;
* no point is in `v z` for two parameters `z`;
* `v z` is a double point only for `z = ζ`, with `0 < Im ζ < 1`;
* `v` is transverse to the divisor `V_w` of the pairs containing `w`, for every `w`, on the open
  strip;
* `v z` tends to the pairs `{x 0, x 1}` and `{y 0, y 1}` of distinct points at the negative and the
  positive end, none of which is in any `v z`, and `Ω` has analytic corners of openings in `(0, π)`
  at these points.

Then `v` extends past the boundary lines to a holomorphic rectangle with branch parameter `ζ`. In
particular the extension is regular, by
`TauCeti.StripSobolev.IsHolomorphicRectangle.exists_hasIndexOneFrame`. -/
theorem exists_eqOn_isHolomorphicRectangle {Ω : Set ℂ} {θ φ : Fin 2 → ℝ} {x y : Fin 2 → ℂ}
    {v : ℂ → Sym ℂ 2} {ζ : ℂ} (hθ : ∀ i, θ i ∈ Ioo 0 π) (hφ : ∀ i, φ i ∈ Ioo 0 π)
    (hx : ∀ i, HasAnalyticCornerAt Ω (θ i) (x i)) (hy : ∀ i, HasAnalyticCornerAt Ω (φ i) (y i))
    (hx₀₁ : x 0 ≠ x 1) (hy₀₁ : y 0 ≠ y 1) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ 2 (v z)) {z | z.im ∈ Ioo 0 1})
    (hvΩ : ∀ z : ℂ, z.im ∈ Ioo 0 1 → ∀ w ∈ v z, w ∈ Ω)
    (hΩ : ∀ z : ℂ, z.im = 0 ∨ z.im = 1 → ∀ w ∈ v z, HasAnalyticCornerAt Ω π w)
    (hinj : ∀ z : ℂ, z.im ∈ Icc 0 1 → ∀ z' : ℂ, z'.im ∈ Icc 0 1 → ∀ w ∈ v z, w ∈ v z' → z = z')
    (hvxy : ∀ z : ℂ, z.im ∈ Icc 0 1 → ∀ i, x i ∉ v z ∧ y i ∉ v z) (hζ : ζ.im ∈ Ioo 0 1)
    (hnd : ∀ z : ℂ, z.im ∈ Icc 0 1 → ((v z : Multiset ℂ).Nodup ↔ z ≠ ζ))
    (htrans : ∀ z : ℂ, z.im ∈ Ioo 0 1 → ∀ w ∈ v z,
      deriv (fun t ↦ (Sym.toMonic (v t) : ℂ[X]).eval w) z ≠ 0)
    (hvx : Tendsto v (comap Complex.re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1})
      (𝓝 (x 0 ::ₛ x 1 ::ₛ .nil)))
    (hvy : Tendsto v (comap Complex.re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1})
      (𝓝 (y 0 ::ₛ y 1 ::ₛ .nil))) :
    ∃ ε V, EqOn V v {z | z.im ∈ Icc 0 1} ∧ IsHolomorphicRectangle V ε ζ :=
  IsCornerPairStrip.exists_isHolomorphicRectangle
    ⟨hθ, hφ, hx, hy, hx₀₁, hy₀₁, hvc, hvd, hvΩ, hΩ, hinj, hvxy, hζ, hnd, hvx, hvy⟩ htrans

/-- A holomorphic map `v` from the open strip to `Sym² ℂ` which meets the divisor `V_w` with total
multiplicity one is transverse to it. -/
private theorem deriv_eval_toMonic_ne_zero {v : ℂ → Sym ℂ 2} {z w : ℂ} (hz : z.im ∈ Ioo 0 1)
    (hv : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hw : w ∈ v z) (h : basepointIntersectionNumber w v {z | z.im ∈ Ioo 0 1} = 1) :
    deriv (fun t ↦ (Sym.toMonic (v t) : ℂ[X]).eval w) z ≠ 0 := by
  have hO : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage Complex.continuous_im
  have ha (t : ℂ) (ht : t.im ∈ Ioo 0 1) := analyticAt_symChartAt_of_mdifferentiableOn hO hv ht
  -- the only parameter at which `v` meets `V_w` is `z`, with intersection order one
  obtain ⟨t, ht, hord⟩ :=
    exists_inter_preimage_eq_singleton_of_basepointIntersectionNumber_eq_one
      (fun t ht _ ↦ ha t ht) h
  have hzt : z ∈ ({t} : Set ℂ) := ht ▸ ⟨hz, Sym.mem_basepointDivisor.2 hw⟩
  obtain rfl := mem_singleton_iff.1 hzt
  have hcont : ContinuousAt v z := by
    let := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
    exact (hv z hz).continuousWithinAt.continuousAt (hO.mem_nhds hz)
  rw [basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic hcont (ha z hz)] at hord
  have hf : AnalyticAt ℂ (fun t ↦ (Sym.toMonic (v t) : ℂ[X]).eval w) z :=
    (Sym.differentiableOn_eval_toMonic hv w).analyticAt (hO.mem_nhds hz)
  exact hf.deriv.analyticOrderAt_eq_zero.1
    (analyticOrderAt_deriv_of_pos (n := 0) hf (by simpa using hord))

/-- **Embedded rectangles are regular.** Let `Ω` be a bounded domain whose frontier is a Jordan
curve, with corners `x 0`, `y 0`, `x 1`, `y 1` in cyclic order: `x 0` and `x 1` separate `y 0` from
`y 1` on the frontier. Suppose that `Ω` has analytic corners of openings in `(0, π)` at these four
points, and that `frontier Ω` is an analytic arc near each of its other points.

Then there are a holomorphic double cover `u` of the strip `0 < Im z < 1` by `Ω` and a holomorphic
rectangle `v` in `Sym² ℂ`, whose value at each `z` of the closed strip is the fibre of `u` over `z`
in the closure of `Ω` away from the corners, and which tends to `{x 0, x 1}` and `{y 0, y 1}` at the
negative and the positive end. By
`TauCeti.StripSobolev.IsHolomorphicRectangle.exists_hasIndexOneFrame` the strip `v` is regular: the
linearization of the Cauchy–Riemann equation at `v` is onto, with kernel the line spanned by the
derivative of `v`. -/
theorem exists_isHolomorphicRectangle_of_isJordanCurve_frontier {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {θ φ : Fin 2 → ℝ} {x y : Fin 2 → ℂ} (hθ : ∀ i, θ i ∈ Ioo 0 π) (hφ : ∀ i, φ i ∈ Ioo 0 π)
    (hx : ∀ i, HasAnalyticCornerAt Ω (θ i) (x i)) (hy : ∀ i, HasAnalyticCornerAt Ω (φ i) (y i))
    (hyx : ∀ i, y i ∉ ({x 0, x 1} : Set ℂ))
    (hsep : y 1 ∉ connectedComponentIn (frontier Ω \ {x 0, x 1}) (y 0))
    (hΩ : ∀ w ∈ frontier Ω \ {x 0, y 0, x 1, y 1}, HasAnalyticCornerAt Ω π w) :
    ∃ (u : ℂ → ℂ) (v : ℂ → Sym ℂ 2) (ε : ℝ) (ζ : ℂ), DifferentiableOn ℂ u Ω ∧
      IsHolomorphicRectangle v ε ζ ∧
      (∀ z : ℂ, z.im ∈ Icc 0 1 → ∀ w,
        w ∈ v z ↔ w ∈ closure Ω \ {x 0, y 0, x 1, y 1} ∧ u w = z) ∧
      Tendsto v (comap Complex.re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x 0 ::ₛ x 1 ::ₛ .nil)) ∧
      Tendsto v (comap Complex.re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y 0 ::ₛ y 1 ::ₛ .nil)) := by
  have hπ {t : ℝ} (ht : t ∈ Ioo 0 π) : t ∈ Ioc 0 (2 * π) := ⟨ht.1, by linarith [ht.2, ht.1]⟩
  have hxf (i : Fin 2) := (hx i).mem_frontier (hπ (hθ i))
  have hyf (i : Fin 2) : y i ∈ frontier Ω \ {x 0, x 1} :=
    ⟨(hy i).mem_frontier (hπ (hφ i)), hyx i⟩
  obtain ⟨u, hud, -, huΩ, hufr, -, -, -, -, b, hb, v, hvd, hvc, hvu, -, hvx, hvy, hvb, hnd, hvn⟩ :=
    exists_contMDiffOn_sym_two_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ (hxf 0) (hxf 1) (hyf 0)
      (hyf 1) hsep
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
  have hvm := hvd.mdifferentiableOn (by simp)
  -- over the open strip the points of `v z` are in `Ω`, over the boundary lines on its frontier
  have hvΩ (z : ℂ) (hz : z.im ∈ Ioo 0 1) (w : ℂ) (hw : w ∈ v z) : w ∈ Ω := by
    obtain ⟨⟨hwcl, hwC⟩, rfl⟩ := (hvu z (Ioo_subset_Icc_self hz) w).1 hw
    by_contra hwΩ
    have := hufr ⟨⟨hwcl, by rwa [hΩo.interior_eq]⟩, hwC⟩
    rcases this with h | h <;> simp [h] at hz
  have hvfr (z : ℂ) (hz : z.im = 0 ∨ z.im = 1) (w : ℂ) (hw : w ∈ v z) :
      w ∈ frontier Ω \ {x 0, y 0, x 1, y 1} := by
    obtain ⟨⟨hwcl, hwC⟩, rfl⟩ := (hvu z (by rcases hz with h | h <;> simp [h]) w).1 hw
    refine ⟨⟨hwcl, fun hwΩ ↦ ?_⟩, hwC⟩
    have := huΩ (hΩo.interior_eq ▸ hwΩ)
    rcases hz with h | h <;> simp [h] at this
  have hx₀₁ : x 0 ≠ x 1 := fun h ↦ hsep <| by
    have hpair : ({x 0, x 1} : Set ℂ) = {x 0} := by rw [← h, pair_eq_singleton]
    rw [hpair] at hyf ⊢
    exact (hΩJ.isPathConnected_sdiff_singleton (x 0)).isConnected.isPreconnected
      |>.subset_connectedComponentIn (hyf 0) subset_rfl (hyf 1)
  have hy₀₁ : y 0 ≠ y 1 := fun h ↦ hsep (h ▸ mem_connectedComponentIn (hyf 0))
  obtain ⟨ε, V, hVv, hV⟩ := exists_eqOn_isHolomorphicRectangle hθ hφ hx hy hx₀₁ hy₀₁ hvc
    (Sym.mdifferentiableOn_iff_differentiableOn_coeffEquiv.1 hvm) hvΩ
    (fun z hz w hw ↦ hΩ w (hvfr z hz w hw))
    (fun z hz z' hz' w hw hw' ↦ ((hvu z hz w).1 hw).2.symm.trans ((hvu z' hz' w).1 hw').2)
    (fun z hz i ↦ ⟨fun h ↦ ((hvu z hz _).1 h).1.2 (by fin_cases i <;> simp),
      fun h ↦ ((hvu z hz _).1 h).1.2 (by fin_cases i <;> simp)⟩) (huΩ hb)
    (fun z hz ↦ ⟨fun h hzb ↦ by
      have := Multiset.nodup_iff_count_le_one.1 h b
      simp [hzb, hvb, Sym.coe_replicate] at this, hnd z hz⟩)
    (fun z hz w hw ↦ deriv_eval_toMonic_ne_zero hz hvm hw
      (by rw [hvn, indicator_of_mem (hvΩ z hz w hw), Pi.one_apply])) hvx hvy
  have hlim {l : Filter ℂ} : v =ᶠ[l ⊓ 𝓟 {z | z.im ∈ Icc 0 1}] V :=
    hVv.symm.eventuallyEq_of_mem (mem_inf_of_right (mem_principal_self _))
  exact ⟨u, V, ε, u b, hud, hV, fun z hz w ↦ hVv hz ▸ hvu z hz w, hvx.congr' hlim, hvy.congr' hlim⟩

end TauCeti.StripSobolev

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.Flow.Plane.CompactInvariant
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Family
import TauCeti.Geometry.Diffeomorphism.Rectangle.RightEdge

/-!
# Diffeomorphisms of the plane supported in a rectangle are isotopic to the identity

Let `R = (a, b) × (c, d)` be an open rectangle. A smooth diffeomorphism `f` of the plane which is
the identity outside `R` is the final map of a smooth diffeotopy through diffeomorphisms which are
the identity outside `R` (`TauCeti.exists_diffeotopy_final_eq_of_eqOn_compl_rectangle`). This is
the path-connectedness part of Smale's theorem that these diffeomorphisms form a contractible space.
Consequently a compactly supported diffeomorphism of the plane is isotopic to the identity through
diffeomorphisms supported in one compact set
(`TauCeti.exists_diffeotopy_final_eq_of_hasCompactSupport`).

The proof follows Smale. The diffeomorphism `f` is determined by the image `v` of the horizontal
unit field, `v (f z) = df_z (1, 0)`: the horizontal line at height `y` is mapped to the orbit of `v`
which comes in from the left at height `y`. The field `v` has no zeros and is `(1, 0)` outside `R`.

* **Deforming the field.** The plane is simply connected, so `v = exp L` for a smooth function `L`
  with complex values, and since the complement of `R` is connected, `L` can be chosen to vanish
  there. The fields `exp (s L)` join `(1, 0)` to `v` through fields with the same two properties.
* **Integrating the fields.** Let `v` be any field with these two properties, and `φ` its flow. By
  the theorem on compact invariant sets of planar flows, no orbit stays in a compact set, so every
  orbit comes from the left of `R` (`TauCeti.exists_flowOfLipschitz_fst_le`) and reaches the right
  of it (`TauCeti.exists_le_flowOfLipschitz_fst`). Hence `Φ (x, y) = φ_(x - a) (a, y)` is a
  diffeomorphism of the plane. It is the identity to the left of, below and above `R`, and to the
  right of `R` it has the form `(x, y) ↦ (x + τ y, σ y)`.
* **Correcting the right side.** By `TauCeti.exists_diffeomorph_family_comp_eq_self` there are
  diffeomorphisms `C`, depending smoothly on the field, such that `Φ ∘ C` is the identity outside
  `R`, and `C` is the identity if `Φ` already was. For `v` coming from `f` one has `Φ = f`, so the
  correction leaves the two ends of the deformation unchanged.

The last two steps are carried out for any smooth family of fields in
`TauCeti.exists_diffeomorph_family_of_vectorField`.

## Main results

* `TauCeti.exists_flowOfLipschitz_fst_le`, `TauCeti.exists_le_flowOfLipschitz_fst`: the orbits of a
  planar field without zeros which is `(1, 0)` outside a rectangle cross the rectangle from left to
  right.
* `TauCeti.exists_diffeomorph_family_of_vectorField`: a smooth family of such fields comes with a
  smooth family of diffeomorphisms supported in the rectangle, which recovers every diffeomorphism
  that maps the horizontal unit field to a member of the family.
* `TauCeti.exists_diffeotopy_final_eq_of_eqOn_compl_rectangle`: diffeomorphisms supported in a
  rectangle are isotopic to the identity through such diffeomorphisms.
* `TauCeti.exists_diffeotopy_final_eq_of_hasCompactSupport`: compactly supported diffeomorphisms of
  the plane are isotopic to the identity through diffeomorphisms with a common compact support.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical Society 10
  (1959), 621-626, Theorem B.
-/

public section

open Set Filter Topology
open scoped NNReal Manifold ContDiff

namespace TauCeti

variable {a b c d : ℝ}

/-! ### Orbits of a field which is horizontal outside a rectangle -/

section Orbits

variable {v : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hv : LipschitzWith K v)
  (hoff : ∀ z ∉ Ioo a b ×ˢ Ioo c d, v z = (1, 0))

include hoff

/-- To the left of the rectangle the orbits are horizontal. -/
theorem flowOfLipschitz_apply_eq_add_smul_of_fst_le {z : ℝ × ℝ} {t : ℝ} (hz : z.1 ≤ a)
    (ht : z.1 + t ≤ a) : flowOfLipschitz v hv t z = z + t • (1, 0) :=
  flowOfLipschitz_apply_eq_add_smul hv fun s hs ↦ hoff _ fun h ↦ by
    have h1 : a < z.1 + s := by simpa using h.1.1
    rcases mem_uIcc.1 hs with hs | hs <;> linarith [hs.1, hs.2]

/-- To the right of the rectangle the orbits are horizontal. -/
theorem flowOfLipschitz_apply_eq_add_smul_of_le_fst {z : ℝ × ℝ} {t : ℝ} (hz : b ≤ z.1)
    (ht : b ≤ z.1 + t) : flowOfLipschitz v hv t z = z + t • (1, 0) :=
  flowOfLipschitz_apply_eq_add_smul hv fun s hs ↦ hoff _ fun h ↦ by
    have h1 : z.1 + s < b := by simpa using h.1.2
    rcases mem_uIcc.1 hs with hs | hs <;> linarith [hs.1, hs.2]

/-- Below and above the rectangle the orbits are horizontal. -/
theorem flowOfLipschitz_apply_eq_add_smul_of_snd_notMem {z : ℝ × ℝ} (hz : z.2 ∉ Ioo c d) (t : ℝ) :
    flowOfLipschitz v hv t z = z + t • (1, 0) :=
  flowOfLipschitz_apply_eq_add_smul hv fun s _ ↦ hoff _ fun h ↦ hz (by simpa using h.2)

/-- The height of an orbit stays between the height of its initial point and the rectangle. -/
private theorem snd_flowOfLipschitz_mem (z : ℝ × ℝ) (t : ℝ) :
    (flowOfLipschitz v hv t z).2 ∈ Icc (min z.2 c) (max z.2 d) := by
  by_contra h
  have hnot : (flowOfLipschitz v hv t z).2 ∉ Ioo c d := fun h' ↦
    h ⟨(min_le_right _ _).trans h'.1.le, h'.2.le.trans (le_max_right _ _)⟩
  -- Flow back to `z` along a horizontal line.
  have h2 := flowOfLipschitz_apply_eq_add_smul_of_snd_notMem hv hoff hnot (-t)
  rw [Flow.map_neg_apply_map] at h2
  have h3 : z.2 = (flowOfLipschitz v hv t z).2 := by simpa using congrArg Prod.snd h2
  rw [← h3] at h
  exact h ⟨min_le_left _ _, le_max_left _ _⟩

/-- **Every orbit reaches the right of the rectangle**, if the field has no zeros. -/
theorem exists_le_flowOfLipschitz_fst (h0 : ∀ z, v z ≠ 0) (z : ℝ × ℝ) :
    ∃ t, 0 ≤ t ∧ b ≤ (flowOfLipschitz v hv t z).1 := by
  by_contra! h
  have hmem (t : ℝ) (ht : 0 ≤ t) :
      flowOfLipschitz v hv t z ∈ Icc (min z.1 a) b ×ˢ Icc (min z.2 c) (max z.2 d) := by
    refine ⟨⟨?_, (h t ht).le⟩, snd_flowOfLipschitz_mem hv hoff z t⟩
    by_contra! hlt
    have h1 := flowOfLipschitz_apply_eq_add_smul_of_fst_le hv hoff (t := -t)
      (hlt.le.trans (min_le_right _ _)) (by linarith [min_le_right z.1 a])
    rw [Flow.map_neg_apply_map] at h1
    have h2 : z.1 = (flowOfLipschitz v hv t z).1 + -t := by simpa using congrArg Prod.fst h1
    linarith [min_le_left z.1 a]
  obtain ⟨w, -, hw⟩ := Flow.exists_mem_convexHull_eq_zero_of_eventually_atTop_mem
    (by simp) (isCompact_Icc.prod isCompact_Icc) hv.continuous.continuousOn
    (fun x _ ↦ by simpa only [Flow.map_zero_apply] using hasDerivAt_flowOfLipschitz hv x 0)
    ((eventually_ge_atTop 0).mono hmem)
  exact h0 w hw

/-- **Every orbit comes from the left of the rectangle**, if the field has no zeros. -/
theorem exists_flowOfLipschitz_fst_le (h0 : ∀ z, v z ≠ 0) (z : ℝ × ℝ) :
    ∃ t ≤ 0, (flowOfLipschitz v hv t z).1 ≤ a := by
  by_contra! h
  have hmem (t : ℝ) (ht : t ≤ 0) :
      flowOfLipschitz v hv t z ∈ Icc a (max z.1 b) ×ˢ Icc (min z.2 c) (max z.2 d) := by
    refine ⟨⟨(h t ht).le, ?_⟩, snd_flowOfLipschitz_mem hv hoff z t⟩
    by_contra! hlt
    have h1 := flowOfLipschitz_apply_eq_add_smul_of_le_fst hv hoff (t := -t)
      ((le_max_right _ _).trans hlt.le) (by linarith [le_max_right z.1 b])
    rw [Flow.map_neg_apply_map] at h1
    have h2 : z.1 = (flowOfLipschitz v hv t z).1 + -t := by simpa using congrArg Prod.fst h1
    linarith [le_max_left z.1 b]
  obtain ⟨w, -, hw⟩ := Flow.exists_mem_convexHull_eq_zero_of_eventually_atBot_mem
    (by simp) (isCompact_Icc.prod isCompact_Icc) hv.continuous.continuousOn
    (fun x _ ↦ by simpa only [Flow.map_zero_apply] using hasDerivAt_flowOfLipschitz hv x 0)
    ((eventually_le_atBot 0).mono hmem)
  exact h0 w hw

/-! ### Integrating the field from the left -/

/-- The map `(x, y) ↦ φ_(x - a) (a, y)` is the identity to the left of, below and above the
rectangle. -/
private theorem flowOfLipschitz_sub_eq_self {z : ℝ × ℝ} (hz : z.1 ≤ a ∨ z.2 ∉ Ioo c d) :
    flowOfLipschitz v hv (z.1 - a) (a, z.2) = z := by
  have h : flowOfLipschitz v hv (z.1 - a) (a, z.2) = (a, z.2) + (z.1 - a) • (1, 0) := hz.elim
    (fun h ↦ flowOfLipschitz_apply_eq_add_smul_of_fst_le hv hoff le_rfl (by simpa using h))
    fun h ↦ flowOfLipschitz_apply_eq_add_smul_of_snd_notMem hv hoff (z := (a, z.2)) h _
  rw [h]
  ext <;> simp

/-- **Integrating the field from the left.** If the field has no zeros and its flow `φ` is `C^n`,
then `(x, y) ↦ φ_(x - a) (a, y)` is a `C^n` diffeomorphism of the plane. -/
private theorem exists_diffeomorph_eq_flowOfLipschitz_sub {n : ℕ∞}
    (hφ : ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ flowOfLipschitz v hv q.1 q.2) (h0 : ∀ z, v z ≠ 0) :
    ∃ Φ : (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      ∀ z, Φ z = flowOfLipschitz v hv (z.1 - a) (a, z.2) := by
  let F (z : ℝ × ℝ) : ℝ × ℝ := flowOfLipschitz v hv (z.1 - a) (a, z.2)
  -- `F` carries the horizontal translations to the flow.
  have hadd (z : ℝ × ℝ) (t : ℝ) : F (z + t • (1, 0)) = flowOfLipschitz v hv t (F z) := by
    simp only [F, ← Flow.map_add]
    congr 1 <;> simp [add_comm t, add_sub_right_comm]
  have hself {z : ℝ × ℝ} (hz : z.1 ≤ a) : F z = z := flowOfLipschitz_sub_eq_self hv hoff (.inl hz)
  -- A preimage of `z`, from any time at which the orbit of `z` is to the left of the rectangle.
  have hpre {z : ℝ × ℝ} {s : ℝ} (hs : (flowOfLipschitz v hv s z).1 ≤ a) :
      F (flowOfLipschitz v hv s z + (-s) • (1, 0)) = z := by
    rw [hadd, hself hs, Flow.map_neg_apply_map]
  have hinj : Function.Injective F := fun p q h ↦ by
    -- Move both points to the left of the rectangle, where `F` is the identity.
    set t := min (a - p.1) (a - q.1)
    have hle (r : ℝ × ℝ) (hr : t ≤ a - r.1) : (r + t • ((1 : ℝ), (0 : ℝ))).1 ≤ a := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      linarith
    have h' := congrArg (flowOfLipschitz v hv t) h
    rw [← hadd, ← hadd, hself (hle p (min_le_left _ _)), hself (hle q (min_le_right _ _))] at h'
    exact add_right_cancel h'
  let e : ℝ × ℝ ≃ ℝ × ℝ := Equiv.ofBijective F ⟨hinj, fun z ↦
    have ⟨_, _, hs⟩ := exists_flowOfLipschitz_fst_le hv hoff h0 z
    ⟨_, hpre hs⟩⟩
  refine ⟨⟨e, ContDiff.contMDiff ?_, ContDiff.contMDiff ?_⟩, fun z ↦ rfl⟩
  · exact hφ.comp (f := fun z : ℝ × ℝ ↦ (z.1 - a, (a, z.2))) (by fun_prop)
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    -- Near `z` the inverse is computed from one time `s - 1`.
    obtain ⟨s, -, hs⟩ := exists_flowOfLipschitz_fst_le hv hoff h0 z
    have hs' : (flowOfLipschitz v hv (s - 1) z).1 < a := by
      rw [sub_eq_neg_add, Flow.map_add,
        flowOfLipschitz_apply_eq_add_smul_of_fst_le hv hoff hs (by linarith)]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      linarith
    have hflow : ContDiff ℝ n (flowOfLipschitz v hv (s - 1)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    refine (hflow.add (contDiff_const (c := (-(s - 1)) • ((1 : ℝ), (0 : ℝ))))).contDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_fst.comp hflow.continuous).tendsto z).eventually_lt_const hs']
      with w hw
    exact e.symm_apply_eq.2 (hpre (le_of_lt hw)).symm

end Orbits

/-! ### Families of fields -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {K : ℝ≥0}
  {v : P × (ℝ × ℝ) → ℝ × ℝ}

/-- **The holonomy and the advance.** To the right of the rectangle, the map
`(x, y) ↦ φ_(x - a) (a, y)` has the form `(x + τ y, σ y)`, where `σ` and `τ` are as smooth as the
flow `φ`, also in a parameter. -/
private theorem exists_holonomy_advance (hv : ∀ p, LipschitzWith K fun z ↦ v (p, z))
    (hφ : ContDiff ℝ n fun q : P × ℝ × (ℝ × ℝ) ↦
      flowOfLipschitz (fun z ↦ v (q.1, z)) (hv q.1) q.2.1 q.2.2)
    (h0 : ∀ q, v q ≠ 0) (hoff : ∀ p, ∀ z ∉ Ioo a b ×ˢ Ioo c d, v (p, z) = (1, 0)) :
    ∃ σ τ : P × ℝ → ℝ, ContDiff ℝ n σ ∧ ContDiff ℝ n τ ∧
      ∀ p (z : ℝ × ℝ), b ≤ z.1 + τ (p, z.2) →
        flowOfLipschitz (fun z ↦ v (p, z)) (hv p) (z.1 - a) (a, z.2) =
          (z.1 + τ (p, z.2), σ (p, z.2)) := by
  let W (q : P × ℝ) (t : ℝ) : ℝ × ℝ := flowOfLipschitz (fun z ↦ v (q.1, z)) (hv q.1) t (a, q.2)
  -- Between two times at which it is to the right of the rectangle, an orbit is horizontal.
  have hW (q : P × ℝ) {t s : ℝ} (ht : b ≤ (W q t).1) (hs : b ≤ (W q t).1 + (s - t)) :
      W q s = W q t + (s - t) • (1, 0) := by
    rw [← flowOfLipschitz_apply_eq_add_smul_of_le_fst (hv q.1) (hoff q.1) ht hs, ← Flow.map_add,
      sub_add_cancel]
  have hreach (q : P × ℝ) : ∃ t, b ≤ (W q t).1 :=
    have ⟨t, _, ht⟩ :=
      exists_le_flowOfLipschitz_fst (hv q.1) (hoff q.1) (fun z ↦ h0 (q.1, z)) (a, q.2)
    ⟨t, ht⟩
  choose T hT using hreach
  have hWT (q : P × ℝ) {t : ℝ} (ht : b ≤ (W q t).1) : W q (T q) = W q t + (T q - t) • (1, 0) := by
    rcases le_total t (T q) with h | h
    · exact hW q ht (by linarith)
    · rw [hW q (hT q) (s := t) (by linarith [hT q]), add_assoc,
        ← add_smul]
      simp
  have hWs (t : ℝ) : ContDiff ℝ n fun q ↦ W q t :=
    hφ.comp (f := fun q : P × ℝ ↦ (q.1, t, (a, q.2))) (by fun_prop)
  -- Near a given parameter and height, all orbits are to the right of the rectangle at one time.
  have hloc (q₀ : P × ℝ) : ∃ t, ∀ᶠ q in 𝓝 q₀, W q (T q) = W q t + (T q - t) • (1, 0) := by
    refine ⟨T q₀ + 1, ?_⟩
    have hlt : b < (W q₀ (T q₀ + 1)).1 := by
      have h := hT q₀
      rw [hW q₀ h (by linarith)]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      linarith
    filter_upwards [((continuous_fst.comp (hWs _).continuous).tendsto q₀).eventually_const_lt hlt]
      with q hq using hWT q (le_of_lt hq)
  refine ⟨fun q ↦ (W q (T q)).2, fun q ↦ (W q (T q)).1 - a - T q, ?_, ?_, fun p z hz ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q₀ ↦ ?_
    obtain ⟨t, ht⟩ := hloc q₀
    refine (contDiff_snd.comp (hWs t)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ht] with q hq
    simp [hq]
  · refine contDiff_iff_contDiffAt.2 fun q₀ ↦ ?_
    obtain ⟨t, ht⟩ := hloc q₀
    have h : ContDiff ℝ n fun q ↦ (W q t).1 - a - t :=
      ((contDiff_fst.comp (hWs t)).sub contDiff_const).sub contDiff_const
    refine h.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ht] with q hq
    simp only [hq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
    ring
  · have h := hW (p, z.2) (hT (p, z.2)) (s := z.1 - a) (by
      simp only at hz
      linarith)
    refine h.trans (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      ring
    · simp

/-- **Diffeomorphisms supported in a rectangle from vector fields.** Let `v (p, ·)` be a jointly
Lipschitz, jointly `C^n` family of vector fields without zeros on the plane, `n ≠ 0`, with `p` in
a Banach space, which are equal to `(1, 0)` outside the rectangle `(a, b) × (c, d)`. Then there is
a jointly `C^n` family `Ψ p` of diffeomorphisms of the plane which are the identity outside the
rectangle, such that `Ψ p = f` for every differentiable map `f` which is the identity outside the
rectangle and carries the horizontal unit field to `v (p, ·)`. -/
theorem exists_diffeomorph_family_of_vectorField [CompleteSpace P] (hn : n ≠ 0) (hab : a < b)
    (hvK : LipschitzWith K v) (hvs : ContDiff ℝ n v) (h0 : ∀ q, v q ≠ 0)
    (hoff : ∀ p, ∀ z ∉ Ioo a b ×ˢ Ioo c d, v (p, z) = (1, 0)) :
    ∃ Ψ : P → (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      (ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ Ψ q.1 q.2) ∧
      (∀ p, ∀ z ∉ Ioo a b ×ˢ Ioo c d, Ψ p z = z) ∧
      ∀ p (f : ℝ × ℝ → ℝ × ℝ), Differentiable ℝ f → (∀ z ∉ Ioo a b ×ˢ Ioo c d, f z = z) →
        (∀ z, fderiv ℝ f z (1, 0) = v (p, f z)) → ⇑(Ψ p) = f := by
  have hv (p : P) : LipschitzWith K fun z ↦ v (p, z) := by
    simpa only [mul_one, Function.comp_def] using hvK.comp (LipschitzWith.prodMk_left p)
  have hφ := contDiff_flowOfLipschitz_param hvK hvs hv
  choose Φ hΦ using fun p ↦ exists_diffeomorph_eq_flowOfLipschitz_sub (hv p) (hoff p)
    (hφ.comp (f := fun q : ℝ × (ℝ × ℝ) ↦ (p, q)) (by fun_prop)) fun z ↦ h0 (p, z)
  have hΦs : ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ Φ q.1 q.2 := by
    simp only [hΦ]
    exact hφ.comp (f := fun q : P × (ℝ × ℝ) ↦ (q.1, q.2.1 - a, (a, q.2.2))) (by fun_prop)
  obtain ⟨σ, τ, hσ, hτ, hright⟩ := exists_holonomy_advance hv hφ h0 hoff
  simp only [← hΦ] at hright
  have hn' : (n : ℕ∞ω) ≠ 0 := mod_cast hn
  -- The holonomy is inverted by the heights of `(Φ p)⁻¹` on the right side of the rectangle.
  have hσ' (p : P) (y : ℝ) : deriv (fun y ↦ σ (p, y)) y ≠ 0 := fun hzero ↦ by
    have hinv : Function.LeftInverse (fun w ↦ ((Φ p).symm (b, w)).2) fun y ↦ σ (p, y) := fun y ↦ by
      have h : Φ p (b - τ (p, y), y) = (b, σ (p, y)) := by simpa using hright p (b - τ (p, y), y)
      simp only [← h, Diffeomorph.symm_apply_apply]
    have hg : Differentiable ℝ fun w ↦ ((Φ p).symm (b, w)).2 :=
      (contDiff_snd.comp ((Φ p).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id))).differentiable hn'
    have hf : Differentiable ℝ fun y ↦ σ (p, y) :=
      (hσ.comp (contDiff_const.prodMk contDiff_id)).differentiable hn'
    have h := (hg _).hasDerivAt.comp y (hf y).hasDerivAt
    rw [hzero, mul_zero, hinv.comp_eq_id] at h
    exact zero_ne_one (h.unique (hasDerivAt_id y))
  obtain ⟨C, hC, -, hCR, -, -, hCid⟩ := exists_diffeomorph_family_comp_eq_self hn hab hσ hτ hσ'
    (fun p z hz ↦ (hΦ p z).trans (flowOfLipschitz_sub_eq_self (hv p) (hoff p) hz)) hright
  refine ⟨fun p ↦ (C p).trans (Φ p), hΦs.comp (contDiff_fst.prodMk hC), hCR, ?_⟩
  intro p f hf hfR hfv
  -- The images under `f` of the horizontal lines are orbits, so `f = Φ p`.
  have hfΦ (z : ℝ × ℝ) : Φ p z = f z := by
    have h := eq_flowOfLipschitz (hv p) (γ := fun t : ℝ ↦ f ((a, z.2) + t • (1, 0)))
      (fun t ↦ by
        rw [← hfv]
        exact (hf _).hasFDerivAt.comp_hasDerivAt t
          (by simpa using ((hasDerivAt_id t).smul_const ((1 : ℝ), (0 : ℝ))).const_add (a, z.2)))
      (z.1 - a)
    rw [zero_smul, add_zero, hfR (a, z.2) (by simp)] at h
    rw [hΦ, ← h]
    congr 1
    ext <;> simp
  funext z
  rw [Diffeomorph.coe_trans, Function.comp_apply,
    hCid p (fun z hz ↦ (hfΦ z).trans (hfR z hz)), hfΦ]

end Family

/-! ### The isotopy -/

/-- A smooth field without zeros on the plane which is `(1, 0)` outside a rectangle has a smooth
complex logarithm which vanishes outside the rectangle. -/
private theorem exists_contDiff_exp_eq {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ ∞ v)
    (h0 : ∀ z, v z ≠ 0) (hoff : ∀ z ∉ Ioo a b ×ˢ Ioo c d, v z = (1, 0)) :
    ∃ L : ℝ × ℝ → ℂ, ContDiff ℝ ∞ L ∧ (∀ z ∉ Ioo a b ×ˢ Ioo c d, L z = 0) ∧
      ∀ z, Complex.equivRealProdCLM (Complex.exp (L z)) = v z := by
  let e := Complex.equivRealProdCLM
  obtain ⟨L, hL, hLv⟩ := exists_contDiffOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected univ_nonempty) isOpen_univ
    (g := fun w ↦ e.symm (v (e w))) (n := ∞)
    (e.symm.contDiff.comp (hv.comp e.contDiff)).contDiffOn (by
      rintro ⟨w, -, hw⟩
      exact h0 _ (e.symm.map_eq_zero_iff.1 hw))
  have hLc : ContDiff ℝ ∞ fun z ↦ L (e.symm z) := (contDiffOn_univ.1 hL).comp e.symm.contDiff
  have hexp (z : ℝ × ℝ) : Complex.exp (L (e.symm z)) = e.symm (v z) := by
    simpa using hLv (mem_univ (e.symm z))
  -- The complement of the rectangle is connected, as the union of four half-planes.
  have hconn : IsPreconnected (Ioo a b ×ˢ Ioo c d)ᶜ := by
    have hu : Convex ℝ (univ : Set ℝ) := convex_univ
    have h := (((convex_Iic a).prod hu).isPreconnected.union' ⟨(a, c), by simp⟩
      (hu.prod (convex_Iic c)).isPreconnected).union' ⟨(b, c), by simp⟩
      ((convex_Ici b).prod hu).isPreconnected |>.union' ⟨(b, d), by simp⟩
      (hu.prod (convex_Ici d)).isPreconnected
    convert h using 1
    ext z
    simp only [mem_compl_iff, mem_prod, mem_Ioo, mem_union, mem_Iic, mem_Ici, mem_univ, and_true,
      true_and, not_and_or, not_lt]
    tauto
  have : PreconnectedSpace ↥(Ioo a b ×ˢ Ioo c d)ᶜ := isPreconnected_iff_preconnectedSpace.1 hconn
  have hexp1 (z : ℝ × ℝ) (hz : z ∉ Ioo a b ×ˢ Ioo c d) : Complex.exp (L (e.symm z)) = 1 := by
    rw [hexp, hoff z hz, ContinuousLinearEquiv.symm_apply_eq]
    simp [e, Complex.equivRealProdCLM_apply]
  obtain ⟨k, hk⟩ := exists_int_forall_eq_add_of_exp_eq (X := ↥(Ioo a b ×ˢ Ioo c d)ᶜ)
    (u := fun _ ↦ 0) (v := fun z ↦ L (e.symm z)) continuous_const
    (hLc.continuous.comp continuous_subtypeVal) fun z ↦ by rw [hexp1 z z.prop, Complex.exp_zero]
  refine ⟨fun z ↦ L (e.symm z) - k * (2 * Real.pi * Complex.I), hLc.sub contDiff_const,
    fun z hz ↦ ?_, fun z ↦ ?_⟩
  · simpa [sub_eq_zero] using hk ⟨z, hz⟩
  · rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hexp]
    exact e.apply_symm_apply _

/-- A smooth logarithm `L` which vanishes outside a rectangle gives a smooth family of fields
without zeros which are `(1, 0)` outside the rectangle, with the constant field `(1, 0)` at the
parameter `0` and `exp L` at the parameter `1`. The family is globally Lipschitz, since it is
constant for large parameters. -/
private theorem exists_vectorField_family {L : ℝ × ℝ → ℂ} (hL : ContDiff ℝ ∞ L)
    (hoff : ∀ z ∉ Ioo a b ×ˢ Ioo c d, L z = 0) :
    ∃ (v : ℝ × (ℝ × ℝ) → ℝ × ℝ) (K : ℝ≥0), LipschitzWith K v ∧ ContDiff ℝ ∞ v ∧ (∀ q, v q ≠ 0) ∧
      (∀ s, ∀ z ∉ Ioo a b ×ˢ Ioo c d, v (s, z) = (1, 0)) ∧ (∀ z, v (0, z) = (1, 0)) ∧
      ∀ z, v (1, z) = Complex.equivRealProdCLM (Complex.exp (L z)) := by
  let e := Complex.equivRealProdCLM
  have he : e 1 = (1, 0) := by simp [e, Complex.equivRealProdCLM_apply]
  let β : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let v (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ := e (Complex.exp ((β q.1 : ℂ) * L q.2))
  have hvs : ContDiff ℝ ∞ v := e.contDiff.comp <| ContDiff.cexp <|
    (Complex.ofRealCLM.contDiff.comp (β.contDiff.comp contDiff_fst)).mul (hL.comp contDiff_snd)
  have hβ {q : ℝ × (ℝ × ℝ)} (h : β q.1 = 0) : v q = (1, 0) := by simp [v, h, he]
  have hR {q : ℝ × (ℝ × ℝ)} (h : q.2 ∉ Ioo a b ×ˢ Ioo c d) : v q = (1, 0) := by
    simp [v, hoff _ h, he]
  have hsupp : HasCompactSupport fun q ↦ v q - (1, 0) := by
    refine .intro ((isCompact_closedBall (1 : ℝ) (1 / 2)).prod
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc c d))) fun q hq ↦ ?_
    rw [sub_eq_zero]
    rcases not_and_or.1 hq with h | h
    · exact hβ (β.zero_of_le_dist (not_le.1 h).le)
    · exact hR fun h' ↦ h ⟨Ioo_subset_Icc_self h'.1, Ioo_subset_Icc_self h'.2⟩
  obtain ⟨K, hK⟩ := (hvs.sub contDiff_const).lipschitzWith_of_hasCompactSupport hsupp (by simp)
  refine ⟨v, K + 0, ?_, hvs, fun q ↦ ?_, fun s z hz ↦ hR hz, fun z ↦ hβ ?_, fun z ↦ ?_⟩
  · simpa using hK.add (LipschitzWith.const ((1 : ℝ), (0 : ℝ)))
  · exact e.map_ne_zero_iff.2 (Complex.exp_ne_zero _)
  · exact β.zero_of_le_dist (by simp [β]; norm_num)
  · simp [v, e, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]

/-- A differentiable map which is the identity outside a rectangle has derivative `(1, 0)` in the
direction `(1, 0)` outside the rectangle, also at the boundary points. -/
private theorem fderiv_apply_one_zero_eq {f : ℝ × ℝ → ℝ × ℝ} (hf : Differentiable ℝ f)
    (hfR : ∀ z ∉ Ioo a b ×ˢ Ioo c d, f z = z) {z : ℝ × ℝ} (hz : z ∉ Ioo a b ×ˢ Ioo c d) :
    fderiv ℝ f z (1, 0) = (1, 0) := by
  -- One of the two horizontal rays from `z` stays outside the rectangle.
  obtain ⟨S, hS, hS0, hSR⟩ : ∃ S : Set ℝ, UniqueDiffWithinAt ℝ S 0 ∧ 0 ∈ S ∧
      ∀ t ∈ S, z + t • ((1 : ℝ), (0 : ℝ)) ∉ Ioo a b ×ˢ Ioo c d := by
    by_cases hza : z.1 ≤ a
    · refine ⟨Iic 0, uniqueDiffWithinAt_Iic 0, self_mem_Iic, fun t ht h ↦ ?_⟩
      have h1 : a < z.1 + t := by simpa using h.1.1
      linarith [mem_Iic.1 ht]
    · refine ⟨Ici 0, uniqueDiffWithinAt_Ici 0, self_mem_Ici,
        fun t ht h ↦ hz ⟨⟨not_le.1 hza, ?_⟩, ?_⟩⟩
      · have h1 : z.1 + t < b := by simpa using h.1.2
        linarith [mem_Ici.1 ht]
      · simpa using h.2
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • ((1 : ℝ), (0 : ℝ))) (1, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add z
  have h : HasDerivAt (fun t : ℝ ↦ f (z + t • ((1 : ℝ), (0 : ℝ)))) (fderiv ℝ f z (1, 0)) 0 := by
    have h := (hf (z + (0 : ℝ) • ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa only [zero_smul, add_zero, Function.comp_def] using h
  exact hS.eq_deriv S h.hasDerivWithinAt
    (hline.hasDerivWithinAt.congr (fun t ht ↦ hfR _ (hSR t ht)) (hfR _ (hSR 0 hS0)))

/-- **Diffeomorphisms supported in a rectangle are isotopic to the identity** (Smale). A smooth
diffeomorphism `f` of the plane which is the identity outside the open rectangle `(a, b) × (c, d)`
is the final map of a smooth diffeotopy of the plane which at all times is the identity outside
this rectangle. -/
theorem exists_diffeotopy_final_eq_of_eqOn_compl_rectangle
    (f : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)) (hf : EqOn f id (Ioo a b ×ˢ Ioo c d)ᶜ) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ), Φ.final = f ∧
      ∀ t, EqOn (fun z ↦ Φ (t, z)) id (Ioo a b ×ˢ Ioo c d)ᶜ := by
  rcases le_or_gt b a with hba | hab
  · -- The rectangle is empty.
    rw [Ioo_eq_empty hba.not_gt, empty_prod, compl_empty] at hf ⊢
    exact ⟨Diffeotopy.refl _ _ _, Diffeomorph.ext fun z ↦ by simpa using (hf (mem_univ z)).symm,
      fun t z _ ↦ by simp⟩
  have hfd : Differentiable ℝ f := f.contDiff.differentiable (by simp)
  have hfR : ∀ z ∉ Ioo a b ×ˢ Ioo c d, f z = z := hf
  -- The image of the horizontal unit field.
  let w (z : ℝ × ℝ) : ℝ × ℝ := fderiv ℝ f (f.symm z) (1, 0)
  have hws : ContDiff ℝ ∞ w :=
    ((f.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp f.symm.contDiff
  have hw0 (z : ℝ × ℝ) : fderiv ℝ f (f.symm z) (1, 0) ≠ 0 := fun h ↦ by
    -- The derivative of `f` is injective, as `f` has a differentiable left inverse.
    have hcomp := ((f.symm.contDiff.differentiable (by simp)) (f (f.symm z))).hasFDerivAt.comp
      (f.symm z) (hfd (f.symm z)).hasFDerivAt
    rw [Function.LeftInverse.comp_eq_id f.symm_apply_apply] at hcomp
    have h1 := DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id _)) ((1 : ℝ), (0 : ℝ))
    rw [ContinuousLinearMap.comp_apply, h, map_zero] at h1
    simpa using congrArg Prod.fst h1
  have hwR (z : ℝ × ℝ) (hz : z ∉ Ioo a b ×ˢ Ioo c d) : w z = (1, 0) := by
    have h : f.symm z = z := by rw [← hfR z hz, f.symm_apply_apply, hfR z hz]
    simp only [w, h]
    exact fderiv_apply_one_zero_eq hfd hfR hz
  obtain ⟨L, hL, hLR, hLw⟩ := exists_contDiff_exp_eq hws hw0 hwR
  obtain ⟨v, K, hvK, hvs, hv0, hvR, hv0', hv1⟩ := exists_vectorField_family hL hLR
  obtain ⟨Ψ, hΨ, hΨR, hΨf⟩ :=
    exists_diffeomorph_family_of_vectorField (n := ⊤) (by simp) hab hvK hvs hv0 hvR
  have h0 : ⇑(Ψ 0) = id := hΨf 0 id differentiable_id (fun _ _ ↦ rfl) fun z ↦ by simp [hv0']
  have h1 : ⇑(Ψ 1) = f := hΨf 1 f hfd hfR fun z ↦ by simp [hv1, hLw, w]
  obtain ⟨Φ, hΦ⟩ := Diffeotopy.exists_apply_eq_of_contMDiff (I' := 𝓘(ℝ, ℝ)) (n := ∞) Ψ
    (hΨ.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)) (by simp)
    (γ := fun t ↦ (t : ℝ)) contMDiff_subtypeVal_Icc (by simp [h0])
  refine ⟨Φ, Diffeomorph.ext fun z ↦ ?_, fun t z hz ↦ ?_⟩
  · rw [Diffeotopy.final_apply, hΦ]
    exact congrFun h1 z
  · exact (hΦ (t, z)).trans (hΨR _ z hz)

/-- **Compactly supported diffeomorphisms of the plane are isotopic to the identity** through
smooth diffeomorphisms which are the identity outside one compact set. -/
theorem exists_diffeotopy_final_eq_of_hasCompactSupport
    (f : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ))
    (hf : HasCompactSupport fun z ↦ f z - z) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ), Φ.final = f ∧
      ∃ A, IsCompact A ∧ ∀ t, EqOn (fun z ↦ Φ (t, z)) id Aᶜ := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  have hball : Metric.ball (0 : ℝ × ℝ) r = Ioo (-r) r ×ˢ Ioo (-r) r := by
    rw [← Prod.mk_zero_zero, ← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add]
  rw [hball] at hr
  have hfR : EqOn f id (Ioo (-r) r ×ˢ Ioo (-r) r)ᶜ := fun z hz ↦
    sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun z ↦ f z - z) fun h ↦ hz (hr h))
  obtain ⟨Φ, hΦ, hΦR⟩ := exists_diffeotopy_final_eq_of_eqOn_compl_rectangle f hfR
  exact ⟨Φ, hΦ, Icc (-r) r ×ˢ Icc (-r) r, isCompact_Icc.prod isCompact_Icc, fun t ↦
    (hΦR t).mono (compl_subset_compl.2 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))⟩

end TauCeti

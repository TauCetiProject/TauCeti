/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Index
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia index of three lines

With vertical vector `v` and horizontal vector `w` satisfying `σ v w = 1`, the graph of
the differential of `t x² / 2` has direction `t • v + w`. The triple consisting of the
vertical and the graphs of slopes `s, t` has index `+1` for decreasing slopes and `-1`
for increasing slopes. The formulas also cover a degenerate plane and reversed orientation.
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : SymplecticForm V)

private theorem index_zero_of_pairing_zero {u v : V} (w : V) (h : σ u v = 0) :
    σ.inertiaIndex (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ w) = 0 := by
  let e := (LinearEquiv.refl ℝ (ℝ ∙ u)).prodCongr
    ((LinearEquiv.refl ℝ (ℝ ∙ v)).prodCongr (LinearEquiv.neg ℝ (M := ↥(ℝ ∙ w))))
  rw [inertiaIndex_def, QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg _ e, sub_self]
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, z⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [e, inertiaForm_apply, h, add_comm]

/-- The index for two axes and their diagonal is minus the sign of the pairing.
Symplectically orthogonal axes give index zero. -/
theorem inertiaIndex_span_singleton_add (v w : V) :
    σ.inertiaIndex (ℝ ∙ v) (ℝ ∙ w) (ℝ ∙ (v + w)) = -(SignType.sign (σ v w) : ℤ) := by
  have normalize (h : σ v w ≠ 0) :=
    inertiaIndex_span_singleton_add_eq_neg_one
      (σ := σ.rescale (σ v w)⁻¹ (inv_ne_zero h)) (e₀ := v) (e₁ := w)
      (by rw [rescale_apply, inv_mul_cancel₀ h])
  rcases lt_trichotomy (σ v w) 0 with h | h | h
  · have hn := normalize h.ne
    rw [inertiaIndex_rescale_of_neg _ _ _ _ (inv_lt_zero.mpr h)] at hn
    simp [sign_neg h]
    omega
  · simp [h, σ.index_zero_of_pairing_zero (v + w) h]
  · rw [← inertiaIndex_rescale_of_pos σ _ _ _ (inv_pos.mpr h)]
    simpa [sign_pos h] using normalize h.ne'

-- A third generator pairing like the diagonal can replace it in the inertia form.
private theorem index_eq_diagonal {u v w : V}
    (hv : σ v w = -σ u v) (hu : σ w u = -σ u v) :
    σ.inertiaIndex (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ w) =
      σ.inertiaIndex (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ (u + v)) := by
  by_cases h : σ u v = 0
  · rw [σ.index_zero_of_pairing_zero w h, σ.index_zero_of_pairing_zero (u + v) h]
  have hw : w ≠ 0 := by rintro rfl; simp [h] at hv
  have huv : u + v ≠ 0 := by
    intro he
    apply h
    simpa [self_eq_zero] using congrArg (σ u) he
  let f := (LinearEquiv.toSpanNonzeroSingleton ℝ V w hw).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton ℝ V (u + v) huv)
  let e := (LinearEquiv.refl ℝ (ℝ ∙ u)).prodCongr ((LinearEquiv.refl ℝ (ℝ ∙ v)).prodCongr f)
  have he : (σ.inertiaForm (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ w)).Equivalent
      (σ.inertiaForm (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ (u + v))) := by
    refine ⟨⟨e, ?_⟩⟩
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, z⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨c, rfl⟩ := (LinearEquiv.toSpanNonzeroSingleton ℝ V w hw).surjective z
    have hvu : σ v u = -σ u v := (σ.neg_eq u v).symm
    simp [inertiaForm_apply, e, f, self_eq_zero, hv, hu, hvu, mul_left_comm]
  rw [inertiaIndex_def, inertiaIndex_def, he.sigPos_eq, he.sigNeg_eq]

/-- The inertia index of three lines is minus the sign of the product of the cyclic
pairings of their generators. The generators need neither be coplanar nor nonzero. -/
theorem inertiaIndex_span_singleton (u v w : V) :
    σ.inertiaIndex (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ w) =
      -(SignType.sign (σ u v * σ v w * σ w u) : ℤ) := by
  by_cases ha : σ u v = 0
  · simp [ha, σ.index_zero_of_pairing_zero w ha]
  by_cases hb : σ v w = 0
  · rw [← inertiaIndex_rotate, σ.index_zero_of_pairing_zero u hb]
    simp [hb]
  by_cases hc : σ w u = 0
  · rw [← inertiaIndex_rotate, ← inertiaIndex_rotate, σ.index_zero_of_pairing_zero v hc]
    simp [hc]
  -- Scale the generators so the cyclic pairings become p, -p, -p for their product p.
  have hp : σ ((-σ v w) • u) ((-σ w u) • v) = σ u v * σ v w * σ w u := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have he := σ.index_eq_diagonal (u := (-σ v w) • u) (v := (-σ w u) • v) (w := σ u v • w)
    (by rw [hp]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by rw [hp]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
  rw [inertiaIndex_span_singleton_add, hp,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hb)),
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hc)),
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)] at he
  exact he

/-- The index of the vertical line and two graphs is minus the sign of
`(t - s) * σ v w`. For `σ v w = 1` and `s = 0`, slope `-1` gives index `1`
and slope `1` gives index `-1`. -/
theorem inertiaIndex_span_singleton_smul_add (v w : V) (s t : ℝ) :
    σ.inertiaIndex (ℝ ∙ v) (ℝ ∙ (s • v + w)) (ℝ ∙ (t • v + w)) =
      -(SignType.sign ((t - s) * σ v w) : ℤ) := by
  rw [inertiaIndex_span_singleton]
  have hw : σ w v = -σ v w := (σ.neg_eq v w).symm
  have he : σ v (s • v + w) * σ (s • v + w) (t • v + w) * σ (t • v + w) v =
      (t - s) * σ v w * (σ v w) ^ 2 := by
    simp [self_eq_zero, hw]
    ring
  rw [he]
  by_cases h : σ v w = 0
  · simp [h]
  rw [sign_mul, sign_pos (sq_pos_of_ne_zero h), mul_one]

private theorem neg_sign_triple_of_add_eq_zero (a b c : ℝ) (h : a + b + c = 0) :
    -(SignType.sign (a * b * c) : ℤ) =
      (SignType.sign a : ℤ) + SignType.sign b + SignType.sign c := by
  rw [sign_mul, sign_mul, SignType.coe_mul, SignType.coe_mul]
  simp only [sign_apply]
  split_ifs <;> norm_num <;> linarith

/-- For three points on an affine line, the inertia index of their spans is
the sum of the signs of the cyclic pairings. This includes coinciding points. -/
theorem inertiaIndex_affineLine (v w : V) (r s t : ℝ) :
    σ.inertiaIndex (ℝ ∙ (r • v + w)) (ℝ ∙ (s • v + w)) (ℝ ∙ (t • v + w)) =
      (SignType.sign ((r - s) * σ v w) : ℤ) + SignType.sign ((s - t) * σ v w) +
        SignType.sign ((t - r) * σ v w) := by
  have pair (a b : ℝ) : σ (a • v + w) (b • v + w) = (a - b) * σ v w := by
    have hw : σ w v = -σ v w := (σ.neg_eq v w).symm
    simp [self_eq_zero, hw, add_mul, sub_eq_add_neg]
  rw [inertiaIndex_span_singleton, pair, pair, pair]
  exact neg_sign_triple_of_add_eq_zero _ _ _ (by ring)

/-- The four-term cocycle identity for graph lines in a common slope chart.
The chart need not be symplectic or even injective. -/
theorem inertiaIndex_affineLine_cocycle (v w : V) (r s t u : ℝ) :
    let L := fun a : ℝ ↦ ℝ ∙ (a • v + w)
    σ.inertiaIndex (L r) (L s) (L t) - σ.inertiaIndex (L s) (L t) (L u) +
      σ.inertiaIndex (L t) (L u) (L r) - σ.inertiaIndex (L u) (L r) (L s) = 0 := by
  dsimp only
  simp only [inertiaIndex_affineLine]
  rw [← neg_sub r t, ← neg_sub s u, neg_mul, neg_mul, Left.sign_neg, Left.sign_neg]
  simp only [SignType.coe_neg]
  ring

end TauCeti.SymplecticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Line
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Triangle.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.TriangleHomotopy

/-!
# The edge continuations of a triangle field

A triangle field `W` on `M × ℝ²` from `X₀` through `X₁` to `X₂` (`TauCeti.IsTriangleField`)
compares the composite of two continuations `f₀ ⇝ f₁ ⇝ f₂` with the direct continuation `f₀ ⇝ f₂`.
The three faces of the ordered triangle `0 ≤ v ≤ u ≤ 1` are invariant under its base flow, and over
each of them `W` restricts to a continuation field on `M × ℝ`. This file constructs these three
continuations from `W` itself and identifies their trajectories with the trajectories of `W` over
the faces, so that the continuation maps compared by the triangle homotopy are those of `W`.

The edges are read through the continuation field along a line
(`TauCeti.lineContinuationField`): when the base component of `W` along the line `t ↦ P + t • D`
is `C t (1 - t²) • D`, its trajectories along the line are those of the line field
(`TauCeti.morseContinuationSlice_lineContinuationField_eq`).

**The three edges of a triangle field.** For a triangle field the base component is the field
`(C u (1 - u²), C v (1 - v²))`. Along the edge `v = 0`, read as `t ↦ (0, 0) + t • (1, 0)`, along
the edge `u = 1`, read as `t ↦ (1, 0) + t • (0, 1)`, and along the diagonal `u = v`, read as
`t ↦ (0, 0) + t • (1, 1)`, it is `C t (1 - t²)` times the direction of the edge. The base flow
preserves the three edges, so the line fields of these three edges are continuation fields:

* from `X₀` to `X₁` along the edge `v = 0`
  (`TauCeti.IsTriangleField.isContinuationField_bottomEdge`);
* from `X₁` to `X₂` along the edge `u = 1`
  (`TauCeti.IsTriangleField.isContinuationField_rightEdge`);
* from `X₀` to `X₂` along the diagonal (`TauCeti.IsTriangleField.isContinuationField_diagonal`).

Their continuation slices are read off the trajectories of `W`: those of the edge `v = 0` from `p`
to `q` are the points through which a trajectory of `W` runs from `(p, (0, 0))` to `(q, (1, 0))`
crossing the base at `(1 / 2, 0)` (`TauCeti.IsTriangleField.morseContinuationSlice_bottomEdge`), and
likewise for the edge `u = 1` (`TauCeti.IsTriangleField.morseContinuationSlice_rightEdge`). Along
the diagonal the continuation slice from `p` to `r` is the part of the triangle slice
`TauCeti.morseTriangleSlice W p r` over the midpoint `(1 / 2, 1 / 2)` of the level `u + v = 1`
(`TauCeti.IsTriangleField.morseContinuationSlice_diagonal`).

So, with `V₀₁`, `V₁₂` and `V₀₂` the three edge fields of `W`, the four kinds of ends in the
triangle identity of `TauCeti.morseBoundary_comp_morseDegreeOneMap_morseTriangleSlice_add_eq_iff`
are all trajectories of the single field `W`: the triangle trajectories broken at the source and at
the target, the pairs of trajectories of `W` over the edges `v = 0` and `u = 1` broken at the corner
`(1, 0)`, and the trajectories of `W` over the diagonal, which are the triangle trajectories of
orbit parameter `0`.

## Main results

* `TauCeti.IsTriangleField.snd_snd_eq_zero`, `TauCeti.IsTriangleField.snd_fst_eq_one`,
  `TauCeti.IsTriangleField.snd_fst_eq_snd_snd`: the trajectories of a triangle field stay on the
  edge they meet.
* `TauCeti.IsTriangleField.isContinuationField_bottomEdge`,
  `TauCeti.IsTriangleField.isContinuationField_rightEdge`,
  `TauCeti.IsTriangleField.isContinuationField_diagonal`: the three edge fields of a triangle field
  are continuation fields.
* `TauCeti.IsTriangleField.morseContinuationSlice_bottomEdge`,
  `TauCeti.IsTriangleField.morseContinuationSlice_rightEdge`,
  `TauCeti.IsTriangleField.morseContinuationSlice_diagonal`: their continuation slices.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps, Lemma 4.3).
-/

public section

open Filter Set
open scoped ContDiff Gradient Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Trajectories along the edges -/

namespace IsTriangleField

variable {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C : ℝ}
  {W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z}
  {γ : ℝ → M × WithLp 2 (ℝ × ℝ)} {s₀ : ℝ}

section Edges

variable (hW : IsTriangleField X₀ X₁ X₂ C W) (hγ : IsMIntegralCurve γ W)
  (h₀ : (γ s₀).2 ∈ triangleBase)
include hW hγ h₀

/-- **A trajectory meeting the edge `v = 0` stays on it.** -/
theorem snd_snd_eq_zero (hv : (γ s₀).2.snd = 0) (s : ℝ) : (γ s).2.snd = 0 := by
  rw [hW.snd_eq_triangleBaseFlow hγ h₀ s]
  exact (snd_triangleBaseFlow_eq_zero_iff C _ (by simp [hv])).2 hv

/-- **A trajectory meeting the edge `u = 1` stays on it.** -/
theorem snd_fst_eq_one (hu : (γ s₀).2.fst = 1) (s : ℝ) : (γ s).2.fst = 1 := by
  have h := mem_triangleBase.1 h₀
  rw [hW.snd_eq_triangleBaseFlow hγ h₀ s]
  exact (fst_triangleBaseFlow_eq_one_iff C _ ⟨by linarith, h.2.2⟩).2 hu

/-- **A trajectory meeting the diagonal `u = v` stays on it.** -/
theorem snd_fst_eq_snd_snd (huv : (γ s₀).2.fst = (γ s₀).2.snd) (s : ℝ) :
    (γ s).2.fst = (γ s).2.snd := by
  have h := mem_triangleBase.1 h₀
  rw [hW.snd_eq_triangleBaseFlow hγ h₀ s]
  exact (fst_triangleBaseFlow_eq_snd_iff C _ ⟨by linarith, h.2.2⟩
    ⟨by linarith, by linarith⟩).2 huv

end Edges

end IsTriangleField

/-! ### The three edges of a triangle field -/

section Triangle

variable {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C : ℝ}
  {W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z}

/-- Along an affine line `t ↦ P + t • D` of the base plane whose open segment `0 < t < 1` lies in
the triangle, the field along the line is a continuation field from `Y₀` to `Y₁` when `W` has space
component `Y₀` near `P` and `Y₁` near `P + D` within the triangle. -/
private theorem isContinuationField_lineContinuationField {P D b₁ : WithLp 2 (ℝ × ℝ)}
    {Y₀ Y₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hmem : ∀ t ∈ Ioo (0 : ℝ) 1, P + t • D ∈ triangleBase) (hb₁ : P + D = b₁)
    (hY₀ : ∀ᶠ b in 𝓝[triangleBase] P, ∀ x, (W (x, b) : E × WithLp 2 (ℝ × ℝ)).1 = Y₀ x)
    (hY₁ : ∀ᶠ b in 𝓝[triangleBase] b₁, ∀ x, (W (x, b) : E × WithLp 2 (ℝ × ℝ)).1 = Y₁ x) :
    IsContinuationField Y₀ Y₁ C (lineContinuationField C W P D) := by
  have hc : Continuous fun t : ℝ ↦ P + t • D := by fun_prop
  refine ⟨fun z _ ↦ lineContinuationField_snd z, ?_, ?_⟩ <;> simp only [lineContinuationField_fst]
  · refine (tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hmem⟩
      ).eventually hY₀
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine (tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hmem⟩
      ).eventually hY₁
    simpa [hb₁] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds

/-- The middle-level continuation slice of the field along a line, with the middle point and the
end of the line written as `m` and `b₁`. -/
private theorem morseContinuationSlice_lineContinuationField_eq_of_eq {P D m b₁ : WithLp 2 (ℝ × ℝ)}
    (hD : D ≠ 0)
    (hsnd : ∀ x (t : ℝ), (W (x, P + t • D) : E × WithLp 2 (ℝ × ℝ)).2 = (C * t * (1 - t ^ 2)) • D)
    (hm : P + (1 / 2 : ℝ) • D = m) (hb₁ : P + D = b₁)
    (hinv : ∀ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W → (γ 0).2 = m →
      ∀ s, ∃ t : ℝ, (γ s).2 = P + t • D) (p q : M) :
    morseContinuationSlice (lineContinuationField C W P D) p q =
      {x | ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧ γ 0 = (x, m) ∧
        Tendsto γ atBot (𝓝 (p, P)) ∧ Tendsto γ atTop (𝓝 (q, b₁))} := by
  subst hm hb₁
  exact morseContinuationSlice_lineContinuationField_eq hD hsnd hinv p q

namespace IsTriangleField

variable (hW : IsTriangleField X₀ X₁ X₂ C W)
include hW

/-- The base component of a triangle field along the line `t ↦ (a, b) + t • (c, d)`, in
coordinates. -/
private theorem snd_toLp_add_smul_toLp (x : M) (a b c d t : ℝ) :
    (W (x, WithLp.toLp 2 (a, b) + t • WithLp.toLp 2 (c, d)) : E × WithLp 2 (ℝ × ℝ)).2 =
      WithLp.toLp 2 (C * (a + t * c) * (1 - (a + t * c) ^ 2),
        C * (b + t * d) * (1 - (b + t * d) ^ 2)) := by
  rw [hW.snd_eq, gradient_triangleBasePotential]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The base component of a triangle field along the edge `v = 0`. -/
private theorem snd_bottomEdge (x : M) (t : ℝ) :
    (W (x, WithLp.toLp 2 (0, 0) + t • WithLp.toLp 2 (1, 0)) : E × WithLp 2 (ℝ × ℝ)).2 =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
  rw [hW.snd_toLp_add_smul_toLp]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp

/-- The base component of a triangle field along the edge `u = 1`. -/
private theorem snd_rightEdge (x : M) (t : ℝ) :
    (W (x, WithLp.toLp 2 (1, 0) + t • WithLp.toLp 2 (0, 1)) : E × WithLp 2 (ℝ × ℝ)).2 =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := by
  rw [hW.snd_toLp_add_smul_toLp]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp

/-- The base component of a triangle field along the diagonal `u = v`. -/
private theorem snd_diagonal (x : M) (t : ℝ) :
    (W (x, WithLp.toLp 2 (0, 0) + t • WithLp.toLp 2 (1, 1)) : E × WithLp 2 (ℝ × ℝ)).2 =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) := by
  rw [hW.snd_toLp_add_smul_toLp]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp

/-- **The edge `v = 0` carries a continuation from `X₀` to `X₁`.** The field of a triangle field
along the edge `v = 0` of the triangle, read as the line `t ↦ (0, 0) + t • (1, 0)`, is a
continuation field from `X₀` to `X₁` at the same rate. -/
theorem isContinuationField_bottomEdge :
    IsContinuationField X₀ X₁ C
      (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 0))) :=
  isContinuationField_lineContinuationField (fun t ht ↦ by simp [ht.1.le, ht.2.le])
    (by simp) hW.eventually_fst_eq_source hW.eventually_fst_eq_corner

/-- **The edge `u = 1` carries a continuation from `X₁` to `X₂`.** The field of a triangle field
along the edge `u = 1` of the triangle, read as the line `t ↦ (1, 0) + t • (0, 1)`, is a
continuation field from `X₁` to `X₂` at the same rate. -/
theorem isContinuationField_rightEdge :
    IsContinuationField X₁ X₂ C
      (lineContinuationField C W (WithLp.toLp 2 (1, 0)) (WithLp.toLp 2 (0, 1))) :=
  isContinuationField_lineContinuationField (fun t ht ↦ by simp [ht.1.le, ht.2.le])
    (by simp [WithLp.ext_iff]) hW.eventually_fst_eq_corner hW.eventually_fst_eq_sink

/-- **The diagonal carries a continuation from `X₀` to `X₂`.** The field of a triangle field along
the diagonal `u = v` of the triangle, read as the line `t ↦ (0, 0) + t • (1, 1)`, is a continuation
field from `X₀` to `X₂` at the same rate. -/
theorem isContinuationField_diagonal :
    IsContinuationField X₀ X₂ C
      (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 1))) :=
  isContinuationField_lineContinuationField (fun t ht ↦ by simp [ht.1.le, ht.2.le])
    (by simp) hW.eventually_fst_eq_source hW.eventually_fst_eq_sink

/-- **Continuation trajectories along the edge `v = 0`.** The middle-level slice of the
continuation trajectories from `(p, 0)` to `(q, 1)` of the field of a triangle field along the edge
`v = 0` consists of the points `x` such that a trajectory of the triangle field through
`(x, (1 / 2, 0))` runs from `(p, (0, 0))` to `(q, (1, 0))`. -/
theorem morseContinuationSlice_bottomEdge (p q : M) :
    morseContinuationSlice
        (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 0))) p q =
      {x | ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧
        γ 0 = (x, WithLp.toLp 2 (1 / 2, 0)) ∧ Tendsto γ atBot (𝓝 (p, WithLp.toLp 2 (0, 0))) ∧
          Tendsto γ atTop (𝓝 (q, WithLp.toLp 2 (1, 0)))} :=
  morseContinuationSlice_lineContinuationField_eq_of_eq (by simp) hW.snd_bottomEdge
    (by simp [WithLp.ext_iff]) (by simp) (fun γ hγ hγ0 s ↦ ⟨(γ s).2.fst,
      (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by
        simp [hW.snd_snd_eq_zero hγ (s₀ := 0) (by norm_num [hγ0]) (by simp [hγ0]) s]))⟩) p q

/-- **Continuation trajectories along the edge `u = 1`.** The middle-level slice of the
continuation trajectories from `(q, 0)` to `(r, 1)` of the field of a triangle field along the edge
`u = 1` consists of the points `x` such that a trajectory of the triangle field through
`(x, (1, 1 / 2))` runs from `(q, (1, 0))` to `(r, (1, 1))`. -/
theorem morseContinuationSlice_rightEdge (q r : M) :
    morseContinuationSlice
        (lineContinuationField C W (WithLp.toLp 2 (1, 0)) (WithLp.toLp 2 (0, 1))) q r =
      {x | ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧
        γ 0 = (x, WithLp.toLp 2 (1, 1 / 2)) ∧ Tendsto γ atBot (𝓝 (q, WithLp.toLp 2 (1, 0))) ∧
          Tendsto γ atTop (𝓝 (r, WithLp.toLp 2 (1, 1)))} :=
  morseContinuationSlice_lineContinuationField_eq_of_eq (by simp) hW.snd_rightEdge
    (by simp [WithLp.ext_iff]) (by simp [WithLp.ext_iff]) (fun γ hγ hγ0 s ↦ ⟨(γ s).2.snd,
      (WithLp.ext_iff 2).2 (Prod.ext (by
        simp [hW.snd_fst_eq_one hγ (s₀ := 0) (by norm_num [hγ0]) (by simp [hγ0]) s]) (by simp))⟩)
    q r

/-- **Continuation trajectories along the diagonal are triangle trajectories.** The middle-level
slice of the continuation trajectories from `(p, 0)` to `(r, 1)` of the field of a triangle field
along the diagonal consists of the points `x` such that `(x, (1 / 2, 1 / 2))` lies on the slice
`TauCeti.morseTriangleSlice W p r` of the triangle trajectories: these are the triangle
trajectories whose base orbit is the diagonal. -/
theorem morseContinuationSlice_diagonal (p r : M) :
    morseContinuationSlice
        (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 1))) p r =
      (fun x ↦ (x, WithLp.toLp 2 (1 / 2, 1 / 2))) ⁻¹' morseTriangleSlice W p r := by
  rw [morseContinuationSlice_lineContinuationField_eq_of_eq (m := WithLp.toLp 2 (1 / 2, 1 / 2))
    (b₁ := WithLp.toLp 2 (1, 1)) (by simp) hW.snd_diagonal (by simp [WithLp.ext_iff]) (by simp)
    (fun γ hγ hγ0 s ↦ ⟨(γ s).2.fst,
      (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by
        simp [hW.snd_fst_eq_snd_snd hγ (s₀ := 0) (by norm_num [hγ0]) (by simp [hγ0]) s]))⟩) p r]
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_morseTriangleSlice]
  exact ⟨fun hx ↦ ⟨by norm_num, by norm_num, hx⟩, fun hx ↦ hx.2.2⟩

end IsTriangleField

end Triangle

end TauCeti

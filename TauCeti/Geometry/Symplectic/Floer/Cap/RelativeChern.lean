/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Chern
public import TauCeti.Topology.VectorBundle.Complex.CylinderClutching
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.LoopFrame

/-!
# The first Chern number of a capped cylinder

Let `w` be a smooth based homotopy from a loop `γ₁` to a loop `γ₂` at `x` in a manifold `M`
(`TauCeti.Floer.IsSmoothBasedHomotopy`): a cylinder from `γ₁` at `s = 0` to `γ₂` at `s = 1` whose
seam `t = 0` stays at `x`, such as a Floer cylinder, a continuation cylinder, or a pair of pants
read as a cylinder from its output to the concatenation of its inputs. Let `u₁` and `u₂` be smooth
based caps of `γ₁` and `γ₂`. Gluing `u₂` to `w` gives the raw cap `w ≫ u₂` of `γ₁`, and the
class of the cylinder relative to the two caps is the sphere `(w ≫ u₂) -ᵥ u₁ ∈ π₂(M, x)` by which
it differs from `u₁`. Let `J` be an almost complex structure tamed by a fiberwise nondegenerate
two-form `σ`, and let `χ₁`, `χ₂` be frames of the complex vector bundle `(TM, J)` over the two
caps: real frames, complex linear for `J`, constant on the three edges of the unit square where
the caps are at `x`. This file proves

`c₁((w ≫ u₂) -ᵥ u₁) = c₁^χ(w)`

(`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber`):
the first Chern number of the class of the capped cylinder is the relative first Chern number
`TauCeti.cylinderClutchingNumber` of `(TM, J)` along the cylinder, relative to the frames along
its two ends which extend over the caps. This is the clutching identity through which the term
`2 c₁(A)` of the index formula for Floer cylinders and pairs of pants on a manifold arises: the
index computed in frames along the ends is read in frames which extend over the caps, and the
relative first Chern number of the cylinder relative to those frames is the Chern number of the
class of the capped cylinder. For a cylinder from `γ` to the constant loop, glued to the constant
cap, this is the first Chern number of the sphere bounded by two caps of `γ` of
`TauCeti.Geometry.Symplectic.Floer.Cap.Chern`.

**The proof.** The glued cap `W = rectangleTrans w u₂` of `γ₁` is a smooth based cap
(`TauCeti.Floer.IsSmoothBasedHomotopy.rectangleTrans`) whose raw cap is `w ≫ u₂`; choose a frame `χ`
over it, constant on its edges (`TauCeti.Floer.IsSmoothBasedCap.exists_frame_eq_on_edges`). Along
`γ₁`, where `W` is at `s = 0`, the frame `χ₁` is `χ ∘ k`, and along `γ₂`, where `W` is at
`s = 1/2`, the frame `χ₂` is `χ ∘ k₂`, for loops `k`, `k₂` of complex automorphisms of the model.

* By clutching the sphere glued from `u₁` and `W`,
  `2π c₁((w ≫ u₂) -ᵥ u₁)` is minus the angle swept by `det k`
  (`TauCeti.Floer.IsSmoothBasedCap.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq`).
* The left half of the square of `W` is the cylinder `w` reparametrized along `s`, and over it `χ`
  is a frame over the whole cylinder. So `2π c₁^χ(w)` is the angle swept by `det k₂` minus the
  angle swept by `det k` (`TauCeti.cylinderClutchingNumber_mul_two_pi_eq_of_continuous`,
  `TauCeti.cylinderClutchingNumber_reparam`).
* The right half of the square of `W` is `u₂` reparametrized along `s`, and over it both `χ` and
  `χ₂` are frames over the whole cylinder, constant at its end `s = 1`, the centre of `u₂`. So the
  determinant of `k₂` sweeps no angle.

## Main results

* `TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber`: the
  first Chern number of the class of a capped cylinder is its relative first Chern number
  relative to frames along its ends which extend over the caps.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the relative first Chern number by clutching) and Section 12.1 (the grading of
  capped periodic orbits).
* C. Wendl, *Lectures on Symplectic Field Theory*, arXiv:1612.01009 (the relative first Chern
  number `c₁^τ` relative to asymptotic trivializations and the Riemann–Roch formula for punctured
  surfaces).
-/

public section

noncomputable section

open Bundle Set Module CategoryTheory
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] in
/-- Values of a frame along a map `u` at equal points agree in the model space `E`.

Here and below, a frame `χ z` of `T_(u z) M` is read as a frame of `T_b M` at a point `b` equal to
`u z` (in `complexFrame (b := _)` and in `TotalSpace.ext _ HEq.rfl`) by the definitional equality of
both tangent spaces with `E`, as in
`TauCeti.ContMDiffAlmostComplexStructure.apply_I_smul_of_eq`. -/
private theorem frame_apply_congr {Z : Type*} {u : Z → M} (χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z))
    {z z' : Z} (hz : z = z') (v : G) : (χ z v : E) = χ z' v := by
  subst hz
  rfl

variable [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M} {x : M} {γ γ₁ γ₂ : Ω M x}
  {u w u₁ u₂ : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- On a frame `χ` over a cap, constant on the edges `t = 0` and `t = 1`, the values there agree. -/
private theorem apply_eq_of_eq_on_edges {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v) {s s' t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (ht : t = 0 ∨ t = 1) (ht' : t' = 0 ∨ t' = 1) (v : G) : χ (s, t) v = χ (s', t') v :=
  (hχ₀ s t hs (by rcases ht with rfl | rfl <;> simp) (Or.inr ht) v).trans
    (hχ₀ s' t' hs' (by rcases ht' with rfl | rfl <;> simp) (Or.inr ht') v).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- On a frame `χ` over a cap, constant on its edges, the values along the edge `s = 1` agree. -/
private theorem apply_eq_of_fst_eq_one {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (v : G) : χ (1, t) v = χ (1, t') v :=
  (hχ₀ 1 t ⟨zero_le_one, le_rfl⟩ ht (Or.inl rfl) v).trans
    (hχ₀ 1 t' ⟨zero_le_one, le_rfl⟩ ht' (Or.inl rfl) v).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- Real frames along the loop of a smooth based cap which agree with a frame over the cap,
constant on its edges at the base point, give a frame of `(TM, J)` along the loop. -/
private theorem IsSmoothBasedCap.isLoopFrame_complexFrame (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {f : unitInterval → M} (hf : ∀ t, f t = u (0, t))
    {ρ : ∀ t, G ≃L[ℝ] TangentSpace I (f t)}
    (hρJ : ∀ t v, ρ t (Complex.I • v) = J.toContMDiff 0 (f t) (ρ t v))
    (hρ : ∀ t v, ρ t v = χ (0, t) v) :
    IsLoopFrame f fun t ↦ (J.toContMDiff 0).complexFrame (ρ t) (hρJ t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine (J.toContMDiff 0).isLoopFrame_complexFrame ?_ ((hχ.comp (by fun_prop :
    Continuous fun q : unitInterval × G ↦ (((0 : ℝ), (q.1 : ℝ)), q.2))).congr
      fun q ↦ TotalSpace.ext (hf q.1).symm (heq_of_eq (hρ q.1 q.2).symm)) hρJ fun v ↦ ?_
  · rw [hf, hf]
    simpa using (hu.apply_seam_one 0).trans (hu.apply_seam 0).symm
  · rw [hρ, hρ]
    exact apply_eq_of_eq_on_edges hχ₀ h0 h0 (by simp) (by simp) v

omit [T2Space M] [SigmaCompactSpace M] in
/-- A frame `χ` over a smooth based cap, constant on its edges, read along a strip
`g : I² → ℝ × ℝ` of the cap which keeps the coordinate `t` and stays in `0 ≤ s ≤ 1`, takes the
same values in the total space of `(TM, J)` on the top and bottom edges of the square. -/
private theorem IsSmoothBasedCap.mk_complexFrame_top_eq_bottom (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχJ : ∀ z v, χ z (Complex.I • v) = J.toContMDiff 0 (u z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {g : (Fin 2 → unitInterval) → ℝ × ℝ} (hg₁ : ∀ y, (g y).1 ∈ Icc (0 : ℝ) 1)
    (hg₂ : ∀ y, (g y).2 = y 1) {f : (Fin 2 → unitInterval) → M} (hf : ∀ y, f y = u (g y))
    (s : unitInterval) (v : G) :
    TotalSpace.mk' G (f ![s, 1]) ((J.toContMDiff 0).complexFrame (b := f ![s, 1])
        (χ (g ![s, 1])) ((J.toContMDiff 0).apply_I_smul_of_eq (hf _) (hχJ _)) v) =
      TotalSpace.mk' G (f ![s, 0]) ((J.toContMDiff 0).complexFrame (b := f ![s, 0])
        (χ (g ![s, 0])) ((J.toContMDiff 0).apply_I_smul_of_eq (hf _) (hχJ _)) v) := by
  have hg (i : unitInterval) : g ![s, i] = ((g ![s, i]).1, (i : ℝ)) :=
    Prod.ext rfl (by simpa using hg₂ ![s, i])
  refine (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
    (TotalSpace.ext ?_ (heq_of_eq ?_))
  · rw [hf, hf, hg 1, hg 0]
    simpa using (hu.apply_seam_one ⟨_, hg₁ _⟩).trans (hu.apply_seam ⟨_, hg₁ _⟩).symm
  · exact (frame_apply_congr χ (hg 1) v).trans ((apply_eq_of_eq_on_edges hχ₀
      (s := (g ![s, 1]).1) (s' := (g ![s, 0]).1) (t := ((1 : unitInterval) : ℝ))
      (t' := ((0 : unitInterval) : ℝ)) (hg₁ _) (hg₁ _) (by simp) (by simp) v).trans
        (frame_apply_congr χ (hg 0) v).symm)

/-- The first Chern number of the sphere bounded by two smooth caps, from frames over them which
differ along the loop by complex automorphisms `k t`: `2π` times it is minus the angle swept by the
determinant of `k`. -/
private theorem IsSmoothBasedCap.firstChernHom_mul_two_pi_eq_neg_sweptAngle
    (h : σ.IsNondegenerate) (hJ : σ.Tames J) (hu : IsSmoothBasedCap I γ u)
    (hu' : IsSmoothBasedCap I γ u₁)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)} {χ' : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ' : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ' q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v))
    (hχJ' : ∀ z v, χ' z (Complex.I • v) = J (u₁ z) (χ' z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    (hχ₀' : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ' (s, t) v = χ' (1, 0) v)
    {k : unitInterval → G ≃L[ℂ] G} (hk : Continuous fun t ↦ (k t : G →L[ℂ] G))
    (hχk : ∀ (t : unitInterval) v, χ (0, t) v = χ' (0, t) (k t v)) :
    (h.firstChernHom x (hu'.homotopyClass -ᵥ hu.homotopyClass) : ℝ) * (2 * Real.pi) =
      -Circle.sweptAngle fun t ↦ (k t).normalizedDet := by
  obtain ⟨θ, hθ⟩ := Circle.exists_lift
    (⟨⟨fun t ↦ (k t).normalizedDet, hk.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  have hθk (t : unitInterval) : Circle.exp (θ t) = (k t).normalizedDet := hθ t
  rw [hu.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq h hJ hu' hχ hχ' hχJ hχJ'
    hχ₀ hχ₀' hχk θ.continuous hθk, Circle.sweptAngle_eq_sub hk.normalizedDet θ.continuous hθk]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The left half of the square of the cap glued from a smooth based homotopy `w` and a smooth based
cap `u₂` reparametrizes `w` along `s`. -/
private theorem IsSmoothBasedHomotopy.exists_rectangleTrans_left
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂) :
    ∃ φ : C(unitInterval, unitInterval), φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ y : Fin 2 → unitInterval,
      _root_.TauCeti.rectangleTrans w u₂ ((y 0 : ℝ) / 2, y 1) = w (φ (y 0), y 1) :=
  ⟨⟨fun s ↦ ⟨Real.smoothTransition (3 * ((s : ℝ) / 2)), Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩,
      (Real.smoothTransition.continuous.comp (by fun_prop)).subtype_mk _⟩,
    Subtype.ext (by simp), Subtype.ext (by
      simpa using Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3 * 2⁻¹)),
    fun y ↦ rectangleTrans_eq_left (hw.apply_one_eq_apply_zero hu₂)
      (by simp only; linarith [(y 0).property.2])⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The right half of the square of the cap glued from a smooth based homotopy `w` and a smooth
based cap `u₂` reparametrizes `u₂` along a strip `g` which keeps the coordinate `t`, stays in
`0 ≤ s ≤ 1`, and runs from `s = 0` to `s = 1`. -/
private theorem IsSmoothBasedHomotopy.exists_rectangleTrans_right
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂) :
    ∃ g : (Fin 2 → unitInterval) → ℝ × ℝ, Continuous g ∧ (∀ y, (g y).1 ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, (g y).2 = y 1) ∧ (∀ t, g ![0, t] = (0, (t : ℝ))) ∧ (∀ t, g ![1, t] = (1, (t : ℝ))) ∧
      ∀ y, _root_.TauCeti.rectangleTrans w u₂ (((y 0 : ℝ) + 1) / 2, y 1) = u₂ (g y) :=
  ⟨fun y ↦ (Real.smoothTransition (3 * (((y 0 : ℝ) + 1) / 2) - 2), y 1),
    (Real.smoothTransition.continuous.comp (by fun_prop)).prodMk (by fun_prop),
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun _ ↦ rfl,
    fun _ ↦ by norm_num [Real.smoothTransition.zero_of_nonpos], fun _ ↦ by norm_num,
    fun y ↦ rectangleTrans_eq_right (hw.apply_one_eq_apply_zero hu₂)
      (by simp only; linarith [(y 0).property.1])⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The left half of a capped cylinder.** Let `W` be the cap glued from a smooth based homotopy
`w` from `γ₁` to `γ₂` and a smooth based cap `u₂` of `γ₂`, with a frame `χ` over it constant on its
edges. Let `ρ₀`, `ρ₁` be frames along the ends of the cylinder `c` of `w`, which differ from `χ`
by complex automorphisms `k t` along `γ₁` and `k₂ t` along `γ₂`. Then `2π` times the relative first
Chern number of `c` relative to `ρ₀` and `ρ₁` is the angle swept by the determinant of `k₂` minus
that swept by the determinant of `k`. On the left half of the square of `W`, which reparametrizes
`w`, the frame `χ` is a frame over the whole cylinder. -/
private theorem IsSmoothBasedHomotopy.cylinderClutchingNumber_mul_two_pi_eq
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (_root_.TauCeti.rectangleTrans w u₂ z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦
      (⟨_root_.TauCeti.rectangleTrans w u₂ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v,
      χ z (Complex.I • v) = J.toContMDiff 0 (_root_.TauCeti.rectangleTrans w u₂ z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {c : C(Fin 2 → unitInterval, M)} (hc : ∀ y, c y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (c ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (c ![1, t]) (ρ₁ t v))
    (hτ₀ : IsLoopFrame (fun t ↦ c ![0, t])
      fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
    (hτ₁ : IsLoopFrame (fun t ↦ c ![1, t])
      fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t))
    {k k₂ : unitInterval → G ≃L[ℂ] G} (hρ₀k : ∀ t v, ρ₀ t v = χ (0, t) (k t v))
    (hρ₁k : ∀ t v, ρ₁ t v = χ (1 / 2, t) (k₂ t v)) :
    (cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) : ℝ) * (2 * Real.pi) =
      Circle.sweptAngle (fun t ↦ (k₂ t).normalizedDet) -
        Circle.sweptAngle fun t ↦ (k t).normalizedDet := by
  have hW : IsSmoothBasedCap I γ₁ (_root_.TauCeti.rectangleTrans w u₂) := hw.rectangleTrans hu₂
  -- The left half `L` of the square of the cap reparametrizes the cylinder `c`.
  obtain ⟨φL, hφL₀, hφL₁, hφL⟩ := hw.exists_rectangleTrans_left hu₂
  let L : C(Fin 2 → unitInterval, M) :=
    ⟨fun y ↦ _root_.TauCeti.rectangleTrans w u₂ ((y 0 : ℝ) / 2, y 1),
      hW.contMDiff.continuous.comp (by fun_prop)⟩
  have hL (y : Fin 2 → unitInterval) : L y = c ![φL (y 0), y 1] := by
    rw [hc]
    exact (hφL y).trans (by simp)
  have hL₀ (t : unitInterval) : L ![0, t] = c ![0, t] := by
    simpa [hφL₀] using hL ![0, t]
  have hL₁ (t : unitInterval) : L ![1, t] = c ![1, t] := by simpa [hφL₁] using hL ![1, t]
  -- The end frames read along `L`, and the frame `χ` over `L`.
  let τL₀ : ∀ t, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (L ![0, t]) :=
    fun t ↦ (J.toContMDiff 0).complexFrame (b := L ![0, t]) (ρ₀ t)
      ((J.toContMDiff 0).apply_I_smul_of_eq (hL₀ t) (hρ₀J t))
  let τL₁ : ∀ t, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (L ![1, t]) :=
    fun t ↦ (J.toContMDiff 0).complexFrame (b := L ![1, t]) (ρ₁ t)
      ((J.toContMDiff 0).apply_I_smul_of_eq (hL₁ t) (hρ₁J t))
  have hτL₀ (t : unitInterval) (v : G) : TotalSpace.mk' G (L ![0, t]) (τL₀ t v) =
      TotalSpace.mk' G (c ![0, t]) ((J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t) v) :=
    (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _ (TotalSpace.ext (hL₀ t) HEq.rfl)
  have hτL₁ (t : unitInterval) (v : G) : TotalSpace.mk' G (L ![1, t]) (τL₁ t v) =
      TotalSpace.mk' G (c ![1, t]) ((J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t) v) :=
    (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _ (TotalSpace.ext (hL₁ t) HEq.rfl)
  let ΦL : ∀ y, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (L y) :=
    fun y ↦ (J.toContMDiff 0).complexFrame (b := L y) (χ ((y 0 : ℝ) / 2, y 1))
      ((J.toContMDiff 0).apply_I_smul_of_eq rfl (hχJ _))
  have hTL := cylinderClutchingNumber_mul_two_pi_eq_of_continuous (Φ := ΦL)
    ((J.toContMDiff 0).continuous_complexFrame_comp hχ hχJ
      (g := fun y : Fin 2 → unitInterval ↦ ((y 0 : ℝ) / 2, y 1)) (by fun_prop) (f := L)
      fun _ ↦ rfl)
    (hW.mk_complexFrame_top_eq_bottom hχJ hχ₀ (g := fun y ↦ ((y 0 : ℝ) / 2, y 1))
      (fun y ↦ ⟨by linarith [(y 0).property.1], by linarith [(y 0).property.2]⟩) (fun _ ↦ rfl)
      (f := L) fun _ ↦ rfl)
    (hτ₀.of_totalSpaceMk'_eq hτL₀) (hτ₁.of_totalSpaceMk'_eq hτL₁)
  -- Along the ends of `L`, the end frames read in `χ` are `k` and `k₂`.
  have hk₀ (t : unitInterval) : (τL₀ t).trans (ΦL ![0, t]).symm = k t :=
    (J.toContMDiff 0).complexFrame_trans_complexFrame_symm _ _ fun v ↦
      (hρ₀k t v).trans (frame_apply_congr χ (by simp) _)
  have hk₂ (t : unitInterval) : (τL₁ t).trans (ΦL ![1, t]).symm = k₂ t :=
    (J.toContMDiff 0).complexFrame_trans_complexFrame_symm _ _ fun v ↦
      (hρ₁k t v).trans (frame_apply_congr χ (by simp) _)
  have hcT (s : unitInterval) : c ![s, 1] = c ![s, 0] := by
    rw [hc, hc]
    simpa using (hw.apply_seam_one s).trans (hw.apply_seam s).symm
  rw [← cylinderClutchingNumber_reparam φL hφL₀ hφL₁ hL hcT hτ₀ hτ₁ hτL₀ hτL₁, hTL]
  simp only [hk₀, hk₂]

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The right half of a capped cylinder.** Let `W` be the cap glued from a smooth based homotopy
`w` from `γ₁` to `γ₂` and a smooth based cap `u₂` of `γ₂`, with a frame `χ` over it constant on its
edges, and let `χ₂` be a frame over `u₂` constant on its edges. Along `γ₂`, where `W` is at
`s = 1/2`, they differ by complex automorphisms `k₂ t`, and the determinant of `k₂` sweeps no angle:
on the right half of the square of `W`, which reparametrizes `u₂`, both are frames over the whole
cylinder, and at its end `s = 1` both are constant. -/
private theorem IsSmoothBasedHomotopy.sweptAngle_eq_zero
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (_root_.TauCeti.rectangleTrans w u₂ z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦
      (⟨_root_.TauCeti.rectangleTrans w u₂ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v,
      χ z (Complex.I • v) = J.toContMDiff 0 (_root_.TauCeti.rectangleTrans w u₂ z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J.toContMDiff 0 (u₂ z) (χ₂ z v))
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    {k₂ : unitInterval → G ≃L[ℂ] G}
    (hk₂ : ∀ (t : unitInterval) v, χ₂ (0, t) v = χ (1 / 2, t) (k₂ t v)) :
    Circle.sweptAngle (fun t ↦ (k₂ t).normalizedDet) = 0 := by
  have hW : IsSmoothBasedCap I γ₁ (_root_.TauCeti.rectangleTrans w u₂) := hw.rectangleTrans hu₂
  -- The right half `R` of the square of the cap reparametrizes `u₂`.
  obtain ⟨gR, hgRc, hgR, hgR₂, hgR₀, hgR₁, hR⟩ := hw.exists_rectangleTrans_right hu₂
  let R : C(Fin 2 → unitInterval, M) :=
    ⟨fun y ↦ _root_.TauCeti.rectangleTrans w u₂ (((y 0 : ℝ) + 1) / 2, y 1),
      hW.contMDiff.continuous.comp (by fun_prop)⟩
  -- The frames `χ` and `χ₂` over `R`.
  let ΦR : ∀ y, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (R y) :=
    fun y ↦ (J.toContMDiff 0).complexFrame (b := R y) (χ (((y 0 : ℝ) + 1) / 2, y 1))
      ((J.toContMDiff 0).apply_I_smul_of_eq rfl (hχJ _))
  let ΨR : ∀ y, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (R y) :=
    fun y ↦ (J.toContMDiff 0).complexFrame (b := R y) (χ₂ (gR y))
      ((J.toContMDiff 0).apply_I_smul_of_eq (hR y) (hχ₂J _))
  have hΨR := (J.toContMDiff 0).continuous_complexFrame_comp hχ₂ hχ₂J (f := R) hgRc hR
  have hΨRT := hu₂.mk_complexFrame_top_eq_bottom hχ₂J hχ₂₀ hgR hgR₂ (f := R) hR
  have hΨR' : IsCylinderBoundaryFrame R ΨR := ⟨hΨR.continuousOn, hΨRT⟩
  have hTR := cylinderClutchingNumber_mul_two_pi_eq_of_continuous (Φ := ΦR)
    ((J.toContMDiff 0).continuous_complexFrame_comp hχ hχJ
      (g := fun y : Fin 2 → unitInterval ↦ (((y 0 : ℝ) + 1) / 2, y 1)) (by fun_prop) (f := R)
      fun _ ↦ rfl)
    (hW.mk_complexFrame_top_eq_bottom hχJ hχ₀ (g := fun y ↦ (((y 0 : ℝ) + 1) / 2, y 1))
      (fun y ↦ ⟨by linarith [(y 0).property.1], by linarith [(y 0).property.2]⟩) (fun _ ↦ rfl)
      (f := R) fun _ ↦ rfl)
    hΨR'.isLoopFrame_left hΨR'.isLoopFrame_right
  rw [cylinderClutchingNumber_eq_zero_of_continuous hΨR hΨRT (fun _ ↦ rfl) fun _ ↦ rfl] at hTR
  -- At the end `s = 1`, the centre of `u₂`, both frames are constant.
  have hconst (t : unitInterval) : (ΨR ![1, t]).trans (ΦR ![1, t]).symm =
      (ΨR ![1, 0]).trans (ΦR ![1, 0]).symm := by
    have hW1 (i : unitInterval) :
        ((((![1, i] 0 : unitInterval) : ℝ) + 1) / 2, ((![1, i] 1 : unitInterval) : ℝ)) =
          ((1 : ℝ), (i : ℝ)) := by norm_num
    have hR1 (i : unitInterval) : R ![1, i] = x :=
      (hR _).trans (by simpa [hgR₁] using hu₂.apply_one i)
    refine frame_trans_symm_eq_of_totalSpaceMk'_eq
      (fun v ↦ (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
        (TotalSpace.ext ((hR1 t).trans (hR1 0).symm) (heq_of_eq ?_)))
      fun v ↦ (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
        (TotalSpace.ext ((hR1 t).trans (hR1 0).symm) (heq_of_eq ?_))
    · exact (frame_apply_congr χ₂ (hgR₁ t) v).trans ((apply_eq_of_fst_eq_one hχ₂₀ t.property
        (0 : unitInterval).property v).trans (frame_apply_congr χ₂ (hgR₁ 0) v).symm)
    · exact (frame_apply_congr χ (hW1 t) v).trans ((apply_eq_of_fst_eq_one hχ₀ t.property
        (0 : unitInterval).property v).trans (frame_apply_congr χ (hW1 0) v).symm)
  -- At the end `s = 0`, along `γ₂`, the transition is `k₂`.
  have hk (t : unitInterval) : (ΨR ![0, t]).trans (ΦR ![0, t]).symm = k₂ t :=
    (J.toContMDiff 0).complexFrame_trans_complexFrame_symm _ _ fun v ↦
      (frame_apply_congr χ₂ (hgR₀ t) v).trans ((hk₂ t v).trans
          (frame_apply_congr χ (z := (1 / 2, t))
            (z' := ((((![0, t] 0 : unitInterval) : ℝ) + 1) / 2, ((![0, t] 1 : unitInterval) : ℝ)))
            (by norm_num) _))
  simpa [hconst, hk] using hTR

/-- **The first Chern number of a capped cylinder.** Let `w` be a smooth based homotopy from a loop
`γ₁` to a loop `γ₂` at `x`, a cylinder whose seam stays at `x`, and let `u₁` and `u₂` be smooth
based caps of `γ₁` and `γ₂`, in a manifold with a fiberwise nondegenerate two-form `σ` taming an
almost complex structure `J`. Let `χ₁` and `χ₂` be real frames of the tangent bundle along the
caps, continuous into the tangent bundle, complex linear for `J`, and constant on the three edges
`s = 1`, `t = 0`, `t = 1` of the unit square, where the caps are at the base point, and let `ρ₀`,
`ρ₁` be their restrictions to the two ends of the cylinder `c` of `w`. Then the first Chern number
of the sphere by which the raw cap `w ≫ u₂` of `γ₁`, the cap `u₂` glued to the cylinder, differs
from `u₁` is the relative first Chern number of `(TM, J)` along the cylinder relative to the end
frames `ρ₀` and `ρ₁`, which extend over the caps. -/
theorem IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber
    (h : σ.IsNondegenerate) (hJ : σ.Tames J) (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)} {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    {c : C(Fin 2 → unitInterval, M)} (hc : ∀ y, c y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (c ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (c ![1, t]) (ρ₁ t v))
    (hρ₀ : ∀ t v, ρ₀ t v = χ₁ (0, t) v) (hρ₁ : ∀ t v, ρ₁ t v = χ₂ (0, t) v) :
    h.firstChernHom x ((hw.homotopyClass ≫ hu₂.homotopyClass) -ᵥ hu₁.homotopyClass) =
      cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) := by
  -- The cap `W` of `γ₁` glued from `w` and `u₂`, with a frame `χ` over it.
  have hW : IsSmoothBasedCap I γ₁ (_root_.TauCeti.rectangleTrans w u₂) := hw.rectangleTrans hu₂
  rw [← hw.homotopyClass_rectangleTrans hu₂]
  obtain ⟨χ, hχ, hχJ, hχ₀⟩ := hW.exists_frame_eq_on_edges (G := G) (J := J)
  -- Along `γ₁`, where `W` is at `s = 0`, the frames over `u₁` and `W` differ by `k`; along `γ₂`,
  -- where `W` is at `s = 1/2`, the frames over `u₂` and `W` differ by `k₂`.
  have hW₁ (t : ℝ) : _root_.TauCeti.rectangleTrans w u₂ (0, t) = u₁ (0, t) :=
    hW.apply_zero_eq_apply_zero hu₁ t
  have hW₂ (t : ℝ) : _root_.TauCeti.rectangleTrans w u₂ (1 / 2, t) = u₂ (0, t) := by
    rw [rectangleTrans_eq_right (hw.apply_one_eq_apply_zero hu₂) (by norm_num)]
    norm_num [Real.smoothTransition.zero_of_nonpos]
  have hγ (s : ℝ) : Continuous fun q : unitInterval × G ↦ ((s, (q.1 : ℝ)), q.2) := by fun_prop
  obtain ⟨k, hk, hχk⟩ := J.exists_continuous_complex_frame_change
    (f := fun t : unitInterval ↦ u₁ (0, t)) (φ := fun t ↦ χ₁ (0, t)) (φ' := fun t ↦ χ (0, t))
    (hχ₁.comp (hγ 0)) ((hχ.comp (hγ 0)).congr fun q ↦ TotalSpace.ext (hW₁ q.1) HEq.rfl)
    (fun t v ↦ hχ₁J (0, t) v) fun t v ↦ by
      rw [← hW₁]
      exact hχJ (0, t) v
  obtain ⟨k₂, -, hχk₂⟩ := J.exists_continuous_complex_frame_change
    (f := fun t : unitInterval ↦ u₂ (0, t)) (φ := fun t ↦ χ₂ (0, t)) (φ' := fun t ↦ χ (1 / 2, t))
    (hχ₂.comp (hγ 0)) ((hχ.comp (hγ (1 / 2))).congr fun q ↦ TotalSpace.ext (hW₂ q.1) HEq.rfl)
    (fun t v ↦ hχ₂J (0, t) v) fun t v ↦ by
      rw [← hW₂]
      exact hχJ (1 / 2, t) v
  have hc₀ (t : unitInterval) : c ![0, t] = u₁ (0, t) := by
    rw [hc]
    simpa using (hw.apply_zero t).trans (hu₁.apply_zero t).symm
  have hc₁ (t : unitInterval) : c ![1, t] = u₂ (0, t) := by
    rw [hc]
    simpa using hw.apply_one_eq_apply_zero hu₂ t
  -- The frames over `W` and `u₂` are complex linear for `J` read at regularity `0`.
  have hJ₀ {u : ℝ × ℝ → M} {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
      (h : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v)) (z : ℝ × ℝ) (v : G) :
      χ z (Complex.I • v) = J.toContMDiff 0 (u z) (χ z v) :=
    (h z v).trans (J.toContMDiff_apply 0 _ _).symm
  have key := hw.cylinderClutchingNumber_mul_two_pi_eq hu₂ hχ (hJ₀ hχJ) hχ₀ hc hρ₀J hρ₁J
    (hu₁.isLoopFrame_complexFrame hχ₁ hχ₁₀ hc₀ hρ₀J hρ₀)
    (hu₂.isLoopFrame_complexFrame hχ₂ hχ₂₀ hc₁ hρ₁J hρ₁)
    (fun t v ↦ (hρ₀ t v).trans (hχk t v)) fun t v ↦ (hρ₁ t v).trans (hχk₂ t v)
  rw [hw.sweptAngle_eq_zero hu₂ hχ (hJ₀ hχJ) hχ₀ hχ₂ (hJ₀ hχ₂J) hχ₂₀ hχk₂, zero_sub,
    ← hu₁.firstChernHom_mul_two_pi_eq_neg_sweptAngle h hJ hW hχ₁ hχ hχ₁J hχJ hχ₁₀ hχ₀ hk hχk]
    at key
  exact_mod_cast (mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) key).symm

end TauCeti.Floer

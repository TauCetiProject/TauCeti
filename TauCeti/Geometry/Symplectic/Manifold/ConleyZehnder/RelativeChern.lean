/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Maslov
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Topology.VectorBundle.Complex.CylinderClutching

/-!
# The Conley–Zehnder indices at the ends of a cylinder and its relative first Chern number

Let `(M, σ)` be a manifold with a two-form, `J` an almost complex structure on `M`, and `u` a map
of the cylinder `[0, 1] × S¹` to `M`, read as a map of the unit square with `u (s, 1) = u (s, 0)`.
Its two ends are the loops `γ₀ t = u (0, t)` and `γ₁ t = u (1, t)`. Along each end `γᵢ` let `χᵢ`
be a *unitary frame* of the tangent bundle with model a complex inner product space `G`: a
periodic symplectic frame (`TauCeti.SmoothTwoForm.IsSymplecticFrame`) carrying
`Im ⟪·, ·⟫_ℂ` to `σ`, which is complex linear for `J`, `χᵢ t (i v) = J (χᵢ t v)`. Through
`J`, these frames are frames of the complex vector bundle `(TM, J)` along the two ends, and they
determine

* the **relative first Chern number** `c₁^χ(u)` of `(TM, J)` along the cylinder relative to them,
  `TauCeti.cylinderClutchingNumber`;
* for continuous families `Φᵢ(t) : T_(γᵢ 0) M ≃ T_(γᵢ t) M` of linear maps preserving `σ`, such
  as the linearized flows along the asymptotic orbits of a Floer cylinder, the **Conley–Zehnder
  indices** `CZ^χ(Φᵢ)` of `Φᵢ` read in `χᵢ` (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`).

Each of these numbers depends on the frames, but their combination

`2 c₁^χ(u) + CZ^χ(Φ₁) - CZ^χ(Φ₀)`

does not
(`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq`).
This is the cancellation which makes the right-hand side of the Riemann–Roch formula for
Cauchy–Riemann operators on surfaces with cylindrical ends, a combination of `n` times the Euler
characteristic of the punctured surface, `2 c₁^τ(E)` and the Conley–Zehnder indices of the ends read
in the trivializations `τ`, independent of `τ`; the cylinder has Euler characteristic `0`. When
the frames along the two ends are the ends of one such frame over the whole cylinder, the relative
first Chern number vanishes, and the invariant is the difference `CZ(Φ₁) - CZ(Φ₀)` of the indices
read in that frame
(`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub`).

The proof compares the two laws of change of frame. Let `χ'ᵢ` be other unitary frames along the
ends. They differ from `χᵢ` by loops `kᵢ` of unitary automorphisms of `G`,
`χᵢ t = χ'ᵢ t ∘ kᵢ t`, and let `θᵢ` be continuous lifts of the normalized complex determinants
`det_ℂ kᵢ / |det_ℂ kᵢ|` through `Circle.exp`, so that `θᵢ 1 - θᵢ 0` is `2π` times the winding
number of `det_ℂ kᵢ`.

* **The Conley–Zehnder indices.** Read in `χ'ᵢ`, the index of `Φᵢ` gains twice the Maslov index of
  the loop `kᵢ⁻¹`, which is minus the winding number of `det_ℂ kᵢ⁻¹`: in the convention of
  `TauCeti.SymplecticForm.conleyZehnderIndex`, `2π CZ^χ'(Φᵢ) = 2π CZ^χ(Φᵢ) + 2 (θᵢ 1 - θᵢ 0)`
  (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_mul_two_pi_eq_of_complex`).
* **The relative first Chern number.** The transition between the complex frames along the end
  `s = i` is the loop `kᵢ⁻¹`, so the change of trivialization law
  `TauCeti.cylinderClutchingNumber_mul_two_pi_eq` gives
  `2π c₁^χ'(u) = 2π c₁^χ(u) - (θ₁ 1 - θ₁ 0) + (θ₀ 1 - θ₀ 0)`: the end `s = 1` is oriented as the
  boundary of the cylinder and the end `s = 0` against it.

So the changes `2 (θᵢ 1 - θᵢ 0)` of the two indices are cancelled by twice the change of the
relative first Chern number. The relative sign of `c₁^χ` and `CZ^χ(Φ₁)` in the frame-independent
combination is fixed by these conventions; it is the sign of the recapping law
`CZ(Φ; γ, u') = CZ(Φ; γ, u) - 2 c₁(D' -ᵥ D)`
(`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom`), of which
this is the analogue for cylinders with frames prescribed at both ends.

## Main results

* `TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq`:
  `2 c₁^χ(u) + CZ^χ(Φ₁) - CZ^χ(Φ₀)` does not depend on the unitary frames `χ` along the ends of
  the cylinder.
* `TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub`:
  it is `CZ(Φ₁) - CZ(Φ₀)` read in the ends of a frame over the whole cylinder.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the relative first Chern number by clutching) and Appendix C.3 (the dependence of
  the Conley–Zehnder index of an asymptotic operator on the trivialization).
* C. Wendl, *Lectures on Symplectic Field Theory*, arXiv:1612.01009 (the relative first Chern
  number `c₁^τ` and the Conley–Zehnder indices relative to asymptotic trivializations in the
  Riemann–Roch formula for punctured surfaces).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] {u : C(Fin 2 → unitInterval, M)}

/-- A periodic real frame along a loop of a map of the cylinder, continuous into the tangent bundle
and complex linear for `J`, is a frame of `(TM, J)` along the loop. -/
private theorem isLoopFrame_complexFrame {γ : unitInterval → M} (hγ : γ 1 = γ 0)
    {χ : ∀ t, G ≃L[ℝ] TangentSpace I (γ t)}
    (hχ : Continuous fun q : unitInterval × G ↦ (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ t v, χ t (Complex.I • v) = J.toContMDiff 0 (γ t) (χ t v))
    (hχp : ∀ v, χ 0 v = χ 1 v) :
    IsLoopFrame γ fun t ↦ (J.toContMDiff 0).complexFrame (χ t) (hχJ t) :=
  ⟨(J.toContMDiff 0).continuous_complexFrame hχ hχJ, fun v ↦
    (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
      (TotalSpace.ext hγ (heq_of_eq (hχp v).symm))⟩

/-- **The relative first Chern number under a change of unitary end frames.** For a map `u` of the
cylinder and periodic real frames `χᵢ`, `χ'ᵢ` of the tangent bundle along its ends `s = i`, complex
linear for `J`, which differ by complex automorphisms `kᵢ` of the model, `χᵢ t = χ'ᵢ t ∘ kᵢ t`, and
for continuous lifts `θᵢ` of the normalized determinants of `kᵢ` through `Circle.exp`, `2π` times
the relative first Chern number of `(TM, J)` relative to `χ'₀` and `χ'₁` is `2π` times that
relative to `χ₀` and `χ₁`, minus `θ₁ 1 - θ₁ 0`, plus `θ₀ 1 - θ₀ 0`. -/
private theorem cylinderClutchingNumber_complexFrame_mul_two_pi_eq
    (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : Continuous fun q : unitInterval × G ↦ (⟨u ![0, q.1], χ₀ q.1 q.2⟩ : TangentBundle I M))
    (hχ₀' : Continuous fun q : unitInterval × G ↦
      (⟨u ![0, q.1], χ₀' q.1 q.2⟩ : TangentBundle I M))
    (hχ₁ : Continuous fun q : unitInterval × G ↦ (⟨u ![1, q.1], χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁' : Continuous fun q : unitInterval × G ↦
      (⟨u ![1, q.1], χ₁' q.1 q.2⟩ : TangentBundle I M))
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J.toContMDiff 0 (u ![0, t]) (χ₀ t v))
    (hχ₀J' : ∀ t v, χ₀' t (Complex.I • v) = J.toContMDiff 0 (u ![0, t]) (χ₀' t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J.toContMDiff 0 (u ![1, t]) (χ₁ t v))
    (hχ₁J' : ∀ t v, χ₁' t (Complex.I • v) = J.toContMDiff 0 (u ![1, t]) (χ₁' t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₀p' : ∀ v, χ₀' 0 v = χ₀' 1 v)
    (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v) (hχ₁p' : ∀ v, χ₁' 0 v = χ₁' 1 v)
    {k₀ k₁ : unitInterval → G ≃L[ℂ] G} (hk₀ : ∀ t v, χ₀ t v = χ₀' t (k₀ t v))
    (hk₁ : ∀ t v, χ₁ t v = χ₁' t (k₁ t v)) {θ₀ θ₁ : unitInterval → ℝ} (hθ₀ : Continuous θ₀)
    (hθ₁ : Continuous θ₁) (hθ₀k : ∀ t, Circle.exp (θ₀ t) = (k₀ t).normalizedDet)
    (hθ₁k : ∀ t, Circle.exp (θ₁ t) = (k₁ t).normalizedDet) :
    (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀' t) (hχ₀J' t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁' t) (hχ₁J' t)) : ℝ) * (2 * Real.pi) =
      cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) (hχ₀J t))
          (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) (hχ₁J t)) * (2 * Real.pi) -
        (θ₁ 1 - θ₁ 0) + (θ₀ 1 - θ₀ 0) := by
  have hγ (i : unitInterval) : u ![i, 1] = u ![i, 0] := hu i
  -- Along each end the transition between the complex frames is the loop `k⁻¹`, whose normalized
  -- determinant `-θ` lifts.
  have hswept {γ : unitInterval → M} {χ χ' : ∀ t, G ≃L[ℝ] TangentSpace I (γ t)}
      (hχJ : ∀ t v, χ t (Complex.I • v) = J.toContMDiff 0 (γ t) (χ t v))
      (hχJ' : ∀ t v, χ' t (Complex.I • v) = J.toContMDiff 0 (γ t) (χ' t v))
      {k : unitInterval → G ≃L[ℂ] G}
      (hk : ∀ t v, χ t v = χ' t (k t v)) {θ : unitInterval → ℝ} (hθ : Continuous θ)
      (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
      Circle.sweptAngle (fun t ↦ (((J.toContMDiff 0).complexFrame (χ' t) (hχJ' t)).trans
        ((J.toContMDiff 0).complexFrame (χ t) (hχJ t)).symm).normalizedDet) = -θ 1 - -θ 0 := by
    have hlift (t : unitInterval) : Circle.exp (-θ t) =
        (((J.toContMDiff 0).complexFrame (χ' t) (hχJ' t)).trans
          ((J.toContMDiff 0).complexFrame (χ t) (hχJ t)).symm).normalizedDet := by
      have htr : ((J.toContMDiff 0).complexFrame (χ' t) (hχJ' t)).trans
          ((J.toContMDiff 0).complexFrame (χ t) (hχJ t)).symm = (k t).symm := by
        ext v
        rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_eq,
          (J.toContMDiff 0).complexFrame_apply, (J.toContMDiff 0).complexFrame_apply, hk,
          ContinuousLinearEquiv.apply_symm_apply]
      rw [htr, ContinuousLinearEquiv.normalizedDet_symm, Circle.exp_neg, hθk]
    exact Circle.sweptAngle_eq_sub
      ((Circle.exp.continuous.comp hθ.neg).congr hlift) hθ.neg hlift
  rw [cylinderClutchingNumber_mul_two_pi_eq hu (isLoopFrame_complexFrame (hγ 0) hχ₀ hχ₀J hχ₀p)
    (isLoopFrame_complexFrame (hγ 0) hχ₀' hχ₀J' hχ₀p')
    (isLoopFrame_complexFrame (hγ 1) hχ₁ hχ₁J hχ₁p)
    (isLoopFrame_complexFrame (hγ 1) hχ₁' hχ₁J' hχ₁p'),
    hswept hχ₀J hχ₀J' hk₀ hθ₀ hθ₀k, hswept hχ₁J hχ₁J' hk₁ hθ₁ hθ₁k]
  ring

/-- **Frame independence of `2 c₁^χ + CZ^χ(Φ₁) - CZ^χ(Φ₀)` on a cylinder.** Let `u` be a map of the
cylinder, `u (s, 1) = u (s, 0)`, and let `χ₀`, `χ'₀` and `χ₁`, `χ'₁` be unitary frames of the
tangent bundle along its ends `t ↦ u (0, t)` and `t ↦ u (1, t)`: periodic symplectic frames
carrying `Im ⟪·, ·⟫_ℂ` on the complex inner product space `G` to `σ`, and complex linear for `J`.
Let `Φ₀` and `Φ₁` be continuous families of linear maps along the two ends preserving `σ`. Then
twice the relative first Chern number of `(TM, J)` along `u` relative to the end frames, plus the
Conley–Zehnder index of `Φ₁` read in the frame along the end `s = 1`, minus that of `Φ₀` read in
the frame along the end `s = 0`, is the same for the frames `χ'` as for the frames `χ`. -/
theorem two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq
    (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀)
    (hχ₀' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀')
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁)
    (hχ₁' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁')
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J (u ![0, t]) (χ₀ t v))
    (hχ₀J' : ∀ t v, χ₀' t (Complex.I • v) = J (u ![0, t]) (χ₀' t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J (u ![1, t]) (χ₁ t v))
    (hχ₁J' : ∀ t v, χ₁' t (Complex.I • v) = J (u ![1, t]) (χ₁' t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₀p' : ∀ v, χ₀' 0 v = χ₀' 1 v)
    (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v) (hχ₁p' : ∀ v, χ₁' 0 v = χ₁' 1 v)
    {Φ₀ : ∀ t, TangentSpace I (u ![0, 0]) ≃L[ℝ] TangentSpace I (u ![0, t])}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (u ![0, 0]) ↦
      (⟨u ![0, q.1], Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t v w, σ.eval₂ (u ![0, t]) (Φ₀ t v) (Φ₀ t w) = σ.eval₂ (u ![0, 0]) v w)
    {Φ₁ : ∀ t, TangentSpace I (u ![1, 0]) ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (u ![1, 0]) ↦
      (⟨u ![1, q.1], Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t v w, σ.eval₂ (u ![1, t]) (Φ₁ t v) (Φ₁ t w) = σ.eval₂ (u ![1, 0]) v w) :
    2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀' t) fun v ↦
          (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁' t) fun v ↦
          (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁' hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀' hΦ₀ hΦ₀σ =
      2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) fun v ↦
          (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) fun v ↦
          (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁ hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀ hΦ₀ hΦ₀σ := by
  -- Along each end the two frames differ by a loop `k` of complex automorphisms of the model, and
  -- `θ` lifts its normalized determinant.
  obtain ⟨k₀, hk₀c, hk₀⟩ := J.exists_continuous_complex_frame_change hχ₀.continuous
    hχ₀'.continuous hχ₀J hχ₀J'
  obtain ⟨k₁, hk₁c, hk₁⟩ := J.exists_continuous_complex_frame_change hχ₁.continuous
    hχ₁'.continuous hχ₁J hχ₁J'
  obtain ⟨θ₀, hθ₀⟩ := Circle.exists_lift
    (⟨⟨fun t ↦ (k₀ t).normalizedDet, hk₀c.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  obtain ⟨θ₁, hθ₁⟩ := Circle.exists_lift
    (⟨⟨fun t ↦ (k₁ t).normalizedDet, hk₁c.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  have hθ₀k (t : unitInterval) : Circle.exp (θ₀ t) = (k₀ t).normalizedDet := hθ₀ t
  have hθ₁k (t : unitInterval) : Circle.exp (θ₁ t) = (k₁ t).normalizedDet := hθ₁ t
  -- The relative first Chern number changes by the windings at the two ends.
  have hc := cylinderClutchingNumber_complexFrame_mul_two_pi_eq hu hχ₀.continuous
    hχ₀'.continuous hχ₁.continuous hχ₁'.continuous
    (fun t v ↦ (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm) hχ₀p hχ₀p' hχ₁p hχ₁p'
    hk₀ hk₁ θ₀.continuous θ₁.continuous hθ₀k hθ₁k
  -- Each index changes by twice the winding at its end.
  have hm₀ := frameConleyZehnderIndex_mul_two_pi_eq_of_complex hχ₀ hχ₀'
    (trans_symm_zero_eq_trans_symm_one hχ₀p hχ₀p') hk₀ θ₀.continuous hθ₀k hΦ₀ hΦ₀σ
  have hm₁ := frameConleyZehnderIndex_mul_two_pi_eq_of_complex hχ₁ hχ₁'
    (trans_symm_zero_eq_trans_symm_one hχ₁p hχ₁p') hk₁ θ₁.continuous hθ₁k hΦ₁ hΦ₁σ
  refine mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
  linear_combination 2 * hc + hm₁ - hm₀

/-- **The invariant in a frame of the whole cylinder.** Let `u` be a map of the cylinder and `ψ` a
real frame of the tangent bundle along `u` on the whole square, continuous into the tangent bundle,
complex linear for `J` and periodic on the loops of the cylinder, `ψ (s, 1) = ψ (s, 0)`, whose
restrictions `χ'₀` and `χ'₁` to the two ends are symplectic frames carrying `Im ⟪·, ·⟫_ℂ` to `σ`.
Then for all unitary frames `χ₀`, `χ₁` along the ends, twice the relative first Chern number of
`(TM, J)` relative to them plus the index of `Φ₁` read in `χ₁` minus the index of `Φ₀` read in `χ₀`
is the index of `Φ₁` read in `χ'₁` minus the index of `Φ₀` read in `χ'₀`: relative to the ends of a
frame over the whole cylinder the relative first Chern number vanishes. -/
theorem two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub
    (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀)
    (hχ₀' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀')
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁)
    (hχ₁' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁')
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J (u ![0, t]) (χ₀ t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J (u ![1, t]) (χ₁ t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v)
    {ψ : ∀ y, G ≃L[ℝ] TangentSpace I (u y)}
    (hψ : Continuous fun q : (Fin 2 → unitInterval) × G ↦ (⟨u q.1, ψ q.1 q.2⟩ : TangentBundle I M))
    (hψJ : ∀ y v, ψ y (Complex.I • v) = J (u y) (ψ y v))
    (hψp : ∀ s v, ψ ![s, 1] v = ψ ![s, 0] v)
    (hψ₀ : ∀ t v, ψ ![0, t] v = χ₀' t v) (hψ₁ : ∀ t v, ψ ![1, t] v = χ₁' t v)
    {Φ₀ : ∀ t, TangentSpace I (u ![0, 0]) ≃L[ℝ] TangentSpace I (u ![0, t])}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (u ![0, 0]) ↦
      (⟨u ![0, q.1], Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t v w, σ.eval₂ (u ![0, t]) (Φ₀ t v) (Φ₀ t w) = σ.eval₂ (u ![0, 0]) v w)
    {Φ₁ : ∀ t, TangentSpace I (u ![1, 0]) ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (u ![1, 0]) ↦
      (⟨u ![1, q.1], Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t v w, σ.eval₂ (u ![1, t]) (Φ₁ t v) (Φ₁ t w) = σ.eval₂ (u ![1, 0]) v w) :
    2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) fun v ↦
          (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) fun v ↦
          (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁ hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀ hΦ₀ hΦ₀σ =
      frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁' hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀' hΦ₀ hΦ₀σ := by
  have hψJc (y : Fin 2 → unitInterval) (v : G) :=
    (hψJ y v).trans (J.toContMDiff_apply 0 _ _).symm
  -- The end frames of `ψ` are complex linear and periodic.
  have hχ₀J' (t : unitInterval) (v : G) : χ₀' t (Complex.I • v) = J (u ![0, t]) (χ₀' t v) := by
    rw [← hψ₀, ← hψ₀, hψJ]
  have hχ₁J' (t : unitInterval) (v : G) : χ₁' t (Complex.I • v) = J (u ![1, t]) (χ₁' t v) := by
    rw [← hψ₁, ← hψ₁, hψJ]
  have hend (i : unitInterval) {χ' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![i, t])}
      (h : ∀ t v, ψ ![i, t] v = χ' t v) (v : G) : χ' 0 v = χ' 1 v := by
    rw [← h, ← h, hψp]
  -- Relative to the ends of `ψ`, the relative first Chern number vanishes.
  have hc : cylinderClutchingNumber u
      (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀' t) fun v ↦
        (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
      (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁' t) fun v ↦
        (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm) = 0 := by
    refine cylinderClutchingNumber_eq_zero_of_continuous
      (Φ := fun y ↦ (J.toContMDiff 0).complexFrame (ψ y) (hψJc y))
      ((J.toContMDiff 0).continuous_complexFrame hψ hψJc) (fun s v ↦
        (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
          (TotalSpace.ext (hu s) (heq_of_eq (hψp s v)))) (fun t ↦ ?_) fun t ↦ ?_
    · ext v
      simp only [(J.toContMDiff 0).complexFrame_apply, hψ₀]
    · ext v
      simp only [(J.toContMDiff 0).complexFrame_apply, hψ₁]
  rw [← two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq hu hχ₀ hχ₀' hχ₁ hχ₁'
    hχ₀J hχ₀J' hχ₁J hχ₁J' hχ₀p (hend 0 hψ₀) hχ₁p (hend 1 hψ₁) hΦ₀ hΦ₀σ hΦ₁ hΦ₁σ, hc,
    Int.cast_zero, mul_zero, zero_add]

end TauCeti.SmoothTwoForm

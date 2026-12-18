/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.Cap.RelativeChern
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.RelativeChern

/-!
# The index invariant of capped cylinders and pairs of pants

The Riemann–Roch formula computes the index of a real Cauchy–Riemann operator on a punctured
Riemann surface, such as the linearized Floer operator along a Floer cylinder or pair of pants in a
manifold, from frames of the tangent bundle along the asymptotic orbits: it is `n` times the Euler
characteristic of the surface, plus twice the relative first Chern number `c₁^ρ` of the pulled-back
tangent bundle relative to the frames `ρ`, plus the Conley–Zehnder indices of the inputs read in
`ρ` minus those of the outputs. Each of these terms depends on `ρ`, but their combination does not
(`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq`,
`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq`).
Capped Hamiltonian Floer theory grades its generators instead by the Conley–Zehnder indices of
the capped orbits, read in frames extending over the caps
(`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex`), and indexes its counts by the class of a
cylinder or pair of pants relative to the caps. This file identifies the frame-dependent
combination of the Riemann–Roch formula with the corresponding combination of capped indices and
the first Chern number of the class.

* **Cylinders.** For a smooth based homotopy `w` from `γ₁` to `γ₂` at `x` with smooth based caps
  `u₁`, `u₂`, and continuous families `Φ₁`, `Φ₂` of linear maps along the loops preserving `σ`,

  `2 c₁((w ≫ u₂) -ᵥ u₁) + CZ(Φ₂; γ₂, u₂) - CZ(Φ₁; γ₁, u₁) = 2 c₁^ρ(w) + CZ^ρ(Φ₂) - CZ^ρ(Φ₁)`

  for all periodic unitary frames `ρ` along the two loops
  (`TauCeti.Floer.IsSmoothBasedHomotopy.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq`).
* **Pairs of pants.** For a smooth pair of pants `w` with output `γ₀` and inputs `γ₁`, `γ₂`, a
  smooth based homotopy from `γ₀` to the collared concatenation of `γ₁` and `γ₂`, with smooth
  based caps `u₀`, `u₁`, `u₂`,

  `2 c₁(pantsGlue P D₁ D₂ -ᵥ D₀) + CZ(Φ₁; u₁) + CZ(Φ₂; u₂) - CZ(Φ₀; u₀)`
  `= 2 c₁^ρ(w) + CZ^ρ(Φ₁) + CZ^ρ(Φ₂) - CZ^ρ(Φ₀)`

  for all periodic unitary frames `ρ₀`, `ρ₁`, `ρ₂` along the three loops, the input frames agreeing
  at `x`, with `c₁^ρ(w)` taken relative to `ρ₀` and the frame along the collared concatenation
  that runs through `ρ₁` and `ρ₂` (in the namespace `TauCeti.Floer`,
  `IsSmoothBasedHomotopy.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq`).
  Here `Dᵢ` is the raw cap of `uᵢ` and `P` the class of the pair of pants.

Both are proved by choosing, in the frame-independent combination, the frames which extend over
the caps. Relative to them the relative first Chern number is the first Chern number of the class
(`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber`,
`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber`), and
the indices are the indices of the capped loops
(`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq`). For the pair of pants the inputs are the
two halves `t ↦ t / 2` and `t ↦ (1 + t) / 2` of the input end, along which the collared
concatenation runs through `γ₁` and `γ₂` reparametrized by `t ↦ β (3 t - 1)`, with
`β = Real.smoothTransition`; reparametrizing a family and a frame together does not change the index
(`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_reparam`).

In the sign convention of `TauCeti.SymplecticForm.conleyZehnderIndex` the index of a capped
nondegenerate orbit is its grading `μ` (`TauCeti.Floer.SphericalCapClass.grading`), and the class
`A` of a pair of pants relative to orbit cap classes is the glued cap minus the output cap, since
orbit cap classes glue spheres with the opposite orientation
(`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue`). For linearized flows along nondegenerate
orbits the left-hand side for the pair of pants is therefore `μ₁ + μ₂ - μ₀ + 2 c₁(A)`, which is `n`
more than the expected index of the pair of pants.

## Main results

* `TauCeti.Floer.IsSmoothBasedHomotopy.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq`:
  the index invariant of a capped cylinder in frames along its ends.
* `IsSmoothBasedHomotopy.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq` (in the
  namespace `TauCeti.Floer`): the index invariant of a capped pair of pants in frames along its
  three boundary loops.

## References

* C. Wendl, *Lectures on Symplectic Field Theory*, arXiv:1612.01009 (the Riemann–Roch formula for
  punctured surfaces in terms of asymptotic trivializations, and the relative first Chern number
  `c₁^τ`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the relative first Chern number by clutching) and Section 12.1 (the grading of
  capped periodic orbits).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis, ETH Zürich
  (1995), on the index of the pair of pants in terms of capped orbits.
-/

public section

open Bundle Set Module CategoryTheory
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {σ : SmoothTwoForm I M}

/-! ### Moving frames and families between equal base points -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] in
/-- The two-form `σ` takes the same value on two vectors of the model at equal points. -/
private theorem eval₂_congr {b b' : M} (hb : b = b') (v w : E) :
    σ.eval₂ b v w = σ.eval₂ b' v w := by
  subst hb
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] in
/-- A frame along `f` is a frame along any map with the same values. -/
private theorem isSymplecticFrame_of_eq {Y : Type*} [TopologicalSpace Y] {f f' : Y → M}
    {φ : ∀ y, W ≃L[ℝ] TangentSpace I (f y)} (hf : ∀ y, f' y = f y)
    (hφ : IsSymplecticFrame σ ω₀ f φ) : IsSymplecticFrame σ ω₀ f' φ :=
  ⟨hφ.continuous.congr fun q ↦ TotalSpace.ext (hf q.1).symm HEq.rfl,
    fun y v w ↦ (eval₂_congr (hf y) _ _).trans (hφ.apply_apply y v w)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] in
/-- A continuous family of linear maps along `γ` preserving `σ`, reparametrized by `r` with
`r 0 = 0`, is a continuous family preserving `σ` along any map `f` with `f t = γ (r t)`. -/
private theorem family_reparam {γ : unitInterval → M}
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    {r : unitInterval → unitInterval} (hr : Continuous r) (hr₀ : r 0 = 0) {f : unitInterval → M}
    (hf : ∀ t, f t = γ (r t)) :
    (Continuous fun q : unitInterval × TangentSpace I (f 0) ↦
      (⟨f q.1, Φ (r q.1) q.2⟩ : TangentBundle I M)) ∧
      ∀ t (u v : TangentSpace I (f 0)),
        σ.eval₂ (f t) (Φ (r t) u) (Φ (r t) v) = σ.eval₂ (f 0) u v :=
  ⟨(hΦ.comp ((hr.comp continuous_fst).prodMk continuous_snd)).congr fun q ↦
    TotalSpace.ext (hf q.1).symm HEq.rfl, fun t u v ↦ (eval₂_congr (hf t) _ _).trans
      ((hΦσ (r t) u v).trans (eval₂_congr (by rw [hf 0, hr₀]) _ _))⟩

omit [FiniteDimensional ℝ E] [Fact (finrank ℝ E = 2 * finrank ℂ G)] [FiniteDimensional ℂ G] in
/-- A frame of `T_b' M` complex linear for `J` gives a complex linear frame at an equal point `b`
when the two frames agree. -/
private theorem apply_I_smul_of_eq {b b' : M} (hb : b = b') {e : G ≃L[ℝ] TangentSpace I b}
    {e' : G ≃L[ℝ] TangentSpace I b'} (he : ∀ v, e v = e' v)
    (he' : ∀ v, e' (Complex.I • v) = J b' (e' v)) (v : G) :
    e (Complex.I • v) = J b (e v) := by
  subst hb
  rw [he, he', he]

variable [T2Space M] [SigmaCompactSpace M] {x : M} {γ₀ γ₁ γ₂ : Ω M x} {w u₀ u₁ u₂ : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- A frame over a cap, constant on its edges, takes the same value at the two ends of the
loop. -/
private theorem apply_zero_eq_apply_one_of_eq_on_edges {u : ℝ × ℝ → M}
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v) (v : G) : χ (0, 0) v = χ (0, 1) v :=
  (hχ₀ 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (Or.inr (Or.inl rfl)) v).trans
    (hχ₀ 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (Or.inr (Or.inr rfl)) v).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The ends of the cylinder `c` of a smooth based homotopy from `γ` to `γ'` are `γ` and `γ'`, and
its loops close up. -/
private theorem IsSmoothBasedHomotopy.cylinder_ends {γ γ' : Ω M x}
    (hw : IsSmoothBasedHomotopy I γ γ' w) {c : C(Fin 2 → unitInterval, M)}
    (hc : ∀ y, c y = w (y 0, y 1)) :
    (∀ t, c ![0, t] = γ t) ∧ (∀ t, c ![1, t] = γ' t) ∧ ∀ s, c ![s, 1] = c ![s, 0] := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_⟩
  · rw [hc]
    simpa using hw.apply_zero t
  · rw [hc]
    simpa using hw.apply_one t
  · rw [hc, hc]
    simpa using hw.apply_add_one ((s : ℝ), 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [T2Space M] [SigmaCompactSpace M] in
/-- The restriction of a unitary frame over a smooth based cap of `γ`, complex linear for `J` and
constant on the three edges `s = 1`, `t = 0`, `t = 1` of the unit square, is a periodic unitary
frame, complex linear for `J`, along every map with the values of `γ`. -/
private theorem IsSmoothBasedCap.frame_end {γ : Ω M x} {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I γ u) {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ (imInnerSymplecticForm G) u χ)
    (hχJ : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v) {f : unitInterval → M} (hf : ∀ t, f t = γ t) :
    IsSymplecticFrame σ (imInnerSymplecticForm G) f (fun t ↦ χ (0, t)) ∧
      (∀ (t : unitInterval) v, χ (0, t) (Complex.I • v) = J (f t) (χ (0, t) v)) ∧
      ∀ v, χ (0, 0) v = χ (0, 1) v :=
  ⟨isSymplecticFrame_of_eq (f := γ) hf (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ),
    fun t v ↦ apply_I_smul_of_eq ((hf t).trans (hu.apply_zero t).symm) (fun _ ↦ rfl) (hχJ (0, t)) v,
    apply_zero_eq_apply_one_of_eq_on_edges hχ₀⟩

omit [Fact (finrank ℝ E = 2 * finrank ℂ G)] in
/-- The Conley–Zehnder index of a family along a loop reparametrized by `r`, read in the frame over
a cap of the loop reparametrized by `r`, is the index of the capped loop. -/
private theorem IsSmoothBasedCap.frameConleyZehnderIndex_eq {γ : Ω M x} {u : ℝ × ℝ → M}
    (h : σ.IsNondegenerate) (hu : IsSmoothBasedCap I γ u) {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ (imInnerSymplecticForm G) u χ)
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    {r : unitInterval → unitInterval} (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    {f : unitInterval → M} {ψ : ∀ t, G ≃L[ℝ] TangentSpace I (f t)}
    {Ψ : ∀ t, TangentSpace I (f 0) ≃L[ℝ] TangentSpace I (f t)}
    (hψ : IsSymplecticFrame σ (imInnerSymplecticForm G) f ψ)
    (hΨ : Continuous fun q : unitInterval × TangentSpace I (f 0) ↦
      (⟨f q.1, Ψ q.1 q.2⟩ : TangentBundle I M))
    (hΨσ : ∀ t u v, σ.eval₂ (f t) (Ψ t u) (Ψ t v) = σ.eval₂ (f 0) u v)
    (hψχ : ∀ t v, ψ t v = χ (0, r t) v) (hΨΦ : ∀ t v, Ψ t v = Φ (r t) v) :
    frameConleyZehnderIndex (imInnerSymplecticForm G) hψ hΨ hΨσ =
      hu.conleyZehnderIndex h hΦ hΦσ :=
  (frameConleyZehnderIndex_reparam (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ) hΦ
    hΦσ hr hr₀ hr₁ hψ hΨ hΨσ hψχ hΨΦ).trans (hu.conleyZehnderIndex_eq h hχ hχ₀ hΦ hΦσ).symm

/-- **The index invariant of a capped cylinder.** Let `w` be a smooth based homotopy from a loop
`γ₁` to a loop `γ₂` at `x`, a cylinder whose seam stays at `x`, with smooth based caps `u₁` of
`γ₁` and `u₂` of `γ₂`, in a manifold with a fiberwise nondegenerate two-form `σ` taming an almost
complex structure `J`; let `χ₁`, `χ₂` be unitary frames over the caps, complex linear for `J` and
constant on the three edges `s = 1`, `t = 0`, `t = 1` of the unit square, as in
`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber`. Let `Φ₁`
and `Φ₂` be continuous families of linear maps along `γ₁` and `γ₂` preserving `σ`, such as the
linearized flows along periodic orbits. Then for all periodic unitary frames `ρ₁` along `γ₁` and
`ρ₂` along `γ₂`, complex linear for `J`, twice the first Chern number of the class of the capped
cylinder, plus the Conley–Zehnder index of `Φ₂` along the capped loop `(γ₂, u₂)` minus that of `Φ₁`
along `(γ₁, u₁)`, is twice the relative first Chern number of `(TM, J)` along the cylinder `c` of
`w` relative to `ρ₁` and `ρ₂`, plus the index of `Φ₂` read in `ρ₂` minus that of `Φ₁` read in
`ρ₁`. The right-hand side is the frame-dependent form of the index in the Riemann–Roch formula for
the cylinder; the left-hand side involves no frame along the loops. -/
theorem IsSmoothBasedHomotopy.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq
    (h : σ.IsNondegenerate) (hJ : σ.Tames J) (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)} {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₁ χ₁)
    (hχ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₂ χ₂)
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    {c : C(Fin 2 → unitInterval, M)} (hc : ∀ y, c y = w (y 0, y 1))
    {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![0, t])} {ρ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![1, t])}
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₁ ρ₁)
    (hρ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₂ ρ₂)
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J (c ![0, t]) (ρ₁ t v))
    (hρ₂J : ∀ t v, ρ₂ t (Complex.I • v) = J (c ![1, t]) (ρ₂ t v))
    (hρ₁p : ∀ v, ρ₁ 0 v = ρ₁ 1 v) (hρ₂p : ∀ v, ρ₂ 0 v = ρ₂ 1 v)
    {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ q.1, Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    {Φ₂ : ∀ t, TangentSpace I (γ₂ 0) ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (γ₂ 0) ↦
      (⟨γ₂ q.1, Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v) :
    2 * (h.firstChernHom x ((hw.homotopyClass ≫ hu₂.homotopyClass) -ᵥ hu₁.homotopyClass) : ℝ) +
        hu₂.conleyZehnderIndex h hΦ₂ hΦ₂σ - hu₁.conleyZehnderIndex h hΦ₁ hΦ₁σ =
      2 * (cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) fun v ↦
          (hρ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₂ t) fun v ↦
          (hρ₂J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ := by
  -- The ends of the cylinder `c` are the loops `γ₁` and `γ₂`, along which the frames over the caps
  -- restrict to unitary frames, and the given frames and families are frames and families.
  obtain ⟨hc₀, hc₁, hcp⟩ := hw.cylinder_ends hc
  obtain ⟨hχ₁c, hχ₁J', hχ₁p⟩ := hu₁.frame_end hχ₁ hχ₁J hχ₁₀ hc₀
  obtain ⟨hχ₂c, hχ₂J', hχ₂p⟩ := hu₂.frame_end hχ₂ hχ₂J hχ₂₀ hc₁
  have hρ₁c := isSymplecticFrame_of_eq hc₀ hρ₁
  have hρ₂c := isSymplecticFrame_of_eq hc₁ hρ₂
  obtain ⟨hΦ₁c, hΦ₁cσ⟩ := family_reparam hΦ₁ hΦ₁σ continuous_id rfl (f := fun t ↦ c ![0, t]) hc₀
  obtain ⟨hΦ₂c, hΦ₂cσ⟩ := family_reparam hΦ₂ hΦ₂σ continuous_id rfl (f := fun t ↦ c ![1, t]) hc₁
  -- Change the given frames along the ends to the frames over the caps.
  have key :=
    TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq
      (J := J) hcp hχ₁c hρ₁c hχ₂c hρ₂c hχ₁J' hρ₁J hχ₂J' hρ₂J hχ₁p hρ₁p hχ₂p hρ₂p hΦ₁c hΦ₁cσ
      hΦ₂c hΦ₂cσ
  -- Relative to the frames over the caps, the relative first Chern number is that of the class,
  -- and the indices along the ends of `c` are those of the capped loops and of the given frames.
  rw [hw.firstChernHom_comp_vsub_eq_cylinderClutchingNumber h hJ hu₁ hu₂ hχ₁.continuous
    hχ₂.continuous hχ₁J hχ₂J hχ₁₀ hχ₂₀ hc (ρ₀ := fun t ↦ χ₁ (0, t)) (ρ₁ := fun t ↦ χ₂ (0, t))
    (fun t v ↦ (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₂J' t v).trans (J.toContMDiff_apply 0 _ _).symm) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl]
  rw [frameConleyZehnderIndex_reparam hρ₁ hΦ₁ hΦ₁σ continuous_id rfl rfl hρ₁c hΦ₁c hΦ₁cσ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    frameConleyZehnderIndex_reparam hρ₂ hΦ₂ hΦ₂σ continuous_id rfl rfl hρ₂c hΦ₂c hΦ₂cσ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    hu₁.frameConleyZehnderIndex_eq h hχ₁ hχ₁₀ hΦ₁ hΦ₁σ continuous_id rfl rfl hχ₁c hΦ₁c hΦ₁cσ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    hu₂.frameConleyZehnderIndex_eq h hχ₂ hχ₂₀ hΦ₂ hΦ₂σ continuous_id rfl rfl hχ₂c hΦ₂c hΦ₂cσ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)] at key
  exact key.symm

/-! ### Pairs of pants -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- On `[0, 1/2]` the collared concatenation of two loops runs through the first loop along
`t ↦ β (6 t - 1)`, `β = Real.smoothTransition`. -/
private theorem collaredTrans_eq_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    γ₁.collaredTrans γ₂ t = γ₁ (unitInterval.smoothTransition (6 * t - 1)) := by
  rw [Path.collaredTrans_apply_of_le _ _ ht,
    Path.extend_apply _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
  exact congrArg γ₁ (Subtype.ext (unitInterval.coe_smoothTransition _).symm)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- On `(1/2, 1]` the collared concatenation of two loops runs through the second loop along
`t ↦ β (6 t - 4)`, `β = Real.smoothTransition`. -/
private theorem collaredTrans_eq_of_lt {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    γ₁.collaredTrans γ₂ t = γ₂ (unitInterval.smoothTransition (6 * t - 4)) := by
  rw [Path.collaredTrans_apply_of_lt _ _ ht,
    Path.extend_apply _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
  exact congrArg γ₂ (Subtype.ext (unitInterval.coe_smoothTransition _).symm)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- On the first half `t ↦ t / 2` of the unit interval, a map which runs through `g₁` along the
collared concatenation runs through `g₁` along `t ↦ β (3 t - 1)`. -/
private theorem apply_half_left {X : Type*} {g g₁ : unitInterval → X}
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1)))
    {a : unitInterval → unitInterval} (ha : ∀ t, (a t : ℝ) = t / 2) (t : unitInterval) :
    g (a t) = g₁ (unitInterval.smoothTransition (3 * t - 1)) := by
  rw [hg₁ _ (by rw [ha]; linarith [t.property.2]), ha,
    show 6 * ((t : ℝ) / 2) - 1 = 3 * t - 1 by ring]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- On the second half `t ↦ (1 + t) / 2` of the unit interval, a map which runs through `g₁` and
then `g₂` along the collared concatenation, with `g₁ 1 = g₂ 0`, runs through `g₂` along
`t ↦ β (3 t - 1)`. -/
private theorem apply_half_right {X : Type*} {g g₁ g₂ : unitInterval → X}
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hg₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      g t = g₂ (unitInterval.smoothTransition (6 * t - 4)))
    (h₁₂ : g₁ 1 = g₂ 0) {b : unitInterval → unitInterval} (hb : ∀ t, (b t : ℝ) = (1 + t) / 2)
    (t : unitInterval) : g (b t) = g₂ (unitInterval.smoothTransition (3 * t - 1)) := by
  rcases t.property.1.lt_or_eq with ht | ht
  · rw [hg₂ _ (by rw [hb]; linarith), hb,
      show 6 * ((1 + (t : ℝ)) / 2) - 4 = 3 * t - 1 by ring]
  · rw [hg₁ _ (by rw [hb, ← ht]; norm_num), hb, ← ht,
      unitInterval.smoothTransition_of_one_le (by norm_num), h₁₂,
      unitInterval.smoothTransition_of_nonpos (by norm_num)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [T2Space M] [SigmaCompactSpace M] in
/-- A frame along the collared concatenation of two loops which runs through symplectic frames
along the two loops, meeting where the loops meet, is a symplectic frame. -/
private theorem isSymplecticFrame_of_collared {f : unitInterval → M}
    (hf₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      f t = γ₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hf₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      f t = γ₂ (unitInterval.smoothTransition (6 * t - 4)))
    {ψ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)} {ψ₂ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hψ₁ : IsSymplecticFrame σ ω₀ γ₁ ψ₁) (hψ₂ : IsSymplecticFrame σ ω₀ γ₂ ψ₂)
    (hψ₁₂ : ∀ v, ψ₁ 1 v = ψ₂ 0 v) {ψ : ∀ t, W ≃L[ℝ] TangentSpace I (f t)}
    (hψψ₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
      ψ t v = ψ₁ (unitInterval.smoothTransition (6 * t - 1)) v)
    (hψψ₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
      ψ t v = ψ₂ (unitInterval.smoothTransition (6 * t - 4)) v) :
    IsSymplecticFrame σ ω₀ f ψ := by
  have hs₁ : Continuous fun q : unitInterval × W ↦ 6 * (q.1 : ℝ) - 1 := by fun_prop
  have hs₄ : Continuous fun q : unitInterval × W ↦ 6 * (q.1 : ℝ) - 4 := by fun_prop
  have hF₁ := hψ₁.continuous.comp
    ((unitInterval.continuous_smoothTransition.comp hs₁).prodMk continuous_snd)
  have hF₂ := hψ₂.continuous.comp
    ((unitInterval.continuous_smoothTransition.comp hs₄).prodMk continuous_snd)
  refine ⟨(Continuous.if_le hF₁ hF₂ (continuous_subtypeVal.comp continuous_fst)
    (continuous_const (y := (1 / 2 : ℝ))) fun q hq ↦ ?_).congr fun q ↦ ?_, fun t v w ↦ ?_⟩
  · -- At the junction both frames are at the point where the two loops meet.
    have hq' : (q.1 : ℝ) = 1 / 2 := hq
    have h₁ : unitInterval.smoothTransition (6 * (q.1 : ℝ) - 1) = 1 :=
      unitInterval.smoothTransition_of_one_le (by rw [hq']; norm_num)
    have h₀ : unitInterval.smoothTransition (6 * (q.1 : ℝ) - 4) = 0 :=
      unitInterval.smoothTransition_of_nonpos (by rw [hq']; norm_num)
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · simp only [Function.comp_apply, h₁, h₀, Path.target, Path.source]
    · exact (congrArg (fun s ↦ (ψ₁ s q.2 : E)) h₁).trans
        ((hψ₁₂ q.2).trans (congrArg (fun s ↦ (ψ₂ s q.2 : E)) h₀).symm)
  · split_ifs with hq
    · exact TotalSpace.ext (hf₁ q.1 hq).symm (heq_of_eq (hψψ₁ q.1 hq q.2).symm)
    · exact TotalSpace.ext (hf₂ q.1 (not_le.1 hq)).symm
        (heq_of_eq (hψψ₂ q.1 (not_le.1 hq) q.2).symm)
  · rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · rw [hψψ₁ t ht v, hψψ₁ t ht w, hf₁ t ht]
      exact hψ₁.apply_apply _ v w
    · rw [hψψ₂ t ht v, hψψ₂ t ht w, hf₂ t ht]
      exact hψ₂.apply_apply _ v w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [T2Space M] [SigmaCompactSpace M] in
/-- A frame along the collared concatenation of two loops which runs through frames along the two
loops complex linear for `J` is complex linear for `J`. -/
private theorem apply_I_smul_of_collared {f : unitInterval → M}
    (hf₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      f t = γ₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hf₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      f t = γ₂ (unitInterval.smoothTransition (6 * t - 4)))
    {ψ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₁ t)} {ψ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hψ₁J : ∀ t v, ψ₁ t (Complex.I • v) = J (γ₁ t) (ψ₁ t v))
    (hψ₂J : ∀ t v, ψ₂ t (Complex.I • v) = J (γ₂ t) (ψ₂ t v))
    {ψ : ∀ t, G ≃L[ℝ] TangentSpace I (f t)}
    (hψψ₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
      ψ t v = ψ₁ (unitInterval.smoothTransition (6 * t - 1)) v)
    (hψψ₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
      ψ t v = ψ₂ (unitInterval.smoothTransition (6 * t - 4)) v) (t : unitInterval) (v : G) :
    ψ t (Complex.I • v) = J (f t) (ψ t v) := by
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · exact apply_I_smul_of_eq (hf₁ t ht) (hψψ₁ t ht) (hψ₁J _) v
  · exact apply_I_smul_of_eq (hf₂ t ht) (hψψ₂ t ht) (hψ₂J _) v

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- A map which runs through `g₁` along the collared concatenation starts where `g₁` starts. -/
private theorem apply_zero_of_collared {X : Type*} {g g₁ : unitInterval → X}
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1))) : g 0 = g₁ 0 := by
  rw [hg₁ 0 (by norm_num), unitInterval.smoothTransition_of_nonpos (by norm_num)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- A map which runs through `g₂` along the collared concatenation ends where `g₂` ends. -/
private theorem apply_one_of_collared {X : Type*} {g g₂ : unitInterval → X}
    (hg₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      g t = g₂ (unitInterval.smoothTransition (6 * t - 4))) : g 1 = g₂ 1 := by
  rw [hg₂ 1 (by norm_num), unitInterval.smoothTransition_of_one_le (by norm_num)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- A frame along the input end of a pair of pants which runs through frames `ψ₁` and `ψ₂` along
the two inputs, periodic and agreeing at the base point, is read on the two halves
`t ↦ t / 2` and `t ↦ (1 + t) / 2` of the unit interval as `ψ₁` and `ψ₂` reparametrized by
`t ↦ β (3 t - 1)`, is periodic, and takes the same value where the two inputs meet. -/
private theorem collared_frame {f : unitInterval → M} {ψ : ∀ t, W ≃L[ℝ] TangentSpace I (f t)}
    {ψ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)} {ψ₂ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₂ t)}
    (h₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
      ψ t v = ψ₁ (unitInterval.smoothTransition (6 * t - 1)) v)
    (h₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
      ψ t v = ψ₂ (unitInterval.smoothTransition (6 * t - 4)) v)
    (p₁ : ∀ v, ψ₁ 0 v = ψ₁ 1 v) (p₂ : ∀ v, ψ₂ 0 v = ψ₂ 1 v) (p₁₂ : ∀ v, ψ₁ 0 v = ψ₂ 0 v)
    {a b : unitInterval → unitInterval} (ha : ∀ t, (a t : ℝ) = t / 2)
    (hb : ∀ t, (b t : ℝ) = (1 + t) / 2) :
    (∀ t v, ψ (a t) v = ψ₁ (unitInterval.smoothTransition (3 * t - 1)) v) ∧
      (∀ t v, ψ (b t) v = ψ₂ (unitInterval.smoothTransition (3 * t - 1)) v) ∧
      (∀ v, ψ 0 v = ψ 1 v) ∧ ∀ v, ψ 0 v = ψ (b 0) v := by
  -- Each vector `v` gives maps of the unit interval into `E`, to which the lemmas above apply.
  have hr (t : unitInterval) (v : W) :
      (ψ (b t) v : E) = ψ₂ (unitInterval.smoothTransition (3 * t - 1)) v :=
    apply_half_right (g := fun t ↦ (ψ t v : E)) (g₁ := fun t ↦ (ψ₁ t v : E))
      (g₂ := fun t ↦ (ψ₂ t v : E)) (fun t ht ↦ h₁ t ht v) (fun t ht ↦ h₂ t ht v)
      ((p₁ v).symm.trans (p₁₂ v)) hb t
  have h0 (v : W) : (ψ 0 v : E) = ψ₂ 0 v :=
    (apply_zero_of_collared (g := fun t ↦ (ψ t v : E)) (g₁ := fun t ↦ (ψ₁ t v : E))
      fun t ht ↦ h₁ t ht v).trans (p₁₂ v)
  refine ⟨fun t v ↦ apply_half_left (g := fun t ↦ (ψ t v : E)) (g₁ := fun t ↦ (ψ₁ t v : E))
    (fun t ht ↦ h₁ t ht v) ha t, hr, fun v ↦ (h0 v).trans ((p₂ v).trans ?_), fun v ↦ ?_⟩
  · exact (apply_one_of_collared (g := fun t ↦ (ψ t v : E)) (g₂ := fun t ↦ (ψ₂ t v : E))
      fun t ht ↦ h₂ t ht v).symm
  · refine (h0 v).trans ((congrArg (fun s ↦ (ψ₂ s v : E)) ?_).trans (hr 0 v).symm)
    exact (unitInterval.smoothTransition_of_nonpos (by norm_num)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The halves `t ↦ t / 2` and `t ↦ (1 + t) / 2` of the unit interval, and the reparametrization
`t ↦ β (3 t - 1)`, `β = Real.smoothTransition`, along which the collared concatenation runs through
its two paths on them. -/
private theorem exists_halves : ∃ a b : unitInterval → unitInterval,
    Continuous a ∧ Continuous b ∧ a 0 = 0 ∧ a 1 = b 0 ∧ b 1 = 1 ∧
      (∀ t, (a t : ℝ) = t / 2) ∧ (∀ t, (b t : ℝ) = (1 + t) / 2) ∧
      (Continuous fun t : unitInterval ↦ unitInterval.smoothTransition (3 * t - 1)) ∧
      unitInterval.smoothTransition (3 * ((0 : unitInterval) : ℝ) - 1) = 0 ∧
      unitInterval.smoothTransition (3 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : unitInterval → unitInterval, ∀ t, (a t : ℝ) = t / 2 :=
    ⟨fun t ↦ ⟨t / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩, fun _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : unitInterval → unitInterval, ∀ t, (b t : ℝ) = (1 + t) / 2 :=
    ⟨fun t ↦ ⟨(1 + t) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩,
      fun _ ↦ rfl⟩
  exact ⟨a, b, continuous_induced_rng.2 (by simp only [Function.comp_def, ha]; fun_prop),
    continuous_induced_rng.2 (by simp only [Function.comp_def, hb]; fun_prop),
    Subtype.ext (by simp [ha]), Subtype.ext (by simp [ha, hb]), Subtype.ext (by norm_num [hb]),
    ha, hb, unitInterval.continuous_smoothTransition.comp (by fun_prop),
    unitInterval.smoothTransition_of_nonpos (by norm_num),
    unitInterval.smoothTransition_of_one_le (by norm_num)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- Frames over two caps, constant on their edges with the same value there, agree at the start of
the two loops. -/
private theorem apply_zero_eq_of_eq_on_edges {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v) (v : G) : χ₁ (0, 0) v = χ₂ (0, 0) v :=
  (hχ₁₀ 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (Or.inr (Or.inl rfl)) v).trans
    ((hχ₁₂ v).trans
      (hχ₂₀ 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (Or.inr (Or.inl rfl)) v).symm)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [T2Space M] [SigmaCompactSpace M] in
/-- **The frame over the input caps along the input end.** Along a map `f` running through `γ₁`
and `γ₂` as their collared concatenation does, the loopwise concatenation of frames `χ₁`, `χ₂`
over smooth based caps of the two loops, read along the edge `s = 0`, is a unitary frame, complex
linear for `J`, which runs through the restrictions of `χ₁` and `χ₂` to the two loops. -/
private theorem exists_capFrame (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)} {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₁ χ₁)
    (hχ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₂ χ₂)
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v) {f : unitInterval → M}
    (hf₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      f t = γ₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hf₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      f t = γ₂ (unitInterval.smoothTransition (6 * t - 4))) :
    ∃ ψ : ∀ t, G ≃L[ℝ] TangentSpace I (f t),
      (∀ t v, ψ t v =
        TauCeti.loopwiseTrans (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z) (fun z ↦ χ₂ z) (0, t) v) ∧
      IsSymplecticFrame σ (imInnerSymplecticForm G) f ψ ∧
      (∀ t v, ψ t (Complex.I • v) = J (f t) (ψ t v)) ∧
      (∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
        ψ t v = χ₁ (0, unitInterval.smoothTransition (6 * t - 1)) v) ∧
      ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
        ψ t v = χ₂ (0, unitInterval.smoothTransition (6 * t - 4)) v := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ t, G ≃L[ℝ] TangentSpace I (f t), ∀ t,
      (ψ t : G ≃L[ℝ] E) =
        TauCeti.loopwiseTrans (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z) (fun z ↦ χ₂ z) (0, t) :=
    ⟨_, fun _ ↦ rfl⟩
  have hψ₁ (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) (v : G) :
      ψ t v = χ₁ (0, unitInterval.smoothTransition (6 * t - 1)) v :=
    (DFunLike.congr_fun ((hψ t).trans (loopwiseTrans_of_le (M := G ≃L[ℝ] E) _ _
      (z := (0, (t : ℝ))) t.property.1 ht)) v).trans
        (congrArg (fun s ↦ (χ₁ (0, s) v : E)) (unitInterval.coe_smoothTransition _).symm)
  have hψ₂ (t : unitInterval) (ht : 1 / 2 < (t : ℝ)) (v : G) :
      ψ t v = χ₂ (0, unitInterval.smoothTransition (6 * t - 4)) v := by
    rcases t.property.2.lt_or_eq with ht₁ | ht₁
    · exact (DFunLike.congr_fun ((hψ t).trans (loopwiseTrans_of_lt (M := G ≃L[ℝ] E) _ _
        (z := (0, (t : ℝ))) ht ht₁)) v).trans
          (congrArg (fun s ↦ (χ₂ (0, s) v : E)) (unitInterval.coe_smoothTransition _).symm)
    · -- At the end of the loop the frame is back at the base point.
      obtain rfl : t = 1 := Subtype.ext ht₁
      have e := loopwiseTrans_apply_add_one (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z) (fun z ↦ χ₂ z) 0 0
      rw [zero_add] at e
      have e₀ := loopwiseTrans_of_le (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z) (fun z ↦ χ₂ z)
        (z := ((0 : ℝ), (0 : ℝ))) le_rfl (by norm_num)
      refine (DFunLike.congr_fun ((hψ 1).trans (e.trans e₀)) v).trans ?_
      refine (congrArg (fun s ↦ (χ₁ (0, s) v : E))
        (Real.smoothTransition.zero_of_nonpos (by norm_num))).trans
          ((apply_zero_eq_of_eq_on_edges hχ₁₀ hχ₂₀ hχ₁₂ v).trans
            ((apply_zero_eq_apply_one_of_eq_on_edges hχ₂₀ v).trans
              (congrArg (fun s ↦ (χ₂ (0, s) v : E)) ?_)))
      rw [unitInterval.smoothTransition_of_one_le (by norm_num)]
      simp
  exact ⟨ψ, fun t v ↦ DFunLike.congr_fun (hψ t) v,
    isSymplecticFrame_of_collared hf₁ hf₂
      (hu₁.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₁)
      (hu₂.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₂)
      (fun v ↦ (apply_zero_eq_apply_one_of_eq_on_edges hχ₁₀ v).symm.trans
        (apply_zero_eq_of_eq_on_edges hχ₁₀ hχ₂₀ hχ₁₂ v)) hψ₁ hψ₂,
    apply_I_smul_of_collared hf₁ hf₂
      (fun t v ↦ apply_I_smul_of_eq (hu₁.apply_zero t).symm (fun _ ↦ rfl) (hχ₁J (0, t)) v)
      (fun t v ↦ apply_I_smul_of_eq (hu₂.apply_zero t).symm (fun _ ↦ rfl) (hχ₂J (0, t)) v)
      hψ₁ hψ₂, hψ₁, hψ₂⟩

/-- **The index invariant of a capped pair of pants.** Let `w` be a smooth pair of pants with output
`γ₀` and inputs `γ₁`, `γ₂` at `x`: a smooth based homotopy from `γ₀` to the collared concatenation
of `γ₁` and `γ₂`, whose class as a pair of pants is
`w.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)`. Let `u₀`, `u₁`, `u₂` be smooth based caps of
the three loops, in a manifold with a fiberwise nondegenerate two-form `σ` taming an almost complex
structure `J`, with unitary frames `χ₀`, `χ₁`, `χ₂` over them, complex linear for `J` and constant
on the three edges `s = 1`, `t = 0`, `t = 1` of the unit square, the frames over the input caps
agreeing there, as in
`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber`. Let
`Φ₀`, `Φ₁`, `Φ₂` be continuous families of linear maps along the three loops preserving `σ`.

Let `ρ₀`, `ρ₁`, `ρ₂` be periodic unitary frames along `γ₀`, `γ₁`, `γ₂`, the last two agreeing at
`x`, and `ρ` the frame along the input end of the cylinder `c` of `w` which runs through `ρ₁` and
`ρ₂` as the collared concatenation runs through `γ₁` and `γ₂`, complex linear for `J` like `ρ₀`.
Then twice the first Chern number of the sphere by which the raw cap glued from the input caps
along the pair of pants differs from `u₀`, plus the Conley–Zehnder indices of `Φ₁` and `Φ₂` along
the capped inputs minus that of `Φ₀` along the capped output, is twice the relative first Chern
number of `(TM, J)` along `c` relative to `ρ₀` and `ρ`, plus the indices of `Φ₁` and `Φ₂` read in
`ρ₁` and `ρ₂` minus that of `Φ₀` read in `ρ₀`. The right-hand side is the combination of the
Riemann–Roch formula for the pair of pants that involves the frames along its three boundary
loops. -/
theorem IsSmoothBasedHomotopy.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq
    (h : σ.IsNondegenerate) (hJ : σ.Tames J)
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) (hu₀ : IsSmoothBasedCap I γ₀ u₀)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ₀ : ∀ z, G ≃L[ℝ] TangentSpace I (u₀ z)} {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₀ χ₀)
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₁ χ₁)
    (hχ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₂ χ₂)
    (hχ₀J : ∀ z v, χ₀ z (Complex.I • v) = J (u₀ z) (χ₀ z v))
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₀₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₀ (s, t) v = χ₀ (1, 0) v)
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v)
    {c : C(Fin 2 → unitInterval, M)} (hc : ∀ y, c y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![0, t])} {ρ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![1, t])}
    {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₁ t)} {ρ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hρ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₀ ρ₀)
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₁ ρ₁)
    (hρ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₂ ρ₂)
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J (c ![0, t]) (ρ₀ t v))
    (hρJ : ∀ t v, ρ t (Complex.I • v) = J (c ![1, t]) (ρ t v))
    (hρ₀p : ∀ v, ρ₀ 0 v = ρ₀ 1 v) (hρ₁p : ∀ v, ρ₁ 0 v = ρ₁ 1 v) (hρ₂p : ∀ v, ρ₂ 0 v = ρ₂ 1 v)
    (hρ₁₂ : ∀ v, ρ₁ 0 v = ρ₂ 0 v)
    (hρρ₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
      ρ t v = ρ₁ (unitInterval.smoothTransition (6 * t - 1)) v)
    (hρρ₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
      ρ t v = ρ₂ (unitInterval.smoothTransition (6 * t - 4)) v)
    {Φ₀ : ∀ t, TangentSpace I (γ₀ 0) ≃L[ℝ] TangentSpace I (γ₀ t)}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (γ₀ 0) ↦
      (⟨γ₀ q.1, Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t u v, σ.eval₂ (γ₀ t) (Φ₀ t u) (Φ₀ t v) = σ.eval₂ (γ₀ 0) u v)
    {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ q.1, Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    {Φ₂ : ∀ t, TangentSpace I (γ₂ 0) ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (γ₂ 0) ↦
      (⟨γ₂ q.1, Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v) :
    2 * (h.firstChernHom x (RawCap.pantsGlue
          (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) hu₁.homotopyClass
          hu₂.homotopyClass -ᵥ hu₀.homotopyClass) : ℝ) +
        hu₁.conleyZehnderIndex h hΦ₁ hΦ₁σ + hu₂.conleyZehnderIndex h hΦ₂ hΦ₂σ -
        hu₀.conleyZehnderIndex h hΦ₀ hΦ₀σ =
      2 * (cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) fun v ↦
          (hρ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ t) fun v ↦
          (hρJ t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₀ hΦ₀ hΦ₀σ := by
  -- The output end of `c` is `γ₀`; its input end runs through `γ₁` and then `γ₂`, along its
  -- halves `a` and `b` reparametrized by `t ↦ β (3 t - 1)`.
  obtain ⟨hc₀, hc₁, hcl⟩ := hw.cylinder_ends hc
  have hf₁ (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) := (hc₁ t).trans (collaredTrans_eq_of_le ht)
  have hf₂ (t : unitInterval) (ht : 1 / 2 < (t : ℝ)) := (hc₁ t).trans (collaredTrans_eq_of_lt ht)
  obtain ⟨a, b, hac, hbc, ha₀, hab, hb₁, ha, hb, hrc, hr₀, hr₁⟩ := exists_halves
  -- The frames along the ends: over the caps, and the given ones.
  obtain ⟨χc, hχc, hχcS, hχcJ, hχc₁, hχc₂⟩ :=
    exists_capFrame hu₁ hu₂ hχ₁ hχ₂ hχ₁J hχ₂J hχ₁₀ hχ₂₀ hχ₁₂ hf₁ hf₂
  obtain ⟨hca, hcb, hcp, hcm⟩ := collared_frame (γ₁ := γ₁) (γ₂ := γ₂)
    (ψ₁ := fun t ↦ χ₁ (0, t)) (ψ₂ := fun t ↦ χ₂ (0, t)) hχc₁ hχc₂
    (apply_zero_eq_apply_one_of_eq_on_edges hχ₁₀) (apply_zero_eq_apply_one_of_eq_on_edges hχ₂₀)
    (apply_zero_eq_of_eq_on_edges hχ₁₀ hχ₂₀ hχ₁₂) ha hb
  obtain ⟨hχ₀c, hχ₀J', hχ₀p⟩ := hu₀.frame_end hχ₀ hχ₀J hχ₀₀ hc₀
  have hρS := isSymplecticFrame_of_collared hf₁ hf₂ hρ₁ hρ₂
    (fun v ↦ (hρ₁p v).symm.trans (hρ₁₂ v)) hρρ₁ hρρ₂
  obtain ⟨hρa, hρb, hρp, hρm⟩ := collared_frame hρρ₁ hρρ₂ hρ₁p hρ₂p hρ₁₂ ha hb
  have hρ₀c := isSymplecticFrame_of_eq hc₀ hρ₀
  -- The families along the output end and along the two halves of the input end.
  obtain ⟨hΦ₀c, hΦ₀cσ⟩ := family_reparam hΦ₀ hΦ₀σ continuous_id rfl (f := fun t ↦ c ![0, t]) hc₀
  obtain ⟨hΦ₁c, hΦ₁cσ⟩ := family_reparam hΦ₁ hΦ₁σ hrc hr₀ (f := fun t ↦ c ![1, a t])
    (apply_half_left (g := fun t ↦ c ![1, t]) hf₁ ha)
  obtain ⟨hΦ₂c, hΦ₂cσ⟩ := family_reparam hΦ₂ hΦ₂σ hrc hr₀ (f := fun t ↦ c ![1, b t])
    (apply_half_right (g := fun t ↦ c ![1, t]) hf₁ hf₂ (γ₁.target.trans γ₂.source.symm) hb)
  -- Change the given frames along the ends to the frames over the caps.
  have key :=
    TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq
      (J := J) hcl hac hbc ha₀ hab hb₁ hχ₀c hρ₀c hχcS hρS hχ₀J' hρ₀J hχcJ hρJ hχ₀p hρ₀p hcp hρp
      hcm hρm hΦ₀c hΦ₀cσ hΦ₁c hΦ₁cσ hΦ₂c hΦ₂cσ
  -- Relative to the frames over the caps, the relative first Chern number is that of the class,
  -- and the indices along the ends of `c` are those of the capped loops and of the given frames.
  rw [hw.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber h hJ hu₀ hu₁ hu₂ hχ₀.continuous
    hχ₁.continuous hχ₂.continuous hχ₀J hχ₁J hχ₂J hχ₀₀ hχ₁₀ hχ₂₀ hχ₁₂ hc (ρ₀ := fun t ↦ χ₀ (0, t))
    (ρ₁ := χc) (fun t v ↦ (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχcJ t v).trans (J.toContMDiff_apply 0 _ _).symm) (fun _ _ ↦ rfl) hχc]
  rw [frameConleyZehnderIndex_reparam hρ₀ hΦ₀ hΦ₀σ continuous_id rfl rfl hρ₀c hΦ₀c hΦ₀cσ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    frameConleyZehnderIndex_reparam hρ₁ hΦ₁ hΦ₁σ hrc hr₀ hr₁ (γ' := fun t ↦ c ![1, a t])
      (hρS.comp hac) (Ψ := fun t ↦ Φ₁ (unitInterval.smoothTransition (3 * t - 1))) hΦ₁c hΦ₁cσ
      hρa (fun _ _ ↦ rfl),
    frameConleyZehnderIndex_reparam hρ₂ hΦ₂ hΦ₂σ hrc hr₀ hr₁ (γ' := fun t ↦ c ![1, b t])
      (hρS.comp hbc) (Ψ := fun t ↦ Φ₂ (unitInterval.smoothTransition (3 * t - 1))) hΦ₂c hΦ₂cσ
      hρb (fun _ _ ↦ rfl),
    hu₀.frameConleyZehnderIndex_eq h hχ₀ hχ₀₀ hΦ₀ hΦ₀σ continuous_id rfl rfl hχ₀c hΦ₀c hΦ₀cσ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    hu₁.frameConleyZehnderIndex_eq h hχ₁ hχ₁₀ hΦ₁ hΦ₁σ hrc hr₀ hr₁ (f := fun t ↦ c ![1, a t])
      (hχcS.comp hac) (Ψ := fun t ↦ Φ₁ (unitInterval.smoothTransition (3 * t - 1))) hΦ₁c hΦ₁cσ
      hca (fun _ _ ↦ rfl),
    hu₂.frameConleyZehnderIndex_eq h hχ₂ hχ₂₀ hΦ₂ hΦ₂σ hrc hr₀ hr₁ (f := fun t ↦ c ![1, b t])
      (hχcS.comp hbc) (Ψ := fun t ↦ Φ₂ (unitInterval.smoothTransition (3 * t - 1))) hΦ₂c hΦ₂cσ
      hcb (fun _ _ ↦ rfl)] at key
  exact key.symm

end TauCeti.Floer

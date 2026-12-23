/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading
public import TauCeti.Geometry.Symplectic.Floer.Cap.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.Cap.RelativeChern.Basic
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Collared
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
* **Raw caps and cap classes.** Recapping a raw cap by a sphere `a` lowers its Conley–Zehnder
  index by `2 c₁(a)` (`TauCeti.Floer.RawCap.conleyZehnderIndex_vadd`) and changes the class of the
  capped surface by `a` with the opposite sign, so the left-hand sides do not depend on the caps.
  Both identities therefore hold for all raw caps of loops which have smooth based caps
  (`TauCeti.Floer.RawCap.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq`,
  `TauCeti.Floer.RawCap.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq`), and
  descend to the cap classes `TauCeti.Floer.SphericalCapClass ω c γ` of capped Floer theory, for
  `c` the first Chern number on spherical classes, with the class `glue w q₂ -ᵥ q₁` of a capped
  cylinder or `pantsGlue P q₁ q₂ -ᵥ q₀` of a capped pair of pants in the period group (in the
  namespace `TauCeti.Floer.SphericalCapClass`, `two_mul_chern_glue_add_conleyZehnderIndex_sub_eq`
  and `two_mul_chern_pantsGlue_add_conleyZehnderIndex_add_sub_eq`). For families starting at the
  identity and ending at maps without the eigenvalue `1`, as the linearized flows along
  nondegenerate orbits do, the indices are the gradings `μ` of the cap classes, and the left-hand
  sides are the integers `2 c₁(A) + μ(q₂) - μ(q₁)` for `A = glue w q₂ -ᵥ q₁` and
  `2 c₁(A) + μ(q₁) + μ(q₂) - μ(q₀)` for `A = pantsGlue P q₁ q₂ -ᵥ q₀`
  (`two_mul_chern_glue_add_grading_sub_eq`, `two_mul_chern_pantsGlue_add_grading_add_sub_eq`, in
  the same namespace). These classes `A` are minus the classes
  `cylinderClass (SphericalCapClass.glue w) q₂ q₁ = q₁ -ᵥ glue w q₂` and
  `productClass (SphericalCapClass.pantsGlue P) q₁ q₂ q₀ = q₀ -ᵥ pantsGlue P q₁ q₂` of
  `TauCeti/Geometry/Symplectic/Floer/Cap/RelativeChern/CapClass.lean`.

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
* `TauCeti.Floer.RawCap.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq`,
  `TauCeti.Floer.RawCap.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq`: the
  same identities at arbitrary raw caps.
* `TauCeti.Floer.SphericalCapClass.two_mul_chern_glue_add_conleyZehnderIndex_sub_eq`,
  `TauCeti.Floer.SphericalCapClass.two_mul_chern_pantsGlue_add_conleyZehnderIndex_add_sub_eq`: the
  same identities at cap classes, with the class of the capped surface in the period group.
* `TauCeti.Floer.SphericalCapClass.two_mul_chern_glue_add_grading_sub_eq`,
  `TauCeti.Floer.SphericalCapClass.two_mul_chern_pantsGlue_add_grading_add_sub_eq`: at
  nondegenerate loops, in terms of the gradings of the cap classes.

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
open scoped Manifold Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm
open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] {σ : SmoothTwoForm I M}

variable [T2Space M] [SigmaCompactSpace M] {x : M} {γ₀ γ₁ γ₂ : Ω M x} {w u₀ u₁ u₂ : ℝ × ℝ → M}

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
  ⟨(hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ).congr (f := γ) hf,
    fun t v ↦ J.apply_I_smul_of_eq ((hf t).trans (hu.apply_zero t).symm) (hχJ (0, t)) v,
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
`γ₁` and `u₂` of `γ₂`, in a manifold with a fiberwise nondegenerate two-form `σ` compatible with
an almost complex structure `J`. Let `Φ₁` and `Φ₂` be continuous families of linear maps along
`γ₁` and `γ₂` preserving `σ`, such as the linearized flows along periodic orbits. Then for all
periodic unitary frames `ρ₁` along `γ₁` and `ρ₂` along `γ₂`, complex linear for `J`, twice the
first Chern number of the class of the capped cylinder, plus the Conley–Zehnder index of `Φ₂`
along the capped loop `(γ₂, u₂)` minus that of `Φ₁` along `(γ₁, u₁)`, is twice the relative first
Chern number of `(TM, J)` along the cylinder `c` of `w` relative to `ρ₁` and `ρ₂`, plus the index
of `Φ₂` read in `ρ₂` minus that of `Φ₁` read in `ρ₁`. The right-hand side is the frame-dependent
form of the index in the Riemann–Roch formula for the cylinder; the left-hand side involves no
frame along the loops. -/
theorem IsSmoothBasedHomotopy.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq
    (h : σ.IsNondegenerate) (hJ : σ.Compatible J) (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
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
  -- The ends of the cylinder `c` are the loops `γ₁` and `γ₂`, along which unitary frames over the
  -- caps restrict to unitary frames, and the given frames and families are frames and families.
  obtain ⟨χ₁, hχ₁, hχ₁J, hχ₁₀⟩ := hu₁.exists_unitary_isSymplecticFrame_eq_on_edges (G := G) hJ
  obtain ⟨χ₂, hχ₂, hχ₂J, hχ₂₀⟩ := hu₂.exists_unitary_isSymplecticFrame_eq_on_edges (G := G) hJ
  obtain ⟨hc₀, hc₁, hcp⟩ := hw.cylinder_ends hc
  obtain ⟨hχ₁c, hχ₁J', hχ₁p⟩ := hu₁.frame_end hχ₁ hχ₁J hχ₁₀ hc₀
  obtain ⟨hχ₂c, hχ₂J', hχ₂p⟩ := hu₂.frame_end hχ₂ hχ₂J hχ₂₀ hc₁
  have hρ₁c := hρ₁.congr hc₀
  have hρ₂c := hρ₂.congr hc₁
  have hΦ₁c := continuous_family_reparam hΦ₁ continuous_id (γ' := fun t ↦ c ![0, t]) hc₀
  have hΦ₁cσ := eval₂_family_reparam hΦ₁σ rfl (γ' := fun t ↦ c ![0, t]) hc₀
  have hΦ₂c := continuous_family_reparam hΦ₂ continuous_id (γ' := fun t ↦ c ![1, t]) hc₁
  have hΦ₂cσ := eval₂_family_reparam hΦ₂σ rfl (γ' := fun t ↦ c ![1, t]) hc₁
  -- Change the given frames along the ends to the frames over the caps.
  have key :=
    TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq
      (J := J) hcp hχ₁c hρ₁c hχ₂c hρ₂c hχ₁J' hρ₁J hχ₂J' hρ₂J hχ₁p hρ₁p hχ₂p hρ₂p hΦ₁c hΦ₁cσ
      hΦ₂c hΦ₂cσ
  -- Relative to the frames over the caps, the relative first Chern number is that of the class,
  -- and the indices along the ends of `c` are those of the capped loops and of the given frames.
  rw [hw.firstChernHom_comp_vsub_eq_cylinderClutchingNumber h hJ.tames hu₁ hu₂ hχ₁.continuous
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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The output end of the cylinder `c` of a smooth based homotopy from `γ₀` to the collared
concatenation of `γ₁` and `γ₂` is `γ₀`, and its loops close up. Its input end runs through `γ₁` and
`γ₂` as the collared concatenation does, and through them along `t ↦ β (3 t - 1)` on the halves
`a` and `b` of the unit interval. -/
private theorem IsSmoothBasedHomotopy.pants_ends
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) {c : C(Fin 2 → unitInterval, M)}
    (hc : ∀ y, c y = w (y 0, y 1)) {a b : unitInterval → unitInterval}
    (ha : ∀ t, (a t : ℝ) = t / 2) (hb : ∀ t, (b t : ℝ) = (1 + t) / 2) :
    (∀ t, c ![0, t] = γ₀ t) ∧ (∀ s, c ![s, 1] = c ![s, 0]) ∧
      (∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
        c ![1, t] = γ₁ (unitInterval.smoothTransition (6 * t - 1))) ∧
      (∀ t : unitInterval, 1 / 2 < (t : ℝ) →
        c ![1, t] = γ₂ (unitInterval.smoothTransition (6 * t - 4))) ∧
      (∀ t, c ![1, a t] = γ₁ (unitInterval.smoothTransition (3 * t - 1))) ∧
      ∀ t, c ![1, b t] = γ₂ (unitInterval.smoothTransition (3 * t - 1)) := by
  obtain ⟨hc₀, hc₁, hcl⟩ := hw.cylinder_ends hc
  exact ⟨hc₀, hcl, fun t ht ↦ (hc₁ t).trans (γ₁.collaredTrans_apply_of_le' γ₂ ht),
    fun t ht ↦ (hc₁ t).trans (γ₁.collaredTrans_apply_of_lt' γ₂ ht),
    fun t ↦ (hc₁ (a t)).trans (γ₁.collaredTrans_apply_half_left γ₂ (ha t)),
    fun t ↦ (hc₁ (b t)).trans (γ₁.collaredTrans_apply_half_right γ₂ (hb t))⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- For `σ` compatible with `J`, there are unitary frames over smooth based caps of two loops at
`x`, complex linear for `J` and constant on the three edges `s = 1`, `t = 0`, `t = 1` of the unit
square, with the same value there. -/
private theorem exists_unitary_frames (hJ : σ.Compatible J) (hu₁ : IsSmoothBasedCap I γ₁ u₁)
    (hu₂ : IsSmoothBasedCap I γ₂ u₂) :
    ∃ (χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)) (χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)),
      IsSymplecticFrame σ (imInnerSymplecticForm G) u₁ χ₁ ∧
      IsSymplecticFrame σ (imInnerSymplecticForm G) u₂ χ₂ ∧
      (∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v)) ∧
      (∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v)) ∧
      (∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        χ₁ (s, t) v = χ₁ (1, 0) v) ∧
      (∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        χ₂ (s, t) v = χ₂ (1, 0) v) ∧
      ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v := by
  obtain ⟨χ₁, hχ₁, hχ₁J, hχ₁₀⟩ := hu₁.exists_unitary_isSymplecticFrame_eq_on_edges (G := G) hJ
  obtain ⟨χ₂, hχ₂, hχ₂J, hχ₂₀⟩ := hu₂.exists_unitary_isSymplecticFrame_eq_on_edges (G := G) hJ
  -- Both caps are at `x` at the corner `(1, 0)`, where `χ₂ ∘ L` agrees with `χ₁` for the linear
  -- map `L = χ₂(1, 0)⁻¹ ∘ χ₁(1, 0)` of `G`, which is unitary since `χ₁` and `χ₂` are.
  have hx₁ : u₁ (1, 0) = x := by simpa using hu₁.apply_seam 1
  have hx : u₁ (1, 0) = u₂ (1, 0) := hx₁.trans (by simpa using (hu₂.apply_seam 1).symm)
  obtain ⟨L, hL⟩ : ∃ L : G ≃L[ℝ] G, ∀ v, χ₂ (1, 0) (L v) = χ₁ (1, 0) v :=
    ⟨(χ₁ (1, 0)).trans (χ₂ (1, 0)).symm, fun v ↦ (χ₂ (1, 0)).apply_symm_apply _⟩
  have hLω (v w : G) :
      imInnerSymplecticForm G (L v) (L w) = imInnerSymplecticForm G v w :=
    (hχ₂.apply_apply (1, 0) (L v) (L w)).symm.trans
      ((congrArg₂ (σ.eval₂ (u₂ (1, 0))) (hL v) (hL w)).trans
        ((σ.eval₂_congr_basePoint hx.symm _ _).trans (hχ₁.apply_apply (1, 0) v w)))
  have hLI (v : G) : L (Complex.I • v) = Complex.I • L v := by
    refine (χ₂ (1, 0)).injective ?_
    rw [hL, hχ₂J, hL, hχ₁J]
    exact congrArg (fun y : M ↦ J y (χ₁ (1, 0) v : E)) hx
  refine ⟨χ₁, fun z ↦ L.trans (χ₂ z), hχ₁, hχ₂.trans L hLω, hχ₁J, fun z v ↦ ?_, hχ₁₀,
    fun s t hs ht hst v ↦ hχ₂₀ s t hs ht hst (L v), fun v ↦ (hL v).symm⟩
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, hLI, hχ₂J]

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
    (hu₁.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₁).collared
      (hu₂.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₂)
      (fun v ↦ (apply_zero_eq_apply_one_of_eq_on_edges hχ₁₀ v).symm.trans
        (apply_zero_eq_of_eq_on_edges hχ₁₀ hχ₂₀ hχ₁₂ v)) hf₁ hf₂ hψ₁ hψ₂,
    J.apply_I_smul_of_collared hf₁ hf₂
      (fun t v ↦ J.apply_I_smul_of_eq (hu₁.apply_zero t).symm (hχ₁J (0, t)) v)
      (fun t v ↦ J.apply_I_smul_of_eq (hu₂.apply_zero t).symm (hχ₂J (0, t)) v)
      hψ₁ hψ₂, hψ₁, hψ₂⟩

/-- **The index invariant of a capped pair of pants.** Let `w` be a smooth pair of pants with output
`γ₀` and inputs `γ₁`, `γ₂` at `x`: a smooth based homotopy from `γ₀` to the collared concatenation
of `γ₁` and `γ₂`, whose class as a pair of pants is
`w.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)`. Let `u₀`, `u₁`, `u₂` be smooth based caps of
the three loops, in a manifold with a fiberwise nondegenerate two-form `σ` compatible with an
almost complex structure `J`. Let `Φ₀`, `Φ₁`, `Φ₂` be continuous families of linear maps along
the three loops preserving `σ`.

Let `ρ₀`, `ρ₁`, `ρ₂` be periodic unitary frames along `γ₀`, `γ₁`, `γ₂`, the last two agreeing at
`x`, and `ρ` the frame along the input end of the cylinder `c` of `w` which runs through `ρ₁` and
`ρ₂` as the collared concatenation runs through `γ₁` and `γ₂`. Like `ρ₁` and `ρ₂`, the frame `ρ`
is symplectic (`TauCeti.SmoothTwoForm.IsSymplecticFrame.collared`) and complex linear for `J`
(`TauCeti.SmoothAlmostComplexStructure.apply_I_smul_of_collared`), which is the hypothesis `hρJ`.
Then twice the first Chern number of the sphere by which the raw cap glued from the input caps
along the pair of pants differs from `u₀`, plus the Conley–Zehnder indices of `Φ₁` and `Φ₂` along
the capped inputs minus that of `Φ₀` along the capped output, is twice the relative first Chern
number of `(TM, J)` along `c` relative to `ρ₀` and `ρ`, plus the indices of `Φ₁` and `Φ₂` read in
`ρ₁` and `ρ₂` minus that of `Φ₀` read in `ρ₀`. The right-hand side is the combination of the
Riemann–Roch formula for the pair of pants that involves the frames along its three boundary
loops. -/
theorem IsSmoothBasedHomotopy.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq
    (h : σ.IsNondegenerate) (hJ : σ.Compatible J)
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) (hu₀ : IsSmoothBasedCap I γ₀ u₀)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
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
  obtain ⟨a, b, hac, hbc, ha₀, hab, hb₁, ha, hb, hrc, hr₀, hr₁⟩ := exists_halves
  obtain ⟨hc₀, hcl, hf₁, hf₂, hca₁, hcb₂⟩ := hw.pants_ends hc ha hb
  -- The frames along the ends: over the caps, and the given ones.
  obtain ⟨χ₀, hχ₀, hχ₀J, hχ₀₀⟩ := hu₀.exists_unitary_isSymplecticFrame_eq_on_edges (G := G) hJ
  obtain ⟨χ₁, χ₂, hχ₁, hχ₂, hχ₁J, hχ₂J, hχ₁₀, hχ₂₀, hχ₁₂⟩ :=
    exists_unitary_frames (G := G) hJ hu₁ hu₂
  obtain ⟨χc, hχc, hχcS, hχcJ, hχc₁, hχc₂⟩ :=
    exists_capFrame hu₁ hu₂ hχ₁ hχ₂ hχ₁J hχ₂J hχ₁₀ hχ₂₀ hχ₁₂ hf₁ hf₂
  obtain ⟨hca, hcb, hcp, hcm⟩ := frame_apply_halves_of_collared (γ₁ := γ₁) (γ₂ := γ₂)
    (ψ₁ := fun t ↦ χ₁ (0, t)) (ψ₂ := fun t ↦ χ₂ (0, t)) hχc₁ hχc₂
    (apply_zero_eq_apply_one_of_eq_on_edges hχ₁₀) (apply_zero_eq_apply_one_of_eq_on_edges hχ₂₀)
    (apply_zero_eq_of_eq_on_edges hχ₁₀ hχ₂₀ hχ₁₂) ha hb
  obtain ⟨hχ₀c, hχ₀J', hχ₀p⟩ := hu₀.frame_end hχ₀ hχ₀J hχ₀₀ hc₀
  have hρS := hρ₁.collared hρ₂ (fun v ↦ (hρ₁p v).symm.trans (hρ₁₂ v)) hf₁ hf₂ hρρ₁ hρρ₂
  obtain ⟨hρa, hρb, hρp, hρm⟩ :=
    frame_apply_halves_of_collared hρρ₁ hρρ₂ hρ₁p hρ₂p hρ₁₂ ha hb
  have hρ₀c := hρ₀.congr hc₀
  -- The families along the output end and along the two halves of the input end.
  have hΦ₀c := continuous_family_reparam hΦ₀ continuous_id (γ' := fun t ↦ c ![0, t]) hc₀
  have hΦ₀cσ := eval₂_family_reparam hΦ₀σ rfl (γ' := fun t ↦ c ![0, t]) hc₀
  have hΦ₁c := continuous_family_reparam hΦ₁ hrc (γ' := fun t ↦ c ![1, a t]) hca₁
  have hΦ₁cσ := eval₂_family_reparam hΦ₁σ hr₀ (γ' := fun t ↦ c ![1, a t]) hca₁
  have hΦ₂c := continuous_family_reparam hΦ₂ hrc (γ' := fun t ↦ c ![1, b t]) hcb₂
  have hΦ₂cσ := eval₂_family_reparam hΦ₂σ hr₀ (γ' := fun t ↦ c ![1, b t]) hcb₂
  -- Change the given frames along the ends to the frames over the caps.
  have key :=
    TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq
      (J := J) hcl hac hbc ha₀ hab hb₁ hχ₀c hρ₀c hχcS hρS hχ₀J' hρ₀J hχcJ hρJ hχ₀p hρ₀p hcp hρp
      hcm hρm hΦ₀c hΦ₀cσ hΦ₁c hΦ₁cσ hΦ₂c hΦ₂cσ
  -- Relative to the frames over the caps, the relative first Chern number is that of the class,
  -- and the indices along the ends of `c` are those of the capped loops and of the given frames.
  rw [hw.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber h hJ.tames hu₀ hu₁ hu₂
    hχ₀.continuous hχ₁.continuous hχ₂.continuous hχ₀J hχ₁J hχ₂J hχ₀₀ hχ₁₀ hχ₂₀ hχ₁₂ hc
    (ρ₀ := fun t ↦ χ₀ (0, t)) (ρ₁ := χc)
    (fun t v ↦ (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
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


/-! ### Raw caps

The two identities above hold for the raw caps of smooth based caps. Their left-hand sides do not
change when a raw cap is recapped by a sphere `a`: the Conley–Zehnder index of the cap drops by
`2 c₁(a)` (`TauCeti.Floer.RawCap.conleyZehnderIndex_vadd`), and the sphere by which the glued cap
differs from the output cap changes by `a` with the opposite sign. So they hold for all raw caps
of loops with smooth based caps, read through `TauCeti.Floer.RawCap.conleyZehnderIndex`. -/

/-- **The index invariant of a cylinder at raw caps.** Under the hypotheses of
`TauCeti.Floer.IsSmoothBasedHomotopy.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq`,
for any raw caps `D₁` of `γ₁` and `D₂` of `γ₂`, loops which have smooth based caps, twice the
first Chern number of the sphere by which the raw cap glued from `D₂` along `w` differs from `D₁`,
plus the Conley–Zehnder index of `Φ₂` at `D₂` minus that of `Φ₁` at `D₁`, is twice the relative
first Chern number of `(TM, J)` along the cylinder `c` of `w` relative to `ρ₁` and `ρ₂`, plus the
index of `Φ₂` read in `ρ₂` minus that of `Φ₁` read in `ρ₁`. -/
theorem RawCap.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq
    (h : σ.IsNondegenerate) (hJ : σ.Compatible J) (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hcap₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (hcap₂ : ∃ u, IsSmoothBasedCap I γ₂ u)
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
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v)
    (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    2 * (h.firstChernHom x ((hw.homotopyClass ≫ D₂) -ᵥ D₁) : ℝ) +
        RawCap.conleyZehnderIndex h hcap₂ hΦ₂ hΦ₂σ D₂ -
        RawCap.conleyZehnderIndex h hcap₁ hΦ₁ hΦ₁σ D₁ =
      2 * (cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) fun v ↦
          (hρ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₂ t) fun v ↦
          (hρ₂J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ := by
  obtain ⟨u₁, hu₁⟩ := id hcap₁
  obtain ⟨u₂, hu₂⟩ := id hcap₂
  have : Nonempty (RawCap γ₁) := ⟨D₁⟩
  have : Nonempty (RawCap γ₂) := ⟨D₂⟩
  rw [← hw.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq h hJ hu₁ hu₂ hc hρ₁ hρ₂ hρ₁J
    hρ₂J hρ₁p hρ₂p hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ,
    ← RawCap.conleyZehnderIndex_homotopyClass h hcap₁ hΦ₁ hΦ₁σ hu₁,
    ← RawCap.conleyZehnderIndex_homotopyClass h hcap₂ hΦ₂ hΦ₂σ hu₂,
    ← vsub_vadd D₁ hu₁.homotopyClass, ← vsub_vadd D₂ hu₂.homotopyClass]
  -- Recapping `D₁` by `a₁` and `D₂` by `a₂` changes both sides of the sum by `2 c₁(a₂ - a₁)`.
  generalize D₁ -ᵥ hu₁.homotopyClass = a₁
  generalize D₂ -ᵥ hu₂.homotopyClass = a₂
  rw [RawCap.comp_vadd, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, RawCap.conleyZehnderIndex_vadd,
    RawCap.conleyZehnderIndex_vadd, map_add, map_sub]
  push_cast
  ring

/-- **The index invariant of a pair of pants at raw caps.** Under the hypotheses of
`TauCeti.Floer.IsSmoothBasedHomotopy.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq`,
for any raw caps `D₀`, `D₁`, `D₂` of `γ₀`, `γ₁`, `γ₂`, loops which have smooth based caps, twice
the first Chern number of the sphere by which the raw cap glued from `D₁` and `D₂` along the pair
of pants differs from `D₀`, plus the Conley–Zehnder indices of `Φ₁` at `D₁` and of `Φ₂` at `D₂`
minus that of `Φ₀` at `D₀`, is twice the relative first Chern number of `(TM, J)` along the
cylinder `c` of `w` relative to `ρ₀` and `ρ`, plus the indices of `Φ₁` and `Φ₂` read in `ρ₁` and
`ρ₂` minus that of `Φ₀` read in `ρ₀`. -/
theorem RawCap.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq
    (h : σ.IsNondegenerate) (hJ : σ.Compatible J)
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w)
    (hcap₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hcap₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (hcap₂ : ∃ u, IsSmoothBasedCap I γ₂ u)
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
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v)
    (D₀ : RawCap γ₀) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    2 * (h.firstChernHom x (RawCap.pantsGlue
          (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) D₁ D₂ -ᵥ D₀) : ℝ) +
        RawCap.conleyZehnderIndex h hcap₁ hΦ₁ hΦ₁σ D₁ +
        RawCap.conleyZehnderIndex h hcap₂ hΦ₂ hΦ₂σ D₂ -
        RawCap.conleyZehnderIndex h hcap₀ hΦ₀ hΦ₀σ D₀ =
      2 * (cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) fun v ↦
          (hρ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ t) fun v ↦
          (hρJ t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₀ hΦ₀ hΦ₀σ := by
  obtain ⟨u₀, hu₀⟩ := id hcap₀
  obtain ⟨u₁, hu₁⟩ := id hcap₁
  obtain ⟨u₂, hu₂⟩ := id hcap₂
  have : Nonempty (RawCap γ₀) := ⟨D₀⟩
  have : Nonempty (RawCap γ₁) := ⟨D₁⟩
  have : Nonempty (RawCap γ₂) := ⟨D₂⟩
  rw [← hw.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq h hJ hu₀ hu₁ hu₂ hc
    hρ₀ hρ₁ hρ₂ hρ₀J hρJ hρ₀p hρ₁p hρ₂p hρ₁₂ hρρ₁ hρρ₂ hΦ₀ hΦ₀σ hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ,
    ← RawCap.conleyZehnderIndex_homotopyClass h hcap₀ hΦ₀ hΦ₀σ hu₀,
    ← RawCap.conleyZehnderIndex_homotopyClass h hcap₁ hΦ₁ hΦ₁σ hu₁,
    ← RawCap.conleyZehnderIndex_homotopyClass h hcap₂ hΦ₂ hΦ₂σ hu₂,
    ← vsub_vadd D₀ hu₀.homotopyClass, ← vsub_vadd D₁ hu₁.homotopyClass,
    ← vsub_vadd D₂ hu₂.homotopyClass]
  -- Recapping `Dᵢ` by `aᵢ` changes both sides of the sum by `2 c₁(a₁ + a₂ - a₀)`.
  generalize D₀ -ᵥ hu₀.homotopyClass = a₀
  generalize D₁ -ᵥ hu₁.homotopyClass = a₁
  generalize D₂ -ᵥ hu₂.homotopyClass = a₂
  rw [RawCap.pantsGlue_vadd_left, RawCap.pantsGlue_vadd_right, vadd_vsub_assoc, vadd_vsub_assoc,
    vsub_vadd_eq_vsub_sub, RawCap.conleyZehnderIndex_vadd, RawCap.conleyZehnderIndex_vadd,
    RawCap.conleyZehnderIndex_vadd, map_add, map_add, map_sub]
  push_cast
  ring

end TauCeti.Floer

/-! ### Cap classes

Let `ω` and `c` be homomorphisms on `H₂(M; ℤ)`, `c` the first Chern number of `σ` on the Hurewicz
classes of spheres, defining the period group `Γ` and the cap classes
`TauCeti.Floer.SphericalCapClass ω c γ` of capped Hamiltonian Floer theory. A capped cylinder or
pair of pants then has a class in `Γ` relative to cap classes of its loops: the class by which the
cap class glued along it from the input cap classes differs from the output cap class. It is minus
the class `TauCeti.Floer.productClass (SphericalCapClass.pantsGlue P) q₁ q₂ q₀`, or
`TauCeti.Floer.cylinderClass (SphericalCapClass.glue w) q₂ q₁` for a cylinder, of
`TauCeti.Geometry.Symplectic.Floer.Cap.RelativeChern.CapClass`, the difference taken in the order
of the raw identities above, which needs no torsor structure on the cap classes. Its first Chern
number is the first Chern number of the sphere by which representatives differ, so the
identities for raw caps descend to cap classes, read through
`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`. At nondegenerate loops the index of a cap
class is its grading (`TauCeti.Floer.SphericalCapClass.grading_eq`), which gives the identities in
terms of gradings. -/

namespace TauCeti.Floer.SphericalCapClass

open SmoothTwoForm AlgebraicTopology HomotopyGroup

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] {σ : SmoothTwoForm I M}
  {x : M} {γ₀ γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The index invariant of a cylinder at cap classes.** Let `w` be a smooth based homotopy from
`γ₁` to `γ₂`, loops which have smooth based caps, with cylinder `κ`, in a manifold with a
fiberwise nondegenerate two-form `σ` compatible with an almost complex structure `J`, and let `c`
be the first Chern number of `σ` on spherical classes. Let `Φ₁`, `Φ₂` be continuous families of
linear maps along the loops preserving `σ`, and `ρ₁`, `ρ₂` periodic unitary frames along them,
complex linear for `J`. For cap classes `q₁` of `γ₁` and `q₂` of `γ₂`, twice the first Chern
number of the class `glue w q₂ -ᵥ q₁` of the capped cylinder, plus the Conley–Zehnder index of
`Φ₂` at `q₂` minus that of `Φ₁` at `q₁`, is twice the relative first Chern number of `(TM, J)`
along `κ` relative to `ρ₁` and `ρ₂`, plus the index of `Φ₂` read in `ρ₂` minus that of `Φ₁`
read in `ρ₁`. -/
theorem two_mul_chern_glue_add_conleyZehnderIndex_sub_eq
    (h : σ.IsNondegenerate) (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hJ : σ.Compatible J) (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hcap₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (hcap₂ : ∃ u, IsSmoothBasedCap I γ₂ u)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])}
    {ρ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₁ ρ₁)
    (hρ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₂ ρ₂)
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J (κ ![0, t]) (ρ₁ t v))
    (hρ₂J : ∀ t v, ρ₂ t (Complex.I • v) = J (κ ![1, t]) (ρ₂ t v))
    (hρ₁p : ∀ v, ρ₁ 0 v = ρ₁ 1 v) (hρ₂p : ∀ v, ρ₂ 0 v = ρ₂ 1 v)
    {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ q.1, Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    {Φ₂ : ∀ t, TangentSpace I (γ₂ 0) ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (γ₂ 0) ↦
      (⟨γ₂ q.1, Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    2 * (PeriodGroup.chern _ _ (glue hw.homotopyClass q₂ -ᵥ q₁) : ℝ) +
        conleyZehnderIndex h hc hcap₂ hΦ₂ hΦ₂σ q₂ - conleyZehnderIndex h hc hcap₁ hΦ₁ hΦ₁σ q₁ =
      2 * (cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) fun v ↦
          (hρ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₂ t) fun v ↦
          (hρ₂J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  rw [glue_mk, mk_vsub_mk, SphericalPeriodGroup.chern_ofHomotopyGroup, hc, conleyZehnderIndex_mk,
    conleyZehnderIndex_mk]
  exact RawCap.two_mul_firstChernHom_comp_add_conleyZehnderIndex_sub_eq h hJ hw hcap₁ hcap₂ hκ
    hρ₁ hρ₂ hρ₁J hρ₂J hρ₁p hρ₂p hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ D₁ D₂

/-- **The index invariant of a pair of pants at cap classes.** Let `w` be a smooth pair of pants
with output `γ₀` and inputs `γ₁`, `γ₂`, loops which have smooth based caps: a smooth based
homotopy from `γ₀` to the collared concatenation of `γ₁` and `γ₂`, with cylinder `κ`, in a
manifold with a fiberwise nondegenerate two-form `σ` compatible with an almost complex structure
`J`, and let `c` be the first Chern number of `σ` on spherical classes. Let `Φ₀`, `Φ₁`, `Φ₂` be
continuous families of linear maps along the loops preserving `σ`, and `ρ₀`, `ρ₁`, `ρ₂`, `ρ`
frames as in
`TauCeti.Floer.IsSmoothBasedHomotopy.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq`.
For cap classes `q₀`, `q₁`, `q₂` of the three loops, twice the first Chern number of the class
`pantsGlue P q₁ q₂ -ᵥ q₀` of the capped pair of pants, plus the Conley–Zehnder indices of `Φ₁` at
`q₁` and of `Φ₂` at `q₂` minus that of `Φ₀` at `q₀`, is twice the relative first Chern number of
`(TM, J)` along `κ` relative to `ρ₀` and `ρ`, plus the indices of `Φ₁` and `Φ₂` read in `ρ₁` and
`ρ₂` minus that of `Φ₀` read in `ρ₀`. -/
theorem two_mul_chern_pantsGlue_add_conleyZehnderIndex_add_sub_eq
    (h : σ.IsNondegenerate) (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hJ : σ.Compatible J) (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w)
    (hcap₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hcap₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (hcap₂ : ∃ u, IsSmoothBasedCap I γ₂ u)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])}
    {ρ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₁ t)} {ρ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hρ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₀ ρ₀)
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₁ ρ₁)
    (hρ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₂ ρ₂)
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J (κ ![0, t]) (ρ₀ t v))
    (hρJ : ∀ t v, ρ t (Complex.I • v) = J (κ ![1, t]) (ρ t v))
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
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v)
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    2 * (PeriodGroup.chern _ _
          (pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) q₁ q₂ -ᵥ q₀) : ℝ) +
        conleyZehnderIndex h hc hcap₁ hΦ₁ hΦ₁σ q₁ + conleyZehnderIndex h hc hcap₂ hΦ₂ hΦ₂σ q₂ -
        conleyZehnderIndex h hc hcap₀ hΦ₀ hΦ₀σ q₀ =
      2 * (cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) fun v ↦
          (hρ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ t) fun v ↦
          (hρJ t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₀ hΦ₀ hΦ₀σ := by
  induction q₀ using induction_on with | h D₀ =>
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  rw [pantsGlue_mk, mk_vsub_mk, SphericalPeriodGroup.chern_ofHomotopyGroup, hc,
    conleyZehnderIndex_mk, conleyZehnderIndex_mk, conleyZehnderIndex_mk]
  exact RawCap.two_mul_firstChernHom_pantsGlue_add_conleyZehnderIndex_add_sub_eq h hJ hw hcap₀
    hcap₁ hcap₂ hκ hρ₀ hρ₁ hρ₂ hρ₀J hρJ hρ₀p hρ₁p hρ₂p hρ₁₂ hρρ₁ hρρ₂ hΦ₀ hΦ₀σ hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ
    D₀ D₁ D₂

/-- **The index invariant of a cylinder between nondegenerate loops, in gradings.** Under the
hypotheses of `TauCeti.Floer.SphericalCapClass.two_mul_chern_glue_add_conleyZehnderIndex_sub_eq`,
if `Φ₁` and `Φ₂` start at the identity and end at maps fixing no nonzero vector, as the linearized
flows along nondegenerate periodic orbits do, then `2 c₁(A) + μ(q₂) - μ(q₁)`, for
`A = glue w q₂ -ᵥ q₁` (minus `cylinderClass (SphericalCapClass.glue w) q₂ q₁`) and the gradings
`μ` of the cap classes, is twice the relative first Chern number of `(TM, J)` along `κ` relative to
`ρ₁` and `ρ₂`, plus the index of `Φ₂` read in `ρ₂` minus that of `Φ₁` read in `ρ₁`. -/
theorem two_mul_chern_glue_add_grading_sub_eq
    (h : σ.IsNondegenerate) (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hJ : σ.Compatible J) (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hcap₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (hcap₂ : ∃ u, IsSmoothBasedCap I γ₂ u)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])}
    {ρ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₁ ρ₁)
    (hρ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₂ ρ₂)
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J (κ ![0, t]) (ρ₁ t v))
    (hρ₂J : ∀ t v, ρ₂ t (Complex.I • v) = J (κ ![1, t]) (ρ₂ t v))
    (hρ₁p : ∀ v, ρ₁ 0 v = ρ₁ 1 v) (hρ₂p : ∀ v, ρ₂ 0 v = ρ₂ 1 v)
    {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ q.1, Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    {Φ₂ : ∀ t, TangentSpace I (γ₂ 0) ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (γ₂ 0) ↦
      (⟨γ₂ q.1, Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v)
    (hΦ₁₀ : ∀ v, Φ₁ 0 v = v) (hΦ₁₁ : ∀ v, Φ₁ 1 v = v → v = 0)
    (hΦ₂₀ : ∀ v, Φ₂ 0 v = v) (hΦ₂₁ : ∀ v, Φ₂ 1 v = v → v = 0)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    ((2 * PeriodGroup.chern _ _ (glue hw.homotopyClass q₂ -ᵥ q₁) +
        grading h hc hcap₂ hΦ₂ hΦ₂σ q₂ - grading h hc hcap₁ hΦ₁ hΦ₁σ q₁ : ℤ) : ℝ) =
      2 * (cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) fun v ↦
          (hρ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₂ t) fun v ↦
          (hρ₂J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ := by
  push_cast
  rw [grading_eq h hc hcap₁ hΦ₁ hΦ₁σ hΦ₁₀ hΦ₁₁, grading_eq h hc hcap₂ hΦ₂ hΦ₂σ hΦ₂₀ hΦ₂₁]
  exact two_mul_chern_glue_add_conleyZehnderIndex_sub_eq h hc hJ hw hcap₁ hcap₂ hκ hρ₁ hρ₂ hρ₁J
    hρ₂J hρ₁p hρ₂p hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ q₁ q₂

/-- **The index invariant of a pair of pants with nondegenerate loops, in gradings.** Under the
hypotheses of
`TauCeti.Floer.SphericalCapClass.two_mul_chern_pantsGlue_add_conleyZehnderIndex_add_sub_eq`, if
`Φ₀`, `Φ₁` and `Φ₂` start at the identity and end at maps fixing no nonzero vector, as the
linearized flows along nondegenerate periodic orbits do, then `2 c₁(A) + μ(q₁) + μ(q₂) - μ(q₀)`,
for `A = pantsGlue P q₁ q₂ -ᵥ q₀` (minus `productClass (SphericalCapClass.pantsGlue P) q₁ q₂ q₀`)
and the gradings `μ` of the cap classes, is twice the relative first Chern number of `(TM, J)`
along `κ` relative to `ρ₀` and `ρ`, plus the indices of `Φ₁` and `Φ₂` read in `ρ₁` and `ρ₂` minus
that of `Φ₀` read in `ρ₀`. -/
theorem two_mul_chern_pantsGlue_add_grading_add_sub_eq
    (h : σ.IsNondegenerate) (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hJ : σ.Compatible J) (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w)
    (hcap₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hcap₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (hcap₂ : ∃ u, IsSmoothBasedCap I γ₂ u)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])}
    {ρ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₁ t)} {ρ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hρ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₀ ρ₀)
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₁ ρ₁)
    (hρ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ₂ ρ₂)
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J (κ ![0, t]) (ρ₀ t v))
    (hρJ : ∀ t v, ρ t (Complex.I • v) = J (κ ![1, t]) (ρ t v))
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
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v)
    (hΦ₀₀ : ∀ v, Φ₀ 0 v = v) (hΦ₀₁ : ∀ v, Φ₀ 1 v = v → v = 0)
    (hΦ₁₀ : ∀ v, Φ₁ 0 v = v) (hΦ₁₁ : ∀ v, Φ₁ 1 v = v → v = 0)
    (hΦ₂₀ : ∀ v, Φ₂ 0 v = v) (hΦ₂₁ : ∀ v, Φ₂ 1 v = v → v = 0)
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    ((2 * PeriodGroup.chern _ _
          (pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) q₁ q₂ -ᵥ q₀) +
        grading h hc hcap₁ hΦ₁ hΦ₁σ q₁ + grading h hc hcap₂ hΦ₂ hΦ₂σ q₂ -
        grading h hc hcap₀ hΦ₀ hΦ₀σ q₀ : ℤ) : ℝ) =
      2 * (cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) fun v ↦
          (hρ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ t) fun v ↦
          (hρJ t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₁ hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₂ hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hρ₀ hΦ₀ hΦ₀σ := by
  push_cast
  rw [grading_eq h hc hcap₀ hΦ₀ hΦ₀σ hΦ₀₀ hΦ₀₁, grading_eq h hc hcap₁ hΦ₁ hΦ₁σ hΦ₁₀ hΦ₁₁,
    grading_eq h hc hcap₂ hΦ₂ hΦ₂σ hΦ₂₀ hΦ₂₁]
  exact two_mul_chern_pantsGlue_add_conleyZehnderIndex_add_sub_eq h hc hJ hw hcap₀ hcap₁ hcap₂
    hκ hρ₀ hρ₁ hρ₂ hρ₀J hρJ hρ₀p hρ₁p hρ₂p hρ₁₂ hρρ₁ hρρ₂ hΦ₀ hΦ₀σ hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ q₀ q₁ q₂

end TauCeti.Floer.SphericalCapClass

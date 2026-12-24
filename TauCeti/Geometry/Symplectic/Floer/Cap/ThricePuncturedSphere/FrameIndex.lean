/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.FramedCap
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Frame
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Direction

/-!
# The indices of the ends of a pair of pants in a frame over it

Let `(M, σ)` be a symplectic manifold and `u : S → M` a map of the pair of pants `S = ℂ ∖ {0, 1}`,
whose loops along the input ends `0` and `1` and the output end `∞` converge to loops `γ_0`, `γ_1`
and `γ_∞`. The Conley–Zehnder indices which enter the index of a Cauchy–Riemann operator along `u`
are read in the asymptotic values `ρ_q` of one symplectic frame of `u^* TM` over all of `S`. The
gradings of capped Hamiltonian Floer theory are read in frames which extend over caps of the
`γ_q`. This file compares the two. If `Φ_q` are families of linear symplectic maps along the `γ_q`,
such as the linearized flows along Hamiltonian orbits, then for all cap classes `κ_q` of the `γ_q`

`2 c₁(A) + CZ(κ_0) + CZ(κ_1) - CZ(κ_∞) = CZ^{ρ_0}(Φ_0) + CZ^{ρ_1}(Φ_1) - CZ^{ρ_∞}(Φ_∞)`,

where `A = κ_0 # u # κ_1 - κ_∞` is the class of the sphere made of `u` and the caps: the difference
in the period group between the cap class of `γ_∞` glued from `κ_0` and `κ_1` along `u` and `κ_∞`
(`TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_conleyZehnderIndex_add_sub_eq`), and `c₁` is
the first Chern number of `σ`: a homomorphism `c` on `H₂(M; ℤ)` which agrees with the first Chern
class of `σ` on spherical classes. The glued cap class is
`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`; it depends only on `u`.
When the `Φ_q` start at the identity and their ends fix no nonzero vector, as at nondegenerate
orbits, the indices on the left are the integer gradings `μ` of the cap classes
(`TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_grading_add_sub_eq`).

In particular the right-hand side, a combination of real numbers which depends on the frame term by
term, does not depend on the frame. For raw caps the formula says that the defect
`CZ(κ) - CZ^ρ(Φ)` of a cap against the frame over `S` is additive: at the cap glued along `u` it is
the sum of the defects of the two input caps
(`TauCeti.Floer.IsPairOfPantsFrame.conleyZehnderIndex_transportAlong_pantsGlue_sub`).

The class `A` is the one for which recapping an input by a sphere `B` changes `c₁(A)` by `c₁(B)`,
and recapping lowers the index by `2 c₁(B)`, so the left-hand side does not depend on the caps. The
corresponding formula for based homotopies `γ_0 ≃ γ_1 * γ_2` in place of maps of `S` is
`TauCeti.Floer.SphericalCapClass.two_mul_chern_pantsGlue_add_conleyZehnderIndex_add_sub_eq`.

## Method

A symplectic frame along `u` is a lift of `u` to the space of symplectic frames
`TauCeti.SmoothTwoForm.SymplecticFrameSpace`, and gluing discs along `u` commutes with projecting
them. If the frame over `S` converged at the inputs to loops of frames which extend over the discs,
the disc glued from the lifted discs would be a frame over the glued disc, and all defects would be
zero. In general the two loops of frames at an input differ by a loop `L_q` of linear symplectic
maps, and the defect at that input is twice its Maslov index. Twisting the frame over `S` at `z` by
`L_0` along the inverse of the direction of `z` and by `L_1` along the inverse of the direction of
`1 - z` corrects it at both inputs. At the output `z` and `1 - z` both turn once, so there the twist
adds twice the sum of the two Maslov indices.

## Main definitions and results

* `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`: the cap class of the output loop glued from
  cap classes of the input loops along a map of the pair of pants.
* `TauCeti.Floer.RawCap.exists_path_transportAlong_pantsGlue_eq`: gluing discs along maps of the
  pair of pants commutes with images.
* `TauCeti.Floer.IsPairOfPantsFrame.conleyZehnderIndex_transportAlong_pantsGlue_sub`:
  additivity of the defect for raw caps.
* `TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_conleyZehnderIndex_add_sub_eq`,
  `TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_grading_add_sub_eq`:
  the formula for cap classes, for the indices and for the gradings.

## References

* C. Wendl, *Lectures on Symplectic Field Theory*, arXiv:1612.01009 (the index formula for punctured
  surfaces in terms of asymptotic trivializations and the relative first Chern number).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis, ETH Zürich
  (1995), on the index of the pair of pants in terms of capped orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 12.1 (the grading of capped periodic orbits).
-/

public section

noncomputable section

open Bundle Module Set CategoryTheory Topology Filter AlgebraicTopology
  TauCeti.ThricePuncturedSphere
open scoped Manifold Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

/-! ### Gluing discs commutes with images -/

/-- **Discs glued along images of maps.** Let `u = v ∘ u'` be a map of the pair of pants with
asymptotic loops the images under `v` of those of `u'`, and let the discs `d₀`, `d₁` be the images
of discs `D₀`, `D₁` bounding the input loops of `u'`. Then the cap glued from `d₀` and `d₁` along
`u` is the class of the image `d` of a disc `D` bounding the output loop of `u'`. -/
theorem RawCap.exists_path_transportAlong_pantsGlue_eq {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (v : C(Z, X)) {u : ℝ × ℝ → X} {u' : ℝ × ℝ → Z} (h : ∀ z, u z = v (u' z))
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {y₀ y₁ y : X} {z₀ z₁ z : Z}
    {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y} {Γ₀ : Path z₀ z₀} {Γ₁ : Path z₁ z₁}
    {Γ : Path z z}
    (hγ₀ : ∀ t : 𝕀, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : 𝕀, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : 𝕀, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hΓ₀ : ∀ t : 𝕀, Tendsto (u' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Γ₀ t)))
    (hΓ₁ : ∀ t : 𝕀, Tendsto (u' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Γ₁ t)))
    (hΓ : ∀ t : 𝕀, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (Γ t)))
    (hγΓ : ∀ t, γ t = v (Γ t)) {d₀ : Path γ₀ (Path.refl y₀)} {d₁ : Path γ₁ (Path.refl y₁)}
    {D₀ : Path Γ₀ (Path.refl z₀)} {D₁ : Path Γ₁ (Path.refl z₁)}
    (hd₀ : ∀ r t, d₀ r t = v (D₀ r t)) (hd₁ : ∀ r t, d₁ r t = v (D₁ r t)) :
    ∃ (d : Path γ (Path.refl y)) (D : Path Γ (Path.refl z)), (∀ r t, d r t = v (D r t)) ∧
      transportAlong (pairOfPantsOutputHomotopy hu hγ)
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₀)
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₀)))
          (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₁)
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₁)))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d) := by
  have hγΓ₀ (t : 𝕀) : γ₀ t = v (Γ₀ t) := by simpa using hd₀ 0 t
  have hγΓ₁ (t : 𝕀) : γ₁ t = v (Γ₁ t) := by simpa using hd₁ 0 t
  refine ⟨transportPath (pairOfPantsOutputHomotopy hu hγ) (collaredPantsGluePath
      (transportPath (pairOfPantsInputHomotopy hu (by decide) hγ₀) d₀)
      (transportPath (pairOfPantsInputHomotopy hu (by decide) hγ₁) d₁)),
    transportPath (pairOfPantsOutputHomotopy hu' hΓ) (collaredPantsGluePath
      (transportPath (pairOfPantsInputHomotopy hu' (by decide) hΓ₀) D₀)
      (transportPath (pairOfPantsInputHomotopy hu' (by decide) hΓ₁) D₁)), fun r t ↦ ?_, ?_⟩
  · exact transportPath_apply_of_apply v
      (pairOfPantsOutputHomotopy_apply_of_apply v h hu hu' hγ hΓ hγΓ)
      (collaredPantsGluePath_apply_of_apply v
        (transportPath_apply_of_apply v
          (pairOfPantsInputHomotopy_apply_of_apply v h hu hu' _ hγ₀ hΓ₀ hγΓ₀) hd₀)
        (transportPath_apply_of_apply v
          (pairOfPantsInputHomotopy_apply_of_apply v h hu hu' _ hγ₁ hΓ₁ hγΓ₁) hd₁)) r t
  · rw [transportAlong_fromPath_mk_eq_transportPath, transportAlong_fromPath_mk_eq_transportPath,
      pantsGlue_inv_collaredTransHom_fromPath_mk, transportAlong_fromPath_mk_eq_transportPath]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}

/-! ### Loops of linear symplectic maps on the circle -/

/-- The frame `p` twisted by `L₀(a⁻¹)` and then by `L₁(b⁻¹)`, for two families `L₀`, `L₁` of linear
symplectic maps of the model on the circle. -/
private def circleTwist {L₀ L₁ : C(Circle, W →L[ℝ] W)}
    (hL₀ : ∀ w u v, ω₀ (L₀ w u) (L₀ w v) = ω₀ u v)
    (hL₁ : ∀ w u v, ω₀ (L₁ w u) (L₁ w v) = ω₀ u v) (p : SymplecticFrameSpace σ ω₀) (a b : Circle) :
    SymplecticFrameSpace σ ω₀ :=
  (p.twist (L₀ a⁻¹) (hL₀ _)).twist (L₁ b⁻¹) (hL₁ _)

omit [FiniteDimensional ℝ E] in
/-- **The twisted frame along a pair of pants.** Let `u'` be a family of symplectic frames over the
pair of pants converging along the ends to loops `R_q`, and let `L₀`, `L₁` be loops of linear
symplectic maps of the model starting at the identity. Twisting `u'` at `z` by `L₀` along the
inverse of the direction of `z` and by `L₁` along the inverse of the direction of `1 - z` gives a
family of frames at the same
points which converges at the inputs to `R_0` twisted by `L₀` and `R_1` twisted by `L₁`, and at the
output to `R_∞` twisted by both, `L₁` being started half a turn away. -/
private theorem exists_twisted_lift {u' : ℝ × ℝ → SymplecticFrameSpace σ ω₀}
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {R : Puncture → 𝕀 → SymplecticFrameSpace σ ω₀}
    (hR₀ : ∀ t : 𝕀, Tendsto (u' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .zero t)))
    (hR₁ : ∀ t : 𝕀, Tendsto (u' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .one t)))
    (hR : ∀ t : 𝕀, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .inf t)))
    {L₀ L₁ : C(Circle, W →L[ℝ] W)} (hL₀ : ∀ w u v, ω₀ (L₀ w u) (L₀ w v) = ω₀ u v) (hL₀1 : L₀ 1 = 1)
    (hL₁ : ∀ w u v, ω₀ (L₁ w u) (L₁ w v) = ω₀ u v) (hL₁1 : L₁ 1 = 1) :
    ∃ u'' : ℝ × ℝ → SymplecticFrameSpace σ ω₀, (∀ z, (u'' z).point = (u' z).point) ∧
      ContinuousOn u'' thricePuncturedSphereReal ∧
      (∀ t : 𝕀, Tendsto (u'' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ))
        (𝓝 ((R .zero t).twist (L₀ (unitToCircle t)) (hL₀ _)))) ∧
      (∀ t : 𝕀, Tendsto (u'' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ))
        (𝓝 ((R .one t).twist (L₁ (unitToCircle t)) (hL₁ _)))) ∧
      ∀ t : 𝕀, Tendsto (u'' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ))
        (𝓝 (((R .inf t).twist (L₀.toBasedLoopAt 1 t) (hL₀ _)).twist
          (L₁.toBasedLoopAt (Circle.exp (-Real.pi)) t) (hL₁ _))) := by
  have hT {Y : Type} {l : Filter Y} {f : Y → SymplecticFrameSpace σ ω₀} {p} {a b : Y → Circle}
      {a₀ b₀ : Circle} (hf : Tendsto f l (𝓝 p)) (ha : Tendsto a l (𝓝 a₀))
      (hb : Tendsto b l (𝓝 b₀)) :
      Tendsto (fun x ↦ circleTwist hL₀ hL₁ (f x) (a x) (b x)) l (𝓝 (circleTwist hL₀ hL₁ p a₀ b₀)) :=
    SymplecticFrameSpace.tendsto_twist (SymplecticFrameSpace.tendsto_twist hf _ _
      ((L₀.continuous.tendsto _).comp ha.inv)) _ _ ((L₁.continuous.tendsto _).comp hb.inv)
  have hexp (t : 𝕀) : (Circle.exp (-(2 * Real.pi * t)))⁻¹ = unitToCircle t := by
    rw [Circle.exp_neg, inv_inv, unitToCircle_apply]
  refine ⟨fun z ↦ circleTwist hL₀ hL₁ (u' z)
      (Complex.circleDirection (Complex.equivRealProdCLM.symm z))
      (Complex.circleDirection (1 - Complex.equivRealProdCLM.symm z)), fun z ↦ ?_, fun z hz ↦
    hT (hu' z hz) (continuousOn_circleDirection_equivRealProdCLM_symm z hz)
      (continuousOn_circleDirection_one_sub_equivRealProdCLM_symm z hz), fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · simp only [circleTwist, SymplecticFrameSpace.twist_point]
  · have h := hT (hR₀ t) (tendsto_circleDirection_endChart_zero t)
      (tendsto_circleDirection_one_sub_endChart_zero t)
    rwa [show circleTwist hL₀ hL₁ (R .zero t) (Circle.exp (-(2 * Real.pi * t))) 1 = _ from
      (SymplecticFrameSpace.twist_congr rfl (by rw [inv_one, hL₁1]) _).trans
        ((SymplecticFrameSpace.twist_one _ _).trans
          (SymplecticFrameSpace.twist_congr rfl (by rw [hexp]) _))] at h
  · have h := hT (hR₁ t) (tendsto_circleDirection_endChart_one t)
      (tendsto_circleDirection_one_sub_endChart_one t)
    rwa [show circleTwist hL₀ hL₁ (R .one t) 1 (Circle.exp (-(2 * Real.pi * t))) = _ from
      SymplecticFrameSpace.twist_congr
        ((SymplecticFrameSpace.twist_congr rfl (by rw [inv_one, hL₀1]) _).trans
          (SymplecticFrameSpace.twist_one _ _)) (by rw [hexp]) _] at h
  · have h := hT (hR t) (tendsto_circleDirection_endChart_inf t)
      (tendsto_circleDirection_one_sub_endChart_inf t)
    rwa [show circleTwist hL₀ hL₁ (R .inf t) (Circle.exp (-(2 * Real.pi * t)))
        (Circle.exp Real.pi * Circle.exp (-(2 * Real.pi * t))) =
          ((R .inf t).twist (L₀.toBasedLoopAt 1 t) (hL₀ _)).twist
            (L₁.toBasedLoopAt (Circle.exp (-Real.pi)) t) (hL₁ _) from
      SymplecticFrameSpace.twist_congr (SymplecticFrameSpace.twist_congr rfl
        (by rw [hexp, ContinuousMap.toBasedLoopAt_apply, one_mul]) _)
        (by rw [mul_inv, hexp, ContinuousMap.toBasedLoopAt_apply, Circle.exp_neg]) _] at h

/-- **The index in a frame twisted twice.** Twisting a loop `R` of symplectic frames by two loops of
linear symplectic maps, the second started at any point of the circle, gives a loop of frames `Γ`,
and the index read in `Γ` is the index read in `R` plus twice the Maslov indices of the loops. -/
private theorem exists_path_eq_twist_twist {r : SymplecticFrameSpace σ ω₀} (R : Path r r)
    {L₀ L₁ : C(Circle, W →L[ℝ] W)} (hL₀ : ∀ w u v, ω₀ (L₀ w u) (L₀ w v) = ω₀ u v)
    (hL₁ : ∀ w u v, ω₀ (L₁ w u) (L₁ w v) = ω₀ u v) (s : ℝ) {x : M} {δ : Path x x}
    (hδ : ∀ t, δ t = (R t).point) {Φ : ∀ t, TangentSpace I (δ 0) ≃L[ℝ] TangentSpace I (δ t)}
    (hΦ : Continuous fun p : 𝕀 × TangentSpace I (δ 0) ↦ (⟨δ p.1, Φ p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (δ t) (Φ t u) (Φ t v) = σ.eval₂ (δ 0) u v) :
    ∃ (r' : SymplecticFrameSpace σ ω₀) (Γ : Path r' r') (hΓ : ∀ t, δ t = (Γ t).point),
      (∀ t, Γ t = ((R t).twist (L₀.toBasedLoopAt 1 t) (hL₀ _)).twist
        (L₁.toBasedLoopAt (Circle.exp s) t) (hL₁ _)) ∧
      frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq
          (g := δ) Γ.continuous hΓ) hΦ hΦσ =
        frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq
          (g := δ) R.continuous hδ) hΦ hΦσ +
        2 * ω₀.maslovIndex (L₀.toBasedLoopAt 1) (fun _ ↦ hL₀ _) +
        2 * ω₀.maslovIndex (L₁.toBasedLoopAt 1) (fun _ ↦ hL₁ _) := by
  let R₀ (t : 𝕀) : SymplecticFrameSpace σ ω₀ := (R t).twist (L₀.toBasedLoopAt 1 t) (hL₀ _)
  let R' (t : 𝕀) : SymplecticFrameSpace σ ω₀ :=
    (R₀ t).twist (L₁.toBasedLoopAt (Circle.exp s) t) (hL₁ _)
  have hR₀c : Continuous R₀ := continuous_iff_continuousAt.2 fun t ↦
    SymplecticFrameSpace.tendsto_twist (R.continuous.tendsto t) _ _
      ((L₀.toBasedLoopAt 1).continuous.tendsto t)
  have hR'c : Continuous R' := continuous_iff_continuousAt.2 fun t ↦
    SymplecticFrameSpace.tendsto_twist (hR₀c.tendsto t) _ _
      ((L₁.toBasedLoopAt _).continuous.tendsto t)
  have hR'₁ : R' 1 = R' 0 :=
    SymplecticFrameSpace.twist_congr (SymplecticFrameSpace.twist_congr (by simp) (by simp) _)
      (by simp) _
  have hδ₀ (t : 𝕀) : δ t = (R₀ t).point :=
    (hδ t).trans (SymplecticFrameSpace.twist_point _ _ _).symm
  have hδ' (t : 𝕀) : δ t = (R' t).point :=
    (hδ₀ t).trans (SymplecticFrameSpace.twist_point _ _ _).symm
  refine ⟨R' 0, ⟨⟨R', hR'c⟩, rfl, hR'₁⟩, hδ', fun _ ↦ rfl, ?_⟩
  -- Each twist changes the index by twice its Maslov index.
  have m := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist R.continuous hR₀c hδ hδ₀
    (L₀.toBasedLoopAt 1) (fun _ ↦ hL₀ _) (fun _ ↦ rfl) hΦ hΦσ
  have m' := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist hR₀c hR'c hδ₀ hδ'
    (L₁.toBasedLoopAt _) (fun _ ↦ hL₁ _) (fun _ ↦ rfl) hΦ hΦσ
  rw [ω₀.maslovIndex_toBasedLoopAt L₁ hL₁] at m'
  exact m'.trans (congrArg (· + _) m)

/-! ### The index of a glued cap in a frame over the pair of pants -/

variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

/-- The index formula for raw caps, with the frame given as a lift of the map to the space of
symplectic frames. -/
private theorem RawCap.conleyZehnderIndex_transportAlong_pantsGlue_sub (hσ : σ.IsNondegenerate)
    {u : ℝ × ℝ → M} {u' : ℝ × ℝ → SymplecticFrameSpace σ ω₀} (huu' : ∀ z, u z = (u' z).point)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {y : Puncture → M}
    {γ : ∀ q, Path (y q) (y q)} {r : Puncture → SymplecticFrameSpace σ ω₀}
    (R : ∀ q, Path (r q) (r q)) (hγR : ∀ q t, γ q t = (R q t).point)
    (hγ₀ : ∀ t : 𝕀, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .zero t)))
    (hγ₁ : ∀ t : 𝕀, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .one t)))
    (hγ : ∀ t : 𝕀, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .inf t)))
    (hR₀ : ∀ t : 𝕀, Tendsto (u' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .zero t)))
    (hR₁ : ∀ t : 𝕀, Tendsto (u' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .one t)))
    (hR : ∀ t : 𝕀, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .inf t)))
    (hcap : ∀ q, ∃ w, IsSmoothBasedCap I (γ q) w)
    {Φ : ∀ q t, TangentSpace I (γ q 0) ≃L[ℝ] TangentSpace I (γ q t)}
    (hΦ : ∀ q, Continuous fun p : 𝕀 × TangentSpace I (γ q 0) ↦
      (⟨γ q p.1, Φ q p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ q t u v, σ.eval₂ (γ q t) (Φ q t u) (Φ q t v) = σ.eval₂ (γ q 0) u v)
    (κ₀ : RawCap (γ .zero)) (κ₁ : RawCap (γ .one)) :
    conleyZehnderIndex hσ (hcap .inf) (hΦ .inf) (hΦσ .inf)
        (transportAlong (pairOfPantsOutputHomotopy hu hγ)
          (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
            (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₀) κ₀)
            (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₁) κ₁))) -
        frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq
          (g := γ .inf) (R .inf).continuous (hγR .inf)) (hΦ .inf) (hΦσ .inf) =
      (conleyZehnderIndex hσ (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ -
        frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq
          (g := γ .zero) (R .zero).continuous (hγR .zero)) (hΦ .zero) (hΦσ .zero)) +
      (conleyZehnderIndex hσ (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq
          (g := γ .one) (R .one).continuous (hγR .one)) (hΦ .one) (hΦσ .one)) := by
  have hy (q : Puncture) : y q = (r q).point := by simpa using hγR q 0
  -- Lift discs in the classes of the input caps to loops of frames `Γ₀`, `Γ₁` starting at the
  -- asymptotic frames of the ends, which differ from the asymptotic loops by twists `L₀`, `L₁`.
  obtain ⟨d₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective κ₀
  obtain ⟨d₁, rfl⟩ := Path.Homotopic.Quotient.mk_surjective κ₁
  obtain ⟨Γ₀, D₀, hD₀⟩ := hσ.exists_symplecticFrameSpace_lift_disc d₀ (r .zero) (hy _)
  obtain ⟨Γ₁, D₁, hD₁⟩ := hσ.exists_symplecticFrameSpace_lift_disc d₁ (r .one) (hy _)
  have hγΓ₀ (t : 𝕀) : γ .zero t = (Γ₀ t).point := by simpa using hD₀ 0 t
  have hγΓ₁ (t : 𝕀) : γ .one t = (Γ₁ t).point := by simpa using hD₁ 0 t
  obtain ⟨L₀, hL₀, hL₀1, hRΓ₀⟩ := SymplecticFrameSpace.exists_eq_twist_unitToCircle (R .zero) Γ₀
    fun t ↦ (hγR _ t).symm.trans (hγΓ₀ t)
  obtain ⟨L₁, hL₁, hL₁1, hRΓ₁⟩ := SymplecticFrameSpace.exists_eq_twist_unitToCircle (R .one) Γ₁
    fun t ↦ (hγR _ t).symm.trans (hγΓ₁ t)
  -- Twist the frame along `u` so that it converges to `Γ₀` and `Γ₁` at the inputs. At the output
  -- it converges to the asymptotic frame twisted by both loops.
  obtain ⟨u'', hu''p, hu'', hu''₀, hu''₁, hu''₂⟩ := exists_twisted_lift hu' (R := fun q ↦ R q)
    hR₀ hR₁ hR hL₀ hL₀1 hL₁ hL₁1
  obtain ⟨r', Γ, hγΓ, hΓ, m⟩ := exists_path_eq_twist_twist (R .inf) hL₀ hL₁ (-Real.pi) (hγR .inf)
    (hΦ .inf) (hΦσ .inf)
  simp only [← hRΓ₀, ← hRΓ₁, ← hΓ] at hu''₀ hu''₁ hu''₂
  -- The glued cap is the image of the disc of frames glued along the twisted frame.
  obtain ⟨d, D, hdD, hglue⟩ := RawCap.exists_path_transportAlong_pantsGlue_eq
    ⟨_, SymplecticFrameSpace.continuous_point⟩ (u := u) (u' := u'')
    (fun z ↦ (huu' z).trans (hu''p z).symm) hu hu'' hγ₀ hγ₁ hγ hu''₀ hu''₁ hu''₂ hγΓ hD₀ hD₁
  have h₀ := conleyZehnderIndex_fromPath_mk_eq hσ (hcap .zero) D₀ hD₀ hγΓ₀ (hΦ .zero) (hΦσ .zero)
  have h₁ := conleyZehnderIndex_fromPath_mk_eq hσ (hcap .one) D₁ hD₁ hγΓ₁ (hΦ .one) (hΦσ .one)
  have h := conleyZehnderIndex_fromPath_mk_eq hσ (hcap .inf) D hdD hγΓ (hΦ .inf) (hΦσ .inf)
  have m₀ := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist (R .zero).continuous Γ₀.continuous
    (hγR .zero) hγΓ₀ (L₀.toBasedLoopAt 1) (fun _ ↦ hL₀ _)
    (fun t ↦ by simpa [ContinuousMap.toBasedLoopAt_apply] using hRΓ₀ t) (hΦ .zero) (hΦσ .zero)
  have m₁ := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist (R .one).continuous Γ₁.continuous
    (hγR .one) hγΓ₁ (L₁.toBasedLoopAt 1) (fun _ ↦ hL₁ _)
    (fun t ↦ by simpa [ContinuousMap.toBasedLoopAt_apply] using hRΓ₁ t) (hΦ .one) (hΦσ .one)
  linear_combination (congrArg (conleyZehnderIndex hσ (hcap .inf) (hΦ .inf) (hΦσ .inf)) hglue) +
    h - h₀ - h₁ + m - m₀ - m₁

variable {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}

/-- **The index of a raw cap glued along a pair of pants.** Let `u` be a map of the pair of pants
into a symplectic manifold with asymptotic loops `γ_q`, each with a smooth based cap, let `F` be a
symplectic frame along `u` with asymptotic frames `ρ_q`, and let `Φ_q` be continuous families of
linear symplectic maps along the `γ_q`. For raw caps `κ₀` and `κ₁` of the input loops, the index of
`Φ_∞` at the raw cap glued from them along `u`, minus its index in the frame `ρ_∞`, is the sum over
the two inputs of the index of `Φ_q` at the cap minus its index in the frame `ρ_q`. -/
theorem IsPairOfPantsFrame.conleyZehnderIndex_transportAlong_pantsGlue_sub
    (hσ : σ.IsNondegenerate) {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)} (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ)
    (hcap : ∀ q, ∃ w, IsSmoothBasedCap I (γ q) w)
    {Φ : ∀ q t, TangentSpace I (γ q 0) ≃L[ℝ] TangentSpace I (γ q t)}
    (hΦ : ∀ q, Continuous fun p : 𝕀 × TangentSpace I (γ q 0) ↦
      (⟨γ q p.1, Φ q p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ q t u v, σ.eval₂ (γ q t) (Φ q t u) (Φ q t v) = σ.eval₂ (γ q 0) u v)
    (κ₀ : RawCap (γ .zero)) (κ₁ : RawCap (γ .one)) :
    RawCap.conleyZehnderIndex hσ (hcap .inf) (hΦ .inf) (hΦσ .inf)
        (RawCap.transportAlong (pairOfPantsOutputHomotopy hF.continuousOn_map hF.tendsto_map_output)
          (RawCap.pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
            (RawCap.transportAlong (pairOfPantsInputHomotopy hF.continuousOn_map (by decide)
              (hF.tendsto_map_input (by decide))) κ₀)
            (RawCap.transportAlong (pairOfPantsInputHomotopy hF.continuousOn_map (by decide)
              (hF.tendsto_map_input (by decide))) κ₁))) -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .inf) (hΦ .inf) (hΦσ .inf) =
      (RawCap.conleyZehnderIndex hσ (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .zero) (hΦ .zero) (hΦσ .zero)) +
      (RawCap.conleyZehnderIndex hσ (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .one) (hΦ .one) (hΦσ .one)) := by
  obtain ⟨u', r, R, huu', hu', hR, hRi, hRo⟩ := hF.exists_symplecticFrameSpace_lift hσ
  have hγR (q t) : γ q t = (R q t).point := by rw [hR]
  -- The frames `R q` along `γ q` are the asymptotic frames `ρ q`.
  have hidx (q : Puncture) := frameConleyZehnderIndex_reparam (hF.isSymplecticFrame q) (hΦ q)
    (hΦσ q) continuous_id rfl rfl
    (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ q) (R q).continuous (hγR q))
    (hΦ q) (hΦσ q) (fun t v ↦ SymplecticFrameSpace.frame_apply_congr (hR q t) v) fun _ _ ↦ rfl
  have h := RawCap.conleyZehnderIndex_transportAlong_pantsGlue_sub hσ huu' hF.continuousOn_map hu' R
    hγR (hF.tendsto_map_input (by decide)) (hF.tendsto_map_input (by decide))
    hF.tendsto_map_output (hRi .zero (by decide)) (hRi .one (by decide)) hRo hcap hΦ hΦσ κ₀ κ₁
  rwa [hidx, hidx, hidx] at h

end TauCeti.Floer

namespace TauCeti.Floer.SphericalCapClass

open SmoothTwoForm HomotopyGroup

local notation "𝕀" => unitInterval

section Glue

variable {X : Type} [TopologicalSpace X]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {u : ℝ × ℝ → X} {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- The **cap class glued along a map of the pair of pants**: for a map `u` of the pair of pants,
continuous on it, whose loops along the input ends `0`, `1` converge to `γ₀`, `γ₁` and along the
output end to `γ`, the cap class of `γ` glued from cap classes `κ₀` and `κ₁` of the input loops
along the seamed pair of pants of `u` (`TauCeti.Floer.pairOfPantsHom`), after transporting them
along its seams. It depends only on `u`. -/
def pairOfPantsGlue (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : 𝕀, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : 𝕀, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : 𝕀, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) : SphericalCapClass ω c γ :=
  pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ) (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) κ₀)
    (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) κ₁)

variable (hu : ContinuousOn u thricePuncturedSphereReal)
  (hγ₀ : ∀ t : 𝕀, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
  (hγ₁ : ∀ t : 𝕀, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : 𝕀, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

theorem pairOfPantsGlue_def (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ = pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ)
      (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) κ₀)
      (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) κ₁) :=
  (rfl)

variable [PathConnectedSpace X]

/-- Recapping the first input by a class `B` of the spherical period group recaps the glued cap
class by `B`. -/
@[simp]
theorem pairOfPantsGlue_vadd_left (B : SphericalPeriodGroup ω c) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ (B +ᵥ κ₀) κ₁ = B +ᵥ pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ := by
  rw [pairOfPantsGlue_def, pairOfPantsGlue_def, transport_vadd, pantsGlue_vadd_left]

/-- Recapping the second input by a class `B` of the spherical period group recaps the glued cap
class by `B`. -/
@[simp]
theorem pairOfPantsGlue_vadd_right (B : SphericalPeriodGroup ω c) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ (B +ᵥ κ₁) = B +ᵥ pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ := by
  rw [pairOfPantsGlue_def, pairOfPantsGlue_def, transport_vadd, pantsGlue_vadd_right]

end Glue

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}

variable {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}

/-- **The indices of capped ends in a frame over a pair of pants.** Let `u` be a map of the pair of
pants into a symplectic manifold with asymptotic loops `γ_q`, each with a smooth based cap, let `F`
be a symplectic frame along `u` with asymptotic frames `ρ_q`, and let `Φ_q` be continuous families
of linear symplectic maps along the `γ_q`. For all cap classes `κ₀`, `κ₁` of the input loops and `κ`
of the output loop,

`2 c₁(A) + CZ(κ₀) + CZ(κ₁) - CZ(κ) = CZ^{ρ_0}(Φ_0) + CZ^{ρ_1}(Φ_1) - CZ^{ρ_∞}(Φ_∞)`,

where `A` is the class of the period group by which the cap class glued from `κ₀` and `κ₁` along `u`
(`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ`, and `c₁(A)` is the value on
`A` of a homomorphism `c` on `H₂(M; ℤ)` which is the first Chern number of `σ` on spherical classes
(the hypothesis `hc`). -/
theorem _root_.TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_conleyZehnderIndex_add_sub_eq
    (hσ : σ.IsNondegenerate)
    (hc : ∀ q a, c (hurewiczIntHom M (y q) 1 a) = hσ.firstChernHom (y q) a)
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ)
    (hcap : ∀ q, ∃ w, IsSmoothBasedCap I (γ q) w)
    {Φ : ∀ q t, TangentSpace I (γ q 0) ≃L[ℝ] TangentSpace I (γ q t)}
    (hΦ : ∀ q, Continuous fun p : 𝕀 × TangentSpace I (γ q 0) ↦
      (⟨γ q p.1, Φ q p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ q t u v, σ.eval₂ (γ q t) (Φ q t u) (Φ q t v) = σ.eval₂ (γ q 0) u v)
    (κ₀ : SphericalCapClass ω c (γ .zero)) (κ₁ : SphericalCapClass ω c (γ .one))
    (κ : SphericalCapClass ω c (γ .inf)) :
    2 * (PeriodGroup.chern _ _ (pairOfPantsGlue hF.continuousOn_map
          (hF.tendsto_map_input (by decide)) (hF.tendsto_map_input (by decide))
          hF.tendsto_map_output κ₀ κ₁ -ᵥ κ) : ℝ) +
        conleyZehnderIndex hσ (hc _) (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ +
        conleyZehnderIndex hσ (hc _) (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        conleyZehnderIndex hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf) κ =
      frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .zero) (hΦ .zero) (hΦσ .zero) +
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .one) (hΦ .one) (hΦσ .one) -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .inf) (hΦ .inf) (hΦσ .inf) := by
  have h := conleyZehnderIndex_sub_conleyZehnderIndex hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf)
    (pairOfPantsGlue hF.continuousOn_map (hF.tendsto_map_input (by decide))
      (hF.tendsto_map_input (by decide)) hF.tendsto_map_output κ₀ κ₁) κ
  rw [PeriodGroup.degree_apply] at h
  push_cast at h
  have h' : conleyZehnderIndex hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf)
        (pairOfPantsGlue hF.continuousOn_map (hF.tendsto_map_input (by decide))
          (hF.tendsto_map_input (by decide)) hF.tendsto_map_output κ₀ κ₁) -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .inf) (hΦ .inf) (hΦσ .inf) =
      (conleyZehnderIndex hσ (hc _) (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .zero) (hΦ .zero) (hΦσ .zero)) +
      (conleyZehnderIndex hσ (hc _) (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .one) (hΦ .one) (hΦσ .one)) := by
    rw [pairOfPantsGlue_def, pantsGlue_pairOfPantsHom]
    induction κ₀ using induction_on with | h D₀ =>
    induction κ₁ using induction_on with | h D₁ =>
    rw [transportAlong_mk, transportAlong_mk, pantsGlue_mk, transportAlong_mk,
      conleyZehnderIndex_mk, conleyZehnderIndex_mk, conleyZehnderIndex_mk]
    exact hF.conleyZehnderIndex_transportAlong_pantsGlue_sub hσ hcap hΦ hΦσ D₀ D₁
  linear_combination h - h'

/-- **The gradings of capped ends in a frame over a pair of pants.** In the situation of
`TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_conleyZehnderIndex_add_sub_eq`,
suppose that the families `Φ_q` start at the identity and that no `Φ_q(1)` fixes a nonzero vector,
as for the linearized flows along nondegenerate orbits. Then the integer
`2 c₁(A) + μ(κ₀) + μ(κ₁) - μ(κ)` formed from the gradings of the cap classes is
`CZ^{ρ_0}(Φ_0) + CZ^{ρ_1}(Φ_1) - CZ^{ρ_∞}(Φ_∞)`. -/
theorem _root_.TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_grading_add_sub_eq
    (hσ : σ.IsNondegenerate)
    (hc : ∀ q a, c (hurewiczIntHom M (y q) 1 a) = hσ.firstChernHom (y q) a)
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ)
    (hcap : ∀ q, ∃ w, IsSmoothBasedCap I (γ q) w)
    {Φ : ∀ q t, TangentSpace I (γ q 0) ≃L[ℝ] TangentSpace I (γ q t)}
    (hΦ : ∀ q, Continuous fun p : 𝕀 × TangentSpace I (γ q 0) ↦
      (⟨γ q p.1, Φ q p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ q t u v, σ.eval₂ (γ q t) (Φ q t u) (Φ q t v) = σ.eval₂ (γ q 0) u v)
    (hΦ₀ : ∀ q v, Φ q 0 v = v) (hΦ₁ : ∀ q v, Φ q 1 v = v → v = 0)
    (κ₀ : SphericalCapClass ω c (γ .zero)) (κ₁ : SphericalCapClass ω c (γ .one))
    (κ : SphericalCapClass ω c (γ .inf)) :
    ((2 * PeriodGroup.chern _ _ (pairOfPantsGlue hF.continuousOn_map
          (hF.tendsto_map_input (by decide)) (hF.tendsto_map_input (by decide))
          hF.tendsto_map_output κ₀ κ₁ -ᵥ κ) +
        grading hσ (hc _) (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ +
        grading hσ (hc _) (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        grading hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf) κ : ℤ) : ℝ) =
      frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .zero) (hΦ .zero) (hΦσ .zero) +
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .one) (hΦ .one) (hΦσ .one) -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .inf) (hΦ .inf) (hΦσ .inf) := by
  push_cast
  rw [grading_eq hσ (hc _) (hcap .zero) (hΦ .zero) (hΦσ .zero) (hΦ₀ _) (hΦ₁ _),
    grading_eq hσ (hc _) (hcap .one) (hΦ .one) (hΦσ .one) (hΦ₀ _) (hΦ₁ _),
    grading_eq hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf) (hΦ₀ _) (hΦ₁ _)]
  exact hF.two_mul_chern_add_conleyZehnderIndex_add_sub_eq hσ hc hcap hΦ hΦσ κ₀ κ₁ κ

end TauCeti.Floer.SphericalCapClass

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.FramedCap
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Direction
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.FiberBundle.Separation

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
(`TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_conleyZehnderIndex_add_sub_eq`).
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
`L_0` along the direction of `z` and by `L_1` along the direction of `1 - z` corrects it at both
inputs. At the output `z` and `1 - z` both turn once, so there the twist adds twice the sum of the
two Maslov indices.

## Main definitions and results

* `TauCeti.Floer.IsPairOfPantsFrame`: symplectic frames along a pair of pants with asymptotic
  frames.
* `TauCeti.Floer.IsPairOfPantsFrame.gluedCapClass`: the cap class of the output loop glued from cap
  classes of the input loops along the map.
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

/-- The loop `t ↦ L (θ e^(2πit))` of a family `L` of linear maps on the circle, started at `θ`. -/
private def circlePath (L : C(Circle, W →L[ℝ] W)) (θ : Circle) : Path (L θ) (L θ) where
  toFun t := L (θ * unitToCircle t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

omit [FiniteDimensional ℝ W] in
private theorem circlePath_apply (L : C(Circle, W →L[ℝ] W)) (θ : Circle) (t : 𝕀) :
    circlePath L θ t = L (θ * unitToCircle t) :=
  rfl

/-- The Maslov index of a loop of linear symplectic maps on the circle does not depend on its
starting point. -/
private theorem maslovIndex_circlePath {L : C(Circle, W →L[ℝ] W)}
    (hL : ∀ w u v, ω₀ (L w u) (L w v) = ω₀ u v) (s : ℝ) :
    ω₀.maslovIndex (circlePath L (Circle.exp s)) (fun t ↦ hL _) =
      ω₀.maslovIndex (circlePath L 1) (fun t ↦ hL _) :=
  ω₀.maslovIndex_eq_of_homotopy _ _
    ⟨fun p : 𝕀 × 𝕀 ↦ L (Circle.exp ((1 - p.1) * s) * unitToCircle p.2), by fun_prop⟩
    (fun p ↦ hL _) (fun t ↦ by simp [circlePath_apply]) (fun t ↦ by simp [circlePath_apply])
    (fun s ↦ by simp)

/-- Two loops at one symplectic frame over the same loop in `M` differ by a loop of linear
symplectic maps of the model, here given on the circle, which starts at the identity. -/
private theorem exists_eq_twist_unitToCircle {r : SymplecticFrameSpace σ ω₀} (R Γ : Path r r)
    (hRΓ : ∀ t, (R t).point = (Γ t).point) :
    ∃ (L : C(Circle, W →L[ℝ] W)) (hL : ∀ w u v, ω₀ (L w u) (L w v) = ω₀ u v), L 1 = 1 ∧
      ∀ t, Γ t = (R t).twist (L (unitToCircle t)) (hL _) := by
  let c (p q : SymplecticFrameSpace σ ω₀) : W ≃L[ℝ] W :=
    ContinuousLinearEquiv.trans (M₂ := E) p.frame (ContinuousLinearEquiv.symm (M₂ := E) q.frame)
  let g (t : 𝕀) : M := (R t).point
  have h₁ := SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := g) R.continuous fun _ ↦ rfl
  have h₂ := SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := g) Γ.continuous hRΓ
  have hper : c (Γ 0) (R 0) = c (Γ 1) (R 1) := by simp
  let A := transitionLoop (χ := fun t ↦ (R t).frame) (χ' := fun t ↦ (Γ t).frame) h₁.continuous
    h₂.continuous hper
  have hA (t : 𝕀) (v : W) : A t v = (R t).frame.symm ((Γ t).frame v) :=
    transitionLoop_apply h₁.continuous h₂.continuous hper t v
  refine ⟨A.toCircle, fun w u v ↦ ?_, ?_, fun t ↦ SymplecticFrameSpace.ext fun v ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := unitToCircle_surjective w
    rw [A.toCircle_unitToCircle]
    exact apply_transitionLoop_apply h₁ h₂ hper t u v
  · rw [← unitToCircle_zero, A.toCircle_unitToCircle]
    ext v
    have hr : c (Γ 0) (R 0) = c r r := by simp
    exact (hA 0 v).trans ((congrArg (fun e : W ≃L[ℝ] W ↦ e v) hr).trans
      (r.frame.symm_apply_apply v))
  · rw [SymplecticFrameSpace.mk_twist_frame_apply]
    refine TotalSpace.ext (hRΓ t).symm (heq_of_eq ?_)
    rw [A.toCircle_unitToCircle, hA]
    exact ((R t).frame.apply_symm_apply _).symm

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
direction of `z` and by `L₁` along the direction of `1 - z` gives a family of frames at the same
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
        (𝓝 (((R .inf t).twist (circlePath L₀ 1 t) (hL₀ _)).twist
          (circlePath L₁ (Circle.exp (-Real.pi)) t) (hL₁ _))) := by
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
    hT (hu' z hz) (continuousOn_circleDirection_symm z hz)
      (continuousOn_circleDirection_one_sub_symm z hz), fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp [circleTwist]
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
          ((R .inf t).twist (circlePath L₀ 1 t) (hL₀ _)).twist
            (circlePath L₁ (Circle.exp (-Real.pi)) t) (hL₁ _) from
      SymplecticFrameSpace.twist_congr (SymplecticFrameSpace.twist_congr rfl
        (by rw [hexp, circlePath_apply, one_mul]) _)
        (by rw [mul_inv, hexp, circlePath_apply, Circle.exp_neg]) _] at h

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
      (∀ t, Γ t = ((R t).twist (circlePath L₀ 1 t) (hL₀ _)).twist
        (circlePath L₁ (Circle.exp s) t) (hL₁ _)) ∧
      frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq
          (g := δ) Γ.continuous hΓ) hΦ hΦσ =
        frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq
          (g := δ) R.continuous hδ) hΦ hΦσ +
        2 * ω₀.maslovIndex (circlePath L₀ 1) (fun _ ↦ hL₀ _) +
        2 * ω₀.maslovIndex (circlePath L₁ 1) (fun _ ↦ hL₁ _) := by
  let R₀ (t : 𝕀) : SymplecticFrameSpace σ ω₀ := (R t).twist (circlePath L₀ 1 t) (hL₀ _)
  let R' (t : 𝕀) : SymplecticFrameSpace σ ω₀ :=
    (R₀ t).twist (circlePath L₁ (Circle.exp s) t) (hL₁ _)
  have hR₀c : Continuous R₀ := continuous_iff_continuousAt.2 fun t ↦
    SymplecticFrameSpace.tendsto_twist (R.continuous.tendsto t) _ _
      ((circlePath L₀ 1).continuous.tendsto t)
  have hR'c : Continuous R' := continuous_iff_continuousAt.2 fun t ↦
    SymplecticFrameSpace.tendsto_twist (hR₀c.tendsto t) _ _
      ((circlePath L₁ _).continuous.tendsto t)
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
    (circlePath L₀ 1) (fun _ ↦ hL₀ _) (fun _ ↦ rfl) hΦ hΦσ
  have m' := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist hR₀c hR'c hδ₀ hδ'
    (circlePath L₁ _) (fun _ ↦ hL₁ _) (fun _ ↦ rfl) hΦ hΦσ
  rw [maslovIndex_circlePath hL₁] at m'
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
  obtain ⟨Γ₀, D₀, hD₀⟩ := exists_path_lift hσ d₀ (r .zero) (hy _)
  obtain ⟨Γ₁, D₁, hD₁⟩ := exists_path_lift hσ d₁ (r .one) (hy _)
  have hγΓ₀ (t : 𝕀) : γ .zero t = (Γ₀ t).point := by simpa using hD₀ 0 t
  have hγΓ₁ (t : 𝕀) : γ .one t = (Γ₁ t).point := by simpa using hD₁ 0 t
  obtain ⟨L₀, hL₀, hL₀1, hRΓ₀⟩ := exists_eq_twist_unitToCircle (R .zero) Γ₀ fun t ↦
    (hγR _ t).symm.trans (hγΓ₀ t)
  obtain ⟨L₁, hL₁, hL₁1, hRΓ₁⟩ := exists_eq_twist_unitToCircle (R .one) Γ₁ fun t ↦
    (hγR _ t).symm.trans (hγΓ₁ t)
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
    (hγR .zero) hγΓ₀ (circlePath L₀ 1) (fun _ ↦ hL₀ _)
    (fun t ↦ by simpa [circlePath_apply] using hRΓ₀ t) (hΦ .zero) (hΦσ .zero)
  have m₁ := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist (R .one).continuous Γ₁.continuous
    (hγR .one) hγΓ₁ (circlePath L₁ 1) (fun _ ↦ hL₁ _)
    (fun t ↦ by simpa [circlePath_apply] using hRΓ₁ t) (hΦ .one) (hΦσ .one)
  linear_combination (congrArg (conleyZehnderIndex hσ (hcap .inf) (hΦ .inf) (hΦσ .inf)) hglue) +
    h - h₀ - h₁ + m - m₀ - m₁

variable {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}

variable (σ ω₀ u γ) in
/-- A **symplectic frame along a pair of pants with asymptotic frames.** For a map `u` of the pair
of pants `S` into `M` with asymptotic loops `γ_q`, this is a family `F z : W ≃ T_(u z) M` of linear
isomorphisms carrying `ω₀` to `σ` at the points `z` of `S`, continuous on `S`, whose values at every
vector converge along each end `q` to those of a symplectic frame `ρ_q` along `γ_q`, jointly with
the angular coordinate. -/
structure IsPairOfPantsFrame (F : ∀ z, W ≃L[ℝ] TangentSpace I (u z))
    (ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)) : Prop where
  /-- The frame is continuous on the pair of pants into the tangent bundle. -/
  continuousOn : ContinuousOn (fun p : (ℝ × ℝ) × W ↦ (⟨u p.1, F p.1 p.2⟩ : TangentBundle I M))
    (thricePuncturedSphereReal ×ˢ univ)
  /-- The frame carries `ω₀` to `σ`. -/
  apply_apply : ∀ z ∈ thricePuncturedSphereReal, ∀ v w, σ.eval₂ (u z) (F z v) (F z w) = ω₀ v w
  /-- The asymptotic frames are symplectic frames along the asymptotic loops. -/
  isSymplecticFrame : ∀ q, IsSymplecticFrame σ ω₀ (γ q) (ρ q)
  /-- Along the input ends the frame converges to the asymptotic frames as `s → +∞`. -/
  tendsto_input : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v,
    Tendsto (fun z ↦ (⟨u (endChart q z), F (endChart q z) v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ q t, ρ q t v⟩)
  /-- Along the output end the frame converges to the asymptotic frame as `s → -∞`. -/
  tendsto_output : ∀ (t : 𝕀) v,
    Tendsto (fun z ↦ (⟨u (endChart .inf z), F (endChart .inf z) v⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ .inf t, ρ .inf t v⟩)

namespace IsPairOfPantsFrame

variable {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The limits of a map along an end at the angles `0` and `1` agree. -/
private theorem apply_zero_eq_apply_one_aux {q : Puncture} {l : Filter ℝ} [l.NeBot] {v : W}
    (h : ∀ t : 𝕀, Tendsto (fun z ↦ (⟨u (endChart q z), F (endChart q z) v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ q t, ρ q t v⟩)) :
    (⟨γ q 0, ρ q 0 v⟩ : TangentBundle I M) = ⟨γ q 1, ρ q 1 v⟩ := by
  have hT : T2Space (TangentBundle I M) :=
    inferInstanceAs (T2Space (TotalSpace E (TangentSpace I : M → Type _)))
  have hmk (t : ℝ) : Tendsto (fun s : ℝ ↦ (s, t)) l (l ×ˢ 𝓝 t) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h₁ := (h 1).comp (hmk _)
  refine tendsto_nhds_unique ((h 0).comp (hmk _)) (h₁.congr fun s ↦ ?_)
  have hs : endChart q (s, ((1 : 𝕀) : ℝ)) = endChart q (s, ((0 : 𝕀) : ℝ)) := by
    simpa using endChart_add_one q s 0
  exact congrArg (fun z ↦ (⟨u z, F z v⟩ : TangentBundle I M)) hs

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The asymptotic frames of a frame along a pair of pants are periodic. -/
theorem apply_zero_eq_apply_one (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (q : Puncture) (v : W) :
    (⟨γ q 0, ρ q 0 v⟩ : TangentBundle I M) = ⟨γ q 1, ρ q 1 v⟩ := by
  rcases eq_or_ne q .inf with rfl | hq
  · exact apply_zero_eq_apply_one_aux (l := atBot) fun t ↦ hF.tendsto_output t v
  · exact apply_zero_eq_apply_one_aux (l := atTop) fun t ↦ hF.tendsto_input q hq t v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] in
/-- A map of the pair of pants which carries a frame with asymptotic frames is continuous. -/
theorem continuousOn_map (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) :
    ContinuousOn u thricePuncturedSphereReal :=
  (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp_continuousOn
    (hF.continuousOn.comp (Continuous.prodMk_left (0 : W)).continuousOn
      fun _ hz ↦ mk_mem_prod hz (mem_univ _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] in
/-- Along an input end, a map with a frame with asymptotic frames converges to the asymptotic
loop. -/
theorem tendsto_map_input (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) {q : Puncture} (hq : q ≠ .inf)
    (t : 𝕀) : Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ q t)) :=
  ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
    (hF.tendsto_input q hq t 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] in
/-- Along the output end, a map with a frame with asymptotic frames converges to the asymptotic
loop. -/
theorem tendsto_map_output (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (t : 𝕀) :
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .inf t)) :=
  ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
    (hF.tendsto_output t 0)

end IsPairOfPantsFrame

omit [I.Boundaryless] in
/-- A frame along a pair of pants with asymptotic frames, as a lift of the map to the space of
symplectic frames whose loops along the ends converge to loops of frames. -/
private theorem IsPairOfPantsFrame.exists_lift (hσ : σ.IsNondegenerate)
    {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) :
    ∃ (u' : ℝ × ℝ → SymplecticFrameSpace σ ω₀) (r : Puncture → SymplecticFrameSpace σ ω₀)
      (R : ∀ q, Path (r q) (r q)), (∀ z, u z = (u' z).point) ∧
      ContinuousOn u' thricePuncturedSphereReal ∧
      (∀ q t, R q t = ⟨γ q t, ρ q t, (hF.isSymplecticFrame q).apply_apply t⟩) ∧
      (∀ q, q ≠ .inf → ∀ t : 𝕀,
        Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (R q t))) ∧
      ∀ t : 𝕀, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .inf t)) := by
  classical
  -- Off the pair of pants take any symplectic frame at `u z`.
  have hW : finrank ℝ W = finrank ℝ E := (ρ .inf 0).toLinearEquiv.finrank_eq
  have hx (x : M) : ∃ p : SymplecticFrameSpace σ ω₀, x = p.point := by
    obtain ⟨φ, hφ⟩ := hσ.exists_isSymplecticFrame (ω₀ := ω₀) hW
      (continuous_const (X := Unit) (y := x))
    exact ⟨⟨x, φ (), hφ.apply_apply ()⟩, rfl⟩
  choose p hp using hx
  let u' (z : ℝ × ℝ) : SymplecticFrameSpace σ ω₀ :=
    if h : z ∈ thricePuncturedSphereReal then ⟨u z, F z, hF.apply_apply z h⟩ else p (u z)
  have hu'S {z : ℝ × ℝ} (h : z ∈ thricePuncturedSphereReal) :
      u' z = ⟨u z, F z, hF.apply_apply z h⟩ := dite_eq_left h
  have hu' {z : ℝ × ℝ} (h : z ∈ thricePuncturedSphereReal) (v : W) :
      (⟨u z, F z v⟩ : TangentBundle I M) = ⟨(u' z).point, (u' z).frame v⟩ := by
    rw [hu'S h]
  let R (q : Puncture) : Path (⟨γ q 0, ρ q 0, (hF.isSymplecticFrame q).apply_apply 0⟩ :
      SymplecticFrameSpace σ ω₀) ⟨γ q 0, ρ q 0, (hF.isSymplecticFrame q).apply_apply 0⟩ :=
    { toFun t := ⟨γ q t, ρ q t, (hF.isSymplecticFrame q).apply_apply t⟩
      continuous_toFun := (hF.isSymplecticFrame q).continuous_mk
      source' := rfl
      target' := SymplecticFrameSpace.ext fun v ↦ (hF.apply_zero_eq_apply_one q v).symm }
  refine ⟨u', _, R, fun z ↦ ?_, fun z hz ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ ?_,
    fun _ _ ↦ rfl, fun q hq t ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ ?_,
    fun t ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ ?_⟩
  · by_cases h : z ∈ thricePuncturedSphereReal
    · rw [hu'S h]
    · have hu'N : u' z = p (u z) := dite_eq_right h
      rw [hu'N, ← hp]
  · rw [← hu' hz v]
    exact (((hF.continuousOn.comp (Continuous.prodMk_left v).continuousOn
      fun z hz ↦ mk_mem_prod hz (mem_univ v)) z hz).tendsto).congr'
        (eventually_nhdsWithin_of_forall fun z hz ↦ hu' hz v)
  · refine (hF.tendsto_input q hq t v).congr' ?_
    filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
    exact hu' (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hz z.2) v
  · refine (hF.tendsto_output t v).congr' ?_
    filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
    exact hu' (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hz z.2) v

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The index along a loop read in two equal frames is the same, whatever the proofs. -/
private theorem frameConleyZehnderIndex_congr {x : M} {δ : Path x x}
    {χ χ' : ∀ t, W ≃L[ℝ] TangentSpace I (δ t)} (hχ : IsSymplecticFrame σ ω₀ δ χ)
    (hχ' : IsSymplecticFrame σ ω₀ δ χ') (h : ∀ t v, χ t v = χ' t v)
    {Φ : ∀ t, TangentSpace I (δ 0) ≃L[ℝ] TangentSpace I (δ t)}
    (hΦ : Continuous fun p : 𝕀 × TangentSpace I (δ 0) ↦ (⟨δ p.1, Φ p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (δ t) (Φ t u) (Φ t v) = σ.eval₂ (δ 0) u v) :
    frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = frameConleyZehnderIndex ω₀ hχ' hΦ hΦσ := by
  obtain rfl : χ = χ' := funext fun t ↦ ContinuousLinearEquiv.ext (funext (h t))
  rfl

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
  obtain ⟨u', r, R, huu', hu', hR, hRi, hRo⟩ := hF.exists_lift hσ
  have hγR (q t) : γ q t = (R q t).point := by rw [hR]
  have hidx (q : Puncture) := frameConleyZehnderIndex_congr
    (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ q) (R q).continuous (hγR q))
    (hF.isSymplecticFrame q)
    (fun t v ↦ congrArg (fun p : SymplecticFrameSpace σ ω₀ ↦ (p.frame v : E)) (hR q t))
    (hΦ q) (hΦσ q)
  have h := RawCap.conleyZehnderIndex_transportAlong_pantsGlue_sub hσ huu' hF.continuousOn_map hu' R
    hγR (hF.tendsto_map_input (by decide)) (hF.tendsto_map_input (by decide))
    hF.tendsto_map_output (hRi .zero (by decide)) (hRi .one (by decide)) hRo hcap hΦ hΦσ κ₀ κ₁
  rwa [hidx, hidx, hidx] at h

end TauCeti.Floer

namespace TauCeti.Floer.SphericalCapClass

open SmoothTwoForm HomotopyGroup

local notation "𝕀" => unitInterval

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

/-- The cap class of the output loop of a map `u` of the pair of pants glued from cap classes `κ₀`
and `κ₁` of its input loops along the seamed pair of pants of `u`. It depends on the frame along `u`
only through the continuity of `u` and its convergence to the asymptotic loops. -/
def _root_.TauCeti.Floer.IsPairOfPantsFrame.gluedCapClass (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ)
    (κ₀ : SphericalCapClass ω c (γ .zero)) (κ₁ : SphericalCapClass ω c (γ .one)) :
    SphericalCapClass ω c (γ .inf) :=
  pantsGlue
    (pairOfPantsHom hF.continuousOn_map (hF.tendsto_map_input (by decide))
      (hF.tendsto_map_input (by decide)) hF.tendsto_map_output)
    (transport (pairOfPantsSeam hF.continuousOn_map (by decide)
      (hF.tendsto_map_input (by decide)) hF.tendsto_map_output) κ₀)
    (transport (pairOfPantsSeam hF.continuousOn_map (by decide)
      (hF.tendsto_map_input (by decide)) hF.tendsto_map_output) κ₁)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ W] in
/-- The defining equation of `TauCeti.Floer.IsPairOfPantsFrame.gluedCapClass`, for any proofs of the
continuity and the convergence of the map. -/
theorem _root_.TauCeti.Floer.IsPairOfPantsFrame.gluedCapClass_def
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : 𝕀, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .zero t)))
    (hγ₁ : ∀ t : 𝕀, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .one t)))
    (hγ : ∀ t : 𝕀, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .inf t)))
    (κ₀ : SphericalCapClass ω c (γ .zero)) (κ₁ : SphericalCapClass ω c (γ .one)) :
    hF.gluedCapClass κ₀ κ₁ = pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ)
      (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) κ₀)
      (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) κ₁) :=
  (rfl)

/-- **The indices of capped ends in a frame over a pair of pants.** Let `u` be a map of the pair of
pants into a symplectic manifold with asymptotic loops `γ_q`, each with a smooth based cap, let `F`
be a symplectic frame along `u` with asymptotic frames `ρ_q`, and let `Φ_q` be continuous families
of linear symplectic maps along the `γ_q`. For all cap classes `κ₀`, `κ₁` of the input loops and `κ`
of the output loop,

`2 c₁(A) + CZ(κ₀) + CZ(κ₁) - CZ(κ) = CZ^{ρ_0}(Φ_0) + CZ^{ρ_1}(Φ_1) - CZ^{ρ_∞}(Φ_∞)`,

where `A` is the class of the period group by which the cap class glued from `κ₀` and `κ₁` along `u`
(`TauCeti.Floer.IsPairOfPantsFrame.gluedCapClass`) differs from `κ`. -/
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
    2 * (PeriodGroup.chern _ _ (hF.gluedCapClass κ₀ κ₁ -ᵥ κ) : ℝ) +
        conleyZehnderIndex hσ (hc _) (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ +
        conleyZehnderIndex hσ (hc _) (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        conleyZehnderIndex hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf) κ =
      frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .zero) (hΦ .zero) (hΦσ .zero) +
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .one) (hΦ .one) (hΦσ .one) -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .inf) (hΦ .inf) (hΦσ .inf) := by
  have h := conleyZehnderIndex_sub_conleyZehnderIndex hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf)
    (hF.gluedCapClass κ₀ κ₁) κ
  rw [PeriodGroup.degree_apply] at h
  push_cast at h
  have h' : conleyZehnderIndex hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf)
        (hF.gluedCapClass κ₀ κ₁) -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .inf) (hΦ .inf) (hΦσ .inf) =
      (conleyZehnderIndex hσ (hc _) (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .zero) (hΦ .zero) (hΦσ .zero)) +
      (conleyZehnderIndex hσ (hc _) (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        frameConleyZehnderIndex ω₀ (hF.isSymplecticFrame .one) (hΦ .one) (hΦσ .one)) := by
    rw [hF.gluedCapClass_def hF.continuousOn_map (hF.tendsto_map_input (by decide))
      (hF.tendsto_map_input (by decide)) hF.tendsto_map_output, pantsGlue_pairOfPantsHom]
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
    ((2 * PeriodGroup.chern _ _ (hF.gluedCapClass κ₀ κ₁ -ᵥ κ) +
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

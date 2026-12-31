/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Rotation
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Symplectic.ConleyZehnder.Rotation
import TauCeti.Geometry.Symplectic.Floer.Cap.Rotation.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Cylinder.FrameIndex
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The action and the grading of a rotated capped orbit

Let `X` be a time-dependent vector field on a manifold `M`, of period one in time, and let
`X'(t) = X(t + θ)`. Rotation `x ↦ x(· + θ)` takes the one-periodic orbits of `X` to those of `X'`,
and it transports cap classes along the rotation homotopy
(`TauCeti.Floer.OrbitCapClass.rotate`). For the Hamiltonian field of `Ham`, whose rotation is the
field of `Ham(t + θ)`, this file proves that the symplectic action, the Conley–Zehnder index and the
grading of a capped orbit are unchanged. The orbit may be degenerate.

Both statements are read off the rotation cylinder `(s, t) ↦ x(t + χ(s) θ)`
(`TauCeti.rotationCylinder`), whose loops run from `x(· + θ)` to `x`. It has rank at most one, so
that its symplectic area vanishes, and the Hamiltonian terms of the two actions agree by
periodicity. For the index, a one-periodic symplectic frame `P` along `x` gives the frame
`P(t + χ(s) θ)` along the cylinder, so that the difference of the two indices is the difference of
the indices of the linearized flows read in the frames `P(t + θ)` and `P(t)`. These paths start at
different points of one path `Ψ` of symplectic matrices with `Ψ(t + 1) = Ψ(t) Ψ(1)`, and have the
same index (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_forall_apply_eq_apply_add`).

The rotation by half a period is the change of the output end of the pair of pants under the
exchange of its inputs.

## Main definitions

* `TauCeti.Floer.CappedOrbit.rotateEquiv`: the rotation, as a bijection from the capped orbits of
  `X` to those of `X'`.

## Main results

* `TauCeti.Floer.CappedOrbit.rotateEquiv_rotateEquiv`, `TauCeti.Floer.CappedOrbit.rotateEquiv_zero`,
  `TauCeti.Floer.CappedOrbit.rotateEquiv_vadd`: rotations compose, the rotation by `0` is the
  identity, and rotation commutes with recapping.
* `TauCeti.Floer.CappedOrbit.conleyZehnderIndex_rotate`,
  `TauCeti.Floer.CappedOrbit.grading_rotate`: rotation preserves the index and the grading.
* `TauCeti.Floer.CappedOrbit.action_rotate`: rotation preserves the action.
* `TauCeti.Floer.CappedOrbit.hamiltonianAction_rotate`,
  `TauCeti.Floer.CappedOrbit.hamiltonianGrading_rotate`: the two statements for the Hamiltonian
  vector fields of `Ham` and `Ham(t + θ)`.
* `TauCeti.Floer.CappedOrbit.hamiltonianAction_rotateEquiv`,
  `TauCeti.Floer.CappedOrbit.hamiltonianGrading_rotateEquiv`: so the bijection preserves the action
  and the grading.
* `TauCeti.Floer.CappedOrbit.hamiltonianAction_rotateEquiv_zero`,
  `TauCeti.Floer.CappedOrbit.hamiltonianGrading_rotateEquiv_zero`: for the rotation by `0` this
  holds without periodicity of the Hamiltonian in time.

## References

* D. Salamon, *Lectures on Floer homology*, in: Symplectic Geometry and Topology, IAS/Park City
  Math. Ser. 7, AMS, 1999, Lecture 2.
* M. Schwarz, *Cohomology operations from `S¹`-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich, 1995.
-/

public section

noncomputable section

open Bundle Function Set Filter ContinuousMap AlgebraicTopology HomotopyGroup
open scoped Topology Manifold

namespace TauCeti

local notation "𝕀" => unitInterval

open SmoothTwoForm

/-! ### The frame over the rotation cylinder -/

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}

/-- **A periodic frame along a curve gives a frame over its rotation cylinder.** For a continuous
`1`-periodic curve `P` in the space of symplectic frames, the frames `P(t + χ(s) θ)` form a
symplectic frame along the rotation cylinder of the curve of its points, with asymptotic frames
`P(t + θ)` at `-∞` and `P(t)` at `∞`. -/
private theorem isAsymptoticCylinderFrame_rotationCylinder {P : ℝ → SymplecticFrameSpace σ ω₀}
    (hP : Continuous P) (hp : Periodic P 1) (θ : ℝ) {y₀ y₁ : M} {γ₀ : Path y₀ y₀}
    {γ₁ : Path y₁ y₁} (h₀ : ∀ t : 𝕀, γ₀ t = (P (t + θ)).point) (h₁ : ∀ t : 𝕀, γ₁ t = (P t).point) :
    Floer.IsAsymptoticCylinderFrame σ ω₀ (fun z ↦ (rotationCylinder P θ z).point) γ₀ γ₁
      (fun z ↦ (rotationCylinder P θ z).frame) (fun t ↦ (P (t + θ)).frame)
      fun t ↦ (P t).frame where
  -- In `tendsto_atBot` and `tendsto_atTop` the frames at `(P (t + θ)).point` and `γ₀ t` (resp.
  -- `(P t).point` and `γ₁ t`) take values in tangent spaces at different points, which are both the
  -- model space `E` by definition. So the two points of the total space are equal by `HEq.rfl` on
  -- the fibre, and the limits are compared by `trans_eq`, as a rewrite would change the fibre type.
  isSymplecticFrame := SymplecticFrameSpace.isSymplecticFrame (continuous_rotationCylinder hP θ)
  apply_zero_eq_apply_one s v := by
    rw [apply_mk_zero_eq_apply_mk_one (rotationCylinder_add_one hp θ)]
  isSymplecticFrame_atBot := SymplecticFrameSpace.isSymplecticFrame_of_point_eq
    (hP.comp (by fun_prop)) h₀
  isSymplecticFrame_atTop := SymplecticFrameSpace.isSymplecticFrame_of_point_eq
    (hP.comp (by fun_prop)) h₁
  tendsto_atBot t v := ((SymplecticFrameSpace.tendsto_nhds_iff.1
    (tendsto_rotationCylinder_atBot hP θ t) v).comp
      (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))).trans_eq
    (congrArg 𝓝 (TotalSpace.ext (h₀ t).symm HEq.rfl))
  tendsto_atTop t v := ((SymplecticFrameSpace.tendsto_nhds_iff.1
    (tendsto_rotationCylinder_atTop hP θ t) v).comp
      (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))).trans_eq
    (congrArg 𝓝 (TotalSpace.ext (h₁ t).symm HEq.rfl))

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  {X X' : ℝ → (x : M) → TangentSpace I x}
  {x : contractiblePeriodicSolutions X 1} {x' : contractiblePeriodicSolutions X' 1} {θ : ℝ}

/-- **The index of the linearized flow of a rotated orbit in a periodic frame.** -/
private theorem frameConleyZehnderIndex_rotate
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    (hper : Periodic X 1) (hX'X : ∀ t y, X' t y = X (t + θ) y)
    (hx : ∀ t, x'.val t = x.val (t + θ)) {Ham : ℝ → M → ℝ} (hσ : σ.IsClosed)
    (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t)) (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t))
    {P : ℝ → SymplecticFrameSpace σ ω₀} (hP : Continuous P) (hp : Periodic P 1)
    (hPx : ∀ t, x.val t = (P t).point)
    {ρ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (orbitLoop x t)}
    {ρ₀ : ∀ t, W ≃L[ℝ] TangentSpace I (orbitLoop x' t)} (hρ₁ : ∀ t v, (ρ₁ t v : E) = (P t).frame v)
    (hρ₀ : ∀ t v, (ρ₀ t v : E) = (P (t + θ)).frame v)
    (h₁ : IsSymplecticFrame σ ω₀ (orbitLoop x) ρ₁) (h₀ : IsSymplecticFrame σ ω₀ (orbitLoop x') ρ₀)
    (hσ₁ : ∀ t u v, σ.eval₂ (orbitLoop x t) (orbitLinearizedFlow (hX.of_le one_le_two) x t u)
      (orbitLinearizedFlow (hX.of_le one_le_two) x t v) = σ.eval₂ (orbitLoop x 0) u v)
    (hσ₀ : ∀ t u v, σ.eval₂ (orbitLoop x' t) (orbitLinearizedFlow (hX'.of_le one_le_two) x' t u)
      (orbitLinearizedFlow (hX'.of_le one_le_two) x' t v) = σ.eval₂ (orbitLoop x' 0) u v) :
    frameConleyZehnderIndex ω₀ h₀ (continuous_orbitLinearizedFlow (hX'.of_le one_le_two) x') hσ₀ =
      frameConleyZehnderIndex ω₀ h₁ (continuous_orbitLinearizedFlow (hX.of_le one_le_two) x)
        hσ₁ := by
  have hxs := mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)
  have hxs' := mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x'.property)
  -- The linearized flow and the frame along the orbit, for all times. The frame `(P t).frame`
  -- takes values in the tangent space at `(P t).point`, and is used as a frame at `x.val t`:
  -- both tangent spaces are the model space `E` by definition, and `hPx t` is never rewritten
  -- along, since that would change the type of the frame. For the same reason the comparisons
  -- below are chains of `congrArg` and `.trans` between vectors of `E` rather than rewrites.
  let Φ := linearizedFlowAlong (hX.of_le one_le_two) hxs.1
  let χ (t : ℝ) : W ≃L[ℝ] TangentSpace I (x.val t) := (P t).frame
  have hχ : IsSymplecticFrame σ ω₀ x.val χ :=
    SymplecticFrameSpace.isSymplecticFrame_of_point_eq hP hPx
  have hχp (t : ℝ) (w : E) : (χ (t + 1)).symm w = (χ t).symm w :=
    congrArg (fun p : SymplecticFrameSpace σ ω₀ ↦ p.frame.symm w) (hp t)
  have hχ₁ (v : W) : (χ 1 v : E) = χ 0 v :=
    congrArg (fun p : SymplecticFrameSpace σ ω₀ ↦ (p.frame v : E)) (by simpa using hp 0)
  let Ψ (t : ℝ) : W ≃L[ℝ] W := ((χ 0).trans (Φ t)).trans (χ t).symm
  have hΨ (t : ℝ) (v : W) : (χ t (Ψ t v) : E) = Φ t (χ 0 v) := (χ t).apply_symm_apply _
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def]
  refine ω₀.conleyZehnderIndex_eq_of_forall_apply_eq_apply_add
    (Ψ := fun t ↦ (Ψ t : W →L[ℝ] W)) (θ := θ) ?_ (fun t u v ↦ ?_) (fun t v ↦ ?_)
    (fun t v ↦ ?_) (fun t v ↦ ?_) _ _
  · exact continuous_trans_symm_of_continuous_frame (φ := fun t ↦ (χ 0).trans (Φ t))
      ((continuous_linearizedFlowAlong (hX.of_le one_le_two) hxs.1).comp
        (continuous_fst.prodMk ((χ 0).continuous.comp continuous_snd))) hχ.continuous
  · refine (hχ.apply_apply t _ _).symm.trans ?_
    exact (congrArg₂ (fun a b ↦ σ.eval₂ (x.val t) a b) (hΨ t u) (hΨ t v)).trans
      ((eval₂_linearizedFlowAlong hσ hXH hHam hX hxs.1 t _ _).trans (hχ.apply_apply 0 u v))
  · refine (hχp t _).trans (congrArg (χ t).symm ?_)
    exact (linearizedFlowAlong_add_period_apply _ hxs.1 hper hxs.2 t _).trans
      (congrArg (Φ t) ((hΨ 1 v).symm.trans (hχ₁ _)))
  · rw [framePath_apply]
    refine (ρ₁ t).symm_apply_eq.2 ?_
    refine (orbitLinearizedFlow_apply_eq_linearizedFlowAlong _ x hxs.1 t _).trans
      (.trans (congrArg (Φ t) ?_) ((hΨ t v).symm.trans (hρ₁ t _).symm))
    exact (hρ₁ 0 v).trans (congrArg (fun s : ℝ ↦ ((P s).frame v : E)) Icc.coe_zero)
  · rw [framePath_apply]
    refine (ρ₀ t).symm_apply_eq.2 ?_
    refine (orbitLinearizedFlow_apply_eq_linearizedFlowAlong _ x' hxs'.1 t _).trans
      (.trans (congrArg _ ?_)
        ((linearizedFlowAlong_comp_add_right_apply (hX.of_le one_le_two) hxs.1
          (hX'.of_le one_le_two) hX'X hx hxs'.1 t (χ 0 v)).trans
            ((hΨ (t + θ) v).symm.trans (hρ₀ t _).symm)))
    exact (hρ₀ 0 _).trans ((congrArg (fun s : ℝ ↦ ((P s).frame (Ψ θ v) : E))
      (by simp)).trans (hΨ θ v))

end Frame

/-! ### Rotated capped orbits -/

namespace Floer.CappedOrbit

section Equiv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {X X' : ℝ → (x : M) → TangentSpace I x} {θ : ℝ}

/-- The capped orbit `x(· + θ)` with the rotated cap class. -/
private def rotateAux (h : ∀ t, X' t = X (t + θ)) (p : CappedOrbit ω c X) : CappedOrbit ω c X' :=
  ⟨⟨fun t ↦ p.1.val (t + θ), by
    rw [funext h]
    exact comp_add_right_mem_contractiblePeriodicSolutions p.1.property θ⟩,
    OrbitCapClass.rotate (fun _ ↦ rfl) p.2⟩

private theorem rotateAux_mk (h : ∀ t, X' t = X (t + θ)) {x : contractiblePeriodicSolutions X 1}
    {x' : contractiblePeriodicSolutions X' 1} (hx : ∀ t, x'.val t = x.val (t + θ))
    (q : OrbitCapClass ω c x) : rotateAux h ⟨x, q⟩ = ⟨x', OrbitCapClass.rotate hx q⟩ := by
  obtain rfl : x' = (rotateAux h ⟨x, q⟩).1 := Subtype.ext (funext hx)
  rfl

private theorem rotateAux_rotateAux {θ' : ℝ} (h : ∀ t, X' t = X (t + θ))
    (h' : ∀ t, X t = X' (t + θ')) (hθ : θ + θ' = 0) (p : CappedOrbit ω c X) :
    rotateAux h' (rotateAux h p) = p := by
  obtain ⟨x, q⟩ := p
  have hx (t : ℝ) : x.val t = x.val (t + θ' + θ) := by rw [add_assoc, add_comm θ', hθ, add_zero]
  refine (rotateAux_mk h' (x' := x) hx _).trans ?_
  have key (s : ℝ) (hs : s = 0) (hx' : ∀ t, x.val t = x.val (t + s)) :
      OrbitCapClass.rotate hx' q = q := by
    subst hs
    rw [OrbitCapClass.rotate_zero, OrbitCapClass.congrOrbit_refl]
  exact congrArg (Sigma.mk x) ((OrbitCapClass.rotate_rotate _ _ q).trans (key _ hθ _))

/-- **The rotation of capped orbits.** Let `X'(t) = X(t + θ)`. Rotation takes the capped orbit
`(x, q)` of `X` to the capped orbit of `X'` which consists of `x(· + θ)` and the rotated cap class
(`TauCeti.Floer.OrbitCapClass.rotate`), and it is a bijection. For `θ = 0` it identifies the capped
orbits of two equal fields. -/
def rotateEquiv (h : ∀ t, X' t = X (t + θ)) : CappedOrbit ω c X ≃ CappedOrbit ω c X' where
  toFun := rotateAux h
  invFun := rotateAux (θ := -θ) fun t ↦ by rw [h, neg_add_cancel_right]
  left_inv := rotateAux_rotateAux h _ (add_neg_cancel θ)
  right_inv := rotateAux_rotateAux _ h (neg_add_cancel θ)

/-- The orbit of the rotated capped orbit is the rotated orbit. -/
@[simp]
theorem rotateEquiv_fst_apply (h : ∀ t, X' t = X (t + θ)) (p : CappedOrbit ω c X) (t : ℝ) :
    (rotateEquiv h p).1.val t = p.1.val (t + θ) :=
  (rfl)

/-- The rotation of the capped orbit `(x, q)`, for any orbit `x'` of the rotated field which is the
curve `x(· + θ)`. -/
theorem rotateEquiv_mk (h : ∀ t, X' t = X (t + θ)) {x : contractiblePeriodicSolutions X 1}
    {x' : contractiblePeriodicSolutions X' 1} (hx : ∀ t, x'.val t = x.val (t + θ))
    (q : OrbitCapClass ω c x) : rotateEquiv h ⟨x, q⟩ = ⟨x', OrbitCapClass.rotate hx q⟩ :=
  rotateAux_mk h hx q

/-- Rotating back is rotating by `-θ`. -/
@[simp]
theorem rotateEquiv_symm (h : ∀ t, X' t = X (t + θ)) :
    (rotateEquiv (ω := ω) (c := c) h).symm =
      rotateEquiv (θ := -θ) fun t ↦ by rw [h, neg_add_cancel_right] :=
  Equiv.ext fun _ ↦ (rfl)

/-- **Rotating twice is rotating by the sum of the angles.** -/
@[simp]
theorem rotateEquiv_rotateEquiv {X'' : ℝ → (x : M) → TangentSpace I x} {θ' : ℝ}
    (h : ∀ t, X' t = X (t + θ)) (h' : ∀ t, X'' t = X' (t + θ')) (p : CappedOrbit ω c X) :
    rotateEquiv h' (rotateEquiv h p) =
      rotateEquiv (θ := θ + θ') (fun t ↦ by rw [h', h, add_assoc, add_comm θ']) p := by
  obtain ⟨x, q⟩ := p
  rw [rotateEquiv_mk h (rotateEquiv_fst_apply h ⟨x, q⟩) q,
    rotateEquiv_mk h' (x' := (rotateEquiv (θ := θ + θ')
      (fun t ↦ by rw [h', h, add_assoc, add_comm θ']) ⟨x, q⟩).1)
      (fun t ↦ by simp only [rotateEquiv_fst_apply, add_assoc, add_comm θ']),
    OrbitCapClass.rotate_rotate]
  exact (rotateEquiv_mk _ _ q).symm

/-- **Rotating by `0` is the identity.** -/
@[simp]
theorem rotateEquiv_zero (h : ∀ t, X t = X (t + 0)) (p : CappedOrbit ω c X) :
    rotateEquiv h p = p := by
  obtain ⟨x, q⟩ := p
  rw [rotateEquiv_mk h (x' := x) (fun t ↦ by rw [add_zero]), OrbitCapClass.rotate_zero,
    OrbitCapClass.congrOrbit_refl]

/-- **Rotation commutes with recapping.** -/
@[simp]
theorem rotateEquiv_vadd [PathConnectedSpace M] (h : ∀ t, X' t = X (t + θ))
    (B : SphericalPeriodGroup ω c) (x : contractiblePeriodicSolutions X 1)
    (q : OrbitCapClass ω c x) :
    rotateEquiv h ⟨x, B +ᵥ q⟩ =
      ⟨(rotateEquiv h ⟨x, q⟩).1, B +ᵥ (rotateEquiv h ⟨x, q⟩).2⟩ :=
  congrArg (Sigma.mk _) (OrbitCapClass.transportAlong_vadd _ _ _)

end Equiv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {X X' : ℝ → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
  {x : contractiblePeriodicSolutions X 1} {x' : contractiblePeriodicSolutions X' 1} {θ : ℝ}

section Index

variable [SigmaCompactSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {Ham Ham' : ℝ → M → ℝ}
  (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t)) (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t))
  (hXH' : ∀ t, σ.IsHamiltonianVectorField (Ham' t) (X' t))
  (hHam' : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham' t))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

include hX hσ in
/-- **A contractible orbit carries a periodic symplectic frame.** A disc bounding the loop of a
contractible one-periodic orbit `x` lifts to the space of symplectic frames, so there is a
continuous one-periodic curve `P` of symplectic frames whose points are the points of `x`. -/
private theorem exists_periodic_symplecticFrameSpace_orbit (x : contractiblePeriodicSolutions X 1) :
    ∃ (ω₀ : SymplecticForm E) (P : ℝ → SymplecticFrameSpace σ ω₀),
      Continuous P ∧ Periodic P 1 ∧ ∀ t, x.val t = (P t).point := by
  have hxp := periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property)
  obtain ⟨u, hu⟩ := exists_isSmoothBasedCap_orbitLoop hX x
  let ω₀ : SymplecticForm E := hσ.isNondegenerate.symplecticFormAt (x.val 0)
  let p : SymplecticFrameSpace σ ω₀ := ⟨x.val 0, .refl ℝ E, fun v w ↦
    (hσ.isNondegenerate.symplecticFormAt_apply (x.val 0) v w).symm⟩
  obtain ⟨Γ, D, hD⟩ := hσ.isNondegenerate.exists_symplecticFrameSpace_lift_disc hu.toPath p rfl
  obtain ⟨P', hPc, hPp, hPΓ⟩ := exists_continuous_periodic_extension
    (g := fun q : Unit × 𝕀 ↦ Γ q.2) (by fun_prop) (by simp)
  refine ⟨ω₀, P' (), hPc.comp (by fun_prop : Continuous fun t : ℝ ↦ ((), t)), hPp (), fun t ↦ ?_⟩
  exact congrFun (hxp.eq_of_forall_unitInterval (g := fun t ↦ (P' () t).point)
    (fun t ↦ congrArg SymplecticFrameSpace.point (hPp () t)) fun t ↦
      (orbitLoop_apply x t).symm.trans ((by simpa using hD 0 t : _ = (Γ t).point).trans
        (congrArg SymplecticFrameSpace.point (hPΓ () t)))) t

/-- **Rotating a capped orbit does not change its Conley–Zehnder index.** Let `X` be a Hamiltonian
field of period one in time, `X'(t) = X(t + θ)`, and let `x'(t) = x(t + θ)` be the rotation of a
contractible one-periodic orbit `x` of `X`. The index of `x'` with the rotated cap class is the
index of `x` with the cap class, whether or not `x` is nondegenerate. -/
theorem conleyZehnderIndex_rotate (hper : Periodic X 1) (hX'X : ∀ t y, X' t y = X (t + θ) y)
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    conleyZehnderIndex hX' hσ hXH' hHam' hc ⟨x', OrbitCapClass.rotate hx q⟩ =
      conleyZehnderIndex hX hσ hXH hHam hc ⟨x, q⟩ := by
  have hxs := contractiblePeriodicSolutions_subset x.property
  have hxc := continuous_of_mem_periodicSolutions hxs
  have hxp := periodic_of_mem_periodicSolutions hxs
  obtain ⟨ω₀, P, hPc, hPp, hPx⟩ := exists_periodic_symplecticFrameSpace_orbit hX hσ x
  have h₀ (t : 𝕀) : orbitLoop x' t = (P (t + θ)).point := by rw [orbitLoop_apply, hx, hPx]
  have h₁ (t : 𝕀) : orbitLoop x t = (P t).point := by rw [orbitLoop_apply, hPx]
  have hF := isAsymptoticCylinderFrame_rotationCylinder hPc hPp θ h₀ h₁
  -- The frame along the rotation cylinder compares the two indices with those read in the frames
  -- `P(t)` and `P(t + θ)`.
  have key := hF.two_mul_chern_add_conleyZehnderIndex_sub_eq hσ.isNondegenerate (hc _) (hc _)
    (exists_isSmoothBasedCap_orbitLoop hX' x') (exists_isSmoothBasedCap_orbitLoop hX x)
    (continuous_orbitLinearizedFlow (hX'.of_le (by simp)) x')
    (continuous_orbitLinearizedFlow (hX.of_le (by simp)) x)
    (eval₂_orbitLinearizedFlow hσ.isClosed hXH' hHam' (hX'.of_le (by simp)) x')
    (eval₂_orbitLinearizedFlow hσ.isClosed hXH hHam (hX.of_le (by simp)) x)
    (OrbitCapClass.toSphericalCapClass (OrbitCapClass.rotate hx q))
    (OrbitCapClass.toSphericalCapClass q)
  have hu : (fun z ↦ (rotationCylinder P θ z).point) = rotationCylinder x.val θ :=
    funext fun z ↦ by rw [rotationCylinder_apply, rotationCylinder_apply, hPx]
  simp only [hu] at key
  -- The frames `ρ₁ t` and `ρ₀ t` of `hF` at the ends are `(P t).frame` and `(P (t + θ)).frame`,
  -- read in the tangent spaces at the points of the two orbit loops; both are the model space
  -- `E` by definition, so the comparisons `hρ₁`, `hρ₀` of `frameConleyZehnderIndex_rotate` hold
  -- by `rfl`.
  rw [OrbitCapClass.toSphericalCapClass_transportAlong,
    SphericalCapClass.transportAlong_cylinderLoopHomotopy_rotationCylinder hxc hxp
      (orbitLoop_apply x) (fun t ↦ (orbitLoop_apply x' t).trans (hx t)),
    SphericalCapClass.vsub_self, map_zero, Int.cast_zero, mul_zero, zero_add,
    frameConleyZehnderIndex_rotate (hX.of_le (by simp)) (hX'.of_le (by simp)) hper hX'X hx
      hσ.isClosed hXH hHam hPc hPp hPx (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      hF.isSymplecticFrame_atTop _
      (eval₂_orbitLinearizedFlow hσ.isClosed hXH hHam (hX.of_le (by simp)) x),
    sub_self, sub_eq_zero] at key
  rw [conleyZehnderIndex_def, conleyZehnderIndex_def,
    OrbitCapClass.toSphericalCapClass_transportAlong]
  exact key.symm

/-- **Rotating a capped orbit does not change its grading**
(`TauCeti.Floer.CappedOrbit.conleyZehnderIndex_rotate`). -/
theorem grading_rotate (hper : Periodic X 1) (hX'X : ∀ t y, X' t y = X (t + θ) y)
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    grading hX' hσ hXH' hHam' hc ⟨x', OrbitCapClass.rotate hx q⟩ =
      grading hX hσ hXH hHam hc ⟨x, q⟩ := by
  rw [grading_eq_round, grading_eq_round,
    conleyZehnderIndex_rotate hX hX' hσ hXH hHam hXH' hHam' hc hper hX'X hx]

end Index

variable [CompactSpace M]

/-- **Rotating a capped orbit does not change its action.** Let `Ham` be a time-dependent
Hamiltonian of period one in time, `Ham'(t) = Ham(t + θ)`, and let `x'(t) = x(t + θ)` be the
rotation of the smooth contractible one-periodic curve `x`. The action for `Ham'` of `x'` with the
rotated cap class is the action for `Ham` of `x` with the cap class. -/
theorem action_rotate {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a) {Ham Ham' : ℝ → M → ℝ}
    (hHam : Periodic Ham 1) (hHam' : ∀ t, Ham' t = Ham (t + θ))
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    action hX' hσ hdσ hω Ham' ⟨x', OrbitCapClass.rotate hx q⟩ =
      action hX hσ hdσ hω Ham ⟨x, q⟩ := by
  have hxs := contractiblePeriodicSolutions_subset x.property
  rw [action_def, action_def, OrbitCapClass.toSphericalCapClass_transportAlong]
  exact SphericalCapClass.action_transportAlong_rotationHomotopy
    (contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX
      (mem_periodicSolutions.1 hxs).1) (periodic_of_mem_periodicSolutions hxs)
    (orbitLoop_apply x) (fun t ↦ (orbitLoop_apply x' t).trans (hx t)) _ _ hHam hHam' _ _ _

section Hamiltonian

variable {σ : SmoothTwoForm I M} {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {Ham Ham' : ℝ → M → ℝ} (hσ : σ.IsSymplectic)
  (hHam : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Ham))
  (hHam' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Ham'))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Ham t)) 1}
  {x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Ham' t)) 1}

/-- **The action of a rotated capped orbit of a Hamiltonian.** For a Hamiltonian `Ham` of period one
in time and `Ham'(t) = Ham(t + θ)`, rotating a capped orbit of `Ham` by `θ` gives a capped orbit of
`Ham'` with the same action. -/
theorem hamiltonianAction_rotate
    (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ₁ hdσ a)
    (hper : Periodic Ham 1) (h : ∀ t, Ham' t = Ham (t + θ))
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    hamiltonianAction hσ hω hHam' ⟨x', OrbitCapClass.rotate hx q⟩ =
      hamiltonianAction hσ hω hHam ⟨x, q⟩ :=
  action_rotate _ _ hσ₁ hdσ hω hper h hx q

/-- **The grading of a rotated capped orbit of a Hamiltonian.** For a Hamiltonian `Ham` of period
one in time and `Ham'(t) = Ham(t + θ)`, rotating a capped orbit of `Ham` by `θ` gives a capped orbit
of `Ham'` with the same grading. The orbit may be degenerate. -/
theorem hamiltonianGrading_rotate
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (hper : Periodic Ham 1) (h : ∀ t, Ham' t = Ham (t + θ))
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    hamiltonianGrading hσ hc hHam' ⟨x', OrbitCapClass.rotate hx q⟩ =
      hamiltonianGrading hσ hc hHam ⟨x, q⟩ :=
  grading_rotate _ _ hσ _ _ _ _ hc (fun t ↦ by simp only [hper t]) (fun t y ↦ by simp only [h]) hx q

/-- Rotation of capped orbits (`TauCeti.Floer.CappedOrbit.rotateEquiv`) preserves the action of a
Hamiltonian of period one in time. -/
theorem hamiltonianAction_rotateEquiv
    (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ₁ hdσ a)
    (hper : Periodic Ham 1) (h : ∀ t, Ham' t = Ham (t + θ))
    (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) :
    hamiltonianAction hσ hω hHam' (rotateEquiv (θ := θ) (fun t ↦ by rw [h]) p) =
      hamiltonianAction hσ hω hHam p :=
  hamiltonianAction_rotate hσ hHam hHam' hω hper h (fun _ ↦ rfl) p.2

/-- Rotation of capped orbits (`TauCeti.Floer.CappedOrbit.rotateEquiv`) preserves the grading of a
Hamiltonian of period one in time. -/
theorem hamiltonianGrading_rotateEquiv
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (hper : Periodic Ham 1) (h : ∀ t, Ham' t = Ham (t + θ))
    (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) :
    hamiltonianGrading hσ hc hHam' (rotateEquiv (θ := θ) (fun t ↦ by rw [h]) p) =
      hamiltonianGrading hσ hc hHam p :=
  hamiltonianGrading_rotate hσ hHam hHam' hc hper h (fun _ ↦ rfl) p.2

/-- The rotation by `0` preserves the action of any time-dependent Hamiltonian, whether or not it is
periodic in time. -/
theorem hamiltonianAction_rotateEquiv_zero
    (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ₁ hdσ a)
    (h : ∀ t, Ham' t = Ham (t + 0))
    (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) :
    hamiltonianAction hσ hω hHam' (rotateEquiv (θ := 0) (fun t ↦ by rw [h]) p) =
      hamiltonianAction hσ hω hHam p := by
  obtain rfl : Ham' = Ham := funext fun t ↦ by rw [h, add_zero]
  rw [rotateEquiv_zero]

/-- The rotation by `0` preserves the grading of any time-dependent Hamiltonian, whether or not it
is periodic in time. -/
theorem hamiltonianGrading_rotateEquiv_zero
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (h : ∀ t, Ham' t = Ham (t + 0))
    (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) :
    hamiltonianGrading hσ hc hHam' (rotateEquiv (θ := 0) (fun t ↦ by rw [h]) p) =
      hamiltonianGrading hσ hc hHam p := by
  obtain rfl : Ham' = Ham := funext fun t ↦ by rw [h, add_zero]
  rw [rotateEquiv_zero]

end Hamiltonian

end Floer.CappedOrbit

end TauCeti

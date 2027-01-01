/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Rotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Symplectic.Floer.Cap.FramedCap
import TauCeti.Geometry.Symplectic.Floer.Cap.FreeHomotopy
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Rotation
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The action and the grading of a rotated capped orbit

Let `x` be a contractible one-periodic orbit of a time-dependent vector field `X` of period one. For
every `θ` the curve `x'(t) = x (t + θ)` is a one-periodic orbit of the field `X'(t) = X (t + θ)`.
A cap of `x` gives a cap of `x'`, by gluing to it the annulus which the loops `t ↦ x (t + s θ)`
trace (`TauCeti.Floer.OrbitCapClass.rotate`). This file proves that the capped action, the
Conley–Zehnder index and the grading do not see this rotation, so that the capped orbits of a
Hamiltonian and of its rotation are the same generators, with the same action and the same grading.

The rotation enters the graded commutativity of the pair-of-pants product: the exchange
`w ↦ 1 - w` of the two inputs turns the output end by half a period.

* The annulus runs inside the orbit, so it has no area, and the Hamiltonian term of the action is an
  integral over one period. So the action is unchanged.
* In a symplectic frame over the disc, extended with period one along the orbit, the linearized flow
  along `x` is a path `A` of symplectic maps with `A(t + 1) = A(t) A(1)`, and the one along `x'` is
  `t ↦ A(t + θ) A(θ)⁻¹`. The two have the same Conley–Zehnder index
  (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_apply_add`). The fixed points of the period
  maps correspond under `A(θ)`, and no nondegeneracy is needed.

## Main definitions

* `TauCeti.Floer.CappedOrbit.rotateEquiv`: the rotation as a bijection of capped orbits.
* `TauCeti.Floer.CappedOrbit.hamiltonianRotateEquiv`: the same for the capped orbits of a
  Hamiltonian.

## Main results

In the namespace `TauCeti.Floer.CappedOrbit`:

* `action_rotate`, `conleyZehnderIndex_rotate` and `grading_rotate`: the action, the Conley–Zehnder
  index and the grading of a rotated capped orbit.
* `rotateEquiv_vadd`: the rotation of capped orbits commutes with recapping.
* `hamiltonianAction_hamiltonianRotateEquiv` and `hamiltonianGrading_hamiltonianRotateEquiv`: the
  rotation preserves the action and the grading of the capped orbits of a Hamiltonian.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on the action and the index of capped orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

noncomputable section

open AlgebraicTopology Bundle Function HomotopyGroup Set
open scoped Manifold Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section Raw

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {σ : SmoothTwoForm I M} {f : ℝ → M} {Ψ : ∀ t : ℝ, TangentSpace I (f 0) ≃L[ℝ] TangentSpace I (f t)}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- **The Conley–Zehnder index along a rotated disc.** Let `f` be a loop of period one, and let `Ψ`
be a continuous family of linear maps `Ψ t : T_{f 0} M → T_{f t} M` preserving `σ`, with `Ψ 0 = 1`
and `Ψ (t + 1) = Ψ t ∘ Ψ 1`, such as a linearized flow along a one-periodic orbit. The index of the
path `t ↦ Ψ (t + θ) ∘ (Ψ θ)⁻¹` along the rotated loop `t ↦ f (t + θ)`, read in a disc of `f` with
the annulus of the rotation glued to it, is the index of `Ψ` along `f`, read in the disc. The paths
enter as `Φ'` and `Φ`, over the loops `γ'` and `γ` on the unit interval. -/
theorem RawCap.conleyZehnderIndex_transportAlong_rotationHomotopy (hσ : σ.IsNondegenerate)
    (hf : Continuous f) (hp : Periodic f 1)
    (hΨ : Continuous fun q : ℝ × TangentSpace I (f 0) ↦
      (⟨f q.1, Ψ q.1 q.2⟩ : TangentBundle I M))
    (hΨσ : ∀ t u v, σ.eval₂ (f t) (Ψ t u) (Ψ t v) = σ.eval₂ (f 0) u v) (hΨ₀ : ∀ v, Ψ 0 v = v)
    (hΨ₁ : ∀ t v, Ψ (t + 1) v = Ψ t (Ψ 1 v)) (θ : ℝ) {x x' : M} {γ : Ω M x} {γ' : Ω M x'}
    (hγ : ∀ t : 𝕀, γ t = f t) (hγ' : ∀ t : 𝕀, γ' t = f (t + θ))
    (hcap : ∃ u, IsSmoothBasedCap I γ u) (hcap' : ∃ u, IsSmoothBasedCap I γ' u)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦ (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    {Φ' : ∀ t, TangentSpace I (γ' 0) ≃L[ℝ] TangentSpace I (γ' t)}
    (hΦ' : Continuous fun q : 𝕀 × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ' t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ' 0) u v)
    (hΦΨ : ∀ (t : 𝕀) v, Φ t v = Ψ t v) (hΦ'Ψ : ∀ (t : 𝕀) v, Φ' t (Ψ θ v) = Ψ (t + θ) v)
    (D : RawCap γ) :
    conleyZehnderIndex hσ hcap' hΦ' hΦ'σ (transportAlong (rotationHomotopy hf hp θ hγ hγ') D) =
      conleyZehnderIndex hσ hcap hΦ hΦσ D := by
  induction D using Path.Homotopic.Quotient.ind with | mk d =>
  -- A symplectic frame over the disc `d`, whose boundary loop extends to a periodic curve `P`.
  let ω₀ : SymplecticForm E := hσ.symplecticFormAt x
  let p : SymplecticFrameSpace σ ω₀ :=
    ⟨x, ContinuousLinearEquiv.refl ℝ E, fun _ _ ↦ (hσ.symplecticFormAt_apply _ _ _).symm⟩
  obtain ⟨Γ, D, hD⟩ := hσ.exists_symplecticFrameSpace_lift_disc d p rfl
  obtain ⟨P, hP, hPp, hΓP⟩ := exists_continuous_periodic_extension (g := fun q : Unit × 𝕀 ↦ Γ q.2)
    (by fun_prop) fun _ ↦ by simp
  replace hP : Continuous (P ()) := hP.comp (Continuous.prodMk_right ())
  replace hPp := hPp ()
  replace hΓP := hΓP ()
  generalize P () = P at hP hPp hΓP
  have hγΓ (t : 𝕀) : γ t = (Γ t).point := by simpa using hD 0 t
  have hfP (t : ℝ) : f t = (P t).point := congrFun (hp.eq_of_forall_unitInterval
    (g := fun t ↦ (P t).point) (fun t ↦ congrArg _ (hPp t))
    fun t ↦ by rw [← hγ, hγΓ, hΓP]) t
  -- The rotated frame loop, and the rotation of the framed disc.
  let Γ' : Ω (SymplecticFrameSpace σ ω₀) (P θ) := hPp.loop hP θ
  have hΓ' (t : 𝕀) : Γ' t = P (t + θ) := by simp [Γ', add_comm]
  let G := rotationHomotopy hP hPp θ hΓP hΓ'
  have hγΓ' (t : 𝕀) : γ' t = (Γ' t).point := by rw [hγ', hΓ', hfP]
  obtain rfl : x' = (P θ).point := by simpa [hΓ'] using hγΓ' 0
  have hlift (r t : 𝕀) : transportPath (rotationHomotopy hf hp θ hγ hγ') d r t =
      (transportPath G D r t).point :=
    transportPath_apply_of_apply ⟨_, SymplecticFrameSpace.continuous_point⟩ (G := G)
      (fun q ↦ by simp [G, hfP]) hD r t
  exact (congrArg _ (transportAlong_fromPath_mk_eq_transportPath _ d)).trans <|
    (conleyZehnderIndex_fromPath_mk_eq hσ hcap' (transportPath G D) hlift hγΓ' hΦ' hΦ'σ).trans <|
      (frameConleyZehnderIndex_eq_of_apply_add hΨ hΨσ hΨ₀ hΨ₁
        (SymplecticFrameSpace.isSymplecticFrame_of_point_eq hP hfP)
        (fun t ↦ SymplecticFrameSpace.frame_apply_congr (hPp t)) θ
        (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) Γ.continuous hγΓ)
        (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ') Γ'.continuous hγΓ')
        (fun t ↦ SymplecticFrameSpace.frame_apply_congr (hΓP t))
        (fun t ↦ SymplecticFrameSpace.frame_apply_congr (hΓ' t)) hΦ hΦσ hΦ' hΦ'σ hΦΨ hΦ'Ψ).trans
        (conleyZehnderIndex_fromPath_mk_eq hσ hcap D hD hγΓ hΦ hΦσ).symm

end Raw

namespace CappedOrbit

variable [FiniteDimensional ℝ E] [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  {X X' : ℝ → (x : M) → TangentSpace I x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
  {x : contractiblePeriodicSolutions X 1} {x' : contractiblePeriodicSolutions X' 1} {θ : ℝ}

section Action

variable [CompactSpace M]
  {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
  (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- **The action of a rotated capped orbit.** Let `Ham` have period one in time, and let `x'` be the
orbit `x` rotated by `θ`, `x'(t) = x (t + θ)`. For the rotated Hamiltonian `Ham' t = Ham (t + θ)`,
the capped action of `x'` with the rotated cap class (`TauCeti.Floer.OrbitCapClass.rotate`) is the
capped action of `x`. The annulus glued to the cap runs inside the orbit, so it has no area. -/
theorem action_rotate {Ham Ham' : ℝ → M → ℝ} (hHam : Periodic Ham 1)
    (hHam' : ∀ t y, Ham' t y = Ham (t + θ) y) (hx : ∀ t, x'.val t = x.val (t + θ))
    (q : OrbitCapClass ω c x) :
    action hX' hσ hdσ hω Ham' ⟨x', OrbitCapClass.rotate hx q⟩ = action hX hσ hdσ hω Ham ⟨x, q⟩ := by
  have hxs := contractiblePeriodicSolutions_subset x.property
  have hxp := periodic_of_mem_periodicSolutions hxs
  have hxc : ContMDiff 𝓘(ℝ, ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x.val :=
    contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX (mem_periodicSolutions.1 hxs).1
  have harea := SphericalCapClass.area_transportAlong_of_forall_apply_eq
    (rotationHomotopy (continuous_of_mem_periodicSolutions hxs) hxp θ (orbitLoop_apply x)
      fun t ↦ (orbitLoop_apply x' t).trans (hx t))
    (f := x.val ∘ fun z : ℝ × ℝ ↦ z.2 + z.1 * θ)
    (hxc.comp (by fun_prop : ContDiff ℝ _ fun z : ℝ × ℝ ↦ z.2 + z.1 * θ).contMDiff)
    (fun z ↦ by simpa only [comp_apply, add_right_comm z.2] using hxp (z.2 + z.1 * θ))
    (fun s t ↦ by simp) (hω _) (hω _)
    (exists_isSmoothBasedCap_orbitLoop hX x) (exists_isSmoothBasedCap_orbitLoop hX' x')
    (OrbitCapClass.toSphericalCapClass q)
  rw [rectangleIntegral_comp_real σ (hxc.mdifferentiable (by simp)) (by fun_prop), sub_zero]
    at harea
  -- The Hamiltonian term is the integral of a function of period one over a shifted period.
  have hper : Periodic (fun t ↦ Ham t (x.val t)) 1 := fun t ↦ by simp only [hHam t, hxp t]
  have hham : ∫ t in 0..1, Ham' t ((orbitLoop x').extend t) =
      ∫ t in 0..1, Ham t ((orbitLoop x).extend t) := by
    have hext {Y : ℝ → (x : M) → TangentSpace I x} (y : contractiblePeriodicSolutions Y 1) {t : ℝ}
        (ht : t ∈ uIcc 0 1) : (orbitLoop y).extend t = y.val t := by
      rw [uIcc_of_le zero_le_one] at ht
      rw [Path.extend_apply _ ht, orbitLoop_apply]
    calc _ = ∫ t in 0..1, Ham (t + θ) (x.val (t + θ)) :=
          intervalIntegral.integral_congr fun t ht ↦ by simp only [hext x' ht, hHam', hx]
      _ = ∫ t in 0..1, Ham t (x.val t) := by
          rw [intervalIntegral.integral_comp_add_right (fun t ↦ Ham t (x.val t)), zero_add,
            add_comm 1 θ]
          simpa only [zero_add] using hper.intervalIntegral_add_eq θ 0
      _ = _ := intervalIntegral.integral_congr fun t ht ↦ by simp only [hext x ht]
  rw [action_def, action_def, SphericalCapClass.action_eq_neg_area_add,
    SphericalCapClass.action_eq_neg_area_add, OrbitCapClass.toSphericalCapClass_transportAlong,
    harea, hham]

end Action

section ConleyZehnder

variable [SigmaCompactSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {Ham Ham' : ℝ → M → ℝ}
  (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t)) (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t))
  (hXH' : ∀ t, σ.IsHamiltonianVectorField (Ham' t) (X' t))
  (hHam' : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham' t))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- **The Conley–Zehnder index of a rotated capped orbit.** Let the field `X` have period one in
time, and let `x'` be the orbit `x` rotated by `θ`, an orbit of the field `X' t = X (t + θ)`. The
index of `x'` with the rotated cap class (`TauCeti.Floer.OrbitCapClass.rotate`) is the index
of `x`. -/
theorem conleyZehnderIndex_rotate (hXp : Periodic X 1) (hX'X : ∀ t y, X' t y = X (t + θ) y)
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    conleyZehnderIndex hX' hσ hXH' hHam' hc ⟨x', OrbitCapClass.rotate hx q⟩ =
      conleyZehnderIndex hX hσ hXH hHam hc ⟨x, q⟩ := by
  have hxs := contractiblePeriodicSolutions_subset x.property
  have hγ := (mem_periodicSolutions.1 hxs).1
  have hγ' := (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x'.property)).1
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hX'₁ := hX'.of_le (m := 1) (by simp)
  -- The linearized flow along the orbit started at the time `θ`, for any field and curve.
  have hrot {Y : ℝ → (x : M) → TangentSpace I x} (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M))) {δ : ℝ → M} {θ : ℝ}
      (hYX : ∀ t y, Y t y = X (t + θ) y) (hδ : δ = fun t ↦ x.val (t + θ))
      (hδY : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I δ u ((1 : ℝ →L[ℝ] ℝ).smulRight (Y u (δ u)))) (t : ℝ)
      (v : TangentSpace I (x.val 0)) :
      (linearizedFlowAlong hY hδY t (linearizedFlowAlong hX₁ hγ θ v) : E) =
        linearizedFlowAlong hX₁ hγ (t + θ) v := by
    subst hδ
    exact linearizedFlowAlong_comp_add_right_apply hX₁ hγ hY hYX hδY t v
  rw [conleyZehnderIndex_def, conleyZehnderIndex_def,
    OrbitCapClass.toSphericalCapClass_transportAlong]
  generalize OrbitCapClass.toSphericalCapClass q = q
  obtain ⟨D, rfl⟩ := SphericalCapClass.mk_surjective q
  rw [SphericalCapClass.transportAlong_mk, SphericalCapClass.conleyZehnderIndex_mk,
    SphericalCapClass.conleyZehnderIndex_mk]
  exact RawCap.conleyZehnderIndex_transportAlong_rotationHomotopy hσ.isNondegenerate _ _
    (continuous_linearizedFlowAlong hX₁ hγ)
    (fun t ↦ eval₂_linearizedFlowAlong hσ.isClosed hXH hHam (hX.of_le (by simp)) hγ t)
    (linearizedFlowAlong_zero hX₁ hγ)
    (fun t v ↦ (hrot hX₁ (fun t y ↦ by rw [hXp]) (funext fun t ↦
      (periodic_of_mem_periodicSolutions hxs t).symm) hγ t v).symm) θ _ _ _ _
    (Φ := orbitLinearizedFlow hX₁ x) _ _ (Φ' := orbitLinearizedFlow hX'₁ x') _ _
    (fun t v ↦ (orbitLinearizedFlow_apply hX₁ x t v).trans
      (linearizedFlowAlong_apply hX₁ hγ t v).symm)
    (fun t v ↦ (orbitLinearizedFlow_apply hX'₁ x' t _).trans
      ((linearizedFlowAlong_apply hX'₁ hγ' t _).symm.trans
        (hrot hX'₁ hX'X (funext hx) hγ' t v))) D

/-- **The grading of a rotated capped orbit.** Let the field `X` have period one in time, and let
`x'` be the orbit `x` rotated by `θ`, an orbit of the field `X' t = X (t + θ)`. The grading of `x'`
with the rotated cap class (`TauCeti.Floer.OrbitCapClass.rotate`) is the grading of `x`. -/
theorem grading_rotate (hXp : Periodic X 1) (hX'X : ∀ t y, X' t y = X (t + θ) y)
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    grading hX' hσ hXH' hHam' hc ⟨x', OrbitCapClass.rotate hx q⟩ =
      grading hX hσ hXH hHam hc ⟨x, q⟩ := by
  rw [grading_eq_round, grading_eq_round,
    conleyZehnderIndex_rotate hX hX' hσ hXH hHam hXH' hHam' hc hXp hX'X hx]

end ConleyZehnder

end CappedOrbit

/-! ### The rotation as a bijection of capped orbits -/

namespace CappedOrbit

section RotateEquiv

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] {X X' : ℝ → (x : M) → TangentSpace I x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- Rotating a capped orbit by `θ` and by `θ'` with `θ + θ' = 0` gives the capped orbit back. -/
private theorem rotate_rotate_eq {θ θ' : ℝ} (hθ : θ + θ' = 0) {p : CappedOrbit ω c X}
    {x' : contractiblePeriodicSolutions X' 1} (hx : ∀ t, x'.val t = p.1.val (t + θ))
    {x'' : contractiblePeriodicSolutions X 1} (hx' : ∀ t, x''.val t = x'.val (t + θ')) :
    (⟨x'', OrbitCapClass.rotate hx' (OrbitCapClass.rotate hx p.2)⟩ : CappedOrbit ω c X) = p := by
  have h (t : ℝ) : x''.val t = p.1.val t := by rw [hx', hx, add_assoc, add_comm θ', hθ, add_zero]
  refine (ext_of_congrOrbit h ?_).symm
  rw [OrbitCapClass.rotate_rotate]
  generalize_proofs h₁
  revert h₁
  rw [hθ]
  exact fun h₁ ↦ (OrbitCapClass.rotate_zero h₁ p.2).symm

/-- **The rotation of capped orbits.** For the rotated field `X' t = X (t + θ)`, a capped orbit
`(x, q)` of `X` gives the capped orbit of `X'` which consists of `t ↦ x (t + θ)` and the rotated cap
class (`TauCeti.Floer.OrbitCapClass.rotate`). This is a bijection: the inverse rotates by `-θ`. -/
def rotateEquiv (θ : ℝ) (hX'X : ∀ t, X' t = X (t + θ)) :
    CappedOrbit ω c X ≃ CappedOrbit ω c X' where
  toFun p := ⟨⟨fun t ↦ p.1.val (t + θ), by
    rw [funext hX'X]; exact comp_add_right_mem_contractiblePeriodicSolutions p.1.property θ⟩,
    OrbitCapClass.rotate (fun _ ↦ rfl) p.2⟩
  invFun p := ⟨⟨fun t ↦ p.1.val (t + -θ), by
    rw [show X = fun t ↦ X' (t + -θ) from funext fun t ↦ by rw [hX'X, neg_add_cancel_right]]
    exact comp_add_right_mem_contractiblePeriodicSolutions p.1.property (-θ)⟩,
    OrbitCapClass.rotate (fun _ ↦ rfl) p.2⟩
  left_inv _ := rotate_rotate_eq (add_neg_cancel θ) (fun _ ↦ rfl) fun _ ↦ rfl
  right_inv _ := rotate_rotate_eq (neg_add_cancel θ) (fun _ ↦ rfl) fun _ ↦ rfl

/-- The rotation of capped orbits rotates the orbit. -/
@[simp]
theorem rotateEquiv_fst_val {θ : ℝ} (hX'X : ∀ t, X' t = X (t + θ)) (p : CappedOrbit ω c X) (t : ℝ) :
    (rotateEquiv θ hX'X p).1.val t = p.1.val (t + θ) :=
  (rfl)

/-- The inverse of the rotation of capped orbits rotates the orbit back. -/
@[simp]
theorem rotateEquiv_symm_fst_val {θ : ℝ} (hX'X : ∀ t, X' t = X (t + θ)) (p : CappedOrbit ω c X')
    (t : ℝ) : ((rotateEquiv θ hX'X).symm p).1.val t = p.1.val (t + -θ) :=
  (rfl)

/-- The inverse of the rotation of capped orbits by `θ` is the rotation by `-θ`. -/
theorem rotateEquiv_symm {θ : ℝ} (hX'X : ∀ t, X' t = X (t + θ)) :
    (rotateEquiv (ω := ω) (c := c) θ hX'X).symm =
      rotateEquiv (-θ) fun t ↦ by rw [hX'X, neg_add_cancel_right] :=
  Equiv.ext fun _ ↦ rfl

/-- The rotated capped orbit, for any orbit `x'` of the rotated field which is the curve
`t ↦ x (t + θ)`. -/
theorem rotateEquiv_mk {θ : ℝ} (hX'X : ∀ t, X' t = X (t + θ))
    {x : contractiblePeriodicSolutions X 1} {x' : contractiblePeriodicSolutions X' 1}
    (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) :
    rotateEquiv θ hX'X ⟨x, q⟩ = ⟨x', OrbitCapClass.rotate hx q⟩ := by
  obtain rfl : x' = (rotateEquiv θ hX'X ⟨x, q⟩).1 :=
    Subtype.ext (funext fun t ↦ (hx t).trans (rotateEquiv_fst_val hX'X ⟨x, q⟩ t).symm)
  rfl

/-- **The rotation of capped orbits commutes with recapping.** Rotating the capped orbit
`⟨x, B +ᵥ q⟩` gives the rotated capped orbit of `⟨x, q⟩`, recapped by `B`. -/
@[simp]
theorem rotateEquiv_vadd [PathConnectedSpace M] {θ : ℝ} (hX'X : ∀ t, X' t = X (t + θ))
    (x : contractiblePeriodicSolutions X 1) (B : SphericalPeriodGroup ω c)
    (q : OrbitCapClass ω c x) :
    rotateEquiv θ hX'X ⟨x, B +ᵥ q⟩ =
      ⟨(rotateEquiv θ hX'X ⟨x, q⟩).1, B +ᵥ (rotateEquiv θ hX'X ⟨x, q⟩).2⟩ :=
  Sigma.ext rfl (heq_of_eq (OrbitCapClass.transportAlong_vadd _ B q))

end RotateEquiv

section Hamiltonian

variable [FiniteDimensional ℝ E] [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Ham Ham' : ℝ → M → ℝ} {θ : ℝ}

/-- The rotation (`TauCeti.Floer.CappedOrbit.rotateEquiv`) from the capped orbits of a Hamiltonian
`Ham` to those of the rotated Hamiltonian `Ham' t = Ham (t + θ)`. It is reducible, so that the
lemmas about `TauCeti.Floer.CappedOrbit.rotateEquiv` apply to it. -/
abbrev hamiltonianRotateEquiv (θ : ℝ) (hH : ∀ t, Ham' t = Ham (t + θ)) :
    CappedOrbit ω c (fun t ↦ σ.hamiltonianVectorField (Ham t)) ≃
      CappedOrbit ω c (fun t ↦ σ.hamiltonianVectorField (Ham' t)) :=
  rotateEquiv θ fun t ↦ by rw [hH]

variable (hσ : σ.IsSymplectic)
  (hHam : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Ham))
  (hHam' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Ham'))

/-- **The rotation preserves the action.** For a Hamiltonian of period one in time, the action of a
rotated capped orbit, for the rotated Hamiltonian, is the action of the capped orbit. -/
theorem hamiltonianAction_hamiltonianRotateEquiv
    (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ₁ hdσ a)
    (hHp : Periodic Ham 1) (hH : ∀ t, Ham' t = Ham (t + θ))
    (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) :
    hamiltonianAction hσ hω hHam' (hamiltonianRotateEquiv θ hH p) =
      hamiltonianAction hσ hω hHam p :=
  have hx := rotateEquiv_fst_val (fun t ↦ by rw [hH]) p
  (congrArg _ (rotateEquiv_mk _ hx p.2)).trans
    (action_rotate _ _ _ _ hω hHp (fun t y ↦ by rw [hH]) hx p.2)

/-- **The rotation preserves the grading.** For a Hamiltonian of period one in time, the grading of
a rotated capped orbit, for the rotated Hamiltonian, is the grading of the capped orbit. -/
theorem hamiltonianGrading_hamiltonianRotateEquiv
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (hHp : Periodic Ham 1) (hH : ∀ t, Ham' t = Ham (t + θ))
    (p : CappedOrbit ω c fun t ↦ σ.hamiltonianVectorField (Ham t)) :
    hamiltonianGrading hσ hc hHam' (hamiltonianRotateEquiv θ hH p) =
      hamiltonianGrading hσ hc hHam p :=
  have hx := rotateEquiv_fst_val (fun t ↦ by rw [hH]) p
  (congrArg _ (rotateEquiv_mk _ hx p.2)).trans
    (grading_rotate _ _ _ _ _ _ _ _ (fun t ↦ by simp only [hHp t]) (fun t y ↦ by rw [hH]) hx p.2)

end Hamiltonian

end CappedOrbit

end TauCeti.Floer

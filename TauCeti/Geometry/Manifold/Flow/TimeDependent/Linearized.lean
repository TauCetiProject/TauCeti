/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv

/-!
# The linearized flow along a solution

Let `X` be a jointly `C¹` time-dependent vector field on a boundaryless manifold `M` modelled on a
complete normed space, and let `γ : ℝ → M` be a solution defined for all time,
`γ' u = X u (γ u)`. The time map `φ_{0,t} = TauCeti.timeDependentFlowOf X 0 t` is defined near
`γ 0` and carries it to `γ t`, and it is a local diffeomorphism there, with local inverse the time
map from `t` back to `0` (`TauCeti.isLocalDiffeomorphAt_timeDependentFlowOf`). Its differential
is therefore a continuous linear equivalence

`Φ(t) = dφ_{0,t}(γ 0) : T_(γ 0) M ≃ T_(γ t) M`,

the **linearized flow along `γ`** (`TauCeti.linearizedFlowAlong`). Unlike
`TauCeti.timeDependentFlowMFDerivEquiv`, which is defined at every point for a field with complete
suspension, no completeness of the field is needed: only the flow along `γ` is used. It starts at
the identity (`TauCeti.linearizedFlowAlong_zero`), and the tangent vector `Φ(t) v` at `γ t`
depends continuously on the pair `(t, v)` (`TauCeti.continuous_linearizedFlowAlong`): this is the
regularity of `Φ` as a family of linear maps along the curve that the Conley–Zehnder index of a
capped orbit takes as input.

For a solution with `γ T = γ 0` (for instance a `T`-periodic one), `Φ(T)` is the differential of
the return map `φ_{0,T}` at its fixed point `γ 0`, and the solution is nondegenerate, in the sense
that `γ 0` is a nondegenerate fixed point of the return map, exactly when `Φ(T)` fixes no nonzero
tangent vector (`TauCeti.isNondegenerateFixedPt_iff_linearizedFlowAlong`).

For a contractible `1`-periodic solution `x`, the family `Φ(t)`, `t ∈ [0, 1]`, is read along the
based loop `TauCeti.orbitLoop x` of the orbit (`TauCeti.orbitLinearizedFlow`), the form in which
the Conley–Zehnder index of the cap classes of the orbit takes it.

Running the solution backwards, `γ' u = γ (θ - u)`, solves the equation of the field
`X' u = -X (θ - u)`. When the suspension of `X` is complete, the flow of `X'` is the flow of `X`
with reversed times, so the linearized flow along `γ'` satisfies `Φ'(t) ∘ Φ(θ) = Φ(θ - t)`
(`TauCeti.linearizedFlowAlong_comp_const_sub_apply`). Along the loop of the reflected orbit
`TauCeti.reflectOrbit` this reads `Φ'(t) ∘ Φ(1) = Φ(1 - t)`
(`TauCeti.orbitLinearizedFlow_reflectOrbit_apply`), the relation under which reflecting a capped
orbit negates its Conley–Zehnder index. Similarly, starting the solution at the time `θ`,
`γ' u = γ (u + θ)` solves the equation of the field `X' u = X (u + θ)`, and the linearized flow
along it satisfies `Φ'(t) ∘ Φ(θ) = Φ(t + θ)`
(`TauCeti.linearizedFlowAlong_comp_add_right_apply`).

## Main definitions

* `TauCeti.linearizedFlowAlong`: the linearized flow along a solution.
* `TauCeti.orbitLinearizedFlow`: the linearized flow along the loop of a contractible orbit.

## Main results

* `TauCeti.linearizedFlowAlong_apply`: it is the differential of the time map of the flow.
* `TauCeti.continuous_linearizedFlowAlong`: it is continuous as a family of tangent vectors.
* `TauCeti.isNondegenerateFixedPt_iff_linearizedFlowAlong`: nondegeneracy of a solution returning
  to its starting point, in terms of its linearized flow up to the return time.
* `TauCeti.continuous_orbitLinearizedFlow`,
  `TauCeti.isNondegenerateFixedPt_iff_orbitLinearizedFlow`: the same along the loop of an orbit.
* `TauCeti.linearizedFlowAlong_comp_add_right_apply`,
  `TauCeti.linearizedFlowAlong_add_period_apply`: the linearized flow along the solution started at
  another time, and over one more period of a periodic solution.
* `TauCeti.linearizedFlowAlong_comp_const_sub_apply`,
  `TauCeti.orbitLinearizedFlow_reflectOrbit_apply`: the linearized flow along the solution run
  backwards, and along the loop of the reflected orbit.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the linearized flow along a periodic orbit, whose
  Conley–Zehnder index grades the orbit).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] {X : ℝ → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  {γ : ℝ → M} (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))

/-- The **linearized flow along a solution** `γ` of a jointly `C¹` time-dependent field `X`: the
differential `dφ_{0,t}(γ 0) : T_(γ 0) M ≃ T_(γ t) M` of the time map of the flow from `0` to `t`,
which is a local diffeomorphism at `γ 0` carrying it to `γ t`. Tangent spaces of `M` are the model
space `E` by definition, so the differential, valued in the tangent space at `φ_{0,t}(γ 0)`, is
read in the tangent space at the same point `γ t`. -/
def linearizedFlowAlong (t : ℝ) : TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t) :=
  (isLocalDiffeomorphAt_timeDependentFlowOf le_rfl hX
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 t)).mfderivToContinuousLinearEquiv
    (by simp)

/-- The linearized flow along a solution is the differential of the time map of the flow. -/
@[simp]
theorem linearizedFlowAlong_apply (t : ℝ) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX hγ t v = mfderiv I I (timeDependentFlowOf X 0 t) (γ 0) v :=
  (rfl)

/-- The linearized flow along a solution starts at the identity. -/
theorem linearizedFlowAlong_zero (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX hγ 0 v = v := by
  rw [linearizedFlowAlong_apply, mfderiv_timeDependentFlowOf_self]
  exact ContinuousLinearMap.id_apply v

/-- **The linearized flow is continuous along the solution.** The tangent vector `Φ(t) v` at
`γ t` is a continuous function of the time `t` and the vector `v`. -/
theorem continuous_linearizedFlowAlong :
    Continuous fun q : ℝ × TangentSpace I (γ 0) ↦
      (⟨γ q.1, linearizedFlowAlong hX hγ q.1 q.2⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  have h := (contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod (m := 0) (by simp) hX q.2
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 q.1)).continuousAt
  refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  -- The flow carries `γ 0` to `γ t`, so the two tangent vectors have the same base point.
  rw [linearizedFlowAlong_apply, timeDependentFlowOf_eq_of_forall_hasMFDerivAt
    (fun _ ↦ hX.contMDiffAt) hγ 0 p.1]

/-- **Nondegeneracy of a returning solution through its linearized flow.** A solution `γ` that
returns to its starting point at time `T` (for instance a `T`-periodic solution) is nondegenerate,
in the sense that `γ 0` is a nondegenerate fixed point of the return map `φ_{0,T}`, exactly when the
linearized flow up to time `T` fixes no nonzero tangent vector. -/
theorem isNondegenerateFixedPt_iff_linearizedFlowAlong {T : ℝ} (hγT : γ T = γ 0) :
    IsNondegenerateFixedPt I (timeDependentFlowOf X 0 T) (γ 0) ↔
      ∀ v : TangentSpace I (γ 0), linearizedFlowAlong hX hγ T v = v → v = 0 := by
  have hfix : Function.IsFixedPt (timeDependentFlowOf X 0 T) (γ 0) :=
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 T).trans hγT
  simp only [isNondegenerateFixedPt_iff, hfix, mdifferentiableAt_timeDependentFlowOf hX
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 T), linearizedFlowAlong_apply,
    true_and]
  -- The two sides differ only in reading `dφ_{0,T}(γ 0) v` in `T_(γ 0) M` or in `T_(γ T) M`,
  -- both of which are the model space `E`.
  exact Iff.rfl

/-- **Restarting the flow at the time `θ`.** If `γ'` is a solution of `X'` starting at `γ θ`, and
the flow of `X'` from `0` to `t` is the flow of `X` from `θ` to `s`, then the linearized flow `Φ'`
along `γ'` composes with the linearized flow `Φ` along `γ` to `Φ'(t) (Φ(θ) v) = Φ(s) v`. -/
private theorem linearizedFlowAlong_linearizedFlowAlong_of_timeDependentFlowOf_eq
    {X' : ℝ → (x : M) → TangentSpace I x}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    {γ' : ℝ → M}
    (hγ' : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ' u ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (γ' u))))
    {θ s t : ℝ} (hpt : γ' 0 = γ θ)
    (hflow : timeDependentFlowOf X' 0 t = timeDependentFlowOf X θ s) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX' hγ' t (linearizedFlowAlong hX hγ θ v) =
      linearizedFlowAlong hX hγ s v := by
  have hθ : timeDependentFlowOf X 0 θ (γ 0) = γ θ :=
    timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 θ
  -- Unfold the three linearized flows to differentials of time maps (`linearizedFlowAlong_apply`,
  -- which holds by `rfl`). The inner vector lies in the tangent space at `γ θ` and the outer
  -- differential starts at `γ' 0`; the goal is well typed only because both tangent spaces
  -- are the model space `E`, so `rw`/`simp` with `linearizedFlowAlong_apply` reject it, and the
  -- differentials are read as maps of `E` here.
  change (mfderiv I I (timeDependentFlowOf X' 0 t) (γ' 0) : E →L[ℝ] E)
      (mfderiv I I (timeDependentFlowOf X 0 θ) (γ 0) v) =
    (mfderiv I I (timeDependentFlowOf X 0 s) (γ 0) : E →L[ℝ] E) v
  rw [hflow, mfderiv_timeDependentFlowOf_trans_of_mem (t := θ) (u := s) hX
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 θ)
    (hθ ▸ mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ θ s)]
  -- The flow of `X` carries `γ 0` to `γ θ`, the starting point of `γ'`.
  exact congrArg (fun y ↦ (mfderiv I I (timeDependentFlowOf X θ s) y : E →L[ℝ] E)
    (mfderiv I I (timeDependentFlowOf X 0 θ) (γ 0) v)) (hpt.trans hθ.symm)

/-- **The linearized flow along the solution run backwards.** If the suspension of `X` is complete,
`X'` is `X` run backwards from the time `θ`, `X' u = -X (θ - u)`, and `γ'` is the solution
`u ↦ γ (θ - u)` of `X'`, then the linearized flow `Φ'` along `γ'` is read off the linearized flow
`Φ` along `γ`: `Φ'(t) (Φ(θ) v) = Φ(θ - t) v`. Both sides are the differential at `γ 0` of the flow
of `X` from `0` to `θ - t`, the left side factored through the time `θ`. -/
theorem linearizedFlowAlong_comp_const_sub_apply
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    {X' : ℝ → (x : M) → TangentSpace I x}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    {θ : ℝ} (hX'X : ∀ u y, X' u y = -X (θ - u) y)
    (hγ' : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ γ (θ - u)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (γ (θ - u)))))
    (t : ℝ) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX' hγ' t (linearizedFlowAlong hX hγ θ v) =
      linearizedFlowAlong hX hγ (θ - t) v := by
  refine linearizedFlowAlong_linearizedFlowAlong_of_timeDependentFlowOf_eq hX hγ hX' hγ'
    (by rw [sub_zero]) ?_ v
  rw [timeDependentFlowOf_eq_timeDependentFlowOf_sub hcomplete hX hX' hX'X, sub_zero]

/-- **The linearized flow along the solution with its time origin moved.** If `X'` is `X` started at
the time `θ`, `X' u = X (u + θ)`, and `γ'` is the solution `u ↦ γ (u + θ)` of `X'`, then the
linearized flow `Φ'` along `γ'` is read off the linearized flow `Φ` along `γ`:
`Φ'(t) (Φ(θ) v) = Φ(t + θ) v`. Both sides are the differential at `γ 0` of the flow of `X` from `0`
to `t + θ`, the left side factored through the time `θ`. -/
theorem linearizedFlowAlong_comp_add_right_apply {X' : ℝ → (x : M) → TangentSpace I x}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    {θ : ℝ} (hX'X : ∀ u y, X' u y = X (u + θ) y) {γ' : ℝ → M} (hγ'γ : ∀ u, γ' u = γ (u + θ))
    (hγ' : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ' u ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (γ' u))))
    (t : ℝ) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX' hγ' t (linearizedFlowAlong hX hγ θ v) =
      linearizedFlowAlong hX hγ (t + θ) v := by
  refine linearizedFlowAlong_linearizedFlowAlong_of_timeDependentFlowOf_eq hX hγ hX' hγ'
    (by rw [hγ'γ, zero_add]) ?_ v
  obtain rfl : X' = fun u ↦ X (u + θ) := funext fun u ↦ funext (hX'X u)
  funext y
  rw [timeDependentFlowOf_comp_add_right hX, zero_add]

/-- **The linearized flow over one more period.** Along a `T`-periodic solution of a `T`-periodic
field, `Φ(t + T) = Φ(t) ∘ Φ(T)`. -/
theorem linearizedFlowAlong_add_period_apply {T : ℝ} (hT : Function.Periodic X T)
    (hγT : Function.Periodic γ T) (t : ℝ) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX hγ (t + T) v =
      linearizedFlowAlong hX hγ t (linearizedFlowAlong hX hγ T v) :=
  (linearizedFlowAlong_comp_add_right_apply hX hγ hX (fun u _ ↦ by rw [hT u])
    (fun u ↦ (hγT u).symm) hγ t v).symm

omit hγ

/-! ### The linearized flow along the loop of a contractible orbit -/

/-- The **linearized flow along the loop of a contractible `1`-periodic solution** `x`: the
linearized flow `Φ(t) : T_(x 0) M ≃ T_(x t) M` along `x` (`TauCeti.linearizedFlowAlong`), for the
times `t ∈ [0, 1]` that parametrize the loop `TauCeti.orbitLoop x`. Tangent spaces of `M` are the
model space `E` by definition, so it is read between the tangent spaces at the points of the loop.
-/
def orbitLinearizedFlow (x : contractiblePeriodicSolutions X 1) (t : unitInterval) :
    TangentSpace I (orbitLoop x 0) ≃L[ℝ] TangentSpace I (orbitLoop x t) :=
  linearizedFlowAlong hX
    (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1 t

/-- The linearized flow along the loop of an orbit is the differential of the time map of the
flow. -/
@[simp]
theorem orbitLinearizedFlow_apply (x : contractiblePeriodicSolutions X 1) (t : unitInterval)
    (v : TangentSpace I (orbitLoop x 0)) :
    orbitLinearizedFlow hX x t v = mfderiv I I (timeDependentFlowOf X 0 t) (x.val 0) v :=
  linearizedFlowAlong_apply hX _ t v

/-- The linearized flow along the loop of an orbit is the linearized flow along the orbit, at the
times of the unit interval. -/
theorem orbitLinearizedFlow_apply_eq_linearizedFlowAlong (x : contractiblePeriodicSolutions X 1)
    (hx : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I x.val u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (x.val u))))
    (t : unitInterval) (v : TangentSpace I (orbitLoop x 0)) :
    orbitLinearizedFlow hX x t v = linearizedFlowAlong hX hx t v :=
  (rfl)

/-- The linearized flow along the loop of an orbit starts at the identity. -/
theorem orbitLinearizedFlow_zero (x : contractiblePeriodicSolutions X 1)
    (v : TangentSpace I (orbitLoop x 0)) : orbitLinearizedFlow hX x 0 v = v :=
  linearizedFlowAlong_zero hX _ v

/-- **The linearized flow is continuous along the loop of an orbit.** The tangent vector `Φ(t) v`
at the point `t` of the loop of `x` is a continuous function of `t ∈ [0, 1]` and of `v`. -/
theorem continuous_orbitLinearizedFlow (x : contractiblePeriodicSolutions X 1) :
    Continuous fun q : unitInterval × TangentSpace I (orbitLoop x 0) ↦
      (⟨orbitLoop x q.1, orbitLinearizedFlow hX x q.1 q.2⟩ : TangentBundle I M) := by
  have hx := (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1
  refine ((continuous_linearizedFlowAlong hX hx).comp
    (continuous_subtypeVal.prodMap continuous_id)).congr fun q ↦ ?_
  -- The point `t` of the loop is `x t`; the tangent vectors over it are elements of `E`.
  have h : ∀ (b : M) (w : E), b = x.val q.1 →
      (⟨x.val q.1, w⟩ : TangentBundle I M) = ⟨b, w⟩ := by
    rintro _ _ rfl
    rfl
  exact h _ _ (orbitLoop_apply x q.1)

/-- **Nondegeneracy of a contractible orbit through its linearized flow.** A contractible
`1`-periodic solution `x` is nondegenerate, in the sense that `x 0` is a nondegenerate fixed point
of the return map `φ_{0,1}`, exactly when the linearized flow at the end of its loop fixes no
nonzero tangent vector. -/
theorem isNondegenerateFixedPt_iff_orbitLinearizedFlow (x : contractiblePeriodicSolutions X 1) :
    IsNondegenerateFixedPt I (timeDependentFlowOf X 0 1) (x.val 0) ↔
      ∀ v : TangentSpace I (orbitLoop x 0), orbitLinearizedFlow hX x 1 v = v → v = 0 :=
  isNondegenerateFixedPt_iff_linearizedFlowAlong hX _ <| by
    simpa using (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2 0

/-- **The linearized flow along the reflected orbit.** If the suspension of `X` is complete and
`X' t = -X (1 - t)`, the linearized flow `Φ'` along the loop of the reflected orbit
`TauCeti.reflectOrbit`, `t ↦ x (1 - t)`, is read off the linearized flow `Φ` along the loop of
`x`: `Φ'(t) ∘ Φ(1) = Φ(1 - t)`. This is the relation between the two families under which the
Conley–Zehnder indices of reflected caps are opposite
(`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_reflect`). -/
theorem orbitLinearizedFlow_reflectOrbit_apply
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    {X' : ℝ → (x : M) → TangentSpace I x}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    (hX'X : ∀ t y, X' t y = -X (1 - t) y) (x : contractiblePeriodicSolutions X 1)
    (t : unitInterval) (v : TangentSpace I (orbitLoop x 0)) :
    orbitLinearizedFlow hX' (reflectOrbit hX'X x) t (orbitLinearizedFlow hX x 1 v) =
      orbitLinearizedFlow hX x (unitInterval.symm t) v := by
  -- The reflected orbit is the solution `t ↦ x (1 - t)` of `X'`.
  have key : ∀ x' : contractiblePeriodicSolutions X' 1, x'.val = (fun t ↦ x.val (1 - t)) →
      orbitLinearizedFlow hX' x' t (orbitLinearizedFlow hX x 1 v) =
        orbitLinearizedFlow hX x (unitInterval.symm t) v := by
    rintro ⟨_, _⟩ rfl
    -- The time `unitInterval.symm t` of the loop is `1 - t`.
    rw [orbitLinearizedFlow_apply hX x (unitInterval.symm t) v, unitInterval.coe_symm_eq]
    -- `orbitLinearizedFlow` is by definition `linearizedFlowAlong` along the orbit, whose loop
    -- starts at `x 0`, and `linearizedFlowAlong_apply` holds by `rfl`.
    exact linearizedFlowAlong_comp_const_sub_apply hX _ hcomplete hX' hX'X _ t v
  exact key _ (funext (reflectOrbit_apply hX'X x))

end TauCeti

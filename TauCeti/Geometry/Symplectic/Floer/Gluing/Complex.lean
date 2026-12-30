/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Gluing.Differential
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Confinement
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.PeriodicOrbit

/-!
# The Floer complex of a Hamiltonian quadratic at infinity

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `H` be a Hamiltonian which is `a ‖x‖² + b(t)` outside the ball of radius
`R`, with a slope `a` that is not an integer multiple of `π`. Let `J` be a family of compatible
almost complex structures of contact type outside this ball. Then all one-periodic orbits of `H` and
all connecting trajectories between them lie in the ball. So the Floer complex can be formed from
*all* orbits and *all* trajectories in `F`: the set `K` in which the orbits and trajectories of
`TauCeti.SymplecticForm.floerComplex` are counted may be all of `F`, or any other set containing the
ball, and the complex does not depend on it.

For every set `K` containing the ball, this file proves:

* there are finitely many one-periodic orbits, if they are nondegenerate
  (`TauCeti.SymplecticForm.finite_periodicOrbitsIn_of_eq_mul_norm_sq_add`);
* the Floer matrix of `K` squares to zero, if the trajectories are regular
  (`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero_of_closedBall_subset`);
* its Floer complex is that of the ball, by the isomorphism sending each orbit to itself
  (`TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset`);
* its differential strictly raises the action
  (`TauCeti.SymplecticForm.hamiltonianAction_lt_of_floerMatrix_ne_zero_of_closedBall_subset`), so
  the orbits `x` with `-A_H(x) < b` span a subcomplex, whose quotient is the complex of the other
  orbits (`TauCeti.SymplecticForm.actionShortComplex_floerTwistingCocycle_shortExact`), for
  coefficients in any differential graded module.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2 and Theorem 3.5.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3, on Hamiltonians linear at infinity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
-/

public section

open Function Metric Set
open scoped ENNReal InnerProductSpace NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F} {K : Set F}
  {R a : ℝ} {b : ℝ → ℝ} (hR : 0 ≤ R) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hHR : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t)
  (hK : closedBall 0 R ⊆ K)

/-! ### The orbits -/

section Orbits

include hR hω ha hHR hK

/-- For a Hamiltonian which is `a ‖x‖² + b(t)` outside the ball of radius `R`, with `a` not an
integer multiple of `π`, the one-periodic orbits in the ball are those in any set `K` containing the
ball. -/
noncomputable def periodicOrbitsInClosedBallEquiv :
    ω.periodicOrbitsIn H (closedBall 0 R) ≃ ω.periodicOrbitsIn H K :=
  letI : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  Set.equivOfEq (periodicOrbitsIn_eq_of_closedBall_subset (ω.apply_ofComplexModule_eq_inner hω) hR
    ha hHR hK).symm

@[simp]
theorem coe_periodicOrbitsInClosedBallEquiv (x : ω.periodicOrbitsIn H (closedBall 0 R)) :
    (periodicOrbitsInClosedBallEquiv hR hω ha hHR hK x : ℝ → F) = x :=
  (rfl)

@[simp]
theorem coe_periodicOrbitsInClosedBallEquiv_symm (x : ω.periodicOrbitsIn H K) :
    ((periodicOrbitsInClosedBallEquiv hR hω ha hHR hK).symm x : ℝ → F) = x :=
  (rfl)

/-- An orbit has the same degree as an orbit in the ball and in `K`. -/
@[simp]
theorem floerDegree_periodicOrbitsInClosedBallEquiv (hH : ContDiff ℝ 2 (uncurry H))
    (x : ω.periodicOrbitsIn H (closedBall 0 R)) :
    floerDegree hH (periodicOrbitsInClosedBallEquiv hR hω ha hHR hK x) = floerDegree hH x := by
  simp only [floerDegree_def, coe_periodicOrbitsInClosedBallEquiv]

omit hK in
/-- **Finitely many orbits.** A Hamiltonian which is `a ‖x‖² + b(t)` outside a ball, with `a` not an
integer multiple of `π`, whose one-periodic orbits are nondegenerate has finitely many one-periodic
orbits, in any set `K`. -/
theorem finite_periodicOrbitsIn_of_eq_mul_norm_sq_add {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0)) :
    (ω.periodicOrbitsIn H K).Finite := by
  have : Finite (ω.periodicOrbitsIn H (closedBall 0 R)) :=
    ω.finite_periodicOrbitsIn hL (isCompact_closedBall 0 R) fun x hx hx' _ ↦ hnd x hx hx'
  have : Finite (ω.periodicOrbitsIn H univ) :=
    .of_equiv _ (periodicOrbitsInClosedBallEquiv hR hω ha hHR (subset_univ _))
  exact (toFinite _).subset (periodicOrbitsIn_mono (subset_univ K))

end Orbits

/-! ### The Floer matrix -/

section Matrix

variable (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJc : ∀ t x, ω.Compatible (J t x))
  (hJx : ∀ t x, R < ‖x‖ → ∀ v, (inner ℂ x (J t x v)).re = -ω x v)
  {hH₂ : ContDiff ℝ 2 (uncurry H)}

include hR hω ha hHR hK hJ hJc hJx

/-- The Floer matrix of the ball is that of every set `K` containing the ball. -/
theorem floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv :
    (ω.floerMatrix J K hH₂).submatrix (periodicOrbitsInClosedBallEquiv hR hω ha hHR hK)
        (periodicOrbitsInClosedBallEquiv hR hω ha hHR hK) =
      ω.floerMatrix J (closedBall 0 R) hH₂ := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  rw [← floerMatrix_submatrix_inclusion (a := fun _ ↦ a) hHR
    (fun t ↦ hJ.comp (contDiff_prodMk_right t))
    (fun t x hx v ↦ (real_inner_eq_re_inner ℂ _ _).trans (hJx t x hx v))
    (fun t x _ ↦ (hJc t x).symplecticForm_apply_apply_self_nonneg) hK]
  rfl

/-- **The Floer differential raises the action.** For a Hamiltonian which is `a ‖x‖² + b(t)` outside
the ball of radius `R`, with `a` not an integer multiple of `π`, and compatible almost complex
structures of contact type there, a nonzero entry of the Floer matrix of a set `K` containing the
ball raises the action. The set `K` need not be compact; it can be all of `F`. -/
theorem hamiltonianAction_lt_of_floerMatrix_ne_zero_of_closedBall_subset (hHper : Periodic H 1)
    {x y : ω.periodicOrbitsIn H K} (h : ω.floerMatrix J K hH₂ x y ≠ 0) :
    ω.hamiltonianAction H x < ω.hamiltonianAction H y := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  let e := periodicOrbitsInClosedBallEquiv hR hω ha hHR hK
  have h' : ω.floerMatrix J (closedBall 0 R) hH₂ (e.symm x) (e.symm y) ≠ 0 := by
    rwa [← floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv hR hω ha hHR hK hJ hJc hJx,
      Matrix.submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]
  exact hamiltonianAction_lt_of_floerMatrix_ne_zero hHper (hJ.of_le (by simp))
    (isCompact_closedBall 0 R) (fun t x _ ↦ (hJc t x).tames) h'

variable {L : ℝ≥0} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The mod-two Floer differential on all orbits squares to zero.** Let `H` and `J` be smooth and
one-periodic in time, with `J` compatible with `ω = Im ⟪·, ·⟫`, with a globally Lipschitz suspended
Hamiltonian vector field and with nondegenerate one-periodic orbits. Suppose that, for `‖x‖ > R`,
one has `H_t(x) = a ‖x‖² + b(t)`, where `a` is not an integer multiple of `π`, and `J_t` is of
contact type, `Re ⟪x, J_t(x) v⟫ = -ω(x, v)`. Suppose that the connecting trajectories in `F` are
regular: their linearized operators are onto on `W^{1,2}` if they are nonstationary, and, for some
`2 < q < ∞` and between different orbits whose degrees increase by at most two, onto on `W^{1,q}`
with kernels whose dimension is the difference of the degrees. Then the Floer matrix of every set
`K` containing the closed ball of radius `R` squares to zero. For `K = F` it counts all connecting
trajectories between all one-periodic orbits. -/
theorem floerMatrix_mul_self_eq_zero_of_closedBall_subset (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1) (hJper : Periodic J 1)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg₂ : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J univ y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hreg : ∀ y₀ y₁ : ω.periodicOrbitsIn H univ, y₀ ≠ y₁ →
      floerDegree hH₂ y₁ ≤ floerDegree hH₂ y₀ + 2 →
      ∀ v, ω.IsConnectingTrajectory H J univ y₀ y₁ v →
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) v) ∧
        (Module.finrank ℝ (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) v).ker : ℤ) = floerDegree hH₂ y₁ - floerDegree hH₂ y₀)
    [Fintype (ω.periodicOrbitsIn H K)] :
    ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0 := by
  classical
  -- The orbits and the matrix of `K` are those of the ball, and so are those of the ball of radius
  -- `R + 1`, whose matrix squares to zero.
  let e := periodicOrbitsInClosedBallEquiv hR hω ha hHR hK
  let e' := periodicOrbitsInClosedBallEquiv hR hω ha hHR
    (closedBall_subset_closedBall (lt_add_one R).le)
  let i (y : ω.periodicOrbitsIn H (closedBall 0 (R + 1))) : ω.periodicOrbitsIn H univ :=
    inclusion (periodicOrbitsIn_mono (subset_univ _)) y
  have hi (y) : floerDegree hH₂ (i y) = floerDegree hH₂ y := by
    simp only [floerDegree_def, i]
  let : Fintype (ω.periodicOrbitsIn H (closedBall 0 (R + 1))) := .ofEquiv _ (e.symm.trans e')
  have h0 : ω.floerMatrix J (closedBall 0 (R + 1)) hH₂ *
      ω.floerMatrix J (closedBall 0 (R + 1)) hH₂ = 0 :=
    floerMatrix_closedBall_mul_self_eq_zero hR (lt_add_one R) hq hqt hω hH hHper hJ hJper hJc hL ha
      hHR hJx hnd (fun y₀ y₁ v hv ↦ hreg₂ y₀ y₁ v (hv.mono (subset_univ _)))
      fun y₀ y₁ hne hdeg v hv ↦ by
        have h := hreg (i y₀) (i y₁) ((inclusion_injective _).ne hne) (by rwa [hi, hi]) v
          (hv.mono (subset_univ _))
        rwa [hi, hi] at h
  have hM : ω.floerMatrix J K hH₂ = (ω.floerMatrix J (closedBall 0 (R + 1)) hH₂).submatrix
      (e.symm.trans e') (e.symm.trans e') := by
    have h := (floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv hR hω ha hHR hK hJ hJc hJx
      (hH₂ := hH₂)).trans (floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv hR hω ha hHR
        (closedBall_subset_closedBall (lt_add_one R).le) hJ hJc hJx).symm
    ext x y
    simpa [e] using congrFun₂ h (e.symm x) (e.symm y)
  rw [hM, Matrix.submatrix_mul_equiv, h0, Matrix.submatrix_zero, Pi.zero_apply, Pi.zero_apply]

end Matrix

/-! ### The Floer complex -/

section Complex

variable (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJc : ∀ t x, ω.Compatible (J t x))
  (hJx : ∀ t x, R < ‖x‖ → ∀ v, (inner ℂ x (J t x v)).re = -ω x v)
  {hH₂ : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H (closedBall 0 R))]
  [Fintype (ω.periodicOrbitsIn H K)]
  {hsq₀ : ω.floerMatrix J (closedBall 0 R) hH₂ * ω.floerMatrix J (closedBall 0 R) hH₂ = 0}
  {hsq : ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0}

/-- **The Floer complex does not depend on the set `K`.** For a Hamiltonian which is
`a ‖x‖² + b(t)` outside the ball of radius `R`, with `a` not an integer multiple of `π`, and
compatible almost complex structures of contact type there, the Floer complex of the ball is
isomorphic to that of every set `K` containing the ball, by the isomorphism sending each orbit to
itself (`TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset_hom_f_basis`). -/
noncomputable def floerComplexIsoOfClosedBallSubset :
    ω.floerComplex J (closedBall 0 R) hH₂ hsq₀ ≅ ω.floerComplex J K hH₂ hsq :=
  ω.floerComplexIsoOfEquiv J _ hH₂ hsq₀ (periodicOrbitsInClosedBallEquiv hR hω ha hHR hK)
    (floerDegree_periodicOrbitsInClosedBallEquiv hR hω ha hHR hK hH₂)
    (floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv hR hω ha hHR hK hJ hJc hJx)

/-- The isomorphism `TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset` sends each orbit in
the ball to the same orbit in `K`. -/
@[simp]
theorem floerComplexIsoOfClosedBallSubset_hom_f_basis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H (closedBall 0 R) // floerDegree hH₂ x = n}) :
    ((floerComplexIsoOfClosedBallSubset hR hω ha hHR hK hJ hJc hJx (hsq₀ := hsq₀)
        (hsq := hsq)).hom.f n).hom (ω.floerComplexBasis J (closedBall 0 R) hH₂ hsq₀ n x) =
      ω.floerComplexBasis J K hH₂ hsq n ⟨periodicOrbitsInClosedBallEquiv hR hω ha hHR hK x,
        (floerDegree_periodicOrbitsInClosedBallEquiv hR hω ha hHR hK hH₂ x).trans x.property⟩ :=
  ω.floerComplexIsoOfEquiv_hom_f_basis J _ hH₂ hsq₀ _ _ _ n x

end Complex

/-! ### The action filtration -/

section Action

universe uA uM

variable {A : Type uA} {M : Type uM} [Ring A] [Algebra (ZMod 2) A] [AddCommGroup M]
  [Module (ZMod 2) M] [Module Aᵐᵒᵖ M] [IsScalarTower (ZMod 2) Aᵐᵒᵖ M]
  [SMulCommClass (ZMod 2) Aᵐᵒᵖ M] {𝒜 : ℤ → Submodule (ZMod 2) A} [GradedAlgebra 𝒜]
  {d : A →ₗ[ZMod 2] A} {h : IsDGAlgebra 𝒜 d} {ℳ : ℤ → Submodule (ZMod 2) M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[ZMod 2] M}

/-- **The action filtration of the Floer complex.** For a Hamiltonian which is `a ‖x‖² + b(t)`
outside the ball of radius `R`, with `a` not an integer multiple of `π`, and compatible almost
complex structures of contact type there, let `K` be a set containing the ball, for instance all of
`F`. For every `c`, the Floer complex with coefficients in a differential graded module `M`,
restricted to the orbits `x` in `K` with `-A_H(x) < c`, is a subcomplex of the Floer complex, whose
quotient is the complex of the orbits with `-A_H(x) ≥ c`. -/
theorem actionShortComplex_floerTwistingCocycle_shortExact (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ t x, ω.Compatible (J t x))
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, (inner ℂ x (J t x v)).re = -ω x v)
    {hH₂ : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H K)]
    [DecidableEq (ω.periodicOrbitsIn H K)]
    (hsq : ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0) (hM : IsDGRightModule h ℳ dM)
    (c : ℝ) :
    ((floerTwistingCocycle J K hH₂ h hsq).actionShortComplex
      (act := fun x ↦ -ω.hamiltonianAction H x)
      (floerTwistingCocycle_m_eq_zero_of_neg_hamiltonianAction_lt fun _ _ ↦
        hamiltonianAction_lt_of_floerMatrix_ne_zero_of_closedBall_subset hR hω ha hHR hK hJ hJc hJx
          hHper) hM c).ShortExact :=
  TwistingCocycle.actionShortComplex_shortExact ..

end Action

end TauCeti.SymplecticForm

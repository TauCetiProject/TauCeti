/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Confinement

/-!
# The Floer complex of a Hamiltonian quadratic at infinity

Let `V` be a finite-dimensional real inner product space with a symplectic form `ω` such that
`ω(v, J₀ w) = ⟪v, w⟫` for an almost complex structure `J₀`, for instance a complex inner product
space with `ω = Im ⟪·, ·⟫` and `J₀` the multiplication by `i`. Let `H` be a Hamiltonian which is
`a ‖x‖² + b(t)` outside the ball of radius `R`, with a slope `a` that is not an integer multiple of
`π`, and let `J` be a family of almost complex structures which outside this ball are of contact
type and satisfy `ω(v, J v) ≥ 0`. Then all one-periodic orbits of `H` and all connecting
trajectories between them lie in the ball. So the
Floer complex can be formed from *all* orbits and *all* trajectories in `V`: the set `K` in which
the orbits and trajectories of `TauCeti.SymplecticForm.floerComplex` are counted may be all of `V`,
or any other set containing the ball, and the complex does not depend on it.

For every set `K` containing the ball, this file proves:

* its Floer complex is that of the ball, by the isomorphism sending each orbit to itself
  (`TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset`);
* if moreover `H` is one-periodic in time and `J` is tamed by `ω` everywhere, the orbits `x` with
  `-A_H(x) < c` span a subcomplex, whose quotient is the complex of the other orbits
  (`TauCeti.SymplecticForm.actionShortComplex_floerTwistingCocycle_shortExact`), for coefficients
  in any differential graded module, since then the differential strictly raises the action
  (`TauCeti.SymplecticForm.hamiltonianAction_lt_of_floerMatrix_ne_zero_of_closedBall_subset`).

If the one-periodic orbits are nondegenerate and the suspended Hamiltonian vector field is globally
Lipschitz, there are finitely many of them, by
`TauCeti.SymplecticForm.finite_periodicOrbitsIn_of_eq_mul_norm_sq_add`. That the Floer matrix
squares to zero for regular data is
`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero_of_closedBall_subset`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3, on Hamiltonians linear at infinity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
-/

public section

open Function Metric Set
open scoped RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V} {H : ℝ → V → ℝ}
  {J : ℝ → V → AlmostComplexStructure V} {K : Set V} {R a : ℝ} {b : ℝ → ℝ}
  (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hR : 0 ≤ R) (ha : ∀ k : ℤ, a ≠ k * Real.pi)
  (hHR : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t) (hK : closedBall 0 R ⊆ K)

/-! ### The Floer complex -/

section Complex

variable (hJ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap)
  (hJx : ∀ t x, R < ‖x‖ → ∀ v, ⟪x, J t x v⟫ = -ω x v)
  (hJt : ∀ t x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J t x v))
  {hH₂ : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H (closedBall 0 R))]
  [Fintype (ω.periodicOrbitsIn H K)]
  {hsq₀ : ω.floerMatrix J (closedBall 0 R) hH₂ * ω.floerMatrix J (closedBall 0 R) hH₂ = 0}
  {hsq : ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0}

/-- **The Floer complex does not depend on the set `K`.** Let `ω(v, J₀ w) = ⟪v, w⟫` for an almost
complex structure `J₀`. For a Hamiltonian which is `a ‖x‖² + b(t)` outside the ball of radius `R`,
with `a` not an integer multiple of `π`, and almost complex structures of contact type with
`ω(v, J v) ≥ 0` there, the Floer complex of the ball is isomorphic to that of every set `K`
containing the ball, by the isomorphism sending each orbit to itself
(`TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset_hom_f_basis`,
`TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset_inv_f_basis`). -/
noncomputable def floerComplexIsoOfClosedBallSubset :
    ω.floerComplex J (closedBall 0 R) hH₂ hsq₀ ≅ ω.floerComplex J K hH₂ hsq :=
  ω.floerComplexIsoOfEquiv J _ hH₂ hsq₀ (periodicOrbitsInClosedBallEquiv hg hR ha hHR hK)
    (floerDegree_periodicOrbitsInClosedBallEquiv hg hR ha hHR hK hH₂)
    (floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv hg hR ha hHR hK hJ hJx hJt)

/-- The isomorphism `TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset` sends each orbit in
the ball to the same orbit in `K`. -/
@[simp]
theorem floerComplexIsoOfClosedBallSubset_hom_f_basis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H (closedBall 0 R) // floerDegree hH₂ x = n}) :
    ((floerComplexIsoOfClosedBallSubset hg hR ha hHR hK hJ hJx hJt (hsq₀ := hsq₀)
        (hsq := hsq)).hom.f n).hom (ω.floerComplexBasis J (closedBall 0 R) hH₂ hsq₀ n x) =
      ω.floerComplexBasis J K hH₂ hsq n ⟨periodicOrbitsInClosedBallEquiv hg hR ha hHR hK x,
        (floerDegree_periodicOrbitsInClosedBallEquiv hg hR ha hHR hK hH₂ x).trans x.property⟩ :=
  ω.floerComplexIsoOfEquiv_hom_f_basis J _ hH₂ hsq₀ _ _ _ n x

/-- The inverse of `TauCeti.SymplecticForm.floerComplexIsoOfClosedBallSubset` sends each orbit in
`K` to the same orbit in the ball. -/
@[simp]
theorem floerComplexIsoOfClosedBallSubset_inv_f_basis (n : ℤ)
    (y : {y : ω.periodicOrbitsIn H K // floerDegree hH₂ y = n}) :
    ((floerComplexIsoOfClosedBallSubset hg hR ha hHR hK hJ hJx hJt (hsq₀ := hsq₀)
        (hsq := hsq)).inv.f n).hom (ω.floerComplexBasis J K hH₂ hsq n y) =
      ω.floerComplexBasis J (closedBall 0 R) hH₂ hsq₀ n
        ⟨(periodicOrbitsInClosedBallEquiv hg hR ha hHR hK).symm y,
          (floerDegree_periodicOrbitsInClosedBallEquiv hg hR ha hHR hK hH₂ _).symm.trans
            ((congrArg _ ((periodicOrbitsInClosedBallEquiv hg hR ha hHR hK).apply_symm_apply
              y)).trans y.property)⟩ :=
  ω.floerComplexIsoOfEquiv_inv_f_basis J _ hH₂ hsq₀ _ _ _ n y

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

/-- **The action filtration of the Floer complex.** Let `ω(v, J₀ w) = ⟪v, w⟫` for an almost complex
structure `J₀`. For a Hamiltonian which is one-periodic in time and `a ‖x‖² + b(t)` outside the ball
of radius `R`, with `a` not an integer multiple of `π`, and almost complex structures tamed by `ω`
and of contact type outside the ball, let `K` be a set containing the ball, for instance all of
`V`. For every `c`, the Floer complex with coefficients in a differential graded module `M`,
restricted to the orbits `x` in `K` with `-A_H(x) < c`, is a subcomplex of the Floer complex, whose
quotient is the complex of the orbits with `-A_H(x) ≥ c`. -/
theorem actionShortComplex_floerTwistingCocycle_shortExact (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, ⟪x, J t x v⟫ = -ω x v) (hJt : ∀ t x, ω.Tames (J t x))
    {hH₂ : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H K)]
    [DecidableEq (ω.periodicOrbitsIn H K)]
    (hsq : ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0) (hM : IsDGRightModule h ℳ dM)
    (c : ℝ) :
    ((floerTwistingCocycle J K hH₂ h hsq).actionShortComplex
      (act := fun x ↦ -ω.hamiltonianAction H x)
      (floerTwistingCocycle_m_eq_zero_of_neg_hamiltonianAction_lt fun _ _ ↦
        hamiltonianAction_lt_of_floerMatrix_ne_zero_of_closedBall_subset hg hR ha hHR hK hHper hJ
          hJx hJt) hM c).ShortExact :=
  TwistingCocycle.actionShortComplex_shortExact ..

end Action

end TauCeti.SymplecticForm

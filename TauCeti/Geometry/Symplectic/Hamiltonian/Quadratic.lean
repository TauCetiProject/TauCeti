/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SkewAdjoint
public import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Prod.Basic

/-!
# Quadratic Hamiltonians and the symplectic Lie algebra

Let `(V, ω)` be a finite-dimensional real symplectic vector space. A quadratic form `Q` on `V`,
viewed as a Hamiltonian, has a linear Hamiltonian vector field: with the convention
`ι_{X_H} ω = dH` and `dQ_v = polar Q v`, it is `v ↦ A_Q v` for the endomorphism `A_Q`
(`TauCeti.SymplecticForm.hamiltonianEnd ω Q`) characterized by

`ω (A_Q v) w = polar Q v w`.

Since `polar Q` is symmetric and `ω` is alternating, `A_Q` is skew-adjoint for `ω`, that is it
lies in the symplectic Lie algebra `sp(V, ω)`, Mathlib's `skewAdjointLieSubalgebra ω`. Conversely
every skew-adjoint `A` is `A_Q` for the quadratic form `v ↦ ω (A v) v / 2`, the component `μ_A` of
the moment map of the linear action of `sp(V, ω)` (`TauCeti.SymplecticForm.linearMomentMap`).
This identifies quadratic forms with `sp(V, ω)` (`TauCeti.SymplecticForm.hamiltonianEndEquiv`).

Under this identification the Poisson bracket of quadratic Hamiltonians,
`{Q, R}(v) = ω (A_Q v) (A_R v)` (`TauCeti.SymplecticForm.quadraticPoissonBracket`), becomes the
commutator: `A_{Q, R} = ⁅A_Q, A_R⁆`. In particular two quadratic Hamiltonians Poisson-commute
exactly when their Hamiltonian endomorphisms commute.

For a `C²` Hamiltonian `H`, the linearization of its Hamiltonian vector field at any point is the
Hamiltonian endomorphism of its quadratic Taylor term `½ Hess H`. If two `C²` functions `F`, `G`
are critical at `x` and Poisson-commute on a neighbourhood of `x`, then the quadratic Hamiltonians
`½ Hess F` and `½ Hess G` Poisson-commute, so the linearizations of `X_F` and `X_G` at `x`
commute. Thus, at a common critical point of a family of pairwise Poisson-commuting functions, the
Hamiltonian endomorphisms of their Hessians pairwise commute in `sp(V, ω)`. This is the linear
data on which Williamson's classification of nondegenerate critical points of integrable systems
operates.

On a direct sum `(V₁ × V₂, ω₁ ⊕ ω₂)` the direct sum `Q₁ ⊕ Q₂` of quadratic forms has Hamiltonian
endomorphism `A_{Q₁} × A_{Q₂}`, and the Poisson bracket is computed summandwise. Conversely, a
quadratic form whose Hamiltonian endomorphism preserves both summands is a direct sum.

## Main definitions

* `TauCeti.SymplecticForm.hamiltonianEnd ω`: the linear map `Q ↦ A_Q` from quadratic forms to
  endomorphisms.
* `TauCeti.SymplecticForm.hamiltonianEndEquiv ω`: the linear equivalence between quadratic forms
  and `sp(V, ω)`.
* `TauCeti.SymplecticForm.quadraticPoissonBracket ω Q R`: the Poisson bracket of two quadratic
  forms, as a quadratic form.

## Main results

* `TauCeti.SymplecticForm.apply_hamiltonianEnd`, `TauCeti.SymplecticForm.eq_hamiltonianEnd_iff`:
  the characterizing identity `ω (A_Q v) w = polar Q v w`.
* `TauCeti.SymplecticForm.hamiltonianEnd_apply_eq_of_basis`: it suffices to test the
  characterizing identity on a basis.
* `TauCeti.SymplecticForm.hamiltonianEnd_mem_skewAdjointLieSubalgebra`: `A_Q ∈ sp(V, ω)`.
* `TauCeti.SymplecticForm.ker_hamiltonianEnd`: the kernel of `A_Q` is the radical of `Q`.
* `TauCeti.SymplecticForm.hamiltonianEndEquiv_symm_apply_apply`: the inverse equivalence sends `A`
  to the linear moment map component `μ_A`.
* `TauCeti.SymplecticForm.hamiltonianEnd_quadraticPoissonBracket`: `A_{Q, R} = ⁅A_Q, A_R⁆`.
* `TauCeti.SymplecticForm.quadraticPoissonBracket_eq_zero_iff`: `{Q, R} = 0` exactly when `A_Q`
  and `A_R` commute.
* `TauCeti.SymplecticForm.commute_hamiltonianEnd_of_mem_span`,
  `TauCeti.SymplecticForm.hamiltonianEnd_apply_mem_of_mem_span`: an endomorphism commuting with,
  or a subspace preserved by, the Hamiltonian endomorphisms of a family does so for every form in
  its span.
* `TauCeti.SymplecticForm.polar_hamiltonianEnd_apply_of_quadraticPoissonBracket_eq_zero`: if
  `{R, P} = 0` then `A_P` is skew for the polar form of `R`.
* `TauCeti.SymplecticForm.hamiltonianEnd_prod`,
  `TauCeti.SymplecticForm.quadraticPoissonBracket_prod`: `A_{Q₁ ⊕ Q₂} = A_{Q₁} × A_{Q₂}` and
  `{Q₁ ⊕ Q₂, R₁ ⊕ R₂} = {Q₁, R₁} ⊕ {Q₂, R₂}` for the direct-sum symplectic form.
* `TauCeti.SymplecticForm.exists_eq_prod_of_hamiltonianEnd_eq_prodMap`: a quadratic form on
  `V₁ × V₂` whose Hamiltonian endomorphism is a product `a × b` is a direct sum `R₁ ⊕ R₂` with
  `A_{R₁} = a` and `A_{R₂} = b`.
* `TauCeti.SymplecticForm.hamiltonianVectorField_quadraticForm`,
  `TauCeti.SymplecticForm.poissonBracket_quadraticForm`: the Hamiltonian vector field of `Q` is
  `A_Q`, and the Poisson bracket of the functions `Q` and `R` is `{Q, R}`.
* `TauCeti.hessianQuadraticForm_quadraticForm`: the Hessian of `Q` is `2 Q` at every point.
* `TauCeti.span_range_hessianQuadraticForm_comp_quadraticForm`: the Hessians of the functions
  `ℓ ∘ Q` span the line of `Q`.
* `TauCeti.SymplecticForm.fderiv_hamiltonianVectorField`: the linearization of `X_H` at `x` is
  `A_{½ Hess H(x)}`.
* `TauCeti.SymplecticForm.commute_fderiv_hamiltonianVectorField`: at a common critical point of
  two functions which Poisson-commute near it, the linearizations of their Hamiltonian vector
  fields commute.
* `TauCeti.SymplecticForm.polar_hessianQuadraticForm_hamiltonianVectorField_eq_zero`: at a
  critical point of `f`, the Hamiltonian vector of a function Poisson-commuting with `f` near the
  point lies in the radical of the Hessian of `f`.

## References

* J. Williamson, *On the algebraic problem concerning the normal forms of linear dynamical
  systems*, American Journal of Mathematics 58 (1936), 141–163.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 6 (quadratic Hamiltonians and `sp(2n)`).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.1 (the Lie algebra of the linear symplectic group).
-/

public section

noncomputable section

open Filter Topology

-- `sp(V, ω)` is a Lie subalgebra of `Module.End ℝ V` for the commutator bracket, as in Mathlib's
-- `Mathlib.Algebra.Lie.SkewAdjoint`.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.SymplecticForm

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- The **Hamiltonian endomorphism** `A_Q` of a quadratic form `Q`, the unique endomorphism with
`ω (A_Q v) w = polar Q v w`. Viewing `Q` as a Hamiltonian, `A_Q` is its Hamiltonian vector
field, under the convention `ι_{X_H} ω = dH`. -/
def hamiltonianEnd : QuadraticForm ℝ V →ₗ[ℝ] Module.End ℝ V where
  toFun Q := LinearMap.BilinForm.symmCompOfNondegenerate (QuadraticMap.polarBilin Q) ω.toBilinForm
    ω.nondegenerate
  map_add' Q R := LinearMap.ext fun v ↦ ω.eq_of_forall_apply_eq fun w ↦ by
    simp [QuadraticMap.polar_add]
  map_smul' c Q := LinearMap.ext fun v ↦ ω.eq_of_forall_apply_eq fun w ↦ by
    simp [QuadraticMap.polar_smul]

/-- The characterizing identity `ω (A_Q v) w = polar Q v w` of the Hamiltonian endomorphism. -/
@[simp]
theorem apply_hamiltonianEnd (Q : QuadraticForm ℝ V) (v w : V) :
    ω (ω.hamiltonianEnd Q v) w = QuadraticMap.polar Q v w :=
  LinearMap.BilinForm.symmCompOfNondegenerate_left_apply (QuadraticMap.polarBilin Q)
    ω.nondegenerate w v

/-- The Hamiltonian endomorphism of `Q` is the only endomorphism `A` with
`ω (A v) w = polar Q v w`. -/
theorem eq_hamiltonianEnd_iff {Q : QuadraticForm ℝ V} {A : Module.End ℝ V} :
    A = ω.hamiltonianEnd Q ↔ ∀ v w, ω (A v) w = QuadraticMap.polar Q v w := by
  refine ⟨fun h v w ↦ h ▸ ω.apply_hamiltonianEnd Q v w,
    fun h ↦ LinearMap.ext fun v ↦ ω.eq_of_forall_apply_eq fun w ↦ ?_⟩
  rw [h, apply_hamiltonianEnd]

/-- The Hamiltonian endomorphism of `Q` sends `u` to `z` as soon as `ω z` and `polar Q u` agree
on a basis. -/
theorem hamiltonianEnd_apply_eq_of_basis {ι : Type*} (b : Module.Basis ι ℝ V)
    {Q : QuadraticForm ℝ V} {u z : V} (h : ∀ c, ω z (b c) = QuadraticMap.polar Q u (b c)) :
    ω.hamiltonianEnd Q u = z := by
  have hzero : ω.toBilinForm (ω.hamiltonianEnd Q u - z) = 0 := b.ext fun c ↦ by
    rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero]
    exact (ω.apply_hamiltonianEnd Q u (b c)).trans (h c).symm
  exact sub_eq_zero.1 (ω.nondegenerate.1 _ fun w ↦ by rw [hzero, LinearMap.zero_apply])

/-- Pairing on the right: `ω v (A_Q w) = -polar Q v w`. -/
@[simp]
theorem apply_hamiltonianEnd_right (Q : QuadraticForm ℝ V) (v w : V) :
    ω v (ω.hamiltonianEnd Q w) = -QuadraticMap.polar Q v w := by
  rw [← ω.neg_eq, apply_hamiltonianEnd, QuadraticMap.polar_comm]

/-- The Hamiltonian endomorphism of a quadratic form is skew-adjoint for `ω`: it lies in the
symplectic Lie algebra `sp(V, ω)`. -/
theorem hamiltonianEnd_mem_skewAdjointLieSubalgebra (Q : QuadraticForm ℝ V) :
    ω.hamiltonianEnd Q ∈ skewAdjointLieSubalgebra ω.toBilinForm := by
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun v w ↦ ?_
  have h₁ := ω.apply_hamiltonianEnd Q v w
  have h₂ := ω.apply_hamiltonianEnd_right Q v w
  beta_reduce at h₁ h₂ ⊢
  rw [Pi.neg_apply, map_neg, h₁, h₂, neg_neg]

/-- The Hamiltonian endomorphism of `Q` vanishes only for `Q = 0`. -/
theorem hamiltonianEnd_injective : Function.Injective ω.hamiltonianEnd := by
  refine (injective_iff_map_eq_zero _).2 fun Q hQ ↦ QuadraticMap.ext fun v ↦ ?_
  have h := ω.apply_hamiltonianEnd Q v v
  rw [hQ, LinearMap.zero_apply] at h
  beta_reduce at h
  rw [map_zero, LinearMap.zero_apply, QuadraticMap.polar_self, two_smul] at h
  simpa using (add_self_eq_zero.1 h.symm)

/-- The kernel of the Hamiltonian endomorphism `A_Q` is the radical of `Q`. -/
theorem ker_hamiltonianEnd (Q : QuadraticForm ℝ V) :
    LinearMap.ker (ω.hamiltonianEnd Q) = Q.radical := by
  ext v
  rw [LinearMap.mem_ker, QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
  constructor
  · intro h
    ext w
    simpa [h] using (ω.apply_hamiltonianEnd Q v w).symm
  · intro h
    refine ω.nondegenerate.1 _ fun w ↦ ?_
    simpa using (ω.apply_hamiltonianEnd Q v w).trans congr($h w)

/-- The quadratic form `v ↦ ω (A v) v / 2` of a skew-adjoint endomorphism `A`. -/
private def quadraticFormOfSkewAdjoint (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap
    ((2⁻¹ : ℝ) • ω.toBilinForm.compl₁₂ (A : Module.End ℝ V) LinearMap.id)

omit [FiniteDimensional ℝ V] in
private theorem quadraticFormOfSkewAdjoint_apply (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (v : V) : ω.quadraticFormOfSkewAdjoint A v = ω ((A : Module.End ℝ V) v) v / 2 := by
  simp only [quadraticFormOfSkewAdjoint, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, smul_eq_mul]
  ring

/-- The quadratic form `v ↦ ω (A v) v / 2` of a skew-adjoint endomorphism `A` has Hamiltonian
endomorphism `A`. -/
private theorem hamiltonianEnd_quadraticFormOfSkewAdjoint
    (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.hamiltonianEnd (ω.quadraticFormOfSkewAdjoint A) = A := by
  refine (ω.eq_hamiltonianEnd_iff.2 fun v w ↦ ?_).symm
  have h := skewAdjointLieSubalgebra.apply_left A w v
  rw [QuadraticMap.polar, quadraticFormOfSkewAdjoint_apply, quadraticFormOfSkewAdjoint_apply,
    quadraticFormOfSkewAdjoint_apply]
  beta_reduce at h ⊢
  have h' := ω.isAlt.neg_eq ((A : Module.End ℝ V) v) w
  simp only [map_add, LinearMap.add_apply, h, ← h']
  ring

/-- **Quadratic forms are the symplectic Lie algebra.** The Hamiltonian endomorphism is a linear
equivalence between quadratic forms on `V` and `sp(V, ω)`, with inverse `A ↦ (v ↦ ω (A v) v / 2)`.
-/
def hamiltonianEndEquiv : QuadraticForm ℝ V ≃ₗ[ℝ] skewAdjointLieSubalgebra ω.toBilinForm :=
  LinearEquiv.ofBijective
    ((ω.hamiltonianEnd).codRestrict (skewAdjointLieSubalgebra ω.toBilinForm).toSubmodule
      ω.hamiltonianEnd_mem_skewAdjointLieSubalgebra)
    ⟨fun _ _ h ↦ ω.hamiltonianEnd_injective (congrArg Subtype.val h), fun A ↦
      ⟨_, Subtype.ext (ω.hamiltonianEnd_quadraticFormOfSkewAdjoint A)⟩⟩

/-- The equivalence `hamiltonianEndEquiv` sends `Q` to its Hamiltonian endomorphism. -/
@[simp]
theorem coe_hamiltonianEndEquiv_apply (Q : QuadraticForm ℝ V) :
    (ω.hamiltonianEndEquiv Q : Module.End ℝ V) = ω.hamiltonianEnd Q :=
  (rfl)

/-- The inverse of `hamiltonianEndEquiv` sends `A` to the moment map component
`μ_A(v) = ω (A v) v / 2` of the linear action. -/
@[simp]
theorem hamiltonianEndEquiv_symm_apply_apply (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (v : V) : ω.hamiltonianEndEquiv.symm A v = ω.linearMomentMap v A := by
  rw [linearMomentMap_apply, ← quadraticFormOfSkewAdjoint_apply,
    ω.hamiltonianEndEquiv.symm_apply_eq.2
      (Subtype.ext (ω.hamiltonianEnd_quadraticFormOfSkewAdjoint A).symm)]

/-! ### The Poisson bracket of quadratic Hamiltonians -/

/-- The **Poisson bracket** of two quadratic Hamiltonians, `{Q, R}(v) = ω (A_Q v) (A_R v)`. This
is again a quadratic form. -/
def quadraticPoissonBracket (Q R : QuadraticForm ℝ V) : QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap
    (ω.toBilinForm.compl₁₂ (ω.hamiltonianEnd Q) (ω.hamiltonianEnd R))

/-- The value of the quadratic Poisson bracket: `{Q, R}(v) = ω (A_Q v) (A_R v)`. -/
@[simp]
theorem quadraticPoissonBracket_apply (Q R : QuadraticForm ℝ V) (v : V) :
    ω.quadraticPoissonBracket Q R v = ω (ω.hamiltonianEnd Q v) (ω.hamiltonianEnd R v) :=
  (rfl)

/-- The quadratic Poisson bracket is additive in its first argument. -/
theorem quadraticPoissonBracket_add_left (Q Q' R : QuadraticForm ℝ V) :
    ω.quadraticPoissonBracket (Q + Q') R =
      ω.quadraticPoissonBracket Q R + ω.quadraticPoissonBracket Q' R := by
  ext v
  simp only [quadraticPoissonBracket_apply, map_add, add_apply, LinearMap.add_apply]

/-- The quadratic Poisson bracket is additive in its second argument. -/
theorem quadraticPoissonBracket_add_right (Q R R' : QuadraticForm ℝ V) :
    ω.quadraticPoissonBracket Q (R + R') =
      ω.quadraticPoissonBracket Q R + ω.quadraticPoissonBracket Q R' := by
  ext v
  simp only [quadraticPoissonBracket_apply, map_add, add_apply, LinearMap.add_apply]

/-- The quadratic Poisson bracket is homogeneous in its first argument. -/
theorem quadraticPoissonBracket_smul_left (c : ℝ) (Q R : QuadraticForm ℝ V) :
    ω.quadraticPoissonBracket (c • Q) R = c • ω.quadraticPoissonBracket Q R := by
  ext v
  simp only [quadraticPoissonBracket_apply, map_smul, smul_apply, LinearMap.smul_apply]

/-- The quadratic Poisson bracket is homogeneous in its second argument. -/
theorem quadraticPoissonBracket_smul_right (c : ℝ) (Q R : QuadraticForm ℝ V) :
    ω.quadraticPoissonBracket Q (c • R) = c • ω.quadraticPoissonBracket Q R := by
  ext v
  simp only [quadraticPoissonBracket_apply, map_smul, smul_apply, LinearMap.smul_apply]

/-- The quadratic Poisson bracket is antisymmetric. -/
theorem neg_quadraticPoissonBracket (Q R : QuadraticForm ℝ V) :
    -ω.quadraticPoissonBracket R Q = ω.quadraticPoissonBracket Q R := by
  ext v
  rw [neg_apply, quadraticPoissonBracket_apply, quadraticPoissonBracket_apply]
  exact ω.neg_eq _ _

/-- **The Hamiltonian endomorphism turns the Poisson bracket into the commutator**:
`A_{Q, R} = ⁅A_Q, A_R⁆`. -/
theorem hamiltonianEnd_quadraticPoissonBracket (Q R : QuadraticForm ℝ V) :
    ω.hamiltonianEnd (ω.quadraticPoissonBracket Q R) =
      ⁅ω.hamiltonianEnd Q, ω.hamiltonianEnd R⁆ := by
  refine (ω.eq_hamiltonianEnd_iff.2 fun v w ↦ ?_).symm
  -- Move each endomorphism across `ω`: `ω (A_Q (A_R v)) w = -ω (A_R v) (A_Q w)` and
  -- `ω (A_R (A_Q v)) w = -ω (A_Q v) (A_R w)`.
  have h₁ := ω.apply_hamiltonianEnd Q (ω.hamiltonianEnd R v) w
  have h₂ := ω.apply_hamiltonianEnd_right Q (ω.hamiltonianEnd R v) w
  have h₃ := ω.apply_hamiltonianEnd R (ω.hamiltonianEnd Q v) w
  have h₄ := ω.apply_hamiltonianEnd_right R (ω.hamiltonianEnd Q v) w
  have h₅ := ω.neg_eq (ω.hamiltonianEnd R v) (ω.hamiltonianEnd Q w)
  rw [quadraticPoissonBracket, LinearMap.BilinMap.polar_toQuadraticMap, Ring.lie_def]
  beta_reduce at h₁ h₂ h₃ h₄ h₅ ⊢
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, LinearMap.compl₁₂_apply]
  rw [h₁, h₃, ← h₅, h₂, h₄]
  ring

/-- The equivalence between quadratic forms and `sp(V, ω)` intertwines the Poisson bracket with the
Lie bracket. -/
theorem hamiltonianEndEquiv_quadraticPoissonBracket (Q R : QuadraticForm ℝ V) :
    ω.hamiltonianEndEquiv (ω.quadraticPoissonBracket Q R) =
      ⁅ω.hamiltonianEndEquiv Q, ω.hamiltonianEndEquiv R⁆ :=
  Subtype.ext (ω.hamiltonianEnd_quadraticPoissonBracket Q R)

/-- Two quadratic Hamiltonians Poisson-commute exactly when their Hamiltonian endomorphisms
commute. -/
theorem quadraticPoissonBracket_eq_zero_iff {Q R : QuadraticForm ℝ V} :
    ω.quadraticPoissonBracket Q R = 0 ↔ Commute (ω.hamiltonianEnd Q) (ω.hamiltonianEnd R) := by
  rw [commute_iff_lie_eq, ← hamiltonianEnd_quadraticPoissonBracket,
    ← map_zero ω.hamiltonianEnd, ω.hamiltonianEnd_injective.eq_iff]

/-- If a quadratic form `R` Poisson-commutes with `P`, then `A_P` is skew for the polar form of `R`:
`polar R (A_P u) v = -polar R u (A_P v)`, since `A_R` commutes with `A_P ∈ sp(V, ω)`. -/
theorem polar_hamiltonianEnd_apply_of_quadraticPoissonBracket_eq_zero
    {R P : QuadraticForm ℝ V} (hR : ω.quadraticPoissonBracket R P = 0) (u v : V) :
    QuadraticMap.polar R (ω.hamiltonianEnd P u) v =
      -QuadraticMap.polar R u (ω.hamiltonianEnd P v) := by
  have hcomm : ω.hamiltonianEnd R (ω.hamiltonianEnd P u) =
      ω.hamiltonianEnd P (ω.hamiltonianEnd R u) := by
    simpa only [mul_apply_eq_comp] using
      LinearMap.congr_fun (ω.quadraticPoissonBracket_eq_zero_iff.1 hR).eq u
  rw [← apply_hamiltonianEnd, ← apply_hamiltonianEnd, hcomm, apply_hamiltonianEnd,
    apply_hamiltonianEnd_right, neg_neg]

/-- The Poisson bracket with the zero form vanishes. -/
@[simp]
theorem quadraticPoissonBracket_zero_left (R : QuadraticForm ℝ V) :
    ω.quadraticPoissonBracket 0 R = 0 := by
  ext v
  simp

/-- The Poisson bracket with the zero form vanishes. -/
@[simp]
theorem quadraticPoissonBracket_zero_right (Q : QuadraticForm ℝ V) :
    ω.quadraticPoissonBracket Q 0 = 0 := by
  ext v
  simp

/-- **Forms in the span of a Poisson-commuting family Poisson-commute**, by bilinearity of the
quadratic Poisson bracket. -/
theorem quadraticPoissonBracket_eq_zero_of_mem_span {ι : Type*} {Q : ι → QuadraticForm ℝ V}
    (hQ : ∀ i j, ω.quadraticPoissonBracket (Q i) (Q j) = 0) {R R' : QuadraticForm ℝ V}
    (hR : R ∈ Submodule.span ℝ (Set.range Q)) (hR' : R' ∈ Submodule.span ℝ (Set.range Q)) :
    ω.quadraticPoissonBracket R R' = 0 := by
  induction hR using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨i, rfl⟩ := hR
    induction hR' using Submodule.span_induction with
    | mem R' hR' =>
      obtain ⟨j, rfl⟩ := hR'
      exact hQ i j
    | zero => exact ω.quadraticPoissonBracket_zero_right _
    | add _ _ _ _ h h' => rw [quadraticPoissonBracket_add_right, h, h', add_zero]
    | smul c _ _ h => rw [quadraticPoissonBracket_smul_right, h, smul_zero]
  | zero => exact ω.quadraticPoissonBracket_zero_left _
  | add _ _ _ _ h h' => rw [quadraticPoissonBracket_add_left, h, h', add_zero]
  | smul c _ _ h => rw [quadraticPoissonBracket_smul_left, h, smul_zero]

/-- An endomorphism commuting with the Hamiltonian endomorphisms of a family commutes with those
of every form in its span. -/
theorem commute_hamiltonianEnd_of_mem_span {ι : Type*} {Q : ι → QuadraticForm ℝ V}
    {E : Module.End ℝ V} (hE : ∀ i, Commute E (ω.hamiltonianEnd (Q i))) {R : QuadraticForm ℝ V}
    (hR : R ∈ Submodule.span ℝ (Set.range Q)) : Commute E (ω.hamiltonianEnd R) :=
  ((Submodule.span_le (p := (Subalgebra.centralizer ℝ {E}).toSubmodule.comap
    ω.hamiltonianEnd)).2 (Set.range_subset_iff.2 fun i ↦ (Subalgebra.mem_centralizer_iff ℝ).2
      fun _ hg ↦ (Set.mem_singleton_iff.1 hg) ▸ hE i) hR) E rfl

/-- A subspace preserved by the Hamiltonian endomorphisms of a family is preserved by those of
every form in its span. -/
theorem hamiltonianEnd_apply_mem_of_mem_span {ι : Type*} {Q : ι → QuadraticForm ℝ V}
    {L : Submodule ℝ V} (hQL : ∀ i, ∀ v ∈ L, ω.hamiltonianEnd (Q i) v ∈ L)
    {R : QuadraticForm ℝ V} (hR : R ∈ Submodule.span ℝ (Set.range Q)) :
    ∀ v ∈ L, ω.hamiltonianEnd R v ∈ L :=
  (Submodule.span_le (p := (L.compatibleMaps L).comap ω.hamiltonianEnd)).2
    (Set.range_subset_iff.2 fun i ↦ (L.mem_compatibleMaps L).2 (hQL i)) hR

/-! ### Direct sums -/

section Prod

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
  (ω₁ : SymplecticForm V₁) (ω₂ : SymplecticForm V₂)

/-- For the direct-sum symplectic form, the Hamiltonian endomorphism of a direct sum `Q₁ ⊕ Q₂` of
quadratic forms is the product `A_{Q₁} × A_{Q₂}`. -/
@[simp]
theorem hamiltonianEnd_prod (Q₁ : QuadraticForm ℝ V₁) (Q₂ : QuadraticForm ℝ V₂) :
    (ω₁.prod ω₂).hamiltonianEnd (Q₁.prod Q₂) =
      (ω₁.hamiltonianEnd Q₁).prodMap (ω₂.hamiltonianEnd Q₂) :=
  ((ω₁.prod ω₂).eq_hamiltonianEnd_iff.2 fun v w ↦ by simp).symm

/-- For the direct-sum symplectic form, the Poisson bracket of direct sums of quadratic forms is
computed summandwise: `{Q₁ ⊕ Q₂, R₁ ⊕ R₂} = {Q₁, R₁} ⊕ {Q₂, R₂}`. -/
@[simp]
theorem quadraticPoissonBracket_prod (Q₁ R₁ : QuadraticForm ℝ V₁) (Q₂ R₂ : QuadraticForm ℝ V₂) :
    (ω₁.prod ω₂).quadraticPoissonBracket (Q₁.prod Q₂) (R₁.prod R₂) =
      (ω₁.quadraticPoissonBracket Q₁ R₁).prod (ω₂.quadraticPoissonBracket Q₂ R₂) := by
  ext v
  simp

variable {ω₁ ω₂} in
/-- A quadratic form on `V₁ × V₂` whose Hamiltonian endomorphism, for the direct-sum symplectic
form, is a product `a × b` is a direct sum `R₁ ⊕ R₂` of quadratic forms with `A_{R₁} = a` and
`A_{R₂} = b`. -/
theorem exists_eq_prod_of_hamiltonianEnd_eq_prodMap {R : QuadraticForm ℝ (V₁ × V₂)}
    {a : Module.End ℝ V₁} {b : Module.End ℝ V₂}
    (h : (ω₁.prod ω₂).hamiltonianEnd R = a.prodMap b) :
    ∃ R₁ R₂, R = R₁.prod R₂ ∧ ω₁.hamiltonianEnd R₁ = a ∧ ω₂.hamiltonianEnd R₂ = b := by
  have hpolar : ∀ v w, QuadraticMap.polar R v w = ω₁ (a v.1) w.1 + ω₂ (b v.2) w.2 := fun v w ↦ by
    rw [← (ω₁.prod ω₂).apply_hamiltonianEnd, h]
    simp
  refine ⟨R.comp (LinearMap.inl ℝ V₁ V₂), R.comp (LinearMap.inr ℝ V₁ V₂), ?_,
    (ω₁.eq_hamiltonianEnd_iff.2 fun v w ↦ ?_).symm, (ω₂.eq_hamiltonianEnd_iff.2 fun v w ↦ ?_).symm⟩
  · -- The cross term `polar R (v, 0) (0, w)` vanishes since `A_R` preserves both summands.
    ext ⟨v, w⟩
    have hvw : ((v, w) : V₁ × V₂) = (v, 0) + (0, w) := by simp
    have := QuadraticMap.map_add R (v, 0) (0, w)
    rw [← hvw, hpolar] at this
    simpa using this
  · simpa [QuadraticMap.polar] using (hpolar (v, 0) (w, 0)).symm
  · simpa [QuadraticMap.polar] using (hpolar (0, v) (0, w)).symm

end Prod

end Algebraic

section Analytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- The Hamiltonian vector field of a quadratic Hamiltonian `Q` is the linear vector field `A_Q`.
-/
theorem hamiltonianVectorField_quadraticForm (Q : QuadraticForm ℝ V) :
    ω.hamiltonianVectorField Q = ω.hamiltonianEnd Q := by
  funext x
  refine ((ω.eq_hamiltonianVectorField_iff Q x _).2 fun v ↦ ?_).symm
  rw [apply_hamiltonianEnd, Q.fderiv_apply]

/-- The Hessian of a quadratic form `Q` is `2 Q` at every point, so that `Q` is the quadratic
Taylor term `½ Hess Q(x)` of the function `Q`. -/
theorem _root_.TauCeti.hessianQuadraticForm_quadraticForm (Q : QuadraticForm ℝ V) (x : V) :
    hessianQuadraticForm Q x = (2 : ℝ) • Q := by
  ext v
  simp [Q.fderiv_fderiv_apply, QuadraticMap.polar_self, two_mul]

/-- The Hessians of the functions `ℓ ∘ Q`, for `ℓ` a functional on `ℝ`, span the line of the
quadratic form `Q`. -/
theorem _root_.TauCeti.span_range_hessianQuadraticForm_comp_quadraticForm (Q : QuadraticForm ℝ V)
    (x : V) :
    Submodule.span ℝ (Set.range fun ℓ : ℝ →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ Q) x) = ℝ ∙ Q := by
  -- Every functional on `ℝ` is a multiple of the identity.
  have hL : Submodule.span ℝ (Set.range fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) = ⊤ := by
    rw [Set.range_const, eq_top_iff]
    exact fun ℓ _ ↦ Submodule.mem_span_singleton.2 ⟨ℓ 1, ContinuousLinearMap.ext_ring (by simp)⟩
  have hQ : (fun _ : Unit ↦ hessianQuadraticForm (ContinuousLinearMap.id ℝ ℝ ∘ Q) x) =
      fun _ ↦ (2 : ℝ) • Q :=
    funext fun _ ↦ hessianQuadraticForm_quadraticForm Q x
  rw [span_range_hessianQuadraticForm_comp_left Q.contDiff.contDiffAt hL, hQ, Set.range_const]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) two_ne_zero) Q

/-- The Poisson bracket of the quadratic functions `Q` and `R` is their quadratic Poisson
bracket. -/
theorem poissonBracket_quadraticForm (Q R : QuadraticForm ℝ V) :
    ω.poissonBracket Q R = ω.quadraticPoissonBracket Q R := by
  funext x
  simp only [poissonBracket_def, hamiltonianVectorField_quadraticForm,
    quadraticPoissonBracket_apply]

/-- **The linearization of a Hamiltonian vector field** at `x` is the Hamiltonian endomorphism of
the quadratic Taylor term `½ Hess H(x)` of the Hamiltonian. -/
theorem fderiv_hamiltonianVectorField {H : V → ℝ} {x : V} (hH : ContDiffAt ℝ 2 H x) :
    (fderiv ℝ (ω.hamiltonianVectorField H) x : Module.End ℝ V) =
      ω.hamiltonianEnd ((2⁻¹ : ℝ) • hessianQuadraticForm H x) := by
  have hd := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ω.eq_hamiltonianEnd_iff.2 fun v w ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ω.apply_fderiv_hamiltonianVectorField hd, QuadraticMap.polar]
  simp only [smul_apply, hessianQuadraticForm_apply, map_add, add_apply, smul_eq_mul]
  rw [hH.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField]) w v]
  ring

/-- Along the ray `t ↦ x + t w` from a critical point `x` of `H`, the rescaled Hamiltonian vector
field `t⁻¹ X_H(x + t w)` tends to the linearization of `X_H` at `x` applied to `w`. -/
private theorem tendsto_inv_smul_hamiltonianVectorField {H : V → ℝ} {x : V}
    (hH : ContDiffAt ℝ 2 H x) (hx : fderiv ℝ H x = 0) (w : V) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • ω.hamiltonianVectorField H (x + t • w)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (ω.hamiltonianVectorField H) x w)) := by
  have hd := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hX : DifferentiableAt ℝ (ω.hamiltonianVectorField H) x := by
    have hdef : ω.hamiltonianVectorField H =
        fun y ↦ ω.toBilinForm.toContinuousBilinearMap.inverse (fderiv ℝ H y) :=
      funext (hamiltonianVectorField_def ω H)
    rw [hdef]
    exact (ω.toBilinForm.toContinuousBilinearMap.inverse.hasFDerivAt.comp x
      hd.hasFDerivAt).differentiableAt
  have hX0 : ω.hamiltonianVectorField H x = 0 := by
    rw [hamiltonianVectorField_def, hx, map_zero]
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  simpa [Function.comp_def, hX0] using
    (hX.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)).tendsto_slope_zero

/-- **Hessians of Poisson-commuting functions Poisson-commute.** If `F` and `G` are `C²`, critical
at `x` and Poisson-commute on a neighbourhood of `x`, then their quadratic Taylor terms
`½ Hess F(x)` and `½ Hess G(x)` Poisson-commute. -/
theorem quadraticPoissonBracket_hessianQuadraticForm_eq_zero {F G : V → ℝ} {x : V}
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) (hFx : fderiv ℝ F x = 0)
    (hGx : fderiv ℝ G x = 0) (hFG : ω.poissonBracket F G =ᶠ[𝓝 x] 0) :
    ω.quadraticPoissonBracket ((2⁻¹ : ℝ) • hessianQuadraticForm F x)
      ((2⁻¹ : ℝ) • hessianQuadraticForm G x) = 0 := by
  ext w
  rw [zero_apply, quadraticPoissonBracket_apply, ← fderiv_hamiltonianVectorField ω hF,
    ← fderiv_hamiltonianVectorField ω hG, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe]
  -- Along the ray `x + t w`, `t⁻² {F, G}(x + t w) = ω (t⁻¹ X_F) (t⁻¹ X_G)` tends to
  -- `ω (dX_F w) (dX_G w)`, while it vanishes for small `t ≠ 0`.
  have hlim := (ω.toBilinForm.toContinuousBilinearMap.continuous₂.tendsto _).comp
    ((ω.tendsto_inv_smul_hamiltonianVectorField hF hFx w).prodMk_nhds
      (ω.tendsto_inv_smul_hamiltonianVectorField hG hGx w))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have hray : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ ↦ x + t • w := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hray.eventually hFG] with t ht
  simp only [poissonBracket_def, Pi.zero_apply] at ht
  simp [ht]

/-- **Linearizations of Poisson-commuting Hamiltonian vector fields commute.** If `F` and `G` are
`C²`, critical at `x` and Poisson-commute on a neighbourhood of `x`, then the linearizations at
`x` of their Hamiltonian vector fields commute. -/
theorem commute_fderiv_hamiltonianVectorField {F G : V → ℝ} {x : V} (hF : ContDiffAt ℝ 2 F x)
    (hG : ContDiffAt ℝ 2 G x) (hFx : fderiv ℝ F x = 0) (hGx : fderiv ℝ G x = 0)
    (hFG : ω.poissonBracket F G =ᶠ[𝓝 x] 0) :
    Commute (fderiv ℝ (ω.hamiltonianVectorField F) x)
      (fderiv ℝ (ω.hamiltonianVectorField G) x) := by
  have h := (ω.quadraticPoissonBracket_eq_zero_iff).1
    (ω.quadraticPoissonBracket_hessianQuadraticForm_eq_zero hF hG hFx hGx hFG)
  rw [← fderiv_hamiltonianVectorField ω hF, ← fderiv_hamiltonianVectorField ω hG] at h
  refine (commute_iff_eq _ _).2 (ContinuousLinearMap.ext fun v ↦ ?_)
  simpa using LinearMap.congr_fun h.eq v

/-- **The Hamiltonian vector of a commuting function lies in the radical of the Hessian.** If `f`
is `C²` and critical at `x`, and `H` is `C²` at `x` and Poisson-commutes with `f` on a
neighbourhood of `x`, then the Hessian of `f` at `x` pairs `X_H(x)` with every vector to zero.
Indeed `df(X_H) = -{H, f}` vanishes near `x`, and its derivative at `x` is
`v ↦ D²f_x(v, X_H(x))` because `df_x = 0`. -/
theorem polar_hessianQuadraticForm_hamiltonianVectorField_eq_zero {f H : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) (hfx : fderiv ℝ f x = 0) (hH : ContDiffAt ℝ 2 H x)
    (hHf : ω.poissonBracket H f =ᶠ[𝓝 x] 0) (v : V) :
    QuadraticMap.polar (hessianQuadraticForm f x) (ω.hamiltonianVectorField H x) v = 0 := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdH := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hX : DifferentiableAt ℝ (ω.hamiltonianVectorField H) x := by
    have hdef : ω.hamiltonianVectorField H =
        fun y ↦ ω.toBilinForm.toContinuousBilinearMap.inverse (fderiv ℝ H y) :=
      funext (hamiltonianVectorField_def ω H)
    rw [hdef]
    exact (ω.toBilinForm.toContinuousBilinearMap.inverse.hasFDerivAt.comp x
      hdH.hasFDerivAt).differentiableAt
  -- The function `y ↦ df_y (X_H y) = -{H, f}(y)` vanishes near `x`.
  have hzero : (fun y ↦ fderiv ℝ f y (ω.hamiltonianVectorField H y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hHf] with y hy
    rw [← apply_hamiltonianVectorField, ← neg_eq_zero, ω.neg_eq]
    simpa [poissonBracket_def] using hy
  have hderiv := hdf.hasFDerivAt.clm_apply hX.hasFDerivAt
  rw [hzero.hasFDerivAt_iff, hfx, ContinuousLinearMap.zero_comp, zero_add] at hderiv
  have h0 := congr($((hasFDerivAt_const (0 : ℝ) x).unique hderiv) v)
  simp only [zero_apply, ContinuousLinearMap.flip_apply] at h0
  rw [QuadraticMap.polar]
  simp only [hessianQuadraticForm_apply, map_add, add_apply]
  rw [hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    (ω.hamiltonianVectorField H x) v, ← h0]
  ring

end Analytic

end TauCeti.SymplecticForm

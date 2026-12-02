/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Gauge transformations of twisting cocycles

Let `(𝒜, d)` be a differential graded algebra and `m` a twisting cocycle on the generators
`(P, ind)` (`TauCeti.TwistingCocycle`). A **gauge** is a family `u : P → Aˣ` of units of degree
zero which are cycles, `d (u x) = 0`. Conjugating `m` by the diagonal matrix of `u`,

`(m.gauge u) x y = (u x)⁻¹ * m x y * u y`,

gives again a twisting cocycle (`TauCeti.TwistingCocycle.gauge`). The degrees are unchanged, and
the twisting equation is conjugated term by term: `u⁻¹` is again a cycle of degree zero
(`TauCeti.IsDGAlgebra.map_val_inv_eq_zero`, `TauCeti.GradedAlgebra.val_inv_mem_zero`), so the
Leibniz rule gives `d ((u x)⁻¹ * m x y * u y) = (u x)⁻¹ * d (m x y) * u y`, and the inner factors
`u z * (u z)⁻¹` of the products cancel. The trivial gauge does nothing
(`TauCeti.TwistingCocycle.gauge_one`) and gauges compose (`TauCeti.TwistingCocycle.gauge_gauge`).

Whenever `mQ x y = (u x)⁻¹ * mP x y * u y`, the diagonal matrix of `u` is a continuation cocycle
from `mP` to `mQ` (`TauCeti.ContinuationCocycle.ofUnits`), whose inverse matrix is the diagonal
matrix of the inverses. So the twisted complexes of `mP` and `mQ` are isomorphic, for every
differential graded right module, by `α ⊗ x ↦ (α · u x) ⊗ x`
(`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfUnits`).

The main instance is a change of orientations. With integral coefficients, reversing the
orientations attached to some of the generators, for instance of the unstable manifolds of some
critical points, multiplies the orientation of the space of trajectories from `x` to `y` by
`ε x * ε y` for signs `ε : P → ℤˣ`. The twisting cocycle changes by the gauge `ε`, since
`ε⁻¹ = ε`, and the twisted complex only changes up to the isomorphism of signs
`α ⊗ x ↦ ε x • α ⊗ x`. This is the statement that reversing the orientation of one generator
changes the complex by an isomorphism. Units that are not scalars occur as well: read in the group
ring `R[π₁]`, changing the tree through which the Barraud–Cornea cocycle of the circle is evaluated
multiplies its entry from the maximum to the minimum on the right by `t⁻¹`, the gauge by `1` at the
maximum and `t⁻¹` at the minimum
(`loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_mul_single_inv` in
`TauCeti.Geometry.Manifold.Morse.DG.Circle.TreeChange`).

## Main definitions

* `TauCeti.TwistingCocycle.gauge`: the conjugate `(u x)⁻¹ * m x y * u y` of a twisting cocycle by
  a family of units of degree zero which are cycles.
* `TauCeti.ContinuationCocycle.ofUnits`: the diagonal continuation cocycle of a gauge.
* `TauCeti.TwistingCocycle.twistedCochainComplexIsoOfUnits`: the isomorphism of twisted complexes
  of a gauge, `α ⊗ x ↦ (α · u x) ⊗ x`.

## Main results

* `TauCeti.TwistingCocycle.gauge_one`, `TauCeti.TwistingCocycle.gauge_gauge`: the gauge action of
  the group of such families.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 5, relation (5.11)
  for the orientations of the trajectory spaces.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 and §3.1.
-/

public section

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P : Type uP} {ind : P → ℤ} [Fintype P]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

/-! ### The gauge action on twisting cocycles -/

namespace TwistingCocycle

/-- **The gauge transformation of a twisting cocycle** by a family `u` of units of degree zero
which are cycles: the conjugate `(u x)⁻¹ * m x y * u y` of `m` by the diagonal matrix of `u`. -/
def gauge (h : IsDGAlgebra 𝒜 d) (m : TwistingCocycle 𝒜 d P ind) (u : P → Aˣ)
    (hu : ∀ x, (u x : A) ∈ 𝒜 0) (hdu : ∀ x, d (u x) = 0) : TwistingCocycle 𝒜 d P ind where
  m x y := ((u x)⁻¹ : Aˣ) * m.m x y * u y
  mem_graded x y := by
    simpa using SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (GradedAlgebra.val_inv_mem_zero 𝒜 (hu x)) (m.mem_graded x y)) (hu y)
  twisting x y := by
    rw [h.toIsNonUnitalDGAlgebra.leibniz_of_map_eq_zero _ (hdu y),
      h.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero (GradedAlgebra.val_inv_mem_zero 𝒜 (hu x)),
      h.map_val_inv_eq_zero (hdu x), zero_mul, zero_add, m.twisting, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    -- The middle factors `u z * (u z)⁻¹` cancel.
    simp only [Units.smul_def, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left]
  one_sided x y hxy := by rw [m.one_sided x y hxy, mul_zero, zero_mul]

variable (m : TwistingCocycle 𝒜 d P ind) (u : P → Aˣ) (hu : ∀ x, (u x : A) ∈ 𝒜 0)
  (hdu : ∀ x, d (u x) = 0)

/-- The entries of the gauge transformation of a twisting cocycle by `u` are the conjugates
`(u x)⁻¹ * m x y * u y`. -/
@[simp]
theorem gauge_m (x y : P) : (m.gauge h u hu hdu).m x y = ((u x)⁻¹ : Aˣ) * m.m x y * u y :=
  (rfl)

/-- The gauge transformation by the units `1` is the identity. -/
@[simp]
theorem gauge_one :
    m.gauge h 1 (fun _ ↦ by simpa using SetLike.GradedOne.one_mem)
      (fun _ ↦ by simpa using h.map_one_eq_zero) = m :=
  ext fun x y ↦ by simp

/-- **Gauge transformations compose**: the gauge transformation by `u` followed by that by `v` is
the gauge transformation by the pointwise products `u x * v x`. -/
theorem gauge_gauge (v : P → Aˣ) (hv : ∀ x, (v x : A) ∈ 𝒜 0) (hdv : ∀ x, d (v x) = 0) :
    (m.gauge h u hu hdu).gauge h v hv hdv =
      m.gauge h (u * v) (fun x ↦ by simpa using SetLike.mul_mem_graded (hu x) (hv x))
        (fun x ↦ h.toIsNonUnitalDGAlgebra.map_mul_eq_zero_of_map_eq_zero (hdu x) (hdv x)) :=
  ext fun x y ↦ by simp [mul_assoc]

end TwistingCocycle

/-! ### The diagonal continuation cocycle of a gauge -/

namespace ContinuationCocycle

variable [DecidableEq P] {mP mQ : TwistingCocycle 𝒜 d P ind}

/-- **The continuation cocycle of a gauge transformation.** If `mQ x y = (u x)⁻¹ * mP x y * u y`
for units `u x` of degree zero which are cycles, the diagonal matrix of `u` is a continuation
cocycle from `mP` to `mQ`. -/
def ofUnits (u : P → Aˣ) (hu : ∀ x, (u x : A) ∈ 𝒜 0) (hdu : ∀ x, d (u x) = 0)
    (hm : ∀ x y, mQ.m x y = ((u x)⁻¹ : Aˣ) * mP.m x y * u y) : ContinuationCocycle mP mQ where
  ν := Matrix.diagonal fun x ↦ (u x : A)
  mem_graded x y := by
    rw [Matrix.diagonal_apply]
    split_ifs with hxy
    · rw [hxy, sub_self]
      exact hu y
    · exact zero_mem _
  continuation x y := by
    -- Only `z = y` contributes to the first sum and only `z = x` to the second, with the sign
    -- `(-1) ^ (-1)`; both terms are `mP x y * u y`, and they cancel.
    have h₁ : ∑ z, mP.m x z * Matrix.diagonal (fun x ↦ (u x : A)) z y = mP.m x y * u y := by
      simp [Matrix.diagonal_apply]
    have h₂ : ∑ z, (ind x - ind z - 1).negOnePow •
        (Matrix.diagonal (fun x ↦ (u x : A)) x z * mQ.m z y) = -(mP.m x y * u y) := by
      simp [Matrix.diagonal_apply, hm, ← mul_assoc]
    rw [h₁, h₂, add_neg_cancel, Matrix.diagonal_apply]
    split_ifs with hxy
    · rw [hxy]
      exact hdu y
    · exact map_zero d

omit [GradedAlgebra 𝒜] in
/-- The matrix of the continuation cocycle of a gauge transformation by `u` is the diagonal
matrix of `u`. -/
theorem of_ofUnits_ν (u : P → Aˣ) (hu : ∀ x, (u x : A) ∈ 𝒜 0) (hdu : ∀ x, d (u x) = 0)
    (hm : ∀ x y, mQ.m x y = ((u x)⁻¹ : Aˣ) * mP.m x y * u y) :
    Matrix.of (ofUnits u hu hdu hm).ν = Matrix.diagonal fun x ↦ (u x : A) :=
  (rfl)

omit [GradedAlgebra 𝒜] in
/-- The continuation cocycle of a gauge transformation by `u` is `u x` on the diagonal and `0`
elsewhere. -/
@[simp]
theorem ofUnits_ν (u : P → Aˣ) (hu : ∀ x, (u x : A) ∈ 𝒜 0) (hdu : ∀ x, d (u x) = 0)
    (hm : ∀ x y, mQ.m x y = ((u x)⁻¹ : Aˣ) * mP.m x y * u y) (x y : P) :
    (ofUnits u hu hdu hm).ν x y = if x = y then (u x : A) else 0 :=
  Matrix.diagonal_apply ..

end ContinuationCocycle

/-! ### The isomorphism of twisted complexes of a gauge -/

namespace TwistingCocycle

open ContinuationCocycle

variable [DecidableEq P] {mP mQ : TwistingCocycle 𝒜 d P ind}

/-- **The isomorphism of twisted complexes of a gauge transformation.** If
`mQ x y = (u x)⁻¹ * mP x y * u y` for units `u x` of degree zero which are cycles, the continuation
maps of the diagonal matrices of `u` and of its inverses are mutually inverse isomorphisms between
the twisted complexes of every differential graded right module: `α ⊗ x ↦ (α · u x) ⊗ x`. -/
noncomputable def twistedCochainComplexIsoOfUnits (u : P → Aˣ) (hu : ∀ x, (u x : A) ∈ 𝒜 0)
    (hdu : ∀ x, d (u x) = 0) (hm : ∀ x y, mQ.m x y = ((u x)⁻¹ : Aˣ) * mP.m x y * u y)
    (hM : IsDGRightModule h ℳ dM) :
    mP.twistedCochainComplex dM hM ≅ mQ.twistedCochainComplex dM hM :=
  (ofUnits u hu hdu hm).continuationIso (Matrix.diagonal fun x ↦ (((u x)⁻¹ : Aˣ) : A))
    (by simp [of_ofUnits_ν, ← Matrix.diagonal_one]) (by simp [of_ofUnits_ν, ← Matrix.diagonal_one])
    hM

/-- The isomorphism of twisted complexes of a gauge transformation by `u` is the continuation map
of the diagonal matrix of `u`. -/
@[simp]
theorem twistedCochainComplexIsoOfUnits_hom (u : P → Aˣ) (hu : ∀ x, (u x : A) ∈ 𝒜 0)
    (hdu : ∀ x, d (u x) = 0) (hm : ∀ x y, mQ.m x y = ((u x)⁻¹ : Aˣ) * mP.m x y * u y)
    (hM : IsDGRightModule h ℳ dM) :
    (twistedCochainComplexIsoOfUnits u hu hdu hm hM).hom =
      (ofUnits u hu hdu hm).continuationHom hM :=
  continuationIso_hom ..

/-- The inverse of the isomorphism of twisted complexes of a gauge transformation by `u` is the
continuation map of the diagonal matrix of the inverses of `u`, the gauge transformation back
from `mQ` to `mP`. -/
@[simp]
theorem twistedCochainComplexIsoOfUnits_inv (u : P → Aˣ) (hu : ∀ x, (u x : A) ∈ 𝒜 0)
    (hdu : ∀ x, d (u x) = 0) (hm : ∀ x y, mQ.m x y = ((u x)⁻¹ : Aˣ) * mP.m x y * u y)
    (hM : IsDGRightModule h ℳ dM) :
    (twistedCochainComplexIsoOfUnits u hu hdu hm hM).inv =
      (ofUnits u⁻¹ (fun x ↦ GradedAlgebra.val_inv_mem_zero 𝒜 (hu x))
        (fun x ↦ h.map_val_inv_eq_zero (hdu x))
        (fun x y ↦ by simp [hm, mul_assoc])).continuationHom hM :=
  (continuationIso_inv ..).trans <| congrArg (continuationHom · hM) <|
    ContinuationCocycle.ext fun x y ↦ by
      rw [inverse_ν, ofUnits_ν, Matrix.diagonal_apply, Pi.inv_apply]

end TwistingCocycle

end TauCeti

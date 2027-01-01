/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Derivation
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.FirstOrder
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Regular
public import TauCeti.RingTheory.Poisson.LaurentCoordinateAlgebra
public import TauCeti.RingTheory.Poisson.LiePoisson
public import TauCeti.RingTheory.Poisson.Reduction
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.Current.PairingTopology
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# The affine Poisson bracket on formal connections

Let `L` be a Lie algebra over a commutative ring `k` with a basis `b` indexed by `ι`, and let `κ` be
an invariant symmetric bilinear form on `L`. A formal connection `d + A dt` on the punctured disc,
with `A` in the formal currents `L((t))`, has the Laurent coordinates `q_i = κ(A, b i)`, and
functions on the space of connections are elements of the topological algebra
`TauCeti.LaurentCoordinateAlgebra ι k`, the completion of the polynomials in the coefficients
`q_(i,j)` of the `q_i`. A current `x` defines the linear function

`H_x(A) = Res κ(A, x) dt`.

This file constructs the affine Poisson bracket on this algebra. It is the jointly continuous
Poisson bracket with

`{H_x, H_y} = H_[x,y] - Res κ(x dy)`,

and its value at a connection is `{H_x, H_y}(A) = Res κ(x' + [A, x], y) dt`. Hence the Hamiltonian
vector field of `H_x` is `A ↦ x' + [A, x]`, the covariant derivative of `x`; it is the negative of
the infinitesimal left gauge action `A ↦ [x, A] - x'` of `x`.

The bracket is built from the Lie–Poisson bracket of the polynomial currents with the residue
cocycle, in the basis `t^(-1-j) ⊗ b i`. It extends to the completion because the Lie bracket adds
orders, and the residue cocycle vanishes on currents of positive total order. No finiteness of `L`
and no assumption on the characteristic of `k` is needed. If `κ` identifies `L` with its dual, which
forces `L` to have finite rank, then the connections over a commutative `k`-algebra `S` are exactly
the characters of the coordinate algebra with values in `S` which are continuous for the discrete
topology on `S`.

The linear functions, their universal property, the evaluation at connections and the substitutions
do not use the Lie bracket, and are defined for every `k`-module `L` with a basis.

## Main definitions

* `TauCeti.CurrentAlgebra.modeBasis`: the basis `t^(-1-j) ⊗ b i` of the polynomial currents.
* `TauCeti.CurrentAlgebra.hamiltonian`: the linear function `H_x` of a current `x`.
* `TauCeti.CurrentAlgebra.hamiltonianLift`: the extension of a continuous linear map on the currents
  along `x ↦ H_x` to a homomorphism on the functions on connections.
* `TauCeti.CurrentAlgebra.affinePoisson`: the affine Poisson bracket.
* `TauCeti.CurrentAlgebra.evalConnection`: evaluation of functions at `d + A dt`, where `A` may have
  coefficients in any commutative `k`-algebra.
* `TauCeti.CurrentAlgebra.genericConnection`: the connection over the stage `A_N` of the coordinate
  algebra whose coordinates form the generic tuple.
* `TauCeti.CurrentAlgebra.evalFirstOrder`: evaluation at the first-order deformation
  `d + (A + ε B) dt`.
* `TauCeti.CurrentAlgebra.gradientCurrent`: the gradient of a function at a connection, as a
  current.
* `TauCeti.CurrentAlgebra.hamiltonianMap`: the substitution `H_x ↦ H_(q x) + ℓ(x₋₁)` for a linear
  map `q : L → L'` and a linear form `ℓ` on `L`.

## Main results

* `TauCeti.CurrentAlgebra.affinePoisson_hamiltonian_hamiltonian`,
  `TauCeti.CurrentAlgebra.continuous_affinePoisson`, `TauCeti.CurrentAlgebra.eq_affinePoisson`:
  the bracket of linear functions, and its characterization of the affine Poisson bracket.
* `TauCeti.CurrentAlgebra.affinePoisson_coord_coord`: the brackets of the coordinates.
* `TauCeti.CurrentAlgebra.affinePoisson_coord_coord_of_isLieAbelian`: for an abelian Lie algebra
  these are the constant Heisenberg brackets.
* `TauCeti.CurrentAlgebra.isCoisotropic_regularIdeal_affinePoisson`: the ideal of regular coordinate
  tuples is coisotropic. If `κ` identifies `L` with its dual, these are the connections on the disc.
* `TauCeti.CurrentAlgebra.evalConnection_hamiltonian`,
  `TauCeti.CurrentAlgebra.evalConnection_hamiltonian_eq_relativeResidueProductPairing`:
  `H_x(A) = Res κ(A, x) dt`, over `k` and over a commutative `k`-algebra.
* `TauCeti.CurrentAlgebra.evalConnection_affinePoisson_hamiltonian_hamiltonian`: the bracket at a
  connection, with values in a commutative `k`-algebra in
  `evalConnection_affinePoisson_hamiltonian_hamiltonian_eq_relativeResidueProductPairing`.
* `TauCeti.CurrentAlgebra.evalFirstOrder_eq_of_derivation_hamiltonian`: a continuous derivation
  agrees at a connection with the derivative in a given direction if it does so on linear functions.
* `TauCeti.CurrentAlgebra.evalFirstOrder_vectorFieldDerivation_add_lie`: the Hamiltonian vector
  field of `H_x`.
* `TauCeti.CurrentAlgebra.evalFirstOrder_adConnection_gradientCurrent`,
  `TauCeti.CurrentAlgebra.evalConnection_affinePoisson`: the Hamiltonian vector field of a function
  `f` is the covariant derivative of its gradient current `X`, and
  `{f, g}(A) = Res κ(X' + [A, X], Y) dt` if `Y` is the gradient current of `g`.
* `TauCeti.CurrentAlgebra.evalConnection_rTensor` and
  `TauCeti.CurrentAlgebra.evalConnection_map`: evaluation is natural in the coefficient algebra, and
  `TauCeti.CurrentAlgebra.evalConnection_rTensor_add_smul_rTensor` compares the first-order
  deformations with the connections over algebras with a square-zero element.
* `TauCeti.CurrentAlgebra.connectionCoordinates_bijective`: connections are tuples of Laurent
  series, if `κ` identifies `L` with its dual.
* `TauCeti.CurrentAlgebra.rTensor_genericConnection` and
  `TauCeti.CurrentAlgebra.map_genericConnection`: connections are images of the generic one, if `κ`
  identifies `L` with its dual.
* `TauCeti.CurrentAlgebra.evalConnection_bijective`: if `κ` identifies `L` with its dual, the
  connections over a commutative `k`-algebra `S` are the characters with values in `S` which are
  continuous for the discrete topology on `S`.
* `TauCeti.CurrentAlgebra.ext_of_forall_evalConnection_eq`: over an infinite domain, and if `κ`
  identifies `L` with its dual, functions on the space of connections are determined by their
  values.
* `TauCeti.CurrentAlgebra.evalConnection_hamiltonianMap`: if `q` has an adjoint `u` for `κ` and
  `κ'`, and `ℓ = κ(f, ·)`, the substitution is the pullback of functions along the affine linear map
  `d + A dt ↦ d + (f + u(A)) dt` of connections.
* `TauCeti.CurrentAlgebra.isPoissonHom_hamiltonianMap`: the substitution is a Poisson homomorphism
  if `q` is a homomorphism of Lie algebras which preserves the forms and `ℓ` is a character.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open Module MvPolynomial Topology TrivSqZeroExt
open scoped TensorProduct LaurentSeries LaurentPolynomial

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι k L : Type*} [CommRing k]

/-! ### Linear functions -/

section Hamiltonian

variable [AddCommGroup L] [Module k L] (b : Basis ι k L)

/-- The basis `t^(-1-j) ⊗ b i` of the polynomial currents, indexed by the coordinates `q_(i,j)` of
Laurent tuples. The shift of the exponent is the one for which the residue pairing with
`t^(-1-j) ⊗ b i` is a coefficient of order `j`. -/
def modeBasis : Basis (ι × ℤ) k (k[T;T⁻¹] ⊗[k] L) :=
  ((AddMonoidAlgebra.basis ℤ k).tensorProduct b).reindex
    ((Equiv.prodComm ℤ ι).trans ((Equiv.refl ι).prodCongr (Equiv.subLeft (-1))))

/-- The vector of the mode basis at `(i, j)` is `t^(-1-j) ⊗ b i`. This is not a simp lemma, because
`Basis.repr_self` and `Basis.constr_basis` are stated in terms of `modeBasis b p`. -/
theorem modeBasis_apply (p : ι × ℤ) :
    modeBasis b p = AddMonoidAlgebra.single (-1 - p.2) 1 ⊗ₜ b p.1 := by
  obtain ⟨i, j⟩ := p
  simp [modeBasis, sub_eq_add_neg, add_comm, Basis.tensorProduct_apply]

/-- The coordinate of a polynomial current at `(i, j)` is the `i`-th coordinate of its coefficient
of order `-1 - j`. -/
theorem modeBasis_repr_apply (u : k[T;T⁻¹] ⊗[k] L) (p : ι × ℤ) :
    (modeBasis b).repr u p = b.repr (coeff k L (-1 - p.2)
      ((IsScalarTower.toAlgHom k k[T;T⁻¹] k⸨X⸩).toLinearMap.rTensor L u)) p.1 := by
  classical
  have h : FunLike.evalLinearMap k (ι × ℤ →₀ k) p ∘ₗ (modeBasis b).repr.toLinearMap =
      FunLike.evalLinearMap k (ι →₀ k) p.1 ∘ₗ b.repr.toLinearMap ∘ₗ coeff k L (-1 - p.2) ∘ₗ
        (IsScalarTower.toAlgHom k k[T;T⁻¹] k⸨X⸩).toLinearMap.rTensor L := by
    refine (modeBasis b).ext fun q ↦ ?_
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.repr_self,
      FunLike.evalLinearMap_apply]
    by_cases hj : j' = j
    · subst hj
      simp [modeBasis_apply, Finsupp.single_apply]
    · have hj' : (-1 - j' : ℤ) ≠ -1 - j := by omega
      simp [modeBasis_apply, hj, HahnSeries.coeff_single_of_ne hj'.symm]
  exact LinearMap.congr_fun h u

/-- The linear polynomial attached to a polynomial current of order at least `N` vanishes in the
stage `N` of the coordinate algebra. -/
private theorem proj_constr_eq_zero {N : ℕ} {u : k[T;T⁻¹] ⊗[k] L}
    (hu : (IsScalarTower.toAlgHom k k[T;T⁻¹] k⸨X⸩).toLinearMap.rTensor L u ∈
      orderSubmodule k L N) :
    proj N (ofMvPolynomial ι k ((modeBasis b).constr k X u)) = 0 := by
  rw [Basis.constr_apply, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [map_smul, map_smul, ofMvPolynomial_X]
  by_cases hp : p.2 < -(N : ℤ)
  · rw [proj_coord_of_lt _ hp, smul_zero]
  · rw [modeBasis_repr_apply, coeff_eq_zero_of_mem_orderSubmodule k L hu (by omega), map_zero,
      zero_apply, zero_smul]

/-- **The linear function `H_x` of a current `x`**, as an element of the coordinate algebra of
Laurent tuples: the `k`-linear map with `H_(t^(-1-j) ⊗ b i) = q_(i,j)` which is continuous for the
order topology. For an infinite sum `x` of modes, `H_x` is the convergent sum of coordinates whose
image in the stage `N` depends only on the terms of `x` of order below `N`. -/
def hamiltonian : currentAlgebra k L →ₗ[k] LaurentCoordinateAlgebra ι k :=
  (LinearMap.pi fun N : ℕ ↦ (proj N).toLinearMap ∘ₗ (ofMvPolynomial ι k).toLinearMap ∘ₗ
    (modeBasis b).constr k X ∘ₗ trunc k L N).codRestrict (compatibleSubalgebra ι k).toSubmodule
    fun x ↦ mem_compatibleSubalgebra.2 fun N ↦ by
      have h := proj_constr_eq_zero b (N := N)
        (u := trunc k L (N + 1 : ℕ) x - trunc k L N x) (by
          rw [map_sub, ← sub_sub_sub_cancel_right _ _ x]
          exact sub_mem (orderSubmodule_antitone k L (by push_cast; omega)
            (rTensor_toLaurentSeries_trunc_sub_mem_orderSubmodule k L (N + 1 : ℕ) x))
            (rTensor_toLaurentSeries_trunc_sub_mem_orderSubmodule k L N x))
      simpa [sub_eq_zero] using h

/-- The image of `H_x` in the stage `N` depends only on the terms of `x` of order below `N`. -/
theorem proj_hamiltonian (N : ℕ) (x : currentAlgebra k L) :
    proj N (hamiltonian b x) =
      proj N (ofMvPolynomial ι k ((modeBasis b).constr k X (trunc k L N x))) :=
  -- The entry `N` of the compatible sequence defining `H_x` is the right-hand side.
  (proj_apply N _).trans rfl

/-- The linear function of a current of order at least `N` vanishes in the stage `N`. -/
theorem proj_hamiltonian_eq_zero {N : ℕ} {x : currentAlgebra k L}
    (hx : x ∈ orderSubmodule k L N) : proj N (hamiltonian b x) = 0 := by
  rw [proj_hamiltonian]
  exact proj_constr_eq_zero b (by
    simpa using add_mem (rTensor_toLaurentSeries_trunc_sub_mem_orderSubmodule k L N x) hx)

/-- The linear function of the mode `t^(-1-j) ⊗ b i` is the coordinate `q_(i,j)`. -/
theorem hamiltonian_single_tmul (i : ι) (j : ℤ) :
    hamiltonian b (HahnSeries.single (-1 - j) 1 ⊗ₜ b i) = coord i j := by
  ext N : 1
  have h := proj_constr_eq_zero b (N := N)
    (u := trunc k L N (HahnSeries.single (-1 - j) 1 ⊗ₜ b i) - modeBasis b (i, j)) (by
      simpa [modeBasis_apply] using rTensor_toLaurentSeries_trunc_sub_mem_orderSubmodule k L N
        (HahnSeries.single (-1 - j) 1 ⊗ₜ b i))
  rwa [map_sub, map_sub, map_sub, sub_eq_zero, ← proj_hamiltonian, Basis.constr_basis,
    ofMvPolynomial_X] at h

/-- The linear function `H_x` depends continuously on `x`. -/
theorem continuous_hamiltonian : Continuous (hamiltonian b) := by
  refine continuous_of_continuousAt_zero (hamiltonian b) ?_
  rw [ContinuousAt, map_zero,
    (CurrentAlgebra.hasBasis_nhds_zero k L).tendsto_iff LaurentCoordinateAlgebra.hasBasis_nhds_zero]
  exact fun N _ ↦ ⟨N, trivial, fun x hx ↦ proj_hamiltonian_eq_zero b hx⟩

/-- The map `x ↦ H_x` from the currents to the functions on connections, as a continuous linear
map. -/
def hamiltonianCLM : currentAlgebra k L →L[k] LaurentCoordinateAlgebra ι k :=
  ⟨hamiltonian b, continuous_hamiltonian b⟩

/-- The continuous linear map `hamiltonianCLM` takes a current `x` to `H_x`. -/
@[simp]
theorem coe_hamiltonianCLM : ⇑(hamiltonianCLM b) = hamiltonian b := (rfl)

/-- Continuous homomorphisms from the functions on connections to a Hausdorff algebra are determined
by their values on the linear functions `H_x`. -/
theorem algHom_ext_of_forall_hamiltonian {S : Type*} [Semiring S] [Algebra k S] [TopologicalSpace S]
    [T2Space S] {φ ψ : LaurentCoordinateAlgebra ι k →ₐ[k] S} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h : ∀ x, φ (hamiltonian b x) = ψ (hamiltonian b x)) : φ = ψ :=
  algHom_ext_of_continuous hφ hψ fun i j ↦ by
    rw [← hamiltonian_single_tmul b, h]

/-- A continuous linear map `φ` from the functions on connections into a Hausdorff module takes
`H_x` to `ℓ x`, for a continuous linear map `ℓ` from the currents into the same module, if it takes
every coordinate `q_(i,j)` to the value of `ℓ` at the mode `t^(-1-j) ⊗ b i`. -/
theorem apply_hamiltonian_eq_of_continuous {M : Type*} [AddCommMonoid M] [Module k M]
    [TopologicalSpace M] [T2Space M] {φ : LaurentCoordinateAlgebra ι k →ₗ[k] M}
    (hφ : Continuous φ) {ℓ : currentAlgebra k L →ₗ[k] M} (hℓ : Continuous ℓ)
    (h : ∀ i j, φ (coord i j) = ℓ (HahnSeries.single (-1 - j) 1 ⊗ₜ b i)) (x : currentAlgebra k L) :
    φ (hamiltonian b x) = ℓ x := by
  refine LinearMap.congr_fun (linearMap_ext_of_continuous b.span_eq (φ := φ ∘ₗ hamiltonian b)
    (hφ.comp (continuous_hamiltonian b)) hℓ ?_) x
  rintro n _ ⟨i, rfl⟩
  simpa [← hamiltonian_single_tmul b] using h i (-1 - n)

end Hamiltonian

/-! ### Extension of linear maps on the currents -/

section Lift

variable {S : Type*} [CommRing S] [Algebra k S] [UniformSpace S] [IsUniformAddGroup S]
  [IsLinearTopology S S] [CompleteSpace S] [T2Space S]

variable [AddCommGroup L] [Module k L] (b : Basis ι k L) (ℓ : currentAlgebra k L →L[k] S)

/-- **The universal property of the linear functions `H_x`.** Every continuous linear map `ℓ` from
the currents to a complete Hausdorff linearly topologized commutative `k`-algebra extends along
`x ↦ H_x` to a continuous algebra homomorphism
(`TauCeti.CurrentAlgebra.hamiltonianLift_hamiltonian`). It is the only continuous one, by
`TauCeti.CurrentAlgebra.algHom_ext_of_forall_hamiltonian`. -/
def hamiltonianLift : LaurentCoordinateAlgebra ι k →ₐ[k] S :=
  haveI := IsLinearTopology.isTopologicalRing (R := S)
  lift (fun i j ↦ ℓ (HahnSeries.single (-1 - j) 1 ⊗ₜ b i)) fun U hU ↦ by
    obtain ⟨N, -, hN⟩ := (CurrentAlgebra.hasBasis_nhds_zero k L).mem_iff.1
      (ℓ.continuous.continuousAt.preimage_mem_nhds (t := U) (by rwa [map_zero]))
    exact ⟨N.toNat, fun i j hj ↦ hN (single_tmul_mem_orderSubmodule k L (by omega) 1 _)⟩

/-- The extension of a continuous linear map on the currents is continuous. -/
theorem continuous_hamiltonianLift : Continuous (hamiltonianLift b ℓ) :=
  haveI := IsLinearTopology.isTopologicalRing (R := S)
  continuous_lift _

/-- The extension of `ℓ` takes the coordinate `q_(i,j)` to the value of `ℓ` at its mode. -/
@[simp]
theorem hamiltonianLift_coord (i : ι) (j : ℤ) :
    hamiltonianLift b ℓ (coord i j) = ℓ (HahnSeries.single (-1 - j) 1 ⊗ₜ b i) :=
  haveI := IsLinearTopology.isTopologicalRing (R := S)
  lift_coord _ i j

/-- The extension of `ℓ` takes the function `H_x` of a current `x` to `ℓ x`. -/
@[simp]
theorem hamiltonianLift_hamiltonian (x : currentAlgebra k L) :
    hamiltonianLift b ℓ (hamiltonian b x) = ℓ x :=
  apply_hamiltonian_eq_of_continuous b (φ := (hamiltonianLift b ℓ).toLinearMap)
    (continuous_hamiltonianLift b ℓ) ℓ.continuous (hamiltonianLift_coord b ℓ) x

end Lift

/-! ### The bracket -/

section Bracket

variable [LieRing L] [LieAlgebra k L] (b : Basis ι k L) (κ : LinearMap.BilinForm k L)

/-- On polynomial currents, `H` is the linear polynomial in the coordinates. This is not a simp
lemma, because the brackets and values of linear functions are stated in terms of `H`. -/
theorem hamiltonian_ofLoop (u : LieAlgebra.loopAlgebra k ℤ L) :
    hamiltonian b (ofLoop k L u) = ofMvPolynomial ι k ((modeBasis b).constr k X u) := by
  have h : hamiltonian b ∘ₗ (ofLoop k L : LieAlgebra.loopAlgebra k ℤ L →ₗ[k] currentAlgebra k L) =
      (ofMvPolynomial ι k).toLinearMap ∘ₗ (modeBasis b).constr k X :=
    (modeBasis b).ext fun p ↦ by
      have hp : hamiltonian b (ofLoop k L (modeBasis b p)) = coord p.1 p.2 := by
        simp [modeBasis_apply, hamiltonian_single_tmul]
      simpa using hp
  exact LinearMap.congr_fun h u

/-- The cocycle `(u, v) ↦ -Res κ(u dv)` on polynomial currents. -/
private def affineCocycle : LinearMap.BilinForm k (LieAlgebra.loopAlgebra k ℤ L) :=
  -LieAlgebra.LoopAlgebra.residuePairing k ℤ L κ

private theorem affineCocycle_apply (u v : LieAlgebra.loopAlgebra k ℤ L) :
    affineCocycle κ u v = -residuePairing k L κ (ofLoop k L u) (ofLoop k L v) := by
  rw [affineCocycle, LinearMap.neg_apply, LinearMap.neg_apply, residuePairing_ofLoop]

variable {κ}

private theorem isAlt_affineCocycle (hκs : κ.IsSymm) : (affineCocycle κ).IsAlt := fun u ↦ by
  rw [affineCocycle_apply, residuePairing_self k L hκs, neg_zero]

variable (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- The bracket `{H_u, H_v} = H_[u,v] - Res κ(u dv)` on the polynomials in the coordinates. -/
private def polynomialAffinePoisson : PoissonBracket k (MvPolynomial (ι × ℤ) k) :=
  PoissonBracket.liePoisson (modeBasis b) (affineCocycle κ)
    (isAlt_affineCocycle hκs) fun u v w ↦ by
      simp only [affineCocycle_apply, LieHom.map_lie, residuePairing_lie k L hκ (ofLoop k L u)]
      ring

private theorem polynomialAffinePoisson_constr_constr (u v : LieAlgebra.loopAlgebra k ℤ L) :
    polynomialAffinePoisson b hκ hκs ((modeBasis b).constr k X u) ((modeBasis b).constr k X v) =
      (modeBasis b).constr k X ⁅u, v⁆ -
        C (residuePairing k L κ (ofLoop k L u) (ofLoop k L v)) := by
  rw [polynomialAffinePoisson, PoissonBracket.liePoisson_constr_constr, affineCocycle_apply,
    map_neg, sub_eq_add_neg]

private theorem ofLoop_modeBasis_mem (p : ι × ℤ) :
    ofLoop k L (modeBasis b p) ∈ orderSubmodule k L (-1 - p.2) := by
  rw [modeBasis_apply]
  exact ofLoop_single_tmul_mem_orderSubmodule k L _ _

/-- The bracket of two coordinates whose modes have orders adding up to at least `N + 1` vanishes
in the stage `N`. -/
private theorem proj_polynomialAffinePoisson_X_X {N : ℕ} {p q : ι × ℤ}
    (h : (N : ℤ) + 1 ≤ (-1 - p.2) + (-1 - q.2)) :
    proj N (ofMvPolynomial ι k (polynomialAffinePoisson b hκ hκs (X p) (X q))) = 0 := by
  have hp := ofLoop_modeBasis_mem b p
  have hq := ofLoop_modeBasis_mem b q
  rw [← (modeBasis b).constr_basis k X p, ← (modeBasis b).constr_basis k X q,
    polynomialAffinePoisson_constr_constr,
    residuePairing_eq_zero_of_mem_orderSubmodule k L κ hp hq (by omega), map_zero, sub_zero,
    ← hamiltonian_ofLoop, LieHom.map_lie]
  exact proj_hamiltonian_eq_zero b
    (orderSubmodule_antitone k L (by omega) (lie_mem_orderSubmodule k L hp hq))

private theorem hasPolarDecay_polynomialAffinePoisson :
    HasPolarDecay (polynomialAffinePoisson b hκ hκs) where
  exists_proj_X_X_eq_zero N := ⟨N + 1, fun p q hp hq ↦
    proj_polynomialAffinePoisson_X_X b hκ hκs (by push_cast at hp hq; omega)⟩
  exists_proj_X_eq_zero p N := ⟨(N + 2 + p.2).toNat, fun q hq ↦
    proj_polynomialAffinePoisson_X_X b hκ hκs (by omega)⟩

/-- **The affine Poisson bracket** of an invariant symmetric form `κ` on the coordinate algebra of
Laurent tuples: the extension by continuity of the Lie–Poisson bracket of the polynomial currents
with the cocycle `(x, y) ↦ -Res κ(x dy)`. It is determined by
`{H_x, H_y} = H_[x,y] - Res κ(x dy)`. -/
def affinePoisson : PoissonBracket k (LaurentCoordinateAlgebra ι k) :=
  extendPoisson (hasPolarDecay_polynomialAffinePoisson b hκ hκs)

/-- The affine Poisson bracket is jointly continuous. -/
theorem continuous_affinePoisson :
    Continuous fun p : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
      affinePoisson b hκ hκs p.1 p.2 :=
  continuous_extendPoisson _

/-- **The affine Poisson bracket of linear functions**: `{H_x, H_y} = H_[x,y] - Res κ(x dy)`. -/
@[simp]
theorem affinePoisson_hamiltonian_hamiltonian (x y : currentAlgebra k L) :
    affinePoisson b hκ hκs (hamiltonian b x) (hamiltonian b y) =
      hamiltonian b ⁅x, y⁆ - algebraMap k _ (residuePairing k L κ x y) := by
  -- Both sides are continuous in `(x, y)`, so it suffices to compare them on polynomial currents.
  have hres : Continuous fun p : currentAlgebra k L × currentAlgebra k L ↦
      algebraMap k (LaurentCoordinateAlgebra ι k) (residuePairing k L κ p.1 p.2) := by
    let _ : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    exact continuous_of_discreteTopology.comp (continuous_residuePairing k L κ)
  have hH := continuous_hamiltonian b
  have h := ((denseRange_ofLoop k L).prodMap (denseRange_ofLoop k L)).equalizer
    ((continuous_affinePoisson b hκ hκs).comp (hH.prodMap hH))
    (h := fun p ↦ hamiltonian b ⁅p.1, p.2⁆ - algebraMap k _ (residuePairing k L κ p.1 p.2))
    ((hH.comp (continuous_lie k L)).sub hres) <| funext fun p ↦ by
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, hamiltonian_ofLoop,
        affinePoisson, extendPoisson_ofMvPolynomial, polynomialAffinePoisson_constr_constr,
        map_sub, ← LieHom.map_lie, ← algebraMap_eq, AlgHom.commutes]
  exact congrFun h (x, y)

/-- The brackets of the coordinates:
`{q_(i,j), q_(i',j')} = H_(t^(-2-j-j') ⊗ [b i, b i']) + δ_(j+j',-2) (1 + j') κ(b i, b i')`. For an
abelian Lie algebra only the scalar term remains, and the coordinates generate a Heisenberg
algebra. -/
theorem affinePoisson_coord_coord (i i' : ι) (j j' : ℤ) :
    affinePoisson b hκ hκs (coord i j) (coord i' j') =
      hamiltonian b (HahnSeries.single (-2 - j - j') 1 ⊗ₜ ⁅b i, b i'⁆) +
        algebraMap k _ (if j + j' = -2 then ((1 + j' : ℤ) : k) * κ (b i) (b i') else 0) := by
  have hj : (-1 - j : ℤ) + (-1 - j') = -2 - j - j' := by ring
  rw [← hamiltonian_single_tmul b, ← hamiltonian_single_tmul b,
    affinePoisson_hamiltonian_hamiltonian, sub_eq_add_neg, ← map_neg]
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, residuePairing_tmul,
    LaurentSeries.residuePairing_single, HahnSeries.single_mul_single, mul_one, hj]
  congr 2
  split_ifs <;> first | omega | (push_cast; ring)

/-- **The Heisenberg brackets.** For an abelian Lie algebra, the coordinates have the constant
brackets `{q_(i,j), q_(i',j')} = δ_(j+j',-2) (1 + j') κ(b i, b i')`. -/
theorem affinePoisson_coord_coord_of_isLieAbelian [IsLieAbelian L] (i i' : ι) (j j' : ℤ) :
    affinePoisson b hκ hκs (coord i j) (coord i' j') =
      algebraMap k _ (if j + j' = -2 then ((1 + j' : ℤ) : k) * κ (b i) (b i') else 0) := by
  rw [affinePoisson_coord_coord, trivial_lie_zero, TensorProduct.tmul_zero, map_zero, zero_add]

/-- The affine Poisson bracket is the only Poisson bracket with
`{H_x, H_y} = H_[x,y] - Res κ(x dy)` which is continuous in each variable. -/
theorem eq_affinePoisson {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}
    (hρ : ∀ f, Continuous (ρ f))
    (h : ∀ x y, ρ (hamiltonian b x) (hamiltonian b y) =
      hamiltonian b ⁅x, y⁆ - algebraMap k _ (residuePairing k L κ x y)) :
    ρ = affinePoisson b hκ hκs :=
  poissonBracket_ext hρ
    (fun f ↦ (continuous_affinePoisson b hκ hκs).comp (.prodMk_right f)) fun p q ↦ by
    rw [← hamiltonian_single_tmul b, ← hamiltonian_single_tmul b, h,
      affinePoisson_hamiltonian_hamiltonian]

/-- **The ideal of regular coordinate tuples is coisotropic**: the bracket of two functions which
vanish on the tuples of power series vanishes on the tuples of power series. If `κ` identifies `L`
with its dual, these tuples are the coordinates of the connections on the disc, so the regular
connections are coisotropic. -/
theorem isCoisotropic_regularIdeal_affinePoisson :
    (affinePoisson b hκ hκs).IsCoisotropic (regularIdeal ι k) := by
  rw [← closure_span_coord_eq_regularIdeal, PoissonBracket.isCoisotropic_closure_span_iff _
    fun f ↦ (continuous_affinePoisson b hκ hκs).comp (.prodMk_right f),
    closure_span_coord_eq_regularIdeal]
  rintro _ ⟨⟨i, j⟩, hj, rfl⟩ _ ⟨⟨i', j'⟩, hj', rfl⟩
  rw [Set.mem_ofPred_eq] at hj hj'
  have hmem : (HahnSeries.single (-2 - j - j') 1 : k⸨X⸩) ⊗ₜ[k] ⁅b i, b i'⁆ ∈
      orderSubmodule k L (0 : ℕ) := single_tmul_mem_orderSubmodule k L (by push_cast; omega) 1 _
  rw [mem_regularIdeal_iff, affinePoisson_coord_coord, map_add, proj_hamiltonian_eq_zero b hmem,
    zero_add]
  -- The cocycle vanishes, since `j + j' = -2` only for `j = j' = -1`.
  split_ifs with h
  · obtain rfl : j' = -1 := by omega
    simp
  · simp

end Bracket

/-! ### Evaluation at connections -/

section Evaluation

variable [AddCommGroup L] [Module k L] (b : ι → L) (c : Basis ι k L) (κ : LinearMap.BilinForm k L)
  {S : Type*} [CommRing S] [Algebra k S]

/-- The Laurent coordinates `q_i = κ(A, b i)` of the connection `d + A dt`, where `A` is a current
over a commutative `k`-algebra `S`, as an `S⸨X⸩`-linear map in `A`. The `b i` can be any family of
vectors. They determine `A` if they form a basis and `κ` identifies `L` with its dual
(`TauCeti.CurrentAlgebra.connectionCoordinates_bijective`). -/
def connectionCoordinates : S⸨X⸩ ⊗[k] L →ₗ[S⸨X⸩] ι → S⸨X⸩ :=
  LinearMap.pi fun i ↦ LinearMap.flip (LinearMap.BilinForm.baseChange S⸨X⸩ κ) (1 ⊗ₜ b i)

@[simp]
theorem connectionCoordinates_tmul (f : S⸨X⸩) (x : L) (i : ι) :
    connectionCoordinates b κ (f ⊗ₜ x) i = κ x (b i) • f := by
  simp [connectionCoordinates, LinearMap.BilinForm.baseChange_tmul]

/-- The coordinate `q_i` of `d + A dt` is the pairing of `A` with the constant current `b i`, for
the extension of `κ` to the currents. -/
theorem connectionCoordinates_apply (A : S⸨X⸩ ⊗[k] L) (i : ι) :
    connectionCoordinates b κ A i = LinearMap.BilinForm.baseChange S⸨X⸩ κ A (1 ⊗ₜ b i) :=
  (rfl)

@[simp]
theorem coeff_connectionCoordinates (A : currentAlgebra k L) (i : ι) (j : ℤ) :
    (connectionCoordinates b κ A i).coeff j = κ (coeff k L j A) (b i) := by
  rw [connectionCoordinates, LinearMap.pi_apply, LinearMap.flip_apply, coeff_baseChange_one_tmul]

/-- A current of order at least `-N` has coordinates with poles of order at most `N`. -/
theorem isPoleBound_connectionCoordinates {A : currentAlgebra k L} {N : ℕ}
    (hA : A ∈ orderSubmodule k L (-N)) : IsPoleBound (connectionCoordinates b κ A) N :=
  isPoleBound_iff.2 fun i j hj ↦ by
    rw [coeff_connectionCoordinates, coeff_eq_zero_of_mem_orderSubmodule k L hA hj, map_zero,
      LinearMap.zero_apply]

/-- The coordinates of a connection have a common pole bound, even if there are infinitely many of
them. -/
theorem exists_isPoleBound_connectionCoordinates (A : S⸨X⸩ ⊗[k] L) :
    ∃ N, IsPoleBound (connectionCoordinates b κ A) N := by
  induction A using TensorProduct.inductionOn with
  | add A B hA hB =>
    obtain ⟨M, hM⟩ := hA
    obtain ⟨N, hN⟩ := hB
    rw [map_add]
    exact ⟨max M N, (hM.mono (le_max_left M N)).add (hN.mono (le_max_right M N))⟩
  | tmul f x =>
    obtain ⟨N, hN⟩ := exists_isPoleBound fun _ : Unit ↦ f
    exact ⟨N, isPoleBound_iff.2 fun i j hj ↦ by
      rw [connectionCoordinates_tmul, HahnSeries.coeff_smul, isPoleBound_iff.1 hN () j hj,
        smul_zero]⟩

variable {κ} in
/-- **Connections are tuples of Laurent series.** If `κ` identifies `L` with its dual, a connection
over a commutative `k`-algebra `S` is determined by its coordinates, which can be prescribed. The
hypothesis on `κ` forces `L` to have finite rank. -/
theorem connectionCoordinates_bijective (hκb : Function.Bijective κ) :
    Function.Bijective (connectionCoordinates (S := S) c κ) := by
  classical
  have : Module.Free k L := .of_basis c
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k (S⸨X⸩ ⊗[k] L)
    have := Module.subsingleton k (ι → S⸨X⸩)
    exact ⟨Function.injective_of_subsingleton _, fun q ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have := c.finite_of_surjective_dual hκb.2
  have := Fintype.ofFinite ι
  have := Module.Finite.of_basis c
  have : κ.IsPerfPair := .of_bijective κ hκb
  -- The coordinates are those in the basis dual to `c`.
  let c₀ : Basis ι S⸨X⸩ (S⸨X⸩ ⊗[k] L) := (κ.leftDualBasis c).baseChange S⸨X⸩
  have hc (A : S⸨X⸩ ⊗[k] L) : connectionCoordinates c κ A = c₀.equivFun A := by
    have h (i : ι) : (LinearMap.BilinForm.baseChange S⸨X⸩ κ).flip (1 ⊗ₜ c i) = c₀.coord i := by
      refine c₀.ext fun j ↦ ?_
      simp [c₀, LinearMap.BilinForm.baseChange_tmul, Finsupp.single_apply]
    exact funext fun i ↦ LinearMap.congr_fun (h i) A
  rw [_root_.funext hc]
  exact c₀.equivFun.bijective

variable {κ} in
/-- **The generic connection** over the stage `A_N` of the coordinate algebra, if `κ` identifies `L`
with its dual: the connection whose coordinates form the generic tuple. -/
def genericConnection (hκb : Function.Bijective κ) (N : ℕ) : (Stage ι k N)⸨X⸩ ⊗[k] L :=
  ((connectionCoordinates_bijective c hκb).surjective (genericTuple ι k N)).choose

variable {κ} in
@[simp]
theorem connectionCoordinates_genericConnection (hκb : Function.Bijective κ) (N : ℕ) :
    connectionCoordinates c κ (genericConnection c hκb N) = genericTuple ι k N :=
  ((connectionCoordinates_bijective c hκb).surjective (genericTuple ι k N)).choose_spec

/-- **Evaluation at the connection `d + A dt`**, the character of the coordinate algebra which sends
`q_(i,j)` to the coefficient of order `j` of `κ(A, b i)`. Here `A` is a current over a commutative
`k`-algebra `S`, and the values are in `S`. For `S = k` the value of `q_(i,j)` is `κ(A_j, b i)`. No
finiteness of `L` is needed, because the coordinates of a current have a common pole bound. -/
def evalConnection (A : S⸨X⸩ ⊗[k] L) : LaurentCoordinateAlgebra ι k →ₐ[k] S :=
  eval (connectionCoordinates b κ A) (exists_isPoleBound_connectionCoordinates b κ A)

/-- Evaluation at a connection is evaluation at the tuple of its coordinates. -/
theorem evalConnection_eq_eval {A : S⸨X⸩ ⊗[k] L} {q : ι → S⸨X⸩}
    (hA : connectionCoordinates b κ A = q) (hq : ∃ N, IsPoleBound q N) :
    evalConnection b κ A = eval q hq := by
  subst hA
  rfl

@[simp]
theorem evalConnection_coord (A : S⸨X⸩ ⊗[k] L) (i : ι) (j : ℤ) :
    evalConnection b κ A (coord i j) = (connectionCoordinates b κ A i).coeff j := by
  rw [evalConnection, eval_coord]

variable {κ} in
/-- Functions in the ideal of regular tuples vanish at the connections `d + A dt` on the disc, for
which `A` has order at least `0`. -/
theorem evalConnection_eq_zero_of_mem_regularIdeal {A : currentAlgebra k L}
    (hA : A ∈ orderSubmodule k L 0) {g : LaurentCoordinateAlgebra ι k}
    (hg : g ∈ regularIdeal ι k) : evalConnection b κ A g = 0 := by
  have h := isPoleBound_connectionCoordinates b κ (N := 0) (by simpa using hA)
  rw [evalConnection_eq_eval b κ rfl ⟨0, h⟩]
  exact eval_eq_zero_of_proj_eq_zero _ h (mem_regularIdeal_iff.1 hg)

/-- Evaluation at a connection is continuous, for any topology on the coefficients. -/
theorem continuous_evalConnection [TopologicalSpace S] (A : S⸨X⸩ ⊗[k] L) :
    Continuous (evalConnection b κ A) :=
  continuous_eval _

/-- Evaluation at the first-order deformation `d + (A + ε B) dt` of the connection `d + A dt`, with
values in the dual numbers: the character with `q_(i,j) ↦ κ(A_j, b i) + ε κ(B_j, b i)`. -/
def evalFirstOrder (A B : currentAlgebra k L) : LaurentCoordinateAlgebra ι k →ₐ[k] DualNumber k :=
  LaurentCoordinateAlgebra.evalFirstOrder (connectionCoordinates b κ A)
    (connectionCoordinates b κ B)
    (exists_isPoleBound_connectionCoordinates b κ A)
    (exists_isPoleBound_connectionCoordinates b κ B)

/-- Evaluation at a first-order deformation of a connection is evaluation at the first-order
deformation of the tuple of its coordinates. -/
theorem evalFirstOrder_def (A B : currentAlgebra k L) :
    evalFirstOrder b κ A B =
      LaurentCoordinateAlgebra.evalFirstOrder (connectionCoordinates b κ A)
        (connectionCoordinates b κ B) (exists_isPoleBound_connectionCoordinates b κ A)
        (exists_isPoleBound_connectionCoordinates b κ B) :=
  (rfl)

@[simp]
theorem evalFirstOrder_coord (A B : currentAlgebra k L) (i : ι) (j : ℤ) :
    evalFirstOrder b κ A B (coord i j) =
      inl (κ (coeff k L j A) (b i)) + inr (κ (coeff k L j B) (b i)) := by
  simp [evalFirstOrder]

/-- Modulo `ε`, evaluation at the first-order deformation `d + (A + ε B) dt` is evaluation at the
connection `d + A dt`. -/
@[simp]
theorem fst_evalFirstOrder (A B : currentAlgebra k L) (f : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder b κ A B f).fst = evalConnection b κ A f := by
  rw [evalFirstOrder, LaurentCoordinateAlgebra.fst_evalFirstOrder, evalConnection]

/-- Evaluation at a first-order deformation is continuous, for any topology on the dual numbers. -/
theorem continuous_evalFirstOrder [TopologicalSpace (DualNumber k)]
    (A B : currentAlgebra k L) : Continuous (evalFirstOrder b κ A B) :=
  LaurentCoordinateAlgebra.continuous_evalFirstOrder ..

variable {κ} in
/-- **Connections are the continuous characters.** If `κ` identifies `L` with its dual, then
`A ↦ eval_A` is a bijection from the connections `d + A dt` over a commutative `k`-algebra `S` onto
the characters of the coordinate algebra with values in `S` which are continuous for the discrete
topology on `S`. The hypothesis on `κ` forces `L` to have finite rank. -/
theorem evalConnection_bijective [TopologicalSpace S] [DiscreteTopology S]
    (hκb : Function.Bijective κ) :
    Function.Bijective fun A : S⸨X⸩ ⊗[k] L ↦
      (⟨evalConnection c κ A, continuous_evalConnection c κ A⟩ :
        {χ : LaurentCoordinateAlgebra ι k →ₐ[k] S // Continuous χ}) := by
  have hb := connectionCoordinates_bijective (S := S) c hκb
  refine ⟨fun A B h ↦ hb.1 (_root_.funext fun i ↦ HahnSeries.ext (_root_.funext fun j ↦ ?_)),
    fun χ ↦ ?_⟩
  · simpa using AlgHom.congr_fun (Subtype.ext_iff.1 h) (coord i j)
  · obtain ⟨q, hq, hχ⟩ := exists_eval_eq_of_continuous χ.property
    obtain ⟨A, hA⟩ := hb.2 q
    exact ⟨A, Subtype.ext ((evalConnection_eq_eval c κ hA hq).trans hχ)⟩

variable {κ} in
/-- **Functions on connections are determined by their values**, over an infinite domain and if `κ`
identifies `L` with its dual. The hypothesis on `κ` forces `L` to have finite rank. -/
theorem ext_of_forall_evalConnection_eq [IsDomain k] [Infinite k] (hκb : Function.Bijective κ)
    {g g' : LaurentCoordinateAlgebra ι k}
    (h : ∀ A : currentAlgebra k L, evalConnection c κ A g = evalConnection c κ A g') : g = g' :=
  ext_of_forall_eval_eq fun q hq ↦ by
    obtain ⟨A, hA⟩ := (connectionCoordinates_bijective (S := k) c hκb).2 q
    rw [← evalConnection_eq_eval c κ hA hq, h A]

section RTensor

variable {T : Type*} [CommRing T] [Algebra k T]

/-- The coordinates of a connection are natural in the coefficient algebra. -/
@[simp]
theorem connectionCoordinates_rTensor (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) (i : ι) :
    connectionCoordinates b κ ((HahnSeries.mapAlgHom g).toLinearMap.rTensor L A) i =
      (connectionCoordinates b κ A i).map g := by
  simp [connectionCoordinates_apply, HahnSeries.mapAlgHom_apply]

/-- **Evaluation at a connection is natural in the coefficient algebra**: the value at the image of
a connection is the image of the value. -/
theorem evalConnection_rTensor (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) :
    evalConnection b κ ((HahnSeries.mapAlgHom g).toLinearMap.rTensor L A) =
      g.comp (evalConnection b κ A) :=
  (evalConnection_eq_eval b κ (_root_.funext (connectionCoordinates_rTensor b κ g A)) _).trans
    (eval_map _ g)

variable {c κ} in
/-- Suppose that `κ` identifies `L` with its dual. A connection over `S` is the image of the generic
connection over the stage `N` under a homomorphism `F` if its coordinates are the images of the
generic tuple. For a connection whose coordinates have poles bounded by `N`, this holds for the
evaluation homomorphism (`TauCeti.LaurentCoordinateAlgebra.map_stageEval_genericTuple`). -/
theorem rTensor_genericConnection (hκb : Function.Bijective κ) {N : ℕ} (F : Stage ι k N →ₐ[k] S)
    {A : S⸨X⸩ ⊗[k] L}
    (h : ∀ i, (genericTuple ι k N i).map F = connectionCoordinates c κ A i) :
    (HahnSeries.mapAlgHom F).toLinearMap.rTensor L (genericConnection c hκb N) = A := by
  refine (connectionCoordinates_bijective c hκb).injective (_root_.funext fun i ↦ ?_)
  rw [connectionCoordinates_rTensor, connectionCoordinates_genericConnection, h]

/-- **First-order deformations as connections.** Let `F` be a homomorphism from the dual numbers to
a commutative `k`-algebra `T`, for instance the identity. The value at the connection
`d + (A + F(ε) B) dt` over `T` is the image under `F` of the value at the first-order deformation
`d + (A + ε B) dt`. -/
theorem evalConnection_rTensor_add_smul_rTensor (F : DualNumber k →ₐ[k] T)
    (A B : currentAlgebra k L) :
    let φ : currentAlgebra k L →ₗ[k] T⸨X⸩ ⊗[k] L :=
      (HahnSeries.mapAlgHom (Algebra.ofId k T)).toLinearMap.rTensor L
    evalConnection b κ (φ A + (HahnSeries.single 0 (F DualNumber.eps) : T⸨X⸩) • φ B) =
      F.comp (evalFirstOrder b κ A B) := by
  intro φ
  have hF (x : k) : F (inl x) = algebraMap k T x := F.commutes x
  -- Both sides are continuous characters, so it suffices to compare them on the coordinates.
  let _ : TopologicalSpace T := ⊥
  let _ : TopologicalSpace (DualNumber k) := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have : DiscreteTopology (DualNumber k) := ⟨rfl⟩
  refine algHom_ext_of_continuous (continuous_evalConnection b κ _)
    ((continuous_of_discreteTopology (f := F)).comp (continuous_evalFirstOrder b κ A B))
    fun i j ↦ ?_
  simp [φ, hF, Algebra.smul_def (A := T), mul_comm]

end RTensor

/-- **The value of `H_x` at a connection** `d + A dt` over a commutative `k`-algebra `S` is the
residue `Res κ(A, x) dt`, for the `S((t))`-bilinear extension of `κ`. -/
@[simp]
theorem evalConnection_hamiltonian_eq_relativeResidueProductPairing
    (A : S⸨X⸩ ⊗[k] L) (x : currentAlgebra k L) :
    evalConnection c κ A (hamiltonian c x) = relativeResidueProductPairing κ S A x := by
  -- Both sides are continuous in `x`, and on the modes this is the definition of the coordinates.
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  exact apply_hamiltonian_eq_of_continuous c (φ := (evalConnection c κ A).toLinearMap)
    (continuous_evalConnection c κ A)
    (isLocallyConstant_relativeResidueProductPairing κ A).continuous
    (fun i j ↦ by
      simp [connectionCoordinates_apply, relativeResidueProductPairing_single_tmul_right]) x

/-- **The value of a linear function at a connection** is the residue pairing:
`H_x(A) = Res κ(A, x) dt`. -/
theorem evalConnection_hamiltonian (A x : currentAlgebra k L) :
    evalConnection c κ A (hamiltonian c x) = residueProductPairing k L κ A x := by
  simp

/-! ### The gradient current -/

section Gradient

variable [Fintype ι] [DecidableEq ι]

/-- **The gradient current** of a function `g` on connections at `d + A dt`: the current
`X = ∑ i, ∇_i g ⊗ b i`, where `∇_i g` are the components of the gradient of `g` in the coordinates
`κ(A, b i)`. It satisfies `g(A + ε B) = g(A) + ε Res κ(B, X) dt` for all `B`
(`TauCeti.CurrentAlgebra.snd_evalFirstOrder_eq_residueProductPairing_gradientCurrent`). -/
def gradientCurrent (A : currentAlgebra k L) :
    LaurentCoordinateAlgebra ι k →ₗ[k] currentAlgebra k L :=
  (∑ i, (TensorProduct.mk k k⸨X⸩ L).flip (b i) ∘ₗ LinearMap.proj i) ∘ₗ
    gradient (connectionCoordinates b κ A) (exists_isPoleBound_connectionCoordinates b κ A)

theorem gradientCurrent_apply (A : currentAlgebra k L) (g : LaurentCoordinateAlgebra ι k) :
    gradientCurrent b κ A g = ∑ i, gradient (connectionCoordinates b κ A)
      (exists_isPoleBound_connectionCoordinates b κ A) g i ⊗ₜ b i := by
  simp [gradientCurrent]

/-- The gradient current of the coordinate `q_(i,j)` is the mode `t^(-1-j) ⊗ b i`. -/
@[simp]
theorem gradientCurrent_coord (A : currentAlgebra k L) (i : ι) (j : ℤ) :
    gradientCurrent b κ A (coord i j) = HahnSeries.single (-1 - j) 1 ⊗ₜ b i := by
  rw [gradientCurrent_apply, gradient_coord, Fintype.sum_eq_single i fun i' hi ↦ by simp [hi],
    Pi.single_eq_same]

/-- The gradient current of a constant vanishes. -/
@[simp]
theorem gradientCurrent_algebraMap (A : currentAlgebra k L) (r : k) :
    gradientCurrent b κ A (algebraMap k _ r) = 0 := by
  simp [gradientCurrent_apply]

/-- **The Leibniz rule** for gradient currents. -/
theorem gradientCurrent_mul (A : currentAlgebra k L) (f g : LaurentCoordinateAlgebra ι k) :
    gradientCurrent b κ A (f * g) = evalConnection b κ A f • gradientCurrent b κ A g +
      evalConnection b κ A g • gradientCurrent b κ A f := by
  simp [gradientCurrent_apply, gradient_mul, evalConnection, TensorProduct.add_tmul,
    TensorProduct.smul_tmul', Finset.sum_add_distrib, Finset.smul_sum]

/-- **The linear term of `g(A + ε B)` is the residue pairing of `B` with the gradient current**. -/
theorem snd_evalFirstOrder_eq_residueProductPairing_gradientCurrent (A B : currentAlgebra k L)
    (g : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder b κ A B g).snd = residueProductPairing k L κ B (gradientCurrent b κ A g) := by
  rw [evalFirstOrder, snd_evalFirstOrder_eq_sum_residueProductPairing, gradientCurrent_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [residueProductPairing_tmul_right, connectionCoordinates_apply,
    LaurentSeries.residueProductPairing_apply, LaurentSeries.residueProductPairing_apply, mul_comm]

end Gradient

end Evaluation

/-! ### The bracket at connections -/

section Connection

variable [LieRing L] [LieAlgebra k L]

section Map

variable (b : ι → L) (c : Basis ι k L) (κ : LinearMap.BilinForm k L) {S T : Type*} [CommRing S]
  [Algebra k S] [CommRing T] [Algebra k T] (g : S →ₐ[k] T)

/-- The coordinates of a connection are natural in the coefficient algebra. -/
@[simp]
theorem connectionCoordinates_map (A : S⸨X⸩ ⊗[k] L) (i : ι) :
    connectionCoordinates b κ (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A)
      i = (connectionCoordinates b κ A i).map g := by
  rw [LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor, connectionCoordinates_rTensor]

variable {c κ} in
/-- The statement of `TauCeti.CurrentAlgebra.rTensor_genericConnection` for the map
`LieAlgebra.ExtendScalars.map` of Lie algebras. -/
theorem map_genericConnection (hκb : Function.Bijective κ) {N : ℕ} (F : Stage ι k N →ₐ[k] S)
    {A : S⸨X⸩ ⊗[k] L}
    (h : ∀ i, (genericTuple ι k N i).map F = connectionCoordinates c κ A i) :
    LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom F) LieHom.id (genericConnection c hκb N) =
      A := by
  rw [LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor, rTensor_genericConnection hκb F h]

/-- The statement of `TauCeti.CurrentAlgebra.evalConnection_rTensor` for the map
`LieAlgebra.ExtendScalars.map` of Lie algebras. -/
theorem evalConnection_map (A : S⸨X⸩ ⊗[k] L) :
    evalConnection b κ (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A) =
      g.comp (evalConnection b κ A) := by
  rw [LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor, evalConnection_rTensor]

/-- The statement of `TauCeti.CurrentAlgebra.evalConnection_rTensor_add_smul_rTensor` for the map
`LieAlgebra.ExtendScalars.map` of Lie algebras. -/
theorem evalConnection_map_add_smul_map (F : DualNumber k →ₐ[k] T) (A B : currentAlgebra k L) :
    let φ : currentAlgebra k L →ₗ⁅k⁆ T⸨X⸩ ⊗[k] L :=
      LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId k T)) LieHom.id
    evalConnection b κ (φ A + (HahnSeries.single 0 (F DualNumber.eps) : T⸨X⸩) • φ B) =
      F.comp (evalFirstOrder b κ A B) := by
  simpa only [LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor] using
    evalConnection_rTensor_add_smul_rTensor b κ F A B

end Map

variable (b : Basis ι k L) (κ : LinearMap.BilinForm k L)

variable {κ} in
/-- **Continuous derivations are determined at a connection by the linear functions.** Let `D` be a
continuous derivation of the algebra of functions and let `B` be a current such that the value of
`D H_y` at the connection `d + A dt` is `Res κ(B, y) dt` for every current `y`. Then `D` agrees at
this connection with the derivative in the direction `B`: `f(A + ε B) = f(A) + ε (D f)(A)` for every
function `f`. Such a current `B` need not exist if `κ` is degenerate. -/
theorem evalFirstOrder_eq_of_derivation_hamiltonian {A B : currentAlgebra k L}
    {D : Derivation k (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra ι k)}
    (hD : Continuous D) (h : ∀ y : currentAlgebra k L,
      evalConnection b κ A (D (hamiltonian b y)) = residueProductPairing k L κ B y)
    (f : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder b κ A B f = inl (evalConnection b κ A f) + inr (evalConnection b κ A (D f)) := by
  refine evalFirstOrder_eq_of_derivation _ _ D hD (fun i j ↦ ?_) f
  rw [← evalConnection, coeff_connectionCoordinates, ← hamiltonian_single_tmul b, h,
    residueProductPairing_single_tmul_right, one_mul, sub_sub_cancel]

variable {κ} (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- **The bracket at a connection** `d + A dt` over a commutative `k`-algebra `S` is
`{H_x, H_y}(A) = Res κ(x' + [A, x], y) dt`, where `x` and `x'` are regarded as currents over `S`. -/
theorem evalConnection_affinePoisson_hamiltonian_hamiltonian_eq_relativeResidueProductPairing
    {S : Type*} [CommRing S] [Algebra k S] (A : S⸨X⸩ ⊗[k] L) (x y : currentAlgebra k L) :
    evalConnection b κ A (affinePoisson b hκ hκs (hamiltonian b x) (hamiltonian b y)) =
      relativeResidueProductPairing κ S
        (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId k S)) LieHom.id
            (vectorFieldDerivation k L 1 x) +
          ⁅A, LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId k S)) LieHom.id x⁆)
        y := by
  simpa using
    (relativeResidueProductPairing_smul_vectorFieldDerivation_add_lie_left hκ 1 A x y).symm

/-- **The bracket at a connection**: `{H_x, H_y}(A) = Res κ([A, x] + x', y) dt`. -/
theorem evalConnection_affinePoisson_hamiltonian_hamiltonian (A x y : currentAlgebra k L) :
    evalConnection b κ A (affinePoisson b hκ hκs (hamiltonian b x) (hamiltonian b y)) =
      residueProductPairing k L κ (vectorFieldDerivation k L 1 x + ⁅A, x⁆) y := by
  simpa [LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor, HahnSeries.mapAlgHom_id] using
    evalConnection_affinePoisson_hamiltonian_hamiltonian_eq_relativeResidueProductPairing
      b hκ hκs A x y

/-- **The Hamiltonian vector field of `H_x` is the covariant derivative of `x`.** For every
function `f` on connections,

`f(A + ε (x' + [A, x])) = f(A) + ε {H_x, f}(A)`,

so that the derivation `{H_x, ·}` is the derivative along the vector field `A ↦ x' + [A, x]`, the
covariant derivative of `x`. It is minus the infinitesimal left gauge action of `x`. -/
theorem evalFirstOrder_vectorFieldDerivation_add_lie (A x : currentAlgebra k L)
    (f : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder b κ A (vectorFieldDerivation k L 1 x + ⁅A, x⁆) f =
      inl (evalConnection b κ A f) +
        inr (evalConnection b κ A (affinePoisson b hκ hκs (hamiltonian b x) f)) :=
  evalFirstOrder_eq_of_derivation_hamiltonian b
    ((continuous_affinePoisson b hκ hκs).comp (.prodMk_right _))
    (evalConnection_affinePoisson_hamiltonian_hamiltonian b hκ hκs A x) f

section Gradient

variable [Fintype ι] [DecidableEq ι]

variable (κ) in
/-- **The gradient current of the linear function `H_x` is `x`**, at every connection. -/
@[simp]
theorem gradientCurrent_hamiltonian (A x : currentAlgebra k L) :
    gradientCurrent b κ A (hamiltonian b x) = x := by
  -- The coefficients of both sides are continuous in `x`, and on the modes this is
  -- `TauCeti.CurrentAlgebra.gradientCurrent_coord`.
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  let _ : TopologicalSpace (DualNumber k) := ⊥
  have : DiscreteTopology (DualNumber k) := ⟨rfl⟩
  have : Module.Free k L := .of_basis b
  refine CurrentAlgebra.ext k L fun n ↦ LinearMap.congr_fun (linearMap_ext_of_continuous b.span_eq
    (φ := coeff k L n ∘ₗ gradientCurrent b κ A ∘ₗ hamiltonian b) (ψ := coeff k L n) ?_
    (isLocallyConstant_coeff k L n).continuous ?_) x
  · simp only [LinearMap.coe_comp, Function.comp_def, gradientCurrent_apply, map_sum, coeff_tmul,
      coeff_gradient]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_of_discreteTopology (f := fun z : DualNumber k ↦ z.snd • b i)).comp
        ((LaurentCoordinateAlgebra.continuous_evalFirstOrder _ _).comp (continuous_hamiltonian b))
  · rintro m _ ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = -1 - j := ⟨-1 - m, by ring⟩
    simp [hamiltonian_single_tmul]

/-- **The Hamiltonian vector field of a function is the covariant derivative of its gradient
current.** Let `X` be the gradient current of `f` at `d + A dt`. Then
`g(A + ε (X' + [A, X])) = g(A) + ε {f, g}(A)` for every function `g`. For `f = H_x` this is
`TauCeti.CurrentAlgebra.evalFirstOrder_vectorFieldDerivation_add_lie`. -/
theorem evalFirstOrder_adConnection_gradientCurrent (A : currentAlgebra k L)
    (f g : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder b κ A
        ((vectorFieldDerivation k L 1).adConnection A (gradientCurrent b κ A f)) g =
      inl (evalConnection b κ A g) + inr (evalConnection b κ A (affinePoisson b hκ hκs f g)) := by
  refine evalFirstOrder_eq_of_derivation_hamiltonian b
    ((continuous_affinePoisson b hκ hκs).comp (.prodMk_right _)) (fun y ↦ ?_) g
  -- The bracket of `f` with a linear function `H_y` is given by the vector field of `H_y`.
  have h := congrArg snd (evalFirstOrder_vectorFieldDerivation_add_lie b hκ hκs A y f)
  rw [snd_evalFirstOrder_eq_residueProductPairing_gradientCurrent,
    ← LieDerivation.adConnection_apply, residueProductPairing_adConnection_left_eq_neg_swap hκ hκs,
    ← PoissonBracket.apply_skew] at h
  simp only [map_neg, snd_add, snd_inl, snd_inr, zero_add, neg_inj] at h
  exact h.symm

/-- **The affine Poisson bracket in terms of gradient currents**:
`{f, g}(A) = Res κ(X' + [A, X], Y) dt`, where `X` and `Y` are the gradient currents of `f` and `g`
at `d + A dt`. -/
theorem evalConnection_affinePoisson (A : currentAlgebra k L) (f g : LaurentCoordinateAlgebra ι k) :
    evalConnection b κ A (affinePoisson b hκ hκs f g) = residueProductPairing k L κ
      ((vectorFieldDerivation k L 1).adConnection A (gradientCurrent b κ A f))
        (gradientCurrent b κ A g) := by
  rw [← snd_evalFirstOrder_eq_residueProductPairing_gradientCurrent,
    evalFirstOrder_adConnection_gradientCurrent b hκ hκs]
  simp

end Gradient

end Connection

/-! ### Functoriality -/

section Functoriality

variable {ι' L' : Type*}

section Module

variable [AddCommGroup L] [Module k L] [AddCommGroup L'] [Module k L'] (b : Basis ι k L)
  (b' : Basis ι' k L') (q : L →ₗ[k] L') (ℓ : Dual k L)

/-- **The substitution `H_x ↦ H_(q x) + ℓ(x₋₁)`.** For a linear map `q : L → L'` and a linear form
`ℓ` on `L`, this is the continuous homomorphism from the functions on the connections for `L` to
those for `L'` with `H_x ↦ H_(q x) + ℓ(x₋₁)`, where `x₋₁` is the coefficient of `t⁻¹` in `x`
(`TauCeti.CurrentAlgebra.hamiltonianMap_hamiltonian`).

If `u : L' → L` is adjoint to `q` for bilinear forms `κ` and `κ'`, and `ℓ = κ(f, ·)`, then it is the
pullback of functions along the map `d + A dt ↦ d + (f + u(A)) dt` of connections
(`TauCeti.CurrentAlgebra.evalConnection_hamiltonianMap`). -/
def hamiltonianMap : LaurentCoordinateAlgebra ι k →ₐ[k] LaurentCoordinateAlgebra ι' k :=
  hamiltonianLift b
    ⟨hamiltonian b' ∘ₗ (q.baseChange k⸨X⸩).restrictScalars k +
        Algebra.linearMap k _ ∘ₗ ℓ ∘ₗ coeff k L (-1),
      (((continuous_hamiltonian b').comp (continuous_baseChange q)).add
        ((isLocallyConstant_coeff k L (-1)).comp fun y ↦ algebraMap k _ (ℓ y)).continuous).congr
          fun x ↦ by simp⟩

/-- The substitution is continuous. -/
theorem continuous_hamiltonianMap : Continuous (hamiltonianMap b b' q ℓ) :=
  continuous_hamiltonianLift b _

/-- The images of the coordinates under the substitution. -/
@[simp]
theorem hamiltonianMap_coord (i : ι) (j : ℤ) :
    hamiltonianMap b b' q ℓ (coord i j) =
      hamiltonian b' (HahnSeries.single (-1 - j) 1 ⊗ₜ q (b i)) +
        algebraMap k _ (if j = 0 then ℓ (b i) else 0) := by
  have hj : (-1 = -1 - j) ↔ j = 0 := by omega
  rw [hamiltonianMap, hamiltonianLift_coord, ContinuousLinearMap.coe_mk']
  simp [HahnSeries.coeff_single, hj, apply_ite ℓ]

/-- **The substitution on linear functions**: `H_x ↦ H_(q x) + ℓ(x₋₁)`. -/
@[simp]
theorem hamiltonianMap_hamiltonian (x : currentAlgebra k L) :
    hamiltonianMap b b' q ℓ (hamiltonian b x) =
      hamiltonian b' (q.baseChange k⸨X⸩ x) + algebraMap k _ (ℓ (coeff k L (-1) x)) := by
  rw [hamiltonianMap, hamiltonianLift_hamiltonian, ContinuousLinearMap.coe_mk']
  simp

/-- The substitution for the identity and the zero form is the identity. -/
@[simp]
theorem hamiltonianMap_id_zero : hamiltonianMap b b LinearMap.id 0 = AlgHom.id k _ :=
  algHom_ext_of_forall_hamiltonian b (continuous_hamiltonianMap ..) continuous_id fun x ↦ by simp

/-- **The substitution as a pullback of functions.** Let `u : L' → L` be adjoint to `q`, so that
`κ(u y, x) = κ'(y, q x)`, and let `f ∈ L`. The value at `d + A dt` of the image of a function `g`
under the substitution for `q` and `κ(f, ·)` is the value of `g` at `d + (f + u(A)) dt`. -/
theorem evalConnection_hamiltonianMap {κ : LinearMap.BilinForm k L}
    {κ' : LinearMap.BilinForm k L'} {q : L →ₗ[k] L'} {u : L' →ₗ[k] L}
    (hu : LinearMap.IsAdjointPair κ' κ u q) (f : L) {S : Type*} [CommRing S] [Algebra k S]
    (A : S⸨X⸩ ⊗[k] L') (g : LaurentCoordinateAlgebra ι k) :
    evalConnection b' κ' A (hamiltonianMap b b' q (κ f) g) =
      evalConnection b κ (1 ⊗ₜ f + u.baseChange S⸨X⸩ A) g := by
  have hA (x : L) : LinearMap.BilinForm.baseChange S⸨X⸩ κ (u.baseChange S⸨X⸩ A) (1 ⊗ₜ x) =
      LinearMap.BilinForm.baseChange S⸨X⸩ κ' A (1 ⊗ₜ q x) := by
    simpa using hu.baseChange (A := S⸨X⸩) A (1 ⊗ₜ x)
  rw [evalConnection_eq_eval b κ rfl (exists_isPoleBound_connectionCoordinates b κ _),
    evalConnection_eq_eval b' κ' rfl (exists_isPoleBound_connectionCoordinates b' κ' _)]
  refine eval_apply_eq_eval _ _ (continuous_hamiltonianMap ..) (fun i j ↦ ?_) g
  rw [← evalConnection_eq_eval b' κ' rfl, ← evalConnection_coord]
  -- At `d + (f + u(A)) dt` the coordinate `q_(i,j)` is the coefficient of `κ(f + u(A), b i)`.
  have hcoord : evalConnection b κ (1 ⊗ₜ f + u.baseChange S⸨X⸩ A) (coord i j) =
      (LinearMap.BilinForm.baseChange S⸨X⸩ κ' A (1 ⊗ₜ q (b i))).coeff j +
        algebraMap k S (if j = 0 then κ f (b i) else 0) := by
    by_cases hj : j = 0 <;>
      simp [connectionCoordinates_apply, hA, LinearMap.BilinForm.baseChange_tmul,
        HahnSeries.coeff_one, hj, Algebra.algebraMap_eq_smul_one, add_comm]
  simp [hcoord, relativeResidueProductPairing_single_tmul_right]

end Module

section Lie

variable [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L'] (b : Basis ι k L)
  (b' : Basis ι' k L') (q : L →ₗ[k] L') (ℓ : Dual k L) {κ : LinearMap.BilinForm k L}
  {κ' : LinearMap.BilinForm k L'}

/-- The substitution `H_x ↦ H_(q x) + ℓ(x₋₁)` preserves the bracket of the linear functions of the
currents `s ⊗ x` and `s' ⊗ y`, if `q` is compatible with the Lie bracket and with the forms at `x`
and `y`, and `ℓ` vanishes on `[x, y]`. -/
theorem hamiltonianMap_affinePoisson_hamiltonian_tmul_tmul (hκ : κ.lieInvariant L)
    (hκs : κ.IsSymm) (hκ' : κ'.lieInvariant L') (hκs' : κ'.IsSymm) {x y : L}
    (hq : q ⁅x, y⁆ = ⁅q x, q y⁆) (hqκ : κ' (q x) (q y) = κ x y) (hℓ : ℓ ⁅x, y⁆ = 0)
    (s s' : k⸨X⸩) :
    hamiltonianMap b b' q ℓ
        (affinePoisson b hκ hκs (hamiltonian b (s ⊗ₜ x)) (hamiltonian b (s' ⊗ₜ y))) =
      affinePoisson b' hκ' hκs' (hamiltonianMap b b' q ℓ (hamiltonian b (s ⊗ₜ x)))
        (hamiltonianMap b b' q ℓ (hamiltonian b (s' ⊗ₜ y))) := by
  rw [affinePoisson_hamiltonian_hamiltonian, map_sub, AlgHom.commutes]
  simp [LieAlgebra.ExtendScalars.bracket_tmul, hq, hqκ, hℓ]

/-- **Functoriality of the affine Poisson bracket.** The substitution `H_x ↦ H_(q x) + ℓ(x₋₁)` is a
Poisson homomorphism if `q` is a homomorphism of Lie algebras with `κ'(q x, q y) = κ(x, y)`, and `ℓ`
is a character of `L`. -/
theorem isPoissonHom_hamiltonianMap (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)
    (hκ' : κ'.lieInvariant L') (hκs' : κ'.IsSymm) (hq : ∀ x y : L, q ⁅x, y⁆ = ⁅q x, q y⁆)
    (hqκ : ∀ x y, κ' (q x) (q y) = κ x y) (hℓ : ∀ x y : L, ℓ ⁅x, y⁆ = 0) :
    PoissonBracket.IsPoissonHom (affinePoisson b hκ hκs) (affinePoisson b' hκ' hκs')
      (hamiltonianMap b b' q ℓ) := by
  refine PoissonBracket.isPoissonHom_of_dense_adjoin dense_adjoin_range_coord
    (continuous_hamiltonianMap ..)
    (fun g ↦ (continuous_affinePoisson b hκ hκs).comp (.prodMk_right g))
    (fun g ↦ (continuous_affinePoisson b' hκ' hκs').comp (.prodMk_right g)) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  simp only [← hamiltonian_single_tmul b]
  exact hamiltonianMap_affinePoisson_hamiltonian_tmul_tmul b b' q ℓ hκ hκs hκ' hκs' (hq _ _)
    (hqκ _ _) (hℓ _ _) _ _

end Lie

/-- **Composites of substitutions.** -/
theorem hamiltonianMap_comp [AddCommGroup L] [Module k L] [AddCommGroup L'] [Module k L']
    {ι'' L'' : Type*} [AddCommGroup L''] [Module k L''] (b : Basis ι k L)
    (b' : Basis ι' k L') (b'' : Basis ι'' k L'')
    (q : L →ₗ[k] L') (ℓ : Dual k L) (q' : L' →ₗ[k] L'') (ℓ' : Dual k L') :
    (hamiltonianMap b' b'' q' ℓ').comp (hamiltonianMap b b' q ℓ) =
      hamiltonianMap b b'' (q' ∘ₗ q) (ℓ + ℓ' ∘ₗ q) :=
  algHom_ext_of_continuous
    ((continuous_hamiltonianMap ..).comp (continuous_hamiltonianMap ..))
    (continuous_hamiltonianMap ..) fun i j ↦ by
      have hj : (-1 = -1 - j) ↔ j = 0 := by omega
      by_cases h : j = 0 <;>
        simp [hj, h, add_assoc, add_comm]

end Functoriality

end TauCeti.CurrentAlgebra

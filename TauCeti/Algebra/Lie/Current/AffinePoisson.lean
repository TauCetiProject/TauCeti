/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Derivation
public import TauCeti.RingTheory.Poisson.LaurentCoordinateAlgebra
public import TauCeti.RingTheory.Poisson.LiePoisson
public import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.DualNumber.Map
import TauCeti.Algebra.Lie.Current.ContinuousCohomology
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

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
forces `L` to have finite rank, then connections are exactly the characters of the coordinate
algebra which are continuous for the discrete topology on `k`.

## Main definitions

* `TauCeti.CurrentAlgebra.modeBasis`: the basis `t^(-1-j) ⊗ b i` of the polynomial currents.
* `TauCeti.CurrentAlgebra.hamiltonian`: the linear function `H_x` of a current `x`.
* `TauCeti.CurrentAlgebra.affinePoisson`: the affine Poisson bracket.
* `TauCeti.CurrentAlgebra.evalConnection`: evaluation of functions at `d + A dt`.
* `TauCeti.CurrentAlgebra.evalFirstOrder`: evaluation at the first-order deformation
  `d + (A + ε B) dt`.

## Main results

* `TauCeti.CurrentAlgebra.affinePoisson_hamiltonian_hamiltonian`,
  `TauCeti.CurrentAlgebra.continuous_affinePoisson`, `TauCeti.CurrentAlgebra.eq_affinePoisson`:
  the bracket of linear functions, and its characterization of the affine Poisson bracket.
* `TauCeti.CurrentAlgebra.affinePoisson_coord_coord`: the brackets of the coordinates.
* `TauCeti.CurrentAlgebra.evalConnection_hamiltonian`: `H_x(A) = Res κ(A, x) dt`.
* `TauCeti.CurrentAlgebra.evalConnection_affinePoisson_hamiltonian_hamiltonian`: the bracket at a
  connection.
* `TauCeti.CurrentAlgebra.evalFirstOrder_vectorFieldDerivation_add_lie`: the Hamiltonian vector
  field of `H_x`.
* `TauCeti.CurrentAlgebra.evalConnection_bijective`: connections are the continuous characters, for
  the discrete topology on `k`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open Module MvPolynomial Topology TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (b : Basis ι k L)

/-! ### Linear functions -/

section Hamiltonian

/-- The basis `t^(-1-j) ⊗ b i` of the polynomial currents, indexed by the coordinates `q_(i,j)` of
Laurent tuples. The shift of the exponent is the one for which the residue pairing with
`t^(-1-j) ⊗ b i` is a coefficient of order `j`. -/
def modeBasis : Basis (ι × ℤ) k (LieAlgebra.loopAlgebra k ℤ L) :=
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
theorem modeBasis_repr_apply (u : LieAlgebra.loopAlgebra k ℤ L) (p : ι × ℤ) :
    (modeBasis b).repr u p = b.repr (coeff k L (-1 - p.2) (ofLoop k L u)) p.1 := by
  classical
  have h : FunLike.evalLinearMap k (ι × ℤ →₀ k) p ∘ₗ (modeBasis b).repr.toLinearMap =
      FunLike.evalLinearMap k (ι →₀ k) p.1 ∘ₗ b.repr.toLinearMap ∘ₗ coeff k L (-1 - p.2) ∘ₗ
        (ofLoop k L : LieAlgebra.loopAlgebra k ℤ L →ₗ[k] currentAlgebra k L) := by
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
private theorem proj_constr_eq_zero {N : ℕ} {u : LieAlgebra.loopAlgebra k ℤ L}
    (hu : ofLoop k L u ∈ orderSubmodule k L N) :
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
            (ofLoop_trunc_sub_mem_orderSubmodule k L (N + 1 : ℕ) x))
            (ofLoop_trunc_sub_mem_orderSubmodule k L N x))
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
  rw [proj_hamiltonian, trunc_eq_zero_of_mem_orderSubmodule k L hx, map_zero, map_zero, map_zero]

/-- On polynomial currents, `H` is the linear polynomial in the coordinates. This is not a simp
lemma, because the brackets and values of linear functions are stated in terms of `H`. -/
theorem hamiltonian_ofLoop (u : LieAlgebra.loopAlgebra k ℤ L) :
    hamiltonian b (ofLoop k L u) = ofMvPolynomial ι k ((modeBasis b).constr k X u) := by
  ext N : 1
  have h := proj_constr_eq_zero b (N := N) (u := trunc k L N (ofLoop k L u) - u) (by
    rw [map_sub]
    exact ofLoop_trunc_sub_mem_orderSubmodule k L N _)
  rwa [map_sub, map_sub, map_sub, sub_eq_zero, ← proj_hamiltonian] at h

/-- The linear function of the mode `t^(-1-j) ⊗ b i` is the coordinate `q_(i,j)`. -/
theorem hamiltonian_single_tmul (i : ι) (j : ℤ) :
    hamiltonian b (HahnSeries.single (-1 - j) 1 ⊗ₜ b i) = coord i j := by
  have h := hamiltonian_ofLoop b (modeBasis b (i, j))
  rw [Basis.constr_basis, ofMvPolynomial_X, modeBasis_apply, ofLoop_tmul,
    LaurentPolynomial.toLaurentSeries_single] at h
  exact h

/-- The linear function `H_x` depends continuously on `x`. -/
theorem continuous_hamiltonian : Continuous (hamiltonian b) := by
  refine continuous_of_continuousAt_zero (hamiltonian b) ?_
  rw [ContinuousAt, map_zero,
    (CurrentAlgebra.hasBasis_nhds_zero k L).tendsto_iff LaurentCoordinateAlgebra.hasBasis_nhds_zero]
  exact fun N _ ↦ ⟨N, trivial, fun x hx ↦ proj_hamiltonian_eq_zero b hx⟩

end Hamiltonian

/-! ### The bracket -/

section Bracket

variable (κ : LinearMap.BilinForm k L)

/-- The cocycle `(u, v) ↦ -Res κ(u dv)` on polynomial currents. -/
private def affineCocycle : LinearMap.BilinForm k (LieAlgebra.loopAlgebra k ℤ L) :=
  -(residuePairing k L κ).compl₁₂ (ofLoop k L : _ →ₗ[k] _) (ofLoop k L : _ →ₗ[k] _)

private theorem affineCocycle_apply (u v : LieAlgebra.loopAlgebra k ℤ L) :
    affineCocycle κ u v = -residuePairing k L κ (ofLoop k L u) (ofLoop k L v) :=
  (rfl)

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
    residuePairing_eq_zero_of_mem_orderSubmodule k L κ hp hq (by omega), map_zero, sub_zero]
  refine proj_constr_eq_zero b ?_
  rw [LieHom.map_lie]
  exact orderSubmodule_antitone k L (by omega) (lie_mem_orderSubmodule k L hp hq)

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

/-- The affine Poisson bracket is the only jointly continuous Poisson bracket with
`{H_x, H_y} = H_[x,y] - Res κ(x dy)`. -/
theorem eq_affinePoisson {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}
    (hρ : Continuous fun p : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
      ρ p.1 p.2)
    (h : ∀ x y, ρ (hamiltonian b x) (hamiltonian b y) =
      hamiltonian b ⁅x, y⁆ - algebraMap k _ (residuePairing k L κ x y)) :
    ρ = affinePoisson b hκ hκs :=
  poissonBracket_ext hρ (continuous_affinePoisson b hκ hκs) fun p q ↦ by
    rw [← hamiltonian_single_tmul b, ← hamiltonian_single_tmul b, h,
      affinePoisson_hamiltonian_hamiltonian]

end Bracket

/-! ### Evaluation at connections -/

section Connection

variable (κ : LinearMap.BilinForm k L)

/-- The Laurent coordinates `q_i = κ(A, b i)` of the connection `d + A dt`. -/
def connectionCoordinates (A : currentAlgebra k L) (i : ι) : k⸨X⸩ :=
  LinearMap.BilinForm.baseChange k⸨X⸩ κ A (1 ⊗ₜ b i)

@[simp]
theorem coeff_connectionCoordinates (A : currentAlgebra k L) (i : ι) (j : ℤ) :
    (connectionCoordinates b κ A i).coeff j = κ (coeff k L j A) (b i) := by
  rw [connectionCoordinates]
  induction A using TensorProduct.inductionOn with
  | add A A' h h' => simp only [map_add, LinearMap.add_apply, HahnSeries.coeff_add, h, h']
  | tmul f x =>
    simp [LinearMap.BilinForm.baseChange_tmul, mul_comm]

/-- A current of order at least `-N` has coordinates with poles of order at most `N`. -/
theorem isPoleBound_connectionCoordinates {A : currentAlgebra k L} {N : ℕ}
    (hA : A ∈ orderSubmodule k L (-N)) : IsPoleBound (connectionCoordinates b κ A) N :=
  isPoleBound_iff.2 fun i j hj ↦ by
    rw [coeff_connectionCoordinates, coeff_eq_zero_of_mem_orderSubmodule k L hA hj, map_zero,
      LinearMap.zero_apply]

private theorem exists_mem_orderSubmodule_neg (A : currentAlgebra k L) :
    ∃ N : ℕ, A ∈ orderSubmodule k L (-N) := by
  obtain ⟨M, hM⟩ := exists_mem_orderSubmodule k L A
  exact ⟨(-M).toNat, orderSubmodule_antitone k L (by omega) hM⟩

/-- **Evaluation at the connection `d + A dt`**, the character of the coordinate algebra with
`q_(i,j) ↦ κ(A_j, b i)`. No finiteness of the Lie algebra is needed, because the coordinates of a
current have a common pole bound. -/
def evalConnection (A : currentAlgebra k L) : LaurentCoordinateAlgebra ι k →ₐ[k] k :=
  eval (connectionCoordinates b κ A)
    ((exists_mem_orderSubmodule_neg A).imp fun _ ↦ isPoleBound_connectionCoordinates b κ)

@[simp]
theorem evalConnection_coord (A : currentAlgebra k L) (i : ι) (j : ℤ) :
    evalConnection b κ A (coord i j) = κ (coeff k L j A) (b i) := by
  rw [evalConnection, eval_coord, coeff_connectionCoordinates]

/-- Evaluation at a connection is continuous, for any topology on the coefficients. -/
theorem continuous_evalConnection [tk : TopologicalSpace k] (A : currentAlgebra k L) :
    Continuous (evalConnection b κ A) :=
  continuous_le_rng (bot_le : ⊥ ≤ tk) <|
    letI : TopologicalSpace k := ⊥
    haveI : DiscreteTopology k := ⟨rfl⟩
    continuous_eval _

/-- **The value of a linear function at a connection** is the residue pairing:
`H_x(A) = Res κ(A, x) dt`. -/
@[simp]
theorem evalConnection_hamiltonian (A x : currentAlgebra k L) :
    evalConnection b κ A (hamiltonian b x) = residueProductPairing k L κ A x := by
  obtain ⟨N, hN⟩ := exists_mem_orderSubmodule_neg A
  -- On polynomial currents this is the definition of the coordinates.
  have hloop : (evalConnection b κ A).toLinearMap ∘ₗ hamiltonian b ∘ₗ
      (ofLoop k L : LieAlgebra.loopAlgebra k ℤ L →ₗ[k] currentAlgebra k L) =
      residueProductPairing k L κ A ∘ₗ
        (ofLoop k L : LieAlgebra.loopAlgebra k ℤ L →ₗ[k] currentAlgebra k L) := by
    refine (modeBasis b).ext fun p ↦ ?_
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, AlgHom.toLinearMap_apply,
      hamiltonian_ofLoop, Basis.constr_basis, ofMvPolynomial_X, evalConnection_coord]
    simp [modeBasis_apply, residueProductPairing_single_tmul_right]
  -- Both sides kill the currents of order at least `N`.
  have hx := sub_ofLoop_trunc_mem_orderSubmodule k L N x
  have hx₀ : evalConnection b κ A (hamiltonian b (x - ofLoop k L (trunc k L N x))) = 0 := by
    rw [evalConnection, eval_eq_zero_of_proj_eq_zero _ (isPoleBound_connectionCoordinates b κ hN)
      (proj_hamiltonian_eq_zero b hx)]
  rw [← sub_add_cancel x (ofLoop k L (trunc k L N x)), map_add, map_add, map_add, hx₀,
    residueProductPairing_eq_zero_of_mem_orderSubmodule k L κ hN hx (by omega), zero_add, zero_add]
  simpa only [LinearMap.comp_apply, LieHom.coe_toLinearMap, AlgHom.toLinearMap_apply] using
    LinearMap.congr_fun hloop (trunc k L N x)

variable {κ} (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- **The bracket at a connection**: `{H_x, H_y}(A) = Res κ([A, x] + x', y) dt`. -/
theorem evalConnection_affinePoisson_hamiltonian_hamiltonian (A x y : currentAlgebra k L) :
    evalConnection b κ A (affinePoisson b hκ hκs (hamiltonian b x) (hamiltonian b y)) =
      residueProductPairing k L κ (vectorFieldDerivation k L 1 x + ⁅A, x⁆) y := by
  have h₁ := lieInvariant_residueProductPairing k L hκ x A y
  have h₂ := residuePairing_eq_neg_swap k L hκs x y
  rw [residuePairing_eq_residueProductPairing κ y,
    (isSymm_residueProductPairing k L hκs).eq] at h₂
  have h₃ : residueProductPairing k L κ ⁅x, A⁆ y = -residueProductPairing k L κ ⁅A, x⁆ y := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply]
  simp only [affinePoisson_hamiltonian_hamiltonian, map_sub, map_add, LinearMap.add_apply,
    AlgHom.commutes, Algebra.algebraMap_self_apply, evalConnection_hamiltonian]
  linear_combination h₁ - h₂ - h₃

variable (κ) in
/-- Evaluation at the first-order deformation `d + (A + ε B) dt` of the connection `d + A dt`, with
values in the dual numbers: the character with `q_(i,j) ↦ κ(A_j, b i) + ε κ(B_j, b i)`. -/
def evalFirstOrder (A B : currentAlgebra k L) : LaurentCoordinateAlgebra ι k →ₐ[k] DualNumber k :=
  eval (fun i ↦ (connectionCoordinates b κ A i).map (inlHom k k) +
      (connectionCoordinates b κ B i).map (inrHom k k)) <| by
    obtain ⟨M, hM⟩ := exists_mem_orderSubmodule_neg A
    obtain ⟨N, hN⟩ := exists_mem_orderSubmodule_neg B
    have hA := ((isPoleBound_connectionCoordinates b κ hM).mono (le_max_left M N)).map (inlHom k k)
    have hB := ((isPoleBound_connectionCoordinates b κ hN).mono (le_max_right M N)).map (inrHom k k)
    exact ⟨max M N, isPoleBound_iff.2 fun i j hj ↦ by
      rw [HahnSeries.coeff_add, isPoleBound_iff.1 hA i j hj, isPoleBound_iff.1 hB i j hj,
        add_zero]⟩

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
  rw [← fstHom_apply k k k, evalFirstOrder, ← AlgHom.comp_apply, ← LaurentCoordinateAlgebra.eval_map,
    evalConnection]
  congr 2
  ext i j
  simp

variable (κ) in
/-- Evaluation at a first-order deformation is continuous, for any topology on the dual numbers. -/
theorem continuous_evalFirstOrder [tk : TopologicalSpace (DualNumber k)]
    (A B : currentAlgebra k L) : Continuous (evalFirstOrder b κ A B) :=
  continuous_le_rng (bot_le : ⊥ ≤ tk) <|
    letI : TopologicalSpace (DualNumber k) := ⊥
    haveI : DiscreteTopology (DualNumber k) := ⟨rfl⟩
    continuous_eval _

/-- **The Hamiltonian vector field of `H_x` is the covariant derivative of `x`.** For every
function `f` on connections,

`f(A + ε (x' + [A, x])) = f(A) + ε {H_x, f}(A)`,

so that the derivation `{H_x, ·}` is the derivative along the vector field `A ↦ x' + [A, x]`, the
covariant derivative of `x`. It is minus the infinitesimal left gauge action of `x`. -/
theorem evalFirstOrder_vectorFieldDerivation_add_lie (A x : currentAlgebra k L)
    (f : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder b κ A (vectorFieldDerivation k L 1 x + ⁅A, x⁆) f =
      inl (evalConnection b κ A f) +
        inr (evalConnection b κ A (affinePoisson b hκ hκs (hamiltonian b x) f)) := by
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let _ : TopologicalSpace (DualNumber k) := ⊥
  have : DiscreteTopology (DualNumber k) := ⟨rfl⟩
  have hx (i : ι) (j : ℤ) :
      evalConnection b κ A (affinePoisson b hκ hκs (hamiltonian b x) (coord i j)) =
        κ (coeff k L j (vectorFieldDerivation k L 1 x + ⁅A, x⁆)) (b i) := by
    rw [← hamiltonian_single_tmul b, evalConnection_affinePoisson_hamiltonian_hamiltonian,
      residueProductPairing_single_tmul_right, one_mul, sub_sub_cancel]
  -- Both sides are continuous characters, so it suffices to compare them on the coordinates.
  let ψ : LaurentCoordinateAlgebra ι k →ₐ[k] DualNumber k :=
    (evalConnection b κ A).dualNumberMap.comp <|
      (affinePoisson b hκ hκs (hamiltonian b x)).liftTrivSqZeroExt (AlgHom.id k _)
        (fun _ _ ↦ by rw [AlgHom.id_apply]) fun _ _ ↦ by rw [AlgHom.id_apply, op_smul_eq_smul]
  have hψ_apply (f : LaurentCoordinateAlgebra ι k) : ψ f = inl (evalConnection b κ A f) +
      inr (evalConnection b κ A (affinePoisson b hκ hκs (hamiltonian b x) f)) := by
    ext <;> simp [ψ]
  have hψ : Continuous ψ := by
    rw [_root_.funext hψ_apply]
    exact (continuous_of_discreteTopology
      (f := fun p : k × k ↦ (inl p.1 + inr p.2 : DualNumber k))).comp
        ((continuous_evalConnection b κ A).prodMk ((continuous_evalConnection b κ A).comp
          ((continuous_affinePoisson b hκ hκs).comp (.prodMk_right (hamiltonian b x)))))
  obtain ⟨M, hM⟩ := (continuous_iff_exists_proj_eq_zero _).1 hψ
  obtain ⟨N, hN⟩ := (continuous_iff_exists_proj_eq_zero _).1
    (continuous_evalFirstOrder b κ A (vectorFieldDerivation k L 1 x + ⁅A, x⁆))
  refine (AlgHom.congr_fun (algHom_ext_of_proj_eq_zero (ψ := ψ) (N := max M N)
    (fun f hf ↦ hN f (proj_eq_zero_of_le (le_max_right M N) hf))
    (fun f hf ↦ hM f (proj_eq_zero_of_le (le_max_left M N) hf)) fun i j ↦ ?_) f).trans
    (hψ_apply f)
  rw [evalFirstOrder_coord, ← hx, ← evalConnection_coord, hψ_apply]

/-- **Connections are the continuous characters.** If `κ` identifies `L` with its dual, then
`A ↦ eval_A` is a bijection from the connections `d + A dt` onto the characters of the coordinate
algebra which are continuous for the discrete topology on `k`. The hypothesis on `κ` forces `L` to
have finite rank. -/
theorem evalConnection_bijective [TopologicalSpace k] [DiscreteTopology k]
    (hκb : Function.Bijective κ) :
    Function.Bijective fun A : currentAlgebra k L ↦
      (⟨evalConnection b κ A, continuous_evalConnection b κ A⟩ :
        {χ : LaurentCoordinateAlgebra ι k →ₐ[k] k // Continuous χ}) := by
  classical
  have : Module.Free k L := .of_basis b
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k (currentAlgebra k L)
    exact ⟨Function.injective_of_subsingleton _,
      fun χ ↦ ⟨0, Subtype.ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩
  have := b.finite_of_surjective_dual hκb.2
  have := Fintype.ofFinite ι
  constructor
  · intro A B h
    refine CurrentAlgebra.ext k L fun j ↦ hκb.1 (b.ext fun i ↦ ?_)
    simpa using AlgHom.congr_fun (Subtype.ext_iff.1 h) (coord i j)
  · intro χ
    obtain ⟨q, rfl⟩ := (continuousCharacterEquiv (ι := ι) (k := k) k).surjective χ
    -- Expand the tuple in the basis dual to `b`.
    choose c hc using fun i ↦ hκb.2 (b.coord i)
    refine ⟨∑ i, q i ⊗ₜ c i, Subtype.ext ?_⟩
    simp only [continuousCharacterEquiv_apply_coe, evalConnection]
    congr 1
    ext i j
    simp [hc, Finsupp.single_apply, Basis.coord_apply]

end Connection

end TauCeti.CurrentAlgebra

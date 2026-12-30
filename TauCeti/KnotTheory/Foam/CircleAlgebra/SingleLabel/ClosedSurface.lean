/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis
public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.SplitSpecialization
public import TauCeti.KnotTheory.Foam.NilPreFoam.Evaluation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.QuadraticAlgebra.AdjoinRoot

/-!
# Closed one-labelled surfaces in the circle algebras

A coefficient system for the one-labelled circle of rank `N` is a monic polynomial `P` of degree
`N` over a commutative ring `R`; its circle algebra is `R[x]/(P)` with the trace `ε` reading off
the coefficient of `x^(N-1)`. A closed connected surface of genus `g` decorated by `a` evaluates to
`ε (h^g a)`, where `h` is the handle operator. This file computes these values for every `P`.

The handle element is the class of `P'`, and `ε (a * P') = Tr a` is the trace of multiplication by
`a` (`AdjoinRoot.lastCoeff_mul_mk_derivative`). So a surface of genus `g + 1` evaluates to
`Tr (a * P'^g)`, an expression without `ε`:

* the sphere evaluates to `0` unless `N = 1`, and the torus to `N`;
* if `P = ∏ᵢ (x - rᵢ)`, a surface of genus `g + 1` decorated by `p(x)` evaluates to
  `∑ᵢ p(rᵢ) (∏_{j ≠ i} (rᵢ - rⱼ))^g`. No division by the differences of the roots occurs, and
  repeated roots are allowed. For the universal circle polynomial this is a sum over the `N`
  colorings of the surface, as in the closed formula of Robert and Wagner, in the normalization
  where the sphere decorated by `x^(N-1)` evaluates to `1`;
* if `P = x² + bx + d`, the undecorated surface of genus `g` evaluates to
  `2 (b² - 4d)^((g-1)/2)` for odd `g` and to `0` for even `g`.

The last case is applied to the universal rank-two polynomial `x² - e₁x + e₂` and to the
one-parameter family `x² - T` over `R[T]`, the coefficient system
`khovanovLeeSpecialization : R[e₁, e₂] → R[T]`, `e₁ ↦ 0`, `e₂ ↦ -T`. At `T = 0` it is Khovanov's
theory `x²`, and at `T = 1` it is Lee's deformation `x² - 1`, which becomes the split specialization
at the roots `(1, -1)` when `2` is inverted. In this family the surface of genus `g`
evaluates to `2^g T^((g-1)/2)` for odd `g` and to `0` for even `g`.

These are values of the algebraic evaluation `TauCeti.SurfaceType.barNatanEval` on abstract surface
types; no statement about embedded surfaces or about link cobordisms is made here.

## Main definitions

* `TauCeti.SurfaceType.adjoinRootEval`: the evaluation of a closed connected surface in the circle
  algebra `R[x]/(P)`.
* `TauCeti.CircleAlgebra.khovanovLeeSpecialization`: the coefficient system `e₁ ↦ 0`, `e₂ ↦ -T`.

## Main statements

* `TauCeti.SurfaceType.adjoinRootEval_orientable_succ`: genus `g + 1` is the trace of `a * P'^g`.
* `TauCeti.SurfaceType.adjoinRootEval_map`: the evaluation commutes with coefficient change.
* `TauCeti.SurfaceType.adjoinRootEval_orientable_succ_mk_of_eq_prod`: the formula at the roots.
* `TauCeti.CircleAlgebra.handleElem_singleLabel`, `TauCeti.CircleAlgebra.barNatanEval_singleLabel`:
  the handle element of the universal one-labelled circle, and comparison with
  its Chern presentation, for every normalization `σ` of the sphere.
* `TauCeti.CircleAlgebra.aeval_esymm_adjoinRootEval_singleLabelPolynomial`: the universal value of
  a surface of positive genus in terms of `N` independent roots.
* `TauCeti.CircleAlgebra.adjoinRootEval_singleLabelPolynomial_two_of_odd`,
  `TauCeti.CircleAlgebra.adjoinRootEval_khovanovLee_of_odd`: the rank-two values.

## References

* L.-H. Robert, E. Wagner, *A closed formula for the evaluation of sl_N-foams*, Quantum Topol. 11
  (2020), 411-487, cited in the numbering of arXiv:1702.04140v3: Definition 2.12.
* M. Ehrig, D. Tubbenhauer, P. Wedrich, *Functoriality of colored link homologies*, Proc. Lond.
  Math. Soc. 117 (2018), 996-1040, cited in the numbering of arXiv:1703.06691v2: Example 2.5 and
  Remark 2.24, for the circle algebra and its trace.
* E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), 554-586, for the
  deformation `x² - 1`.
* J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Chapter 2, for the
  handle operator.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}

/-! ### Closed surfaces in a monic polynomial quotient -/

namespace SurfaceType

/-- The evaluation of a closed connected surface of type `s` in the circle algebra `R[x]/(g)`, as a
function of its decoration: the Bar-Natan evaluation for the Frobenius structure whose counit is
the last coefficient modulo `g`. -/
def adjoinRootEval (s : SurfaceType) (hg : g.Monic) : AdjoinRoot g →ₗ[R] R :=
  letI := hg.free_adjoinRoot
  letI := hg.finite_adjoinRoot
  letI := (AdjoinRoot.lastCoeff hg).frobeniusCoalgebra
  s.barNatanEval R (AdjoinRoot g)

theorem adjoinRootEval_def (s : SurfaceType) (hg : g.Monic) :
    s.adjoinRootEval hg =
      letI := hg.free_adjoinRoot
      letI := hg.finite_adjoinRoot
      letI := (AdjoinRoot.lastCoeff hg).frobeniusCoalgebra
      s.barNatanEval R (AdjoinRoot g) := (rfl)

/-- A surface with `n` handles decorated by `a` evaluates to the last coefficient of `a * g'^n`. -/
theorem adjoinRootEval_apply (s : SurfaceType) (hg : g.Monic) (a : AdjoinRoot g) :
    s.adjoinRootEval hg a =
      AdjoinRoot.lastCoeff hg (a * AdjoinRoot.mk g g.derivative ^ s.handles) := by
  let := hg.free_adjoinRoot
  let := hg.finite_adjoinRoot
  let := (AdjoinRoot.lastCoeff hg).frobeniusCoalgebra
  have := (AdjoinRoot.lastCoeff hg).frobeniusCoalgebra_isFrobenius
  rw [adjoinRootEval_def, barNatanEval_apply, AdjoinRoot.frobeniusCoalgebra_lastCoeff_handleElem hg,
    LinearMap.frobeniusCoalgebra_counit]

/-- The sphere evaluates its decoration by the last coefficient. -/
@[simp] theorem adjoinRootEval_orientable_zero (hg : g.Monic) :
    (orientable 0).adjoinRootEval hg = AdjoinRoot.lastCoeff hg := by
  ext a
  simp [adjoinRootEval_apply]

/-- The undecorated sphere evaluates to zero unless `g` has degree one. -/
theorem adjoinRootEval_orientable_zero_one (hg : g.Monic) (hd : g.natDegree ≠ 1) :
    (orientable 0).adjoinRootEval hg 1 = 0 := by
  rw [adjoinRootEval_orientable_zero]
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
  · obtain rfl := hg.natDegree_eq_zero.mp h0
    rw [← map_one (AdjoinRoot.mk (1 : R[X])), AdjoinRoot.lastCoeff_mk, modByMonic_one, coeff_zero]
  · simpa [hd.symm] using AdjoinRoot.lastCoeff_root_pow hg h0

/-- **Surfaces of positive genus evaluate to traces**: genus `n + 1` decorated by `a` evaluates to
the trace of `a * g'^n`. -/
theorem adjoinRootEval_orientable_succ (n : ℕ) (hg : g.Monic) (a : AdjoinRoot g) :
    (orientable (n + 1)).adjoinRootEval hg a =
      Algebra.trace R (AdjoinRoot g) (a * AdjoinRoot.mk g g.derivative ^ n) := by
  rw [adjoinRootEval_apply, handles_orientable, pow_succ, ← mul_assoc,
    AdjoinRoot.lastCoeff_mul_mk_derivative]

/-- The torus evaluates its decoration by the algebra trace. -/
@[simp] theorem adjoinRootEval_orientable_one (hg : g.Monic) :
    (orientable 1).adjoinRootEval hg = Algebra.trace R (AdjoinRoot g) := by
  ext a
  simpa using adjoinRootEval_orientable_succ 0 hg a

/-- The undecorated torus evaluates to the degree of `g`. -/
theorem adjoinRootEval_orientable_one_one (hg : g.Monic) :
    (orientable 1).adjoinRootEval hg 1 = g.natDegree := by
  rw [adjoinRootEval_orientable_one, ← map_one (algebraMap R (AdjoinRoot g)),
    AdjoinRoot.trace_algebraMap hg, nsmul_one]

/-- **Coefficient change.** Evaluating a surface commutes with every homomorphism of coefficient
rings. No injectivity or flatness is needed. -/
theorem adjoinRootEval_map {S : Type*} [CommRing S] (s : SurfaceType) (f : R →+* S) (hg : g.Monic)
    (a : AdjoinRoot g) :
    s.adjoinRootEval (hg.map f) (AdjoinRoot.map f g (g.map f) dvd_rfl a) =
      f (s.adjoinRootEval hg a) := by
  rw [adjoinRootEval_apply, adjoinRootEval_apply, ← AdjoinRoot.lastCoeff_map f hg,
    map_mul (AdjoinRoot.map f g (g.map f) dvd_rfl), map_pow (AdjoinRoot.map f g (g.map f) dvd_rfl),
    AdjoinRoot.map_mk, derivative_map]

/-- **Evaluation at the roots.** If `g = ∏ᵢ (x - rᵢ)`, a surface of genus `n + 1` decorated by
`p(x)` evaluates to `∑ᵢ p(rᵢ) (∏_{j ≠ i} (rᵢ - rⱼ))^n`. The roots may coincide. -/
theorem adjoinRootEval_orientable_succ_mk_of_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hg : g.Monic) {r : ι → R} (h : g = ∏ i, (X - C (r i))) (p : R[X]) :
    (orientable (n + 1)).adjoinRootEval hg (AdjoinRoot.mk g p) =
      ∑ i, p.eval (r i) * (∏ j ∈ Finset.univ.erase i, (r i - r j)) ^ n := by
  have hr (i : ι) : g.derivative.eval (r i) = ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    rw [h, ← Lagrange.nodal_eq, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i),
      Lagrange.eval_nodal]
  have hm : g = ((Finset.univ.val.map r).map fun a ↦ X - C a).prod := by
    rw [h, Multiset.map_map]
    rfl
  simp_rw [← hr]
  rw [adjoinRootEval_orientable_succ, ← map_pow, ← map_mul]
  clear hr h
  subst hm
  rw [AdjoinRoot.trace_mk_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
  simp

/-! ### Quadratic circle algebras -/

/-- In a quadratic circle algebra `x² + bx + d`, adding `2k` handles multiplies the
evaluation by the `k`-th power of the discriminant `b² - 4d`. -/
theorem adjoinRootEval_quadratic_add_two_mul (n k : ℕ) (hg : g.Monic) {b d : R}
    (h : g = X ^ 2 + C b * X + C d) (a : AdjoinRoot g) :
    (orientable (n + 2 * k)).adjoinRootEval hg a =
      (b ^ 2 - 4 * d) ^ k * (orientable n).adjoinRootEval hg a := by
  subst h
  rw [adjoinRootEval_apply, adjoinRootEval_apply, handles_orientable, handles_orientable, pow_add,
    pow_mul, QuadraticAlgebra.adjoinRoot_mk_derivative_sq, ← map_pow (algebraMap R _), ← mul_assoc,
    mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- In a quadratic circle algebra the undecorated surfaces of even genus evaluate to zero. -/
theorem adjoinRootEval_quadratic_of_even {n : ℕ} (hn : Even n) (hg : g.Monic) {b d : R}
    (h : g = X ^ 2 + C b * X + C d) : (orientable n).adjoinRootEval hg 1 = 0 := by
  nontriviality R
  have hd : g.natDegree = 2 := by rw [h]; compute_degree!
  obtain ⟨k, rfl⟩ := hn.two_dvd
  rw [← zero_add (2 * k), adjoinRootEval_quadratic_add_two_mul 0 k hg h,
    adjoinRootEval_orientable_zero_one hg (by omega), mul_zero]

/-- In a quadratic circle algebra `x² + bx + d` the undecorated surface of odd genus `n` evaluates
to `2 (b² - 4d)^((n-1)/2)`. For odd `n` the exponent is the natural-number quotient `n / 2`. -/
theorem adjoinRootEval_quadratic_of_odd {n : ℕ} (hn : Odd n) (hg : g.Monic) {b d : R}
    (h : g = X ^ 2 + C b * X + C d) :
    (orientable n).adjoinRootEval hg 1 = 2 * (b ^ 2 - 4 * d) ^ (n / 2) := by
  nontriviality R
  have hd : g.natDegree = 2 := by rw [h]; compute_degree!
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1) / 2 = k by omega, add_comm (2 * k),
    adjoinRootEval_quadratic_add_two_mul 1 k hg h, adjoinRootEval_orientable_one_one, hd,
    Nat.cast_ofNat, mul_comm]

end SurfaceType

namespace CircleAlgebra

open SurfaceType

variable (R) (N : ℕ)

/-! ### The universal one-labelled circle -/

/-- The undecorated one-labelled sphere evaluates to zero at every rank other than one. -/
theorem adjoinRootEval_singleLabelPolynomial_orientable_zero (hN : N ≠ 1) :
    (orientable 0).adjoinRootEval (singleLabelPolynomial_monic R N) 1 = 0 := by
  nontriviality R
  exact adjoinRootEval_orientable_zero_one _ (by rwa [singleLabelPolynomial_natDegree])

/-- The undecorated one-labelled torus evaluates to the rank `N`. -/
theorem adjoinRootEval_singleLabelPolynomial_orientable_one :
    (orientable 1).adjoinRootEval (singleLabelPolynomial_monic R N) 1 = N := by
  nontriviality R
  rw [adjoinRootEval_orientable_one_one, singleLabelPolynomial_natDegree]

/-- **Surfaces of positive genus in independent roots.** Under `e_k ↦ e_k(X₁, …, X_N)` the
universal value of the undecorated one-labelled surface of genus `n + 1` becomes
`∑ᵢ (∏_{j ≠ i} (Xᵢ - Xⱼ))^n`. -/
theorem aeval_esymm_adjoinRootEval_singleLabelPolynomial (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin N ↦ MvPolynomial.esymm (Fin N) R (i.val + 1))
        ((orientable (n + 1)).adjoinRootEval (singleLabelPolynomial_monic R N) 1) =
      ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i,
        (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin N) R)) ^ n := by
  let f : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
    MvPolynomial.aeval fun i : Fin N ↦ MvPolynomial.esymm (Fin N) R (i.val + 1)
  have h := adjoinRootEval_map (orientable (n + 1))
    (f : MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) (singleLabelPolynomial_monic R N) 1
  rw [map_one, ← map_one (AdjoinRoot.mk _), adjoinRootEval_orientable_succ_mk_of_eq_prod n _
    (map_singleLabelPolynomial_aeval_esymm R N)] at h
  simpa using h.symm

/-- The handle element of the one-labelled circle algebra, for the sphere trace normalized by `σ`,
is `σ⁻¹ P_N'(c₁)`, the inverse unit times the class of the derivative of the circle polynomial. -/
theorem handleElem_singleLabel (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
      .of_basis (singleLabelBasis R N hN)
    letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
      .of_basis (singleLabelBasis R N hN)
    letI := LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
      (singleLabelSphereTrace R N hN σ)
    singleLabelEquiv R N hN (Coalgebra.handleElem (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)) =
      ((σ⁻¹ : (MvPolynomial (Fin N) R)ˣ) : MvPolynomial (Fin N) R) •
        AdjoinRoot.mk (singleLabelPolynomial R N) (derivative (singleLabelPolynomial R N)) := by
  let : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  let : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  let := LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)
  have := LinearMap.frobeniusCoalgebra_isFrobenius (R := MvPolynomial (Fin N) R)
    (A := CircleAlgebra R N 1) (singleLabelSphereTrace R N hN σ)
  refine (singleLabelEquiv R N hN).eq_symm_apply.mp (Eq.symm ?_)
  refine (Coalgebra.eq_handleElem_iff (R := MvPolynomial (Fin N) R)
    (A := CircleAlgebra R N 1)).mpr fun a ↦ ?_
  refine (LinearMap.congr_fun (LinearMap.frobeniusCoalgebra_counit (R := MvPolynomial (Fin N) R)
    (A := CircleAlgebra R N 1) (singleLabelSphereTrace R N hN σ)) _).trans ?_
  rw [singleLabelSphereTrace_apply, map_mul,
    AlgEquiv.apply_symm_apply, mul_smul_comm, map_smul, smul_eq_mul, Units.mul_inv_cancel_left,
    AdjoinRoot.lastCoeff_mul_mk_derivative]
  exact Algebra.trace_eq_of_algEquiv (singleLabelEquiv R N hN) a

/-- **Comparison with the Chern presentation.** Evaluating a surface with `n` handles in the
one-labelled circle algebra, with the sphere trace normalized by `σ`, is `σ σ⁻ⁿ` times its
evaluation in the quotient by the circle polynomial. At `σ = 1` the two agree. -/
theorem barNatanEval_singleLabel (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) (s : SurfaceType)
    (z : CircleAlgebra R N 1) :
    letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
      .of_basis (singleLabelBasis R N hN)
    letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
      .of_basis (singleLabelBasis R N hN)
    letI := LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
      (singleLabelSphereTrace R N hN σ)
    s.barNatanEval (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) z =
      (σ * σ⁻¹ ^ s.handles : (MvPolynomial (Fin N) R)ˣ) *
        s.adjoinRootEval (singleLabelPolynomial_monic R N) (singleLabelEquiv R N hN z) := by
  let : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  let : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  let := LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)
  have := LinearMap.frobeniusCoalgebra_isFrobenius (R := MvPolynomial (Fin N) R)
    (A := CircleAlgebra R N 1) (singleLabelSphereTrace R N hN σ)
  rw [barNatanEval_apply]
  refine (LinearMap.congr_fun (LinearMap.frobeniusCoalgebra_counit (R := MvPolynomial (Fin N) R)
    (A := CircleAlgebra R N 1) (singleLabelSphereTrace R N hN σ)) _).trans ?_
  rw [singleLabelSphereTrace_apply, map_mul, map_pow, handleElem_singleLabel, _root_.smul_pow,
    mul_smul_comm, map_smul, smul_eq_mul, adjoinRootEval_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, mul_assoc]

/-! ### Rank two -/

private theorem singleLabelPolynomial_two_eq_add :
    singleLabelPolynomial R 2 =
      X ^ 2 + C (-MvPolynomial.X 0) * X + C (MvPolynomial.X 1) := by
  rw [singleLabelPolynomial_two, map_neg]
  ring

/-- At rank two the undecorated one-labelled surfaces of even genus evaluate to zero. -/
theorem adjoinRootEval_singleLabelPolynomial_two_of_even {n : ℕ} (hn : Even n) :
    (orientable n).adjoinRootEval (singleLabelPolynomial_monic R 2) 1 = 0 :=
  adjoinRootEval_quadratic_of_even hn _ (singleLabelPolynomial_two_eq_add R)

/-- At rank two the undecorated one-labelled surface of odd genus `n` evaluates to
`2 (e₁² - 4e₂)^((n-1)/2)`. -/
theorem adjoinRootEval_singleLabelPolynomial_two_of_odd {n : ℕ} (hn : Odd n) :
    (orientable n).adjoinRootEval (singleLabelPolynomial_monic R 2) 1 =
      2 * (MvPolynomial.X 0 ^ 2 - 4 * MvPolynomial.X 1) ^ (n / 2) := by
  rw [adjoinRootEval_quadratic_of_odd hn _ (singleLabelPolynomial_two_eq_add R), neg_sq]

/-! ### The family interpolating between Khovanov's and Lee's theories -/

/-- The **Khovanov–Lee family** of rank-two coefficient systems: the specialization
`R[e₁, e₂] → R[T]` along `x² - T`, that is `e₁ ↦ 0` and `e₂ ↦ -T`. Its value at `T = 0` is the
coefficient system `x²` of Khovanov homology and its value at `T = 1` is Lee's deformation
`x² - 1`. -/
def khovanovLeeSpecialization : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
  coefficientSpecialization R 2 (X ^ 2 - C X)

theorem khovanovLeeSpecialization_def :
    khovanovLeeSpecialization R = coefficientSpecialization R 2 (X ^ 2 - C X) := (rfl)

/-- The Khovanov–Lee family sends `e₁` to `0`. -/
@[simp] theorem khovanovLeeSpecialization_X_zero :
    khovanovLeeSpecialization R (MvPolynomial.X 0) = 0 := by
  simp [khovanovLeeSpecialization, coeff_X_pow]

/-- The Khovanov–Lee family sends `e₂` to `-T`. -/
@[simp] theorem khovanovLeeSpecialization_X_one :
    khovanovLeeSpecialization R (MvPolynomial.X 1) = -X := by
  simp [khovanovLeeSpecialization, coeff_X_pow]

/-- The circle polynomial of the Khovanov–Lee family is `x² - T`. -/
theorem map_singleLabelPolynomial_khovanovLeeSpecialization :
    (singleLabelPolynomial R 2).map
      (khovanovLeeSpecialization R : MvPolynomial (Fin 2) R →+* R[X]) = X ^ 2 - C X := by
  simp [singleLabelPolynomial_two, sub_eq_add_neg]

/-- Evaluating the Khovanov–Lee family at `T = t` gives the coefficient system `x² - t`. -/
theorem aeval_comp_khovanovLeeSpecialization {S : Type*} [CommRing S] [Algebra R S] (t : S) :
    (aeval t).comp (khovanovLeeSpecialization R) =
      coefficientSpecialization R 2 (X ^ 2 - C t) := by
  rw [khovanovLeeSpecialization, ← coefficientSpecialization_map]
  simp

/-- At `T = 1`, after inverting the Vandermonde determinant `-2` of `(1, -1)`, the Khovanov–Lee
family is the split specialization at the roots `(1, -1)`. -/
theorem aeval_one_comp_khovanovLeeSpecialization :
    (aeval 1).comp (khovanovLeeSpecialization R) = splitSpecialization ![(1 : R), -1] := by
  rw [aeval_comp_khovanovLeeSpecialization, splitSpecialization_eq_comp,
    ← coefficientSpecialization_map]
  congr 1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_one, map_X]
  ring

/-- In the Khovanov–Lee family the undecorated surfaces of even genus evaluate to zero. -/
theorem adjoinRootEval_khovanovLee_of_even {n : ℕ} (hn : Even n) :
    (orientable n).adjoinRootEval (monic_X_pow_sub_C (X : R[X]) two_ne_zero) 1 = 0 :=
  adjoinRootEval_quadratic_of_even hn _ (b := 0) (d := -X) (by simp [sub_eq_add_neg])

/-- **The genus values of the Khovanov–Lee family**: the undecorated surface of odd genus `n`
evaluates to `2^n T^((n-1)/2)`. In particular the torus evaluates to `2`, the surface of genus three
to `8T`, and at `T = 0` every surface of odd genus at least three evaluates to zero. -/
theorem adjoinRootEval_khovanovLee_of_odd {n : ℕ} (hn : Odd n) :
    (orientable n).adjoinRootEval (monic_X_pow_sub_C (X : R[X]) two_ne_zero) 1 =
      2 ^ n * X ^ (n / 2) := by
  rw [adjoinRootEval_quadratic_of_odd hn _ (b := 0) (d := -X) (by simp [sub_eq_add_neg])]
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1) / 2 = k by omega, show (0 : R[X]) ^ 2 - 4 * -X = 2 ^ 2 * X by ring,
    mul_pow, ← pow_mul, pow_succ', mul_assoc]

end CircleAlgebra

end TauCeti

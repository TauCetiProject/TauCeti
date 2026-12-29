/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.BaseChange
public import TauCeti.LinearAlgebra.TensorAlgebra.Projection
public import TauCeti.RingTheory.PolynomialLaw.Power
public import TauCeti.RingTheory.PolynomialLaw.TensorProduct
public import TauCeti.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The diagonal tensor polynomial law

The function `m ↦ m ⊗ ⋯ ⊗ m` extends to a homogeneous polynomial law of degree `d` with values
in `TensorPower R d M`. It is constructed by embedding `M` in its tensor algebra, taking the
`d`th power after scalar extension, and projecting to degree `d`. No factorial is inverted.
The law, rather than just its ground values, determines the integral linear comparison
from homogeneous divided powers to tensor powers.

Composing the diagonal law with the linear map on `TensorPower R d M` given by a multilinear map
`f` in `d` variables gives the polynomial law `m ↦ f (m, …, m)`,
`MultilinearMap.toPolynomialLaw f`. After scalar extension to `S` it is the diagonal value of the
`S`-multilinear extension of `f` (`MultilinearMap.toPolynomialLaw_toFun`).

The construction uses Mathlib's tensor algebra decomposition by Eric Wieser and its
polynomial laws by Antoine Chambert-Loir and María Inés de Frutos-Fernández. For the
comparison with divided powers see Roby, *Lois polynômes et lois formelles en théorie des
modules* (1963), Chapter IV, Theorem 2.
-/

public noncomputable section

open TensorProduct

universe u

namespace TensorPower

variable {R : Type u} [CommSemiring R] {M N : Type*}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The homogeneous degree-`d` polynomial law taking a vector to its pure tensor power. -/
def diagonalLaw (R : Type u) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]
    (d : ℕ) : M →ₚₗ[R] TensorPower R d M :=
  (TensorAlgebra.tensorPowerProjection d).toPolynomialLaw.comp
    ((PolynomialLaw.power R (TensorAlgebra R M) d).comp
      (TensorAlgebra.ι R).toPolynomialLaw)

/-- On any scalar extension, the diagonal law is the degree-`d` projection of the `d`th power
of the scalar-extended tensor algebra generator. -/
theorem diagonalLaw_toFun (d : ℕ) (S : Type*) [CommSemiring S] [Algebra R S]
    (x : S ⊗[R] M) :
    (diagonalLaw R M d).toFun S x =
      (TensorAlgebra.tensorPowerProjection d).baseChange S
        (((TensorAlgebra.ι R).baseChange S x) ^ d) := by
  simp [diagonalLaw]

/-- The ground value of the diagonal law is the pure tensor, with coefficient one. -/
@[simp]
theorem ground_diagonalLaw (d : ℕ) (m : M) :
    (diagonalLaw R M d).ground m = PiTensorProduct.tprod R (fun _ : Fin d ↦ m) := by
  simp [PolynomialLaw.ground_apply, PolynomialLaw.toFun'_eq_toFun, diagonalLaw_toFun,
    Algebra.TensorProduct.tmul_pow]

/-- The diagonal tensor law is homogeneous of degree `d`. -/
theorem isHomogeneousOfDegree_diagonalLaw (d : ℕ) :
    (diagonalLaw R M d).IsHomogeneousOfDegree d := by
  simpa only [diagonalLaw, Nat.one_mul, Nat.mul_one] using
    (LinearMap.isHomogeneousOfDegree_toPolynomialLaw
      (TensorAlgebra.tensorPowerProjection (R := R) (M := M) d)).comp
      ((PolynomialLaw.isHomogeneousOfDegree_power d).comp
        (TensorAlgebra.ι R (M := M)).isHomogeneousOfDegree_toPolynomialLaw)

/-- On a pure scalar tensor, the diagonal law raises the scalar to the `d`th power. -/
@[simp]
theorem diagonalLaw_toFun_tmul (d : ℕ) (S : Type*) [CommSemiring S] [Algebra R S]
    (s : S) (m : M) :
    (diagonalLaw R M d).toFun S (s ⊗ₜ[R] m) =
      (s ^ d) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin d ↦ m) := by
  simp [diagonalLaw_toFun, Algebra.TensorProduct.tmul_pow]

/-- The diagonal law on a finite sum of pure tensors: `(∑ⱼ sⱼ ⊗ mⱼ)^{⊗ d}` is the sum over
all words `w : Fin d → ι` with letters in `F` of `(∏ₜ s_{w t}) ⊗ (m_{w 0} ⊗ ⋯ ⊗ m_{w (d - 1)})`. -/
theorem diagonalLaw_toFun_sum_tmul (d : ℕ) (S : Type*) [CommSemiring S] [Algebra R S]
    {ι : Type*} (F : Finset ι) (s : ι → S) (m : ι → M) :
    (diagonalLaw R M d).toFun S (∑ j ∈ F, s j ⊗ₜ[R] m j) =
      ∑ w ∈ Fintype.piFinset fun _ : Fin d ↦ F,
        (∏ t, s (w t)) ⊗ₜ[R] PiTensorProduct.tprod R fun t ↦ m (w t) := by
  classical
  -- expand the `d`th power in `S ⊗[R] TensorAlgebra R M` as a multilinear map in `d` slots
  have hpow : (∑ j ∈ F, s j ⊗ₜ[R] TensorAlgebra.ι R (m j)) ^ d =
      ∑ w ∈ Fintype.piFinset fun _ : Fin d ↦ F,
        (∏ t, s (w t)) ⊗ₜ[R] TensorAlgebra.tprod R M d fun t ↦ m (w t) := by
    rw [← MultilinearMap.mkPiAlgebraFin_apply_const (R := S), MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [MultilinearMap.mkPiAlgebraFin_apply, TauCeti.list_prod_ofFn_tmul,
      List.prod_ofFn, TensorAlgebra.tprod_apply]
  simp only [diagonalLaw_toFun, map_sum, LinearMap.baseChange_tmul, hpow,
    TensorAlgebra.tensorPowerProjection_tprod_self]

-- The word-sum argument is adapted from https://github.com/TauCetiProject/TauCeti/pull/58802.
/-- Concatenating the pointwise tensor product of two diagonal laws gives the diagonal law
in the sum of the degrees. -/
theorem _root_.TauCeti.TensorPower.toPolynomialLaw_mulEquiv_comp_tmul_diagonalLaw (a b : ℕ) :
    (TensorPower.mulEquiv (R := R) (M := M) (n := a) (m := b)).toLinearMap.toPolynomialLaw.comp
        ((diagonalLaw R M a).tmul (diagonalLaw R M b)) = diagonalLaw R M (a + b) := by
  classical
  ext S _ _ x
  obtain ⟨n, s, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  simp only [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, PolynomialLaw.tmul_toFun, diagonalLaw_toFun_sum_tmul,
    Fintype.piFinset_univ, sum_tmul, tmul_sum, map_sum,
    AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun ⟨v, w⟩ ↦ ?_
  have happ : Fin.append (fun i ↦ m (v i)) (fun i ↦ m (w i)) =
      fun i ↦ m (Fin.append v w i) :=
    (Fin.comp_append m v w).symm
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, happ]

/-- The diagonal law is natural under linear maps, as a law on all scalar extensions. -/
theorem diagonalLaw_comp_toPolynomialLaw (d : ℕ) (f : M →ₗ[R] N) :
    (diagonalLaw R N d).comp f.toPolynomialLaw =
      (PiTensorProduct.map fun _ : Fin d ↦ f).toPolynomialLaw.comp (diagonalLaw R M d) := by
  let F := TensorAlgebra.lift R ((TensorAlgebra.ι R).comp f)
  have hι : (TensorAlgebra.ι R).comp f = F.toLinearMap.comp (TensorAlgebra.ι R) := by
    ext m
    simp [F]
  have hp := TensorAlgebra.tensorPowerProjection_comp_lift d f
  calc
    _ = (TensorAlgebra.tensorPowerProjection d).toPolynomialLaw.comp
        ((PolynomialLaw.power R (TensorAlgebra R N) d).comp
          ((TensorAlgebra.ι R).comp f).toPolynomialLaw) := by
      simp only [diagonalLaw, PolynomialLaw.comp_assoc, LinearMap.toPolynomialLaw_comp]
    _ = ((TensorAlgebra.tensorPowerProjection d).comp F.toLinearMap).toPolynomialLaw.comp
        ((PolynomialLaw.power R (TensorAlgebra R M) d).comp
          (TensorAlgebra.ι R).toPolynomialLaw) := by
      rw [hι, LinearMap.toPolynomialLaw_comp,
        PolynomialLaw.comp_assoc _ _ (PolynomialLaw.power R (TensorAlgebra R N) d),
        PolynomialLaw.power_comp_toPolynomialLaw]
      simp only [PolynomialLaw.comp_assoc, LinearMap.toPolynomialLaw_comp]
    _ = _ := by
      rw [hp]
      simp only [diagonalLaw, LinearMap.toPolynomialLaw_comp, PolynomialLaw.comp_assoc]

end TensorPower

namespace MultilinearMap

variable {R : Type u} [CommSemiring R] {M : Type*} {N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {d : ℕ}

/-- The polynomial law `m ↦ f (m, …, m)` of a multilinear map `f` in `d` variables. -/
def toPolynomialLaw (f : (Fin d → M) →ₘₗ[R] N) : M →ₚₗ[R] N :=
  (PiTensorProduct.lift f).toPolynomialLaw.comp (TensorPower.diagonalLaw R M d)

/-- The law of `f` is the diagonal tensor law followed by the linear map on tensor powers given by
`f`. -/
theorem toPolynomialLaw_def (f : (Fin d → M) →ₘₗ[R] N) :
    f.toPolynomialLaw =
      (PiTensorProduct.lift f).toPolynomialLaw.comp (TensorPower.diagonalLaw R M d) :=
  (rfl)

/-- After scalar extension to `S`, the law `m ↦ f (m, …, m)` is the diagonal value of the
`S`-multilinear extension of `f`, with values in `S ⊗[R] N`. -/
theorem toPolynomialLaw_toFun (f : (Fin d → M) →ₘₗ[R] N) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    f.toPolynomialLaw.toFun S x =
      ((TensorProduct.mk R S N 1).compMultilinearMap f).liftBaseChange S fun _ ↦ x := by
  classical
  obtain ⟨n, s, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  rw [toPolynomialLaw, PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    TensorPower.diagonalLaw_toFun_sum_tmul, Fintype.piFinset_univ, _root_.map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [smul_tmul']

/-- The ground map of the law of `f` is `m ↦ f (m, …, m)`. -/
@[simp]
theorem ground_toPolynomialLaw (f : (Fin d → M) →ₘₗ[R] N) (m : M) :
    f.toPolynomialLaw.ground m = f fun _ ↦ m := by
  simp [toPolynomialLaw]

/-- The law `m ↦ f (m, …, m)` of a multilinear map in `d` variables is homogeneous of
degree `d`. -/
theorem isHomogeneousOfDegree_toPolynomialLaw (f : (Fin d → M) →ₘₗ[R] N) :
    f.toPolynomialLaw.IsHomogeneousOfDegree d := by
  simpa [toPolynomialLaw] using
    (LinearMap.isHomogeneousOfDegree_toPolynomialLaw (PiTensorProduct.lift f)).comp
      (TensorPower.isHomogeneousOfDegree_diagonalLaw d)

/-- The law of a multilinear map `f` precomposed with a linear map `g` in every variable is the law
of `f` precomposed with `g`. -/
theorem toPolynomialLaw_compLinearMap {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : (Fin d → M) →ₘₗ[R] N) (g : M' →ₗ[R] M) :
    (f.compLinearMap fun _ ↦ g).toPolynomialLaw = f.toPolynomialLaw.comp g.toPolynomialLaw := by
  rw [toPolynomialLaw, toPolynomialLaw, ← PolynomialLaw.comp_assoc,
    TensorPower.diagonalLaw_comp_toPolynomialLaw, PolynomialLaw.comp_assoc,
    ← LinearMap.toPolynomialLaw_comp, PiTensorProduct.lift_comp_map]

/-- The law of `f` followed by a linear map `g` is the law of `g ∘ f`. -/
theorem _root_.LinearMap.toPolynomialLaw_compMultilinearMap {P : Type*} [AddCommMonoid P]
    [Module R P] (g : N →ₗ[R] P) (f : (Fin d → M) →ₘₗ[R] N) :
    (g.compMultilinearMap f).toPolynomialLaw = g.toPolynomialLaw.comp f.toPolynomialLaw := by
  rw [toPolynomialLaw, toPolynomialLaw, PolynomialLaw.comp_assoc, ← LinearMap.toPolynomialLaw_comp]
  congr 2
  ext
  simp

end MultilinearMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Generalized interior product on exterior algebras

For a commutative ring `R`, `R`-modules `M` and `N`, and an `R`-linear map `φ : M →ₗ[R] N`,
Katz ([Kat72, (1.2.2.1)–(1.2.2.2)]) defines the **generalized interior product**
`I(φ) : ⋀^v M → N ⊗[R] ⋀^{v-1} M` by
`I(φ)(m₁ ∧ … ∧ m_v) = ∑_{j=1}^v (-1)^{j-1} φ(m_j) ⊗ (m₁ ∧ … ∧ m̂_j ∧ … ∧ m_v)`.

Following Mathlib's `CliffordAlgebra.contractLeftAux` and `CliffordAlgebra.foldr'` construction of
`CliffordAlgebra.contractLeft`, this file constructs `ExteriorAlgebra.generalizedContractLeft`
as an `R`-linear map `(M →ₗ[R] N) →ₗ[R] ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M`,
establishes its twisted Leibniz rule, naturality in both `M` and `N`, specialization to
`CliffordAlgebra.contractLeft` when `N = R`, the explicit alternating-sum formula on
`ExteriorAlgebra.ιMulti`, and the graded restriction
`ExteriorAlgebra.exteriorPowerGeneralizedContractLeft n`, a linear map
`(M →ₗ[R] N) →ₗ[R] ⋀[R]^(n + 1) M →ₗ[R] N ⊗[R] ⋀[R]^n M`.

## Main definitions

* `ExteriorAlgebra.generalizedContractLeft`: the `R`-linear map
  `(M →ₗ[R] N) →ₗ[R] ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M` sending `φ` to the
  degree-`-1` twisted derivation `I(φ)`.
* `ExteriorAlgebra.exteriorPowerGeneralizedContractLeft`: the graded degree-`-1` map
  `(M →ₗ[R] N) →ₗ[R] ⋀[R]^(n + 1) M →ₗ[R] N ⊗[R] ⋀[R]^n M`.

## Main results

* `ExteriorAlgebra.generalizedContractLeft_algebraMap`, `generalizedContractLeft_one`: vanishes
  on scalars (`0`-forms) and on `1`.
* `ExteriorAlgebra.generalizedContractLeft_ι`: sends `ι R m` to `φ m ⊗ₜ 1`.
* `ExteriorAlgebra.generalizedContractLeft_ι_mul`: action on `ι R m * x`.
* `ExteriorAlgebra.generalizedContractLeft_mul`: twisted Leibniz rule
  `I(φ)(x * y) = (id ⊗ (· * y))(I(φ) x) + (id ⊗ (involute x * ·))(I(φ) y)`.
* `ExteriorAlgebra.rTensor_generalizedContractLeft`: naturality in `N` along `ψ : N →ₗ[R] P`.
* `ExteriorAlgebra.lTensor_map_generalizedContractLeft`: naturality in `M` along `f : M →ₗ[R] M'`.
* `ExteriorAlgebra.lid_generalizedContractLeft`: specialization `N = R` recovers
  `CliffordAlgebra.contractLeft`.
* `ExteriorAlgebra.generalizedContractLeft_ιMulti`: alternating-sum formula on
  `ExteriorAlgebra.ιMulti R (n + 1) v`.
* `ExteriorAlgebra.exteriorPowerGeneralizedContractLeft_apply_ιMulti`,
  `ExteriorAlgebra.lTensor_subtype_exteriorPowerGeneralizedContractLeft`: alternating-sum formula
  and compatibility with `generalizedContractLeft`.
* `ExteriorAlgebra.rTensor_exteriorPowerGeneralizedContractLeft`,
  `ExteriorAlgebra.lTensor_map_exteriorPowerGeneralizedContractLeft`,
  `ExteriorAlgebra.coe_lid_exteriorPowerGeneralizedContractLeft`: naturality of the graded map in
  `N` and in `M`, and its specialization `N = R`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, (1.2.2.1)–(1.2.2.2).
-/

public section

open CliffordAlgebra TensorProduct

namespace ExteriorAlgebra

section Basic

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Auxiliary step map for `generalizedContractLeft`, following Mathlib's
`CliffordAlgebra.contractLeftAux`. -/
private def generalizedContractLeftAux (φ : M →ₗ[R] N) :
    M →ₗ[R] ExteriorAlgebra R M × (N ⊗[R] ExteriorAlgebra R M) →ₗ[R]
      N ⊗[R] ExteriorAlgebra R M where
  toFun m :=
    (TensorProduct.mk R N (ExteriorAlgebra R M) (φ m)).comp
        (LinearMap.fst R (ExteriorAlgebra R M) (N ⊗[R] ExteriorAlgebra R M)) -
      (LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))).comp
        (LinearMap.snd R (ExteriorAlgebra R M) (N ⊗[R] ExteriorAlgebra R M))
  map_add' m₁ m₂ := by
    refine LinearMap.ext fun ⟨x, z⟩ ↦ ?_
    have hadd : LinearMap.mulLeft R (ExteriorAlgebra.ι R m₁ + ExteriorAlgebra.ι R m₂) =
        LinearMap.mulLeft R (ExteriorAlgebra.ι R m₁) +
          LinearMap.mulLeft R (ExteriorAlgebra.ι R m₂) :=
      map_add (LinearMap.mul R (ExteriorAlgebra R M)) _ _
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, TensorProduct.mk_apply, map_add, hadd, LinearMap.lTensor_add]
    abel
  map_smul' r m := by
    refine LinearMap.ext fun ⟨x, z⟩ ↦ ?_
    have hsmul : LinearMap.mulLeft R (r • ExteriorAlgebra.ι R m) =
        r • LinearMap.mulLeft R (ExteriorAlgebra.ι R m) :=
      map_smul (LinearMap.mul R (ExteriorAlgebra R M)) r _
    simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.mk_apply, map_smul, hsmul,
      LinearMap.lTensor_smul, smul_sub]

private theorem generalizedContractLeftAux_apply (φ : M →ₗ[R] N) (m : M)
    (x : ExteriorAlgebra R M) (z : N ⊗[R] ExteriorAlgebra R M) :
    generalizedContractLeftAux φ m (x, z) =
      φ m ⊗ₜ[R] x - LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) z :=
  rfl

private theorem generalizedContractLeftAux_sq (φ : M →ₗ[R] N) (m : M)
    (x : ExteriorAlgebra R M) (z : N ⊗[R] ExteriorAlgebra R M) :
    generalizedContractLeftAux φ m
        (ExteriorAlgebra.ι R m * x, generalizedContractLeftAux φ m (x, z)) =
      (0 : QuadraticForm R M) m • z := by
  simp only [generalizedContractLeftAux_apply, zero_apply, zero_smul, map_sub,
    LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, sub_sub_cancel, ← LinearMap.lTensor_comp_apply,
    ← LinearMap.mulLeft_mul, ExteriorAlgebra.ι_sq_zero, LinearMap.mulLeft_zero_eq_zero,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

private noncomputable def generalizedContractLeftFun (φ : M →ₗ[R] N) :
    ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M :=
  CliffordAlgebra.foldr' (0 : QuadraticForm R M) (generalizedContractLeftAux φ)
    (generalizedContractLeftAux_sq φ) 0

private theorem generalizedContractLeftFun_algebraMap (φ : M →ₗ[R] N) (r : R) :
    generalizedContractLeftFun φ (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [generalizedContractLeftFun, CliffordAlgebra.foldr'_algebraMap, smul_zero]

private theorem generalizedContractLeftFun_ι_mul (φ : M →ₗ[R] N) (m : M)
    (x : ExteriorAlgebra R M) :
    generalizedContractLeftFun φ (ExteriorAlgebra.ι R m * x) =
      φ m ⊗ₜ[R] x -
        LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
          (generalizedContractLeftFun φ x) := by
  simpa only [generalizedContractLeftFun, generalizedContractLeftAux_apply] using
    CliffordAlgebra.foldr'_ι_mul (0 : QuadraticForm R M) (generalizedContractLeftAux φ)
      (generalizedContractLeftAux_sq φ) 0 m x

/-- The **generalized interior product**
`I(φ) : ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M`
bundled linearly in `φ : M →ₗ[R] N` ([Kat72, (1.2.2.1)–(1.2.2.2)]). -/
noncomputable def generalizedContractLeft :
    (M →ₗ[R] N) →ₗ[R] ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M where
  toFun := generalizedContractLeftFun
  map_add' φ₁ φ₂ := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [LinearMap.add_apply, generalizedContractLeftFun_algebraMap, add_zero]
    | add a b iha ihb =>
      simp only [LinearMap.add_apply, map_add] at iha ihb ⊢
      rw [iha, ihb]
    | ι_mul a m iha =>
      simp only [LinearMap.add_apply, generalizedContractLeftFun_ι_mul, add_tmul] at iha ⊢
      rw [iha, map_add]
      abel
  map_smul' r φ := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using CliffordAlgebra.left_induction with
    | algebraMap c =>
      simp only [RingHom.id_apply, LinearMap.smul_apply, generalizedContractLeftFun_algebraMap,
        smul_zero]
    | add a b iha ihb =>
      simp only [RingHom.id_apply, LinearMap.smul_apply, map_add] at iha ihb ⊢
      rw [iha, ihb]
    | ι_mul a m iha =>
      simp only [RingHom.id_apply, LinearMap.smul_apply, generalizedContractLeftFun_ι_mul,
        smul_tmul', smul_sub] at iha ⊢
      rw [iha, map_smul]

/-- `generalizedContractLeft` vanishes on scalars (`0`-forms). -/
@[simp]
theorem generalizedContractLeft_algebraMap (φ : M →ₗ[R] N) (r : R) :
    generalizedContractLeft φ (algebraMap R (ExteriorAlgebra R M) r) = 0 :=
  generalizedContractLeftFun_algebraMap φ r

/-- `generalizedContractLeft` vanishes on `1`. -/
@[simp]
theorem generalizedContractLeft_one (φ : M →ₗ[R] N) :
    generalizedContractLeft φ 1 = 0 := by
  simpa only [map_one] using generalizedContractLeft_algebraMap φ 1

/-- Action of `generalizedContractLeft` on a left product `ι R m * x`. -/
theorem generalizedContractLeft_ι_mul (φ : M →ₗ[R] N) (m : M) (x : ExteriorAlgebra R M) :
    generalizedContractLeft φ (ExteriorAlgebra.ι R m * x) =
      φ m ⊗ₜ[R] x -
        LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
          (generalizedContractLeft φ x) :=
  generalizedContractLeftFun_ι_mul φ m x

/-- `generalizedContractLeft` sends a degree-one generator `ι R m` to `φ m ⊗ₜ 1`. -/
@[simp]
theorem generalizedContractLeft_ι (φ : M →ₗ[R] N) (m : M) :
    generalizedContractLeft φ (ExteriorAlgebra.ι R m) = φ m ⊗ₜ[R] 1 := by
  simpa only [mul_one, generalizedContractLeft_one, map_zero, sub_zero] using
    generalizedContractLeft_ι_mul φ m 1

/-- **Twisted Leibniz rule for `generalizedContractLeft`**:
`I(φ)(x * y) = (id ⊗ (· * y))(I(φ) x) + (id ⊗ (involute x * ·))(I(φ) y)`. -/
theorem generalizedContractLeft_mul (φ : M →ₗ[R] N) (x y : ExteriorAlgebra R M) :
    generalizedContractLeft φ (x * y) =
      LinearMap.lTensor N (LinearMap.mulRight R y) (generalizedContractLeft φ x) +
        LinearMap.lTensor N
          (LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) x))
          (generalizedContractLeft φ y) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have hmul : LinearMap.mulLeft R (algebraMap R (ExteriorAlgebra R M) r) =
        r • LinearMap.id := LinearMap.ext fun _ ↦ (Algebra.smul_def r _).symm
    simp only [← Algebra.smul_def, map_smul, generalizedContractLeft_algebraMap, map_zero,
      zero_add, involute.commutes, hmul, LinearMap.lTensor_smul, LinearMap.lTensor_id,
      LinearMap.smul_apply, LinearMap.id_apply]
  | add a b iha ihb =>
    have hadd : LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) a +
          involute (Q := (0 : QuadraticForm R M)) b) =
        LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) a) +
          LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) b) :=
      map_add (LinearMap.mul R (ExteriorAlgebra R M)) _ _
    simp only [add_mul, map_add, iha, ihb, hadd, LinearMap.lTensor_add, LinearMap.add_apply]
    abel
  | ι_mul a m iha =>
    have hcomm : LinearMap.mulRight R y ∘ₗ LinearMap.mulLeft R (ExteriorAlgebra.ι R m) =
        LinearMap.mulLeft R (ExteriorAlgebra.ι R m) ∘ₗ LinearMap.mulRight R y :=
      (LinearMap.commute_mulLeft_right (ExteriorAlgebra.ι R m) y).eq.symm
    have hmulneg : LinearMap.mulLeft R
          (-(ExteriorAlgebra.ι R m * involute (Q := (0 : QuadraticForm R M)) a)) =
        -(LinearMap.mulLeft R (ExteriorAlgebra.ι R m) ∘ₗ
          LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) a)) := by
      rw [show LinearMap.mulLeft R
          (-(ExteriorAlgebra.ι R m * involute (Q := (0 : QuadraticForm R M)) a)) =
          -LinearMap.mulLeft R (ExteriorAlgebra.ι R m * involute (Q := (0 : QuadraticForm R M)) a)
          from map_neg (LinearMap.mul R (ExteriorAlgebra R M)) _, LinearMap.mulLeft_mul]
    simp only [mul_assoc, generalizedContractLeft_ι_mul, iha, map_sub, map_add, map_mul,
      involute_ι, neg_mul, hmulneg, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
      LinearMap.lTensor_neg, LinearMap.neg_apply, ← LinearMap.lTensor_comp_apply, hcomm]
    abel

/-- Naturality of `generalizedContractLeft` in the target module `N`. -/
theorem rTensor_generalizedContractLeft (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) :
    LinearMap.rTensor (ExteriorAlgebra R M) ψ (generalizedContractLeft φ x) =
      generalizedContractLeft (ψ ∘ₗ φ) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b iha ihb =>
    simp only [generalizedContractLeft_mul, map_add,
      ← LinearMap.lTensor_rTensor_comm, iha, ihb]
  | add a b iha ihb => simp only [map_add, ihb, iha]

/-- Naturality of `generalizedContractLeft` in the source module `M`. -/
theorem lTensor_map_generalizedContractLeft {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') (φ : M' →ₗ[R] N) (x : ExteriorAlgebra R M) :
    LinearMap.lTensor N (ExteriorAlgebra.map f).toLinearMap
        (generalizedContractLeft (φ ∘ₗ f) x) =
      generalizedContractLeft φ (ExteriorAlgebra.map f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | ι_mul a m iha =>
    have hcomm : (ExteriorAlgebra.map f).toLinearMap ∘ₗ
          LinearMap.mulLeft R (ExteriorAlgebra.ι R m) =
        LinearMap.mulLeft R (ExteriorAlgebra.ι R (f m)) ∘ₗ
          (ExteriorAlgebra.map f).toLinearMap :=
      LinearMap.ext fun y ↦ by simp
    simp only [generalizedContractLeft_ι_mul, map_mul, ExteriorAlgebra.map_apply_ι, map_sub,
      LinearMap.lTensor_tmul, ← LinearMap.lTensor_comp_apply, hcomm, ← iha]
    rfl

/-- Specializing `N = R` recovers the ordinary left contraction `CliffordAlgebra.contractLeft`. -/
@[simp]
theorem lid_generalizedContractLeft (φ : Module.Dual R M) (x : ExteriorAlgebra R M) :
    TensorProduct.lid R (ExteriorAlgebra R M) (generalizedContractLeft φ x) =
      contractLeft (Q := (0 : QuadraticForm R M)) φ x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [Algebra.algebraMap_eq_smul_one]
  | mul a b iha ihb =>
    simp only [generalizedContractLeft_mul, contractLeft_mul, map_add,
      LinearMap.lid_lTensor_apply, iha, ihb,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  | add a b iha ihb => simp only [map_add, iha, ihb]

/-- `generalizedContractLeft` annihilates the zeroth exterior power `⋀[R]^0 M`. -/
theorem generalizedContractLeft_eq_zero_of_mem_exteriorPower_zero (φ : M →ₗ[R] N)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^0 M) :
    generalizedContractLeft φ x = 0 := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
  exact generalizedContractLeft_algebraMap φ r

/-- **Alternating-sum formula for `generalizedContractLeft`** ([Kat72, (1.2.2.1)–(1.2.2.2)]):
`I(φ)(v₀ ∧ ⋯ ∧ vₙ) = ∑ᵢ (-1)^i • (φ(vᵢ) ⊗ (v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₙ))`. -/
theorem generalizedContractLeft_ιMulti (φ : M →ₗ[R] N) {n : ℕ} (v : Fin (n + 1) → M) :
    generalizedContractLeft φ (ExteriorAlgebra.ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
        (φ (v i) ⊗ₜ[R] ExteriorAlgebra.ιMulti R n (i.removeNth v)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrem (i : Fin (n + 1)) : ExteriorAlgebra.ιMulti R (n + 1) (i.succ.removeNth v) =
        ExteriorAlgebra.ι R (v 0) *
          ExteriorAlgebra.ιMulti R n (i.removeNth (Matrix.vecTail v)) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      congr 2
      ext j
      simp [Matrix.vecTail, Fin.removeNth_apply, Fin.succ_succAbove_succ]
    rw [ExteriorAlgebra.ιMulti_succ_apply, generalizedContractLeft_ι_mul, ih,
      Fin.sum_univ_succ (n := n + 1), map_sum]
    simp only [map_smul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hrem,
      sub_eq_add_neg, ← Finset.sum_neg_distrib, Matrix.vecTail, Function.comp_def]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_def]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- The graded **generalized interior product**
`I(φ) : ⋀[R]^(n + 1) M →ₗ[R] N ⊗[R] ⋀[R]^n M` ([Kat72, (1.2.2.1)–(1.2.2.2)]), bundled linearly in
`φ : M →ₗ[R] N`. -/
noncomputable def exteriorPowerGeneralizedContractLeft (n : ℕ) :
    (M →ₗ[R] N) →ₗ[R] ⋀[R]^(n + 1) M →ₗ[R] N ⊗[R] ⋀[R]^n M where
  toFun φ :=
    exteriorPower.alternatingMapLinearEquiv <|
      AlternatingMap.alternatizeUncurryFin
        { toFun m := (TensorProduct.mk R N (⋀[R]^n M) (φ m)).compAlternatingMap
            (exteriorPower.ιMulti R n)
          map_add' m₁ m₂ := by ext v; simp
          map_smul' r m := by ext v; simp [smul_tmul'] }
  map_add' φ₁ φ₂ := by
    apply exteriorPower.alternatingMapLinearEquiv.symm.injective
    ext v
    simp [AlternatingMap.alternatizeUncurryFin_apply, Finset.sum_add_distrib]
  map_smul' r φ := by
    apply exteriorPower.alternatingMapLinearEquiv.symm.injective
    ext v
    simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compAlternatingMap_apply,
      TensorProduct.mk_apply, RingHom.id_apply, smul_tmul', Finset.smul_sum,
      exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]

/-- Action of `exteriorPowerGeneralizedContractLeft` on a decomposable wedge
`exteriorPower.ιMulti R (n + 1) v`. -/
@[simp]
theorem exteriorPowerGeneralizedContractLeft_apply_ιMulti (n : ℕ) (φ : M →ₗ[R] N)
    (v : Fin (n + 1) → M) :
    exteriorPowerGeneralizedContractLeft n φ (exteriorPower.ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
        (φ (v i) ⊗ₜ[R] exteriorPower.ιMulti R n (i.removeNth v)) := by
  simp only [exteriorPowerGeneralizedContractLeft, LinearMap.coe_mk, AddHom.coe_mk,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply, LinearMap.compAlternatingMap_apply,
    TensorProduct.mk_apply, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Compatibility of the graded map `exteriorPowerGeneralizedContractLeft` with
`generalizedContractLeft` under the inclusion `N ⊗[R] ⋀[R]^n M → N ⊗[R] ExteriorAlgebra R M`. -/
@[simp]
theorem lTensor_subtype_exteriorPowerGeneralizedContractLeft (n : ℕ) (φ : M →ₗ[R] N)
    (x : ⋀[R]^(n + 1) M) :
    LinearMap.lTensor N (⋀[R]^n M).subtype (exteriorPowerGeneralizedContractLeft n φ x) =
      generalizedContractLeft φ x.val := by
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (n + 1) (M := M))) :=
    exteriorPower.mem_span_ιMulti x
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    rw [exteriorPowerGeneralizedContractLeft_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      generalizedContractLeft_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [exteriorPower.ιMulti_apply_coe]
  · simp
  · intro u w _ _ ihu ihw
    simp only [map_add, Submodule.coe_add, ihu, ihw]
  · intro r u _ ihu
    simp only [map_smul, SetLike.val_smul, ihu]

/-- Naturality of `exteriorPowerGeneralizedContractLeft` in the target module `N`. -/
theorem rTensor_exteriorPowerGeneralizedContractLeft (n : ℕ) (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N)
    (x : ⋀[R]^(n + 1) M) :
    LinearMap.rTensor (⋀[R]^n M) ψ (exteriorPowerGeneralizedContractLeft n φ x) =
      exteriorPowerGeneralizedContractLeft n (ψ ∘ₗ φ) x := by
  suffices h : LinearMap.rTensor (⋀[R]^n M) ψ ∘ₗ exteriorPowerGeneralizedContractLeft n φ =
      exteriorPowerGeneralizedContractLeft n (ψ ∘ₗ φ) from LinearMap.congr_fun h x
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPowerGeneralizedContractLeft_apply_ιMulti, map_sum, map_smul, LinearMap.rTensor_tmul]

/-- Naturality of `exteriorPowerGeneralizedContractLeft` in the source module `M`. -/
theorem lTensor_map_exteriorPowerGeneralizedContractLeft {M' : Type*} [AddCommGroup M']
    [Module R M'] (n : ℕ) (f : M →ₗ[R] M') (φ : M' →ₗ[R] N) (x : ⋀[R]^(n + 1) M) :
    LinearMap.lTensor N (exteriorPower.map n f)
        (exteriorPowerGeneralizedContractLeft n (φ ∘ₗ f) x) =
      exteriorPowerGeneralizedContractLeft n φ (exteriorPower.map (n + 1) f x) := by
  suffices h : LinearMap.lTensor N (exteriorPower.map n f) ∘ₗ
        exteriorPowerGeneralizedContractLeft n (φ ∘ₗ f) =
      exteriorPowerGeneralizedContractLeft n φ ∘ₗ exteriorPower.map (n + 1) f from
    LinearMap.congr_fun h x
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPowerGeneralizedContractLeft_apply_ιMulti, map_sum, map_smul, LinearMap.lTensor_tmul,
    exteriorPower.map_apply_ιMulti]
  rfl

/-- For `N = R`, the graded generalized interior product is the ordinary left contraction
`CliffordAlgebra.contractLeft`. -/
@[simp]
theorem coe_lid_exteriorPowerGeneralizedContractLeft (n : ℕ) (φ : Module.Dual R M)
    (x : ⋀[R]^(n + 1) M) :
    (TensorProduct.lid R (⋀[R]^n M) (exteriorPowerGeneralizedContractLeft n φ x) :
        ExteriorAlgebra R M) =
      contractLeft (Q := (0 : QuadraticForm R M)) φ x := by
  rw [← lid_generalizedContractLeft, ← lTensor_subtype_exteriorPowerGeneralizedContractLeft,
    LinearMap.lid_lTensor_apply, Submodule.subtype_apply]

/-- **Degree-`-1` property of `generalizedContractLeft`**: it carries `⋀[R]^(n + 1) M` into
the image of `N ⊗[R] ⋀[R]^n M` inside `N ⊗[R] ExteriorAlgebra R M`. -/
theorem generalizedContractLeft_mem_exteriorPower (φ : M →ₗ[R] N) {n : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n + 1) M) :
    generalizedContractLeft φ x ∈
      LinearMap.range (LinearMap.lTensor N (⋀[R]^n M).subtype) :=
  ⟨exteriorPowerGeneralizedContractLeft n φ ⟨x, hx⟩,
    lTensor_subtype_exteriorPowerGeneralizedContractLeft n φ ⟨x, hx⟩⟩

end Basic

end ExteriorAlgebra

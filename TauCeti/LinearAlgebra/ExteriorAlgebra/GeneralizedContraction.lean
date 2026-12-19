/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Generalized interior product on exterior algebras

For a commutative ring `R`, `R`-modules `M` and `N`, and an `R`-linear map `φ : M →ₗ[R] N`,
Katz ([Kat72, (1.2.2.1)–(1.2.2.2)]) defines the **generalized interior product**
`I(φ) : ⋀^v M → N ⊗[R] ⋀^{v-1} M` by
`I(φ)(m₁ ∧ … ∧ m_v) = ∑_{j=1}^v (-1)^{j-1} φ(m_j) ⊗ (m₁ ∧ … ∧ m̂_j ∧ … ∧ m_v)`.

Following Mathlib's `CliffordAlgebra.contractLeftAux` and `CliffordAlgebra.foldr'` construction of
`CliffordAlgebra.contractLeft`, this file constructs `ExteriorAlgebra.generalizedContractLeft φ`
as an `R`-linear map `ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M`, establishes its
twisted Leibniz rule, linearity in `φ`, naturality in both `M` and `N`, specialization to
`CliffordAlgebra.contractLeft` when `N = R`, degree-`-1` property on exterior powers, and the
explicit alternating-sum formula on `ExteriorAlgebra.ιMulti`.

## Main definitions

* `ExteriorAlgebra.generalizedContractLeft`: for `φ : M →ₗ[R] N`, the degree-`-1`
  twisted derivation `ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M`.

## Main results

* `ExteriorAlgebra.generalizedContractLeft_algebraMap`: vanishes on scalars (`0`-forms).
* `ExteriorAlgebra.generalizedContractLeft_ι`: sends `ι R m` to `φ m ⊗ₜ 1`.
* `ExteriorAlgebra.generalizedContractLeft_ι_mul`: action on `ι R m * x`.
* `ExteriorAlgebra.generalizedContractLeft_mul`: twisted Leibniz rule
  `I(φ)(x * y) = (id ⊗ (· * y))(I(φ) x) + (id ⊗ (involute x * ·))(I(φ) y)`.
* `ExteriorAlgebra.generalizedContractLeft_zero`, `generalizedContractLeft_add`,
  `generalizedContractLeft_smul`: `R`-linearity in `φ`.
* `ExteriorAlgebra.rTensor_generalizedContractLeft`: naturality in `N` along `ψ : N →ₗ[R] P`.
* `ExteriorAlgebra.lTensor_map_generalizedContractLeft`: naturality in `M` along `f : M →ₗ[R] M'`.
* `ExteriorAlgebra.lid_generalizedContractLeft`: specialization `N = R` recovers
  `CliffordAlgebra.contractLeft`.
* `ExteriorAlgebra.generalizedContractLeft_mem_exteriorPower`: carries `⋀[R]^(n + 1) M` into
  `LinearMap.range (LinearMap.lTensor N (⋀[R]^n M).subtype)`.
* `ExteriorAlgebra.generalizedContractLeft_ιMulti`: alternating-sum formula on
  `ExteriorAlgebra.ιMulti R (n + 1) v`.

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
      (LinearMap.lTensor N (Algebra.lmul R (ExteriorAlgebra R M) (ExteriorAlgebra.ι R m))).comp
        (LinearMap.snd R (ExteriorAlgebra R M) (N ⊗[R] ExteriorAlgebra R M))
  map_add' m₁ m₂ := by
    refine LinearMap.ext fun ⟨x, z⟩ ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, TensorProduct.mk_apply, map_add, LinearMap.lTensor_add]
    abel
  map_smul' r m := by
    refine LinearMap.ext fun ⟨x, z⟩ ↦ ?_
    simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.mk_apply, map_smul,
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
    LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, sub_sub_cancel]
  have hcomp :
      LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) ∘ₗ
        LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) = 0 := by
    rw [← LinearMap.lTensor_comp]
    have hmul :
        LinearMap.mulLeft R (ExteriorAlgebra.ι R m) ∘ₗ
          LinearMap.mulLeft R (ExteriorAlgebra.ι R m) = 0 := by
      refine LinearMap.ext fun y ↦ ?_
      simp [← mul_assoc]
    rw [hmul, LinearMap.lTensor_zero]
  exact LinearMap.congr_fun hcomp z

/-- The **generalized interior product**
`I(φ) : ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M`
associated to an `R`-linear map `φ : M →ₗ[R] N` ([Kat72, (1.2.2.1)–(1.2.2.2)]). -/
noncomputable def generalizedContractLeft (φ : M →ₗ[R] N) :
    ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M :=
  CliffordAlgebra.foldr' (0 : QuadraticForm R M) (generalizedContractLeftAux φ)
    (generalizedContractLeftAux_sq φ) 0

/-- `generalizedContractLeft` vanishes on scalars (`0`-forms). -/
@[simp]
theorem generalizedContractLeft_algebraMap (φ : M →ₗ[R] N) (r : R) :
    generalizedContractLeft φ (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [generalizedContractLeft, CliffordAlgebra.foldr'_algebraMap, smul_zero]

/-- `generalizedContractLeft` sends a degree-one generator `ι R m` to `φ m ⊗ₜ 1`. -/
@[simp]
theorem generalizedContractLeft_ι (φ : M →ₗ[R] N) (m : M) :
    generalizedContractLeft φ (ExteriorAlgebra.ι R m) = φ m ⊗ₜ[R] 1 := by
  rw [generalizedContractLeft, CliffordAlgebra.foldr'_ι, generalizedContractLeftAux_apply,
    map_zero, sub_zero]

/-- Action of `generalizedContractLeft` on a left product `ι R m * x`. -/
theorem generalizedContractLeft_ι_mul (φ : M →ₗ[R] N) (m : M) (x : ExteriorAlgebra R M) :
    generalizedContractLeft φ (ExteriorAlgebra.ι R m * x) =
      φ m ⊗ₜ[R] x -
        LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
          (generalizedContractLeft φ x) := by
  simpa only [generalizedContractLeft, generalizedContractLeftAux_apply] using
    CliffordAlgebra.foldr'_ι_mul (0 : QuadraticForm R M) (generalizedContractLeftAux φ)
      (generalizedContractLeftAux_sq φ) 0 m x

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
    have hinv : involute (Q := (0 : QuadraticForm R M)) (algebraMap R (ExteriorAlgebra R M) r) =
        algebraMap R (ExteriorAlgebra R M) r := involute.commutes r
    rw [← Algebra.smul_def, map_smul, generalizedContractLeft_algebraMap, map_zero, zero_add,
      hinv]
    induction generalizedContractLeft φ y using TensorProduct.inductionOn with
    | tmul n w => simp [LinearMap.lTensor_tmul, ← Algebra.smul_def, tmul_smul]
    | add u v ihu ihv => simp only [smul_add, map_add, ihu, ihv]
  | add a b iha ihb =>
    rw [add_mul, map_add, iha, ihb, map_add, map_add, map_add,
      show LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) a +
          involute (Q := (0 : QuadraticForm R M)) b) =
        LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) a) +
          LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) b) from
        LinearMap.ext fun _ ↦ add_mul _ _ _,
      LinearMap.lTensor_add, LinearMap.add_apply]
    abel
  | ι_mul a m iha =>
    rw [mul_assoc, generalizedContractLeft_ι_mul, iha, generalizedContractLeft_ι_mul,
      map_sub, map_add, map_mul, involute_ι, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
      show LinearMap.mulLeft R
          (-ExteriorAlgebra.ι R m * involute (Q := (0 : QuadraticForm R M)) a) =
        -(LinearMap.mulLeft R (ExteriorAlgebra.ι R m) ∘ₗ
          LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) a)) from
        LinearMap.ext fun _ ↦ by simp [mul_assoc],
      LinearMap.lTensor_neg, LinearMap.lTensor_comp, LinearMap.neg_apply, LinearMap.comp_apply]
    have hcomm :
        LinearMap.lTensor N (LinearMap.mulRight R y)
            (LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
              (generalizedContractLeft φ a)) =
          LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
            (LinearMap.lTensor N (LinearMap.mulRight R y) (generalizedContractLeft φ a)) := by
      have hlin : LinearMap.lTensor N (LinearMap.mulRight R y) ∘ₗ
            LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) =
          LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) ∘ₗ
            LinearMap.lTensor N (LinearMap.mulRight R y) := by
        rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
        congr 1
        exact LinearMap.ext fun _ ↦ by simp [mul_assoc]
      exact LinearMap.congr_fun hlin (generalizedContractLeft φ a)
    rw [hcomm]
    abel

/-- `generalizedContractLeft` vanishes on the zero map. -/
@[simp]
theorem generalizedContractLeft_zero :
    generalizedContractLeft (0 : M →ₗ[R] N) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b iha ihb => simp [generalizedContractLeft_mul, iha, ihb]
  | add a b iha ihb => simp [map_add, iha, ihb]

/-- `generalizedContractLeft` is additive in `φ`. -/
@[simp]
theorem generalizedContractLeft_add (φ₁ φ₂ : M →ₗ[R] N) :
    generalizedContractLeft (φ₁ + φ₂) =
      generalizedContractLeft φ₁ + generalizedContractLeft φ₂ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [add_tmul]
  | mul a b iha ihb =>
    simp only [LinearMap.add_apply] at iha ihb ⊢
    rw [generalizedContractLeft_mul, generalizedContractLeft_mul, generalizedContractLeft_mul,
      iha, ihb, map_add, map_add]
    abel
  | add a b iha ihb =>
    simp only [LinearMap.add_apply, map_add] at iha ihb ⊢
    rw [iha, ihb]

/-- `generalizedContractLeft` is `R`-homogeneous in `φ`. -/
@[simp]
theorem generalizedContractLeft_smul (r : R) (φ : M →ₗ[R] N) :
    generalizedContractLeft (r • φ) = r • generalizedContractLeft φ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι m => simp [smul_tmul']
  | mul a b iha ihb =>
    simp only [LinearMap.smul_apply] at iha ihb ⊢
    rw [generalizedContractLeft_mul, generalizedContractLeft_mul, iha, ihb,
      map_smul, map_smul, smul_add]
  | add a b iha ihb =>
    simp only [LinearMap.smul_apply, map_add] at iha ihb ⊢
    rw [iha, ihb]

/-- Naturality of `generalizedContractLeft` in the target module `N`. -/
theorem rTensor_generalizedContractLeft (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) :
    LinearMap.rTensor (ExteriorAlgebra R M) ψ (generalizedContractLeft φ x) =
      generalizedContractLeft (ψ ∘ₗ φ) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b iha ihb =>
    rw [generalizedContractLeft_mul, generalizedContractLeft_mul, map_add, ← iha, ← ihb]
    congr 1
    · induction generalizedContractLeft φ a using TensorProduct.inductionOn with
      | tmul n w => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      | add u v ihu ihv => simp only [map_add, ihu, ihv]
    · induction generalizedContractLeft φ b using TensorProduct.inductionOn with
      | tmul n w => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      | add u v ihu ihv => simp only [map_add, ihu, ihv]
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
    rw [generalizedContractLeft_ι_mul, map_mul, ExteriorAlgebra.map_apply_ι,
      generalizedContractLeft_ι_mul, map_sub, LinearMap.lTensor_tmul, ← iha]
    congr 1
    · have hlin : LinearMap.lTensor N (ExteriorAlgebra.map f).toLinearMap ∘ₗ
            LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) =
          LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R (f m))) ∘ₗ
            LinearMap.lTensor N (ExteriorAlgebra.map f).toLinearMap := by
        rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
        congr 1
        exact LinearMap.ext fun y ↦ by simp
      exact LinearMap.congr_fun hlin (generalizedContractLeft (φ ∘ₗ f) a)

/-- Specializing `N = R` recovers the ordinary left contraction `CliffordAlgebra.contractLeft`. -/
theorem lid_generalizedContractLeft (φ : Module.Dual R M) (x : ExteriorAlgebra R M) :
    TensorProduct.lid R (ExteriorAlgebra R M) (generalizedContractLeft φ x) =
      contractLeft (Q := (0 : QuadraticForm R M)) φ x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [Algebra.algebraMap_eq_smul_one]
  | mul a b iha ihb =>
    rw [generalizedContractLeft_mul, contractLeft_mul, map_add, ← iha, ← ihb]
    congr 1
    · induction generalizedContractLeft φ a using TensorProduct.inductionOn with
      | tmul r w => simp [LinearMap.lTensor_tmul]
      | add u v ihu ihv => simp only [map_add, ihu, ihv, add_mul]
    · induction generalizedContractLeft φ b using TensorProduct.inductionOn with
      | tmul r w => simp [LinearMap.lTensor_tmul]
      | add u v ihu ihv => simp only [map_add, ihu, ihv, mul_add]
  | add a b iha ihb => simp only [map_add, iha, ihb]

/-- `generalizedContractLeft` annihilates the zeroth exterior power `⋀[R]^0 M`. -/
theorem generalizedContractLeft_eq_zero_of_mem_exteriorPower_zero (φ : M →ₗ[R] N)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^0 M) :
    generalizedContractLeft φ x = 0 := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
  exact generalizedContractLeft_algebraMap φ r

/-- **Degree-`-1` property of `generalizedContractLeft`**: it carries `⋀[R]^(n + 1) M` into
the image of `N ⊗[R] ⋀[R]^n M` inside `N ⊗[R] ExteriorAlgebra R M`. -/
theorem generalizedContractLeft_mem_exteriorPower (φ : M →ₗ[R] N) {n : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n + 1) M) :
    generalizedContractLeft φ x ∈
      LinearMap.range (LinearMap.lTensor N (⋀[R]^n M).subtype) := by
  induction n generalizing x with
  | zero =>
    rw [_root_.ExteriorAlgebra.exteriorPower, pow_one] at hx
    rcases hx with ⟨v, rfl⟩
    exact ⟨φ v ⊗ₜ[R] ⟨1, SetLike.one_mem_graded _⟩, by simp⟩
  | succ n ih =>
    rw [_root_.ExteriorAlgebra.exteriorPower, pow_succ'] at hx
    refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb) hx
    rcases ha with ⟨v, rfl⟩
    rw [generalizedContractLeft_ι_mul]
    refine Submodule.sub_mem _ ⟨φ v ⊗ₜ[R] ⟨b, hb⟩, by simp⟩ ?_
    rcases ih hb with ⟨z, hz⟩
    rw [← hz]
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul u w =>
      exact ⟨u ⊗ₜ[R] ⟨ExteriorAlgebra.ι R v * w.val,
        TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v w.property⟩, by simp⟩
    | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ih₁ ih₂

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
    · simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

end Basic

end ExteriorAlgebra

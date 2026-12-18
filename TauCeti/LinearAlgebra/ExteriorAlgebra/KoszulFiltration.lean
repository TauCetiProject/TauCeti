/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The Koszul filtration on exterior algebras

For a commutative ring `R`, an `R`-module `M`, and an `R`-submodule `N ≤ M`, the **Koszul
filtration** on `ExteriorAlgebra R M` is the decreasing filtration `K^p` of `R`-submodules defined
recursively by `K^0 = ⊤` and `K^{p+1} = (span R (ι R '' N)) * K^p`.

Using graded commutation (`TauCeti.ExteriorAlgebra.ι_mul_eq_involute_mul`), each `K^p` is a
two-sided `R`-submodule (ideal) of `ExteriorAlgebra R M`, closed under `CliffordAlgebra.involute`,
satisfies `K^p * K^q = K^{p + q}`, lies in degrees `≥ p` of the exterior power grading `⋀[R]^n M`,
and `K^1` lies in the kernel of `ExteriorAlgebra.map f` for every linear map `f : M →ₗ[R] P`
vanishing on `N`.

## Main definitions

* `ExteriorAlgebra.koszulFiltration`: the decreasing Koszul filtration
  `ℕ → Submodule R (ExteriorAlgebra R M)` associated to `N : Submodule R M`.

## Main results

* `ExteriorAlgebra.koszulFiltration_succ_induction`: induction principle for `K^{p+1}` on
  generators `ι R v * x` with `v ∈ N` and `x ∈ K^p`.
* `ExteriorAlgebra.koszulFiltration_antitone`: `p ≤ q → K^q ≤ K^p`.
* `ExteriorAlgebra.koszulFiltration_mul`: `K^p * K^q = K^{p + q}`.
* `ExteriorAlgebra.mul_mem_koszulFiltration_left`,
  `ExteriorAlgebra.mul_mem_koszulFiltration_right`: two-sided ideal property.
* `ExteriorAlgebra.involute_mem_koszulFiltration`: `involute` preserves `K^p`.
* `ExteriorAlgebra.koszulFiltration_le_iSup_exteriorPower`: `K^p ≤ ⨆ n ≥ p, ⋀[R]^n M`.
* `ExteriorAlgebra.map_eq_zero_of_mem_koszulFiltration_one`: if `N ≤ LinearMap.ker f`, then
  `ExteriorAlgebra.map f` vanishes on `K^1`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213, §2.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, §1.
* Stacks Project, Tag 0FMK.
-/

public section

open CliffordAlgebra

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The decreasing Koszul filtration `K^p` on `ExteriorAlgebra R M` associated to a submodule
`N : Submodule R M`, defined recursively by `K^0 = ⊤` and `K^{p+1} = span(ι '' N) * K^p`. -/
def koszulFiltration (N : Submodule R M) : ℕ → Submodule R (ExteriorAlgebra R M)
  | 0 => ⊤
  | p + 1 => Submodule.span R (ExteriorAlgebra.ι R '' (N : Set M)) * koszulFiltration N p

/-- The zeroth step of the Koszul filtration is `⊤`. -/
@[simp]
theorem koszulFiltration_zero (N : Submodule R M) :
    koszulFiltration N 0 = ⊤ := (rfl)

/-- The `(p + 1)`-st step of the Koszul filtration is `span(ι '' N) * K^p`. -/
theorem koszulFiltration_succ (N : Submodule R M) (p : ℕ) :
    koszulFiltration N (p + 1) =
      Submodule.span R (ExteriorAlgebra.ι R '' (N : Set M)) * koszulFiltration N p := (rfl)

/-- The degree-one span `span R (ι R '' N)` is contained in `koszulFiltration N 1`. -/
theorem span_ι_le_koszulFiltration_one (N : Submodule R M) :
    Submodule.span R (ExteriorAlgebra.ι R '' (N : Set M)) ≤ koszulFiltration N 1 := by
  intro a ha
  rw [koszulFiltration_succ, koszulFiltration_zero]
  simpa only [mul_one] using Submodule.mul_mem_mul ha
    (Submodule.mem_top : (1 : ExteriorAlgebra R M) ∈ ⊤)

/-- Every element `ι R v` with `v ∈ N` lies in `koszulFiltration N 1`. -/
theorem ι_mem_koszulFiltration_one {N : Submodule R M} {v : M} (hv : v ∈ N) :
    ExteriorAlgebra.ι R v ∈ koszulFiltration N 1 :=
  span_ι_le_koszulFiltration_one N (Submodule.subset_span (Set.mem_image_of_mem _ hv))

/-- Left multiplication by `ι R v` (`v ∈ N`) raises the Koszul filtration degree by `1`. -/
theorem ι_mul_mem_koszulFiltration_succ {N : Submodule R M} {p : ℕ} {v : M}
    {x : ExteriorAlgebra R M} (hv : v ∈ N) (hx : x ∈ koszulFiltration N p) :
    ExteriorAlgebra.ι R v * x ∈ koszulFiltration N (p + 1) :=
  Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_image_of_mem _ hv)) hx

/-- Generator induction principle for `koszulFiltration N (p + 1)`: a predicate closed under `0`,
addition, `R`-scaling, and products `ι R v * b` (`v ∈ N`, `b ∈ K^p`) holds on `K^{p + 1}`. -/
@[elab_as_elim]
theorem koszulFiltration_succ_induction {N : Submodule R M} {p : ℕ}
    {P : ExteriorAlgebra R M → Prop}
    (hgen : ∀ v ∈ N, ∀ b ∈ koszulFiltration N p, P (ExteriorAlgebra.ι R v * b))
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    {x : ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N (p + 1)) : P x := by
  rw [koszulFiltration_succ] at hx
  refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_) (fun _ _ _ _ ha hb ↦ hadd _ _ ha hb) hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨v, hv, rfl⟩
    exact hgen v hv b hb
  · simpa only [zero_mul] using hzero
  · intro u w _ _ ihu ihw
    rw [add_mul]
    exact hadd _ _ ihu ihw
  · intro r u _ ihu
    rw [smul_mul_assoc]
    exact hsmul r _ ihu

/-- `CliffordAlgebra.involute` preserves `Submodule.span R (ExteriorAlgebra.ι R '' N)`. -/
theorem involute_mem_span_ι {N : Submodule R M} {a : ExteriorAlgebra R M}
    (ha : a ∈ Submodule.span R (ExteriorAlgebra.ι R '' (N : Set M))) :
    involute (Q := (0 : QuadraticForm R M)) a ∈
      Submodule.span R (ExteriorAlgebra.ι R '' (N : Set M)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨v, hv, rfl⟩
    rw [involute_ι]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_image_of_mem _ hv))
  · simp only [map_zero, Submodule.zero_mem]
  · intro u w _ _ ihu ihw
    rw [map_add]
    exact Submodule.add_mem _ ihu ihw
  · intro r u _ ihu
    rw [_root_.map_smul]
    exact Submodule.smul_mem _ r ihu

/-- `koszulFiltration N p` is closed under right multiplication by arbitrary elements of
`ExteriorAlgebra R M`. -/
theorem mul_mem_koszulFiltration_right {N : Submodule R M} {p : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) (y : ExteriorAlgebra R M) :
    x * y ∈ koszulFiltration N p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine koszulFiltration_succ_induction
      (fun v hv b hb ↦ by rw [mul_assoc]; exact ι_mul_mem_koszulFiltration_succ hv (ih hb))
      (by simp) (fun _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx

/-- `koszulFiltration N p` is closed under `CliffordAlgebra.involute`. -/
theorem involute_mem_koszulFiltration {N : Submodule R M} {p : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) :
    involute (Q := (0 : QuadraticForm R M)) x ∈ koszulFiltration N p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    rw [koszulFiltration_succ] at hx ⊢
    refine Submodule.mul_induction_on'
      (fun a ha b hb ↦ by
        rw [map_mul]
        exact Submodule.mul_mem_mul (involute_mem_span_ι ha) (ih hb))
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb) hx

/-- `koszulFiltration N p` is closed under left multiplication by arbitrary elements of
`ExteriorAlgebra R M`. -/
theorem mul_mem_koszulFiltration_left {N : Submodule R M} {p : ℕ} (y : ExteriorAlgebra R M)
    {x : ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) :
    y * x ∈ koszulFiltration N p := by
  induction p generalizing x y with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine koszulFiltration_succ_induction
      (fun v hv b hb ↦ ?_)
      (by simp) (fun _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hx
    have hcomm : y * ExteriorAlgebra.ι R v =
        ExteriorAlgebra.ι R v * involute (Q := (0 : QuadraticForm R M)) y := by
      have h := ι_mul_eq_involute_mul v (involute (Q := (0 : QuadraticForm R M)) y)
      simpa only [involute_involute] using h.symm
    rw [← mul_assoc, hcomm, mul_assoc]
    exact ι_mul_mem_koszulFiltration_succ hv (ih _ hb)

/-- The Koszul filtration is decreasing: `K^{p + 1} ≤ K^p`. -/
theorem koszulFiltration_succ_le (N : Submodule R M) (p : ℕ) :
    koszulFiltration N (p + 1) ≤ koszulFiltration N p := by
  rw [koszulFiltration_succ, Submodule.mul_le]
  intro a _ b hb
  exact mul_mem_koszulFiltration_left a hb

/-- The Koszul filtration is antitone: `p ≤ q → K^q ≤ K^p`. -/
theorem koszulFiltration_antitone (N : Submodule R M) :
    Antitone (koszulFiltration N) :=
  antitone_nat_of_succ_le (koszulFiltration_succ_le N)

/-- The Koszul filtration is strictly multiplicative: `K^p * K^q = K^{p + q}`. -/
theorem koszulFiltration_mul (N : Submodule R M) (p q : ℕ) :
    koszulFiltration N p * koszulFiltration N q = koszulFiltration N (p + q) := by
  induction p with
  | zero =>
    rw [zero_add, koszulFiltration_zero]
    refine le_antisymm ?_ ?_
    · rw [Submodule.mul_le]
      intro a _ b hb
      exact mul_mem_koszulFiltration_left a hb
    · intro x hx
      simpa only [one_mul] using Submodule.mul_mem_mul
        (Submodule.mem_top : (1 : ExteriorAlgebra R M) ∈ ⊤) hx
  | succ p ih =>
    rw [koszulFiltration_succ, mul_assoc, ih, Nat.succ_add, koszulFiltration_succ]

/-- Product of elements in `K^p` and `K^q` lies in `K^{p + q}`. -/
theorem mul_mem_koszulFiltration_add {N : Submodule R M} {p q : ℕ}
    {x y : ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) (hy : y ∈ koszulFiltration N q) :
    x * y ∈ koszulFiltration N (p + q) := by
  rw [← koszulFiltration_mul]
  exact Submodule.mul_mem_mul hx hy

/-- Every element of `koszulFiltration N p` lies in the span of exterior powers of degree `≥ p`. -/
theorem koszulFiltration_le_iSup_exteriorPower (N : Submodule R M) (p : ℕ) :
    koszulFiltration N p ≤ ⨆ (n : ℕ) (_ : p ≤ n), ⋀[R]^n M := by
  induction p with
  | zero =>
    suffices h : ∀ x : ExteriorAlgebra R M, x ∈ ⨆ (n : ℕ) (_ : 0 ≤ n), ⋀[R]^n M from
      fun x _ ↦ h x
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Nat.zero_le 0) ?_)
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (SetLike.one_mem_graded _)
    | ι m =>
      exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (Nat.zero_le 1)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one m))
    | mul a b iha ihb =>
      refine Submodule.iSup_induction (p := fun n : ℕ ↦ ⨆ (_ : 0 ≤ n), ⋀[R]^n M)
        (motive := fun u ↦ u * b ∈ ⨆ (n : ℕ) (_ : 0 ≤ n), ⋀[R]^n M)
        iha (fun n₁ u hu ↦ ?_) (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      refine Submodule.iSup_induction (p := fun (_ : 0 ≤ n₁) ↦ ⋀[R]^n₁ M)
        (motive := fun u ↦ u * b ∈ ⨆ (n : ℕ) (_ : 0 ≤ n), ⋀[R]^n M)
        hu (fun _ u hu ↦ ?_) (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      refine Submodule.iSup_induction (p := fun n : ℕ ↦ ⨆ (_ : 0 ≤ n), ⋀[R]^n M)
        (motive := fun v ↦ u * v ∈ ⨆ (n : ℕ) (_ : 0 ≤ n), ⋀[R]^n M)
        ihb (fun n₂ v hv ↦ ?_) (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      refine Submodule.iSup_induction (p := fun (_ : 0 ≤ n₂) ↦ ⋀[R]^n₂ M)
        (motive := fun v ↦ u * v ∈ ⨆ (n : ℕ) (_ : 0 ≤ n), ⋀[R]^n M)
        hv (fun _ v hv ↦ ?_) (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      exact Submodule.mem_iSup_of_mem (n₁ + n₂) (Submodule.mem_iSup_of_mem (Nat.zero_le _)
        (SetLike.mul_mem_graded hu hv))
    | add _ _ iha ihb => exact Submodule.add_mem _ iha ihb
  | succ p ih =>
    intro x hx
    refine koszulFiltration_succ_induction (fun v _ b hb ↦ ?_) (Submodule.zero_mem _)
      (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ Submodule.smul_mem _ r ha) hx
    refine Submodule.iSup_induction (p := fun n : ℕ ↦ ⨆ (_ : p ≤ n), ⋀[R]^n M)
      (motive := fun y ↦ ExteriorAlgebra.ι R v * y ∈ ⨆ (n : ℕ) (_ : p + 1 ≤ n), ⋀[R]^n M)
      (ih hb) (fun n y hy ↦ ?_) (by simp)
      (fun _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    refine Submodule.iSup_induction (p := fun (_ : p ≤ n) ↦ ⋀[R]^n M)
      (motive := fun y ↦ ExteriorAlgebra.ι R v * y ∈ ⨆ (n : ℕ) (_ : p + 1 ≤ n), ⋀[R]^n M)
      hy (fun hn y hy ↦ ?_) (by simp)
      (fun _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    refine Submodule.mem_iSup_of_mem (n + 1)
      (Submodule.mem_iSup_of_mem (Nat.add_le_add_right hn 1) ?_)
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v hy

/-- For any `R`-linear map `f : M →ₗ[R] P` vanishing on `N`, `ExteriorAlgebra.map f` kills
`koszulFiltration N 1`. -/
theorem map_eq_zero_of_mem_koszulFiltration_one {P : Type*} [AddCommGroup P] [Module R P]
    {N : Submodule R M} {f : M →ₗ[R] P} (hf : N ≤ LinearMap.ker f)
    {x : ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N 1) :
    ExteriorAlgebra.map f x = 0 := by
  refine koszulFiltration_succ_induction
    (fun v hv b _ ↦ by
      rw [map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.mem_ker.mp (hf hv), map_zero, zero_mul])
    (map_zero _) (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r _ ha ↦ by rw [_root_.map_smul, ha, smul_zero]) hx

end General

end ExteriorAlgebra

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
satisfies `K^p * K^q = K^{p + q}`, is monotone in `N` with `K^{p+1}(⊥) = ⊥`, is functorial under
`ExteriorAlgebra.map f`, lies in degrees `≥ p` of the exterior power grading `⋀[R]^n M`, and `K^1`
lies in the kernel of `ExteriorAlgebra.map f` for every linear map `f : M →ₗ[R] P` vanishing on `N`.

## Main definitions

* `TauCeti.ExteriorAlgebra.koszulFiltration`: the decreasing Koszul filtration
  `ℕ → Submodule R (ExteriorAlgebra R M)` associated to `N : Submodule R M`.

## Main results

* `TauCeti.ExteriorAlgebra.koszulFiltration_succ_induction`: induction principle for `K^{p+1}` on
  generators `ι R v * x` with `v ∈ N` and `x ∈ K^p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_antitone`: `p ≤ q → K^q ≤ K^p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_mono`: `N₁ ≤ N₂ → K^p(N₁) ≤ K^p(N₂)`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_bot_succ`: `K^{p+1}(⊥) = ⊥`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_mul`: `K^p * K^q = K^{p + q}`.
* `TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_left`,
  `TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_right`: two-sided ideal property.
* `TauCeti.ExteriorAlgebra.involute_mem_koszulFiltration`: `involute` preserves `K^p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_le_iSup_exteriorPower`: `K^p ≤ ⨆ n ≥ p, ⋀[R]^n M`.
* `TauCeti.ExteriorAlgebra.map_mem_koszulFiltration`,
  `TauCeti.ExteriorAlgebra.map_koszulFiltration_le`: `ExteriorAlgebra.map f` maps `K^p(N)` into
  `K^p(N.map f)`.
* `TauCeti.ExteriorAlgebra.map_eq_zero_of_mem_koszulFiltration_one`: if `N ≤ LinearMap.ker f`, then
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

namespace TauCeti.ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The decreasing Koszul filtration `K^p` on `ExteriorAlgebra R M` associated to a submodule
`N : Submodule R M`, defined recursively by `K^0 = ⊤` and `K^{p+1} = span(ι '' N) * K^p`. -/
def koszulFiltration (N : Submodule R M) : ℕ → Submodule R (_root_.ExteriorAlgebra R M)
  | 0 => ⊤
  | p + 1 => Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) * koszulFiltration N p

/-- The zeroth step of the Koszul filtration is `⊤`. -/
@[simp]
theorem koszulFiltration_zero (N : Submodule R M) :
    koszulFiltration N 0 = ⊤ := (rfl)

/-- The `(p + 1)`-st step of the Koszul filtration is `span(ι '' N) * K^p`. -/
theorem koszulFiltration_succ (N : Submodule R M) (p : ℕ) :
    koszulFiltration N (p + 1) =
      Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) * koszulFiltration N p := (rfl)

/-- The degree-one span `span R (ι R '' N)` is contained in `koszulFiltration N 1`. -/
theorem span_ι_le_koszulFiltration_one (N : Submodule R M) :
    Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) ≤ koszulFiltration N 1 := by
  intro a ha
  rw [koszulFiltration_succ, koszulFiltration_zero]
  simpa only [mul_one] using Submodule.mul_mem_mul ha
    (Submodule.mem_top : (1 : _root_.ExteriorAlgebra R M) ∈ ⊤)

/-- Every element `ι R v` with `v ∈ N` lies in `koszulFiltration N 1`. -/
theorem ι_mem_koszulFiltration_one {N : Submodule R M} {v : M} (hv : v ∈ N) :
    _root_.ExteriorAlgebra.ι R v ∈ koszulFiltration N 1 :=
  span_ι_le_koszulFiltration_one N (Submodule.subset_span (Set.mem_image_of_mem _ hv))

/-- Left multiplication by `ι R v` (`v ∈ N`) raises the Koszul filtration degree by `1`. -/
theorem ι_mul_mem_koszulFiltration_succ {N : Submodule R M} {p : ℕ} {v : M}
    {x : _root_.ExteriorAlgebra R M} (hv : v ∈ N) (hx : x ∈ koszulFiltration N p) :
    _root_.ExteriorAlgebra.ι R v * x ∈ koszulFiltration N (p + 1) :=
  Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_image_of_mem _ hv)) hx

/-- Generator induction principle for `koszulFiltration N (p + 1)`: a predicate closed under `0`,
addition, `R`-scaling, and products `ι R v * b` (`v ∈ N`, `b ∈ K^p`) holds on `K^{p + 1}`. -/
@[elab_as_elim]
theorem koszulFiltration_succ_induction {N : Submodule R M} {p : ℕ}
    {P : _root_.ExteriorAlgebra R M → Prop}
    (hgen : ∀ v ∈ N, ∀ b ∈ koszulFiltration N p, P (_root_.ExteriorAlgebra.ι R v * b))
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N (p + 1)) : P x := by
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
theorem involute_mem_span_ι {N : Submodule R M} {a : _root_.ExteriorAlgebra R M}
    (ha : a ∈ Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M))) :
    involute (Q := (0 : QuadraticForm R M)) a ∈
      Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) := by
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
theorem mul_mem_koszulFiltration_right {N : Submodule R M} {p : ℕ}
    {x y : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) :
    x * y ∈ koszulFiltration N p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine koszulFiltration_succ_induction
      (fun v hv b hb ↦ by rw [mul_assoc]; exact ι_mul_mem_koszulFiltration_succ hv (ih hb))
      (by simp) (fun _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx

/-- `koszulFiltration N p` is closed under `CliffordAlgebra.involute`. -/
theorem involute_mem_koszulFiltration {N : Submodule R M} {p : ℕ}
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) :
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
theorem mul_mem_koszulFiltration_left {N : Submodule R M} {p : ℕ}
    {y x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) :
    y * x ∈ koszulFiltration N p := by
  induction p generalizing x y with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine koszulFiltration_succ_induction
      (fun v hv b hb ↦ ?_)
      (by simp) (fun _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hx
    have hcomm : y * _root_.ExteriorAlgebra.ι R v =
        _root_.ExteriorAlgebra.ι R v * involute (Q := (0 : QuadraticForm R M)) y := by
      have h := _root_.ExteriorAlgebra.ι_mul_eq_involute_mul v
        (involute (Q := (0 : QuadraticForm R M)) y)
      simpa only [involute_involute] using h.symm
    rw [← mul_assoc, hcomm, mul_assoc]
    exact ι_mul_mem_koszulFiltration_succ hv (ih hb)

/-- The Koszul filtration is decreasing: `K^{p + 1} ≤ K^p`. -/
theorem koszulFiltration_succ_le (N : Submodule R M) (p : ℕ) :
    koszulFiltration N (p + 1) ≤ koszulFiltration N p := by
  rw [koszulFiltration_succ, Submodule.mul_le]
  intro _ _ _ hb
  exact mul_mem_koszulFiltration_left hb

/-- The Koszul filtration is antitone in the filtration degree: `p ≤ q → K^q ≤ K^p`. -/
theorem koszulFiltration_antitone (N : Submodule R M) :
    Antitone (koszulFiltration N) :=
  antitone_nat_of_succ_le (koszulFiltration_succ_le N)

/-- The Koszul filtration is monotone in the submodule `N`: `N₁ ≤ N₂ → K^p(N₁) ≤ K^p(N₂)`. -/
theorem koszulFiltration_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) (p : ℕ) :
    koszulFiltration N₁ p ≤ koszulFiltration N₂ p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih =>
    rw [koszulFiltration_succ, koszulFiltration_succ]
    exact Submodule.mul_le.mpr fun _ ha _ hb ↦
      Submodule.mul_mem_mul (Submodule.span_mono (Set.image_mono h) ha) (ih hb)

/-- For the zero submodule `⊥`, every positive step `koszulFiltration ⊥ (p + 1)` is `⊥`. -/
@[simp]
theorem koszulFiltration_bot_succ (p : ℕ) :
    koszulFiltration (⊥ : Submodule R M) (p + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  refine koszulFiltration_succ_induction
    (fun v hv _ _ ↦ by
      simp only [Submodule.mem_bot] at hv
      rw [hv, map_zero, zero_mul]
      exact Submodule.zero_mem _)
    (Submodule.zero_mem _) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun r _ ha ↦ Submodule.smul_mem _ r ha) hx

/-- The Koszul filtration is strictly multiplicative: `K^p * K^q = K^{p + q}`. -/
theorem koszulFiltration_mul (N : Submodule R M) (p q : ℕ) :
    koszulFiltration N p * koszulFiltration N q = koszulFiltration N (p + q) := by
  induction p with
  | zero =>
    rw [zero_add, koszulFiltration_zero]
    refine le_antisymm ?_ ?_
    · rw [Submodule.mul_le]
      intro _ _ _ hb
      exact mul_mem_koszulFiltration_left hb
    · intro x hx
      simpa only [one_mul] using Submodule.mul_mem_mul
        (Submodule.mem_top : (1 : _root_.ExteriorAlgebra R M) ∈ ⊤) hx
  | succ p ih =>
    rw [koszulFiltration_succ, mul_assoc, ih, Nat.succ_add, koszulFiltration_succ]

/-- Product of elements in `K^p` and `K^q` lies in `K^{p + q}`. -/
theorem mul_mem_koszulFiltration_add {N : Submodule R M} {p q : ℕ}
    {x y : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p)
    (hy : y ∈ koszulFiltration N q) :
    x * y ∈ koszulFiltration N (p + q) := by
  rw [← koszulFiltration_mul]
  exact Submodule.mul_mem_mul hx hy

/-- Every element of `koszulFiltration N p` lies in the span of exterior powers of degree `≥ p`. -/
theorem koszulFiltration_le_iSup_exteriorPower (N : Submodule R M) (p : ℕ) :
    koszulFiltration N p ≤ ⨆ (n : ℕ) (_ : p ≤ n), ⋀[R]^n M := by
  induction p with
  | zero =>
    have htop : (⨆ n : ℕ, ⋀[R]^n M) = ⊤ :=
      (GradedRing.toDecomposition (self := _root_.ExteriorAlgebra.gradedAlgebra R M)).isInternal
        |>.submodule_iSup_eq_top
    simp only [koszulFiltration_zero, Nat.zero_le, ciSup_unique, htop, le_refl]
  | succ p ih =>
    have hstep : ∀ v : M,
        (⨆ (n : ℕ) (_ : p ≤ n), ⋀[R]^n M) ≤
          (⨆ (n : ℕ) (_ : p + 1 ≤ n), ⋀[R]^n M).comap
            (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R v)) := by
      intro v
      refine iSup₂_le fun n hn y hy ↦ ?_
      exact Submodule.mem_iSup_of_mem (n + 1)
        (Submodule.mem_iSup_of_mem (Nat.add_le_add_right hn 1) (ι_mul_mem_exteriorPower v hy))
    intro x hx
    refine koszulFiltration_succ_induction (fun v _ b hb ↦ hstep v (ih hb)) (Submodule.zero_mem _)
      (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ Submodule.smul_mem _ r ha) hx

/-- `ExteriorAlgebra.map f` maps `koszulFiltration N p` into `koszulFiltration (N.map f) p`. -/
theorem map_mem_koszulFiltration {P : Type*} [AddCommGroup P] [Module R P]
    {N : Submodule R M} (f : M →ₗ[R] P) {p : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) :
    _root_.ExteriorAlgebra.map f x ∈ koszulFiltration (N.map f) p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine koszulFiltration_succ_induction
      (fun v hv b hb ↦ by
        rw [map_mul, _root_.ExteriorAlgebra.map_apply_ι]
        exact ι_mul_mem_koszulFiltration_succ (Submodule.mem_map_of_mem hv) (ih hb))
      (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ by rw [_root_.map_smul]; exact Submodule.smul_mem _ r ha) hx

/-- Image of `koszulFiltration N p` under `ExteriorAlgebra.map f` is contained in
`koszulFiltration (N.map f) p`. -/
theorem map_koszulFiltration_le {P : Type*} [AddCommGroup P] [Module R P]
    (N : Submodule R M) (f : M →ₗ[R] P) (p : ℕ) :
    (koszulFiltration N p).map (_root_.ExteriorAlgebra.map f).toLinearMap ≤
      koszulFiltration (N.map f) p := by
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_koszulFiltration f hx

/-- For any `R`-linear map `f : M →ₗ[R] P` vanishing on `N`, `ExteriorAlgebra.map f` kills
`koszulFiltration N 1`. -/
theorem map_eq_zero_of_mem_koszulFiltration_one {P : Type*} [AddCommGroup P] [Module R P]
    {N : Submodule R M} {f : M →ₗ[R] P} (hf : N ≤ LinearMap.ker f)
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N 1) :
    _root_.ExteriorAlgebra.map f x = 0 := by
  have hmem := map_mem_koszulFiltration f hx
  have hbot : N.map f ≤ ⊥ := by
    rw [Submodule.map_le_iff_le_comap]
    exact hf
  have hzero : _root_.ExteriorAlgebra.map f x ∈ koszulFiltration (⊥ : Submodule R P) 1 :=
    koszulFiltration_mono hbot 1 hmem
  simpa [koszulFiltration_bot_succ] using hzero

end General

end TauCeti.ExteriorAlgebra

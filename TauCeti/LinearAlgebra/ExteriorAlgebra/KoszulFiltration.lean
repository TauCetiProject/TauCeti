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
recursively by `K^0 = ⊤` and `K^{p+1} = (span R (ι R '' N)) * K^p`, equivalently
`K^p = (span R (ι R '' N)) ^ p * ⊤` (`TauCeti.ExteriorAlgebra.koszulFiltration_eq_pow_mul_top`).

Using graded commutation (`ExteriorAlgebra.ι_mul_eq_involute_mul`), each `K^p` is a
two-sided `R`-submodule (ideal) of `ExteriorAlgebra R M`, closed under `CliffordAlgebra.involute`,
satisfies `K^p * K^q = K^{p + q}`, is monotone in `N` with `K^{p+1}(⊥) = ⊥`, is functorial under
`ExteriorAlgebra.map f`, and `K^1` lies in the kernel of `ExteriorAlgebra.map f` for every linear
map `f : M →ₗ[R] P` vanishing on `N`. It splits by exterior degree, and its degree-`n` piece is
the extension filtration `Submodule.exteriorPowerFiltration` on `⋀[R]^n M`; see
`TauCeti.LinearAlgebra.ExteriorPower.KoszulFiltration`.

## Main definitions

* `TauCeti.ExteriorAlgebra.koszulFiltration`: the decreasing Koszul filtration
  `ℕ → Submodule R (ExteriorAlgebra R M)` associated to `N : Submodule R M`.

## Main results

* `TauCeti.ExteriorAlgebra.koszulFiltration_one`,
  `TauCeti.ExteriorAlgebra.koszulFiltration_eq_pow_mul_top`: closed-form descriptions
  `K^1 = span(ι '' N) * ⊤` and `K^p = span(ι '' N)^p * ⊤`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_succ_le_iff`,
  `TauCeti.ExteriorAlgebra.koszulFiltration_succ_induction`: submodule inclusion and generator
  induction principles for `K^{p+1}`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_antitone`: `p ≤ q → K^q ≤ K^p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_mono`: `N₁ ≤ N₂ → K^p(N₁) ≤ K^p(N₂)`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_bot_succ`: `K^{p+1}(⊥) = ⊥`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_mul`: `K^p * K^q = K^{p + q}`.
* `TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_left`,
  `TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_right`: two-sided ideal property.
* `TauCeti.ExteriorAlgebra.involute_mem_koszulFiltration`: `involute` preserves `K^p`.
* `TauCeti.ExteriorAlgebra.ιMulti_mem_koszulFiltration`: a wedge with at least `p` factors in `N`
  lies in `K^p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_range`: `K^p = f(⋀ᵖ M') * ⊤` for `N = range f`.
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

/-- The first step of the Koszul filtration is `span(ι '' N) * ⊤`. -/
theorem koszulFiltration_one (N : Submodule R M) :
    koszulFiltration N 1 = Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) * ⊤ :=
  (rfl)

/-- Closed form of the Koszul filtration: `K^p = span(ι '' N) ^ p * ⊤`. -/
theorem koszulFiltration_eq_pow_mul_top (N : Submodule R M) (p : ℕ) :
    koszulFiltration N p =
      Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) ^ p * ⊤ := by
  induction p with
  | zero => simp
  | succ p ih => rw [koszulFiltration_succ, ih, pow_succ', mul_assoc]

/-- The degree-one span `span R (ι R '' N)` is contained in `koszulFiltration N 1`. -/
theorem span_ι_le_koszulFiltration_one (N : Submodule R M) :
    Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) ≤ koszulFiltration N 1 := by
  intro a ha
  rw [koszulFiltration_one]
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

/-- Submodule inclusion criterion for `koszulFiltration N (p + 1)`: `K^{p + 1} ≤ L` if and only if
every product `ι R v * b` (`v ∈ N`, `b ∈ K^p`) lies in `L`. -/
theorem koszulFiltration_succ_le_iff {N : Submodule R M} {p : ℕ}
    {L : Submodule R (_root_.ExteriorAlgebra R M)} :
    koszulFiltration N (p + 1) ≤ L ↔
      ∀ v ∈ N, ∀ b ∈ koszulFiltration N p, _root_.ExteriorAlgebra.ι R v * b ∈ L := by
  refine ⟨fun h v hv b hb ↦ h (ι_mul_mem_koszulFiltration_succ hv hb), fun h ↦ ?_⟩
  rw [koszulFiltration_succ, Submodule.mul_le]
  intro a ha b hb
  have hle : Submodule.span R (_root_.ExteriorAlgebra.ι R '' (N : Set M)) ≤
      L.comap (LinearMap.mulRight R b) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simpa only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply] using h v hv b hb
  simpa only [Submodule.mem_comap, LinearMap.mulRight_apply] using hle ha

/-- A linear map `g` carries `koszulFiltration N (p + 1)` into `L` if and only if it carries every
product `ι R v * b` (`v ∈ N`, `b ∈ K^p`) into `L`. -/
theorem koszulFiltration_succ_le_comap_iff {P : Type*} [AddCommMonoid P] [Module R P]
    {N : Submodule R M} {p : ℕ} {L : Submodule R P} (g : _root_.ExteriorAlgebra R M →ₗ[R] P) :
    koszulFiltration N (p + 1) ≤ L.comap g ↔
      ∀ v ∈ N, ∀ b ∈ koszulFiltration N p, g (_root_.ExteriorAlgebra.ι R v * b) ∈ L := by
  simp only [koszulFiltration_succ_le_iff, Submodule.mem_comap]

/-- Generator induction principle for `koszulFiltration N (p + 1)`: a predicate closed under `0`,
addition, `R`-scaling, and products `ι R v * b` (`v ∈ N`, `b ∈ K^p`) holds on `K^{p + 1}`. -/
@[elab_as_elim]
theorem koszulFiltration_succ_induction {N : Submodule R M} {p : ℕ}
    {P : _root_.ExteriorAlgebra R M → Prop}
    (hgen : ∀ v ∈ N, ∀ b ∈ koszulFiltration N p, P (_root_.ExteriorAlgebra.ι R v * b))
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N (p + 1)) : P x :=
  (koszulFiltration_succ_le_iff (L :=
    { carrier := {y | P y}
      zero_mem' := hzero
      add_mem' := fun ha hb ↦ hadd _ _ ha hb
      smul_mem' := fun r _ ha ↦ hsmul r _ ha })).mpr hgen hx

/-- `koszulFiltration N p` is closed under right multiplication by arbitrary elements of
`ExteriorAlgebra R M`. -/
theorem mul_mem_koszulFiltration_right {N : Submodule R M} {p : ℕ}
    {x y : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) :
    x * y ∈ koszulFiltration N p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine (koszulFiltration_succ_le_comap_iff (L := koszulFiltration N (p + 1))
      (LinearMap.mulRight R y)).mpr (fun v hv b hb ↦ ?_) hx
    rw [LinearMap.mulRight_apply, mul_assoc]
    exact ι_mul_mem_koszulFiltration_succ hv (ih hb)

/-- `koszulFiltration N p` is closed under `CliffordAlgebra.involute`. -/
theorem involute_mem_koszulFiltration {N : Submodule R M} {p : ℕ}
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) :
    involute (Q := (0 : QuadraticForm R M)) x ∈ koszulFiltration N p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine (koszulFiltration_succ_le_comap_iff (L := koszulFiltration N (p + 1))
      (involute (Q := (0 : QuadraticForm R M))).toLinearMap).mpr (fun v hv b hb ↦ ?_) hx
    rw [AlgHom.toLinearMap_apply, map_mul, involute_ι, neg_mul]
    exact Submodule.neg_mem _ (ι_mul_mem_koszulFiltration_succ hv (ih hb))

/-- `koszulFiltration N p` is closed under left multiplication by arbitrary elements of
`ExteriorAlgebra R M`. -/
theorem mul_mem_koszulFiltration_left {N : Submodule R M} {p : ℕ}
    {y x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) :
    y * x ∈ koszulFiltration N p := by
  induction p generalizing x y with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine (koszulFiltration_succ_le_comap_iff (L := koszulFiltration N (p + 1))
      (LinearMap.mulLeft R y)).mpr (fun v hv b hb ↦ ?_) hx
    have hcomm : y * _root_.ExteriorAlgebra.ι R v =
        _root_.ExteriorAlgebra.ι R v * involute (Q := (0 : QuadraticForm R M)) y := by
      have h := _root_.ExteriorAlgebra.ι_mul_eq_involute_mul v
        (involute (Q := (0 : QuadraticForm R M)) y)
      simpa only [involute_involute] using h.symm
    rw [LinearMap.mulLeft_apply, ← mul_assoc, hcomm, mul_assoc]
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
  rw [eq_bot_iff, koszulFiltration_succ_le_iff]
  intro v hv _ _
  simp only [Submodule.mem_bot] at hv
  rw [hv, map_zero, zero_mul]
  exact Submodule.zero_mem _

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

/-- A wedge of `n` vectors at least `p` of which lie in `N` belongs to `koszulFiltration N p`. -/
theorem ιMulti_mem_koszulFiltration {N : Submodule R M} {n p : ℕ} {v : Fin n → M}
    {s : Finset (Fin n)} (hs : p ≤ s.card) (hv : ∀ k ∈ s, v k ∈ N) :
    _root_.ExteriorAlgebra.ιMulti R n v ∈ koszulFiltration N p := by
  refine koszulFiltration_antitone N hs ?_
  clear hs
  induction n with
  | zero =>
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty s)]
    exact Submodule.mem_top
  | succ n ih =>
    classical
    rw [_root_.ExteriorAlgebra.ιMulti_succ_apply]
    set t : Finset (Fin n) := s.preimage Fin.succ (Fin.succ_injective _).injOn
    have ht : ∀ k ∈ t, Matrix.vecTail v k ∈ N := fun k hk ↦ hv _ (Finset.mem_preimage.mp hk)
    have ht' : t = ({k | k.succ ∈ s} : Finset (Fin n)) := by
      ext k
      rw [Finset.mem_preimage, Finset.mem_filter, and_iff_right (Finset.mem_univ k)]
    have hcard : s.card = (if (0 : Fin (n + 1)) ∈ s then 1 else 0) + t.card := by
      rw [ht', ← Fin.card_filter_univ_succ' (· ∈ s), Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    by_cases h0s : (0 : Fin (n + 1)) ∈ s
    · rw [show s.card = t.card + 1 by simp only [h0s, ite_true] at hcard; omega]
      exact ι_mul_mem_koszulFiltration_succ (hv 0 h0s) (ih ht)
    · rw [show s.card = t.card by simp only [h0s, ite_false] at hcard; omega]
      exact mul_mem_koszulFiltration_left (ih ht)

/-- For `N = range f`, the Koszul filtration step `K^p` is `f(⋀ᵖ M') · ⋀ M`. -/
theorem koszulFiltration_range {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M' →ₗ[R] M)
    (p : ℕ) :
    koszulFiltration (LinearMap.range f) p =
      (⋀[R]^p M').map (_root_.ExteriorAlgebra.map f).toLinearMap * ⊤ := by
  have h : Submodule.span R (_root_.ExteriorAlgebra.ι R '' (LinearMap.range f : Set M)) =
      (LinearMap.range (_root_.ExteriorAlgebra.ι R (M := M'))).map
        (_root_.ExteriorAlgebra.map f).toLinearMap := by
    rw [Submodule.span_image, Submodule.span_eq]
    exact (_root_.ExteriorAlgebra.ι_range_map_map f).symm
  rw [koszulFiltration_eq_pow_mul_top, h, ← Submodule.map_pow]

/-- For `N = range f`, the Koszul filtration step `K^p = f(⋀ᵖ M') · ⋀ M` lies in a submodule `L`
if and only if every product `f a * b` with `a ∈ ⋀ᵖ M'` does. -/
theorem koszulFiltration_range_le_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M' →ₗ[R] M) {p : ℕ} {L : Submodule R (_root_.ExteriorAlgebra R M)} :
    koszulFiltration (LinearMap.range f) p ≤ L ↔
      ∀ a ∈ ⋀[R]^p M', ∀ b, _root_.ExteriorAlgebra.map f a * b ∈ L := by
  simp only [koszulFiltration_range, Submodule.mul_le, Submodule.mem_map, Submodule.mem_top,
    forall_const, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, AlgHom.toLinearMap_apply]

/-- `ExteriorAlgebra.map f` maps `koszulFiltration N p` into `koszulFiltration (N.map f) p`. -/
theorem map_mem_koszulFiltration {P : Type*} [AddCommGroup P] [Module R P]
    {N : Submodule R M} (f : M →ₗ[R] P) {p : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) :
    _root_.ExteriorAlgebra.map f x ∈ koszulFiltration (N.map f) p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    refine (koszulFiltration_succ_le_comap_iff (L := koszulFiltration (N.map f) (p + 1))
      (_root_.ExteriorAlgebra.map f).toLinearMap).mpr (fun v hv b hb ↦ ?_) hx
    rw [AlgHom.toLinearMap_apply, map_mul, _root_.ExteriorAlgebra.map_apply_ι]
    exact ι_mul_mem_koszulFiltration_succ (Submodule.mem_map_of_mem hv) (ih hb)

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

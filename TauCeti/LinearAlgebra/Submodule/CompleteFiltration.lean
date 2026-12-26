/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Pi

/-!
# Complete separated filtrations and inverting `1 + T`

A descending filtration `F 0 ⊇ F 1 ⊇ ⋯` of a module by submodules is *complete and separated*
when its intersection is zero and every sequence whose consecutive differences lie deeper and
deeper in the filtration has a limit, unique by separatedness.  This is the filtered analogue of
Mathlib's `IsAdicComplete`, for a filtration which need not consist of the powers of an ideal.
The main examples are products graded by a weight, such as tensor coalgebras completed with
respect to tensor length.

On such a module, with `F 0` everything, an endomorphism `T` which raises the filtration,
`T (F n) ⊆ F (n + 1)`, has `1 + T` invertible: the geometric series `∑ₖ (-T)ᵏ y` converges.
This is the convergent counterpart of the pointwise-finite case
`Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero`, and it is the input to the
perturbation lemma for complete filtered contractions, where the series need not be finite.

## Main definitions

* `TauCeti.IsCompleteFiltration`: a complete separated descending filtration by submodules.

## Main results

* `TauCeti.IsCompleteFiltration.bijOn_of_graded` gives bijectivity on initial submodules
  from injectivity and surjectivity on graded pieces for a semilinear map.
* `TauCeti.IsCompleteFiltration.bijOn_of_unit_scalar`: unit scalar action on graded pieces
  gives a bijection on the initial submodule of a complete separated filtration.
* `TauCeti.IsCompleteFiltration.bijOn_one_sub`: if `T` raises a complete separated filtration,
  then `1 - T` is bijective on its initial submodule, which may be proper.

* `Module.End.mem_of_one_add_apply_mem`: if `T` raises a decreasing filtration with `F 0 = ⊤`,
  then `(1 + T) u ∈ F k` forces `u ∈ F k`.
* `TauCeti.IsCompleteFiltration.isUnit_one_add`: `1 + T` is a unit when `T` raises a complete
  separated filtration with `F 0 = ⊤`.
* `Module.End.ringInverse_one_add_apply_sub_sum_mem`: when `1 + T` is invertible, its inverse
  is the limit of the partial geometric sums, with an explicit rate of convergence.
* `Module.End.ringInverse_one_add_apply_mem`: the inverse preserves the filtration.
* `TauCeti.IsCompleteFiltration.comp_sub_right`: delaying a complete filtration by `d` steps,
  `n ↦ F (n - d)`, keeps it complete and separated.
* `TauCeti.IsCompleteFiltration.surjOn`: a semilinear map from a complete filtration `F` to a
  separated filtration `G` that preserves filtration steps and is surjective on the associated
  graded modules maps `F 0` onto `G 0`.
* `TauCeti.IsCompleteFiltration.of_eq_bot`: a decreasing filtration reaching `⊥` is complete and
  separated.
* `TauCeti.IsCompleteFiltration.pi`: a product of complete separated filtrations, filtered
  coordinatewise, is complete and separated.
* `TauCeti.IsCompleteFiltration.comap`: the preimage of a complete filtration under an injection
  whose range contains `F 0` is complete.
* `TauCeti.IsCompleteFiltration.restrictScalars`: a complete filtration by submodules over a ring
  stays complete when they are read as submodules over a ring of scalars below it.
* `TauCeti.isCompleteFiltration_pi`: the filtration of a product `∀ i, E i` by vanishing of the
  coordinates of weight below `n` is complete and separated.

## References

* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra II*, Illinois Journal of Mathematics 35 (1991), 357--373.
-/

public section

variable {R M : Type*}

namespace Module.End

variable [Semiring R] [AddCommMonoid M] [Module R M] {F : ℕ → Submodule R M}
  {T : Module.End R M}

/-- A map raising a filtration by one step raises it by `k` steps after `k` iterations. -/
theorem pow_apply_mem_of_map_le (hT : ∀ n, (F n).map T ≤ F (n + 1)) {m : ℕ} {y : M}
    (hy : y ∈ F m) (k : ℕ) : (T ^ k) y ∈ F (m + k) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← add_assoc]
    exact hT _ ⟨_, ih, rfl⟩

/-- If a family of submodules starts at the whole semimodule and vanishes at order `r`,
any endomorphism raising its order by one has zero `r`-th power. The family need not
be decreasing, and the coefficient semiring need not admit subtraction.

Adapted from `Mei/LinearAlgebra/ModuleFiltration/FiniteLength.lean` by Kimi K3 and Codex
(copyright 2026 Mei contributors, Apache 2.0), at commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f`.
Source: https://github.com/yuma-mizuno-lean/Mei/blob/7f1e4c7714fb020473694755ad8748c8f15d0e7f/Mei/LinearAlgebra/ModuleFiltration/FiniteLength.lean
-/
theorem pow_eq_zero_of_map_le (hT : ∀ n, (F n).map T ≤ F (n + 1))
    (hzero : F 0 = ⊤) {r : ℕ} (hr : F r = ⊥) : T ^ r = 0 := by
  ext x
  simpa [hr] using pow_apply_mem_of_map_le hT (by simp [hzero] : x ∈ F 0) r

end Module.End

variable [Ring R] [AddCommGroup M] [Module R M]

namespace TauCeti

/-- A descending filtration `F 0 ⊇ F 1 ⊇ ⋯` of a module by submodules is **complete and
separated** when only `0` lies in every `F n`, and every sequence `x` with
`x (n + 1) - x n ∈ F n` for all `n` has a limit `L`, meaning `L - x n ∈ F n` for all `n`.
Equivalently, the module maps isomorphically onto the inverse limit of the quotients `M ⧸ F n`. -/
structure IsCompleteFiltration (F : ℕ → Submodule R M) : Prop where
  /-- The filtration is decreasing. -/
  antitone : Antitone F
  /-- The filtration is separated: its intersection is zero. -/
  eq_zero_of_forall_mem : ∀ x, (∀ n, x ∈ F n) → x = 0
  /-- The filtration is complete: a sequence whose consecutive differences lie deeper and deeper
  in the filtration has a limit. -/
  exists_limit : ∀ x : ℕ → M, (∀ n, x (n + 1) - x n ∈ F n) → ∃ L, ∀ n, L - x n ∈ F n

namespace IsCompleteFiltration

variable {F : ℕ → Submodule R M} (hF : IsCompleteFiltration F)
include hF

/-- **Tails of a complete filtration are complete.** Dropping the first `d` terms of a complete
separated filtration gives a complete separated filtration. -/
theorem comp_add_right (d : ℕ) : IsCompleteFiltration fun n ↦ F (n + d) where
  antitone _ _ h := hF.antitone (Nat.add_le_add_right h d)
  eq_zero_of_forall_mem x hx :=
    hF.eq_zero_of_forall_mem x fun n ↦ hF.antitone (Nat.le_add_right n d) (hx n)
  exists_limit x hx := by
    -- Delay the sequence by `d` steps, repeating its first term; the delayed sequence converges
    -- for `F`, and its limit is a limit of `x` for the tail.
    obtain ⟨L, hL⟩ := hF.exists_limit (fun n ↦ x (n - d)) fun n ↦ by
      rcases Nat.lt_or_ge n d with hn | hn
      · simp [Nat.sub_eq_zero_of_le hn, Nat.sub_eq_zero_of_le hn.le]
      · simpa [Nat.sub_add_comm hn, Nat.sub_add_cancel hn] using hx (n - d)
    exact ⟨L, fun n ↦ by simpa using hL (n + d)⟩

/-- **Delaying a complete filtration.** Repeating the first term of a complete separated
filtration `d` more times, `n ↦ F (n - d)`, gives a complete separated filtration. -/
theorem comp_sub_right (d : ℕ) : IsCompleteFiltration fun n ↦ F (n - d) where
  antitone _ _ h := hF.antitone (Nat.sub_le_sub_right h d)
  eq_zero_of_forall_mem x hx := hF.eq_zero_of_forall_mem x fun n ↦ by simpa using hx (n + d)
  exists_limit x hx := by
    -- The tail `n ↦ x (n + d)` converges for `F`; up to step `d` the terms agree modulo `F 0`.
    obtain ⟨L, hL⟩ := hF.exists_limit (fun n ↦ x (n + d)) fun n ↦ by
      simpa [Nat.add_right_comm n 1 d] using hx (n + d)
    refine ⟨L, fun n ↦ ?_⟩
    rcases Nat.lt_or_ge n d with hn | hn
    · have hxn : ∀ m, n ≤ m → m ≤ d → x m - x n ∈ F 0 := fun m hnm ↦ by
        induction m, hnm using Nat.le_induction with
        | base => simp
        | succ m _ ih =>
          intro hm
          have h := hx m
          rw [Nat.sub_eq_zero_of_le (by omega)] at h
          simpa using add_mem h (ih (by omega))
      rw [Nat.sub_eq_zero_of_le hn.le]
      simpa using add_mem (hL 0) (hxn d hn.le le_rfl)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simpa using hL m

/-- **Successive approximation.** Let `f` be semilinear over `σ : R →+* S`. For `σ = RingHom.id R`
this includes linear maps. Suppose `f` sends a complete filtration `F` into a separated
filtration `G`, with `f (F n) ⊆ G n`. If `f` is surjective on the associated graded modules, in
the sense that every element of `G n` is the image of an element of `F n` up to an element of
`G (n + 1)`, then `f` maps `F 0` onto `G 0`. This is the analogue, for filtrations which need not
come from the powers of an ideal, of Mathlib's `surjective_of_mkQ_comp_surjective`. -/
theorem surjOn {S N : Type*} [Ring S] [AddCommGroup N] [Module S N] {σ : R →+* S}
    {G : ℕ → Submodule S N}
    (hG : ∀ y, (∀ n, y ∈ G n) → y = 0) (f : M →ₛₗ[σ] N) (hf : ∀ n, F n ≤ (G n).comap f)
    (h : ∀ n, ∀ z ∈ G n, ∃ x ∈ F n, z - f x ∈ G (n + 1)) :
    Set.SurjOn f (F 0) (G 0) := by
  intro y hy
  -- Correct `y` one filtration step at a time: `x n` satisfies `y - f (x n) ∈ G n`.
  let x : (n : ℕ) → {x : M // y - f x ∈ G n} := fun n ↦ Nat.rec ⟨0, by simpa using hy⟩
    (fun n xn ↦ ⟨xn.val + (h n _ xn.property).choose, by
      rw [map_add, ← sub_sub]
      exact (h n _ xn.property).choose_spec.2⟩) n
  have hx (n : ℕ) : (x (n + 1)).val - (x n).val = (h n _ (x n).property).choose
      := add_sub_cancel_left _ _
  obtain ⟨L, hL⟩ := hF.exists_limit (fun n ↦ (x n).val) fun n ↦ by
    rw [hx]
    exact (h n _ (x n).property).choose_spec.1
  refine ⟨L, by simpa [x] using hL 0, (sub_eq_zero.1 (hG _ fun n ↦ ?_)).symm⟩
  rw [← sub_sub_sub_cancel_right y (f L) (f (x n).val), ← map_sub]
  exact sub_mem (x n).property (hf n (hL n))

end IsCompleteFiltration

/-- **Pulling back a complete filtration along an injection.** If `ι : M →ₗ[R] N` is injective,
`F` is a complete separated filtration of `N`, and `F 0` lies in the range of `ι`, then the
preimages `ι⁻¹(F n)` form a complete separated filtration of `M`: a submodule of `N` containing
`F 0` inherits the completeness of `F`. -/
theorem IsCompleteFiltration.comap {N : Type*} [AddCommGroup N] [Module R N]
    {F : ℕ → Submodule R N} (hF : IsCompleteFiltration F) (ι : M →ₗ[R] N)
    (hι : Function.Injective ι) (h₀ : F 0 ≤ LinearMap.range ι) :
    IsCompleteFiltration fun n ↦ (F n).comap ι where
  antitone _ _ h := Submodule.comap_mono (hF.antitone h)
  eq_zero_of_forall_mem x hx := hι (by rw [map_zero]; exact hF.eq_zero_of_forall_mem _ hx)
  exists_limit x hx := by
    obtain ⟨L, hL⟩ := hF.exists_limit (fun n ↦ ι (x n)) fun n ↦ by
      simpa only [map_sub] using Submodule.mem_comap.1 (hx n)
    -- The limit lies in the range of `ι`, since it differs from `ι (x 0)` by an element of `F 0`.
    obtain ⟨u, hu⟩ := h₀ (hL 0)
    refine ⟨u + x 0, fun n ↦ Submodule.mem_comap.2 ?_⟩
    rw [map_sub, map_add, hu, sub_add_cancel]
    exact hL n

/-- **Complete filtrations pull back along linear equivalences.** If `F` is a complete separated
filtration of `M` and `e : N ≃ₗ[R] M`, the preimages of the `F n` form a complete separated
filtration of `N`. -/
theorem IsCompleteFiltration.comap_linearEquiv {F : ℕ → Submodule R M}
    (hF : IsCompleteFiltration F) {N : Type*} [AddCommGroup N] [Module R N] (e : N ≃ₗ[R] M) :
    IsCompleteFiltration fun n ↦ (F n).comap (e : N →ₗ[R] M) :=
  hF.comap (e : N →ₗ[R] M) e.injective (by simp)

variable (R) in
/-- **Restricting scalars.** A complete separated filtration of an `S`-module by `S`-submodules,
read as a filtration by `R`-submodules through a scalar tower `R → S → M`, is complete and
separated. For instance, a complete separated filtration of an `R`-algebra by ideals is one by
`R`-submodules. -/
theorem IsCompleteFiltration.restrictScalars {S : Type*} [Ring S] [Module S M] [SMul R S]
    [IsScalarTower R S M] {F : ℕ → Submodule S M} (hF : IsCompleteFiltration F) :
    IsCompleteFiltration fun n ↦ (F n).restrictScalars R where
  antitone _ _ h := Submodule.restrictScalars_mono R (hF.antitone h)
  eq_zero_of_forall_mem := hF.eq_zero_of_forall_mem
  exists_limit := hF.exists_limit


section Graded

variable {S N : Type*} [Ring S] [AddCommGroup N] [Module S N] {σ : R →+* S}
  {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}
  (hG : Antitone G) (f : M →ₛₗ[σ] N)

/-- Starting in the initial submodule, reflection of the successive steps detects
membership at any depth where the image has passed all the preceding steps. -/
private theorem mem_of_graded
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    {x : M} (hx : x ∈ F 0) (n : ℕ) (h : ∀ i ≤ n, f x ∈ G i) : x ∈ F n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact hi n x (ih fun i hle ↦ h i (Nat.le_succ_of_le hle)) (h _ le_rfl)

include hG in
/-- For a decreasing target filtration, membership of the image at a single step
suffices for a vector in the initial submodule. -/
theorem mem_of_map_mem_of_graded
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    {x : M} (hx : x ∈ F 0) (n : ℕ) (h : f x ∈ G n) : x ∈ F n :=
  mem_of_graded f hi hx n fun _ hle ↦ hG hle h

include hG in
/-- Injectivity on the initial quotient and each graded piece detects membership
in every filtration step. -/
theorem comap_le_of_graded (h0 : (G 0).comap f ≤ F 0)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1)) (n : ℕ) :
    (G n).comap f ≤ F n :=
  fun _ hx ↦ mem_of_map_mem_of_graded hG f hi (h0 (hG (Nat.zero_le n) hx)) n hx

end Graded

section Scalar

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
  {J : ℕ → Submodule A V} (hJ : Antitone J)
  (B : Module.End A V)

include hJ in
/-- Acting by scalars on the successive quotients preserves the filtration. -/
theorem le_comap_of_scalar (c : ℕ → A)
    (hB : ∀ n, ∀ x ∈ J n, B x - c n • x ∈ J (n + 1)) (n : ℕ) : J n ≤ (J n).comap B := by
  intro x hx
  have h := hJ (Nat.le_succ n) (hB n x hx)
  exact (Submodule.sub_mem_iff_left _ ((J n).smul_mem (c n) hx)).mp h

variable (c : ℕ → Aˣ) (hB : ∀ n, ∀ x ∈ J n, B x - (c n : A) • x ∈ J (n + 1))

include hB in
/-- A unit on the graded piece reflects membership in the next step. -/
theorem mem_succ_of_unit_scalar (n : ℕ) (x : V) (hx : x ∈ J n)
    (he : B x ∈ J (n + 1)) : x ∈ J (n + 1) := by
  have h := (Submodule.sub_mem_iff_right _ he).mp (hB n x hx)
  simpa [smul_smul] using (J (n + 1)).smul_mem (↑(c n)⁻¹ : A) h

include hB in
/-- If `B` acts by a unit scalar on each successive quotient, it is surjective there:
every `y ∈ J n` agrees with some `B x` modulo `J (n + 1)` for `x ∈ J n`. -/
theorem exists_sub_mem_of_unit_scalar (n : ℕ) (y : V) (hy : y ∈ J n) :
    ∃ x ∈ J n, B x - y ∈ J (n + 1) := by
  have h := (J n).smul_mem (↑(c n)⁻¹ : A) hy
  exact ⟨_, h, by simpa [smul_smul] using hB n _ h⟩

end Scalar

end TauCeti

namespace Module.End

variable {F : ℕ → Submodule R M} {T : Module.End R M}

/-- If `T` raises a decreasing filtration with `F 0 = ⊤`, then `(1 + T) u ∈ F k` forces
`u ∈ F k`.  No completeness is needed. -/
theorem mem_of_one_add_apply_mem (hanti : Antitone F) (hF0 : F 0 = ⊤)
    (hT : ∀ n, (F n).map T ≤ F (n + 1)) {u : M} {k : ℕ} (hu : (1 + T) u ∈ F k) : u ∈ F k := by
  exact TauCeti.comap_le_of_graded hanti (1 + T) (by simp [hF0])
    (fun n x hx he ↦ by simpa using sub_mem he (hT n ⟨x, hx, rfl⟩)) k hu

/-- **The inverse of `1 + T` is the sum of the geometric series.**  If `T` raises a decreasing
filtration with `F 0 = ⊤` and `1 + T` is invertible, then on `y ∈ F m` the inverse of `1 + T`
differs from the partial sum `∑_{k < n} (-T)ᵏ y` by an element of `F (m + n)`.  No completeness is
needed once invertibility is known; on a complete filtration it is supplied by
`TauCeti.IsCompleteFiltration.isUnit_one_add`. -/
theorem ringInverse_one_add_apply_sub_sum_mem (hanti : Antitone F) (hF0 : F 0 = ⊤)
    (hT : ∀ n, (F n).map T ≤ F (n + 1)) (hu : IsUnit (1 + T)) {m : ℕ} {y : M} (hy : y ∈ F m)
    (n : ℕ) : Ring.inverse (1 + T) y - ∑ k ∈ Finset.range n, ((-T) ^ k) y ∈ F (m + n) := by
  refine mem_of_one_add_apply_mem hanti hF0 hT ?_
  have hinv : (1 + T) (Ring.inverse (1 + T) y) = y := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hgeom := LinearMap.congr_fun (mul_neg_geom_sum (-T) n) y
  rw [sub_neg_eq_add, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.sum_apply] at hgeom
  rw [map_sub, hinv, hgeom, sub_sub_cancel]
  exact pow_apply_mem_of_map_le (by simpa using hT) hy n

/-- If `T` raises a decreasing filtration with `F 0 = ⊤`, then the inverse of `1 + T` preserves
the filtration.  When `1 + T` is not invertible, `Ring.inverse (1 + T) = 0`. -/
theorem ringInverse_one_add_apply_mem (hanti : Antitone F) (hF0 : F 0 = ⊤)
    (hT : ∀ n, (F n).map T ≤ F (n + 1)) {m : ℕ} {y : M} (hy : y ∈ F m) :
    Ring.inverse (1 + T) y ∈ F m := by
  by_cases hu : IsUnit (1 + T)
  · simpa using ringInverse_one_add_apply_sub_sum_mem hanti hF0 hT hu hy 0
  · simp [Ring.inverse_non_unit _ hu]

end Module.End

namespace TauCeti.IsCompleteFiltration

variable {F : ℕ → Submodule R M} (hF : IsCompleteFiltration F) (hF0 : F 0 = ⊤)
  {T : Module.End R M} (hT : ∀ n, (F n).map T ≤ F (n + 1))
include hF

/-- A semilinear map from a complete separated filtration to a separated filtration
that is bijective on successive quotients is bijective on the initial submodules.
The initial submodules can be proper. -/
theorem bijOn_of_graded {S N : Type*} [Ring S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {G : ℕ → Submodule S N}
    (hG : ∀ y, (∀ n, y ∈ G n) → y = 0) (f : M →ₛₗ[σ] N) (hf : ∀ n, F n ≤ (G n).comap f)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    (hs : ∀ n, ∀ z ∈ G n, ∃ x ∈ F n, z - f x ∈ G (n + 1)) :
    Set.BijOn f (F 0) (G 0) := by
  refine ⟨fun _ hx ↦ hf 0 hx, ?_, hF.surjOn hG f hf hs⟩
  rw [Set.injOn_iff_map_eq_zero]
  intro x hx he
  exact hF.eq_zero_of_forall_mem x fun n ↦
    mem_of_graded f hi hx n fun i _ ↦ by rw [he]; exact (G i).zero_mem

/-- An endomorphism acting by a unit scalar on each graded piece of a complete separated
filtration is bijective on its initial submodule, which may be proper. -/
theorem bijOn_of_unit_scalar (B : Module.End R M) (c : ℕ → Rˣ)
    (hB : ∀ n, ∀ x ∈ F n, B x - (c n : R) • x ∈ F (n + 1)) :
    Set.BijOn B (F 0) (F 0) := by
  refine hF.bijOn_of_graded hF.eq_zero_of_forall_mem B
    (le_comap_of_scalar hF.antitone B (fun n ↦ (c n : R)) hB)
    (mem_succ_of_unit_scalar B c hB) fun n y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := exists_sub_mem_of_unit_scalar B c hB n y hy
  exact ⟨x, hx, by simpa only [neg_sub] using (F (n + 1)).neg_mem hxy⟩

include hT

/-- If `T` raises a complete separated filtration, then `1 - T` is bijective on `F 0`,
even when this initial submodule is proper. -/
theorem bijOn_one_sub : Set.BijOn ⇑(1 - T) (F 0) (F 0) := by
  apply hF.bijOn_of_unit_scalar (1 - T) (fun _ ↦ 1)
  intro n x hx
  simpa [sub_right_comm] using (F (n + 1)).neg_mem (hT n ⟨x, hx, rfl⟩)

include hF0
/-- **Inverting `1 + T` on a complete filtered module.**  If `T` raises a complete separated
filtration with `F 0 = ⊤`, then `1 + T` is invertible, its inverse being the convergent geometric
series `∑ₖ (-T)ᵏ` (`Module.End.ringInverse_one_add_apply_sub_sum_mem`). -/
theorem isUnit_one_add : IsUnit (1 + T) := by
  have hneg (n : ℕ) : (F n).map (-T) ≤ F (n + 1) := by
    simpa only [Submodule.map_neg] using hT n
  simpa only [hF0, Submodule.top_coe, sub_neg_eq_add, Set.bijOn_univ, Module.End.isUnit_iff]
    using hF.bijOn_one_sub hneg

end TauCeti.IsCompleteFiltration

namespace TauCeti

/-- **Filtrations reaching zero are complete.** A decreasing filtration with `F N = ⊥` for some
`N` is complete and separated: a sequence with `x (n + 1) - x n ∈ F n` is constant from step `N`
on, and its value there is a limit. -/
theorem IsCompleteFiltration.of_eq_bot {F : ℕ → Submodule R M} (hF : Antitone F) {N : ℕ}
    (hN : F N = ⊥) : IsCompleteFiltration F where
  antitone := hF
  eq_zero_of_forall_mem x hx := by simpa [hN] using hx N
  exists_limit x hx := by
    -- The differences `x m - x n` for `n ≤ m` lie in `F n`.
    have hsub : ∀ n m, n ≤ m → x m - x n ∈ F n := fun n m hnm ↦ by
      induction m, hnm using Nat.le_induction with
      | base => simp
      | succ m hnm ih =>
        simpa using add_mem (hF hnm (hx m)) ih
    refine ⟨x N, fun n ↦ ?_⟩
    rcases le_total n N with hn | hn
    · exact hsub n N hn
    · have h := hsub N n hn
      rw [hN, Submodule.mem_bot, sub_eq_zero] at h
      simp [h]

/-- **Products of complete filtrations are complete.** If each `E i` carries a complete separated
filtration `F i`, then the product `∀ i, E i` filtered coordinatewise, by `∏ i, F i n`, is
complete and separated. -/
theorem IsCompleteFiltration.pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module R (E i)] {F : ∀ i, ℕ → Submodule R (E i)}
    (hF : ∀ i, IsCompleteFiltration (F i)) :
    IsCompleteFiltration fun n ↦ Submodule.pi Set.univ fun i ↦ F i n where
  antitone _ _ h _ hx :=
    Submodule.mem_pi.2 fun i _ ↦ (hF i).antitone h (Submodule.mem_pi.1 hx i trivial)
  eq_zero_of_forall_mem x hx := funext fun i ↦
    (hF i).eq_zero_of_forall_mem (x i) fun n ↦ Submodule.mem_pi.1 (hx n) i trivial
  exists_limit x hx := by
    choose L hL using fun i ↦
      (hF i).exists_limit (fun n ↦ x n i) fun n ↦ Submodule.mem_pi.1 (hx n) i trivial
    exact ⟨L, fun n ↦ Submodule.mem_pi.2 fun i _ ↦ hL i n⟩

/-- **Weight filtrations of products are complete.**  Let `w` assign a weight to each factor of
the product `∀ i, E i`.  The filtration whose `n`-th term consists of the families vanishing in
every coordinate of weight below `n` is complete and separated: it is the product of the
coordinate filtrations `n ↦ if w i < n then ⊥ else ⊤`, each of which reaches `⊥`. -/
theorem isCompleteFiltration_pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module R (E i)] (w : ι → ℕ) (F : ℕ → Submodule R (∀ i, E i))
    (hF : ∀ n x, x ∈ F n ↔ ∀ i, w i < n → x i = 0) : IsCompleteFiltration F := by
  have hG : ∀ i, IsCompleteFiltration fun n ↦ (if w i < n then ⊥ else ⊤ : Submodule R (E i)) :=
    fun i ↦ .of_eq_bot (N := w i + 1) (fun m n hmn ↦ by
      split_ifs <;> first | exact bot_le | exact le_top | omega) (by simp)
  convert IsCompleteFiltration.pi hG with n
  ext x
  simp only [hF, Submodule.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun i ↦ ?_
  split_ifs with h <;> simp [h]

end TauCeti

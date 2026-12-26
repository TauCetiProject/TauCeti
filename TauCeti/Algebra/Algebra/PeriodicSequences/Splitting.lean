/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Algebra.Algebra.PeriodicSequences
public import TauCeti.Algebra.Exact.Koszul

import Mathlib.Data.Nat.Periodic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Splitting and tensor exactness for periodic sequences

For a commutative semiring `R` and an `R`-algebra `S`, evaluating a periodic sequence at `0`
(`TauCeti.periodicSequences.evalAt R S 0`) is an `R`-linear retraction of `const R S`, and for every
`R`-module `M` the fixed points of `σ ⊗ M` on `periodicSequences R S ⊗[R] M` are precisely the
range of `const ⊗ M` (`TauCeti.periodicSequences.rTensor_shift_eq_self_iff`, with no ring or
torsion assumption on `S` and no flatness assumption on `M`). The proof uses the residue-class
embeddings `TauCeti.periodicSequences.periodicIndicator` and the period-`N` projection
`TauCeti.periodicSequences.periodProj`, which for `N > 0` resolves any `N`-periodic sequence into
its first `N` coordinates (and is the zero map when `N = 0`). When `S` has torsion underlying
additive monoid (`IsAddTorsion S`) — in particular whenever `(p : S) = 0` for a positive integer
`p` — the partial-sum operator
`f ↦ (k ↦ ∑ i ∈ Finset.range k, f i)` preserves periodicity and defines an `R`-linear endomorphism
`TauCeti.periodicSequences.partialSums` of `periodicSequences R S`.

When `R` is a commutative ring and `S` is a ring, `const ⊗ M` and `(σ - 1) ⊗ M` are exact at
`periodicSequences R S ⊗[R] M` for every `R`-module `M`. When in addition `IsAddTorsion S`,
`evalAt R S 0` and `partialSums` split the short exact sequence
`0 → S → periodicSequences R S →^{σ - 1} periodicSequences R S → 0` over `R`, making
`(σ - 1) ⊗ M` surjective as well: `const ⊗ M` and `σ ⊗ M` are Koszul-exact
(`Function.KoszulExact`).

## Main definitions

* `TauCeti.periodicSequences.evalAt`: `R`-linear evaluation at `k : ℕ` on `periodicSequences R S`.
* `TauCeti.periodicSequences.periodicIndicator`: for `j : Fin N`, the `R`-linear
  embedding `s ↦ (k ↦ if k % N = j then s else 0)` of `S` into `periodicSequences R S`.
* `TauCeti.periodicSequences.periodProj`: for `N > 0`, the `R`-linear projection onto
  `N`-periodic sequences `f ↦ ∑ j : Fin N, periodicIndicator R S N j (f.val j)` (and the zero map
  when `N = 0`).
* `TauCeti.periodicSequences.partialSums`: for `IsAddTorsion S`, the `R`-linear partial-sum
  operator `f ↦ (k ↦ ∑ i ∈ Finset.range k, f i)` on `periodicSequences R S`.

## Main results

* `IsAddTorsion.of_natCast_eq_zero`: a semiring in which a positive integer maps to `0` has
  torsion underlying additive monoid.
* `TauCeti.periodicSequences.evalAt_apply`, `TauCeti.periodicSequences.evalAt_comp_const`,
  `TauCeti.periodicSequences.evalAt_comp_shift`: coordinate evaluation and compatibility with
  `const` and `shift`.
* `TauCeti.periodicSequences.periodicIndicator_apply_val`,
  `TauCeti.periodicSequences.sum_periodicIndicator`,
  `TauCeti.periodicSequences.periodProj_apply_val`,
  `TauCeti.periodicSequences.periodProj_eq_self`,
  `TauCeti.periodicSequences.periodProj_periodic`,
  `TauCeti.periodicSequences.periodProj_eq_self_iff`,
  `TauCeti.periodicSequences.periodProj_periodProj`,
  `TauCeti.periodicSequences.periodProj_comp_periodProj`: evaluation of `periodicIndicator`,
  `∑ j : Fin N, periodicIndicator R S N j = const R S` (for `N > 0`), evaluation of `periodProj`
  (for `N > 0`), `N`-periodicity, fixed-point characterization (for `N > 0`), and idempotence of
  `periodProj`.
* `TauCeti.periodicSequences.rTensor_const_injective`,
  `TauCeti.periodicSequences.rTensor_shift_eq_self_iff`:
  over any commutative semiring `R` and `R`-algebra `S`, `const ⊗ M` is injective and the fixed
  points of `σ ⊗ M` are precisely the range of `const ⊗ M`, for every `R`-module `M`.
* `TauCeti.periodicSequences.partialSums_apply_val`,
  `TauCeti.periodicSequences.shift_sub_id_comp_const`,
  `TauCeti.periodicSequences.shift_sub_id_comp_partialSums`,
  `TauCeti.periodicSequences.const_comp_evalAt_zero_add_partialSums_comp_shift_sub_id`:
  the `R`-linear splitting identities for `const` and `σ - 1`.
* `TauCeti.periodicSequences.rTensor_shift_sub_id_surjective`,
  `TauCeti.periodicSequences.rTensor_exact_const_shift_sub_id`:
  surjectivity of `(σ - 1) ⊗ M` (under `IsAddTorsion S`) and exactness of `const ⊗ M` and
  `(σ - 1) ⊗ M`, for every `R`-module `M`.
* `TauCeti.periodicSequences.koszulExact_rTensor_const_shift`: under `IsAddTorsion S`, the maps
  `const ⊗ M` and `σ ⊗ M` are Koszul-exact, i.e.
  `0 → S ⊗ M → periodicSequences R S ⊗ M → periodicSequences R S ⊗ M → 0` with maps `const ⊗ M`
  and `(σ - 1) ⊗ M` is exact; `TauCeti.periodicSequences.koszulExact_lTensor_const_shift` is the
  same with `M` on the left.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.koszulExact_shift`, whose
  statement is `koszulExact_rTensor_const_shift`). Generalized from `O♭`-algebras
  (characteristic `p`) to arbitrary `R`-algebras `S` (with
  `[CommSemiring R] [Semiring S]` for `evalAt`, `periodicIndicator`, `periodProj`, `partialSums`,
  `rTensor_const_injective`, and `rTensor_shift_eq_self_iff`, and `IsAddTorsion S` required only
  for `partialSums` and surjectivity of `(σ - 1) ⊗ M`) and arbitrary universes.
-/

public section

open Finset

/-- A semiring in which a positive integer `p` maps to `0` has torsion underlying additive monoid:
every element is killed by `p`. -/
theorem IsAddTorsion.of_natCast_eq_zero {S : Type*} [NonAssocSemiring S] {p : ℕ} (hp : 0 < p)
    (h : (p : S) = 0) : IsAddTorsion S :=
  fun z ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp, by rw [nsmul_eq_mul, h, zero_mul]⟩

namespace TauCeti.periodicSequences

section Semiring

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- Evaluation at index `k : ℕ` on `periodicSequences R S`, as an `R`-linear map. -/
def evalAt (k : ℕ) : periodicSequences R S →ₗ[R] S :=
  (LinearMap.proj k).comp (periodicSequences R S).toSubmodule.subtype

@[simp]
theorem evalAt_apply (k : ℕ) (f : periodicSequences R S) : evalAt R S k f = f.val k := by rfl

/-- Evaluating a constant sequence at any index `k` recovers the constant. -/
@[simp]
theorem evalAt_comp_const (k : ℕ) :
    (evalAt R S k).comp (const R S).toLinearMap = LinearMap.id := by
  ext c
  simp

/-- Evaluating a shifted sequence at `k` is evaluation at `k + 1`. -/
@[simp]
theorem evalAt_comp_shift (k : ℕ) :
    (evalAt R S k).comp (shift R S).toLinearMap = evalAt R S (k + 1) := by
  ext f
  simp

/-- Tensoring the constant-sequence inclusion with any `R`-module `M` on the right is injective,
since `evalAt R S 0` provides an `R`-linear retraction. -/
theorem rTensor_const_injective (M : Type*) [AddCommMonoid M] [Module R M] :
    Function.Injective ((const R S).toLinearMap.rTensor M) := by
  refine Function.LeftInverse.injective (g := (evalAt R S 0).rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, evalAt_comp_const, LinearMap.rTensor_id,
    LinearMap.id_apply]

/-- For `j : Fin N`, the `R`-linear embedding of `S` into `periodicSequences R S` supported on
the residue class `k % N = j`. -/
def periodicIndicator (N : ℕ) (j : Fin N) : S →ₗ[R] periodicSequences R S :=
  (ofFin R S N j.pos).toLinearMap.comp (LinearMap.single R (fun _ : Fin N ↦ S) j)

@[simp]
theorem periodicIndicator_apply_val (N : ℕ) (j : Fin N) (s : S) (k : ℕ) :
    (periodicIndicator R S N j s).val k = if k % N = j.val then s else 0 := by
  simp [periodicIndicator, Pi.single_apply, Fin.ext_iff]

/-- Summing the residue-class embeddings modulo `N > 0` recovers the constant-sequence map. -/
theorem sum_periodicIndicator (N : ℕ) (hN : 0 < N) :
    ∑ j : Fin N, periodicIndicator R S N j = (const R S).toLinearMap := by
  refine LinearMap.ext fun s ↦ ?_
  calc (∑ j : Fin N, periodicIndicator R S N j) s
      = ofFin R S N hN (∑ j : Fin N, Pi.single j s) := by
        simp [periodicIndicator, map_sum]
    _ = ofFin R S N hN (Function.const (Fin N) s) :=
        congrArg (ofFin R S N hN) (Finset.univ_sum_single (Function.const (Fin N) s))
    _ = const R S s := ofFin_const N hN s

/-- For `N > 0`, the `R`-linear projection onto `N`-periodic sequences resolving `f` into its
first `N` coordinates via `periodicIndicator`; for `N = 0`, this is the zero map. -/
def periodProj (N : ℕ) : periodicSequences R S →ₗ[R] periodicSequences R S :=
  ∑ j : Fin N, (periodicIndicator R S N j).comp (evalAt R S j.val)

@[simp]
theorem periodProj_apply_val (N : ℕ) (hN : 0 < N) (f : periodicSequences R S) (k : ℕ) :
    (periodProj R S N f).val k = f.val (k % N) := by
  have h : periodProj R S N f = ofFin R S N hN (fun j ↦ f.val j.val) := by
    calc periodProj R S N f
        = ofFin R S N hN (∑ j : Fin N, Pi.single j (f.val j.val)) := by
          simp [periodProj, periodicIndicator, map_sum]
      _ = ofFin R S N hN (fun j ↦ f.val j.val) := by
          rw [Finset.univ_sum_single (fun j : Fin N ↦ f.val j.val)]
  rw [h, ofFin_apply_val]

/-- For `N > 0`, the period-`N` projection fixes every `N`-periodic sequence. -/
theorem periodProj_eq_self {N : ℕ} (hN : 0 < N) {f : periodicSequences R S}
    (hf : Function.Periodic f.val N) : periodProj R S N f = f := by
  ext k
  rw [periodProj_apply_val R S N hN, hf.map_mod_nat]

/-- The sequence `periodProj R S N f` is `N`-periodic for every `N : ℕ`. -/
theorem periodProj_periodic (N : ℕ) (f : periodicSequences R S) :
    Function.Periodic (periodProj R S N f).val N := fun k ↦ by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp [periodProj_apply_val R S N hN, Nat.add_mod_right]

/-- For `N > 0`, `periodProj R S N` fixes `f` if and only if `f` is `N`-periodic. -/
theorem periodProj_eq_self_iff {N : ℕ} (hN : 0 < N) {f : periodicSequences R S} :
    periodProj R S N f = f ↔ Function.Periodic f.val N :=
  ⟨fun h ↦ h ▸ periodProj_periodic R S N f, periodProj_eq_self R S hN⟩

/-- `periodProj R S N` is idempotent for every `N : ℕ`. -/
@[simp]
theorem periodProj_periodProj (N : ℕ) (f : periodicSequences R S) :
    periodProj R S N (periodProj R S N f) = periodProj R S N f := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [periodProj]
  · exact periodProj_eq_self R S hN (periodProj_periodic R S N f)

/-- `periodProj R S N` is idempotent as an `R`-linear endomorphism. -/
@[simp]
theorem periodProj_comp_periodProj (N : ℕ) :
    (periodProj R S N).comp (periodProj R S N) = periodProj R S N :=
  LinearMap.ext (periodProj_periodProj R S N)

/-- Every tensor `z : periodicSequences R S ⊗[R] M` is fixed by `periodProj N' ⊗ M` for all
positive multiples `N'` of some period `N > 0`. -/
theorem exists_rTensor_periodProj_eq_self (M : Type*) [AddCommMonoid M] [Module R M]
    (z : TensorProduct R (periodicSequences R S) M) :
    ∃ N > 0, ∀ (N' : ℕ), 0 < N' → N ∣ N' → (periodProj R S N').rTensor M z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    obtain ⟨N, hN, hf⟩ := mem_periodicSequences_iff.mp f.property
    refine ⟨N, hN, fun N' hN' ⟨d, hd⟩ ↦ ?_⟩
    have hf' : Function.Periodic f.val N' := (hd.trans (mul_comm N d)) ▸ hf.nat_mul d
    simp [LinearMap.rTensor_tmul, periodProj_eq_self R S hN' hf']
  | add y z hy hz =>
    obtain ⟨N₁, hN₁, hy⟩ := hy
    obtain ⟨N₂, hN₂, hz⟩ := hz
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun N' hN' hdiv ↦ ?_⟩
    rw [map_add, hy N' hN' (dvd_of_mul_right_dvd hdiv), hz N' hN' (dvd_of_mul_left_dvd hdiv)]

/-- Any tensor fixed by `σ ⊗ M` has the same image under `evalAt k ⊗ M` for every `k : ℕ`. -/
theorem rTensor_evalAt_eq_of_rTensor_shift_eq_self (M : Type*) [AddCommMonoid M] [Module R M]
    {x : TensorProduct R (periodicSequences R S) M}
    (hx : (shift R S).toLinearMap.rTensor M x = x) (k : ℕ) :
    (evalAt R S k).rTensor M x = (evalAt R S 0).rTensor M x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← evalAt_comp_shift, LinearMap.rTensor_comp, LinearMap.comp_apply, hx, ih]

/-- The fixed points of `σ ⊗ M` on `periodicSequences R S ⊗[R] M` are precisely the range of
`const ⊗ M`, for every `R`-module `M`. -/
theorem rTensor_shift_eq_self_iff (M : Type*) [AddCommMonoid M] [Module R M]
    (x : TensorProduct R (periodicSequences R S) M) :
    (shift R S).toLinearMap.rTensor M x = x ↔
      x ∈ LinearMap.range ((const R S).toLinearMap.rTensor M) := by
  constructor
  · intro hx
    obtain ⟨N, hN, hfix⟩ := exists_rTensor_periodProj_eq_self R S M x
    refine ⟨(evalAt R S 0).rTensor M x, ?_⟩
    calc
      ((const R S).toLinearMap.rTensor M) ((evalAt R S 0).rTensor M x)
          = (∑ j : Fin N, (periodicIndicator R S N j).rTensor M)
              ((evalAt R S 0).rTensor M x) := by
            rw [← sum_periodicIndicator R S N hN, LinearMap.rTensor_sum]
      _ = ∑ j : Fin N, ((periodicIndicator R S N j).comp (evalAt R S j.val)).rTensor M x := by
            simp [LinearMap.rTensor_comp, rTensor_evalAt_eq_of_rTensor_shift_eq_self R S M hx]
      _ = (periodProj R S N).rTensor M x := by
            rw [periodProj, LinearMap.rTensor_sum, LinearMap.sum_apply]
      _ = x := hfix N hN dvd_rfl
  · rintro ⟨y, rfl⟩
    have hsc : (shift R S).toLinearMap.comp (const R S).toLinearMap = (const R S).toLinearMap := by
      rw [← AlgHom.comp_toLinearMap, shift_comp_const]
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hsc]

/-- For an `R`-algebra `S` with torsion underlying additive monoid, the partial-sum operator
`f ↦ (k ↦ ∑ i ∈ range k, f i)` preserves periodicity and defines an `R`-linear endomorphism of
`periodicSequences R S`. -/
def partialSums (hS : IsAddTorsion S) : periodicSequences R S →ₗ[R] periodicSequences R S where
  toFun f := ⟨fun k ↦ ∑ i ∈ range k, f.val i,
    mem_periodicSequences_iff.mpr <| mem_periodicSequencesAddSubmonoid_iff.mp <|
      periodicSequencesAddSubmonoid.partialSum_mem hS <|
        mem_periodicSequencesAddSubmonoid_iff.mpr <| mem_periodicSequences_iff.mp f.property⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
    simp only [Subalgebra.coe_add, Pi.add_apply, sum_add_distrib]
  map_smul' r _ := Subtype.ext <| funext fun _ ↦ by
    simp only [RingHom.id_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_sum]

@[simp]
theorem partialSums_apply_val (hS : IsAddTorsion S) (f : periodicSequences R S) (k : ℕ) :
    (partialSums R S hS f).val k = ∑ i ∈ range k, f.val i := by rfl

end Semiring

section Torsion

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]

/-- Constant sequences lie in the kernel of `σ - 1`, i.e. `(σ - 1) ∘ const = 0`. -/
@[simp]
theorem shift_sub_id_comp_const :
    ((shift R S).toLinearMap - LinearMap.id).comp (const R S).toLinearMap = 0 := by
  ext c k
  simp

/-- The partial-sum operator is a right inverse of `σ - 1`, i.e. `(σ - 1) ∘ partialSums = id`. -/
@[simp]
theorem shift_sub_id_comp_partialSums (hS : IsAddTorsion S) :
    ((shift R S).toLinearMap - LinearMap.id).comp (partialSums R S hS) = LinearMap.id := by
  ext f k
  simp [sum_range_succ]

/-- The `R`-linear splitting identity `const ∘ evalAt 0 + partialSums ∘ (σ - 1) = id`. -/
theorem const_comp_evalAt_zero_add_partialSums_comp_shift_sub_id (hS : IsAddTorsion S) :
    (const R S).toLinearMap.comp (evalAt R S 0) +
      (partialSums R S hS).comp ((shift R S).toLinearMap - LinearMap.id) = LinearMap.id := by
  ext f k
  simp [← sum_sub_distrib, sum_range_sub]

end Torsion

section Tensor

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
variable (M : Type*) [AddCommMonoid M] [Module R M]

/-- When `IsAddTorsion S`, `(σ - 1) ⊗ M` is surjective on `periodicSequences R S ⊗[R] M` for every
`R`-module `M`, with section `partialSums ⊗ M`. -/
theorem rTensor_shift_sub_id_surjective (hS : IsAddTorsion S) :
    Function.Surjective (((shift R S).toLinearMap - LinearMap.id).rTensor M) := by
  refine Function.RightInverse.surjective (g := (partialSums R S hS).rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, shift_sub_id_comp_partialSums,
    LinearMap.rTensor_id, LinearMap.id_apply]

/-- The sequence `S ⊗[R] M → periodicSequences R S ⊗[R] M → periodicSequences R S ⊗[R] M` induced
by `const` and `σ - 1` is exact for every `R`-module `M`. -/
theorem rTensor_exact_const_shift_sub_id :
    Function.Exact ((const R S).toLinearMap.rTensor M)
      (((shift R S).toLinearMap - LinearMap.id).rTensor M) := fun x ↦ by
  rw [LinearMap.rTensor_def, TensorProduct.map_sub_left_apply, ← LinearMap.rTensor_def,
    ← LinearMap.rTensor_def, LinearMap.rTensor_id, LinearMap.id_apply, sub_eq_zero]
  exact (rTensor_shift_eq_self_iff R S M x).trans LinearMap.mem_range

/-- When `IsAddTorsion S`, the maps `const ⊗ M` and `σ ⊗ M` are Koszul-exact for every `R`-module
`M`: `const ⊗ M` is injective, every fixed point of `σ ⊗ M` is in its range, and `(σ - 1) ⊗ M` is
surjective. -/
theorem koszulExact_rTensor_const_shift (hS : IsAddTorsion S) :
    Function.KoszulExact ((const R S).toLinearMap.rTensor M)
      ((shift R S).toLinearMap.rTensor M) := by
  have hsub : (fun z ↦ (shift R S).toLinearMap.rTensor M z - z) =
      ((shift R S).toLinearMap - LinearMap.id).rTensor M := by
    funext z
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_id]
    -- `rfl` unfolds `(f - id) z` to `f z - z`: `LinearMap.sub_apply` does not match here, as the
    -- subtraction of maps into `periodicSequences R S ⊗ M` (with `M` only an `AddCommMonoid`) comes
    -- from the `AddCommGroup` instance of the tensor product, not the one in its statement.
    rfl
  exact ⟨rTensor_const_injective R S M,
    fun hz ↦ LinearMap.mem_range.1 ((rTensor_shift_eq_self_iff R S M _).1 hz),
    hsub ▸ rTensor_shift_sub_id_surjective R S M hS⟩

end Tensor

section TensorGroup

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- When `IsAddTorsion S`, the maps `M ⊗ const` and `M ⊗ σ` are Koszul-exact for every `R`-module
`M`: the form of `koszulExact_rTensor_const_shift` with `M` on the left, as in coefficient functors
`c ↦ M ⊗ Φ(c)`. -/
theorem koszulExact_lTensor_const_shift (hS : IsAddTorsion S) :
    Function.KoszulExact ((const R S).toLinearMap.lTensor M)
      ((shift R S).toLinearMap.lTensor M) := by
  have hsub : (fun z ↦ (shift R S).toLinearMap.lTensor M z - z) =
      ((shift R S).toLinearMap - LinearMap.id).lTensor M := by
    funext z
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply]
  have h_exact := (LinearMap.rTensor_exact_iff_lTensor_exact ..).1
    (rTensor_exact_const_shift_sub_id R S M)
  exact ⟨(LinearMap.lTensor_inj_iff_rTensor_inj ..).2 (rTensor_const_injective R S M),
    fun hz ↦ (h_exact _).1 (hsub ▸ sub_eq_zero.2 hz),
    hsub ▸ (LinearMap.lTensor_surj_iff_rTensor_surj ..).2
      (rTensor_shift_sub_id_surjective R S M hS)⟩

end TensorGroup

end TauCeti.periodicSequences

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.PicardGroup

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.PID
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Invertible
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The trace of an endomorphism whose square is a multiple of itself

An endomorphism `f` of a finite free module over a principal ideal domain satisfying
`f * f = a • f` acts on its range as multiplication by `a`, and that range is again finite free, so
the trace of `f` is `a` times the rank of its range. Over a field with `a ≠ 0` this says that
`a⁻¹ • f` is a projection with the same range as `f`; when `a = 0`, the map `f` squares to zero,
hence is nilpotent and traceless. Over an arbitrary domain the range of `f` need not be free, but
the formula for the trace of `f` survives, because both sides can be computed over the field of
fractions.

This is the standard device for pinning down the scalar in an *essential idempotence* identity
`c * c = a • c` in a finite-dimensional algebra: compute the trace of multiplication by `c` in
two ways, once from the identity and once from a basis. Mathlib has the idempotent case
(`LinearMap.IsProj.trace`, together with `IsIdempotentElem.isProj_range`); this file removes the
normalisation, which is exactly what makes the identity usable when the scalar is the unknown.

Over a commutative local ring the idempotent case survives without the field hypothesis: the range
and the kernel of an idempotent endomorphism of a finite free module are direct summands, hence
free, so its trace is the rank of its range. This is what computes a trace modulo a power of a
maximal ideal.

On a rank-two module over a commutative ring with trivial Picard group (in particular over any
field, local ring, semilocal ring, principal ideal domain, or unique factorization domain), an
idempotent of trace one has invertible range and kernel, hence free of rank one, so it is the
projection `diag(1, 0)` in a basis adapted to the two.

## Main statements

* `TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range`: over a principal ideal domain, if
  `c * c = a • c` and `f` preserves the range of `c`, then `trace (c * f) = a * trace (f|range c)`.
  Taking `c` to be the action of a quasi-idempotent of a group algebra computes the character of
  its image.
* `TauCeti.LinearMap.trace_sub_mul_eq_mul_trace_restrict_ker`: the kernel counterpart,
  `tr ((a - c) f) = a tr (f | ker c)`, valid also when `a = 0`.
* `TauCeti.LinearMap.trace_eq_mul_finrank_range`: over a domain, if `f * f = a • f`, then
  `trace f = a * finrank (range f)`. Over a principal ideal domain this is the case `f = 1` of the
  first statement, and the general case follows over the field of fractions.
* `LinearMap.trace_eq_finrank_range_of_isIdempotentElem`: over a local ring, the trace of
  an idempotent endomorphism of a finite free module is the rank of its range.
* `LinearMap.isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq`: over a commutative
  ring with trivial Picard group, an endomorphism of a rank-two module is an idempotent of trace
  one if and only if it is the projection `diag(1, 0)` in some basis.
* `Matrix.IsIdempotentElem.trace_eq_rank`: over a local ring, the trace of an idempotent matrix
  is its rank.
* `Matrix.IsIdempotentElem.trace_eq_zero_iff`: over a domain of characteristic zero, an
  idempotent matrix has trace zero if and only if it is zero.
* `TauCeti.LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one`: for an involution `σ` of a finite
  free module, `2 rank ker (1 + σ) = rank M - tr σ` in `R`, applying the above to `f = 1 + σ`,
  whose square is `2 f`.
* `TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one`: the companion
  `2 rank ker (1 - σ) = rank M + tr σ` in `R`, for the involution `-σ`.
* `TauCeti.LinearMap.rank_ker_one_sub_add_rank_ker_one_add_of_sq_eq_one`: if `2 ≠ 0` in `R`, then
  `rank ker (1 - σ) + rank ker (1 + σ) = rank M` as cardinals, for every module `M`, and
  `TauCeti.LinearMap.finrank_ker_one_sub_add_finrank_ker_one_add_of_sq_eq_one` is the same identity
  of natural numbers when `M` has finite rank.
* `TauCeti.LinearMap.trace_eq_finrank_ker_one_sub_sub_finrank_ker_one_add_of_sq_eq_one`: if
  `2 ≠ 0` in `R` and `M` is finite free, then `tr σ = rank ker (1 - σ) - rank ker (1 + σ)` in `R`.
* `TauCeti.LinearMap.three_mul_finrank_ker_one_add_add_sq_of_pow_three_eq_one`: for `υ ^ 3 = 1`,
  `3 rank ker (1 + υ + υ²) = 2 rank M - tr υ - tr υ²`, applying it to `f = 1 + υ + υ²`, whose square
  is `3 f`.

The three formulas of the form `n rank ker f = …` hold in any domain `R` and need no hypothesis on
the characteristic: when `2`, respectively `3`, vanishes in `R`, the essentially idempotent `f` is
nilpotent and both sides are zero. They are identities between ranks cast into `R`, so in positive
characteristic they determine those ranks only modulo the characteristic. Splitting the rank of `M`
between the two eigenspaces of an involution, and hence its trace formula, needs `2 ≠ 0`.
-/

public section

namespace TauCeti

open Module

section PrincipalIdealDomain

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

/-- **The trace of a map preserving the range of an essentially idempotent endomorphism.** If the
square of `c` is `a • c` and `f` preserves the range of `c` (for instance because `f` commutes with
`c`, by `Function.Semiconj.mapsTo_range`), then the trace of `c * f` is `a` times the trace of `f`
on the range of `c`. The module `M` is finite free over a principal ideal domain, so the range of
`c` is finite free as well.

Over a field with `a ≠ 0` this says that `a⁻¹ • c` is a projection onto `range c`; for `a = 0` both
sides vanish, because `f * c` then squares to zero. -/
theorem LinearMap.trace_mul_eq_mul_trace_restrict_range {c f : Module.End R M} {a : R}
    (hc : c * c = a • c) (hf : ∀ x ∈ _root_.LinearMap.range c, f x ∈ _root_.LinearMap.range c) :
    _root_.LinearMap.trace R M (c * f) =
      a * _root_.LinearMap.trace R (_root_.LinearMap.range c) (f.restrict hf) := by
  -- `f * c` takes values in the range of `c`, on which it acts as `a • f`
  have hmem (x : M) : (f * c) x ∈ _root_.LinearMap.range c := hf _ ⟨x, rfl⟩
  have hres : (f * c).restrict (fun x _ ↦ hmem x) = a • f.restrict hf := by
    ext ⟨_, y, rfl⟩
    simpa [mul_apply_eq_comp] using congrArg f (LinearMap.congr_fun hc y)
  rw [_root_.LinearMap.trace_mul_comm, ← _root_.LinearMap.trace_restrict_eq_of_forall_mem _ _ hmem,
    hres, map_smul, smul_eq_mul]

/-- **The trace on the kernel of an essentially idempotent endomorphism.** If `c² = a c`
and `f` preserves the kernel of `c` (for instance because `f` commutes with `c`), then
`tr ((a - c) f) = a tr (f | ker c)`. -/
theorem LinearMap.trace_sub_mul_eq_mul_trace_restrict_ker {c f : Module.End R M} {a : R}
    (hc : c * c = a • c) (hf : ∀ x ∈ _root_.LinearMap.ker c, f x ∈ _root_.LinearMap.ker c) :
    _root_.LinearMap.trace R M ((a • 1 - c) * f) =
      a * _root_.LinearMap.trace R (_root_.LinearMap.ker c) (f.restrict hf) := by
  have hmem : ∀ x, ((a • 1 - c) * f) x ∈ _root_.LinearMap.ker c := by
    intro x
    have hcx := congrArg (fun L : Module.End R M ↦ L (f x)) hc
    simpa [mul_apply_eq_comp] using sub_eq_zero.mpr hcx.symm
  have hres : ((a • 1 - c) * f).restrict (fun x _ ↦ hmem x) = a • f.restrict hf := by
    ext x
    simp [mul_apply_eq_comp, _root_.LinearMap.mem_ker.mp (hf x x.property)]
  have h := _root_.LinearMap.trace_restrict_eq_of_forall_mem _ ((a • 1 - c) * f) hmem
  rw [hres, map_smul, smul_eq_mul] at h
  exact h.symm

/-- The principal ideal domain case of `TauCeti.LinearMap.trace_eq_mul_finrank_range`: there the
range of `f` is free, so the trace of `f` can be computed on it. The general case applies this to
the base change of `f` to the field of fractions. -/
private theorem LinearMap.trace_eq_mul_finrank_range_of_isPrincipalIdealRing {f : M →ₗ[R] M}
    {a : R} (hf : f * f = a • f) :
    _root_.LinearMap.trace R M f = a * (finrank R (_root_.LinearMap.range f) : R) := by
  have : Module.Free R (_root_.LinearMap.range f) :=
    .of_basis (Submodule.basisOfPid (Module.Free.chooseBasis R M) _).2
  have h := trace_mul_eq_mul_trace_restrict_range hf (f := 1) fun _ hx ↦ hx
  -- the identity of `M` restricts to the identity of `range f`
  have hone : (1 : Module.End R M).restrict (p := _root_.LinearMap.range f) (fun _ hx ↦ hx) = 1 :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [LinearMap.coe_restrict_apply, one_apply_eq_self, one_apply_eq_self]
  rwa [mul_one, hone, _root_.LinearMap.trace_one] at h

end PrincipalIdealDomain

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **The trace of an essentially idempotent endomorphism.** If the square of `f` is `a • f`,
then the trace of `f` is `a` times the rank of the range of `f`. The module `M` is finite free over
a domain; the range of `f` need not be free, but it becomes so over the field of fractions, and its
rank does not change there.

Over a field with `a ≠ 0` this says that `a⁻¹ • f` is a projection onto `range f`; for `a = 0`
both sides vanish, because `f` then squares to zero. -/
theorem LinearMap.trace_eq_mul_finrank_range {f : M →ₗ[R] M} {a : R} (hf : f * f = a • f) :
    _root_.LinearMap.trace R M f = a * (finrank R (_root_.LinearMap.range f) : R) := by
  -- it suffices to prove the identity in a field of fractions `K` of `R`; an abstract one, because
  -- instance search does not identify the two ring structures of `FractionRing R`
  suffices h : ∀ (K : Type _) [Field K] [Algebra R K] [IsFractionRing R K],
      algebraMap R K (_root_.LinearMap.trace R M f) =
        algebraMap R K (a * (finrank R (_root_.LinearMap.range f) : R)) from
    IsFractionRing.injective R (FractionRing R) (h (FractionRing R))
  intro K _ _ _
  have := IsLocalization.flat K (nonZeroDivisors R)
  -- the base change `g` of `f` to `K` has `g * g = a • g`
  have hg : f.baseChange K * f.baseChange K = algebraMap R K a • f.baseChange K := by
    rw [← _root_.LinearMap.baseChange_mul, hf, _root_.LinearMap.baseChange_smul, algebraMap_smul]
  -- the range of `g` is the base change of the range of `f`, which has the same rank
  have hrank : finrank K (_root_.LinearMap.range (f.baseChange K)) =
      finrank R (_root_.LinearMap.range f) := by
    rw [_root_.LinearMap.range_baseChange,
      ← (Submodule.toBaseChange.toLinearEquiv K _).finrank_eq]
    exact (TensorProduct.isBaseChange R (_root_.LinearMap.range f) K).finrank_eq
  rw [← _root_.LinearMap.trace_baseChange, trace_eq_mul_finrank_range_of_isPrincipalIdealRing hg,
    hrank, map_mul, map_natCast]

/-- **The trace of an involution and the rank of its `-1`-eigenspace**: if `σ ^ 2 = 1`, then
`2 rank ker (1 + σ) = rank M - tr σ` in `R`, an identity between ranks cast into `R`. -/
theorem LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one {σ : End R M} (hσ : σ ^ 2 = 1) :
    2 * (finrank R (_root_.LinearMap.ker (1 + σ)) : R) =
      finrank R M - _root_.LinearMap.trace R M σ := by
  -- `f = 1 + σ` has `f * f = 2 • f`, so its trace is twice its rank
  have hsq : (1 + σ) * (1 + σ) = (2 : R) • (1 + σ) := by
    rw [Algebra.smul_def, map_ofNat]
    linear_combination (norm := noncomm_ring) hσ
  have htr := trace_eq_mul_finrank_range hsq
  rw [map_add, _root_.LinearMap.trace_one] at htr
  -- rank–nullity for `f`, cast into `R`
  have hnull := congrArg (Nat.cast : ℕ → R) (1 + σ).finrank_range_add_finrank_ker
  push_cast at hnull
  linear_combination 2 * hnull + htr

/-- **The trace of an involution and the rank of its `1`-eigenspace**: if `σ ^ 2 = 1`, then
`2 rank ker (1 - σ) = rank M + tr σ` in `R`, an identity between ranks cast into `R`. This is
`TauCeti.LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one` for the involution `-σ`. -/
theorem LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one {σ : End R M} (hσ : σ ^ 2 = 1) :
    2 * (finrank R (_root_.LinearMap.ker (1 - σ)) : R) =
      finrank R M + _root_.LinearMap.trace R M σ := by
  have h := two_mul_finrank_ker_one_add_of_sq_eq_one (σ := -σ) (by rw [neg_sq, hσ])
  rwa [← sub_eq_add_neg, map_neg, sub_neg_eq_add] at h

omit [Module.Free R M] [Module.Finite R M] in
/-- **The eigenspaces of an involution have complementary ranks**: if `σ ^ 2 = 1` and `2 ≠ 0` in the
domain `R`, then `rank ker (1 - σ) + rank ker (1 + σ) = rank M` as cardinals, for every module `M`.

The map `1 + σ` takes `M` into `ker (1 - σ)` and acts there as multiplication by `2`, whose kernel
is torsion, so `ker (1 - σ)` and the range of `1 + σ` have the same rank; rank–nullity for `1 + σ`
concludes. The hypothesis `2 ≠ 0` is needed: in characteristic `2`, for `σ = 1` on `M = R`, both
kernels are all of `R`. -/
theorem LinearMap.rank_ker_one_sub_add_rank_ker_one_add_of_sq_eq_one {σ : End R M}
    (hσ : σ ^ 2 = 1) (h2 : (2 : R) ≠ 0) :
    Module.rank R (_root_.LinearMap.ker (1 - σ)) + Module.rank R (_root_.LinearMap.ker (1 + σ)) =
      Module.rank R M := by
  have hσσ (x : M) : σ (σ x) = x := by rw [← mul_apply_eq_comp, ← sq, hσ, one_apply_eq_self]
  have hle : _root_.LinearMap.range (1 + σ) ≤ _root_.LinearMap.ker (1 - σ) := by
    rintro _ ⟨x, rfl⟩
    simp only [_root_.LinearMap.mem_ker, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply,
      one_apply_eq_self, map_add, hσσ]
    abel
  -- on `ker (1 - σ)` the map `1 + σ` is multiplication by `2`, so its kernel there has rank zero
  set f := (1 + σ).domRestrict (_root_.LinearMap.ker (1 - σ))
  have hker : Module.rank R (_root_.LinearMap.ker f) = 0 := by
    refine rank_eq_zero_iff.2 fun ⟨⟨x, hx⟩, hfx⟩ ↦ ⟨2, h2, ?_⟩
    have hx' : σ x = x := (sub_eq_zero.1 (_root_.LinearMap.mem_ker.1 hx)).symm
    have hfx' : x + σ x = 0 := _root_.LinearMap.mem_ker.1 hfx
    refine Subtype.ext (Subtype.ext ?_)
    change (2 : R) • x = 0
    rw [two_smul]
    nth_rw 2 [← hx']
    exact hfx'
  have hrank : Module.rank R (_root_.LinearMap.ker (1 - σ)) =
      Module.rank R (_root_.LinearMap.range (1 + σ)) := by
    refine le_antisymm ?_ (Submodule.rank_mono hle)
    rw [← f.rank_range_add_rank_ker, hker, add_zero]
    exact Submodule.rank_mono (_root_.LinearMap.range_domRestrict_le_range _ _)
  rw [hrank, (1 + σ).rank_range_add_rank_ker]

omit [Module.Free R M] [Module.Finite R M] in
/-- **The eigenspaces of an involution have complementary dimensions**: if `σ ^ 2 = 1`, `2 ≠ 0` in
the domain `R` and `M` has finite rank, then `rank ker (1 - σ) + rank ker (1 + σ) = rank M`. The
module `M` need be neither free nor finitely generated; without finite rank the statement fails,
since `finrank` is `0` in infinite rank. -/
theorem LinearMap.finrank_ker_one_sub_add_finrank_ker_one_add_of_sq_eq_one {σ : End R M}
    (hσ : σ ^ 2 = 1) (h2 : (2 : R) ≠ 0) (hM : Module.rank R M < Cardinal.aleph0) :
    finrank R (_root_.LinearMap.ker (1 - σ)) + finrank R (_root_.LinearMap.ker (1 + σ)) =
      finrank R M := by
  have h := congrArg Cardinal.toNat (rank_ker_one_sub_add_rank_ker_one_add_of_sq_eq_one hσ h2)
  rwa [Cardinal.toNat_add ((Submodule.rank_le _).trans_lt hM)
    ((Submodule.rank_le _).trans_lt hM)] at h

/-- **The trace of an involution is the difference of its eigenspace dimensions**: if `σ ^ 2 = 1`
and `2 ≠ 0` in the domain `R`, then `tr σ = rank ker (1 - σ) - rank ker (1 + σ)` in `R`, for the
finite free module `M`. In characteristic `2` this fails for `σ = 1` on `R`, whose trace is `1`. -/
theorem LinearMap.trace_eq_finrank_ker_one_sub_sub_finrank_ker_one_add_of_sq_eq_one
    {σ : End R M} (hσ : σ ^ 2 = 1) (h2 : (2 : R) ≠ 0) :
    _root_.LinearMap.trace R M σ =
      finrank R (_root_.LinearMap.ker (1 - σ)) - finrank R (_root_.LinearMap.ker (1 + σ)) := by
  have hsum := congrArg (Nat.cast : ℕ → R)
    (finrank_ker_one_sub_add_finrank_ker_one_add_of_sq_eq_one hσ h2 (rank_lt_aleph0 R M))
  push_cast at hsum
  linear_combination two_mul_finrank_ker_one_add_of_sq_eq_one hσ - hsum

/-- **The traces of an order-three map determine the kernel of `1 + υ + υ²`**: if `υ ^ 3 = 1`,
then `3 rank ker (1 + υ + υ²) = 2 rank M - tr υ - tr υ²` in `R`. -/
theorem LinearMap.three_mul_finrank_ker_one_add_add_sq_of_pow_three_eq_one {υ : End R M}
    (hυ : υ ^ 3 = 1) :
    3 * (finrank R (_root_.LinearMap.ker (1 + υ + υ ^ 2)) : R) =
      2 * finrank R M - _root_.LinearMap.trace R M υ - _root_.LinearMap.trace R M (υ ^ 2) := by
  -- `f = 1 + υ + υ²` has `f * f = 3 • f`, so its trace is three times its rank
  have hsq : (1 + υ + υ ^ 2) * (1 + υ + υ ^ 2) = (3 : R) • (1 + υ + υ ^ 2) := by
    rw [Algebra.smul_def, map_ofNat]
    linear_combination (norm := noncomm_ring) 2 * hυ + υ * hυ
  have htr := trace_eq_mul_finrank_range hsq
  rw [map_add, map_add, _root_.LinearMap.trace_one] at htr
  -- rank–nullity for `f`, cast into `R`
  have hnull := congrArg (Nat.cast : ℕ → R) (1 + υ + υ ^ 2).finrank_range_add_finrank_ker
  push_cast at hnull
  linear_combination 3 * hnull + htr

end TauCeti

namespace LinearMap

open Module

section LocalRing

variable {A N : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup N] [Module A N]
  [Module.Free A N] [Module.Finite A N]

/-- **The trace of an idempotent over a local ring** is the rank of its range. The range and the
kernel of an idempotent endomorphism of a finite free module are direct summands, hence finite
projective, hence free over the local ring `A`, so Mathlib's `LinearMap.IsProj.trace` applies. -/
theorem trace_eq_finrank_range_of_isIdempotentElem {f : Module.End A N}
    (hf : IsIdempotentElem f) :
    LinearMap.trace A N f = (finrank A (LinearMap.range f) : A) := by
  have hcompl := (LinearMap.IsIdempotentElem.isProj_range f hf).isCompl
  have ⟨_, _⟩ := (LinearMap.range f).finite_free_of_isCompl hcompl
  have ⟨_, _⟩ := (LinearMap.ker f).finite_free_of_isCompl hcompl.symm
  exact (LinearMap.IsIdempotentElem.isProj_range f hf).trace

end LocalRing

open scoped TensorProduct in
/-- On a finite free rank-two module over a nontrivial commutative ring, the range of an idempotent
of trace one is an invertible module: after localizing at any maximal ideal the rank of the range
is at most `2` and casts to `1`, so it is free of rank one. -/
private theorem invertible_range_of_isIdempotentElem_of_trace_eq_one {R M : Type*} [CommRing R]
    [Nontrivial R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (hM : finrank R M = 2) {P : Module.End R M} (hP : IsIdempotentElem P)
    (htr : LinearMap.trace R M P = 1) :
    Module.Invertible R (LinearMap.range P) := by
  refine Module.Invertible.of_isLocalized_maximal
    (fun m _ ↦ Localization.AtPrime m)
    (fun m _ ↦ Localization.AtPrime m ⊗[R] LinearMap.range P)
    (fun m _ ↦ TensorProduct.mk R (Localization.AtPrime m) (LinearMap.range P) 1) fun m _ ↦ ?_
  let Rₘ := Localization.AtPrime m
  let Pₘ : Module.End Rₘ (Rₘ ⊗[R] M) := P.baseChange Rₘ
  have : Module.Flat R Rₘ := IsLocalization.flat Rₘ m.primeCompl
  have hPₘ : IsIdempotentElem Pₘ := by
    rw [IsIdempotentElem, ← LinearMap.baseChange_mul, hP.eq]
  have htrₘ : (finrank Rₘ (LinearMap.range Pₘ) : Rₘ) = 1 := by
    rw [← trace_eq_finrank_range_of_isIdempotentElem hPₘ, LinearMap.trace_baseChange, htr,
      map_one]
  have hcompl := (LinearMap.IsIdempotentElem.isProj_range Pₘ hPₘ).isCompl
  have ⟨_, _⟩ := (LinearMap.range Pₘ).finite_free_of_isCompl hcompl
  have ⟨_, _⟩ := (LinearMap.ker Pₘ).finite_free_of_isCompl hcompl.symm
  have hsum : finrank Rₘ (LinearMap.range Pₘ) + finrank Rₘ (LinearMap.ker Pₘ) = 2 := by
    rw [← Module.finrank_prod,
      ((LinearMap.range Pₘ).prodEquivOfIsCompl (LinearMap.ker Pₘ) hcompl).finrank_eq,
      Module.finrank_baseChange, hM]
  have hr : finrank Rₘ (LinearMap.range Pₘ) = 1 := by
    match h : finrank Rₘ (LinearMap.range Pₘ) with
    | 0 => simp [h] at htrₘ
    | 1 => rfl
    | 2 =>
      have h2 : (2 : Rₘ) = 1 := by simpa [h] using htrₘ
      exact absurd (show (1 : Rₘ) = 0 by linear_combination h2) one_ne_zero
    | n + 3 => omega
  have e : Rₘ ⊗[R] LinearMap.range P ≃ₗ[Rₘ] Rₘ :=
    (Submodule.toBaseChange.toLinearEquiv Rₘ (LinearMap.range P)).trans <|
      (LinearEquiv.ofEq _ _ (LinearMap.range_baseChange (A := Rₘ) P).symm).trans <|
        LinearEquiv.ofFinrankEq (LinearMap.range Pₘ) Rₘ
          (hr.trans (Module.finrank_self Rₘ).symm)
  exact (inferInstance : Module.Invertible Rₘ Rₘ).congr e.symm

/-- **An idempotent of trace one on a plane** is the projection `diag(1, 0)` in some basis, over
any commutative ring with trivial Picard group (in particular any field, local ring, semilocal
ring, principal ideal domain, or unique factorization domain): its range and kernel are invertible
modules, hence free of rank one, and a generator of each gives the basis. Conversely, the
projection `diag(1, 0)` is an idempotent of trace one. -/
theorem isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq {R M : Type*} [CommRing R]
    [Subsingleton (CommRing.Pic R)] [AddCommGroup M] [Module R M]
    (hM : finrank R M = 2) {P : Module.End R M} :
    IsIdempotentElem P ∧ LinearMap.trace R M P = 1 ↔
      ∃ b : Basis (Fin 2) R M, LinearMap.toMatrix b b P = !![1, 0; 0, 0] := by
  refine ⟨fun ⟨hP, htr⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨?_, ?_⟩⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
      simp [finrank_subsingleton] at hM
    obtain ⟨s, ⟨b₀⟩⟩ : ∃ s : Finset M, Nonempty (Basis s R M) := by
      by_contra H
      rw [TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis H, LinearMap.zero_apply] at htr
      exact zero_ne_one htr
    have : Module.Free R M := .of_basis b₀
    have : Module.Finite R M := .of_basis b₀
    have htr' : LinearMap.trace R M (1 - P) = 1 := by
      rw [map_sub, LinearMap.trace_one, hM, htr]
      push_cast
      ring
    have : Module.Invertible R (LinearMap.range P) :=
      invertible_range_of_isIdempotentElem_of_trace_eq_one hM hP htr
    have : Module.Invertible R (LinearMap.ker P) :=
      LinearMap.IsIdempotentElem.ker_eq_range_one_sub hP ▸
        invertible_range_of_isIdempotentElem_of_trace_eq_one hM hP.one_sub htr'
    obtain ⟨e₁⟩ := Module.Invertible.free_iff_linearEquiv.mp
      (inferInstance : Module.Free R (LinearMap.range P))
    obtain ⟨e₂⟩ := Module.Invertible.free_iff_linearEquiv.mp
      (inferInstance : Module.Free R (LinearMap.ker P))
    have hproj := LinearMap.IsIdempotentElem.isProj_range P hP
    let e : M ≃ₗ[R] (Fin 2 → R) :=
      ((LinearMap.range P).prodEquivOfIsCompl (LinearMap.ker P) hproj.isCompl).symm.trans
        ((e₁.prodCongr e₂).trans (LinearEquiv.finTwoArrow R R).symm)
    let b : Basis (Fin 2) R M := Basis.ofEquivFun e
    have hb₀ : P (b 0) = b 0 := by
      have : b 0 = (e₁.symm 1 : M) := by simp [b, e]
      rw [this]
      exact hproj.map_id _ (e₁.symm 1).property
    have hb₁ : P (b 1) = 0 := by
      have : b 1 = (e₂.symm 1 : M) := by simp [b, e]
      rw [this]
      exact LinearMap.mem_ker.mp (e₂.symm 1).property
    refine ⟨b, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, hb₀, hb₁]
  · rw [IsIdempotentElem, ← (LinearMap.toMatrix b b).injective.eq_iff, LinearMap.toMatrix_mul,
      hb, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [LinearMap.trace_eq_matrix_trace R b, hb, Matrix.trace_fin_two]
    simp

end LinearMap

namespace Matrix

/-- Over a commutative local ring, the trace of an idempotent matrix is its rank. This is the
matrix form of `LinearMap.trace_eq_finrank_range_of_isIdempotentElem`. -/
theorem IsIdempotentElem.trace_eq_rank {ι A : Type*} [Fintype ι] [CommRing A] [IsLocalRing A]
    {e : Matrix ι ι A} (he : IsIdempotentElem e) : e.trace = (e.rank : A) := by
  classical
  have h : IsIdempotentElem (mulVecLin e) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, he.eq]
  rw [← trace_mulVecLin_eq, ← finrank_range_mulVecLin]
  exact LinearMap.trace_eq_finrank_range_of_isIdempotentElem h

/-- Over a domain of characteristic zero, an idempotent matrix has trace zero if and only if it
is zero: its trace is the rank of its range, by `TauCeti.LinearMap.trace_eq_mul_finrank_range`.
Compare `LinearMap.IsIdempotentElem.trace_eq_zero_iff`, which asks for the range and the kernel to
be free. -/
theorem IsIdempotentElem.trace_eq_zero_iff {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [CharZero R] {A : Matrix ι ι R} (hA : IsIdempotentElem A) : A.trace = 0 ↔ A = 0 := by
  classical
  refine ⟨fun htr ↦ mulVecLin_injective ?_, fun h ↦ h ▸ trace_zero ι R⟩
  have h := TauCeti.LinearMap.trace_eq_mul_finrank_range (f := mulVecLin A) (a := 1) <| by
    rw [one_smul, Module.End.mul_eq_comp, ← mulVecLin_mul, hA.eq]
  rw [trace_mulVecLin_eq, htr, one_mul, eq_comm, Nat.cast_eq_zero, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at h
  rw [h, mulVecLin_zero]

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing

import Mathlib.FieldTheory.Finite.Basic

/-!
# The coefficient `ℤ_ℓ` on test rings

Let `ℓ` be a prime. For a topological space `X`, the ring `LC(X, 𝔽_ℓ)` of locally constant
functions `X → 𝔽_ℓ` satisfies `f ^ ℓ = f`, so its ring of `ℓ`-typical Witt vectors
`W(LC(X, 𝔽_ℓ))` has no `ℓ`-torsion, and a Witt vector is a multiple of `ℓ ^ k` exactly when its
first `k` coordinates vanish. The Witt vectors are a `ℤ_ℓ`-module through
`ℤ_ℓ = W(𝔽_ℓ) → W(LC(X, 𝔽_ℓ))`, the map induced by the constant functions.

The *coefficient `ℤ_ℓ` on test rings* (`TauCeti.TestRingCat.ellAdicCoeff ℓ`) sends a test ring `A`
to `W(LC_{𝔽_ℓ}(A))`, where `LC_{𝔽_ℓ}(A)` is the ring of locally constant functions
`Spec A → 𝔽_ℓ`. Its cohomology `Extⁿ(N, ℤ_ℓ)` is a `ℤ_ℓ`-module, and `ℓ`-adic cohomology on test
rings is `ℚ_ℓ` tensored with it.

## Main definitions

* `TauCeti.TestRingCat.instAlgebraPadicIntWittLC`: the `ℤ_ℓ`-algebra `W(LC(X, 𝔽_ℓ))`.
* `TauCeti.TestRingCat.ellAdicCoeff ℓ`: the coefficient `ℤ_ℓ` on test rings.
* `TauCeti.TestRingCat.ellAdicTruncate ℓ k`: the reduction `ℤ_ℓ → LC_{W_k(𝔽_ℓ)}`, truncating
  Witt vectors to length `k` pointwise on the spectrum.
* `TauCeti.TestRingCat.ellAdicCoeffZero ℓ`: the reduction `ℤ_ℓ → LC_{𝔽_ℓ}`, the zeroth Witt
  coordinate.

## Main results

* `TauCeti.TestRingCat.modShortExact_ellAdicTruncate`: for every `k`, the sequence
  `0 → ℤ_ℓ → ℤ_ℓ → LC_{W_k(𝔽_ℓ)} → 0` of coefficients, whose first map is multiplication by
  `ℓ ^ k`, is short exact.
* `TauCeti.TestRingCat.modShortExact_ellAdicCoeffZero`: the case `k = 1`, with last term
  `LC_{𝔽_ℓ}`.

## Provenance

Adapted from `grh-lean`, https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (declarations `New.Variety.ellAdicCoeff`,
`New.Variety.exists_ellAdicCoeff_modShortExact_pow` and the first half of
`New.Variety.exists_ellAdicCoeff_modShortExact`); Apache 2.0, Copyright 2026 Anthropic, PBC.
The reductions are stated here as explicit maps rather than as existence statements.
-/

public section

open CategoryTheory WittVector

universe u v

namespace TauCeti.TestRingCat

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝕎" => WittVector ℓ

section Witt

variable {X : Type v} [TopologicalSpace X]

/-- On a nonempty space `X`, the ring `LC(X, 𝔽_ℓ)` is a perfect ring of characteristic `ℓ`: the
constant functions embed `𝔽_ℓ`, and `f ^ ℓ = f` pointwise. -/
theorem charP_and_perfectRing [Nonempty X] :
    CharP (LocallyConstant X (ZMod ℓ)) ℓ ∧ PerfectRing (LocallyConstant X (ZMod ℓ)) ℓ := by
  refine ⟨charP_of_injective_ringHom (f := LocallyConstant.constRingHom) (fun a b hab ↦ by
    simpa using DFunLike.congr_fun hab (Classical.arbitrary X)) ℓ, ⟨?_⟩⟩
  have hid : (fun f : LocallyConstant X (ZMod ℓ) ↦ f ^ ℓ) = id :=
    funext fun f ↦ LocallyConstant.ext fun a ↦ by simp [ZMod.pow_card]
  rw [hid]
  exact Function.bijective_id

/-- The Witt vectors of `LC(X, 𝔽_ℓ)` have no `ℓ ^ k`-torsion. -/
theorem eq_zero_of_pow_mul_eq_zero {k : ℕ} {x : 𝕎 (LocallyConstant X (ZMod ℓ))}
    (h : (ℓ : 𝕎 (LocallyConstant X (ZMod ℓ))) ^ k * x = 0) : x = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact WittVector.ext fun _ ↦ LocallyConstant.ext fun a ↦ isEmptyElim a
  obtain ⟨_, _⟩ := charP_and_perfectRing (X := X) ℓ
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    have hx : (ℓ : 𝕎 (LocallyConstant X (ZMod ℓ))) * x = 0 :=
      ih (by rwa [pow_succ, mul_assoc] at h)
    exact eq_zero_of_p_mul_eq_zero x (by rw [mul_comm]; exact hx)

/-- A Witt vector of `LC(X, 𝔽_ℓ)` is a multiple of `ℓ ^ k` exactly when its first `k`
coordinates vanish. -/
theorem exists_pow_mul_eq_iff (k : ℕ) (x : 𝕎 (LocallyConstant X (ZMod ℓ))) :
    (∃ z, (ℓ : 𝕎 (LocallyConstant X (ZMod ℓ))) ^ k * z = x) ↔ ∀ i < k, x.coeff i = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hsub : ∀ y z : 𝕎 (LocallyConstant X (ZMod ℓ)), y = z := fun y z ↦
      WittVector.ext fun n ↦ LocallyConstant.ext fun a ↦ isEmptyElim a
    exact ⟨fun _ i _ ↦ LocallyConstant.ext fun a ↦ isEmptyElim a, fun _ ↦ ⟨0, hsub _ _⟩⟩
  obtain ⟨_, _⟩ := charP_and_perfectRing (X := X) ℓ
  rw [← mem_span_p_pow_iff_le_coeff_eq_zero, Ideal.mem_span_singleton']
  simp only [mul_comm]

/-- The `ℤ_ℓ`-algebra structure of `W(LC(X, 𝔽_ℓ))`: the structure map is
`ℤ_ℓ = W(𝔽_ℓ) → W(LC(X, 𝔽_ℓ))`, induced by the constant functions. -/
noncomputable instance instAlgebraPadicIntWittLC (X : Type v) [TopologicalSpace X] :
    Algebra ℤ_[ℓ] (𝕎 (LocallyConstant X (ZMod ℓ))) :=
  ((WittVector.map LocallyConstant.constRingHom).comp (fromPadicInt ℓ)).toAlgebra

/-- The structure map `ℤ_ℓ → W(LC(X, 𝔽_ℓ))` is induced by the constant functions. -/
theorem algebraMap_wittLC (r : ℤ_[ℓ]) :
    algebraMap ℤ_[ℓ] (𝕎 (LocallyConstant X (ZMod ℓ))) r =
      WittVector.map LocallyConstant.constRingHom (fromPadicInt ℓ r) :=
  rfl

/-- Multiplication by `ℓ ^ k` on the `ℤ_ℓ`-module `W(LC(X, 𝔽_ℓ))` is multiplication by the Witt
vector `ℓ ^ k`. -/
theorem pow_smul_wittLC (k : ℕ) (x : 𝕎 (LocallyConstant X (ZMod ℓ))) :
    (ℓ : ℤ_[ℓ]) ^ k • x = (ℓ : 𝕎 (LocallyConstant X (ZMod ℓ))) ^ k * x := by
  rw [Algebra.smul_def, map_pow, map_natCast]

/-- Multiplication by `ℓ ^ k` on the `ℤ_ℓ`-module `W(LC(X, 𝔽_ℓ))` is injective. -/
theorem isSMulRegular_wittLC (k : ℕ) :
    IsSMulRegular (𝕎 (LocallyConstant X (ZMod ℓ))) ((ℓ : ℤ_[ℓ]) ^ k) := fun x y hxy ↦ by
  dsimp only at hxy
  rw [pow_smul_wittLC, pow_smul_wittLC, ← sub_eq_zero, ← mul_sub] at hxy
  exact sub_eq_zero.1 (eq_zero_of_pow_mul_eq_zero ℓ hxy)

/-- The zeroth Witt coordinate `W(LC(X, 𝔽_ℓ)) → LC(X, 𝔽_ℓ)` is a reduction modulo `ℓ`: it is
onto, and its kernel is the multiples of `ℓ`. -/
theorem isSMulReductionMod_coeff_zero :
    IsSMulReductionMod (ℓ : ℤ_[ℓ]) fun x : 𝕎 (LocallyConstant X (ZMod ℓ)) ↦ x.coeff 0 := by
  refine (isSMulReductionMod_iff _ _).2
    ⟨fun y ↦ ⟨WittVector.mk ℓ fun i ↦ if i = 0 then y else 0, by simp⟩, fun x ↦ ?_⟩
  have hsmul (y : 𝕎 (LocallyConstant X (ZMod ℓ))) : (ℓ : ℤ_[ℓ]) • y = ℓ * y := by
    simpa using pow_smul_wittLC ℓ 1 y
  have h := exists_pow_mul_eq_iff ℓ 1 x
  simp only [pow_one, Nat.lt_one_iff, forall_eq] at h
  simp only [Set.mem_range, hsmul]
  exact h.symm

/-- Pulling back along a continuous map `f : X → Y` is a map of `ℤ_ℓ`-algebras
`W(LC(Y, 𝔽_ℓ)) → W(LC(X, 𝔽_ℓ))`. -/
@[expose] noncomputable def wittLCMap {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    𝕎 (LocallyConstant Y (ZMod ℓ)) →ₐ[ℤ_[ℓ]] 𝕎 (LocallyConstant X (ZMod ℓ)) where
  toRingHom := WittVector.map (LocallyConstant.comapRingHom f)
  -- pulling back a constant function gives the same constant function
  commutes' _ := WittVector.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl

/-- The pull-back `wittLCMap ℓ f` pulls back the coordinates along `f`. -/
@[simp]
theorem coeff_wittLCMap {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : 𝕎 (LocallyConstant Y (ZMod ℓ))) (n : ℕ) :
    (wittLCMap ℓ f x).coeff n = (x.coeff n).comap f :=
  rfl

end Witt

/-- **The coefficient `ℤ_ℓ` on test rings**: a test ring `A` goes to the `ℤ_ℓ`-module
`W(LC_{𝔽_ℓ}(A))` of Witt vectors of locally constant functions `Spec A → 𝔽_ℓ`, a map of test rings
acting by pulling back along the induced map of spectra. -/
@[expose] noncomputable def ellAdicCoeff : TestRingCat.{u} ⥤ ModuleCat.{u} ℤ_[ℓ] where
  obj A := ModuleCat.of ℤ_[ℓ] (𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ)))
  map f := ModuleCat.ofHom
    (wittLCMap ℓ ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩).toLinearMap
  map_id A := by
    ext x : 2
    exact WittVector.ext fun n ↦ LocallyConstant.ext fun a ↦ rfl
  map_comp f g := by
    ext x : 2
    exact WittVector.ext fun n ↦ LocallyConstant.ext fun a ↦ rfl

/-- Truncation to length `k` of a Witt vector of `LC(X, 𝔽_ℓ)`, pointwise on `X`, as a locally
constant function with values in `W_k(𝔽_ℓ)`. -/
@[expose] noncomputable def truncateLC (X : Type v) [TopologicalSpace X] (k : ℕ) :
    𝕎 (LocallyConstant X (ZMod ℓ)) →+ LocallyConstant X (TruncatedWittVector ℓ k (ZMod ℓ)) where
  toFun x :=
    { toFun a := truncate k (WittVector.map (FunLike.evalRingHom (LocallyConstant X (ZMod ℓ)) a) x)
      isLocallyConstant := by
        -- the function has the locally constant coordinates `x.coeff i` for `i < k`
        convert ((LocallyConstant.unflip fun i : Fin k ↦ x.coeff i).map
          (TruncatedWittVector.mk ℓ)).isLocallyConstant using 1
        funext a
        exact TruncatedWittVector.ext fun i ↦ by simp [LocallyConstant.unflip] }
  map_zero' := by ext a : 1; simp
  map_add' x y := by ext a : 1; simp

/-- The coordinates of `truncateLC ℓ X k x` at a point `a` are the values at `a` of the first `k`
coordinates of `x`. -/
@[simp]
theorem coeff_truncateLC {X : Type v} [TopologicalSpace X] {k : ℕ}
    (x : 𝕎 (LocallyConstant X (ZMod ℓ))) (a : X) (i : Fin k) :
    (truncateLC ℓ X k x a).coeff i = x.coeff i a := by
  simp [truncateLC]

/-- `truncateLC ℓ X k` is a reduction modulo `ℓ ^ k`: it is onto, and its kernel is the
multiples of `ℓ ^ k`. -/
theorem isSMulReductionMod_truncateLC (X : Type v) [TopologicalSpace X] (k : ℕ) :
    IsSMulReductionMod ((ℓ : ℤ_[ℓ]) ^ k) (truncateLC ℓ X k) := by
  refine (isSMulReductionMod_iff _ _).2 ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · -- lift the coordinates of `y` and pad with zeros
    refine ⟨WittVector.mk ℓ fun i ↦ if h : i < k then y.map (·.coeff ⟨i, h⟩) else 0,
      LocallyConstant.ext fun a ↦ TruncatedWittVector.ext fun i ↦ ?_⟩
    simp [i.isLt]
  · simp only [pow_smul_wittLC, Set.mem_range]
    rw [exists_pow_mul_eq_iff]
    refine ⟨fun h i hi ↦ LocallyConstant.ext fun a ↦ ?_, fun h ↦ ?_⟩
    · simpa using congr(($h a).coeff ⟨i, hi⟩)
    · exact LocallyConstant.ext fun a ↦ TruncatedWittVector.ext fun i ↦ by simp [h i i.isLt]

/-- The reduction `ℤ_ℓ → LC_{W_k(𝔽_ℓ)}` of coefficients on test rings: truncation of Witt vectors
to length `k`, pointwise on the spectrum. -/
@[expose] noncomputable def ellAdicTruncate (k : ℕ) :
    Functor.moduleCoeff (ellAdicCoeff.{u} ℓ) ⟶
      locallyConstant.{0, u} (TruncatedWittVector ℓ k (ZMod ℓ)) where
  app A := AddCommGrpCat.ofHom (truncateLC ℓ (PrimeSpectrum A.obj) k)
  naturality A B f := by
    ext x : 2
    exact LocallyConstant.ext fun a ↦ TruncatedWittVector.ext fun i ↦ rfl

/-- The component of `ellAdicTruncate ℓ k` at a test ring `A` is `truncateLC`. -/
theorem ellAdicTruncate_app_apply (k : ℕ) (A : TestRingCat.{u})
    (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :
    (ellAdicTruncate ℓ k).app A x = truncateLC ℓ (PrimeSpectrum A.obj) k x :=
  rfl

/-- **Reduction modulo `ℓ ^ k`.** The sequence `0 → ℤ_ℓ → ℤ_ℓ → LC_{W_k(𝔽_ℓ)} → 0` of
coefficients on test rings, whose first map is multiplication by `ℓ ^ k` and whose second map is
`ellAdicTruncate ℓ k`, is short exact. -/
theorem modShortExact_ellAdicTruncate (k : ℕ) :
    ModShortExact ((ℓ : ℤ_[ℓ]) ^ k) (ellAdicTruncate.{u} ℓ k) :=
  modShortExact_of_isSMulRegular_of_isSMulReductionMod (fun _ ↦ isSMulRegular_wittLC ℓ k)
    fun A ↦ isSMulReductionMod_truncateLC ℓ (PrimeSpectrum A.obj) k

/-- The reduction `ℤ_ℓ → LC_{𝔽_ℓ}` of coefficients on test rings: the zeroth Witt coordinate. -/
@[expose] noncomputable def ellAdicCoeffZero :
    Functor.moduleCoeff (ellAdicCoeff.{u} ℓ) ⟶ locallyConstant.{0, u} (ZMod ℓ) where
  app A := AddCommGrpCat.ofHom (WittVector.constantCoeff (p := ℓ)
    (R := LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))).toAddMonoidHom
  naturality A B f := by
    ext x : 2
    -- the zeroth coordinate of a pulled-back Witt vector is the pulled-back zeroth coordinate
    rfl

/-- The component of `ellAdicCoeffZero ℓ` at a test ring `A` is the zeroth Witt coordinate. -/
theorem ellAdicCoeffZero_app_apply (A : TestRingCat.{u})
    (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :
    (ellAdicCoeffZero ℓ).app A x = x.coeff 0 :=
  rfl

/-- **Reduction modulo `ℓ`.** The sequence `0 → ℤ_ℓ → ℤ_ℓ → LC_{𝔽_ℓ} → 0` of coefficients on test
rings, whose first map is multiplication by `ℓ` and whose second map is the zeroth Witt
coordinate, is short exact. -/
theorem modShortExact_ellAdicCoeffZero : ModShortExact (ℓ : ℤ_[ℓ]) (ellAdicCoeffZero.{u} ℓ) :=
  modShortExact_of_isSMulRegular_of_isSMulReductionMod
    (fun A ↦ by
      have h := isSMulRegular_wittLC (X := PrimeSpectrum A.obj) ℓ 1
      rw [pow_one] at h
      exact h)
    fun _ ↦ isSMulReductionMod_coeff_zero ℓ

end TauCeti.TestRingCat

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Examples: Brauer characters of `𝔽₂[C₃]`, which `𝔽₂` does not split

Over `𝔽₂`, the cyclic group `C₃ = ⟨r⟩` has the two-dimensional representation `𝔽₄` with `r`
acting by multiplication by a root `α` of `X² + X + 1`; in the basis `1, α` this is the matrix
`TauCeti.Examples.BrauerCharacterNonSplit.mulAlpha`. It is irreducible over `𝔽₂`
(`isIrreducible_mulAlphaRep`): no nonzero vector spans a line stable under `r`.

`𝔽₂` contains no primitive cube root of unity, so the Brauer character of this module is read on
its scalar extension to a field `K` that has one, for instance `𝔽₄`. There `r` and `r²` have
characteristic polynomial `X² + X + 1`, whose roots are the two primitive cube roots of unity of
`K`, so for every `τ : rootsOfUnity 3 K ≃* rootsOfUnity 3 L` into a domain `L` the Brauer
character takes the values `2, −1, −1` at `1, r, r²` (`brauerCharacter_baseChange_mulAlphaRep`).
The trivial module has Brauer character `1, 1, 1`.

These two functions are linearly independent when `3 ≠ 0` in `L`, for instance for `L = ℂ`, but
they span a plane in the three-dimensional space of functions on `C₃`
(`linearIndependent_brauerCharacters`, `finrank_span_brauerCharacters_lt`): without a splitting
field these Brauer characters are independent but do not form a basis. That the trivial module
and `𝔽₄` are all the simple `𝔽₂[C₃]`-modules is not formalized in this file.
-/

public section

open Module Polynomial

namespace TauCeti.Examples.BrauerCharacterNonSplit

open _root_.Representation

/-- The cyclic group `C₃` of order `3`. -/
abbrev C₃ : Type := Multiplicative (ZMod 3)

/-- The generator `r` of `C₃`. -/
abbrev r : C₃ := Multiplicative.ofAdd 1

/-- Multiplication by `α` on `𝔽₄ = 𝔽₂[α]`, `α² = α + 1`, in the basis `1, α`. -/
def mulAlpha : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

/-- `mulAlpha` has order dividing `3`, so its powers indexed by `C₃` multiply as `C₃` does. -/
private theorem mulAlpha_pow_mul (a b : C₃) :
    mulAlpha ^ (Multiplicative.toAdd (a * b)).val =
      mulAlpha ^ (Multiplicative.toAdd a).val * mulAlpha ^ (Multiplicative.toAdd b).val := by
  revert a b
  unfold mulAlpha
  decide

/-- The representation of `C₃` on `𝔽₂²` in which `r` acts by `mulAlpha`: the module `𝔽₄` with `r`
acting by multiplication by `α`. -/
noncomputable def mulAlphaRep : Representation (ZMod 2) C₃ (Fin 2 → ZMod 2) where
  toFun g := Matrix.mulVecLin (mulAlpha ^ (Multiplicative.toAdd g).val)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by
    rw [mulAlpha_pow_mul, Matrix.mulVecLin_mul, Module.End.mul_eq_comp]

/-- The element `g` acts by the `g`-th power of `mulAlpha`. -/
theorem mulAlphaRep_apply (g : C₃) :
    mulAlphaRep g = Matrix.mulVecLin (mulAlpha ^ (Multiplicative.toAdd g).val) :=
  (rfl)

/-- Every nonzero vector of `𝔽₂²` and its image under `r` span `𝔽₂²`. -/
private theorem exists_eq_add_mulVec (v : Fin 2 → ZMod 2) (hv : v ≠ 0) (w : Fin 2 → ZMod 2) :
    ∃ a b : ZMod 2, a • v + b • mulAlpha.mulVec v = w := by
  revert v w
  unfold mulAlpha
  decide

/-- **The module `𝔽₄` is a simple `𝔽₂[C₃]`-module**: a nonzero invariant subspace contains a
nonzero `v` and `r v`, which span `𝔽₂²`. -/
theorem isIrreducible_mulAlphaRep :
    Representation.IsIrreducible (k := ZMod 2) (G := C₃) (V := Fin 2 → ZMod 2) mulAlphaRep := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun W ↦ ?_ }
  · have h' := congrArg Subrepresentation.toSubmodule h
    rw [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top] at h'
    exact bot_ne_top h'
  · by_cases hW : W.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (hW.trans Subrepresentation.toSubmodule_bot.symm))
    · right
      obtain ⟨v, hvW, hv⟩ := W.toSubmodule.ne_bot_iff.1 hW
      have hrv : mulAlpha.mulVec v ∈ W.toSubmodule := by
        have := W.apply_mem_toSubmodule r hvW
        rwa [mulAlphaRep_apply, Matrix.mulVecLin_apply, toAdd_ofAdd, ZMod.val_one, pow_one] at this
      refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun w _ ↦ ?_)
      obtain ⟨a, b, rfl⟩ := exists_eq_add_mulVec v hv w
      exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem a hvW) (W.toSubmodule.smul_mem b hrv)

/-- The characteristic polynomial of a nonidentity element of `C₃` on `𝔽₂²` is `X² + X + 1`. -/
theorem charpoly_mulAlphaRep {g : C₃} (hg : g ≠ 1) :
    (mulAlphaRep g).charpoly = X ^ 2 + X + 1 := by
  have htr : (mulAlpha ^ (Multiplicative.toAdd g).val).trace = 1 := by
    revert g; unfold mulAlpha; decide
  have hdet : (mulAlpha ^ (Multiplicative.toAdd g).val).det = 1 := by
    revert g; unfold mulAlpha; decide
  rw [mulAlphaRep_apply, Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two, htr, hdet, map_one,
    one_mul, CharTwo.sub_eq_add]

/-- Every element of `C₃` cubes to `1`. -/
private theorem orderOf_dvd_three (g : C₃) : orderOf g ∣ 3 :=
  orderOf_dvd_of_pow_eq_one (by revert g; decide)

/-- Every element of `C₃` is `2`-regular. -/
private theorem coprime_two_orderOf (g : C₃) : Nat.Coprime 2 (orderOf g) :=
  (Nat.coprime_primes Nat.prime_two Nat.prime_three |>.2 (by decide)).coprime_dvd_right
    (orderOf_dvd_three g)

variable {K L : Type*} [Field K] [Algebra (ZMod 2) K] [HasEnoughRootsOfUnity K 3]
  [CommRing L] [IsDomain L] (τ : rootsOfUnity 3 K ≃* rootsOfUnity 3 L)

/-- **The Brauer character of `𝔽₄` read on its scalar extension** to a field `K` with a primitive
cube root of unity is `2` at `1` and `-1` at `r` and `r²`: the roots of `X² + X + 1` in `K` are the
cube roots of unity other than `1`, and their lifts to `L` sum to `0 - 1`. -/
theorem brauerCharacter_baseChange_mulAlphaRep (g : C₃) :
    (mulAlphaRep.baseChange K).brauerCharacter 2 τ g = if g = 1 then 2 else -1 := by
  split_ifs with hg
  · subst hg
    rw [brauerCharacter_one, finrank_baseChange, finrank_fin_fun, Nat.cast_ofNat]
  rw [brauerCharacter_of_coprime 2 τ _ (coprime_two_orderOf g), baseChange_apply,
    LinearMap.charpoly_baseChange, charpoly_mulAlphaRep hg]
  have hpoly : (X ^ 2 + X + 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) K) =
      ∑ k ∈ Finset.range 3, X ^ k := by
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have h := TauCeti.sum_map_rootsOfUnityLift_nthRoots_one τ (d := 3) dvd_rfl
  rw [nthRoots_one_eq_cons_roots_sum_range_X_pow three_ne_zero, ← hpoly] at h
  simpa [TauCeti.rootsOfUnityLift_one, eq_neg_iff_add_eq_zero, add_comm] using h

omit [Algebra (ZMod 2) K] [HasEnoughRootsOfUnity K 3] [IsDomain L] in
/-- The trivial module has Brauer character `1` everywhere. -/
theorem brauerCharacter_trivial (g : C₃) :
    (ofLinearCharacter (1 : C₃ →* Kˣ)).brauerCharacter 2 τ g = 1 := by
  rw [brauerCharacter_ofLinearCharacter 2 τ _ (coprime_two_orderOf g), MonoidHom.one_apply,
    Units.val_one, TauCeti.rootsOfUnityLift_one]

/-- The values `(1, 1, 1)` and `(2, −1, −1)` on `1, r, r²` of the Brauer characters of the trivial
module and of `𝔽₄` (see `brauerCharacters_zero`, `brauerCharacters_one`). -/
def brauerCharacters : Fin 2 → C₃ → L :=
  ![fun _ ↦ 1, fun g ↦ if g = 1 then 2 else -1]

omit [Algebra (ZMod 2) K] [HasEnoughRootsOfUnity K 3] [IsDomain L] in
/-- The first of `brauerCharacters` is the Brauer character of the trivial module. -/
theorem brauerCharacters_zero :
    brauerCharacters 0 = (ofLinearCharacter (1 : C₃ →* Kˣ)).brauerCharacter 2 τ := by
  ext g
  rw [brauerCharacters, Matrix.cons_val_zero, brauerCharacter_trivial]

/-- The second of `brauerCharacters` is the Brauer character of `𝔽₄`, read on its scalar
extension to `K`. -/
theorem brauerCharacters_one :
    brauerCharacters 1 = (mulAlphaRep.baseChange K).brauerCharacter 2 τ := by
  ext g
  rw [brauerCharacters, Matrix.cons_val_one, Matrix.cons_val_zero,
    brauerCharacter_baseChange_mulAlphaRep]

/-- **The Brauer characters of the trivial module and of `𝔽₄` are linearly independent** when
`3 ≠ 0` in `L`. -/
theorem linearIndependent_brauerCharacters {L : Type*} [CommRing L] [NoZeroDivisors L]
    (h3 : (3 : L) ≠ 0) :
    LinearIndependent L (brauerCharacters (L := L)) := by
  rw [brauerCharacters, LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s + t * 2 = 0 := by
    have := congrFun hst 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa using this
  have hr : s - t = 0 := by
    have := congrFun hst r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [show r ≠ 1 by decide, ite_false, mul_one, mul_neg] at this
    linear_combination this
  have ht : 3 * t = 0 := by linear_combination h1 - hr
  have ht0 : t = 0 := (mul_eq_zero.1 ht).resolve_left h3
  exact ⟨by linear_combination hr + ht0, ht0⟩

/-- **They do not span**: the two Brauer characters span a subspace of dimension less than `3`,
the dimension of the functions on `C₃`, so they are not a basis. -/
theorem finrank_span_brauerCharacters_lt {L : Type*} [CommRing L] [Nontrivial L] :
    finrank L (Submodule.span L (Set.range (brauerCharacters (L := L)))) < finrank L (C₃ → L) := by
  calc finrank L (Submodule.span L (Set.range (brauerCharacters (L := L))))
      ≤ Fintype.card (Fin 2) := finrank_range_le_card _
    _ < finrank L (C₃ → L) := by simp

end TauCeti.Examples.BrauerCharacterNonSplit

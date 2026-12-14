/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData

/-!
# The gluing of a double lift at the places above `N`

Let `E` be a CM field, `P` a finite set of finite places of `E` and `N` a positive integer. For
`y : P → ZMod N` the finite adele `y / N` (`TauCeti.residueOverN`) is `y_w / N` at each place `w`
of `P` and `0` at the other places, with `y_w` read as an integer in `[0, N)`. Its conjugate
vanishes at every place whose conjugate is not in `P`.

For a double lift `X → X′ → X″` between spaces with bases `a`, `b`, `c`, the data spaces of
`Hom(X, X′)` and `Hom(X′, X″)` have bases `b × a` and `c × b`. Fix a basis vector `i₀` of `X` and
`k₀` of `X″`. For `y : b → P → ZMod N`, the matrix `P_y` has column `i₀` equal to `−y / N` and its
other columns zero (`TauCeti.WeilData.poleColumn`), and `R_y` has row `k₀` equal to `−ȳ / N` and
its other rows zero (`TauCeti.WeilData.poleRow`). The **gluing** of the double lift is the
operator `v ⊗ v′ ↦ Σ_y ϱ_f(P_y) v ⊗ ϱ_f(R_y) v′` on the tensor product of the two data spaces
(`TauCeti.WeilData.doubleLiftGluing`), the sum running over all `y`. In the application `i₀` and
`k₀` are the last basis vectors and `P` holds one place of each conjugate pair above `N`.

## Main results

* `TauCeti.residueOverN_apply_of_mem`: at a place `w` of `P`, `y / N` is `y_w / N`.
* `TauCeti.indicatorOne_mul_residueOverN`: `y / N` is supported on `P`, and
  `TauCeti.residueOverN_apply_of_notMem`, `TauCeti.star_residueOverN_apply_of_notMem`: `y / N`
  vanishes outside `P` and its conjugate outside the conjugates of `P`.
* `TauCeti.WeilData.poleColumn_apply_of_notMem`, `TauCeti.WeilData.poleRow_apply_of_notMem`:
  the entries of `P_y` and `R_y` vanish at the same places.
* `TauCeti.WeilData.doubleLiftGluing_tmul`: the gluing of a pure tensor.

## Provenance

Adapted from `New.residueOverN` in `src/New/UpperBound/Objects/LiftLawsModuloN.lean` and from
`New.Seesaw.poleColumn`, `New.Seesaw.poleRow` and `New.Seesaw.doubleLiftGluing` in
`src/New/UpperBound/Objects/Columns.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
There the spaces are `n ⊕ Unit` with the last vector `Unit`, and the operators act on the finite
parts; here `i₀` and `k₀` are arbitrary and the operator acts on the whole data spaces.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

/-- The finite adele `y / N` for `y : P → ZMod N`: at each place `w` of `P` it is `y_w / N`, with
`y_w` read as an integer in `[0, N)`, and at the other places it is `0`. -/
noncomputable def residueOverN (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (y : P → ZMod N) :
    𝔸ᶠ[E] :=
  ∑ w : P, indicatorOne {(w : HeightOneSpectrum (𝓞 E))} *
    algebraMap E 𝔸ᶠ[E] (((y w).val : E) / N)

variable {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ}

/-- `y / N` is the sum over the places `w` of `P` of `y_w / N` times the indicator of `w`. -/
theorem residueOverN_def (y : P → ZMod N) : residueOverN P N y =
    ∑ w : P, indicatorOne {(w : HeightOneSpectrum (𝓞 E))} *
      algebraMap E 𝔸ᶠ[E] (((y w).val : E) / N) :=
  (rfl)

/-- `0 / N = 0`. -/
@[simp]
theorem residueOverN_zero : residueOverN P N 0 = 0 := by
  simp [residueOverN_def]

/-- `y / N` is supported on `P`: the indicator of `P` fixes it. -/
theorem indicatorOne_mul_residueOverN (y : P → ZMod N) :
    indicatorOne (P : Set (HeightOneSpectrum (𝓞 E))) * residueOverN P N y = residueOverN P N y := by
  simp only [residueOverN_def, Finset.mul_sum, ← mul_assoc, indicatorOne_mul_indicatorOne]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 w.property)]

/-- `y / N` vanishes at every place outside `P`. -/
@[simp]
theorem residueOverN_apply_of_notMem (y : P → ZMod N) {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ P) :
    residueOverN P N y v = 0 := by
  rw [← indicatorOne_mul_residueOverN, FiniteAdeleRing.mul_apply,
    indicatorOne_apply_of_notMem (by simpa), zero_mul]

/-- At a place `w` of `P`, `y / N` is `y_w / N`. -/
@[simp]
theorem residueOverN_apply_of_mem (y : P → ZMod N) (w : P) :
    residueOverN P N y w =
      algebraMap E ((w : HeightOneSpectrum (𝓞 E)).adicCompletion E) (((y w).val : E) / N) := by
  have h : indicatorOne {(w : HeightOneSpectrum (𝓞 E))} * residueOverN P N y =
      indicatorOne {(w : HeightOneSpectrum (𝓞 E))} * algebraMap E 𝔸ᶠ[E] (((y w).val : E) / N) := by
    rw [residueOverN_def, Finset.mul_sum, Finset.sum_eq_single w]
    · rw [← mul_assoc, indicatorOne_mul_indicatorOne, Set.inter_self]
    · intro w' _ hw'
      rw [← mul_assoc, indicatorOne_mul_indicatorOne, Set.singleton_inter_eq_empty.2
        fun h ↦ hw' (Subtype.ext (Set.mem_singleton_iff.1 h).symm), indicatorOne_empty, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ w)).elim
  have hw := congrArg (· (w : HeightOneSpectrum (𝓞 E))) h
  simp only [FiniteAdeleRing.mul_apply, indicatorOne_apply_of_mem (Set.mem_singleton _),
    one_mul] at hw
  exact hw

variable [IsCMField E]

/-- The conjugate of `y / N` vanishes at every place whose conjugate is not in `P`. -/
@[simp]
theorem star_residueOverN_apply_of_notMem (y : P → ZMod N) {v : HeightOneSpectrum (𝓞 E)}
    (hv : HeightOneSpectrum.conjPlace v ∉ P) : star (residueOverN P N y) v = 0 := by
  rw [← indicatorOne_mul_residueOverN, star_mul, star_indicatorOne, FiniteAdeleRing.mul_apply,
    indicatorOne_apply_of_notMem (by simpa), mul_zero]

/-- At the conjugate of a place `w` of `P`, the conjugate of `y / N` is `y_w / N`. -/
@[simp]
theorem star_residueOverN_apply_conjPlace (y : P → ZMod N) (w : P) :
    star (residueOverN P N y) (w : HeightOneSpectrum (𝓞 E)).conjPlace =
      algebraMap E ((w : HeightOneSpectrum (𝓞 E)).conjPlace.adicCompletion E)
        (((y w).val : E) / N) := by
  rw [star_apply_conjPlace, residueOverN_apply_of_mem,
    HeightOneSpectrum.adicCompletionCongr_algebraMap]
  simp

namespace WeilData

variable {a b c : Type*}

variable (P N) in
/-- The matrix `P_y` of shape `b × a`: its column `i₀` is `−y / N`, its other columns are `0`. -/
noncomputable def poleColumn [DecidableEq a] (i₀ : a) (y : b → P → ZMod N) : b × a → 𝔸ᶠ[E] :=
  fun p ↦ if p.2 = i₀ then -residueOverN P N (y p.1) else 0

variable (P N) in
/-- The matrix `R_y` of shape `c × b`: its row `k₀` is `−ȳ / N`, its other rows are `0`. -/
noncomputable def poleRow [DecidableEq c] (k₀ : c) (y : b → P → ZMod N) : c × b → 𝔸ᶠ[E] :=
  fun p ↦ if p.1 = k₀ then -star (residueOverN P N (y p.2)) else 0

omit [IsCMField E] in
/-- The entries of `P_y` are `−y / N` in column `i₀` and `0` elsewhere. -/
theorem poleColumn_apply [DecidableEq a] (i₀ : a) (y : b → P → ZMod N) (p : b × a) :
    poleColumn P N i₀ y p = if p.2 = i₀ then -residueOverN P N (y p.1) else 0 :=
  (rfl)

/-- The entries of `R_y` are `−ȳ / N` in row `k₀` and `0` elsewhere. -/
theorem poleRow_apply [DecidableEq c] (k₀ : c) (y : b → P → ZMod N) (p : c × b) :
    poleRow P N k₀ y p = if p.1 = k₀ then -star (residueOverN P N (y p.2)) else 0 :=
  (rfl)

omit [IsCMField E] in
/-- The entries of column `i₀` of `P_y` are `−y / N`. -/
@[simp]
theorem poleColumn_apply_self [DecidableEq a] (i₀ : a) (y : b → P → ZMod N) (j : b) :
    poleColumn P N i₀ y (j, i₀) = -residueOverN P N (y j) := by
  simp [poleColumn_apply]

omit [IsCMField E] in
/-- The entries of `P_y` off column `i₀` are `0`. -/
@[simp]
theorem poleColumn_apply_of_ne [DecidableEq a] {i₀ i : a} (y : b → P → ZMod N) (j : b)
    (h : i ≠ i₀) : poleColumn P N i₀ y (j, i) = 0 := by
  simp [poleColumn_apply, h]

/-- The entries of row `k₀` of `R_y` are `−ȳ / N`. -/
@[simp]
theorem poleRow_apply_self [DecidableEq c] (k₀ : c) (y : b → P → ZMod N) (j : b) :
    poleRow P N k₀ y (k₀, j) = -star (residueOverN P N (y j)) := by
  simp [poleRow_apply]

/-- The entries of `R_y` off row `k₀` are `0`. -/
@[simp]
theorem poleRow_apply_of_ne [DecidableEq c] {k₀ k : c} (y : b → P → ZMod N) (j : b)
    (h : k ≠ k₀) : poleRow P N k₀ y (k, j) = 0 := by
  simp [poleRow_apply, h]

omit [IsCMField E] in
/-- The entries of `P_y` vanish at every place outside `P`. -/
@[simp]
theorem poleColumn_apply_of_notMem [DecidableEq a] (i₀ : a) (y : b → P → ZMod N) (p : b × a)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ P) : poleColumn P N i₀ y p v = 0 := by
  rw [poleColumn_apply]
  split_ifs
  · rw [FiniteAdeleRing.neg_apply, residueOverN_apply_of_notMem _ hv, neg_zero]
  · exact FiniteAdeleRing.zero_apply v

/-- The entries of `R_y` vanish at every place whose conjugate is not in `P`. -/
@[simp]
theorem poleRow_apply_of_notMem [DecidableEq c] (k₀ : c) (y : b → P → ZMod N) (p : c × b)
    {v : HeightOneSpectrum (𝓞 E)} (hv : HeightOneSpectrum.conjPlace v ∉ P) :
    poleRow P N k₀ y p v = 0 := by
  rw [poleRow_apply]
  split_ifs
  · rw [FiniteAdeleRing.neg_apply, star_residueOverN_apply_of_notMem _ hv, neg_zero]
  · exact FiniteAdeleRing.zero_apply v

variable {Φ : CMType E} (W : WeilData Φ) [Fintype a] [DecidableEq a] [Fintype b]
  [DecidableEq b] [Fintype c] [DecidableEq c] [NeZero N]

open scoped Classical in
variable (P N) in
/-- The **gluing** of a double lift `X → X′ → X″` with bases `a`, `b`, `c`: the operator
`v ⊗ v′ ↦ Σ_y ϱ_f(P_y) v ⊗ ϱ_f(R_y) v′` on the tensor product of the data spaces of `Hom(X, X′)`
and `Hom(X′, X″)`, of signatures `s` and `s′`, the sum over all `y : b → P → ZMod N`. -/
noncomputable def doubleLiftGluing (s : b × a → ℤˣ) (s' : c × b → ℤˣ) (i₀ : a) (k₀ : c) :
    Module.End ℂ (W.spaceOfData s ⊗[ℂ] W.spaceOfData s') :=
  ∑ y : b → P → ZMod N, TensorProduct.map (W.finHeisenbergOp s (poleColumn P N i₀ y)).toLinearMap
    (W.finHeisenbergOp s' (poleRow P N k₀ y)).toLinearMap

open scoped Classical in
/-- The gluing is the sum over `y` of the tensor products `ϱ_f(P_y) ⊗ ϱ_f(R_y)`. -/
theorem doubleLiftGluing_def (s : b × a → ℤˣ) (s' : c × b → ℤˣ) (i₀ : a) (k₀ : c) :
    W.doubleLiftGluing P N s s' i₀ k₀ =
      ∑ y : b → P → ZMod N, TensorProduct.map
        (W.finHeisenbergOp s (poleColumn P N i₀ y)).toLinearMap
        (W.finHeisenbergOp s' (poleRow P N k₀ y)).toLinearMap :=
  (rfl)

open scoped Classical in
/-- The gluing of a pure tensor: `Glue(v ⊗ v′) = Σ_y ϱ_f(P_y) v ⊗ ϱ_f(R_y) v′`. -/
@[simp]
theorem doubleLiftGluing_tmul (s : b × a → ℤˣ) (s' : c × b → ℤˣ) (i₀ : a) (k₀ : c)
    (v : W.spaceOfData s) (v' : W.spaceOfData s') :
    W.doubleLiftGluing P N s s' i₀ k₀ (v ⊗ₜ v') =
      ∑ y : b → P → ZMod N,
        W.finHeisenbergOp s (poleColumn P N i₀ y) v ⊗ₜ
          W.finHeisenbergOp s' (poleRow P N k₀ y) v' := by
  simp [doubleLiftGluing_def, LinearMap.sum_apply]

end WeilData

end TauCeti

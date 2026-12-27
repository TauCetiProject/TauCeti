/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.OverN
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData

/-!
# The gluing of a double lift at the places above `N`

Let `E` be a CM field, `P` a finite set of finite places of `E` and `N` a positive integer, and
for `y : P → ZMod N` let `y / N` be the finite adele `TauCeti.residueOverN`, which is `y_w / N` at
each place `w` of `P` and `0` elsewhere.

For a double lift `X → X′ → X′′` between spaces with bases `a`, `b`, `c`, the Hom spaces
`Hom(X, X′)` and `Hom(X′, X′′)` have matrix bases indexed by `b × a` and `c × b`, and the gluing
acts on their data spaces. Fix a basis vector `i₀` of `X` and `k₀` of `X′′`. For
`y : b → P → ZMod N`, the matrix `P_y` has column `i₀` equal to `−y / N` and its other columns zero
(`TauCeti.WeilData.poleColumn`), and `R_y` has row `k₀` equal to `−star (y / N)` and its other
rows zero (`TauCeti.WeilData.poleRow`). The **gluing** of the double lift is the operator
`v ⊗ v′ ↦ Σ_y ϱ_f(P_y) v ⊗ ϱ_f(R_y) v′` on the tensor product of the two data spaces
(`TauCeti.WeilData.doubleLiftGluing`), the sum running over all `y`. In the application `i₀` and
`k₀` are the last basis vectors and `P` holds one place of each conjugate pair above `N`.

## Main results

* `TauCeti.WeilData.poleColumn_apply_of_notMem`, `TauCeti.WeilData.poleRow_apply_of_notMem`:
  the entries of `P_y` vanish outside `P`, and those of `R_y` outside the conjugates of `P`.
* `TauCeti.WeilData.doubleLiftGluing_tmul`: the gluing of a pure tensor.

## Provenance

Adapted from `New.Seesaw.poleColumn`, `New.Seesaw.poleRow` and `New.Seesaw.doubleLiftGluing` in
`grh/src/New/UpperBound/Objects/Columns.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
There the bases of `X` and `X′′` are `n ⊕ Unit` and `m ⊕ Unit`, with the last vector `Unit`, and
the operators act on the finite parts; here `i₀` and `k₀` are arbitrary and the operator acts on
the whole data spaces.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ}

namespace WeilData

variable {a b c : Type*}

variable (P N) in
/-- The matrix `P_y` of shape `b × a`: its column `i₀` is `−y / N`, its other columns are `0`. -/
noncomputable def poleColumn [DecidableEq a] (i₀ : a) (y : b → P → ZMod N) : b × a → 𝔸ᶠ[E] :=
  fun p ↦ if p.2 = i₀ then -residueOverN P N (y p.1) else 0

variable (P N) in
/-- The matrix `R_y` of shape `c × b`: its row `k₀` is `−star (y / N)`, its other rows are `0`. -/
noncomputable def poleRow [DecidableEq c] (k₀ : c) (y : b → P → ZMod N) : c × b → 𝔸ᶠ[E] :=
  fun p ↦ if p.1 = k₀ then -star (residueOverN P N (y p.2)) else 0

omit [IsCMField E] in
/-- The entries of `P_y` are `−y / N` in column `i₀` and `0` elsewhere. -/
theorem poleColumn_apply [DecidableEq a] (i₀ : a) (y : b → P → ZMod N) (p : b × a) :
    poleColumn P N i₀ y p = if p.2 = i₀ then -residueOverN P N (y p.1) else 0 :=
  (rfl)

/-- The entries of `R_y` are `−star (y / N)` in row `k₀` and `0` elsewhere. -/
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

/-- The entries of row `k₀` of `R_y` are `−star (y / N)`. -/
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
/-- The **gluing** of a double lift `X → X′ → X′′` with bases `a`, `b`, `c`: the operator
`v ⊗ v′ ↦ Σ_y ϱ_f(P_y) v ⊗ ϱ_f(R_y) v′` on the tensor product of the data spaces of `Hom(X, X′)`
and `Hom(X′, X′′)`, of signatures `s` and `s′`, the sum over all `y : b → P → ZMod N`. -/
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

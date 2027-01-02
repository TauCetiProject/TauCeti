/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

import TauCeti.Analysis.Matrix.PosDef.Similitude
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.ZhatUnits
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.UnitaryCongruence

/-!
# Frames with positive matrices and their automorphisms

Let `E` be a CM field, `𝔸_f` its finite adeles, `Ô` the integral ones and `n` a finite index set.
A frame `x ∈ GL_n(𝔸_f)` for `β ∈ Mₙ(E)` (`TauCeti.IsFrameFor`) has `x* β x = ε·1` for a unit `ε` of
`Ô_ℚ`.

* A frame determines the matrix it is a frame for among the `β` with `φ(β) J` positive definite,
  for a fixed embedding `φ` and matrix `J` (`TauCeti.IsFrameFor.eq_of_posDef`): two such matrices
  differ by a unit of `Ô_ℚ` lying in `E`, which is `±1`
  (`NumberField.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`), and `-1` is ruled out by
  positivity.

Now let `Φ` be a CM type of `E` with a base embedding `φ₀ ∈ Φ`, let `x` be a frame for `β` with
`φ₀(β) J` and `φ(β)`, `φ ∈ Φ ∖ {φ₀}`, positive definite (the conditions on a signed frame
`TauCeti.IsSignedFrame`), and let `y ∈ GL_n(E)` with `φ₀(y) J φ₀(y)⁻¹ = J` be such that
`(x⁻¹ y x)⁻¹` is a frame for `c·1` with `c > 0` rational.

* More generally, let `x'` be a frame for `β'` with `φ(β') J'` positive definite, and let
  `z ∈ GL_n(E)` carry `J` to `J'` at `φ`. If `k = x'⁻¹ z x` has `c·k*k = ε·1` with `c > 0`
  rational and `ε` a unit of `Ô_ℚ`, then `c zᴴ β' z = β`: `x' k = z x` is a frame both for
  `c β'` and, read through `z`, for `c zᴴ β' z` at `x`, and `φ(c zᴴ β' z) J` is positive definite.
* In particular `y` is a similitude of `β` with multiplier `c`, `yᴴ β y = c β`: take `x' = x`,
  `β' = β` and `z = y⁻¹`.
* At every `φ ∈ Φ`, `φ(y)` scales a positive definite form by `c`: `φ₀(β) J` at `φ₀`, as `φ₀(y)`
  commutes with `J`, and `φ(β)` elsewhere. So every root `r` of the characteristic polynomial of
  `φ(y)` has `r * star r = c` (`Matrix.PosDef.mul_star_eq_of_mem_roots`).
* If `c = 1` and `x⁻¹ y x ≡ 1` modulo `IÔ` for an ideal `I` of `𝓞_E` with
  `N(I) > (2n)^[E:ℚ]`, then `y = 1`: at every embedding in `Φ`, `y` is conjugate to a unitary
  matrix (`Matrix.PosDef.exists_conj_mem_unitaryGroup`), hence also at their complex conjugates
  (`Matrix.exists_conj_mem_unitaryGroup_map_star`), and
  `NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary` applies.

## Main results

* `TauCeti.IsFrameFor.eq_of_posDef`: a frame determines its matrix among the `β` with `φ(β) J`
  positive definite, for a fixed embedding `φ` and matrix `J`.
* `TauCeti.map_conjTranspose_mul_mul_mul_eq`: if `φ(y)` carries `J` to `J'`, then
  `φ(yᴴ B y) J = φ(y)ᴴ (φ(B) J') φ(y)`, and
  `φ(yᴴ B y) J` is positive definite exactly when `φ(B) J'` is
  (`TauCeti.posDef_map_conjTranspose_mul_mul_mul_iff`).
* `TauCeti.IsFrameFor.smul_conjTranspose_mul_mul_eq`: a change of basis relating two frames
  carries the matrix of one to a positive rational multiple of the matrix of the other.
* `TauCeti.IsFrameFor.conjTranspose_mul_mul_eq_smul`: changes of basis between signed frames, in
  particular automorphisms of a signed frame, are similitudes.
* `TauCeti.IsFrameFor.exists_posDef_conjTranspose_map_mul_mul_eq_smul`: at every embedding of
  `Φ` they scale a positive definite form.
* `TauCeti.IsFrameFor.mul_star_eq_of_mem_roots`: their eigenvalues at the embeddings of `Φ` have
  `r * star r = c`.
* `TauCeti.IsFrameFor.eq_one_of_conj_sub_one_mem_completedIdeal`: an automorphism with `c = 1`
  congruent to `1` modulo an ideal of large norm is `1`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.IsFrameFor.unique`,
  `New.Variety.IsSignedFrameFor.conjTranspose_mul_mul_eq_smul`,
  `New.Variety.IsSignedFrameFor.similitude_and_root_norm`,
  `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean. The statements are restated for Tau Ceti's
  `TauCeti.IsFrameFor`, with the conditions on a signed frame as hypotheses and the embeddings of
  a CM type in place of the infinite places. The finite adelic trace character shows that the
  unit of `Ô_ℚ` relating two matrices of a frame is `±1`
  (`NumberField.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`), and the final step reuses
  `NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  Module TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **A frame determines its matrix**: if `x` is a frame for `β` and for `β'`, and for some
embedding `φ` and some `J` both `φ(β) J` and `φ(β') J` are positive definite, then `β' = β`. -/
theorem IsFrameFor.eq_of_posDef {β β' : Matrix n n E} {x : GL n 𝔸ᶠ[E]} (h : IsFrameFor E β x)
    (h' : IsFrameFor E β' x) {φ : E →+* ℂ} {J : Matrix n n ℂ} (hpos : (β.map φ * J).PosDef)
    (hpos' : (β'.map φ * J).PosDef) : β' = β := by
  obtain ⟨ε, hε⟩ := isFrameFor_iff.1 h
  obtain ⟨ε', hε'⟩ := isFrameFor_iff.1 h'
  -- over `𝔸_f`, `β' = u β` for the unit `u = ε' ε⁻¹` of `Ô_ℚ`
  have hX : IsUnit (x : Matrix n n 𝔸ᶠ[E]) := x.isUnit
  have hadelic : β'.map (algebraMap E 𝔸ᶠ[E]) =
      (zhatUnitsMap E (ε' * ε⁻¹) : 𝔸ᶠ[E]) • β.map (algebraMap E 𝔸ᶠ[E]) := by
    refine hX.star.mul_left_cancel (hX.mul_right_cancel ?_)
    rw [hε', Matrix.mul_smul, Matrix.smul_mul, hε]
    simp [smul_smul, ← Units.val_mul, ← map_mul, -coe_zhatUnitsMap]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  obtain ⟨i, j, hij⟩ : ∃ i j, β i j ≠ 0 := by
    by_contra! h0
    have hβ : β = 0 := Matrix.ext h0
    simpa [hβ] using hpos.trace_pos
  have hentry (i j : n) : algebraMap E 𝔸ᶠ[E] (β' i j) =
      zhatUnitsMap E (ε' * ε⁻¹) * algebraMap E 𝔸ᶠ[E] (β i j) := by
    simpa using congr_fun₂ hadelic i j
  -- the unit `u` is the diagonal image of `β' i j / β i j`, hence `±1`
  have hu : (zhatUnitsMap E (ε' * ε⁻¹) : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] (β' i j / β i j) := by
    refine ((IsUnit.mk0 _ hij).map (algebraMap E 𝔸ᶠ[E])).mul_right_cancel ?_
    rw [← hentry, ← map_mul, div_mul_cancel₀ _ hij]
  have hβ' (b : E) (hb : β' i j / β i j = b) : β' = b • β := by
    ext k l
    refine FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E) ?_
    rw [hentry, hu, hb]
    simp
  rcases eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap hu with hb | hb
  · rw [hβ' 1 hb, one_smul]
  · -- `β' = -β` contradicts the positivity of both
    exact (lt_asymm (by simpa [hβ' (-1) hb, Matrix.map_neg] using hpos'.trace_pos)
      hpos.trace_pos).elim

/-- If `φ(y) J φ(y)⁻¹ = J'` for an embedding `φ` of the CM field `E`, then
`φ(yᴴ B y) J = φ(y)ᴴ (φ(B) J') φ(y)` for every `B ∈ Mₙ(E)`. -/
theorem map_conjTranspose_mul_mul_mul_eq {φ : E →+* ℂ} {J J' : Matrix n n ℂ} {y : GL n E}
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map φ y) • J = J') (B : Matrix n n E) :
    ((y : Matrix n n E)ᴴ * B * y).map φ * J =
      ((y : Matrix n n E).map φ)ᴴ * (B.map φ * J') * (y : Matrix n n E).map φ := by
  have hJ : (y : Matrix n n E).map φ * J = J' * (y : Matrix n n E).map φ := by
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul,
      GeneralLinearGroup.val_map_apply] at hyJ
    exact hyJ
  rw [← conjTranspose_map_mul_mul (f := φ) fun _ ↦ by simp [complexEmbedding_complexConj],
    Matrix.mul_assoc, hJ]
  simp only [Matrix.mul_assoc]

/-- If `φ(y) J φ(y)⁻¹ = J'` for an embedding `φ` of the CM field `E`, then `φ(yᴴ B y) J` is
positive definite exactly when `φ(B) J'` is. -/
theorem posDef_map_conjTranspose_mul_mul_mul_iff {φ : E →+* ℂ} {J J' : Matrix n n ℂ} {y : GL n E}
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map φ y) • J = J') {B : Matrix n n E} :
    (((y : Matrix n n E)ᴴ * B * y).map φ * J).PosDef ↔ (B.map φ * J').PosDef := by
  refine Iff.trans ?_ (GeneralLinearGroup.map φ y).isUnit.posDef_star_left_conjugate_iff
  rw [GeneralLinearGroup.val_map_apply, star_eq_conjTranspose, map_conjTranspose_mul_mul_mul_eq hyJ]

/-- **A change of basis relating two frames carries the matrix of one to a multiple of the matrix
of the other.** Let `x` be a frame for `β` and `x'` one for `β'`, and let `z ∈ GL_n(E)` carry `J`
to `J'` at an embedding `φ`, with `φ(β) J` and `φ(β') J'` positive definite. If `k = x'⁻¹ z x`
has `c·k*k = ε·1` with `c > 0` rational and `ε ∈ Ô_ℚ^×`, then `c zᴴ β' z = β`. -/
theorem IsFrameFor.smul_conjTranspose_mul_mul_eq {β β' : Matrix n n E} {x x' : GL n 𝔸ᶠ[E]}
    {φ : E →+* ℂ} {J J' : Matrix n n ℂ} {z : GL n E} (hβ : IsFrameFor E β x)
    (hβJ : (β.map φ * J).PosDef) (hβ' : IsFrameFor E β' x') (hβJ' : (β'.map φ * J').PosDef)
    (hzJ : ConjAct.toConjAct (GeneralLinearGroup.map φ z) • J = J')
    {c : ℚ} (hc : 0 < c) {ε : (integralAdeles ℤ ℚ)ˣ}
    (hk : algebraMap E 𝔸ᶠ[E] c •
      (star ((x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]) *
        (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x : GL n 𝔸ᶠ[E])) =
      (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) :
    (c : E) • ((z : Matrix n n E)ᴴ * β' * z) = β := by
  -- `x' k = z x` is a frame for `c β'`, so `x` is a frame for `c zᴴ β' z`
  have hxk : x' * (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x := by
    group
  have h₁ := hβ'.mul_of_smul_star_mul_self_eq hk
  rw [hxk, isFrameFor_map_mul_iff, Matrix.mul_smul, Matrix.smul_mul] at h₁
  refine hβ.eq_of_posDef h₁ hβJ ?_
  -- `φ(c zᴴ β' z) J = c φ(zᴴ β' z) J` is positive definite
  have hmap := map_ratCast_smul φ.mapMatrix E ℂ c ((z : Matrix n n E)ᴴ * β' * z)
  simp only [RingHom.mapMatrix_apply] at hmap
  rw [hmap, Matrix.smul_mul]
  refine ((posDef_map_conjTranspose_mul_mul_mul_iff hzJ).2 hβJ').smul ?_
  rw [← Complex.ofReal_ratCast]
  exact Complex.zero_lt_real.2 (by exact_mod_cast hc)

/-- **Changes of basis between signed frames are similitudes**: let `x` be a frame for `β` and
`x'` one for `β'`, with `φ(β) J` and `φ(β') J'` positive definite, and let `y ∈ GL_n(E)` carry
`J` to `J'` at `φ` (`φ(y) J φ(y)⁻¹ = J'`) such that `(x'⁻¹ y x)⁻¹` is a frame for `c·1` with
`c > 0` rational. Then `yᴴ β' y = c β`. For `x' = x` and `J' = J`, automorphisms of a signed frame
are similitudes. -/
theorem IsFrameFor.conjTranspose_mul_mul_eq_smul {β β' : Matrix n n E} {x x' : GL n 𝔸ᶠ[E]}
    {φ : E →+* ℂ} {J J' : Matrix n n ℂ} {y : GL n E} {c : ℚ} (hβ : IsFrameFor E β x)
    (hJ : (β.map φ * J).PosDef) (hβ' : IsFrameFor E β' x') (hJ' : (β'.map φ * J').PosDef)
    (hc : 0 < c)
    (hy : IsFrameFor E ((c : E) • 1) (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹)
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map φ y) • J = J') :
    (y : Matrix n n E)ᴴ * β' * y = (c : E) • β := by
  obtain ⟨ε', hε'⟩ := isFrameFor_iff.1 hy
  have hsmul : ((c : E) • (1 : Matrix n n E)).map (algebraMap E 𝔸ᶠ[E]) =
      algebraMap E 𝔸ᶠ[E] c • 1 := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hε'
  -- `(x'⁻¹ y x)⁻¹ = x⁻¹ y⁻¹ x'`, and `y⁻¹` carries `J'` to `J`, so `c (y⁻¹)ᴴ β y⁻¹ = β'`
  have hg : (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹ =
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y⁻¹ * x' := by
    simp only [map_inv]
    group
  rw [hg] at hε'
  have hyJ' : ConjAct.toConjAct (GeneralLinearGroup.map φ y⁻¹) • J' = J := by
    rw [map_inv, ConjAct.toConjAct_inv, inv_smul_eq_iff, hyJ]
  have h := hβ'.smul_conjTranspose_mul_mul_eq hJ' hβ hJ hyJ' hc hε'
  calc (y : Matrix n n E)ᴴ * β' * y
      = (y : Matrix n n E)ᴴ * ((c : E) • ((↑y⁻¹ : Matrix n n E)ᴴ * β * ↑y⁻¹)) * y := by rw [h]
    _ = (c : E) • ((↑y⁻¹ * (y : Matrix n n E))ᴴ * β * (↑y⁻¹ * (y : Matrix n n E))) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = (c : E) • β := by simp

variable {Φ : CMType E} {φ₀ : Φ}

/-- **Automorphisms of signed frames scale a positive form at every embedding of `Φ`**: let `x` be
a frame for `β`, with `φ₀(β) J` and `φ(β)`, `φ ∈ Φ ∖ {φ₀}`, positive definite, and let
`y ∈ GL_n(E)` with `φ₀(y) J φ₀(y)⁻¹ = J` be such that `(x⁻¹ y x)⁻¹` is a frame for `c·1` with
`c > 0` rational. Then for every `φ ∈ Φ` there is a positive definite `A` with
`φ(y)ᴴ A φ(y) = c A`: `A = φ₀(β) J` at `φ₀` and `A = φ(β)` otherwise. -/
theorem IsFrameFor.exists_posDef_conjTranspose_map_mul_mul_eq_smul {β : Matrix n n E}
    {x : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} {y : GL n E} {c : ℚ} (hβ : IsFrameFor E β x)
    (h₀ : (β.map (φ₀ : E →+* ℂ) * J).PosDef)
    (hφ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef) (hc : 0 < c)
    (hy : IsFrameFor E ((c : E) • 1) (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹)
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J) (φ : Φ) :
    ∃ A : Matrix n n ℂ, A.PosDef ∧
      ((y : Matrix n n E).map (φ : E →+* ℂ))ᴴ * A * (y : Matrix n n E).map (φ : E →+* ℂ) =
        (c : ℂ) • A := by
  have hsim := hβ.conjTranspose_mul_mul_eq_smul h₀ hβ h₀ hc hy hyJ
  have hmap (J' : Matrix n n ℂ)
      (hJ' : ConjAct.toConjAct (GeneralLinearGroup.map (φ : E →+* ℂ) y) • J' = J') :
      ((y : Matrix n n E).map (φ : E →+* ℂ))ᴴ * ((β.map (φ : E →+* ℂ)) * J') *
        (y : Matrix n n E).map (φ : E →+* ℂ) = (c : ℂ) • (β.map (φ : E →+* ℂ) * J') := by
    rw [← map_conjTranspose_mul_mul_mul_eq hJ', hsim, Matrix.map_smul' _ _ _ (map_mul _),
      map_ratCast, Matrix.smul_mul]
  by_cases h : φ = φ₀
  · -- at `φ₀` the positive form is `φ₀(β) J`, which `φ₀(y)` scales as it commutes with `J`
    subst h
    exact ⟨_, h₀, hmap J hyJ⟩
  · -- elsewhere it is `φ(β)`, the case `J = 1`
    refine ⟨_, hφ φ h, ?_⟩
    simpa only [Matrix.mul_one] using hmap 1 (smul_one _)

/-- **Eigenvalues of automorphisms of signed frames**: let `x` be a frame for `β`, with
`φ₀(β) J` and `φ(β)`, `φ ∈ Φ ∖ {φ₀}`, positive definite, and let `y ∈ GL_n(E)` with
`φ₀(y) J φ₀(y)⁻¹ = J` be such that `(x⁻¹ y x)⁻¹` is a frame for `c·1` with `c > 0` rational.
Then for every `φ ∈ Φ`, every root `r` of the characteristic polynomial of `φ(y)` has
`r * star r = c`. -/
theorem IsFrameFor.mul_star_eq_of_mem_roots {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]}
    {J : Matrix n n ℂ} {y : GL n E} {c : ℚ} (hβ : IsFrameFor E β x)
    (h₀ : (β.map (φ₀ : E →+* ℂ) * J).PosDef)
    (hφ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef) (hc : 0 < c)
    (hy : IsFrameFor E ((c : E) • 1) (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹)
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J) (φ : Φ)
    {r : ℂ} (hr : r ∈ ((y : Matrix n n E).charpoly.map (φ : E →+* ℂ)).roots) :
    r * star r = c := by
  obtain ⟨A, hA, hY⟩ := hβ.exists_posDef_conjTranspose_map_mul_mul_eq_smul h₀ hφ hc hy hyJ φ
  rw [← charpoly_map] at hr
  exact hA.mul_star_eq_of_mem_roots hY hr

/-- **Automorphisms of signed frames congruent to `1` are trivial**: let `x` be a frame for `β`,
with `φ₀(β) J` and `φ(β)`, `φ ∈ Φ ∖ {φ₀}`, positive definite, and let `y ∈ GL_n(E)` with
`φ₀(y) J φ₀(y)⁻¹ = J` be such that `(x⁻¹ y x)⁻¹` is a frame for `1`. If `x⁻¹ y x ≡ 1` modulo
`IÔ` for an ideal `I` of `𝓞_E` with `N(I) > (2n)^[E:ℚ]`, then `y = 1`. -/
theorem IsFrameFor.eq_one_of_conj_sub_one_mem_completedIdeal {β : Matrix n n E}
    {x : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} {y : GL n E} (hβ : IsFrameFor E β x)
    (h₀ : (β.map (φ₀ : E →+* ℂ) * J).PosDef)
    (hφ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
    (hy : IsFrameFor E 1 (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹)
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J)
    {I : Ideal (𝓞 E)} (hI : (2 * Fintype.card n) ^ finrank ℚ E < Ideal.absNorm I)
    (hx : ∀ i j, ∃ c ∈ completedIdeal E I, (c : 𝔸ᶠ[E]) =
      ((x⁻¹ : GL n 𝔸ᶠ[E]) * (y : Matrix n n E).map (algebraMap E 𝔸ᶠ[E]) * x - 1) i j) :
    y = 1 := by
  -- at every embedding of `Φ`, `y` preserves a positive definite form
  have hΦ (φ : Φ) : ∃ u : GL n ℂ,
      (↑u⁻¹ : Matrix n n ℂ) * (y : Matrix n n E).map (φ : E →+* ℂ) * u ∈ unitaryGroup n ℂ := by
    obtain ⟨A, hA, hY⟩ := hβ.exists_posDef_conjTranspose_map_mul_mul_eq_smul (c := 1) h₀ hφ
      one_pos (by rwa [Rat.cast_one, one_smul]) hyJ φ
    rw [Rat.cast_one, one_smul] at hY
    exact hA.exists_conj_mem_unitaryGroup hY
  -- the other embeddings are the conjugates of those of `Φ`
  have hall (σ : E →+* ℂ) : ∃ u : GL n ℂ,
      (↑u⁻¹ : Matrix n n ℂ) * (y : Matrix n n E).map σ * u ∈ unitaryGroup n ℂ := by
    by_cases hσ : σ ∈ Φ
    · exact hΦ ⟨σ, hσ⟩
    have hmap : ((y : Matrix n n E).map ⇑(star σ : E →+* ℂ)).map (starRingEnd ℂ) =
        (y : Matrix n n E).map σ := by
      ext
      simp [RingHom.star_apply]
    simpa only [hmap] using
      exists_conj_mem_unitaryGroup_map_star (hΦ ⟨star σ, (Φ.star_mem_iff σ).2 hσ⟩)
  exact Units.ext (by simpa using
    NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary hall hI x hx)

end TauCeti

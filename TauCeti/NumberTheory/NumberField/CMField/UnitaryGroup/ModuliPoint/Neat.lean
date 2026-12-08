/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint

import TauCeti.Analysis.Matrix.PosDef.Similitude
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.NumberTheory.NumberField.Global.Adeles.ZhatUnits
import TauCeti.NumberTheory.NumberField.UnitaryCongruence

/-!
# Automorphisms of signed frames and neat levels

Let `E` be a CM field, `𝔸_f` its finite adeles, `Ô` the integral ones, `Φ` a CM type of `E` with
a base embedding `φ₀ ∈ Φ`, and `n` a finite index set. Let `(x, J)` be a signed frame for
`β ∈ Mₙ(E)` (`TauCeti.IsSignedFrame`) and let `y ∈ GL_n(E)` be an automorphism of it:
`φ₀(y) J φ₀(y)⁻¹ = J`, and `(x⁻¹ y x)⁻¹` is a frame for `c·1` with `c > 0` rational.

* `y` is a similitude of `β` with multiplier `c`, `yᴴ β y = c β`, because a frame determines the
  matrix it is a frame for among the `β` with `φ(β) J` positive definite, for a fixed embedding
  `φ` and matrix `J` (`TauCeti.IsFrameFor.eq_of_posDef`).
* At every `φ ∈ Φ`, `φ(y)` scales a positive definite form by `c`: `φ₀(β) J` at `φ₀`, as `φ₀(y)`
  commutes with `J`, and `φ(β)` elsewhere. So every root `r` of the characteristic polynomial of
  `φ(y)` has `r r̄ = c` (`Matrix.PosDef.mul_star_eq_of_mem_roots`).
* If `c = 1` and `x⁻¹ y x ≡ 1` modulo `IÔ` for an ideal `I` of `𝓞_E` with
  `N(I) > (2n)^[E:ℚ]`, then `y = 1`: at every embedding in `Φ`, `y` is conjugate to a unitary
  matrix (`Matrix.PosDef.exists_conj_mem_unitaryGroup`), hence also at their complex conjugates
  (`Matrix.exists_conj_mem_unitaryGroup_map_star`), and
  `NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary` applies.

An ideal `𝔑` of `𝓞_E` is *neat* (`TauCeti.IsNeatLevel`) if `𝔑 ≠ 0` and every automorphism `y` of a
signed frame `(x, J)` with `x⁻¹ y x` in the principal level `K(𝔑)`
(`TauCeti.similitudePrincipalLevel`) is `1`. Every element of `K(𝔑)` is a frame for `1`
(`TauCeti.isFrameFor_one_of_mem_similitudePrincipalLevel`), so every ideal of norm
`> (2n)^[E:ℚ]` is neat, and for all but finitely many finite places `w` of `E` every nonzero
`𝔑 ⊆ w` is neat. Neatness passes to smaller nonzero ideals.

The uniqueness of the matrix of a frame rests on the fact that a unit `ε` of `Ô_ℚ`, read in
`𝔸_f`, lies in `E` only if it is `±1`
(`NumberField.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`).

## Main definitions

* `TauCeti.IsNeatLevel Φ φ₀ n 𝔑`: the ideal `𝔑` is a neat level.

## Main results

* `TauCeti.IsFrameFor.eq_of_posDef`: a frame determines its matrix among the `β` with `φ(β) J`
  positive definite, for a fixed embedding `φ` and matrix `J`.
* `TauCeti.IsFrameFor.conjTranspose_mul_mul_eq_smul`: automorphisms of a signed frame are
  similitudes.
* `TauCeti.IsFrameFor.exists_posDef_conjTranspose_map_mul_mul_eq_smul`: at every embedding of
  `Φ` they scale a positive definite form.
* `TauCeti.IsFrameFor.mul_star_eq_of_mem_roots`: their eigenvalues at the embeddings of `Φ` have
  `r r̄ = c`.
* `TauCeti.IsFrameFor.eq_one_of_conj_sub_one_mem_completedIdeal`: an automorphism with `c = 1`
  congruent to `1` modulo an ideal of large norm is `1`.
* `TauCeti.IsNeatLevel.mono`: a nonzero ideal contained in a neat level is a neat level.
* `TauCeti.isNeatLevel_of_lt_absNorm`: ideals of norm `> (2n)^[E:ℚ]` are neat levels.
* `TauCeti.eventually_isNeatLevel`: all but finitely many places contain only neat nonzero levels.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.IsFrameFor.unique`,
  `New.Variety.IsSignedFrameFor.conjTranspose_mul_mul_eq_smul`,
  `New.Variety.IsSignedFrameFor.similitude_and_root_norm`,
  `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`, `New.Variety.IsNeat`,
  `New.Variety.eventually_isNeat`); Apache 2.0, descended from https://github.com/lsernau/grh-lean.
  The statements are restated for Tau Ceti's `TauCeti.IsFrameFor`, `TauCeti.IsSignedFrame` and
  `TauCeti.similitudePrincipalLevel`, with the embeddings of a CM type in place of the infinite
  places. The finite adelic trace character shows that the unit of `Ô_ℚ` relating two matrices
  of a frame is `±1` (`NumberField.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`), and the
  final step reuses `NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  Module TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

section Frames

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
    rw [hε', Matrix.mul_smul, Matrix.smul_mul, hε, smul_smul, ← Units.val_mul, ← map_mul,
      inv_mul_cancel_right]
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
    rw [hentry, hu, hb, Matrix.smul_apply, smul_eq_mul, map_mul]
  rcases eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap hu with hb | hb
  · rw [hβ' 1 hb, one_smul]
  · -- `β' = -β` contradicts the positivity of both
    have h := hpos'.trace_pos
    rw [hβ' (-1) hb, neg_one_smul, Matrix.map_neg _ (map_neg φ), Matrix.neg_mul, trace_neg,
      neg_pos] at h
    exact absurd hpos.trace_pos (lt_asymm h)

/-- If `φ(y) J φ(y)⁻¹ = J` for an embedding `φ` of the CM field `E`, then
`φ(yᴴ B y) J = φ(y)ᴴ (φ(B) J) φ(y)` for every `B ∈ Mₙ(E)`. -/
theorem map_conjTranspose_mul_mul_mul_eq {φ : E →+* ℂ} {J : Matrix n n ℂ} {y : GL n E}
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map φ y) • J = J) (B : Matrix n n E) :
    ((y : Matrix n n E)ᴴ * B * y).map φ * J =
      ((y : Matrix n n E).map φ)ᴴ * (B.map φ * J) * (y : Matrix n n E).map φ := by
  have hcomm : Commute ((y : Matrix n n E).map φ) J := by
    simpa using (ConjAct.units_smul_eq_self_iff _ J).1 hyJ
  rw [← conjTranspose_map_mul_mul (f := φ) fun _ ↦ by simp [complexEmbedding_complexConj],
    conjTranspose_mul_mul_mul_eq_of_commute hcomm]

/-- **Automorphisms of a signed frame are similitudes**: let `x` be a frame for `β` with
`φ(β) J` positive definite, and let `y ∈ GL_n(E)` commute with `J` at `φ`
(`φ(y) J φ(y)⁻¹ = J`) such that `(x⁻¹ y x)⁻¹` is a frame for `c·1` with `c > 0` rational. Then
`yᴴ β y = c β`. -/
theorem IsFrameFor.conjTranspose_mul_mul_eq_smul {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]}
    {φ : E →+* ℂ} {J : Matrix n n ℂ} {y : GL n E} {c : ℚ} (hβ : IsFrameFor E β x)
    (hJ : (β.map φ * J).PosDef) (hc : 0 < c)
    (hy : IsFrameFor E ((c : E) • 1) (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹)
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map φ y) • J = J) :
    (y : Matrix n n E)ᴴ * β * y = (c : E) • β := by
  set g := (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹
  obtain ⟨ε', hε'⟩ := isFrameFor_iff.1 hy
  have hsmul : ((c : E) • (1 : Matrix n n E)).map (algebraMap E 𝔸ᶠ[E]) =
      algebraMap E 𝔸ᶠ[E] c • 1 := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hε'
  -- `x g = ι(y⁻¹) x` is a frame both for `c β` and for `yᴴ β y`
  have hxg : x * g = GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y⁻¹ * x := by
    simp only [g, map_inv]
    group
  have h₁ : IsFrameFor E ((c : E) • β) (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y⁻¹ * x) :=
    by rw [← hxg]; exact hβ.mul_of_smul_star_mul_self_eq hε'
  have h₂ : IsFrameFor E ((y : Matrix n n E)ᴴ * β * (y : Matrix n n E))
      (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y⁻¹ * x) := by
    rw [isFrameFor_map_mul_iff]
    convert hβ using 1
    calc star (↑y⁻¹ : Matrix n n E) * ((y : Matrix n n E)ᴴ * β * y) * (↑y⁻¹ : Matrix n n E)
        = ((y : Matrix n n E) * (↑y⁻¹ : Matrix n n E))ᴴ * β *
            ((y : Matrix n n E) * (↑y⁻¹ : Matrix n n E)) := by
          simp only [star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
      _ = β := by simp
  -- both are positive at `φ` against `J`, as `φ(y)` commutes with `J`
  refine h₁.eq_of_posDef h₂ (φ := φ) (J := J) ?_ ?_
  · have h := map_ratCast_smul φ.mapMatrix E ℂ c β
    simp only [RingHom.mapMatrix_apply] at h
    rw [h, Matrix.smul_mul]
    refine hJ.smul ?_
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_lt_real.2 (by exact_mod_cast hc)
  · rw [map_conjTranspose_mul_mul_mul_eq hyJ]
    convert (GeneralLinearGroup.map φ y).isUnit.posDef_star_left_conjugate_iff.2 hJ using 1
    simp [star_eq_conjTranspose]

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
  have hsim := hβ.conjTranspose_mul_mul_eq_smul h₀ hc hy hyJ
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
`r r̄ = c`. -/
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

end Frames

/-! ### Neat levels -/

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

variable (Φ φ₀ n) in
/-- An ideal `𝔑` of `𝓞_E` is a **neat level** if `𝔑 ≠ 0` and every automorphism of a signed
frame at level `K(𝔑)` is trivial: whenever `(x, J)` is a signed frame and `y ∈ GL_n(E)` has
`x⁻¹ y x ∈ K(𝔑)` and `φ₀(y) J φ₀(y)⁻¹ = J`, then `y = 1`. -/
def IsNeatLevel (𝔑 : Ideal (𝓞 E)) : Prop :=
  𝔑 ≠ ⊥ ∧ ∀ ⦃x : GL n 𝔸ᶠ[E]⦄ ⦃J : Matrix n n ℂ⦄ ⦃y : GL n E⦄, IsSignedFrame Φ φ₀ x J →
    x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x ∈ similitudePrincipalLevel E n 𝔑 →
    ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J → y = 1

/-- Unfolding `TauCeti.IsNeatLevel`. -/
theorem isNeatLevel_iff {𝔑 : Ideal (𝓞 E)} :
    IsNeatLevel Φ φ₀ n 𝔑 ↔ 𝔑 ≠ ⊥ ∧ ∀ ⦃x : GL n 𝔸ᶠ[E]⦄ ⦃J : Matrix n n ℂ⦄ ⦃y : GL n E⦄,
      IsSignedFrame Φ φ₀ x J →
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x ∈ similitudePrincipalLevel E n 𝔑 →
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J → y = 1 :=
  Iff.rfl

/-- **Neatness passes to smaller levels**: a nonzero ideal `𝔑'` contained in a neat level `𝔑` is
a neat level, as `K(𝔑') ≤ K(𝔑)`. -/
theorem IsNeatLevel.mono {𝔑 𝔑' : Ideal (𝓞 E)} (h : IsNeatLevel Φ φ₀ n 𝔑) (hle : 𝔑' ≤ 𝔑)
    (h𝔑' : 𝔑' ≠ ⊥) : IsNeatLevel Φ φ₀ n 𝔑' :=
  ⟨h𝔑', fun _ _ _ hx hlevel hyJ ↦ h.2 hx (similitudePrincipalLevel_mono E n hle hlevel) hyJ⟩

/-- **Levels of large norm are neat**: an ideal `𝔑` of `𝓞_E` with `N(𝔑) > (2n)^[E:ℚ]` is a neat
level. -/
theorem isNeatLevel_of_lt_absNorm {𝔑 : Ideal (𝓞 E)}
    (hN : (2 * Fintype.card n) ^ finrank ℚ E < Ideal.absNorm 𝔑) : IsNeatLevel Φ φ₀ n 𝔑 := by
  refine ⟨fun h ↦ by simp [h] at hN, fun x J y hx hlevel hyJ ↦ ?_⟩
  obtain ⟨β, hβ, h₀, hφ⟩ := isSignedFrame_iff.1 hx
  obtain ⟨-, hint, -, hcong⟩ := mem_similitudePrincipalLevel_iff_forall.1 hlevel
  refine hβ.eq_one_of_conj_sub_one_mem_completedIdeal h₀ hφ
    (isFrameFor_one_of_mem_similitudePrincipalLevel (inv_mem hlevel)) hyJ hN
    fun i j ↦ ⟨_, hcong i j, ?_⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- **Almost all places contain only neat levels**: for all but finitely many finite places `w`
of `E`, every nonzero ideal `𝔑 ⊆ w` of `𝓞_E` is a neat level. -/
theorem eventually_isNeatLevel :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
      ∀ 𝔑 : Ideal (𝓞 E), 𝔑 ≠ ⊥ → 𝔑 ≤ w.asIdeal → IsNeatLevel Φ φ₀ n 𝔑 := by
  -- only finitely many places have norm at most `(2n)^[E:ℚ]`, and `N(w) ∣ N(𝔑)` for `𝔑 ⊆ w`
  have hfin := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 E)
    ((2 * Fintype.card n) ^ finrank ℚ E)).preimage HeightOneSpectrum.asIdeal_injective.injOn
  filter_upwards [hfin.compl_mem_cofinite] with w hw 𝔑 h𝔑 hle
  refine isNeatLevel_of_lt_absNorm (lt_of_lt_of_le (not_le.1 hw) ?_)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔑))
    (Ideal.absNorm_dvd_absNorm_of_le hle)

end TauCeti

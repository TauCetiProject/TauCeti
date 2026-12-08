/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryCongruence
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar

/-!
# Automorphisms of signed frames and neat levels

Let `E` be a CM field, `𝔸_f` its finite adeles, `Ô` the integral ones, `Φ` a CM type of `E` with
a base embedding `φ₀ ∈ Φ`, and `n` a finite index set. Let `(x, J)` be a signed frame for
`β ∈ Mₙ(E)` (`TauCeti.IsSignedFrame`) and let `y ∈ GL_n(E)` be an automorphism of it:
`φ₀(y) J φ₀(y)⁻¹ = J`, and `(x⁻¹ y x)⁻¹` is a frame for `c·1` with `c > 0` rational.

* `y` is a similitude of `β` with multiplier `c`, `yᴴ β y = c β`, because a frame determines the
  matrix it is a frame for among the matrices that are positive at one embedding
  (`TauCeti.IsFrameFor.eq_of_posDef`).
* Every root `r` of the characteristic polynomial of `φ(y)`, for `φ ∈ Φ`, has `r r̄ = c`.
* If `c = 1` and `x⁻¹ y x ≡ 1` modulo `IÔ` for an ideal `I` of `𝓞_E` with
  `N(I) > (2n)^[E:ℚ]`, then `y = 1`: at every complex embedding `y` is conjugate to a unitary
  matrix, and `NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary`
  applies.

An ideal `𝔑` of `𝓞_E` is *neat* (`TauCeti.IsNeatLevel`) if `𝔑 ≠ 0` and every automorphism `y` of a
signed frame `(x, J)` with `x⁻¹ y x` in the principal level `K(𝔑)`
(`TauCeti.similitudePrincipalLevel`) is `1`. Every element of `K(𝔑)` is a frame for `1`, so every
ideal of norm `> (2n)^[E:ℚ]` is neat, and for all but finitely many finite places `w` of `E`
every nonzero `𝔑 ⊆ w` is neat.

The uniqueness of the matrix of a frame rests on the fact that a unit `ε` of `Ô_ℚ`, read in
`𝔸_f`, lies in `E` only if it is `±1`
(`TauCeti.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`).

## Main definitions

* `TauCeti.IsNeatLevel Φ φ₀ n 𝔑`: the ideal `𝔑` is a neat level.

## Main results

* `TauCeti.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`: a unit of `Ô_ℚ` that lies in a
  number field `K` inside `𝔸ᶠ[K]` is `±1`.
* `TauCeti.IsFrameFor.eq_of_posDef`: a frame determines its matrix among those positive at one
  embedding.
* `Matrix.PosDef.exists_conj_mem_unitaryGroup`: an isometry of a positive definite form is
  conjugate to a unitary matrix.
* `Matrix.PosDef.mul_star_eq_of_mem_roots`: the eigenvalues `r` of a similitude of a positive
  definite form with multiplier `c` have `r r̄ = c`.
* `TauCeti.IsFrameFor.conjTranspose_mul_mul_eq_smul`: automorphisms of a signed frame are
  similitudes.
* `TauCeti.IsFrameFor.mul_star_eq_of_mem_roots`: their eigenvalues at the embeddings of `Φ` have
  `r r̄ = c`.
* `TauCeti.IsFrameFor.eq_one_of_conj_sub_one_mem_completedIdeal`: an automorphism with `c = 1`
  congruent to `1` modulo an ideal of large norm is `1`.
* `TauCeti.zhatUnitsMap_mem_integralAdeles`: units of `Ô_ℚ` are integral in `𝔸ᶠ[K]`.
* `TauCeti.inv_mem_range_of_smul_star_mul_self_eq`: if `G` is integral and `c G* G = ε·1` with
  `ε ∈ Ô_ℚ^×`, then `c⁻¹` is an integer.
* `TauCeti.isFrameFor_one_of_mem_similitudePrincipalLevel`: elements of `K(𝔑)` are frames for `1`.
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
  places. The rationality of the multiplier is proved with the finite adelic character, and the
  final step reuses `NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  Module TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

/-- `1 / 2` is not an integer. -/
theorem one_half_notMem_range_algebraMap_int : (1 / 2 : ℚ) ∉ (algebraMap ℤ ℚ).range := by
  rintro ⟨k, hk⟩
  have h2 : (2 * k : ℚ) = 1 := by rw [eq_intCast] at hk; rw [hk]; norm_num
  have : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- A rational number `q` such that `q s` is an integer exactly when `s` is, for every rational
`s`, is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_forall_mul_mem_range_iff {q : ℚ}
    (hs : ∀ s : ℚ, q * s ∈ (algebraMap ℤ ℚ).range ↔ s ∈ (algebraMap ℤ ℚ).range) :
    q = 1 ∨ q = -1 := by
  obtain ⟨k, hk⟩ := (hs 1).2 ⟨1, by simp⟩
  have hq0 : q ≠ 0 := fun hq0 ↦
    one_half_notMem_range_algebraMap_int ((hs (1 / 2)).1 ⟨0, by simp [hq0]⟩)
  obtain ⟨m, hm⟩ := (hs q⁻¹).1 ⟨1, by simp [mul_inv_cancel₀ hq0]⟩
  rw [mul_one, eq_intCast] at hk
  rw [eq_intCast] at hm
  have hkm : k * m = 1 := by
    have : (k * m : ℚ) = 1 := by rw [hk, hm, mul_inv_cancel₀ hq0]
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkm with rfl | rfl
  · exact Or.inl (by rw [← hk]; simp)
  · exact Or.inr (by rw [← hk]; simp)

/-- **Units of `Ô_ℚ` in a number field.** If a unit `ε` of the integral finite adeles of `ℚ`,
read in `𝔸ᶠ[K]` (`NumberField.zhatUnitsMap`), is the diagonal image of `b ∈ K`, then `b = 1` or
`b = -1`. -/
theorem eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap {K : Type*} [Field K] [NumberField K]
    {ε : (integralAdeles ℤ ℚ)ˣ} {b : K}
    (h : (zhatUnitsMap K ε : FiniteAdeleRing (𝓞 K) K) = algebraMap K _ b) : b = 1 ∨ b = -1 := by
  set T := Algebra.trace ℚ K
  -- the finite adelic character is unchanged by `ε`, so `Tr (b t) ∈ ℤ ↔ Tr t ∈ ℤ`
  have hb (t : K) : T (b * t) ∈ (algebraMap ℤ ℚ).range ↔ T t ∈ (algebraMap ℤ ℚ).range := by
    rw [← numberFieldTraceChar_apply_eq_one_iff, ← numberFieldTraceChar_apply_eq_one_iff,
      ← finiteAdeleAddChar_algebraMap, ← finiteAdeleAddChar_algebraMap, map_mul, ← h,
      finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff]
  have hT (r : ℚ) (t : K) : T (algebraMap ℚ K r * t) = r * T t := by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have half := one_half_notMem_range_algebraMap_int
  -- `Tr (b ·)` vanishes on the kernel of the trace: otherwise a rational multiple of `t` gives
  -- `Tr (b t) = 1 / 2`
  have hker (t : K) (ht : T t = 0) : T (b * t) = 0 := by
    by_contra hne
    have := (hb (algebraMap ℚ K (2 * T (b * t))⁻¹ * t)).2
      ⟨0, by rw [hT, ht, mul_zero, map_zero]⟩
    have h2 : (2 * T (b * t))⁻¹ * T (b * t) = 1 / 2 := by field_simp
    rw [mul_left_comm, hT, h2] at this
    exact half this
  -- so `Tr (b t) = q Tr t` for `q = Tr (b t₀)`, where `Tr t₀ = 1`
  have hd : (finrank ℚ K : ℚ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  set t₀ : K := algebraMap ℚ K (finrank ℚ K : ℚ)⁻¹
  have ht₀ : T t₀ = 1 := by
    rw [Algebra.trace_algebraMap, nsmul_eq_mul, mul_inv_cancel₀ hd]
  set q := T (b * t₀)
  have hq (t : K) : T (b * t) = q * T t := by
    have h0 := hker (t - algebraMap ℚ K (T t) * t₀) (by rw [map_sub, hT, ht₀, mul_one, sub_self])
    rw [mul_sub, map_sub, mul_left_comm, hT, sub_eq_zero] at h0
    rw [h0, mul_comm]
  -- the trace form is nondegenerate, so `b = q`
  have hbq : b = algebraMap ℚ K q := by
    rw [← sub_eq_zero]
    refine (traceForm_nondegenerate ℚ K).1 _ fun t ↦ ?_
    rw [Algebra.traceForm_apply, sub_mul, map_sub, hq, hT, sub_self]
  -- `q s ∈ ℤ ↔ s ∈ ℤ` for every rational `s`, which forces `q = ±1`
  have hs (s : ℚ) : q * s ∈ (algebraMap ℤ ℚ).range ↔ s ∈ (algebraMap ℤ ℚ).range := by
    have := hb (algebraMap ℚ K s * t₀)
    rwa [mul_left_comm, hT, hq, ht₀, mul_one, hT, ht₀, mul_one, mul_comm s] at this
  rw [hbq]
  rcases eq_one_or_eq_neg_one_of_forall_mul_mem_range_iff hs with h1 | h1 <;> simp [h1]

/-- **An isometry of a positive definite form is conjugate to a unitary matrix**: if `A` is
positive definite and `Yᴴ A Y = A`, then `u⁻¹ Y u` is unitary for some `u ∈ GL_n(ℂ)`. -/
theorem _root_.Matrix.PosDef.exists_conj_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A Y : Matrix n n ℂ} (hA : A.PosDef) (hY : Yᴴ * A * Y = A) :
    ∃ u : GL n ℂ, (↑u⁻¹ : Matrix n n ℂ) * Y * (u : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  let : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  obtain ⟨P, -, hP⟩ := hA.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
  -- the order brings its own decidable equality, which gives the same identity matrix
  replace hP : Pᴴ * A * P = 1 := by convert hP
  -- `P` is invertible with inverse `Pᴴ A`, and `P⁻¹ Y P` is unitary
  refine ⟨⟨P, Pᴴ * A, mul_eq_one_comm.1 hP, hP⟩, ?_⟩
  have hP' : P * (Pᴴ * A) = 1 := mul_eq_one_comm.1 hP
  rw [mem_unitaryGroup_iff']
  -- the inverse of the unit built from `P` is `Pᴴ A`
  change star (Pᴴ * A * Y * P) * (Pᴴ * A * Y * P) = 1
  rw [star_eq_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.1.eq]
  calc Pᴴ * (Yᴴ * (A * P)) * (Pᴴ * A * Y * P)
      = Pᴴ * Yᴴ * A * (P * (Pᴴ * A)) * Y * P := by simp only [Matrix.mul_assoc]
    _ = Pᴴ * (Yᴴ * A * Y) * P := by rw [hP', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hY, hP]

/-- **Eigenvalues of a similitude of a positive definite form**: if `A` is positive definite and
`Yᴴ A Y = c A` for a scalar `c`, then every root `r` of the characteristic polynomial of `Y` has
`r r̄ = c`. -/
theorem _root_.Matrix.PosDef.mul_star_eq_of_mem_roots {n : Type*} [Fintype n] [DecidableEq n]
    {A Y : Matrix n n ℂ} (hA : A.PosDef) {c : ℂ} (hY : Yᴴ * A * Y = c • A) {r : ℂ}
    (hr : r ∈ Y.charpoly.roots) : r * star r = c := by
  -- evaluate the form on an eigenvector `u` for `r`
  obtain ⟨u, hu0, hu⟩ : ∃ u : n → ℂ, u ≠ 0 ∧ Y *ᵥ u = r • u := by
    have hroot : Y.charpoly.IsRoot r := Polynomial.isRoot_of_mem_roots hr
    rw [← charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
    exact hroot.exists_hasEigenvector.imp fun u hu ↦ ⟨hu.2, by simpa using hu.apply_eq_smul⟩
  have hq := (hA.dotProduct_mulVec_pos hu0).ne'
  refine mul_right_cancel₀ hq ?_
  calc r * star r * (star u ⬝ᵥ A *ᵥ u)
      = star (Y *ᵥ u) ⬝ᵥ A *ᵥ (Y *ᵥ u) := by
        rw [hu, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, mul_comm r, mul_assoc]
    _ = star u ⬝ᵥ (Yᴴ * A * Y) *ᵥ u := by
        rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = c * (star u ⬝ᵥ A *ᵥ u) := by rw [hY, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- If `φ(y)` fixes `J` under conjugation, `φ(y) J φ(y)⁻¹ = J`, then `φ(y)` commutes with `J`. -/
theorem commute_map_of_toConjAct_smul_eq {R S n : Type*} [CommRing R] [CommRing S] [Fintype n]
    [DecidableEq n] {φ : R →+* S} {y : GL n R} {J : Matrix n n S}
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map φ y) • J = J) :
    Commute ((y : Matrix n n R).map φ) J := by
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at hyJ
  have h := (GeneralLinearGroup.map φ y).mul_inv_eq_iff_eq_mul.1 hyJ
  simp only [GeneralLinearGroup.val_map_apply] at h
  exact h

section Frames

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

omit [DecidableEq n] in
/-- Every complex embedding of a CM field commutes with conjugation, so it carries `zᴴ β z` to
`φ(z)ᴴ φ(β) φ(z)`. -/
theorem map_conjTranspose_mul_mul (φ : E →+* ℂ) (z β : Matrix n n E) :
    (zᴴ * β * z).map φ = (z.map φ)ᴴ * β.map φ * z.map φ := by
  simp only [Matrix.map_mul, conjTranspose_map φ fun e ↦ by simp [complexEmbedding_complexConj]]

omit [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n] in
/-- A complex embedding carries `(c : E) • β`, for rational `c`, to `(c : ℂ) • φ(β)`. -/
theorem map_ratCast_smul (φ : E →+* ℂ) (c : ℚ) (β : Matrix n n E) :
    ((c : E) • β).map φ = (c : ℂ) • β.map φ := by
  rw [Matrix.map_smul' _ _ _ (map_mul φ), map_ratCast]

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
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul,
      Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
  -- both are positive at `φ` against `J`, as `φ(y)` commutes with `J`
  have hcomm := commute_map_of_toConjAct_smul_eq hyJ
  refine h₁.eq_of_posDef h₂ (φ := φ) (J := J) ?_ ?_
  · rw [map_ratCast_smul, Matrix.smul_mul]
    refine hJ.smul ?_
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_lt_real.2 (by exact_mod_cast hc)
  · rw [map_conjTranspose_mul_mul]
    convert (GeneralLinearGroup.map φ y).isUnit.posDef_star_left_conjugate_iff.2 hJ using 1
    simp only [star_eq_conjTranspose, GeneralLinearGroup.val_map_apply, Matrix.mul_assoc,
      hcomm.eq]

variable {Φ : CMType E} {φ₀ : Φ}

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
  have hsim := congrArg (Matrix.map · (φ : E →+* ℂ))
    (hβ.conjTranspose_mul_mul_eq_smul h₀ hc hy hyJ)
  simp only [map_conjTranspose_mul_mul, map_ratCast_smul] at hsim
  rw [← charpoly_map] at hr
  by_cases h : φ = φ₀
  · -- at `φ₀` the positive form is `φ₀(β) J`, which `φ₀(y)` scales by `c` as it commutes with `J`
    subst h
    refine h₀.mul_star_eq_of_mem_roots ?_ hr
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← (commute_map_of_toConjAct_smul_eq hyJ).eq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsim, Matrix.smul_mul]
  · exact (hφ φ h).mul_star_eq_of_mem_roots hsim hr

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
  have hsim := hβ.conjTranspose_mul_mul_eq_smul (c := 1) h₀ one_pos (by rwa [Rat.cast_one,
    one_smul]) hyJ
  rw [Rat.cast_one, one_smul] at hsim
  -- at every embedding of `Φ`, `y` preserves a positive definite form
  have hΦ (φ : Φ) : ∃ u : GL n ℂ,
      (↑u⁻¹ : Matrix n n ℂ) * (y : Matrix n n E).map (φ : E →+* ℂ) * u ∈ unitaryGroup n ℂ := by
    have hmap := congrArg (Matrix.map · (φ : E →+* ℂ)) hsim
    simp only [map_conjTranspose_mul_mul] at hmap
    by_cases h : φ = φ₀
    · subst h
      refine h₀.exists_conj_mem_unitaryGroup ?_
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← (commute_map_of_toConjAct_smul_eq hyJ).eq,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmap]
    · exact (hφ φ h).exists_conj_mem_unitaryGroup hmap
  -- the other embeddings are the conjugates of those of `Φ`
  have hall (σ : E →+* ℂ) : ∃ u : GL n ℂ,
      (↑u⁻¹ : Matrix n n ℂ) * (y : Matrix n n E).map σ * u ∈ unitaryGroup n ℂ := by
    by_cases hσ : σ ∈ Φ
    · exact hΦ ⟨σ, hσ⟩
    obtain ⟨u, hu⟩ := hΦ ⟨star σ, (Φ.star_mem_iff σ).2 hσ⟩
    set M : Matrix n n ℂ :=
      (↑u⁻¹ : Matrix n n ℂ) * (y : Matrix n n E).map ⇑(star σ : E →+* ℂ) * u
    have hM : star M * M = 1 := mem_unitaryGroup_iff'.1 hu
    refine ⟨GeneralLinearGroup.map (starRingEnd ℂ) u, ?_⟩
    have key : (↑(GeneralLinearGroup.map (starRingEnd ℂ) u)⁻¹ : Matrix n n ℂ) *
        (y : Matrix n n E).map σ * (GeneralLinearGroup.map (starRingEnd ℂ) u : Matrix n n ℂ) =
        M.map (starRingEnd ℂ) := by
      simp [M, ← map_inv, Matrix.map_mul, Matrix.map_map, Function.comp_def, RingHom.star_apply]
    rw [key, mem_unitaryGroup_iff', star_eq_conjTranspose,
      ← conjTranspose_map _ fun _ ↦ by simp, ← Matrix.map_mul,
      ← star_eq_conjTranspose, hM, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Units.ext (by simpa using
    NumberField.eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary hall hI x hx)

end Frames

/-! ### Neat levels -/

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- Units of the integral finite adeles `Ô_ℚ` of `ℚ`, read in `𝔸ᶠ[K]`, are integral. -/
theorem zhatUnitsMap_mem_integralAdeles {K : Type*} [Field K] [NumberField K]
    (ε : (integralAdeles ℤ ℚ)ˣ) :
    (zhatUnitsMap K ε : FiniteAdeleRing (𝓞 K) K) ∈ integralAdeles (𝓞 K) K := by
  rw [coe_zhatUnitsMap, mem_integralAdeles]
  intro w
  rw [finiteAdeleExtension_apply]
  exact HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers ℚ K _ w
    ⟨_, mem_integralAdeles.1 (ε : integralAdeles ℤ ℚ).property (w.under ℤ)⟩

/-- If `G` has integral entries and `c G* G = ε·1` with `c ∈ ℚ` and `ε ∈ Ô_ℚ^×`, then `c⁻¹` is
an integer. -/
theorem inv_mem_range_of_smul_star_mul_self_eq [Nonempty n] {G : Matrix n n 𝔸ᶠ[E]}
    (hG : ∀ i j, G i j ∈ integralAdeles (𝓞 E) E) {c : ℚ}
    {ε : (integralAdeles ℤ ℚ)ˣ}
    (h : algebraMap E 𝔸ᶠ[E] c • (star G * G) = (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) :
    c⁻¹ ∈ (algebraMap ℤ ℚ).range := by
  -- for `c = 0` the conclusion holds as `0⁻¹ = 0`
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by simp⟩
  let i := Classical.arbitrary n
  have hd : algebraMap E 𝔸ᶠ[E] c * (star G * G) i i = zhatUnitsMap E ε := by
    simpa using congr_fun₂ h i i
  have hii : (star G * G) i i ∈ integralAdeles (𝓞 E) E := by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ ↦
      mul_mem (by rw [star_apply]; exact star_mem_integralAdeles_iff.2 (hG k i)) (hG k i)
  -- `c⁻¹ = (G* G)ᵢᵢ ε⁻¹` is integral
  have hcc : algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) * algebraMap E 𝔸ᶠ[E] c = 1 := by
    rw [← map_mul, Rat.cast_inv, inv_mul_cancel₀ (by exact_mod_cast hc), map_one]
  have hc' : algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) = (star G * G) i i * zhatUnitsMap E ε⁻¹ := by
    calc algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E)
        = algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) *
            ((zhatUnitsMap E ε : 𝔸ᶠ[E]) * ↑(zhatUnitsMap E ε)⁻¹) := by
          rw [Units.mul_inv, mul_one]
      _ = _ := by rw [map_inv, ← hd, ← mul_assoc, ← mul_assoc, hcc, one_mul]
  obtain ⟨z, hz⟩ := (algebraMap_mem_integralAdeles_iff _).1
    (by rw [hc']; exact mul_mem hii (zhatUnitsMap_mem_integralAdeles _))
  have hint : IsIntegral ℤ ((c⁻¹ : ℚ) : E) := by
    rw [← hz]
    exact RingOfIntegers.isIntegral_coe z
  exact IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_ratCast_iff.1 hint)

/-- **Elements of the principal level are frames for `1`**: every `g ∈ K(𝔑)` satisfies
`g*g = ε·1` for some `ε ∈ Ô_ℚ^×`. -/
theorem isFrameFor_one_of_mem_similitudePrincipalLevel {𝔑 : Ideal (𝓞 E)} {g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ similitudePrincipalLevel E n 𝔑) : IsFrameFor E 1 g := by
  rw [isFrameFor_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨hGU, hG, hG', -⟩ := mem_similitudePrincipalLevel_iff_forall.1 hg
  obtain ⟨c, hc, ε, h⟩ := mem_unitarySimilitudes_iff.1 hGU
  set G : Matrix n n 𝔸ᶠ[E] := (g : Matrix n n 𝔸ᶠ[E])
  set G' : Matrix n n 𝔸ᶠ[E] := ↑g⁻¹
  have hGG' : G * G' = 1 := g.mul_inv
  have hcc : algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) * algebraMap E 𝔸ᶠ[E] c = 1 := by
    rw [← map_mul, Rat.cast_inv, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), map_one]
  -- conjugating `c G* G = ε·1` by `G' = G⁻¹` gives `c⁻¹ G'* G' = ε⁻¹·1`
  have h₂ : (zhatUnitsMap E ε : 𝔸ᶠ[E]) • (star G' * G') = algebraMap E 𝔸ᶠ[E] c • 1 := by
    have hconj : star G' * (star G * G) * G' = 1 := by
      simp only [Matrix.mul_assoc]
      rw [hGG', Matrix.mul_one, ← star_mul, hGG', star_one]
    calc (zhatUnitsMap E ε : 𝔸ᶠ[E]) • (star G' * G')
        = star G' * ((zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) * G' := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = _ := by rw [← h, Matrix.mul_smul, Matrix.smul_mul, hconj]
  have h' : algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) • (star G' * G') =
      (zhatUnitsMap E ε⁻¹ : 𝔸ᶠ[E]) • 1 := by
    calc algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) • (star G' * G')
        = (algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) * ↑(zhatUnitsMap E ε)⁻¹) •
            ((zhatUnitsMap E ε : 𝔸ᶠ[E]) • (star G' * G')) := by
          rw [smul_smul, mul_assoc, Units.inv_mul, mul_one]
      _ = _ := by rw [h₂, smul_smul, mul_right_comm, hcc, one_mul, map_inv]
  obtain ⟨k, hk⟩ := inv_mem_range_of_smul_star_mul_self_eq hG h
  obtain ⟨m, hm⟩ := inv_mem_range_of_smul_star_mul_self_eq hG' h'
  rw [eq_intCast] at hk hm
  rw [inv_inv] at hm
  have hkm : k * m = 1 := by
    have : (k * m : ℚ) = 1 := by rw [hk, hm, inv_mul_cancel₀ hc.ne']
    exact_mod_cast this
  have hm0 : 0 < m := by
    have h0 := hc
    rw [← hm] at h0
    exact_mod_cast h0
  have hm1 : m = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at hkm) with h1 | h1 <;> omega
  refine ⟨ε, ?_⟩
  rwa [← hm, hm1, Int.cast_one, Rat.cast_one, map_one, one_smul] at h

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

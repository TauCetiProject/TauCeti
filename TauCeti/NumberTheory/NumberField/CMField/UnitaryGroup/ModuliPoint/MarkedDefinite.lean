/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.CountTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ChangeOfSigns.Orbits
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignType
public import TauCeti.LinearAlgebra.Matrix.Charpoly.MarkedReflection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.EllipticSimilitude
import TauCeti.LinearAlgebra.Matrix.Charpoly.SignPolynomial
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Marked and definite sums agree on irreducible classes

Let `E` be a CM field with a CM type `Φ` and base embedding `φ₀ ∈ Φ`, `𝔸_f` its finite adeles, `n`
a finite index set of odd size and `K` a group of unitary similitudes in `GL_n(𝔸_f)`. The count
term (`TauCeti.countTerm`) of a class of marked triples `(xK, y, μ)` asks that `(x, ℓ(y, μ))` be a
signed frame, with `ℓ` the marked reflection of `y` at `μ` for the *marked* count and `ℓ = 1` for
the *definite* one.

When `y` has irreducible characteristic polynomial and `(x⁻¹ y x)⁻¹` is a frame for `ν • 1`, both
conditions are sign types (`Matrix.HasSignType`, `TauCeti.isSignedFrame_iff_hasSignType`): with
the *marked signs* (`TauCeti.markedSigns`), `-1` at the place of `φ₀` at the roots other than the
`μ`-th one and `1` elsewhere, for the marked count, and with all signs `1` for the definite one.
The marked signs have product `1` in odd rank, so the change of signs
(`TauCeti.MarkedTriple.exists_perm_hasSignType_mul_iff`) permutes the classes and matches the
marked terms with the definite ones. Hence, for a weight vanishing on the polynomials that are not
irreducible, the marked and the definite sums agree
(`TauCeti.finsum_countTerm_markedReflection_eq`).

## Main definitions

* `TauCeti.markedSigns φ₀ μ`: the marked signs at the mark `μ`.

## Main results

* `TauCeti.prod_markedSigns`: in odd rank the marked signs have product `1`.
* `TauCeti.aeval_signPolynomial_markedSigns`: their sign polynomials give the marked reflection
  at the place of `φ₀` and `1` elsewhere.
* `TauCeti.isSignedFrame_iff_hasSignType`: signed frames as sign types.
* `TauCeti.finsum_countTerm_markedReflection_eq`: marked and definite sums agree on irreducible
  classes.

## Provenance

Adapted from `New.Variety.reflectionSigns`, `New.Variety.prod_reflectionSigns`,
`New.Variety.ite_eigenReflection_eq`, `New.Variety.isSignedFrame_iff_hasSignType` and
`New.Variety.finsum_markedTerm_eq_of_irreducible` in
`src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` of leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (lineage: grh-lean, https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the function `f` is any function invariant under
conjugation by `K` that vanishes outside the frames of positive rational scalars, in place of an
element of the Hecke algebra, and the weights take values in any semiring.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.InfinitePlace
  Polynomial
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

variable (φ₀) in
open Classical in
/-- The **marked signs** at the mark `μ`: at the place of the base embedding `φ₀` the sign is `-1`
at the roots other than the `μ`-th one, and all other signs are `1`. -/
def markedSigns (μ : n) (w : InfinitePlace E) (i : n) : SignType :=
  if w = InfinitePlace.mk (φ₀ : E →+* ℂ) ∧ i ≠ μ then -1 else 1

omit [NumberField E] [IsCMField E] [Fintype n] in
/-- The marked sign at the mark itself is `1`. -/
@[simp]
theorem markedSigns_self (μ : n) (w : InfinitePlace E) : markedSigns φ₀ μ w μ = 1 := by
  simp [markedSigns]

omit [NumberField E] [IsCMField E] [Fintype n] in
/-- Away from the place of `φ₀` the marked signs are `1`. -/
@[simp]
theorem markedSigns_of_ne_mk {w : InfinitePlace E} (hw : w ≠ InfinitePlace.mk (φ₀ : E →+* ℂ))
    (μ i : n) : markedSigns φ₀ μ w i = 1 := by
  simp [markedSigns, hw]

omit [NumberField E] [IsCMField E] [Fintype n] in
/-- At the place of `φ₀` the marked sign at a root other than the mark is `-1`. -/
@[simp]
theorem markedSigns_mk_of_ne {μ i : n} (hi : i ≠ μ) :
    markedSigns φ₀ μ (InfinitePlace.mk (φ₀ : E →+* ℂ)) i = -1 := by
  simp [markedSigns, hi]

omit [IsCMField E] in
/-- In odd rank the marked signs have product `1`: the sign `-1` occurs `|n| - 1` times. -/
theorem prod_markedSigns (hn : Odd (Fintype.card n)) (μ : n) :
    ∏ w, ∏ i, markedSigns φ₀ μ w i = 1 := by
  classical
  refine Finset.prod_eq_one fun w _ ↦ ?_
  obtain rfl | hw := eq_or_ne w (InfinitePlace.mk (φ₀ : E →+* ℂ))
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ), markedSigns_self, one_mul,
      Finset.prod_congr rfl fun i hi ↦ markedSigns_mk_of_ne (Finset.ne_of_mem_erase hi),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ]
    exact (hn.tsub_odd odd_one).neg_one_pow
  · simp [hw]

omit [NumberField E] [IsCMField E] in
/-- Under a separable image of the characteristic polynomial, the sign polynomial at `φ₀` of the
marked signs at `μ` evaluates at `φ₀ (y)` to the marked reflection of `y` at `μ`. -/
theorem aeval_signPolynomial_markedSigns_mk {y : GL n E}
    (hy : ((y : Matrix n n E).charpoly.map (φ₀ : E →+* ℂ)).Separable) (μ : n) :
    aeval ((y : Matrix n n E).map (φ₀ : E →+* ℂ)) (signPolynomial (φ₀ : E →+* ℂ) (y : Matrix n n E)
      (markedSigns φ₀ μ (InfinitePlace.mk (φ₀ : E →+* ℂ)))) =
      GeneralLinearGroup.markedReflection y φ₀ μ := by
  have hinj := injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy
  rw [GeneralLinearGroup.markedReflection_def, eigenlineReflection_def,
    ← eq_signPolynomial_of_eval_eq hy (Lagrange.degree_interpolate_lt _ hinj.injOn |>.trans_eq
      (by rw [Finset.card_univ])) fun i ↦ ?_]
  rw [Lagrange.eval_interpolate_at_node _ hinj.injOn (Finset.mem_univ i)]
  by_cases hi : i = μ <;> simp [hi]

omit [NumberField E] [IsCMField E] in
open Classical in
/-- Under a separable characteristic polynomial, the sign polynomial of the marked signs at the
place `w`, for the embedding of `Φ` above `w`, evaluates at the image of `y` to the marked
reflection at the place of `φ₀` and to `1` elsewhere. -/
theorem aeval_signPolynomial_markedSigns {y : GL n E}
    (hy : (y : Matrix n n E).charpoly.Separable) (μ : n) (w : InfinitePlace E) :
    aeval ((y : Matrix n n E).map (Φ.embedding w)) (signPolynomial (Φ.embedding w)
      (y : Matrix n n E) (markedSigns φ₀ μ w)) =
      if w = InfinitePlace.mk (φ₀ : E →+* ℂ) then GeneralLinearGroup.markedReflection y φ₀ μ
      else 1 := by
  have : Nonempty n := ⟨μ⟩
  have hsep (φ : E →+* ℂ) : ((y : Matrix n n E).charpoly.map φ).Separable := hy.map
  split_ifs with hw
  · subst hw
    rw [Φ.embedding_mk φ₀.property]
    exact aeval_signPolynomial_markedSigns_mk (hsep _) μ
  · have h1 : markedSigns φ₀ μ w = 1 := funext (markedSigns_of_ne_mk hw μ)
    rw [h1, signPolynomial_one (hsep _), map_one]

open Classical in
/-- **Signed frames as sign types.** Let `y ∈ GL_n(E)` have irreducible characteristic polynomial
and `(x⁻¹ y x)⁻¹` be a frame for `ν • 1` with `ν > 0` rational, and let the sign polynomials of
`ε` evaluate at the image of `y` to `J` at the place of `φ₀` and to `1` elsewhere, with `φ₀ (y)`
fixing `J` under conjugation. Then `(x, J)` is a signed frame iff `(y, x)` has the sign type
`(ε, ν)` with Gram matrix `c • 1` for a unit `c` of `Ô_ℚ`. -/
theorem isSignedFrame_iff_hasSignType {x : GL n 𝔸ᶠ[E]} {y : GL n E} {ν : ℚ}
    (hirr : Irreducible (y : Matrix n n E).charpoly) (hν : 0 < ν)
    (hy : IsFrameFor E ((ν : E) • 1) (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x)⁻¹)
    {J : Matrix n n ℂ} {ε : InfinitePlace E → n → SignType}
    (hJ : ∀ w, aeval ((y : Matrix n n E).map (Φ.embedding w))
      (signPolynomial (Φ.embedding w) (y : Matrix n n E) (ε w)) =
        if w = InfinitePlace.mk (φ₀ : E →+* ℂ) then J else 1)
    (hyJ : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J) :
    IsSignedFrame Φ φ₀ x J ↔ (y : Matrix n n E).HasSignType x Φ ε ν
      {m | ∃ c : (integralAdeles ℤ ℚ)ˣ, m = (zhatUnitsMap E c : 𝔸ᶠ[E]) • 1} := by
  have hemb₀ : Φ.embedding (InfinitePlace.mk (φ₀ : E →+* ℂ)) = φ₀ :=
    Φ.embedding_mk φ₀.property
  rw [isSignedFrame_iff, hasSignType_iff]
  constructor
  · rintro ⟨β, hfr, h0, hφ⟩
    refine ⟨β, ?_, ?_, fun w ↦ ?_⟩
    · rw [isEllipticSimilitude_iff_forall_mem_cmType Φ]
      refine ⟨by exact_mod_cast hν.ne', hirr, hfr.conjTranspose_mul_mul_eq_smul h0 hν hy hyJ,
        fun φ hφΦ r hr ↦ ?_⟩
      rw [mul_comm]
      exact hfr.mul_star_eq_of_mem_roots h0 hφ hν hy hyJ ⟨φ, hφΦ⟩ hr
    · obtain ⟨c, hc⟩ := isFrameFor_iff.1 hfr
      exact ⟨c, hc⟩
    · rw [hJ w]
      split_ifs with hw
      · subst hw
        rw [hemb₀]
        exact h0
      · rw [Matrix.mul_one]
        refine hφ ⟨_, Φ.embedding_mem w⟩ fun h ↦ hw ?_
        rw [← Φ.mk_embedding w]
        exact congrArg (fun φ : Φ ↦ InfinitePlace.mk (φ : E →+* ℂ)) h
  · rintro ⟨β, -, ⟨c, hc⟩, hpos⟩
    refine ⟨β, isFrameFor_iff.2 ⟨c, hc⟩, ?_, fun φ hφ ↦ ?_⟩
    · have h := hpos (InfinitePlace.mk (φ₀ : E →+* ℂ))
      rwa [hJ, ite_eq_left rfl, hemb₀] at h
    · have hne : InfinitePlace.mk (φ : E →+* ℂ) ≠ InfinitePlace.mk (φ₀ : E →+* ℂ) := fun h ↦
        hφ (Subtype.ext ((Φ.embedding_mk φ.property).symm.trans (h ▸ hemb₀)))
      have h := hpos (InfinitePlace.mk (φ : E →+* ℂ))
      rwa [hJ, ite_eq_right hne, Φ.embedding_mk φ.property, Matrix.mul_one] at h

/-- **Marked and definite sums agree on irreducible classes.** Let `|n|` be odd, `K` a group of
unitary similitudes, `f` a function on `GL_n(𝔸_f)` invariant under conjugation by `K` that
vanishes outside the frames of `ν • 1`, `ν > 0` rational, and `ω` a weight vanishing on the
polynomials that are not irreducible. Then the sum over the classes of marked triples of the marked
count terms of `(f, ω)` equals that of the definite count terms: a change of signs of the frame,
of product `1` as `|n|` is odd, matches the classes. -/
theorem finsum_countTerm_markedReflection_eq {R : Type*} [NonUnitalNonAssocSemiring R]
    (hn : Odd (Fintype.card n)) {K : Subgroup (GL n 𝔸ᶠ[E])} (hK : K ≤ unitarySimilitudes E n)
    {f : GL n 𝔸ᶠ[E] → R} (hf : ∀ k ∈ K, ∀ g, f (k⁻¹ * g * k) = f g)
    (hfν : ∀ t, f t ≠ 0 → ∃ ν : ℚ, 0 < ν ∧ IsFrameFor E ((ν : E) • 1) t)
    {ω : E[X] → n → R} (hω : ∀ P : E[X], ¬Irreducible P → ω P = 0) :
    ∑ᶠ c, countTerm Φ φ₀ K (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) f ω c =
      ∑ᶠ c, countTerm Φ φ₀ K (fun _ _ ↦ 1) f ω c := by
  classical
  set ι := GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])
  obtain ⟨e, he⟩ := MarkedTriple.exists_perm_hasSignType_mul_iff (X := GL n 𝔸ᶠ[E] ⧸ K) Φ
    (η := fun μ ↦ markedSigns φ₀ μ) (prod_markedSigns hn)
  have hℓ (z y : GL n E) (μ : n) : GeneralLinearGroup.markedReflection (z * y * z⁻¹) φ₀ μ =
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) •
        GeneralLinearGroup.markedReflection y φ₀ μ :=
    GeneralLinearGroup.markedReflection_conj z y _ μ
  have h1 (g : GL n ℂ) : ConjAct.toConjAct g • (1 : Matrix n n ℂ) = 1 := by
    simp
  refine finsum_eq_of_bijective e e.bijective fun c ↦ ?_
  induction c using Quotient.inductionOn with | h t => ?_
  obtain ⟨q, y, μ⟩ := t
  induction q using QuotientGroup.induction_on with | H x => ?_
  obtain ⟨U, hU_type, hU_comm, hU_move⟩ := he y μ
  rw [hU_move]
  rw [Quotient.mk''_eq_mk, MulAction.Quotient.smul_coe, smul_eq_mul]
  rw [countTerm_mk hK (fun z y μ ↦ hℓ z y μ) hf, countTerm_mk hK (fun _ _ _ ↦ (h1 _).symm) hf]
  have hc : Commute (ι y) U := hU_comm y (Commute.refl y)
  have h_aut : (U * x)⁻¹ * (ι y)⁻¹ * (U * x) = x⁻¹ * (ι y)⁻¹ * x := by
    calc _ = x⁻¹ * (U⁻¹ * ((ι y)⁻¹ * U)) * x := by group
      _ = _ := by rw [hc.inv_left.eq, inv_mul_cancel_left]
  rw [h_aut]
  by_cases h0 : f (x⁻¹ * (ι y)⁻¹ * x) * ω (y : Matrix n n E).charpoly μ = 0
  · rw [h0, ite_self, ite_self]
  have hirr : Irreducible (y : Matrix n n E).charpoly :=
    by_contra fun h ↦ right_ne_zero_of_mul h0 (congrFun (hω _ h) μ)
  obtain ⟨ν, hν, hfr⟩ := hfν _ (left_ne_zero_of_mul h0)
  have hinv (x' : GL n 𝔸ᶠ[E]) : (x'⁻¹ * ι y * x')⁻¹ = x'⁻¹ * (ι y)⁻¹ * x' := by group
  have hfr₁ : IsFrameFor E ((ν : E) • 1) (x⁻¹ * ι y * x)⁻¹ := by rwa [hinv]
  have hfr₂ : IsFrameFor E ((ν : E) • 1) ((U * x)⁻¹ * ι y * (U * x))⁻¹ := by rwa [hinv, h_aut]
  have hyJ : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) •
      GeneralLinearGroup.markedReflection y φ₀ μ = GeneralLinearGroup.markedReflection y φ₀ μ := by
    have h := hℓ y y μ
    rw [mul_inv_cancel_right] at h
    exact h.symm
  have : Nonempty n := ⟨μ⟩
  refine if_congr ?_ rfl rfl
  rw [isSignedFrame_iff_hasSignType hirr hν hfr₁
      (fun w ↦ aeval_signPolynomial_markedSigns hirr.separable μ w) hyJ,
    isSignedFrame_iff_hasSignType (ε := 1) hirr hν hfr₂ (fun w ↦ by
      rw [Pi.one_apply, signPolynomial_one (hirr.separable.map), map_one, ite_self]) (h1 _)]
  simpa only [one_mul] using hU_type ν 1 _ x

end TauCeti

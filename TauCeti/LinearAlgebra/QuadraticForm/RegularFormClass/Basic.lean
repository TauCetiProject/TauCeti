/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# Isometry classes of regular quadratic forms

Over a field in which `2` is invertible, every nondegenerate quadratic form on a
finite-dimensional space is isometric to a weighted sum of squares whose weights are units. This
file turns that diagonalization into a carrier for the isometry classes themselves: a *diagonal
presentation* is a rank `n` together with a tuple `w : Fin n → Kˣ`, presenting the form
`⟨w 0, …, w (n - 1)⟩`, and `TauCeti.RegularFormClass K` is the quotient of the presentations by
isometry of the forms they present.

Presenting classes by tuples of units, rather than by quotienting quadratic forms on arbitrary
finite-dimensional spaces, keeps the carrier in a single universe and makes the type a plain
`Quotient` of a sigma type. Mathlib's `QuadraticMap.Equivalent` already compares forms living on
different spaces, so nothing is lost: two regular forms are isometric exactly when their classes
agree, and only presentations of equal rank are ever related.

Concatenating weight tuples presents the orthogonal sum of the presented forms, which makes the
classes an additive commutative monoid whose zero is the class of the empty presentation and whose
rank is additive.

## Main definitions

* `TauCeti.RegularFormPresentation`: a rank together with a tuple of unit weights.
* `TauCeti.presentedForm`: the weighted sum of squares a presentation stands for.
* `TauCeti.RegularFormClass`: isometry classes of regular finite-dimensional quadratic forms.
* `TauCeti.RegularFormClass.rank`: the common rank of the presentations in a class.
* `TauCeti.RegularFormPresentation.append`: concatenation of presentations.
* `TauCeti.formClass`: the class of a regular form on a finite-dimensional space.

## Main results

* `TauCeti.RegularFormPresentation.ext`: presentations with the same rank and weights agree.
* `TauCeti.polar_presentedForm` and `TauCeti.presentedForm_apply_sub_apply`: the polar form of a
  presented form and the difference of two of its values, as weighted sums over the coordinates.
* `TauCeti.presentedForm_apply_single`: a presented form takes the value `w i` at the `i`-th
  coordinate vector.
* `TauCeti.presentedForm_add_of_two_eq_zero`: in characteristic two, a presented form is additive.
* `TauCeti.presentedForm_eq_pi`: a presented form is the orthogonal sum of its rank-one summands.
* `TauCeti.nondegenerate_presentedForm`: a presented form is nondegenerate.
* `QuadraticForm.orthogonalPairIsometryEquiv`: two orthogonal anisotropic vectors identify their
  span with the corresponding diagonal plane.
* `TauCeti.exists_presentedForm_equivalent`: every regular form has a diagonal presentation.
* `TauCeti.formClass_mk`: the class of a form is computed by any of its diagonalizations.
* `TauCeti.formClass_eq_iff`: two regular forms are isometric exactly when their classes agree.
* `TauCeti.formClass_eq_zero_iff`: a regular form has zero class exactly when its space has
  dimension zero.
* `TauCeti.formClass_lift_radical_eq_of_equivalent`: equivalent forms have equal regular quotient
  classes.
* `TauCeti.formClass_lift_radical_eq`: a zero-plus-regular splitting computes the regular quotient
  class.
* `TauCeti.RegularFormPresentation.prod_append`: concatenation multiplies the weight products.
* `TauCeti.presentedFormAppendIsometryEquiv`: concatenating weights presents the orthogonal sum.
* `TauCeti.presentedFormConsIsometryEquiv`: peeling the first weight off presents the form as a
  line orthogonal to the presentation of the remaining weights.
* `TauCeti.presentedForm_tail_isRepresentedBy`: the tail of a diagonal presentation is
  represented by the full form.
* `QuadraticMap.IsRepresentedBy.exists_formClass_eq_add`: a represented regular form splits off
  as a summand of the class.
* `TauCeti.formClass_prod`: the class of an orthogonal product is the sum of the classes.
* `QuadraticForm.formClass_restrict_add_formClass_restrict_orthogonal`: a regular subspace
  splits the class of a regular space as its own class plus the class of its orthogonal
  complement.
* `QuadraticForm.formClass_eq_mk_rankOne_add`: a vector of nonzero value splits off its line
  `⟨Q v⟩`.
* `TauCeti.RegularFormClass.mk_succ_eq_mk_rankOne_add`: the class of a presentation of positive
  rank is the rank-one class of its first weight plus the class of the remaining weights.
* `TauCeti.RegularFormClass.mk_rankOne_inv`: `⟨a⁻¹⟩ ≅ ⟨a⟩`.
* `TauCeti.RegularFormClass.mk_const`: the form `⟨a, …, a⟩` of rank `n` is `n • ⟨a⟩`.
* `TauCeti.RegularFormClass.mk_snoc_const`: the form `⟨a, …, a, b⟩` with `n` copies of `a` is
  `n • ⟨a⟩ + ⟨b⟩`.
* `TauCeti.RegularFormClass.mk_binary`: the binary form `⟨a, b⟩` is `⟨a⟩ + ⟨b⟩`.
* `TauCeti.RegularFormClass.mem_unitValueSet_of_mk_add_mk_eq`: if `⟨a⟩ + ⟨b⟩ = ⟨c⟩ + ⟨d⟩`, then
  `⟨c, d⟩` represents `a`.
* `TauCeti.RegularFormClass.induction_on_rankOne`: every class is a sum of rank-one classes.
* `TauCeti.RegularFormClass.exists_eq_add_mk_rankOne` and
  `TauCeti.RegularFormClass.exists_eq_mk_binary_add`: a class of positive rank splits off a line,
  and one of rank at least two splits off a binary plane.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter I §2 and §5.
-/

public section

open QuadraticMap QuadraticForm

namespace TauCeti

universe u v w

variable {K : Type u} [Field K]

/-! ### Diagonal presentations -/

/-- A diagonal presentation: a rank `n` together with a tuple of units, read as the diagonal
form `⟨w 0, …, w (n - 1)⟩`. The presented form is regular when `2` is invertible in `K`
(`TauCeti.nondegenerate_presentedForm`); in characteristic two its polar form vanishes, so it need
not be nondegenerate. -/
abbrev RegularFormPresentation (K : Type u) [Field K] : Type u := Σ n : ℕ, Fin n → Kˣ

/-- Two presentations agree as soon as they have the same rank and, at every index read through
that identification, the same weight. -/
-- `iff := false`: the rank hypothesis occurs in the type of the weight hypothesis, so the
-- attribute cannot generate the `ext_iff` companion.
@[ext (iff := false)]
theorem RegularFormPresentation.ext {p q : RegularFormPresentation K} (hrank : p.1 = q.1)
    (hweight : ∀ i : Fin p.1, p.2 i = q.2 (Fin.cast hrank i)) : p = q := by
  refine Sigma.ext hrank (Function.hfunext (congrArg Fin hrank) fun i j hij => ?_)
  have hj : j = Fin.cast hrank i := Fin.ext ((Fin.heq_ext_iff hrank).mp hij).symm
  exact heq_of_eq (hj ▸ hweight i)

/-- The form presented by `(n, w)`, namely the weighted sum of squares with weights `w`. -/
def presentedForm (p : RegularFormPresentation K) : QuadraticForm K (Fin p.1 → K) :=
  weightedSumSquares K fun i => ((p.2 i : K))

/-- The presented form evaluates as the weighted sum of the squares of the coordinates. -/
@[simp]
theorem presentedForm_apply (p : RegularFormPresentation K) (x : Fin p.1 → K) :
    presentedForm p x = ∑ i, (p.2 i : K) * (x i * x i) := by
  simp [presentedForm, weightedSumSquares_apply]

/-- The polar form of the form presented by `(n, w)` is `∑ i, 2 * w i * u i * v i`. -/
@[simp]
theorem polar_presentedForm (p : RegularFormPresentation K) (u v : Fin p.1 → K) :
    polar (presentedForm p) u v = ∑ i, 2 * (p.2 i : K) * u i * v i := by
  simp only [presentedForm, polar_weightedSumSquares, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The value at `u` minus the value at `v` of the form presented by `(n, w)` is
`∑ i, w i * (u i ^ 2 - v i ^ 2)`. -/
theorem presentedForm_apply_sub_apply (p : RegularFormPresentation K) (u v : Fin p.1 → K) :
    presentedForm p u - presentedForm p v = ∑ i, (p.2 i : K) * (u i ^ 2 - v i ^ 2) := by
  simp only [presentedForm, weightedSumSquares_apply_sub_apply, smul_eq_mul]

/-- The form presented by `(n, w)` takes the value `w i` at the `i`-th coordinate vector. -/
theorem presentedForm_apply_single (p : RegularFormPresentation K) (i : Fin p.1) :
    presentedForm p (Pi.single i 1) = p.2 i := by
  rw [presentedForm, weightedSumSquares_apply_single, smul_eq_mul, mul_one, mul_one]

/-- In characteristic two, a presented form is additive. -/
theorem presentedForm_add_of_two_eq_zero (h2 : (2 : K) = 0) (p : RegularFormPresentation K)
    (u v : Fin p.1 → K) : presentedForm p (u + v) = presentedForm p u + presentedForm p v := by
  rw [QuadraticMap.map_add (presentedForm p), polar_presentedForm, add_eq_left]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [h2, zero_mul, zero_mul, zero_mul]

/-- In characteristic two, the value of a presented form at `u - v` is the sum of its values at
`u` and at `v`. -/
theorem presentedForm_sub_of_two_eq_zero (h2 : (2 : K) = 0) (p : RegularFormPresentation K)
    (u v : Fin p.1 → K) : presentedForm p (u - v) = presentedForm p u + presentedForm p v := by
  rw [sub_eq_add_neg, presentedForm_add_of_two_eq_zero h2, QuadraticMap.map_neg]

/-- The form presented by `(n, w)` is the orthogonal sum of the forms `w i • sq` on `K`, where
`sq x = x * x`. -/
theorem presentedForm_eq_pi (p : RegularFormPresentation K) :
    presentedForm p = QuadraticMap.pi fun i ↦ (p.2 i : K) • QuadraticMap.sq := by
  rw [presentedForm, weightedSumSquares_eq_pi]

/-- The presented form is Mathlib's weighted sum of squares taken with the `Kˣ`-action, which is
the shape produced by `QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate'`. -/
theorem presentedForm_eq_weightedSumSquares (p : RegularFormPresentation K) :
    presentedForm p = weightedSumSquares K p.2 := by
  ext x
  simp [presentedForm, weightedSumSquares_apply, Units.smul_def]

/-- A presented form is the scalar-coefficient weighted sum of squares obtained by coercing its
unit weights to the base field. -/
theorem presentedForm_eq_weightedSumSquares_coe {n : ℕ} (w : Fin n → Kˣ) :
    presentedForm ⟨n, w⟩ = weightedSumSquares K (fun i ↦ (w i : K)) := by
  rw [presentedForm_eq_weightedSumSquares]
  ext x
  simp only [weightedSumSquares_apply, Units.smul_def, smul_eq_mul]

/-- A binary presented form `⟨w₀, w₁⟩` is the weighted sum of squares with the two coerced weights
`w₀`, `w₁`, which is the shape in which the binary value and classification criteria are stated. -/
theorem presentedForm_two (w : Fin 2 → Kˣ) :
    presentedForm ⟨2, w⟩ = weightedSumSquares K ![(w 0 : K), (w 1 : K)] := by
  rw [presentedForm_eq_weightedSumSquares_coe]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A presented form is regular: all its weights are units, so its radical vanishes. -/
theorem nondegenerate_presentedForm [Invertible (2 : K)] (p : RegularFormPresentation K) :
    (presentedForm p).Nondegenerate := by
  have h2 : NeZero (2 : K) := ⟨(isUnit_of_invertible (2 : K)).ne_zero⟩
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, presentedForm,
    QuadraticForm.radical_weightedSumSquares, Submodule.eq_bot_iff]
  intro v hv
  rw [Pi.mem_spanSubset_iff] at hv
  funext i
  exact hv i (by simp [Units.ne_zero])

/-- Two orthogonal anisotropic vectors span a copy of the diagonal plane `⟨Q x, Q y⟩`. -/
noncomputable def _root_.QuadraticForm.orthogonalPairIsometryEquiv
    {V : Type v} [AddCommGroup V] [Module K V] [Invertible (2 : K)]
    (Q : QuadraticForm K V) {x y : V} (a b : Kˣ) (hx : Q x = a) (hy : Q y = b)
    (hxy : polar Q x y = 0) :
    (presentedForm ⟨2, ![a, b]⟩).IsometryEquiv
      (Q.restrict (LinearMap.range (Fintype.linearCombination K ![x, y]))) where
  toLinearEquiv := LinearEquiv.ofInjective _ <| by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    have hc0 := congrArg (polar Q x) hc
    have hc1 := congrArg (polar Q y) hc
    simp only [polar_add_right, polar_smul_right, polar_self, polar_comm Q y x, hxy, hx, hy,
      polar_zero_right, smul_eq_mul, mul_zero, add_zero, zero_add] at hc0 hc1
    ext i
    fin_cases i
    · simpa [h2, a.ne_zero] using hc0
    · simpa [h2, b.ne_zero] using hc1
  map_app' c := by
    -- Unfold the restriction and the range equivalence, so that the goal is about `Q` applied to
    -- the linear combination `c 0 • x + c 1 • y` itself.
    simp only [QuadraticMap.restrict_apply, LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofInjective_apply]
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, QuadraticMap.map_add, QuadraticMap.map_smul,
      polar_smul_left, polar_smul_right, hxy, hx, hy, smul_eq_mul]
    rw [presentedForm_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

/-! ### The carrier -/

/-- Two presentations are related when the forms they present are isometric. Mathlib's
`QuadraticMap.Equivalent` already compares forms on different spaces, so presentations of
different ranks may be compared; `TauCeti.fst_eq_of_presentedForm_equivalent` shows that only
presentations of equal rank are ever related. -/
instance regularFormSetoid (K : Type u) [Field K] : Setoid (RegularFormPresentation K) where
  r p q := (presentedForm p).Equivalent (presentedForm q)
  iseqv :=
    { refl := fun p => QuadraticMap.Equivalent.refl (presentedForm p)
      symm := fun h => h.symm
      trans := fun h h' => h.trans h' }

/-- The relation defining the setoid, unfolded. -/
@[simp]
theorem regularFormSetoid_iff {p q : RegularFormPresentation K} :
    p ≈ q ↔ (presentedForm p).Equivalent (presentedForm q) := Iff.rfl

/-- Isometry classes of diagonal presentations. When `2` is invertible in `K` every presented
form is regular and every regular form on a finite-dimensional space is presented, so this is
exactly the set of isometry classes of regular finite-dimensional quadratic forms; over a field
of characteristic two it is only the quotient of the diagonal presentations by isometry. -/
abbrev RegularFormClass (K : Type u) [Field K] : Type u := Quotient (regularFormSetoid K)

/-- Two presentations have the same class exactly when they present isometric forms. -/
@[simp]
theorem RegularFormClass.mk_eq_mk_iff {p q : RegularFormPresentation K} :
    Quotient.mk (regularFormSetoid K) p = Quotient.mk (regularFormSetoid K) q ↔
      (presentedForm p).Equivalent (presentedForm q) :=
  Quotient.eq

/-- Isometric presented forms have the same number of weights, because an isometry is in
particular a linear equivalence of the underlying coordinate spaces. -/
theorem fst_eq_of_presentedForm_equivalent {p q : RegularFormPresentation K}
    (h : (presentedForm p).Equivalent (presentedForm q)) : p.1 = q.1 := by
  obtain ⟨e⟩ := h
  simpa using e.toLinearEquiv.finrank_eq

/-- The rank of an isometry class. -/
def RegularFormClass.rank : RegularFormClass K → ℕ :=
  Quotient.lift Sigma.fst fun _ _ h => fst_eq_of_presentedForm_equivalent h

/-- The rank of the class of a presentation is the length of its weight tuple. -/
@[simp]
theorem RegularFormClass.rank_mk (p : RegularFormPresentation K) :
    RegularFormClass.rank (Quotient.mk (regularFormSetoid K) p) = p.1 := (rfl)

/-- **A rank-one class is the class of its inverse weight**: `⟨a⁻¹⟩ ≅ ⟨a⟩`, since `a⁻¹` and `a`
differ by the square `a⁻¹ * a⁻¹`. The isometry is multiplication by `a⁻¹`, so this holds in every
characteristic. -/
@[simp]
theorem RegularFormClass.mk_rankOne_inv (a : Kˣ) :
    Quotient.mk (regularFormSetoid K) (⟨1, fun _ => a⁻¹⟩ : RegularFormPresentation K) =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ := by
  rw [RegularFormClass.mk_eq_mk_iff, presentedForm_eq_weightedSumSquares_coe,
    presentedForm_eq_weightedSumSquares_coe]
  exact ⟨QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares (fun _ => a⁻¹)
    fun _ => by simp [pow_two]⟩

/-! ### The orthogonal sum -/

/-- The orthogonal sum of two diagonal presentations, obtained by concatenating the two weight
tuples. -/
def RegularFormPresentation.append (p q : RegularFormPresentation K) :
    RegularFormPresentation K :=
  ⟨p.1 + q.1, Fin.append p.2 q.2⟩

/-- Concatenation adds the two ranks. -/
@[simp]
theorem RegularFormPresentation.fst_append (p q : RegularFormPresentation K) :
    (RegularFormPresentation.append p q).1 = p.1 + q.1 := (rfl)

/-- Concatenation restricts to the first tuple on the initial coordinates. -/
@[simp]
theorem RegularFormPresentation.append_apply_castAdd (p q : RegularFormPresentation K)
    (i : Fin p.1) :
    (RegularFormPresentation.append p q).2
      (Fin.cast (RegularFormPresentation.fst_append p q).symm (Fin.castAdd q.1 i)) = p.2 i := by
  simp [RegularFormPresentation.append]

/-- Concatenation restricts to the second tuple on the final coordinates. -/
@[simp]
theorem RegularFormPresentation.append_apply_natAdd (p q : RegularFormPresentation K)
    (j : Fin q.1) :
    (RegularFormPresentation.append p q).2
      (Fin.cast (RegularFormPresentation.fst_append p q).symm (Fin.natAdd p.1 j)) = q.2 j := by
  simp [RegularFormPresentation.append]

-- `append` is opaque to importing modules; this equation lets them rewrite a full presentation.
/-- Appending presentations concatenates their weight tuples. -/
theorem RegularFormPresentation.append_def (p q : RegularFormPresentation K) :
    p.append q = ⟨p.1 + q.1, Fin.append p.2 q.2⟩ := by
  let hfst := RegularFormPresentation.fst_append p q
  have hw : (p.append q).2 ∘ Fin.cast hfst.symm = Fin.append p.2 q.2 := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro k
      simpa only [Function.comp_apply, Fin.append_left] using
        RegularFormPresentation.append_apply_castAdd p q k
    · intro k
      simpa only [Function.comp_apply, Fin.append_right] using
        RegularFormPresentation.append_apply_natAdd p q k
  apply RegularFormPresentation.ext hfst
  intro i
  let j := Fin.cast hfst i
  have hi : i = Fin.cast hfst.symm j := Fin.ext rfl
  rw [hi]
  exact congrFun hw j

/-- The weight product of a concatenation is the product of the two weight products. -/
theorem RegularFormPresentation.prod_append (p q : RegularFormPresentation K) :
    (∏ i, (RegularFormPresentation.append p q).2 i) = (∏ i, p.2 i) * ∏ j, q.2 j := by
  have h := Fin.prod_univ_add (M := Kˣ)
    (f := fun i : Fin (p.1 + q.1) =>
      (RegularFormPresentation.append p q).2
        (Fin.cast (RegularFormPresentation.fst_append p q).symm i))
  simp only [RegularFormPresentation.append_apply_castAdd,
    RegularFormPresentation.append_apply_natAdd] at h
  exact h

/-- The value of an orthogonal product on the two halves of a concatenated coordinate vector. -/
private theorem prod_apply_split {m n : ℕ} (w : Fin m → Kˣ) (v : Fin n → Kˣ)
    (x : Fin (m + n) → K) :
    ((presentedForm ⟨m, w⟩).prod (presentedForm ⟨n, v⟩))
        (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j)) =
      presentedForm ⟨m + n, Fin.append w v⟩ x := by
  rw [QuadraticMap.prod_apply, presentedForm_apply, presentedForm_apply, presentedForm_apply,
    Fin.sum_univ_add]
  simp

/-- Concatenating the weight tuples presents the orthogonal sum of the two presented forms. -/
def presentedFormAppendIsometryEquiv (p q : RegularFormPresentation K) :
    (presentedForm (RegularFormPresentation.append p q)).IsometryEquiv
      ((presentedForm p).prod (presentedForm q)) where
  toLinearEquiv :=
    (LinearEquiv.funCongrLeft K K (finSumFinEquiv (m := p.1) (n := q.1))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin p.1) (Fin q.1) K K)
  map_app' x := prod_apply_split p.2 q.2 x

/-- The forward map of `TauCeti.presentedFormAppendIsometryEquiv` splits the coordinates into
the two concatenated halves. -/
@[simp]
theorem presentedFormAppendIsometryEquiv_apply (p q : RegularFormPresentation K)
    (x : Fin (RegularFormPresentation.append p q).1 → K) :
    presentedFormAppendIsometryEquiv p q x =
      (fun i => x (Fin.cast (RegularFormPresentation.fst_append p q).symm
        (Fin.castAdd q.1 i)),
       fun j => x (Fin.cast (RegularFormPresentation.fst_append p q).symm
        (Fin.natAdd p.1 j))) := by
  rcases p with ⟨m, w⟩
  rcases q with ⟨n, v⟩
  simp only [RegularFormPresentation.append] at x ⊢
  -- Expose the composite linear equivalence so its coordinate projections can be computed.
  change ((LinearEquiv.funCongrLeft K K finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) K K)) x = _
  ext <;> rfl

/-- The inverse map of `TauCeti.presentedFormAppendIsometryEquiv` concatenates the two coordinate
tuples. -/
@[simp]
theorem presentedFormAppendIsometryEquiv_symm_apply (p q : RegularFormPresentation K)
    (x : (Fin p.1 → K) × (Fin q.1 → K)) :
    (presentedFormAppendIsometryEquiv p q).invFun x =
      Fin.append x.1 x.2 ∘ Fin.cast (RegularFormPresentation.fst_append p q) := by
  rcases p with ⟨m, w⟩
  rcases q with ⟨n, v⟩
  simp only [RegularFormPresentation.append] at x ⊢
  rcases x with ⟨x, y⟩
  -- Expose the inverse composite linear equivalence so its coordinate projections can be computed.
  change (((LinearEquiv.funCongrLeft K K finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) K K)).symm (x, y)) = _
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [LinearEquiv.trans_symm, LinearEquiv.funCongrLeft_symm,
      LinearEquiv.funCongrLeft_apply]

/-- The form presented by a concatenation is isometric to the orthogonal sum of the two
presented forms. -/
theorem equivalent_presentedForm_append_prod (p q : RegularFormPresentation K) :
    (presentedForm (RegularFormPresentation.append p q)).Equivalent
      ((presentedForm p).prod (presentedForm q)) :=
  ⟨presentedFormAppendIsometryEquiv p q⟩

/-- A presentation of rank `m + n` is the concatenation of its first `m` and its last `n`
weights. -/
theorem RegularFormPresentation.append_castAdd_natAdd {m n : ℕ} (w : Fin (m + n) → Kˣ) :
    RegularFormPresentation.append ⟨m, fun i => w (Fin.castAdd n i)⟩
      ⟨n, fun i => w (Fin.natAdd m i)⟩ = ⟨m + n, w⟩ := by
  rw [RegularFormPresentation.append_def, Fin.append_castAdd_natAdd]

/-- The form presented by `m + n` weights is isometric to the orthogonal sum of the forms
presented by its first `m` and by its last `n` weights. -/
theorem equivalent_presentedForm_prod_castAdd_natAdd {m n : ℕ} (w : Fin (m + n) → Kˣ) :
    (presentedForm ⟨m + n, w⟩).Equivalent
      ((presentedForm ⟨m, fun i => w (Fin.castAdd n i)⟩).prod
        (presentedForm ⟨n, fun i => w (Fin.natAdd m i)⟩)) := by
  rw [← RegularFormPresentation.append_castAdd_natAdd]
  exact equivalent_presentedForm_append_prod _ _

/-- Peeling the first weight off a presentation of positive rank exhibits the presented form as
the orthogonal sum of the line `⟨w 0⟩` and the presentation of the remaining weights:
`⟨w 0⟩ ⊥ ⟨w 1, …, w n⟩ ≅ ⟨w 0, …, w n⟩`. The first factor is carried by `K` itself rather than by
`Fin 1 → K`, which is what makes it a line spanned by `1`. -/
def presentedFormConsIsometryEquiv {n : ℕ} (w : Fin (n + 1) → Kˣ) :
    (((w 0 : K) • (QuadraticMap.sq : QuadraticForm K K)).prod
        (presentedForm ⟨n, fun i => w i.succ⟩)).IsometryEquiv (presentedForm ⟨n + 1, w⟩) where
  toLinearEquiv := Fin.consLinearEquiv K fun _ : Fin (n + 1) => K
  map_app' x := by
    -- `presentedForm_apply` does not fire under `simp` here: the rank of the presentation appears
    -- in the type of `x`, so the rewrite has to be directed by hand.
    rw [presentedForm_apply, QuadraticMap.prod_apply, presentedForm_apply, Fin.sum_univ_succ]
    simp

/-- The tail of a diagonal presentation is represented by the full presented form. -/
theorem presentedForm_tail_isRepresentedBy {n : ℕ} (w : Fin (n + 1) → Kˣ) :
    (presentedForm ⟨n, fun i ↦ w i.succ⟩).IsRepresentedBy
      (presentedForm ⟨n + 1, w⟩) :=
  (QuadraticMap.isRepresentedBy_prod_right _ _).trans
    (QuadraticMap.Equivalent.isRepresentedBy ⟨presentedFormConsIsometryEquiv w⟩)

/-- A diagonal form `⟨w₀, w₁, …, wₙ⟩` is isotropic exactly when `⟨w₁, …, wₙ⟩` represents
`-w₀`. -/
theorem not_anisotropic_presentedForm_succ_iff [Invertible (2 : K)] {n : ℕ}
    (w : Fin (n + 1) → Kˣ) :
    ¬(presentedForm ⟨n + 1, w⟩).Anisotropic ↔
      -w 0 ∈ unitValueSet (presentedForm ⟨n, fun i ↦ w i.succ⟩) := by
  rw [mem_unitValueSet_iff_not_anisotropic_prod _ (nondegenerate_presentedForm _),
    ← QuadraticMap.Equivalent.anisotropic_iff ⟨presentedFormConsIsometryEquiv w⟩,
    ← QuadraticMap.Equivalent.anisotropic_iff ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩]
  simp

/-- A diagonal form `⟨w₀, w₁, w₂, …⟩` of rank `2 + n` with `n ≠ 0` is isotropic exactly when some
unit value `x` of its binary head `⟨w₀, w₁⟩` has `-x` a value of its tail `⟨w₂, …⟩`. The head is
stated as a weighted sum of squares, the shape in which the binary value criteria are stated. -/
theorem not_anisotropic_presentedForm_two_add_iff [Invertible (2 : K)] {n : ℕ} [NeZero n]
    (w : Fin (2 + n) → Kˣ) :
    ¬(presentedForm ⟨2 + n, w⟩).Anisotropic ↔
      ∃ x : Kˣ, x ∈ unitValueSet (weightedSumSquares K ![(w 0 : K), (w 1 : K)]) ∧
        -x ∈ unitValueSet (presentedForm ⟨n, fun i ↦ w (Fin.natAdd 2 i)⟩) := by
  have hfirst : presentedForm ⟨2, fun i ↦ w (Fin.castAdd n i)⟩ =
      weightedSumSquares K ![(w 0 : K), (w 1 : K)] := by
    have h0 : Fin.castAdd n (0 : Fin 2) = 0 := Fin.ext (by simp)
    have h1 : Fin.castAdd n (1 : Fin 2) = 1 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + n)])
    rw [presentedForm_two, h0, h1]
  have hw0 : w 0 ∈ unitValueSet (presentedForm ⟨2, fun i ↦ w (Fin.castAdd n i)⟩) := by
    rw [hfirst]
    exact mem_unitValueSet_binary_left _ _
  rw [(equivalent_presentedForm_prod_castAdd_natAdd w).anisotropic_iff,
    QuadraticMap.not_anisotropic_prod_iff_exists_mem_unitValueSet_neg_mem
      (nondegenerate_presentedForm _).radical_eq_bot (nondegenerate_presentedForm _).radical_eq_bot
      ⟨w 0, hw0⟩, hfirst]

private theorem presentedFormConsIsometryEquiv_toLinearEquiv {n : ℕ} (w : Fin (n + 1) → Kˣ) :
    (presentedFormConsIsometryEquiv w).toLinearEquiv =
      Fin.consLinearEquiv K (fun _ : Fin (n + 1) ↦ K) := rfl

/-- The forward map of `TauCeti.presentedFormConsIsometryEquiv` prepends the line coordinate. -/
@[simp]
theorem presentedFormConsIsometryEquiv_apply {n : ℕ} (w : Fin (n + 1) → Kˣ)
    (x : K × (Fin n → K)) :
    presentedFormConsIsometryEquiv w x = Fin.cons x.1 x.2 := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv, presentedFormConsIsometryEquiv_toLinearEquiv]
  ext i
  exact Fin.consLinearEquiv_apply K (fun _ : Fin (n + 1) ↦ K) x i

/-- The inverse map of `TauCeti.presentedFormConsIsometryEquiv` separates the first coordinate
from the remaining coordinates. -/
@[simp]
theorem presentedFormConsIsometryEquiv_symm_apply {n : ℕ} (w : Fin (n + 1) → Kˣ)
    (x : Fin (n + 1) → K) :
    (presentedFormConsIsometryEquiv w).symm x = (x 0, Fin.tail x) := by
  rw [QuadraticMap.IsometryEquiv.symm_apply_eq, presentedFormConsIsometryEquiv_apply,
    Fin.cons_self_tail]

/-- Concatenation of presentations respects isometry in each argument. -/
theorem presentedForm_append_congr {p p' q q' : RegularFormPresentation K}
    (hp : (presentedForm p).Equivalent (presentedForm p'))
    (hq : (presentedForm q).Equivalent (presentedForm q')) :
    (presentedForm (RegularFormPresentation.append p q)).Equivalent
      (presentedForm (RegularFormPresentation.append p' q')) :=
  (equivalent_presentedForm_append_prod p q).trans
    ((hp.prod hq).trans (equivalent_presentedForm_append_prod p' q').symm)

/-- Concatenation of presentations is commutative up to isometry. -/
theorem presentedForm_append_comm (p q : RegularFormPresentation K) :
    (presentedForm (RegularFormPresentation.append p q)).Equivalent
      (presentedForm (RegularFormPresentation.append q p)) := by
  have h : ((presentedForm p).prod (presentedForm q)).Equivalent
      ((presentedForm q).prod (presentedForm p)) :=
    ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩
  exact ((equivalent_presentedForm_append_prod p q).trans h).trans
    (equivalent_presentedForm_append_prod q p).symm

/-- Concatenation of presentations is associative up to isometry. -/
theorem presentedForm_append_assoc (p q r : RegularFormPresentation K) :
    (presentedForm (RegularFormPresentation.append
        (RegularFormPresentation.append p q) r)).Equivalent
      (presentedForm (RegularFormPresentation.append p
        (RegularFormPresentation.append q r))) := by
  have h₁ : ((presentedForm (RegularFormPresentation.append p q)).prod
      (presentedForm r)).Equivalent
      (((presentedForm p).prod (presentedForm q)).prod (presentedForm r)) :=
    (equivalent_presentedForm_append_prod p q).prod (QuadraticMap.Equivalent.refl _)
  have h₂ : (((presentedForm p).prod (presentedForm q)).prod (presentedForm r)).Equivalent
      ((presentedForm p).prod ((presentedForm q).prod (presentedForm r))) :=
    ⟨QuadraticMap.IsometryEquiv.prodAssoc _ _ _⟩
  have h₃ : ((presentedForm p).prod ((presentedForm q).prod (presentedForm r))).Equivalent
      ((presentedForm p).prod (presentedForm (RegularFormPresentation.append q r))) :=
    (QuadraticMap.Equivalent.refl _).prod (equivalent_presentedForm_append_prod q r).symm
  exact ((((equivalent_presentedForm_append_prod _ r).trans h₁).trans h₂).trans h₃).trans
    (equivalent_presentedForm_append_prod p (RegularFormPresentation.append q r)).symm

/-- Prepending an empty presentation does not change the form up to isometry. -/
theorem presentedForm_nil_append (w : Fin 0 → Kˣ) (q : RegularFormPresentation K) :
    (presentedForm (RegularFormPresentation.append ⟨0, w⟩ q)).Equivalent (presentedForm q) :=
  (equivalent_presentedForm_append_prod ⟨0, w⟩ q).trans
    ⟨QuadraticMap.IsometryEquiv.uniqueProd _ _⟩

/-- Orthogonal sum of isometry classes. -/
instance : Add (RegularFormClass K) :=
  ⟨Quotient.map₂ RegularFormPresentation.append fun _ _ hp _ _ hq =>
    presentedForm_append_congr hp hq⟩

/-- The class of the rank-zero form. -/
instance : Zero (RegularFormClass K) := ⟨Quotient.mk _ ⟨0, Fin.elim0⟩⟩

/-- The sum of two classes is the class of the concatenated presentation. -/
@[simp]
theorem RegularFormClass.mk_add_mk (p q : RegularFormPresentation K) :
    Quotient.mk (regularFormSetoid K) p + Quotient.mk (regularFormSetoid K) q =
      Quotient.mk (regularFormSetoid K) (RegularFormPresentation.append p q) := rfl

/-- The zero class is the class of the empty presentation. -/
theorem RegularFormClass.zero_def :
    (0 : RegularFormClass K) = Quotient.mk (regularFormSetoid K) ⟨0, Fin.elim0⟩ := rfl

/-- Orthogonal sum makes the isometry classes a commutative monoid. This is the additive half of
the semiring structure that carries the Witt-Grothendieck ring. -/
instance : AddCommMonoid (RegularFormClass K) where
  nsmul := nsmulRec
  add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z fun p q r => ?_
    exact RegularFormClass.mk_eq_mk_iff.mpr (presentedForm_append_assoc p q r)
  zero_add x := by
    refine Quotient.inductionOn x fun q => ?_
    exact RegularFormClass.mk_eq_mk_iff.mpr (presentedForm_nil_append Fin.elim0 q)
  add_zero x := by
    refine Quotient.inductionOn x fun q => ?_
    exact RegularFormClass.mk_eq_mk_iff.mpr
      ((presentedForm_append_comm q ⟨0, Fin.elim0⟩).trans
        (presentedForm_nil_append Fin.elim0 q))
  add_comm x y := by
    refine Quotient.inductionOn₂ x y fun p q => ?_
    exact RegularFormClass.mk_eq_mk_iff.mpr (presentedForm_append_comm p q)

/-- Rank is additive on orthogonal sums. -/
@[simp]
theorem RegularFormClass.rank_add (x y : RegularFormClass K) :
    RegularFormClass.rank (x + y) = RegularFormClass.rank x + RegularFormClass.rank y := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  rw [RegularFormClass.mk_add_mk, RegularFormClass.rank_mk, RegularFormClass.rank_mk,
    RegularFormClass.rank_mk, RegularFormPresentation.fst_append]

/-- The zero class has rank zero. -/
@[simp]
theorem RegularFormClass.rank_zero : RegularFormClass.rank (0 : RegularFormClass K) = 0 := by
  rw [RegularFormClass.zero_def, RegularFormClass.rank_mk]

-- Not `@[simp]`: `RegularFormClass K` is a semiring in downstream modules, where
-- `nsmul_eq_mul` rewrites the left-hand side and makes this declaration fail `simpNF`.
/-- The orthogonal sum of `n` copies of a class has `n` times its rank. -/
theorem RegularFormClass.rank_nsmul (n : ℕ) (x : RegularFormClass K) :
    (n • x).rank = n * x.rank := by
  induction n with
  | zero => rw [zero_nsmul, RegularFormClass.rank_zero, zero_mul]
  | succ n ih => rw [succ_nsmul, RegularFormClass.rank_add, ih, add_one_mul]

/-- A regular-form class has rank zero exactly when it is the zero class. -/
@[simp]
theorem RegularFormClass.rank_eq_zero_iff {x : RegularFormClass K} :
    x.rank = 0 ↔ x = 0 := by
  constructor
  · intro hx
    induction x using Quotient.inductionOn with
    | h p =>
      rw [RegularFormClass.rank_mk] at hx
      rw [RegularFormClass.zero_def]
      apply congrArg (Quotient.mk (regularFormSetoid K))
      apply RegularFormPresentation.ext hx
      intro i
      exact (Fin.cast hx i).elim0
  · rintro rfl
    exact RegularFormClass.rank_zero

/-! ### Induction on the rank -/

private theorem RegularFormClass.mk_succ {n : ℕ} (w : Fin (n + 1) → Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨n + 1, w⟩ =
      Quotient.mk (regularFormSetoid K) ⟨n, Fin.init w⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ => w (Fin.last n)⟩ := by
  have hw : Fin.append (Fin.init w) (fun _ : Fin 1 => w (Fin.last n)) = w :=
    (Fin.append_right_eq_snoc _ _).trans (Fin.snoc_init_self w)
  rw [RegularFormClass.mk_add_mk]
  exact congrArg (Quotient.mk (regularFormSetoid K)) (congrArg (Sigma.mk (n + 1)) hw.symm)

/-- Peeling the first weight off a presentation of positive rank splits its class as the
rank-one class `⟨w 0⟩` plus the class of the remaining weights. -/
theorem RegularFormClass.mk_succ_eq_mk_rankOne_add {n : ℕ} (w : Fin (n + 1) → Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨n + 1, w⟩ =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ => w 0⟩ +
        Quotient.mk (regularFormSetoid K) ⟨n, fun i => w i.succ⟩ := by
  rw [RegularFormClass.mk_add_mk]
  refine congrArg (Quotient.mk (regularFormSetoid K))
    (RegularFormPresentation.ext (Nat.add_comm n 1) fun i => ?_)
  simp only [RegularFormPresentation.append, Fin.append_left_eq_cons, Function.comp_apply,
    Fin.cast_cast, Fin.cast_eq_self]
  exact (congrFun (Fin.cons_self_tail w) i).symm

/-- The diagonal form `⟨a, …, a⟩` with `n` equal weights is the orthogonal sum of `n` copies
of the line `⟨a⟩`. This is not a `simp` lemma: at `n = 1` its right side contains its left
side, so `simp` would loop. -/
theorem RegularFormClass.mk_const (n : ℕ) (a : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨n, fun _ => a⟩ =
      n • Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ := by
  induction n with
  | zero =>
    rw [zero_nsmul, RegularFormClass.zero_def]
    exact congrArg (Quotient.mk (regularFormSetoid K))
      (RegularFormPresentation.ext rfl fun i => i.elim0)
  | succ n ih => rw [RegularFormClass.mk_succ_eq_mk_rankOne_add, ih, succ_nsmul']

/-- The diagonal form `⟨a, …, a, b⟩` with `n` copies of `a` is `n • ⟨a⟩ + ⟨b⟩`. -/
theorem RegularFormClass.mk_snoc_const (n : ℕ) (a b : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨n + 1, Fin.snoc (fun _ : Fin n => a) b⟩ =
      n • Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ => b⟩ := by
  rw [RegularFormClass.mk_succ, ← RegularFormClass.mk_const]
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- The binary diagonal form `⟨a, b⟩` is the orthogonal sum of the lines `⟨a⟩` and `⟨b⟩`. -/
theorem RegularFormClass.mk_binary (a b : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨2, ![a, b]⟩ =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ => b⟩ := by
  rw [RegularFormClass.mk_succ_eq_mk_rankOne_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]

/-- If `⟨a⟩ + ⟨b⟩ = ⟨c⟩ + ⟨d⟩`, then the binary form `⟨c, d⟩` represents `a`. -/
theorem RegularFormClass.mem_unitValueSet_of_mk_add_mk_eq {a b c d : Kˣ}
    (h : Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ => b⟩ =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ => c⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ => d⟩) :
    a ∈ unitValueSet (weightedSumSquares K ![(c : K), d]) := by
  rw [← mk_binary, ← mk_binary, mk_eq_mk_iff, presentedForm_two, presentedForm_two] at h
  have hval := h.unitValueSet_eq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hval
  exact hval ▸ mem_unitValueSet_binary_left a (b : K)

/-- Every isometry class of regular forms is built from the zero class by adjoining rank-one
classes one at a time. This is the induction principle behind every statement proved by
diagonalizing and working one weight at a time. -/
@[elab_as_elim]
theorem RegularFormClass.induction_on_rankOne {motive : RegularFormClass K → Prop}
    (x : RegularFormClass K) (zero : motive 0)
    (add_rankOne : ∀ (y : RegularFormClass K) (a : Kˣ),
      motive y → motive (y + Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩)) :
    motive x := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, w⟩ := p
    induction n with
    | zero =>
      have hw : (⟨0, w⟩ : RegularFormPresentation K) = ⟨0, Fin.elim0⟩ :=
        congrArg (fun f : Fin 0 → Kˣ => (⟨0, f⟩ : RegularFormPresentation K))
          (Subsingleton.elim w Fin.elim0)
      rw [hw, ← RegularFormClass.zero_def]
      exact zero
    | succ n ih => exact RegularFormClass.mk_succ w ▸ add_rankOne _ _ (ih (Fin.init w))

/-- **A class of positive rank splits off a line**: it is `y + ⟨a⟩` for some unit `a` and a
class `y` of rank one less. -/
theorem RegularFormClass.exists_eq_add_mk_rankOne {x : RegularFormClass K} (hx : 1 ≤ x.rank) :
    ∃ (a : Kˣ) (y : RegularFormClass K), y.rank + 1 = x.rank ∧
      x = y + Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, w⟩ := p
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hx; omega⟩
    exact ⟨w 0, Quotient.mk _ ⟨n, fun i => w i.succ⟩, by simp,
      (mk_succ_eq_mk_rankOne_add w).trans (add_comm _ _)⟩

/-- **A class of rank at least two splits off a binary plane**: it is `⟨a, b⟩ + y` for some
units `a, b` and a class `y` of rank two less. -/
theorem RegularFormClass.exists_eq_mk_binary_add {x : RegularFormClass K} (hx : 2 ≤ x.rank) :
    ∃ (a b : Kˣ) (y : RegularFormClass K), y.rank + 2 = x.rank ∧
      x = Quotient.mk (regularFormSetoid K) ⟨2, ![a, b]⟩ + y := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, w⟩ := p
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hx; omega⟩
    refine ⟨w 0, w 1, Quotient.mk _ ⟨n, fun i => w i.succ.succ⟩, by simp, ?_⟩
    rw [mk_binary, add_assoc, mk_succ_eq_mk_rankOne_add w,
      mk_succ_eq_mk_rankOne_add (fun i : Fin (n + 1) => w i.succ)]
    rfl

/-! ### The class of a regular form -/

variable [Invertible (2 : K)] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Every regular form on a finite-dimensional space has a diagonal presentation. -/
theorem exists_presentedForm_equivalent (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    ∃ p : RegularFormPresentation K, Q.Equivalent (presentedForm p) := by
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate'
    (QuadraticMap.nondegenerate_associated_iff.mpr hQ).1
  exact ⟨⟨Module.finrank K V, w⟩, by
    rwa [presentedForm_eq_weightedSumSquares]⟩

/-- The isometry class of a regular form on a finite-dimensional space. -/
noncomputable def formClass (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    RegularFormClass K :=
  Quotient.mk _ (exists_presentedForm_equivalent Q hQ).choose

/-- The class of a regular form is computed by any of its diagonalizations. -/
theorem formClass_mk (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (p : RegularFormPresentation K) (hp : Q.Equivalent (presentedForm p)) :
    formClass Q hQ = Quotient.mk (regularFormSetoid K) p :=
  RegularFormClass.mk_eq_mk_iff.mpr
    (((exists_presentedForm_equivalent Q hQ).choose_spec).symm.trans hp)

/-- Two regular forms are isometric exactly when their classes agree. -/
@[simp]
theorem formClass_eq_iff (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (R : QuadraticForm K W)
    (hR : R.Nondegenerate) : formClass Q hQ = formClass R hR ↔ Q.Equivalent R := by
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent Q hQ
  obtain ⟨q, hq⟩ := exists_presentedForm_equivalent R hR
  rw [formClass_mk Q hQ p hp, formClass_mk R hR q hq, RegularFormClass.mk_eq_mk_iff]
  exact ⟨fun h => hp.trans (h.trans hq.symm), fun h => hp.symm.trans (h.trans hq)⟩

/-- Isometric forms, including degenerate ones, have the same isometry class after quotienting
by their radicals. -/
theorem formClass_lift_radical_eq_of_equivalent {Q : QuadraticForm K V} {R : QuadraticForm K W}
    (h : Q.Equivalent R) :
    formClass (Q.lift Q.radical le_rfl) Q.nondegenerate_lift_radical =
      formClass (R.lift R.radical le_rfl) R.nondegenerate_lift_radical :=
  (formClass_eq_iff _ _ _ _).2 h.lift_radical

/-- The class of the regular part of `Q` is the class of the regular summand in any splitting of
`Q` as the orthogonal sum of a zero form and a regular form. -/
theorem formClass_lift_radical_eq {T : Type*} [AddCommGroup T] [Module K T]
    {Q : QuadraticForm K V} {R : QuadraticForm K W} (hR : R.Nondegenerate)
    (h : Q.Equivalent ((0 : QuadraticForm K T).prod R)) :
    formClass _ Q.nondegenerate_lift_radical = formClass R hR :=
  (formClass_eq_iff _ _ _ _).mpr
    (Q.equivalent_lift_radical_of_equivalent_zero_prod h hR.radical_eq_bot)

/-- The class of a presented form is the class of its presentation. -/
@[simp]
theorem formClass_presentedForm (p : RegularFormPresentation K) :
    formClass (presentedForm p) (nondegenerate_presentedForm p) =
      Quotient.mk (regularFormSetoid K) p :=
  formClass_mk _ _ p (QuadraticMap.Equivalent.refl _)

/-- The rank of the class of a regular form is the dimension of its space. -/
@[simp]
theorem rank_formClass (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    RegularFormClass.rank (formClass Q hQ) = Module.finrank K V := by
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent Q hQ
  rw [formClass_mk Q hQ p hp, RegularFormClass.rank_mk]
  obtain ⟨e⟩ := hp
  simpa using e.toLinearEquiv.finrank_eq.symm

/-- A regular quadratic form has zero isometry class exactly when its underlying space has
dimension zero. -/
@[simp]
theorem formClass_eq_zero_iff (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    formClass Q hQ = 0 ↔ Module.finrank K V = 0 := by
  rw [← RegularFormClass.rank_eq_zero_iff, rank_formClass]

/-- The class of an orthogonal product is the sum of the classes. -/
@[simp]
theorem formClass_prod (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (R : QuadraticForm K W)
    (hR : R.Nondegenerate) :
    formClass (Q.prod R) (hQ.prod hR) = formClass Q hQ + formClass R hR := by
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent Q hQ
  obtain ⟨q, hq⟩ := exists_presentedForm_equivalent R hR
  rw [formClass_mk Q hQ p hp, formClass_mk R hR q hq, RegularFormClass.mk_add_mk,
    formClass_mk _ _ _ ((hp.prod hq).trans (equivalent_presentedForm_append_prod p q).symm)]

/-- A represented regular form gives an additive summand of the representing form's class. -/
theorem _root_.QuadraticMap.IsRepresentedBy.exists_formClass_eq_add
    {Q : QuadraticForm K V} {R : QuadraticForm K W} (h : R.IsRepresentedBy Q)
    (hR : R.Nondegenerate) (hQ : Q.Nondegenerate) :
    ∃ d : RegularFormClass K, formClass Q hQ = formClass R hR + d := by
  obtain ⟨P, hP, hsplit⟩ := h.exists_equivalent_prod hR hQ
  refine ⟨formClass (Q.restrict P) hP, ?_⟩
  rw [← formClass_prod, formClass_eq_iff]
  exact hsplit

/-- **Orthogonal splitting.** A regular subspace `U` of a regular space splits the class of the
space as the class of `U` plus the class of its orthogonal complement. -/
theorem _root_.QuadraticForm.formClass_restrict_add_formClass_restrict_orthogonal
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {U : Submodule K V}
    (hU : (Q.restrict U).Nondegenerate) :
    formClass (Q.restrict U) hU + formClass (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin U)) (hQ.nondegenerate_restrict_orthogonal hU) =
      formClass Q hQ := by
  rw [← formClass_prod, formClass_eq_iff]
  exact ⟨IsometryEquiv.prodRestrictOrthogonal Q U hU.isCompl_orthogonal⟩

omit [FiniteDimensional K V] in
/-- The line spanned by a vector `v` with `Q v ≠ 0` has the rank-one class `⟨Q v⟩`. -/
theorem _root_.QuadraticForm.formClass_restrict_span_singleton (Q : QuadraticForm K V) {v : V}
    (hv : Q v ≠ 0) :
    formClass (Q.restrict (K ∙ v)) (nondegenerate_restrict_span_singleton (.of_ne_zero hv)) =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ => Units.mk0 (Q v) hv⟩ := by
  refine formClass_mk _ _ _ ⟨IsometryEquiv.symm
    { toLinearEquiv := (LinearEquiv.funUnique (Fin 1) K K).trans
        (LinearEquiv.toSpanNonzeroSingleton K V v fun h ↦ hv (by rw [h, map_zero]))
      map_app' := fun x ↦ ?_ }⟩
  rw [presentedForm_apply]
  simp [QuadraticMap.map_smul, mul_comm]

/-- **Splitting off a line.** A vector `v` with `Q v ≠ 0` splits the class of a regular form as
the line `⟨Q v⟩` plus the class of the orthogonal complement of `v`. -/
theorem _root_.QuadraticForm.formClass_eq_mk_rankOne_add (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {v : V} (hv : Q v ≠ 0) :
    formClass Q hQ = Quotient.mk (regularFormSetoid K) ⟨1, fun _ => Units.mk0 (Q v) hv⟩ +
      formClass (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (K ∙ v)))
        (hQ.nondegenerate_restrict_orthogonal
          (nondegenerate_restrict_span_singleton (.of_ne_zero hv))) := by
  rw [← formClass_restrict_span_singleton Q hv,
    formClass_restrict_add_formClass_restrict_orthogonal]

end TauCeti

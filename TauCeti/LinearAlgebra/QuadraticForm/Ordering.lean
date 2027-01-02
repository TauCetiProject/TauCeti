/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.ZeroTotalSignature
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# The signature of a quadratic form at an ordering

Let `P` be an ordering of a field `F`. With the cone order of `P`, `F` is an ordered field, and a
quadratic form `q` over `F` has a native signature `sigPos q - sigNeg q`. This is the signature
`P.signature q` of `q` at `P`. As `P` varies over the space of orderings, it is a locally constant
integer-valued function; a form need not have the same signature at every ordering (over `ℝ(t)`,
`⟨1, -t⟩` has signature `0` where `t > 0` and `2` where `t < 0`). On a diagonal form
`⟨a₁, …, aₙ⟩` it counts the `aᵢ` positive at `P` minus those negative at `P`.

The signature is compatible with every field extension `F → L`: the signature of `q_L` at an
ordering `Q` of `L` is the signature of `q` at the restriction of `Q` to `F`, whether or not `L / F`
is algebraic. In particular it can be read off over any real closure of `F` at `P`, which does not
depend on the choice of real closure.

The signature at an ordering is additive under orthogonal sums, changes sign under negation and
vanishes on the hyperbolic plane; on a nondegenerate form it is the signature of its isometry class
for the cone order of `P`.

Over a real closed field, Sylvester's law, in the form
`QuadraticForm.exists_isTotallyIsotropic_iff_sigPos_eq_sigNeg`, identifies the nondegenerate forms
of signature zero with those having a totally isotropic subspace of half their dimension. Combined
with the restriction formula, this shows that a nondegenerate form has zero total signature in the
sense of `QuadraticForm.HasZeroTotalSignature` exactly when its signature vanishes at every
ordering. This is how the Elman–Lam `u`-invariant `TauCeti.elmanLamInvariant`, which counts
anisotropic forms of zero total signature, relates to signatures at orderings.

## Main definitions

* `TauCeti.OrderingSpace.signature P q`: the signature of `q` at the ordering `P`.
* `TauCeti.OrderingSpace.wittSignature P`: the signature at the ordering `P`, as a ring
  homomorphism `WittRing F →+* ℤ`.

## Main results

* `TauCeti.OrderingSpace.signature_congr`: the signature at an ordering is an isometry invariant.
* `TauCeti.OrderingSpace.signature_prod`, `TauCeti.OrderingSpace.signature_neg` and
  `TauCeti.OrderingSpace.signature_hyperbolicPlane`: the signature of an orthogonal sum, of a
  negated form and of the hyperbolic plane.
* `TauCeti.OrderingSpace.signature_eq_signature_formClass`: for a nondegenerate form, the signature
  at `P` is the signature of its isometry class for the cone order of `P`.
* `TauCeti.OrderingSpace.signature_weightedSumSquares` and
  `TauCeti.OrderingSpace.signature_weightedSumSquares_units`: the signature of a diagonal form.
* `TauCeti.OrderingSpace.signature_weightedSumSquares_comp_snd`: the signature of several copies
  of a diagonal form.
* `TauCeti.OrderingSpace.signature_baseChange`: the signature of `q_L` at `Q` is the signature of
  `q` at the restriction of `Q`.
* `TauCeti.OrderingSpace.IsRealClosure.sigPos_sub_sigNeg_baseChange`: the signature at `P` is the
  native signature of `q_R` over any ordered real closure `R` of `F` at `P`.
* `TauCeti.OrderingSpace.isLocallyConstant_signature`: the signature is locally constant on the
  space of orderings.
* `TauCeti.OrderingSpace.signature_eq_zero_iff_exists_isTotallyIsotropic`: over a real closed
  field, a nondegenerate form has signature zero at the unique ordering exactly when it has a
  totally isotropic subspace of half its dimension.
* `QuadraticForm.hasZeroTotalSignature_iff_forall_signature_eq_zero`: a nondegenerate form has
  zero total signature exactly when its signature vanishes at every ordering.
* `TauCeti.OrderingSpace.wittSignature_ofLinearOrder`: at the ordering of a linear order on `F`,
  the signature is `TauCeti.WittRing.signature`.
* `TauCeti.OrderingSpace.wittSignature_wittClass_formClass`: on the Witt class of a nondegenerate
  form, the signature at `P` is the signature of the form at `P`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §§31 and 33, pp. 126–137.
* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §0.5,
  p. 66.
-/

public section

open QuadraticMap Topology

universe u v w

/-! ### The signature at an ordering -/

namespace TauCeti.OrderingSpace

variable {F : Type u} {L : Type w} [Field F] [Field L]
variable {V : Type v} [AddCommGroup V] [Module F V]

/-- The **signature of a quadratic form `q` at an ordering `P`**: the positive minus the negative
index of inertia of `q` over `F` with the cone order of `P`. -/
noncomputable def signature (P : OrderingSpace F) (q : QuadraticForm F V) : ℤ :=
  letI := P.linearOrder
  (sigPos q : ℤ) - sigNeg q

/-- Unfolds `TauCeti.OrderingSpace.signature`. -/
theorem signature_def (P : OrderingSpace F) (q : QuadraticForm F V) :
    P.signature q =
      letI := P.linearOrder
      (sigPos q : ℤ) - sigNeg q :=
  (rfl)

/-- For a linear order making `F` an ordered ring, the signature at the ordering given by its
nonnegative cone is the native signature. -/
@[simp]
theorem signature_ofLinearOrder [LinearOrder F] [IsOrderedRing F] (q : QuadraticForm F V) :
    (ofLinearOrder F).signature q = (sigPos q : ℤ) - sigNeg q := by
  rw [signature_def, linearOrder_ofLinearOrder]

/-- The signature at an ordering is an isometry invariant. -/
theorem signature_congr (P : OrderingSpace F) {V' : Type*} [AddCommGroup V'] [Module F V']
    {q : QuadraticForm F V} {q' : QuadraticForm F V'} (h : q.Equivalent q') :
    P.signature q = P.signature q' := by
  let := P.linearOrder
  rw [signature_def, signature_def, h.sigPos_eq, h.sigNeg_eq]

/-- **The signature of a diagonal form** `⟨w₁, …, wₙ⟩` at `P`: the number of nonzero `wᵢ` that
are nonnegative at `P`, minus the number of `wᵢ` that are not. -/
theorem signature_weightedSumSquares {ι : Type*} [Fintype ι] (P : OrderingSpace F) (w : ι → F) :
    P.signature (weightedSumSquares F w) =
      ({i | w i ≠ 0 ∧ w i ∈ P.cone}.ncard : ℤ) - {i | w i ∉ P.cone}.ncard := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  have hnonneg (a : F) : 0 ≤ a ↔ a ∈ P.cone := P.linearOrder_nonneg_iff
  rw [signature_def, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  congr 3 <;> ext i
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_iff_le_and_ne, hnonneg, ne_comm, and_comm]
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← not_le, hnonneg]

/-- The signature of `|ι|` copies of a diagonal form `⟨w₁, …, wₘ⟩`, the diagonal form indexed by
`ι × κ` with weight `w k` at `(i, k)`, is `|ι|` times the signature of `⟨w₁, …, wₘ⟩`. -/
theorem signature_weightedSumSquares_comp_snd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : OrderingSpace F) (w : κ → F) :
    P.signature (weightedSumSquares F fun p : ι × κ ↦ w p.2) =
      Fintype.card ι * P.signature (weightedSumSquares F w) := by
  have hprod (S : Set κ) : {p : ι × κ | p.2 ∈ S}.ncard = Fintype.card ι * S.ncard := by
    rw [show {p : ι × κ | p.2 ∈ S} = Set.univ ×ˢ S by ext; simp, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hpos : {p : ι × κ | w p.2 ≠ 0 ∧ w p.2 ∈ P.cone}.ncard =
      Fintype.card ι * {k | w k ≠ 0 ∧ w k ∈ P.cone}.ncard :=
    hprod {k | w k ≠ 0 ∧ w k ∈ P.cone}
  have hneg : {p : ι × κ | w p.2 ∉ P.cone}.ncard = Fintype.card ι * {k | w k ∉ P.cone}.ncard :=
    hprod {k | w k ∉ P.cone}
  rw [signature_weightedSumSquares, signature_weightedSumSquares, hpos, hneg]
  push_cast
  ring

/-- The signature of a nondegenerate diagonal form `⟨u₁, …, uₙ⟩` at `P` is the sum of the signs
of the `uᵢ` at `P`. -/
@[simp]
theorem signature_weightedSumSquares_units {ι : Type*} [Fintype ι] (P : OrderingSpace F)
    (u : ι → Fˣ) :
    P.signature (weightedSumSquares F fun i ↦ (u i : F)) = ∑ i, (P.sign (u i) : ℤ) := by
  classical
  have hsign (i : ι) : (P.sign (u i) : ℤ) = if (u i : F) ∈ P.cone then 1 else -1 := by
    split_ifs with h
    · rw [P.sign_of_mem h, Units.val_one]
    · rw [(P.sign_eq_neg_one_iff).mpr h, Units.val_neg, Units.val_one]
  simp only [signature_weightedSumSquares, Units.ne_zero, ne_eq, not_false_eq_true, true_and,
    hsign, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  ring

/-- The signature at an ordering changes sign under negation of the form. -/
@[simp]
theorem signature_neg (P : OrderingSpace F) (q : QuadraticForm F V) :
    P.signature (-q) = -P.signature q := by
  let := P.linearOrder
  rw [signature_def, signature_def, sigPos_neg, sigNeg_neg, neg_sub]

/-- The signature at an ordering is additive under orthogonal sums. -/
@[simp]
theorem signature_prod [FiniteDimensional F V] (P : OrderingSpace F) {V' : Type*}
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] (q : QuadraticForm F V)
    (q' : QuadraticForm F V') :
    P.signature (q.prod q') = P.signature q + P.signature q' := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  rw [signature_def, signature_def, signature_def, QuadraticForm.sigPos_prod,
    QuadraticForm.sigNeg_prod]
  push_cast
  ring

/-- For a nondegenerate form, the signature at `P` is the signature of its isometry class for the
cone order of `P`. -/
theorem signature_eq_signature_formClass [Invertible (2 : F)] [FiniteDimensional F V]
    (P : OrderingSpace F) {q : QuadraticForm F V} (hq : q.Nondegenerate) :
    P.signature q =
      letI := P.linearOrder
      RegularFormClass.signature (formClass q hq) := by
  let := P.linearOrder
  rw [signature_def, signature_formClass]

/-- The hyperbolic plane has signature zero at every ordering. -/
@[simp]
theorem signature_hyperbolicPlane [Invertible (2 : F)] (P : OrderingSpace F) :
    P.signature (hyperbolicPlane F) = 0 := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  rw [P.signature_eq_signature_formClass nondegenerate_hyperbolicPlane, formClass_hyperbolicPlane,
    RegularFormClass.signature_hyperbolicClass]

variable [Invertible (2 : F)] [FiniteDimensional F V]

/-- **The signature under field extension.** For a field extension `L / F`, algebraic or not, the
signature of the base change `q_L` at an ordering `Q` of `L` is the signature of `q` at the
restriction of `Q` to `F`. -/
@[simp]
theorem signature_baseChange [Algebra F L] (Q : OrderingSpace L) (q : QuadraticForm F V) :
    Q.signature (q.baseChange L) = (comap (algebraMap F L) Q).signature q := by
  obtain ⟨w, ⟨e⟩⟩ := q.equivalent_weightedSumSquares
  have hL : (q.baseChange L).Equivalent (weightedSumSquares L fun i ↦ algebraMap F L (w i)) :=
    ⟨(e.baseChange L).trans (QuadraticForm.baseChangeWeightedSumSquares w)⟩
  rw [Q.signature_congr hL, (comap (algebraMap F L) Q).signature_congr ⟨e⟩,
    signature_weightedSumSquares, signature_weightedSumSquares]
  simp only [ne_eq, map_eq_zero, mem_comap_cone]

/-- Over a real closure `R` of `F` at `P`, the signature of `q_R` at the unique ordering of `R` is
the signature of `q` at `P`. -/
theorem IsRealClosure.signature_baseChange {R : Type*} [Field R] [Algebra F R]
    {P : OrderingSpace F} (h : P.IsRealClosure R) (Q : OrderingSpace R) (q : QuadraticForm F V) :
    Q.signature (q.baseChange R) = P.signature q := by
  rw [OrderingSpace.signature_baseChange, h.comap_eq]

/-- **The signature at an ordering over a real closure.** For every ordered real closure `R` of `F`
at `P`, the native signature of `q_R` is the signature of `q` at `P`; in particular it does not
depend on the real closure. -/
theorem IsRealClosure.sigPos_sub_sigNeg_baseChange {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Algebra F R] {P : OrderingSpace F} (h : P.IsRealClosure R)
    (q : QuadraticForm F V) :
    (sigPos (q.baseChange R) : ℤ) - sigNeg (q.baseChange R) = P.signature q := by
  rw [← signature_ofLinearOrder, h.signature_baseChange]

omit [Invertible (2 : F)] in
/-- **Local constancy of the signature.** For a fixed form `q`, the signature at an ordering is a
locally constant function on the space of orderings. -/
theorem isLocallyConstant_signature (q : QuadraticForm F V) :
    IsLocallyConstant fun P : OrderingSpace F ↦ P.signature q := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun P ↦ ?_
  -- A field with an ordering has characteristic zero, so `q` diagonalises.
  have : IsSemireal F := nonempty_iff_isSemireal.mp ⟨P⟩
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, hw⟩ := q.equivalent_weightedSumSquares
  -- Near `P`, each diagonal entry keeps its sign: Harrison sets are clopen.
  have hev (a : F) : ∀ᶠ P' in 𝓝 P, (a ∈ P'.cone ↔ a ∈ P.cone) := by
    by_cases ha : a ∈ P.cone
    · filter_upwards [(isOpen_harrisonSet a).mem_nhds (mem_harrisonSet.mpr ha)] with P' hP'
      exact iff_of_true (mem_harrisonSet.mp hP') ha
    · filter_upwards [(isClosed_harrisonSet a).isOpen_compl.mem_nhds (mt mem_harrisonSet.mp ha)]
        with P' hP'
      exact iff_of_false (mt mem_harrisonSet.mpr hP') ha
  filter_upwards [Filter.eventually_all.mpr fun i ↦ hev (w i)] with P' hP'
  simp only [P'.signature_congr hw, P.signature_congr hw, signature_weightedSumSquares, hP']

omit [Invertible (2 : F)] in
/-- Over a real closed field, a nondegenerate form has signature zero at the unique ordering
exactly when it has a totally isotropic subspace of half its dimension. -/
theorem signature_eq_zero_iff_exists_isTotallyIsotropic [IsRealClosed F] (P : OrderingSpace F)
    {q : QuadraticForm F V} (hq : q.Nondegenerate) :
    P.signature q = 0 ↔ ∃ W : Submodule F V,
      2 * Module.finrank F W = Module.finrank F V ∧ q.IsTotallyIsotropic W := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  rw [QuadraticForm.exists_isTotallyIsotropic_iff_sigPos_eq_sigNeg hq, signature_def, sub_eq_zero,
    Nat.cast_inj]

end TauCeti.OrderingSpace

/-! ### The signature at an ordering on the Witt ring -/

namespace TauCeti.OrderingSpace

variable {F : Type u} [Field F] [Invertible (2 : F)]

/-- The **signature at an ordering** `P` of `F`, as a ring homomorphism from the Witt ring of `F`
to `ℤ`: the signature of Witt classes for the cone order of `P`. It sends `⟨a⟩` to the sign of
`a` at `P`. -/
noncomputable def wittSignature (P : OrderingSpace F) : WittRing F →+* ℤ :=
  letI := P.linearOrder
  haveI := P.isStrictOrderedRing_linearOrder
  WittRing.signature

/-- The signature at `P` is the signature homomorphism `TauCeti.WittRing.signature` for the
cone order of `P`. -/
theorem wittSignature_def (P : OrderingSpace F) :
    P.wittSignature =
      letI := P.linearOrder
      haveI := P.isStrictOrderedRing_linearOrder
      WittRing.signature := by
  rw [wittSignature]

/-- For a linear order making `F` an ordered field, the signature at the ordering given by its
nonnegative cone is the signature homomorphism `TauCeti.WittRing.signature` of that order. -/
@[simp]
theorem wittSignature_ofLinearOrder [LinearOrder F] [IsStrictOrderedRing F] :
    (ofLinearOrder F).wittSignature = WittRing.signature := by
  rw [wittSignature]
  congr!
  exact linearOrder_ofLinearOrder

/-- The signature at `P` of the Witt class of a regular-form class is its signature for the cone
order of `P`. -/
theorem wittSignature_wittClass (P : OrderingSpace F) (x : RegularFormClass F) :
    P.wittSignature (wittClass x) =
      letI := P.linearOrder
      RegularFormClass.signature x := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  rw [wittSignature, WittRing.signature_wittClass]

/-- On the Witt class of a nondegenerate form `q`, the signature at `P` is the signature of `q`
at `P`. -/
@[simp]
theorem wittSignature_wittClass_formClass (P : OrderingSpace F) {V : Type v} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {q : QuadraticForm F V} (hq : q.Nondegenerate) :
    P.wittSignature (wittClass (formClass q hq)) = P.signature q := by
  rw [wittSignature_wittClass, P.signature_eq_signature_formClass hq]

/-- The signature at `P` of the line `⟨a⟩` is the sign of `a` at `P`. -/
@[simp]
theorem wittSignature_wittClass_mk_rankOne (P : OrderingSpace F) (a : Fˣ) :
    P.wittSignature (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) =
      P.sign a := by
  rw [← formClass_presentedForm, wittSignature_wittClass_formClass,
    presentedForm_eq_weightedSumSquares_coe, signature_weightedSumSquares_units, Fin.sum_univ_one]

/-- An element of the Witt ring of finite additive order has signature zero at every ordering,
because `ℤ` is torsion-free. -/
theorem wittSignature_eq_zero_of_isOfFinAddOrder (P : OrderingSpace F) {x : WittRing F}
    (hx : IsOfFinAddOrder x) : P.wittSignature x = 0 :=
  (P.wittSignature.toAddMonoidHom.isOfFinAddOrder hx).eq_zero'

end TauCeti.OrderingSpace

/-! ### Zero total signature -/

namespace QuadraticForm

open TauCeti TauCeti.OrderingSpace

variable {K : Type u} [Field K] [Invertible (2 : K)]
variable {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {q : QuadraticForm K V}

/-- **Zero total signature at orderings.** A nondegenerate form has zero total signature exactly
when its signature vanishes at every ordering of `K`. -/
theorem hasZeroTotalSignature_iff_forall_signature_eq_zero (hq : q.Nondegenerate) :
    q.HasZeroTotalSignature ↔ ∀ P : OrderingSpace K, P.signature q = 0 := by
  refine ⟨fun h P ↦ ?_, fun h ↦ hasZeroTotalSignature_iff.mpr fun R _ _ _ ↦ ?_⟩
  · obtain ⟨R, _, _, hR⟩ := P.exists_isRealClosure
    have := hR.isRealClosed
    rw [← hR.signature_baseChange default, signature_eq_zero_iff_exists_isTotallyIsotropic _
      (Nondegenerate.baseChange hq), Module.finrank_baseChange]
    exact hasZeroTotalSignature_iff.mp h R
  · rw [← Module.finrank_baseChange (R := R) (S := K) (M' := V),
      ← signature_eq_zero_iff_exists_isTotallyIsotropic default (Nondegenerate.baseChange hq),
      OrderingSpace.signature_baseChange]
    exact h _

end QuadraticForm

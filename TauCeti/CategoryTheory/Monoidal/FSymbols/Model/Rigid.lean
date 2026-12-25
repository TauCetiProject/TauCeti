/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/-!
# Rigidity of the model of F-symbols

Let `P` be a system of F-symbols and `a ↦ ā` an involution of the labels such that the unit occurs
exactly once in `ā ⊗ a` and `s_a = F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]` is a unit of `R` for every `a`.
Then `simple ā` is a right dual of `simple a` by the standard pairing
`TauCeti.FusionBasis.exactPairing`, and the model category is rigid: the dual of an object `X` has
the basis vectors of `X`, with those of grade `a` moved to grade `ā`, and its pairing with `X` is
the sum of the standard pairings over the basis vectors of `X`.

## Main definitions

* `TauCeti.FSymbols.IsDuality`: the hypothesis on the involution.
* `TauCeti.FSymbols.IsDuality.scalar`: the units `s_a`.
* `TauCeti.FSymbols.IsDuality.simplePairing`: the standard pairing of `simple a` and `simple ā`.
* `TauCeti.FSymbols.Model.dualObj`: the dual object, with the inclusions
  `TauCeti.FSymbols.Model.dualIncl` and projections `TauCeti.FSymbols.Model.dualProj` of its simple
  summands; it is their biproduct (`TauCeti.FSymbols.Model.dualBiconeIsBilimit`).
* `TauCeti.FSymbols.Model.simpleIsoDualObj`: `simple ā` is the dual object of `simple a`.
* `TauCeti.FSymbols.IsDuality.exactPairing`: the pairing of an object with its dual object.
* `TauCeti.FSymbols.IsDuality.rigidCategory`: the model is rigid.

## Main results

* `TauCeti.FSymbols.IsDuality.dualIncl_tensorHom_incl_evaluation`: on the summand of each basis
  vector the pairing is the standard one, and
  `TauCeti.FSymbols.IsDuality.dualIncl_tensorHom_incl_evaluation_of_ne`: on the summands of two
  different basis vectors it is zero.
* `TauCeti.FSymbols.IsDuality.exactPairing_evaluation` and
  `TauCeti.FSymbols.IsDuality.exactPairing_coevaluation`: the pairing as a sum.
* `TauCeti.FSymbols.IsDuality.simpleIsoDualObj_hom_whiskerRight_evaluation`: the pairing of
  `simple a` with its dual object is the standard pairing;
  `TauCeti.FSymbols.IsDuality.exactPairing_simple_coevaluation` is the same for the coevaluation.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace TauCeti.FSymbols

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} {N : FusionRules ι}

section CommSemiring

variable [CommSemiring R]

/-- The involution `a ↦ bar a` of the labels gives duals of the simple objects of the model of `P`:
the unit occurs exactly once in `bar a ⊗ a`, and the zigzag scalar
`F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]`, `ā = bar a`, is a unit. -/
structure IsDuality (P : FSymbols R N) (bar : ι → ι) : Prop where
  /-- The map `bar` is an involution. -/
  involutive : Function.Involutive bar
  /-- The unit occurs exactly once in `bar a ⊗ a`. -/
  N_bar_self_unit (a : ι) : N.N (bar a) a N.unit = 1
  /-- The zigzag scalar is a unit. -/
  isUnit (a : ι) (i : Fin (N.N (bar a) a N.unit)) (k : Fin (N.N a (bar a) N.unit)) :
    IsUnit (P.F (bar a) a (bar a) (bar a) ⟨N.unit, i, N.unitLeft (bar a)⟩
      ⟨N.unit, k, N.unitRight (bar a)⟩)

/-- The unit occurs exactly once in `a ⊗ bar a`. -/
theorem IsDuality.N_self_bar_unit {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (a : ι) :
    N.N a (bar a) N.unit = 1 := by
  simpa only [h.involutive a] using h.N_bar_self_unit (bar a)

/-- The dual of the unit label is the unit label. -/
theorem IsDuality.bar_unit {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) :
    bar N.unit = N.unit := by
  by_contra hne
  exact one_ne_zero ((h.N_bar_self_unit N.unit).symm.trans (N.N_unit_right_of_ne _ _ hne))

/-- The unit occurs in `a' ⊗ a` if `a' = bar a`. -/
theorem IsDuality.N_bar_self_unit_pos {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') : 0 < N.N a' a N.unit := by
  subst ha
  exact (h.N_bar_self_unit a).symm ▸ one_pos

/-- The unit occurs in `a ⊗ a'` if `a' = bar a`. -/
theorem IsDuality.N_self_bar_unit_pos {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') : 0 < N.N a a' N.unit := by
  subst ha
  exact (h.N_self_bar_unit a).symm ▸ one_pos

/-- The zigzag scalar `s_a = F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]`, as a unit. -/
def IsDuality.scalar {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (a : ι) : Rˣ :=
  (h.isUnit a ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_self_bar_unit_pos rfl⟩).unit

private theorem IsDuality.subsingleton_bar_self {P : FSymbols R N} {bar : ι → ι}
    (h : P.IsDuality bar) {a a' : ι} (ha : bar a = a') : Subsingleton (Fin (N.N a' a N.unit)) := by
  subst ha
  exact Fin.subsingleton_iff_le_one.2 (h.N_bar_self_unit a).le

private theorem IsDuality.subsingleton_self_bar {P : FSymbols R N} {bar : ι → ι}
    (h : P.IsDuality bar) {a a' : ι} (ha : bar a = a') : Subsingleton (Fin (N.N a a' N.unit)) := by
  subst ha
  exact Fin.subsingleton_iff_le_one.2 (h.N_self_bar_unit a).le

/-- The defining property of `TauCeti.FSymbols.IsDuality.scalar`. The label `a'` is `bar a`; it is a
variable, so that the lemma also applies to `bar a` and its dual `a`. -/
theorem IsDuality.F_unit_eq_scalar {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') (i : Fin (N.N a' a N.unit)) (k : Fin (N.N a a' N.unit)) :
    P.F a' a a' a' ⟨N.unit, i, N.unitLeft a'⟩ ⟨N.unit, k, N.unitRight a'⟩ = h.scalar a := by
  have := h.subsingleton_bar_self ha
  have := h.subsingleton_self_bar ha
  subst ha
  rw [Subsingleton.elim i ⟨0, h.N_bar_self_unit_pos rfl⟩,
    Subsingleton.elim k ⟨0, h.N_self_bar_unit_pos rfl⟩]
  -- `scalar` is by definition the unit with this value.
  rfl

namespace Model

variable {P : PreFSymbols R N}

/-- The dual object of `X` with respect to an involution of the labels: its basis vectors of grade
`a` are those of `X` of grade `bar a`. -/
@[expose]
def dualObj (bar : ι → ι) (X : Model P) : Model P :=
  ⟨fun a ↦ X.basis (bar a)⟩

@[simp]
theorem dualObj_basis (bar : ι → ι) (X : Model P) (a : ι) :
    (X.dualObj bar).basis a = X.basis (bar a) :=
  (rfl)

/-- The dual object of the dual object is isomorphic to the object. -/
def dualObjDualObjIso {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) :
    (X.dualObj bar).dualObj bar ≅ X :=
  isoOfEquiv fun a ↦ Equiv.cast (congrArg X.basis (h a))

/-- The identification of the dual object of the dual object of `X` with `X` sends a basis vector of
grade `a` of the double dual to the same basis vector of `X`. -/
@[reassoc (attr := simp)]
theorem incl_comp_dualObjDualObjIso_hom {bar : ι → ι} (h : Function.Involutive bar) (X : Model P)
    (a : ι) (x : ((X.dualObj bar).dualObj bar).basis a) :
    incl ((X.dualObj bar).dualObj bar) ⟨a, x⟩ ≫ (X.dualObjDualObjIso h).hom =
      incl X ⟨a, cast (congrArg X.basis (h a)) x⟩ := by
  ext c i y
  obtain rfl := eq_of_simple_basis i
  rw [comp_apply, Matrix.mul_apply, Finset.sum_eq_single x, incl_apply, incl_apply,
    dualObjDualObjIso, isoOfEquiv_hom_apply, PEquiv.toMatrix_apply, ite_eq_left rfl, one_mul]
  · simp only [Equiv.toPEquiv_apply, Option.mem_some_iff, Sigma.mk.injEq, heq_eq_eq, true_and,
      eq_comm]
    -- `Equiv.cast` is `cast` by definition.
    rfl
  · intro z _ hz
    rw [incl_apply, ite_eq_right (by simpa using hz), zero_mul]
  · simp

/-- The inclusion into the dual object of `X` of the summand spanned by a basis vector `p` of `X`.
In the dual object `p` is a basis vector of grade `bar p.1`. -/
def dualIncl {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) (p : Σ a, X.basis a) :
    simple P (bar p.1) ⟶ X.dualObj bar :=
  incl (X.dualObj bar) ⟨bar p.1, cast (congrArg X.basis (h p.1).symm) p.2⟩

/-- The defining formula of `TauCeti.FSymbols.Model.dualIncl`. -/
theorem dualIncl_eq_incl {bar : ι → ι} (h : Function.Involutive bar) (X : Model P)
    (p : Σ a, X.basis a) :
    X.dualIncl h p =
      incl (X.dualObj bar) ⟨bar p.1, cast (congrArg X.basis (h p.1).symm) p.2⟩ :=
  (rfl)

/-- The projection of the dual object of `X` onto the summand spanned by a basis vector `p` of
`X`. -/
def dualProj {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) (p : Σ a, X.basis a) :
    X.dualObj bar ⟶ simple P (bar p.1) :=
  proj (X.dualObj bar) ⟨bar p.1, cast (congrArg X.basis (h p.1).symm) p.2⟩

/-- The defining formula of `TauCeti.FSymbols.Model.dualProj`. -/
theorem dualProj_eq_proj {bar : ι → ι} (h : Function.Involutive bar) (X : Model P)
    (p : Σ a, X.basis a) :
    X.dualProj h p =
      proj (X.dualObj bar) ⟨bar p.1, cast (congrArg X.basis (h p.1).symm) p.2⟩ :=
  (rfl)

/-- The projection onto a summand of the dual object is a retraction of its inclusion. -/
@[reassoc (attr := simp)]
theorem dualIncl_comp_dualProj {bar : ι → ι} (h : Function.Involutive bar) (X : Model P)
    (p : Σ a, X.basis a) : X.dualIncl h p ≫ X.dualProj h p = 𝟙 _ :=
  incl_comp_proj _

/-- By the definition of `simple`, both sides are subtypes of a one-point type, for the conditions
`b = bar a` and `bar b = a`. -/
private def simpleBasisEquivDualObj {bar : ι → ι} (h : Function.Involutive bar) (a b : ι) :
    (simple P (bar a)).basis b ≃ ((simple P a).dualObj bar).basis b :=
  Equiv.subtypeEquivRight fun _ ↦ h.eq_iff.symm

/-- The object `simple (bar a)` is the dual object of `simple a`: both have one basis vector, of
grade `bar a`. -/
def simpleIsoDualObj {bar : ι → ι} (h : Function.Involutive bar) (a : ι) :
    simple P (bar a) ≅ (simple P a).dualObj bar :=
  isoOfEquiv (simpleBasisEquivDualObj h a)

/-- The identification of `simple (bar a)` with the dual object of `simple a` is the inclusion of
its only summand. -/
theorem simpleIsoDualObj_hom {bar : ι → ι} (h : Function.Involutive bar) (a : ι) :
    (simpleIsoDualObj (P := P) h a).hom = (simple P a).dualIncl h ⟨a, default⟩ := by
  ext c i j
  obtain rfl := eq_of_simple_basis i
  have : Subsingleton (((simple P a).dualObj bar).basis (bar a)) :=
    (simpleBasisEquivDualObj h a (bar a)).symm.subsingleton
  rw [simpleIsoDualObj, isoOfEquiv_hom_apply_of_subsingleton, dualIncl_eq_incl, incl_apply]
  exact (ite_eq_left (congrArg (Sigma.mk _) (Subsingleton.elim _ _))).symm

/-- The inverse of the identification of `simple (bar a)` with the dual object of `simple a` is the
projection onto its only summand. -/
theorem simpleIsoDualObj_inv {bar : ι → ι} (h : Function.Involutive bar) (a : ι) :
    (simpleIsoDualObj (P := P) h a).inv = (simple P a).dualProj h ⟨a, default⟩ := by
  rw [← cancel_epi (simpleIsoDualObj h a).hom, Iso.hom_inv_id, simpleIsoDualObj_hom,
    dualIncl_comp_dualProj]

end Model

end CommSemiring

variable [CommRing R]

namespace Model

variable {P : PreFSymbols R N}

/-- The basis vectors of `X` are those of its dual object, with a basis vector of grade `a` of `X`
seen as one of grade `bar a`. -/
private def dualBasisEquiv {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) :
    (Σ a, X.basis a) ≃ Σ a, (X.dualObj bar).basis a where
  toFun p := ⟨bar p.1, cast (congrArg X.basis (h p.1).symm) p.2⟩
  invFun q := ⟨bar q.1, q.2⟩
  left_inv p := Sigma.ext (h p.1) (cast_heq _ _)
  right_inv q := Sigma.ext (h q.1) (cast_heq _ _)

/-- The dual object of `X` as a bicone over the objects `simple (bar p.1)`, for the basis vectors
`p` of `X`. -/
@[expose, simps]
def dualBicone {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) :
    Bicone fun p : Σ a, X.basis a ↦ simple P (bar p.1) where
  pt := X.dualObj bar
  π := X.dualProj h
  ι := X.dualIncl h
  -- By definition these are the projections and inclusions of `simpleBicone`, reindexed.
  ι_π := by exact ((X.dualObj bar).simpleBicone.whisker (dualBasisEquiv h X)).ι_π

/-- `TauCeti.FSymbols.Model.dualBicone` is a biproduct. -/
def dualBiconeIsBilimit {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) :
    (X.dualBicone h).IsBilimit :=
  (Bicone.whiskerIsBilimitIff _ (dualBasisEquiv h X)).symm (X.dualObj bar).simpleBiconeIsBilimit

end Model

namespace IsDuality

open Model

variable {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)

/-- The standard pairing: `simple (bar a)` is a right dual of `simple a`. -/
@[instance_reducible]
def simplePairing (a : ι) :
    ExactPairing (simple P.toPreFSymbols a) (simple P.toPreFSymbols (bar a)) :=
  P.standardFusionBasis.exactPairing isSplitSimpleFamily_simple a (bar a)
    ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_self_bar_unit_pos rfl⟩ (h.scalar a)
    (by rw [standardFusionBasis_fSymbols, h.F_unit_eq_scalar rfl])

/-- The evaluation of the standard pairing is the basis vector `φ^{āa→u}` of the standard fusion
basis. -/
theorem simplePairing_evaluation (a : ι) (i : Fin (N.N (bar a) a N.unit)) :
    @ExactPairing.evaluation _ _ _ (simple P.toPreFSymbols a) (simple P.toPreFSymbols (bar a))
      (h.simplePairing a) = P.standardFusionBasis.evaluation a (bar a) i := by
  have := h.subsingleton_bar_self (a := a) rfl
  rw [Subsingleton.elim i ⟨0, h.N_bar_self_unit_pos rfl⟩]
  exact P.standardFusionBasis.exactPairing_evaluation _ _ _ _ _ _ _

/-- The coevaluation of the standard pairing is the dual of the basis vector `φ^{aā→u}` of the
standard fusion basis, divided by the zigzag scalar. -/
theorem simplePairing_coevaluation (a : ι) (k : Fin (N.N a (bar a) N.unit)) :
    @ExactPairing.coevaluation _ _ _ (simple P.toPreFSymbols a) (simple P.toPreFSymbols (bar a))
      (h.simplePairing a) = (↑(h.scalar a)⁻¹ : R) •
        P.standardFusionBasis.coevaluation isSplitSimpleFamily_simple a (bar a) k := by
  have := h.subsingleton_self_bar (a := a) rfl
  rw [Subsingleton.elim k ⟨0, h.N_self_bar_unit_pos rfl⟩]
  exact P.standardFusionBasis.exactPairing_coevaluation _ _ _ _ _ _ _

/-- The pairing of an object of the model with its dual object: the sum of the standard pairings
over the basis vectors. -/
@[instance_reducible]
def exactPairing (X : Model P.toPreFSymbols) : ExactPairing X (X.dualObj bar) :=
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  X.simpleBiconeIsBilimit.exactPairing (X.dualBiconeIsBilimit h.involutive)

/-- On the summand of a basis vector `p` of `X`, the evaluation of the pairing of `X` with its dual
object is that of the standard pairing. -/
@[reassoc (attr := simp)]
theorem dualIncl_tensorHom_incl_evaluation (X : Model P.toPreFSymbols) (p : Σ a, X.basis a) :
    (X.dualIncl h.involutive p ⊗ₘ incl X p) ≫
        @ExactPairing.evaluation _ _ _ X (X.dualObj bar) (h.exactPairing X) =
      @ExactPairing.evaluation _ _ _ (simple P.toPreFSymbols p.1)
        (simple P.toPreFSymbols (bar p.1)) (h.simplePairing p.1) :=
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  -- The inclusions of the two bicones are `incl X` and `X.dualIncl h.involutive` by definition.
  X.simpleBiconeIsBilimit.ι_tensorHom_ι_exactPairing_evaluation
    (X.dualBiconeIsBilimit h.involutive) p

/-- On the summands of two different basis vectors of `X`, the evaluation of the pairing of `X` with
its dual object is zero. -/
@[reassoc (attr := simp)]
theorem dualIncl_tensorHom_incl_evaluation_of_ne (X : Model P.toPreFSymbols)
    {p q : Σ a, X.basis a} (hpq : p ≠ q) :
    (X.dualIncl h.involutive p ⊗ₘ incl X q) ≫
      @ExactPairing.evaluation _ _ _ X (X.dualObj bar) (h.exactPairing X) = 0 :=
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  -- As above, the inclusions of the two bicones are the given ones by definition.
  X.simpleBiconeIsBilimit.ι_tensorHom_ι_exactPairing_evaluation_of_ne
    (X.dualBiconeIsBilimit h.involutive) hpq

/-- The coevaluation of the pairing of `X` with its dual object is the sum over the basis vectors of
`X` of the coevaluations of the standard pairings. -/
theorem exactPairing_coevaluation (X : Model P.toPreFSymbols) :
    @ExactPairing.coevaluation _ _ _ X (X.dualObj bar) (h.exactPairing X) =
      ∑ p : Σ a, X.basis a,
        @ExactPairing.coevaluation _ _ _ (simple P.toPreFSymbols p.1)
          (simple P.toPreFSymbols (bar p.1)) (h.simplePairing p.1) ≫
            (incl X p ⊗ₘ X.dualIncl h.involutive p) :=
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  -- As above, the inclusions of the two bicones are the given ones by definition.
  X.simpleBiconeIsBilimit.exactPairing_coevaluation (X.dualBiconeIsBilimit h.involutive)

/-- The evaluation of the pairing of `X` with its dual object is the sum over the basis vectors of
`X` of the evaluations of the standard pairings. -/
theorem exactPairing_evaluation (X : Model P.toPreFSymbols) :
    @ExactPairing.evaluation _ _ _ X (X.dualObj bar) (h.exactPairing X) =
      ∑ p : Σ a, X.basis a, (X.dualProj h.involutive p ⊗ₘ proj X p) ≫
        @ExactPairing.evaluation _ _ _ (simple P.toPreFSymbols p.1)
          (simple P.toPreFSymbols (bar p.1)) (h.simplePairing p.1) :=
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  -- As above, for the projections of the two bicones.
  X.simpleBiconeIsBilimit.exactPairing_evaluation (X.dualBiconeIsBilimit h.involutive)

/-- The coevaluation of the pairing of `simple a` with its dual object is that of the standard
pairing, under the identification of the dual object with `simple (bar a)`. -/
theorem exactPairing_simple_coevaluation (a : ι) :
    @ExactPairing.coevaluation _ _ _ (simple P.toPreFSymbols a)
        ((simple P.toPreFSymbols a).dualObj bar) (h.exactPairing (simple P.toPreFSymbols a)) =
      @ExactPairing.coevaluation _ _ _ (simple P.toPreFSymbols a) (simple P.toPreFSymbols (bar a))
          (h.simplePairing a) ≫
        simple P.toPreFSymbols a ◁ (simpleIsoDualObj h.involutive a).hom := by
  rw [exactPairing_coevaluation, simpleIsoDualObj_hom, ← MonoidalCategory.id_tensorHom,
    ← incl_simple]
  -- The only basis vector of `simple a` is `⟨a, default⟩`.
  exact Fintype.sum_unique _

/-- The pairing of `simple a` with its dual object is the standard pairing of `simple a` with
`simple (bar a)`, under the identification of the dual object with `simple (bar a)`. -/
@[reassoc (attr := simp)]
theorem simpleIsoDualObj_hom_whiskerRight_evaluation (a : ι) :
    (simpleIsoDualObj h.involutive a).hom ▷ simple P.toPreFSymbols a ≫
        @ExactPairing.evaluation _ _ _ (simple P.toPreFSymbols a)
          ((simple P.toPreFSymbols a).dualObj bar) (h.exactPairing (simple P.toPreFSymbols a)) =
      @ExactPairing.evaluation _ _ _ (simple P.toPreFSymbols a) (simple P.toPreFSymbols (bar a))
        (h.simplePairing a) := by
  rw [simpleIsoDualObj_hom, ← MonoidalCategory.tensorHom_id, ← incl_simple]
  exact h.dualIncl_tensorHom_incl_evaluation _ ⟨a, default⟩

/-- The model of F-symbols is right rigid if the labels have an involution for which the zigzag
scalars are units. The right dual of an object is its dual object. -/
@[expose, instance_reducible]
def rightRigidCategory : RightRigidCategory (Model P.toPreFSymbols) where
  rightDual X :=
    { rightDual := X.dualObj bar
      exact := h.exactPairing X }

/-- **The model of F-symbols is rigid** if the labels have an involution for which the zigzag
scalars are units. The right and the left dual of an object are its dual object; the pairing for
the left dual comes from the isomorphism of an object with its double dual. -/
@[expose, instance_reducible]
def rigidCategory : RigidCategory (Model P.toPreFSymbols) :=
  let _ := h.rightRigidCategory
  rigidCategoryOfIsoDoubleRightDual fun X ↦ (X.dualObjDualObjIso h.involutive).symm

/-- The right dual of `X` in `TauCeti.FSymbols.IsDuality.rigidCategory` is its dual object, with the
pairing `TauCeti.FSymbols.IsDuality.exactPairing`. -/
theorem rigidCategory_rightDual (X : Model P.toPreFSymbols) :
    h.rigidCategory.rightDual X =
      { rightDual := X.dualObj bar
        exact := h.exactPairing X } :=
  (rfl)

/-- The left dual of `X` in `TauCeti.FSymbols.IsDuality.rigidCategory` is its dual object, with the
pairing of the dual object with its dual object `X`. -/
theorem rigidCategory_leftDual (X : Model P.toPreFSymbols) :
    h.rigidCategory.leftDual X =
      { leftDual := X.dualObj bar
        exact :=
          let _ := h.exactPairing (X.dualObj bar)
          exactPairingCongrRight (X.dualObjDualObjIso h.involutive).symm } :=
  (rfl)

end IsDuality

end TauCeti.FSymbols

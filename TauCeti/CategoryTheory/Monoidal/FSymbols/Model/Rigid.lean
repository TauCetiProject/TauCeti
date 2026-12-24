/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct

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
* `TauCeti.FSymbols.Model.dualObj`: the dual object.
* `TauCeti.FSymbols.IsDuality.exactPairing`: the pairing of an object with its dual object.
* `TauCeti.FSymbols.IsDuality.rigidCategory`: the model is rigid.

## Main results

* `TauCeti.FSymbols.IsDuality.dualIncl_tensorHom_incl_evaluation`: on the summand of each basis
  vector the pairing is the standard one, and
  `TauCeti.FSymbols.IsDuality.dualIncl_tensorHom_incl_evaluation_of_ne`: on the summands of two
  different basis vectors it is zero.
* `TauCeti.FSymbols.IsDuality.dualObjSimpleIso_hom_whiskerRight_evaluation`: the pairing of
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
  N_unit (a : ι) : N.N (bar a) a N.unit = 1
  /-- The zigzag scalar is a unit. -/
  isUnit (a : ι) (i : Fin (N.N (bar a) a N.unit)) (k : Fin (N.N a (bar a) N.unit)) :
    IsUnit (P.F (bar a) a (bar a) (bar a) ⟨N.unit, i, N.unitLeft (bar a)⟩
      ⟨N.unit, k, N.unitRight (bar a)⟩)

/-- The unit occurs exactly once in `a ⊗ bar a`. -/
theorem IsDuality.N_unit_right {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (a : ι) :
    N.N a (bar a) N.unit = 1 := by
  simpa only [h.involutive a] using h.N_unit (bar a)

/-- The dual of the unit label is the unit label. -/
theorem IsDuality.bar_unit {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) :
    bar N.unit = N.unit := by
  by_contra hne
  exact one_ne_zero ((h.N_unit N.unit).symm.trans (N.N_unit_right_of_ne _ _ hne))

/-- The unit occurs in `a' ⊗ a` if `a' = bar a`. -/
theorem IsDuality.N_unit_pos {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) {a a' : ι}
    (ha : bar a = a') : 0 < N.N a' a N.unit := by
  subst ha
  exact (h.N_unit a).symm ▸ one_pos

/-- The unit occurs in `a ⊗ a'` if `a' = bar a`. -/
theorem IsDuality.N_unit_right_pos {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') : 0 < N.N a a' N.unit := by
  subst ha
  exact (h.N_unit_right a).symm ▸ one_pos

/-- The zigzag scalar `s_a = F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]`, as a unit. -/
def IsDuality.scalar {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (a : ι) : Rˣ :=
  (h.isUnit a ⟨0, h.N_unit_pos rfl⟩ ⟨0, h.N_unit_right_pos rfl⟩).unit

/-- The defining property of `TauCeti.FSymbols.IsDuality.scalar`. The label `a'` is `bar a`; it is a
variable, so that the lemma also applies to `bar a` and its dual `a`. -/
theorem IsDuality.F_unit_eq_scalar {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') (i : Fin (N.N a' a N.unit)) (k : Fin (N.N a a' N.unit)) :
    P.F a' a a' a' ⟨N.unit, i, N.unitLeft a'⟩ ⟨N.unit, k, N.unitRight a'⟩ = h.scalar a := by
  subst ha
  obtain rfl : i = ⟨0, h.N_unit_pos rfl⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (i.isLt.trans_eq (h.N_unit a)))
  obtain rfl : k = ⟨0, h.N_unit_right_pos rfl⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (k.isLt.trans_eq (h.N_unit_right a)))
  -- `scalar` is by definition the unit with this value.
  rfl

end CommSemiring

variable [CommRing R]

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

/-- The basis vectors of the dual object of `X` are those of `X`, with a basis vector of grade `a`
of the dual object seen as one of grade `bar a` of `X`. -/
private def dualIndexEquiv {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) :
    (Σ a, (X.dualObj bar).basis a) ≃ Σ a, X.basis a :=
  Equiv.sigmaCongrLeft (β := X.basis) h.toPerm

private theorem simple_dualIndexEquiv {bar : ι → ι} (h : Function.Involutive bar) (X : Model P)
    (q : Σ a, (X.dualObj bar).basis a) :
    simple P (bar (dualIndexEquiv h X q).1) = simple P q.1 :=
  congrArg (simple P) (h q.1)

/-- The dual object of `X` is the biproduct of the `simple (bar p.1)` over the basis vectors `p`
of `X`. -/
def dualObjIsoBiproduct {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) :
    X.dualObj bar ≅ ⨁ fun p : Σ a, X.basis a ↦ simple P (bar p.1) :=
  (X.dualObj bar).isoBiproduct ≪≫
    biproduct.whiskerEquiv (g := fun p : Σ a, X.basis a ↦ simple P (bar p.1))
      (dualIndexEquiv h X) fun q ↦ eqToIso (simple_dualIndexEquiv h X q)

/-- The inclusion into the dual object of `X` of the summand spanned by a basis vector `p`
of `X`. -/
def dualIncl {bar : ι → ι} (h : Function.Involutive bar) (X : Model P) (p : Σ a, X.basis a) :
    simple P (bar p.1) ⟶ X.dualObj bar :=
  biproduct.ι (fun p : Σ a, X.basis a ↦ simple P (bar p.1)) p ≫ (X.dualObjIsoBiproduct h).inv

private theorem dualIncl_dualIndexEquiv {bar : ι → ι} (h : Function.Involutive bar) (X : Model P)
    (q : Σ a, (X.dualObj bar).basis a) :
    X.dualIncl h (dualIndexEquiv h X q) =
      eqToHom (simple_dualIndexEquiv h X q) ≫ incl (X.dualObj bar) q := by
  have hq : biproduct.ι (fun p : Σ a, X.basis a ↦ simple P (bar p.1)) (dualIndexEquiv h X q) ≫
      (biproduct.whiskerEquiv (f := fun q : Σ a, (X.dualObj bar).basis a ↦ simple P q.1)
        (g := fun p : Σ a, X.basis a ↦ simple P (bar p.1)) (dualIndexEquiv h X)
        fun q ↦ eqToIso (simple_dualIndexEquiv h X q)).inv =
      eqToHom (simple_dualIndexEquiv h X q) ≫
        biproduct.ι (fun q : Σ a, (X.dualObj bar).basis a ↦ simple P q.1) q := by
    rw [Iso.comp_inv_eq, Category.assoc, biproduct.whiskerEquiv_hom, biproduct.ι_desc,
      eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [dualIncl, dualObjIsoBiproduct, Iso.trans_inv, reassoc_of% hq, isoBiproduct_inv,
    biproduct.ι_desc]

/-- The inclusion into the dual object of `X` of the summand of a basis vector `p` of `X` is the
inclusion of the summand of `p`, as a basis vector of grade `bar p.1` of the dual object. -/
theorem dualIncl_eq_incl {bar : ι → ι} (h : Function.Involutive bar) (X : Model P)
    (p : Σ a, X.basis a) :
    X.dualIncl h p =
      incl (X.dualObj bar) ⟨bar p.1, cast (congrArg X.basis (h p.1).symm) p.2⟩ := by
  have hincl {q q' : Σ a, (X.dualObj bar).basis a} (hq : q' = q) :
      eqToHom (congrArg (fun q ↦ simple P q.1) hq) ≫ incl (X.dualObj bar) q =
        incl (X.dualObj bar) q' := by
    subst hq
    simp
  obtain ⟨q, rfl⟩ := (dualIndexEquiv h X).surjective p
  rw [dualIncl_dualIndexEquiv]
  have hq : (⟨bar (bar q.1), cast (congrArg X.basis (h (bar q.1)).symm) q.2⟩ :
      Σ a, (X.dualObj bar).basis a) = q :=
    Sigma.ext (h q.1) (cast_heq _ _)
  exact hincl hq

/-- The object `simple a` has one basis vector in total. -/
instance uniqueSigmaSimpleBasis (a : ι) : Unique (Σ b, (simple P a).basis b) where
  default := ⟨a, default⟩
  uniq := by
    rintro ⟨b, i⟩
    obtain rfl := eq_of_simple_basis i
    rw [Subsingleton.elim i default]

/-- The inclusion of the only summand of `simple a` is the identity. -/
theorem incl_simple (a : ι) : incl (simple P a) ⟨a, default⟩ = 𝟙 (simple P a) := by
  ext c i j
  obtain rfl := eq_of_simple_basis i
  rw [incl_apply, id_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
    Subsingleton.elim j default, ite_eq_left rfl]

/-- The dual object of `simple a` is `simple (bar a)`. -/
def dualObjSimpleIso {bar : ι → ι} (h : Function.Involutive bar) (a : ι) :
    simple P (bar a) ≅ (simple P a).dualObj bar where
  hom := (simple P a).dualIncl h ⟨a, default⟩
  inv := ((simple P a).dualObjIsoBiproduct h).hom ≫
    biproduct.π (fun p : Σ b, (simple P a).basis b ↦ simple P (bar p.1)) ⟨a, default⟩
  hom_inv_id := by
    rw [dualIncl, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
  inv_hom_id := by
    -- `⟨a, default⟩` is the only summand.
    have hπ : biproduct.π (fun p : Σ b, (simple P a).basis b ↦ simple P (bar p.1)) ⟨a, default⟩ ≫
        biproduct.ι (fun p : Σ b, (simple P a).basis b ↦ simple P (bar p.1)) ⟨a, default⟩ =
          𝟙 _ := by
      refine biproduct.hom_ext' _ _ fun q ↦ ?_
      obtain rfl : q = ⟨a, default⟩ := Unique.eq_default q
      rw [biproduct.ι_π_self_assoc, Category.comp_id]
    rw [dualIncl, Category.assoc, reassoc_of% hπ, Iso.hom_inv_id]

/-- The identification of `simple (bar a)` with the dual object of `simple a` is the inclusion of
its only summand. -/
theorem dualObjSimpleIso_hom {bar : ι → ι} (h : Function.Involutive bar) (a : ι) :
    (dualObjSimpleIso (P := P) h a).hom = (simple P a).dualIncl h ⟨a, default⟩ :=
  (rfl)

end Model

namespace IsDuality

open Model

variable {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)

/-- The standard pairing: `simple (bar a)` is a right dual of `simple a`. -/
@[instance_reducible]
def simplePairing (a : ι) :
    ExactPairing (simple P.toPreFSymbols a) (simple P.toPreFSymbols (bar a)) :=
  P.standardFusionBasis.exactPairing isSplitSimpleFamily_simple a (bar a)
    ⟨0, (h.N_unit a).symm ▸ one_pos⟩ ⟨0, (h.N_unit_right a).symm ▸ one_pos⟩ (h.isUnit a _ _).unit
    (by rw [standardFusionBasis_fSymbols, IsUnit.unit_spec])

/-- The evaluation of the standard pairing is the basis vector `φ^{āa→u}` of the standard fusion
basis. -/
theorem simplePairing_evaluation (a : ι) (i : Fin (N.N (bar a) a N.unit)) :
    (h.simplePairing a).evaluation' = P.standardFusionBasis.evaluation a (bar a) i := by
  obtain rfl : i = ⟨0, (h.N_unit a).symm ▸ one_pos⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (i.isLt.trans_eq (h.N_unit a)))
  exact P.standardFusionBasis.exactPairing_evaluation _ _ _ _ _ _ _

/-- The coevaluation of the standard pairing is the dual of the basis vector `φ^{aā→u}` of the
standard fusion basis, divided by the zigzag scalar `s`. -/
theorem simplePairing_coevaluation (a : ι) (i : Fin (N.N (bar a) a N.unit))
    (k : Fin (N.N a (bar a) N.unit)) (s : Rˣ)
    (hs : P.F (bar a) a (bar a) (bar a) ⟨N.unit, i, N.unitLeft (bar a)⟩
      ⟨N.unit, k, N.unitRight (bar a)⟩ = s) :
    (h.simplePairing a).coevaluation' =
      (↑s⁻¹ : R) • P.standardFusionBasis.coevaluation isSplitSimpleFamily_simple a (bar a) k := by
  obtain rfl : i = ⟨0, (h.N_unit a).symm ▸ one_pos⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (i.isLt.trans_eq (h.N_unit a)))
  obtain rfl : k = ⟨0, (h.N_unit_right a).symm ▸ one_pos⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (k.isLt.trans_eq (h.N_unit_right a)))
  obtain rfl : (h.isUnit a _ _).unit = s := Units.ext hs
  exact P.standardFusionBasis.exactPairing_coevaluation _ _ _ _ _ _ _

/-- The pairing of an object of the model with its dual object: the sum of the standard pairings
over the basis vectors. -/
@[instance_reducible]
def exactPairing (X : Model P.toPreFSymbols) : ExactPairing X (X.dualObj bar) :=
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  exactPairingCongr X.isoBiproduct (X.dualObjIsoBiproduct h.involutive)

/-- On the summands of the basis vectors `p` and `q` of `X`, the evaluation of the pairing of `X`
with its dual object is that of the pairing of the biproducts. -/
private theorem dualIncl_tensorHom_incl_evaluation_eq (X : Model P.toPreFSymbols)
    (p q : Σ a, X.basis a) :
    (X.dualIncl h.involutive p ⊗ₘ incl X q) ≫ (h.exactPairing X).evaluation' =
      (let _ (p : Σ a, X.basis a) := h.simplePairing p.1
      (biproduct.ι (fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols (bar p.1)) p ⊗ₘ
        biproduct.ι (fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols p.1) q) ≫
          ε_ (⨁ fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols p.1)
            (⨁ fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols (bar p.1))) := by
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  have hε : (h.exactPairing X).evaluation' = ((X.dualObjIsoBiproduct h.involutive).hom ⊗ₘ
      X.isoBiproduct.hom) ≫ ε_ (⨁ fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols p.1)
        (⨁ fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols (bar p.1)) := by
    rw [tensorHom_def', Category.assoc]
    exact exactPairingCongr_evaluation _ _
  have hι : incl X q ≫ X.isoBiproduct.hom =
      biproduct.ι (fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols p.1) q := by
    rw [← Iso.eq_comp_inv, isoBiproduct_inv, biproduct.ι_desc]
  rw [hε, tensorHom_comp_tensorHom_assoc, hι, dualIncl, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- On the summand of a basis vector `p` of `X`, the evaluation of the pairing of `X` with its dual
object is that of the standard pairing. -/
theorem dualIncl_tensorHom_incl_evaluation (X : Model P.toPreFSymbols) (p : Σ a, X.basis a) :
    (X.dualIncl h.involutive p ⊗ₘ incl X p) ≫ (h.exactPairing X).evaluation' =
      (h.simplePairing p.1).evaluation' := by
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  rw [dualIncl_tensorHom_incl_evaluation_eq]
  exact ExactPairing.biproduct_ι_tensorHom_biproduct_ι_evaluation p

/-- On the summands of two different basis vectors of `X`, the evaluation of the pairing of `X` with
its dual object is zero. -/
theorem dualIncl_tensorHom_incl_evaluation_of_ne (X : Model P.toPreFSymbols)
    {p q : Σ a, X.basis a} (hpq : p ≠ q) :
    (X.dualIncl h.involutive p ⊗ₘ incl X q) ≫ (h.exactPairing X).evaluation' = 0 := by
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  rw [dualIncl_tensorHom_incl_evaluation_eq]
  exact ExactPairing.biproduct_ι_tensorHom_biproduct_ι_evaluation_of_ne hpq

/-- The coevaluation of the pairing of `X` with its dual object is the sum over the basis vectors of
`X` of the coevaluations of the standard pairings. -/
theorem exactPairing_coevaluation (X : Model P.toPreFSymbols) :
    (h.exactPairing X).coevaluation' = ∑ p : Σ a, X.basis a,
      (h.simplePairing p.1).coevaluation' ≫ (incl X p ⊗ₘ X.dualIncl h.involutive p) := by
  let _ (p : Σ a, X.basis a) := h.simplePairing p.1
  have hη : (h.exactPairing X).coevaluation' =
      η_ (⨁ fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols p.1)
        (⨁ fun p : Σ a, X.basis a ↦ simple P.toPreFSymbols (bar p.1)) ≫
      (X.isoBiproduct.inv ⊗ₘ (X.dualObjIsoBiproduct h.involutive).inv) := by
    rw [tensorHom_def']
    exact exactPairingCongr_coevaluation _ _
  rw [hη, ExactPairing.biproduct_coevaluation, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, isoBiproduct_inv, biproduct.ι_desc,
    dualIncl]
  -- Both sides are now the same composite; the left one is written with the family of pairings.
  rfl

/-- The coevaluation of the pairing of `simple a` with its dual object is that of the standard
pairing, under the identification of the dual object with `simple (bar a)`. -/
theorem exactPairing_simple_coevaluation (a : ι) :
    (h.exactPairing (simple P.toPreFSymbols a)).coevaluation' =
      (h.simplePairing a).coevaluation' ≫
        simple P.toPreFSymbols a ◁ (dualObjSimpleIso h.involutive a).hom := by
  rw [exactPairing_coevaluation, dualObjSimpleIso_hom, ← MonoidalCategory.id_tensorHom,
    ← incl_simple]
  -- The only basis vector of `simple a` is `⟨a, default⟩`.
  exact Fintype.sum_unique _

/-- The pairing of `simple a` with its dual object is the standard pairing of `simple a` with
`simple (bar a)`, under the identification of the dual object with `simple (bar a)`. -/
theorem dualObjSimpleIso_hom_whiskerRight_evaluation (a : ι) :
    (dualObjSimpleIso h.involutive a).hom ▷ simple P.toPreFSymbols a ≫
      (h.exactPairing (simple P.toPreFSymbols a)).evaluation' =
        (h.simplePairing a).evaluation' := by
  rw [dualObjSimpleIso_hom, ← MonoidalCategory.tensorHom_id, ← incl_simple]
  exact h.dualIncl_tensorHom_incl_evaluation _ ⟨a, default⟩

/-- **The model of F-symbols is rigid** if the labels have an involution for which the zigzag
scalars are units. The right and the left dual of an object are its dual object. -/
@[expose, instance_reducible]
def rigidCategory : RigidCategory (Model P.toPreFSymbols) where
  rightDual X :=
    { rightDual := X.dualObj bar
      exact := h.exactPairing X }
  leftDual X :=
    { leftDual := X.dualObj bar
      exact :=
        let _ := h.exactPairing (X.dualObj bar)
        exactPairingCongrRight (X.dualObjDualObjIso h.involutive).symm }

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

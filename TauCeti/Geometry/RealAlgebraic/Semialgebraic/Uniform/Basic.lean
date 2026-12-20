/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RealClosure.Hom
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Finite.Sum

/-!
# Uniformly semialgebraic families

A single test on the signs of integer polynomials describes a uniformly semialgebraic
property in every ordered real closed field of a given universe. The parameters may be
indexed by an infinite type. Only finitely many appear in the test.

`IsUniformlySemialgebraic.combine` and `IsUniformlySemialgebraic.comp_aeval` give Boolean
operations and substitution, and by `IsUniformlySemialgebraic.exists_finset_congr` such a property
depends on finitely many coordinates. For a polynomial in one more variable, we can split a test
according to the degree after specialization. This makes the signs at both ends of the
line accessible even when the formal leading coefficient vanishes.

See J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, §1.4, for Boolean
combinations with integer coefficients. For a prior Lean formalization see B. Braams,
`lean-POLY` (ee86ee8), `POLY/Semialgebraic/Uniform.lean`.
-/

public section

namespace TauCeti

open Polynomial hiding aeval
open MvPolynomial (aeval)
open SignType

universe u

variable {σ τ : Type*}

/-- A predicate on points indexed by `σ` in each ordered real closed field of universe `u`. -/
abbrev RealClosedPred (σ : Type*) : Type _ :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
    (σ → R) → Prop

/-- A property is uniformly semialgebraic if the same finite list of integer polynomials
and the same condition on their signs decide it in every ordered real closed field. -/
def IsUniformlySemialgebraic (S : RealClosedPred.{u} σ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℤ) (Φ : (Fin m → SignType) → Prop),
    ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : σ → R), S R x ↔ Φ fun i => sign (aeval x (p i))

/-- A uniform sign description with a finite ordinal indexing the polynomials. -/
theorem isUniformlySemialgebraic_def {S : RealClosedPred.{u} σ} :
    IsUniformlySemialgebraic S ↔
      ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℤ) (Φ : (Fin m → SignType) → Prop),
        ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
          (x : σ → R), S R x ↔ Φ fun i => sign (aeval x (p i)) := (Iff.rfl)

/-- Any condition on the signs of finitely many integer polynomials is uniform. -/
theorem isUniformlySemialgebraic_sign {ι : Type*} [Finite ι] (p : ι → MvPolynomial σ ℤ)
    (Φ : (ι → SignType) → Prop) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x => Φ fun i => sign (aeval x (p i)) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨m, p ∘ e.symm, fun s => Φ (s ∘ e), fun R _ _ _ _ x => by simp [Function.comp_def]⟩

/-- A constant property is uniformly semialgebraic, with an empty list of polynomials. -/
@[simp]
theorem isUniformlySemialgebraic_const (P : Prop) :
    IsUniformlySemialgebraic.{u} (σ := σ) fun _ _ _ _ _ _ => P :=
  ⟨0, Fin.elim0, fun _ => P, fun _ _ _ _ _ _ => Iff.rfl⟩

namespace IsUniformlySemialgebraic

variable {S T : RealClosedPred.{u} σ}

/-- Uniform semialgebraicity is preserved by pointwise equivalence in every field. -/
theorem congr (hS : IsUniformlySemialgebraic S)
    (h : ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : σ → R), S R x ↔ T R x) :
    IsUniformlySemialgebraic T := by
  obtain ⟨m, p, Φ, hp⟩ := hS
  exact ⟨m, p, Φ, fun R _ _ _ _ x => (h R x).symm.trans (hp R x)⟩

/-- A fixed Boolean combination of finitely many uniformly semialgebraic properties is
uniformly semialgebraic. -/
theorem combine {ι : Type*} [Finite ι] {U : ι → RealClosedPred.{u} σ}
    (hU : ∀ i, IsUniformlySemialgebraic (U i)) (F : (ι → Prop) → Prop) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => F fun i => U i R x := by
  choose m p Φ h using hU
  exact (isUniformlySemialgebraic_sign (ι := Σ i, Fin (m i)) (fun k => p k.1 k.2)
    fun s => F fun i => Φ i fun j => s ⟨i, j⟩).congr fun R _ _ _ _ x => by simp only [h]

/-- A disjunction of two uniformly semialgebraic properties is uniformly semialgebraic. -/
theorem or (hS : IsUniformlySemialgebraic S) (hT : IsUniformlySemialgebraic T) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => S R x ∨ T R x :=
  combine (U := fun b : Bool => bif b then S else T) (Bool.rec hT hS)
    fun t => t true ∨ t false

/-- It suffices to give a uniform description on each member of a finite uniform cover.
The descriptions need only agree with the target on their own pieces. -/
theorem of_finite_cover {ι : Type*} [Finite ι] {U : ι → RealClosedPred.{u} σ}
    (hU : ∀ i, IsUniformlySemialgebraic (U i))
    (cover : ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : σ → R), ∃ i, U i R x)
    (h : ∀ i, ∃ T : RealClosedPred.{u} σ, IsUniformlySemialgebraic T ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (x : σ → R), U i R x → (T R x ↔ S R x)) :
    IsUniformlySemialgebraic S := by
  choose V hV heq using h
  refine (combine (U := Sum.elim U V) (Sum.rec hU hV)
    fun t => ∃ i, t (.inl i) ∧ t (.inr i)).congr fun R _ _ _ _ x => ?_
  constructor
  · rintro ⟨i, hi, hv⟩
    exact (heq i R x hi).mp hv
  · intro hs
    obtain ⟨i, hi⟩ := cover R x
    exact ⟨i, hi, (heq i R x hi).mpr hs⟩

/-- Substitution of integer polynomials preserves uniform semialgebraicity. -/
theorem comp_aeval (hS : IsUniformlySemialgebraic S) (q : σ → MvPolynomial τ ℤ) :
    IsUniformlySemialgebraic fun R _ _ _ _ (y : τ → R) => S R fun i => aeval y (q i) := by
  obtain ⟨m, p, Φ, h⟩ := hS
  exact ⟨m, fun i => aeval q (p i), Φ, fun R _ _ _ _ y => by
    simp only [h, MvPolynomial.comp_aeval_apply]⟩

/-- Renaming variables along an arbitrary map preserves uniform semialgebraicity. -/
theorem comp (hS : IsUniformlySemialgebraic S) (g : σ → τ) :
    IsUniformlySemialgebraic fun R _ _ _ _ (x : τ → R) => S R (x ∘ g) := by
  simpa only [MvPolynomial.aeval_X, Function.comp_def] using
    hS.comp_aeval (fun i => MvPolynomial.X (g i))

/-- A uniformly semialgebraic property depends on finitely many coordinates, which are the same for
all ordered real closed fields. -/
theorem exists_finset_congr (hS : IsUniformlySemialgebraic S) :
    ∃ t : Finset σ, ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R] {x y : σ → R}, (∀ i ∈ t, x i = y i) → (S R x ↔ S R y) := by
  classical
  obtain ⟨m, p, Φ, h⟩ := hS
  refine ⟨Finset.univ.biUnion fun i => (p i).vars, fun R _ _ _ _ x y hxy => ?_⟩
  rw [h, h]
  refine iff_of_eq (congrArg Φ (funext fun i => congrArg sign ?_))
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr' rfl (fun j hj _ => hxy j <|
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩) rfl

/-- Specializing a uniformly semialgebraic family to one field gives a semialgebraic set. -/
theorem isSemialgebraic (hS : IsUniformlySemialgebraic S) (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] :
    IsSemialgebraic {x : σ → R | S R x} := by
  obtain ⟨m, p, Φ, h⟩ := hS
  simp only [h, MvPolynomial.aeval_eq_eval₂_intCastRingHom, MvPolynomial.eval₂_eq_eval_map]
  exact isSemialgebraic_setOf_sign_eval _ Φ

/-- A ring homomorphism between ordered real closed fields in the same universe preserves
and reflects every uniformly semialgebraic property. -/
theorem apply_comp_ringHom_iff (hS : IsUniformlySemialgebraic S)
    {R R' : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R']
    (f : R →+* R') (x : σ → R) :
    S R' (f ∘ x) ↔ S R x := by
  obtain ⟨m, p, Φ, h⟩ := hS
  simp only [h, MvPolynomial.aeval_ringHom_comp, f.strictMono_of_isRealClosed.sign_comp]

end IsUniformlySemialgebraic

/-! ## Specializing polynomial families -/

/-- Vanishing of the coefficients with indices in any set is a uniform condition. -/
theorem _root_.Polynomial.isUniformlySemialgebraic_forall_coeff_eq_zero
    (P : (MvPolynomial σ ℤ)[X]) (s : Set ℕ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x => ∀ n ∈ s, aeval x (P.coeff n) = 0 := by
  refine (isUniformlySemialgebraic_sign (ι := P.support) (fun n => P.coeff n)
    fun ε => ∀ n : P.support, n.val ∈ s → ε n = 0).congr fun R _ _ _ _ x => ?_
  simp only [sign_eq_zero_iff, Subtype.forall]
  refine ⟨fun h n hn => ?_, fun h n _ hn => h n hn⟩
  by_cases h0 : n ∈ P.support
  · exact h n h0 hn
  · simp [notMem_support_iff.mp h0]

/-- Having a prescribed degree after specialization is uniform. The zero polynomial has
natural degree zero. -/
theorem _root_.Polynomial.isUniformlySemialgebraic_natDegree_map_eq
    (P : (MvPolynomial σ ℤ)[X]) (d : ℕ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      (P.map (aeval x).toRingHom).natDegree = d := by
  have hle (e : ℕ) : IsUniformlySemialgebraic.{u} (σ := σ) fun _ _ _ _ _ x =>
      (P.map (aeval x).toRingHom).natDegree ≤ e :=
    (P.isUniformlySemialgebraic_forall_coeff_eq_zero (Set.Ioi e)).congr fun R _ _ _ _ x => by
      simp [natDegree_le_iff_coeff_eq_zero]
  cases d with
  | zero => exact (hle 0).congr fun R _ _ _ _ x => by simp
  | succ d =>
    exact (IsUniformlySemialgebraic.combine (fun b : Bool => hle (bif b then d + 1 else d))
      fun T => T true ∧ ¬ T false).congr fun R _ _ _ _ x => by
        simp only [Bool.cond_true, Bool.cond_false]
        omega

/-- To describe a property uniformly, one may work separately at each possible degree of a
specialization of `P`. -/
theorem _root_.Polynomial.isUniformlySemialgebraic_of_natDegree_map
    {S : RealClosedPred.{u} σ} (P : (MvPolynomial σ ℤ)[X])
    (h : ∀ d ≤ P.natDegree, ∃ T : RealClosedPred.{u} σ, IsUniformlySemialgebraic T ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (x : σ → R), (P.map (aeval x).toRingHom).natDegree = d → (T R x ↔ S R x)) :
    IsUniformlySemialgebraic S := by
  refine .of_finite_cover
    (fun d : Fin (P.natDegree + 1) => P.isUniformlySemialgebraic_natDegree_map_eq d)
    (fun R _ _ _ _ x => ⟨⟨_, Nat.lt_succ_of_le natDegree_map_le⟩, rfl⟩) ?_
  exact fun d => h d (Nat.le_of_lt_succ d.isLt)

-- Both ends use the coefficient at the specialized degree, weighted by a power of ±1.
private theorem isUniformlySemialgebraic_sign_leadingCoeff_mul_pow_map
    (P : (MvPolynomial σ ℤ)[X]) (a : ℤ) (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun R _ _ _ _ x =>
      sign ((P.map (aeval x).toRingHom).leadingCoeff *
        (a : R) ^ (P.map (aeval x).toRingHom).natDegree) = ε := by
  refine P.isUniformlySemialgebraic_of_natDegree_map fun d _ => ⟨_, isUniformlySemialgebraic_sign
    (fun _ : Unit => P.coeff d * (a : MvPolynomial σ ℤ) ^ d) (fun s => s () = ε),
    fun R _ _ _ _ x hd => ?_⟩
  rw [← coeff_natDegree, hd, coeff_map]
  simp

/-- Prescribing the sign at positive infinity is uniform, even when the degree drops. -/
theorem _root_.Polynomial.isUniformlySemialgebraic_sign_leadingCoeff_map
    (P : (MvPolynomial σ ℤ)[X]) (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      sign (P.map (aeval x).toRingHom).leadingCoeff = ε := by
  simpa using isUniformlySemialgebraic_sign_leadingCoeff_mul_pow_map.{u} P 1 ε

/-- Prescribing the sign at negative infinity takes the parity of the specialized degree
into account. -/
theorem _root_.Polynomial.isUniformlySemialgebraic_sign_leadingCoeff_mul_neg_one_pow_map
    (P : (MvPolynomial σ ℤ)[X]) (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      sign ((P.map (aeval x).toRingHom).leadingCoeff *
        (-1) ^ (P.map (aeval x).toRingHom).natDegree) = ε := by
  simpa using isUniformlySemialgebraic_sign_leadingCoeff_mul_pow_map.{u} P (-1) ε

/-- The permanences minus variations of a list of specialized values are determined
uniformly by their signs. -/
theorem _root_.List.isUniformlySemialgebraic_permanencesMinusVariations
    (l : List (MvPolynomial σ ℤ)) (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      (l.map (aeval x).toRingHom).permanencesMinusVariations = c := by
  refine (isUniformlySemialgebraic_sign (fun i : Fin l.length => l[i])
    fun ε => (List.ofFn ε).permanencesMinusVariations = c).congr fun R _ _ _ _ x => ?_
  rw [← List.permanencesMinusVariations_map_sign (l.map _), List.map_map]
  exact iff_of_eq (congrArg (fun m : List SignType => m.permanencesMinusVariations = c)
    (List.ofFn_getElem_eq_map l fun q => sign (aeval x q)))

end TauCeti

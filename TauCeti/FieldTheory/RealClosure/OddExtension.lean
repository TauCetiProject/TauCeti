/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.FieldTheory.RealClosure.PolynomialCone
public import TauCeti.Algebra.Polynomial.OddDegreeFactor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.PrimitiveElement

/-! # Extending an ordering across odd-degree algebraic adjunctions

An ordering extends across an irreducible odd-degree adjunction (`AdjoinRoot.exists_linearOrder`).
The descent uses the odd-degree irreducible factor supplied by `OddDegreeFactor`.
The primitive element theorem gives order extension for every odd-degree field extension; a
commutative algebra of odd dimension has a residue field of odd degree, so the cone stays proper
there too. Such algebras are finite-dimensional, as `Module.finrank` is `0` otherwise.

The proof descends in odd degree. A putative negative weighted-square
certificate lifts to an even-degree polynomial; division by the defining
odd-degree polynomial produces a smaller odd-degree obstruction.

## References

The odd-degree descent is the classical Artin–Schreier argument; see Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 4](https://www.math.uni-konstanz.de/algebra/WS0910/Notes04.pdf),
§3.
-/

public section


namespace TauCeti.RealClosure

open Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A negative weighted-square certificate in an odd-degree adjunction descends
 to an irreducible odd-degree adjunction of smaller degree. -/
private theorem extensionCone.exists_lt (p : K[X])
    (hodd : Odd p.natDegree) (hneg : -1 ∈ extensionCone (algebraMap K (AdjoinRoot p))) :
    ∃ r : K[X], Irreducible r ∧ Odd r.natDegree ∧ r.natDegree < p.natDegree ∧
      -1 ∈ extensionCone (algebraMap K (AdjoinRoot r)) := by
  have := AdjoinRoot.nontrivial p (natDegree_pos_iff_degree_pos.mp hodd.pos).ne'
  obtain ⟨s, hs, hsdeg, hseval⟩ :=
    PowerBasis.exists_aeval_eq_of_mem_extensionCone
      (AdjoinRoot.powerBasis (ne_zero_of_natDegree_gt hodd.pos)) hneg
  simp only [AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_gen] at hsdeg hseval
  let w := (1 : K[X]) + s
  have hw : w ∈ extensionCone (C : K →+* K[X]) := add_mem (one_mem _) hs
  have hw0 : w ≠ 0 := by
    intro hz
    have hpos : 0 < w.eval 0 := by
      dsimp [w]
      simp only [eval_add, eval_one]
      linarith [extensionCone.eval_nonneg hs 0]
    simp [hz] at hpos
  have hwdeg : w.natDegree < 2 * p.natDegree := by
    simpa only [w, natDegree_one_add] using hsdeg
  have hweval : aeval (AdjoinRoot.root p) w = 0 := by
    simp only [w, map_add, map_one, hseval, add_neg_cancel]
  have hpw : p ∣ w := AdjoinRoot.mk_eq_zero.mp (by rwa [← AdjoinRoot.aeval_eq])
  obtain ⟨q, hq⟩ := hpw
  have hq0 : q ≠ 0 := by intro hz; apply hw0; simp [hq, hz]
  have hdegrees : w.natDegree = p.natDegree + q.natDegree := by
    rw [hq, natDegree_mul (ne_zero_of_natDegree_gt hodd.pos) hq0]
  have hqdeg : q.natDegree < p.natDegree := by omega
  have hqodd : Odd q.natDegree := by
    have heven := (extensionCone.even_natDegree hw)
    rw [Nat.even_iff, hdegrees] at heven
    rw [Nat.odd_iff] at hodd ⊢
    omega
  obtain ⟨r, hr, hrodd, hrq⟩ := exists_irreducible_factor_of_odd_natDegree hqodd
  have hrdeg : r.natDegree < p.natDegree :=
    (natDegree_le_of_dvd hrq hq0).trans_lt hqdeg
  have hrw : r ∣ w := by rw [hq]; exact hrq.trans (dvd_mul_left q p)
  have hwr : aeval (AdjoinRoot.root r) w = 0 := by
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr hrw
  have hsr : aeval (AdjoinRoot.root r) s = -1 := by
    have hsum : 1 + aeval (AdjoinRoot.root r) s = 0 := by
      simpa only [w, map_add, map_one] using hwr
    exact eq_neg_of_add_eq_zero_right hsum
  exact ⟨r, hr, hrodd, hrdeg, hsr ▸ extensionCone.map_mem (aeval (AdjoinRoot.root r)) hs⟩

/-- The cone of weighted squares stays proper after adjoining a root of a
polynomial of odd degree. -/
theorem extensionCone.neg_one_notMem_adjoinRoot (p : K[X])
    (hodd : Odd p.natDegree) :
    -1 ∉ extensionCone (algebraMap K (AdjoinRoot p)) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro hneg
    obtain ⟨r, _, hrodd, hrdeg, hrneg⟩ := extensionCone.exists_lt p hodd hneg
    exact ih r.natDegree (hrdeg.trans_le hn.le) r hrodd rfl hrneg

/-- An odd-degree simple field extension admits an order preserving the
given order of the base field. -/
theorem _root_.AdjoinRoot.exists_linearOrder (p : K[X]) [Fact (Irreducible p)]
    (hodd : Odd p.natDegree) :
    ∃ o : LinearOrder (AdjoinRoot p), letI := o
      IsStrictOrderedRing (AdjoinRoot p) ∧ StrictMono (algebraMap K (AdjoinRoot p)) :=
  (extensionCone.exists_linearOrder_iff _).mpr (extensionCone.neg_one_notMem_adjoinRoot p hodd)

/-- The field case of `extensionCone.neg_one_notMem_of_odd_finrank`. -/
private theorem extensionCone.neg_one_notMem_of_odd_finrank_field {L : Type*} [Field L]
    [Algebra K L] (h : Odd (Module.finrank K L)) :
    -1 ∉ extensionCone (algebraMap K L) := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos h.pos
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K L
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq K x).mp hx
  let e : AdjoinRoot (minpoly K x) ≃ₐ[K] L :=
    (IntermediateField.adjoinRootEquivAdjoin K (IsIntegral.of_finite K x)).trans
      ((IntermediateField.equivOfEq hx).trans IntermediateField.topEquiv)
  intro hneg
  have hm := extensionCone.map_mem e.symm.toAlgHom hneg
  exact extensionCone.neg_one_notMem_adjoinRoot (minpoly K x) (hdeg ▸ h)
    (by simpa only [map_neg, map_one] using hm)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A module over a commutative `K`-algebra `L` of odd `K`-dimension has a composition factor of
odd dimension, so `L` has a maximal ideal whose residue field has odd degree over `K`. -/
private theorem exists_isMaximal_odd_finrank_quotient {L : Type*} [CommRing L] [Algebra K L]
    (M : Type*) [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
    (h : Odd (Module.finrank K M)) :
    ∃ m : Ideal L, m.IsMaximal ∧ Odd (Module.finrank K (L ⧸ m)) := by
  induction hn : Module.finrank K M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    have : Module.Finite K M := Module.finite_of_finrank_pos h.pos
    have : Module.Finite L M := .of_restrictScalars_finite K L M
    have : Nontrivial M := Module.nontrivial_of_finrank_pos h.pos
    obtain ⟨N, hN, -⟩ :=
      (eq_top_or_exists_le_coatom (⊥ : Submodule L M)).resolve_left bot_ne_top
    have := isSimpleModule_iff_isCoatom.mpr hN
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp this
    have hadd : Module.finrank K (M ⧸ N) + Module.finrank K N = Module.finrank K M :=
      (N.restrictScalars K).finrank_quotient_add_finrank
    rcases Nat.even_or_odd (Module.finrank K (M ⧸ N)) with heven | hodd
    · have : Nontrivial (M ⧸ N) := IsSimpleModule.nontrivial L _
      have : Module.Finite K (M ⧸ N) :=
        inferInstanceAs (Module.Finite K (M ⧸ N.restrictScalars K))
      have hpos : 0 < Module.finrank K (M ⧸ N) := Module.finrank_pos
      have hNodd : Odd (Module.finrank K N) := by
        rw [← hadd, Nat.odd_add'] at h
        exact h.mpr heven
      exact ih _ (by omega) N hNodd rfl
    · exact ⟨m, hm, (e.restrictScalars K).finrank_eq ▸ hodd⟩

/-- The cone generated by the base ordering is proper in any commutative algebra of odd
dimension. -/
theorem extensionCone.neg_one_notMem_of_odd_finrank {L : Type*} [CommRing L]
    [Algebra K L] (h : Odd (Module.finrank K L)) :
    -1 ∉ extensionCone (algebraMap K L) := by
  intro hmem
  -- Pass to a residue field of odd degree.
  obtain ⟨m, hm, hodd⟩ := exists_isMaximal_odd_finrank_quotient (L := L) L h
  let := Ideal.Quotient.field m
  exact extensionCone.neg_one_notMem_of_odd_finrank_field hodd
    (by simpa using extensionCone.map_mem (Ideal.Quotient.mkₐ K m) hmem)

/-- Every commutative domain of odd dimension over `K` (it is then a field) admits an ordering
extending the prescribed order of the base field. -/
theorem exists_linearOrder_of_odd_finrank {L : Type*} [CommRing L] [IsDomain L] [Algebra K L]
    (h : Odd (Module.finrank K L)) :
    ∃ o : LinearOrder L, letI := o
      IsStrictOrderedRing L ∧ StrictMono (algebraMap K L) := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos h.pos
  let := fieldOfFiniteDimensional K L
  exact (extensionCone.exists_linearOrder_iff _).mpr
    (extensionCone.neg_one_notMem_of_odd_finrank h)

end TauCeti.RealClosure

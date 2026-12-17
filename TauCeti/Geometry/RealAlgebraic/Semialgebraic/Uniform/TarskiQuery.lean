/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Basic
public import TauCeti.RingTheory.Polynomial.Subresultant.TarskiQuery
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Specialization

/-!
# Uniform sign descriptions of Tarski queries

A Tarski query sums the signs of a test polynomial over the distinct roots of another
polynomial. For integer-polynomial families, a single sign description of each query
fiber works in every ordered real closed field. This allows sign determination at roots
without naming or ordering the roots.

We use the specialization identities in
`TauCeti.Geometry.RealAlgebraic.SignDetermination.Specialization` and
`TauCeti.RingTheory.Polynomial.Subresultant.TarskiQuery`. The argument parallels the
fixed-field theorem `TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval` for Thom encodings.
See also B. Braams, `lean-POLY` (ee86ee8), `POLY/Semialgebraic/UniformTarskiQuery.lean`.
-/

public section

namespace TauCeti

open Polynomial hiding aeval
open MvPolynomial (aeval)

universe u

variable {σ : Type*}

private theorem isUniformlySemialgebraic_tarskiQuery_map_eq_of_monic
    (P Q : (MvPolynomial σ ℤ)[X]) (hP : P.Monic) (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      tarskiQuery (P.map (aeval x).toRingHom) (Q.map (aeval x).toRingHom) = c := by
  let H := (derivative P * Q) %ₘ P
  refine H.isUniformlySemialgebraic_of_natDegree_map fun e _ => ?_
  let l := (List.range (P.natDegree + 1)).reverse.map (signedPsc P H P.natDegree e)
  refine ⟨_, l.isUniformlySemialgebraic_permanencesMinusVariations c, fun R _ _ _ _ x he => ?_⟩
  rw [tarskiQuery_map_eq_of_monic Q (aeval x).toRingHom hP he]

/-- A prescribed Tarski query of two specialized polynomial families is a uniform
semialgebraic condition. Both the degree and the number of distinct roots may vary. -/
theorem _root_.Polynomial.isUniformlySemialgebraic_tarskiQuery_map_eq
    (P Q : (MvPolynomial σ ℤ)[X]) (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      tarskiQuery (P.map (aeval x).toRingHom) (Q.map (aeval x).toRingHom) = c := by
  refine P.isUniformlySemialgebraic_of_natDegree_map fun d _ => ?_
  let T := P.reductum (d + 1)
  let U := C (T.leadingCoeff ^ Q.natDegree) * Q.scaleRoots T.leadingCoeff
  have h : IsUniformlySemialgebraic.{u} (σ := σ) fun _ _ _ _ _ x =>
      tarskiQuery (T.integralNormalization.map (aeval x).toRingHom)
        (U.map (aeval x).toRingHom) = c := by
    by_cases hT : T = 0
    · simp [hT]
    · exact isUniformlySemialgebraic_tarskiQuery_map_eq_of_monic _ U
        (monic_integralNormalization hT) c
  refine ⟨_, h, fun R _ _ _ _ x hd => ?_⟩
  rw [tarskiQuery_map_eq_integralNormalization Q (aeval x).toRingHom hd]

/-- Any condition on finitely many Tarski queries at the roots of the same specialized
polynomial is uniformly semialgebraic. -/
theorem _root_.Polynomial.isUniformlySemialgebraic_tarskiQuery_map {ι : Type*} [Finite ι]
    (P : (MvPolynomial σ ℤ)[X]) (Q : ι → (MvPolynomial σ ℤ)[X]) (Φ : (ι → ℤ) → Prop) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      Φ fun i => tarskiQuery (P.map (aeval x).toRingHom) ((Q i).map (aeval x).toRingHom) := by
  let K := Set.Icc (-(P.natDegree : ℤ)) P.natDegree
  refine (IsUniformlySemialgebraic.combine
    (fun k : ι × K => P.isUniformlySemialgebraic_tarskiQuery_map_eq (Q k.1) k.2)
    (fun t => ∃ v : ι → K, (∀ i, t (i, v i)) ∧ Φ fun i => v i)).congr fun R _ _ _ _ x => ?_
  let f := (aeval (R := ℤ) x).toRingHom
  constructor
  · rintro ⟨v, hv, hΦ⟩
    exact (congrArg Φ (funext hv)).mpr hΦ
  · intro hΦ
    have hle : ((P.map f).natDegree : ℤ) ≤ P.natDegree := by exact_mod_cast natDegree_map_le
    have hmem (i : ι) : tarskiQuery (P.map f) ((Q i).map f) ∈ K :=
      Set.Icc_subset_Icc (neg_le_neg hle) hle (tarskiQuery_mem_Icc_natDegree _ _)
    exact ⟨fun i => ⟨_, hmem i⟩, fun _ => rfl, hΦ⟩

end TauCeti

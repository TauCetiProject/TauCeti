/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.BesselGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import Mathlib.NumberTheory.NumberField.CMField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.NumberTheory.NumberField.CMField.UnitaryCongruence

/-!
# Congruence rigidity in the Bessel group

For a CM field and a nonzero middle-form parameter `N`, a rational Bessel element belongs to
the unipotent subgroup if the diagonal of its finite adelic conjugate is congruent to `1`
at a sufficiently deep level. Only the rank of the definite block enters the norm bound. The
criterion works in any adelic lattice basis: the ambient trace minus the rank equals the trace
minus the rank on the definite block, and trace is invariant under the change of basis. Thus
terms in a diagonal class block whose conjugates reduce to the identity at the chosen level
factor have trivial definite block when that factor meets the bound.

The Bessel rigidity statement follows `New.Filling.mem_besselU_of_reduction_eq_one` in
`grh/src/New/Spanning/Unfolding/Moments.lean` of lsernau/grh-lean at revision `72fead1`.
Here the proof uses an ambient trace congruence instead of projecting the lattice level to
the definite unitary group.
-/

public section

open Matrix Module NumberField IsDedekindDomain
open scoped IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {E X : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype X] [DecidableEq X] {s : ℕ} {N : E}

/-- If `N ≠ 0` and the ambient trace minus the ambient rank lies in an ideal of norm greater
than `(2 * |X|) ^ [E : ℚ]`, the rational Bessel element has trivial definite block and is
unipotent. -/
theorem mem_gradedUnipotent_of_trace_sub_one_mem (g : gradedBesselGroup X s N)
    (hN : N ≠ 0) {I : Ideal (𝓞 E)}
    (hI : (2 * Fintype.card X) ^ finrank ℚ E < Ideal.absNorm I) {t : 𝓞 E} (ht : t ∈ I)
    (htr : (t : E) = (((g.val : GL (X ⊕ Fin s) E) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) E) - 1).trace) :
    g.val ∈ gradedUnipotent X s N := by
  let u := gradedBesselProj X s N g
  have hu : (u : Matrix X X E) = 1 :=
    IsCMField.eq_one_of_trace_sub_one_mem (Matrix.UnitaryGroup.star_mul_self u) hI ht
      (htr.trans (trace_sub_one_gradedBesselProj g))
  have hm : g ∈ (gradedBesselProj X s N).ker := MonoidHom.mem_ker.mpr (Subtype.ext hu)
  rwa [ker_gradedBesselProj (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hN),
    Subgroup.mem_subgroupOf] at hm

/-- For `N ≠ 0`, a rational Bessel element is unipotent if its conjugate in any finite adelic
basis is integral and its diagonal entries are congruent to `1` modulo the completion of an
ideal of norm greater than `(2 * |X|) ^ [E : ℚ]`. The basis need not preserve the grading. -/
theorem mem_gradedUnipotent_of_congruent_one (g : gradedBesselGroup X s N)
    (hN : N ≠ 0) {I : Ideal (𝓞 E)}
    (hI : (2 * Fintype.card X) ^ finrank ℚ E < Ideal.absNorm I)
    (x : GL (X ⊕ Fin s) 𝔸ᶠ[𝓞 E, E])
    (k : GL (X ⊕ Fin s) (FiniteAdeleRing.integralAdeles (𝓞 E) E))
    (hk : FiniteAdeleRing.integralGL E (X ⊕ Fin s) k =
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[𝓞 E, E])
        (g.val : GL (X ⊕ Fin s) E) * x)
    (hred : ∀ i, k.val i i - 1 ∈ FiniteAdeleRing.completedIdeal E I) :
    g.val ∈ gradedUnipotent X s N := by
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) E := (g.val : GL (X ⊕ Fin s) E)
  obtain ⟨t, ht, htr⟩ := (A - 1).exists_mem_eq_trace_of_conj_diag_mem_completedIdeal
    (I := I) (RingOfIntegers.not_isField E) x fun i ↦ by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
        x.inv_conj_sub_one]
      exact FiniteAdeleRing.exists_mem_eq_conj_sub_one_apply hk i i
        (by simpa only [Matrix.sub_apply, Matrix.one_apply_eq] using hred i)
  exact mem_gradedUnipotent_of_trace_sub_one_mem g hN hI ht htr

/-- For `N ≠ 0`, diagonal congruence to the identity at each of a finite set of pairwise coprime
ideals suffices for Bessel unipotence when the product of their norms exceeds
`(2 * |X|) ^ [E : ℚ]`. One can take the maximal ideals of a finite set of finite places. -/
theorem mem_gradedUnipotent_of_congruent_one_at_ideals (g : gradedBesselGroup X s N)
    (hN : N ≠ 0) (S : Finset (Ideal (𝓞 E))) (hS : (S : Set (Ideal (𝓞 E))).Pairwise IsCoprime)
    (hnorm : (2 * Fintype.card X) ^ finrank ℚ E < ∏ w ∈ S, Ideal.absNorm w)
    (x : GL (X ⊕ Fin s) 𝔸ᶠ[𝓞 E, E])
    (k : GL (X ⊕ Fin s) (FiniteAdeleRing.integralAdeles (𝓞 E) E))
    (hk : FiniteAdeleRing.integralGL E (X ⊕ Fin s) k =
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[𝓞 E, E])
        (g.val : GL (X ⊕ Fin s) E) * x)
    (hred : ∀ w ∈ S, ∀ i, k.val i i - 1 ∈ FiniteAdeleRing.completedIdeal E w) :
    g.val ∈ gradedUnipotent X s N := by
  refine mem_gradedUnipotent_of_congruent_one g hN (I := ∏ w ∈ S, w) (by simpa using hnorm)
    x k hk fun i ↦ ?_
  rw [FiniteAdeleRing.completedIdeal_prod_eq_iInf E (N := fun w ↦ w) hS]
  simp only [Submodule.mem_iInf]
  exact fun w hw ↦ hred w hw i

end TauCeti

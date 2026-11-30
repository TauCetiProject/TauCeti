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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.CMField.UnitaryCongruence

/-!
# Congruence rigidity in the Bessel group

A rational Bessel element over a CM field whose finite adelic conjugate reduces to the
identity at a sufficiently deep level belongs to the unipotent subgroup. Only the rank of
the definite block enters the bound on the level norm. The criterion works in an arbitrary
adelic lattice basis: the ambient trace minus the rank equals the trace minus the rank on the
definite block, and trace is invariant under the change of basis. In particular, a diagonal
class block in a Bessel sum at such a level has no nontrivial definite unitary contribution.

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

/-- If the ambient trace minus the ambient rank lies in an ideal of norm greater than
`(2 * |X|) ^ [E : ℚ]`, the rational Bessel element has trivial definite block and is unipotent. -/
theorem mem_gradedUnipotent_of_trace_sub_one_mem (g : gradedBesselGroup X s N)
    (hN : N ≠ 0) {I : Ideal (𝓞 E)}
    (hI : (2 * Fintype.card X) ^ finrank ℚ E < Ideal.absNorm I) {t : 𝓞 E} (ht : t ∈ I)
    (htr : (t : E) = (((g.val : GL (X ⊕ Fin s) E) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) E) - 1).trace) :
    g.val ∈ gradedUnipotent X s N := by
  let u := gradedBesselProj X s N g
  have hu : (u : Matrix X X E) = 1 :=
    IsCMField.eq_one_of_trace_sub_one_mem (Matrix.UnitaryGroup.star_mul_self u) hI ht
      (htr.trans (trace_sub_one_gradedBesselProj g).symm)
  have hm : g ∈ (gradedBesselProj X s N).ker := MonoidHom.mem_ker.mpr (Subtype.ext hu)
  rwa [ker_gradedBesselProj (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hN),
    Subgroup.mem_subgroupOf] at hm

/-- A rational Bessel element is unipotent if its conjugate in any finite adelic basis is
integral and reduces to the identity modulo a completed ideal of norm greater than
`(2 * |X|) ^ [E : ℚ]`. The conjugating basis need not preserve the grading. -/
theorem mem_gradedUnipotent_of_congruent_one (g : gradedBesselGroup X s N)
    (hN : N ≠ 0) {I : Ideal (𝓞 E)}
    (hI : (2 * Fintype.card X) ^ finrank ℚ E < Ideal.absNorm I)
    (x : GL (X ⊕ Fin s) 𝔸ᶠ[𝓞 E, E])
    (k : GL (X ⊕ Fin s) (FiniteAdeleRing.integralAdeles (𝓞 E) E))
    (hk : FiniteAdeleRing.integralGL E (X ⊕ Fin s) k =
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[𝓞 E, E])
        (g.val : GL (X ⊕ Fin s) E) * x)
    (hred : GeneralLinearGroup.map (Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E I)) k = 1) :
    g.val ∈ gradedUnipotent X s N := by
  have hdiag := (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).1 (MonoidHom.mem_ker.mpr hred)
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) E := (g.val : GL (X ⊕ Fin s) E)
  obtain ⟨t, ht, htr⟩ := (A - 1).exists_mem_eq_trace_of_conj_diag_mem_completedIdeal x (fun i ↦ by
    refine ⟨(k : Matrix _ _ _) i i - (1 : Matrix _ _ _) i i, hdiag i i, ?_⟩
    have he := congrArg (fun v : GL (X ⊕ Fin s) 𝔸ᶠ[𝓞 E, E] ↦
      (v : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝔸ᶠ[𝓞 E, E]) i i) hk
    simpa [A, Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul, FiniteAdeleRing.integralGL_apply]
      using congrArg (· - (1 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝔸ᶠ[𝓞 E, E]) i i) he)
  exact mem_gradedUnipotent_of_trace_sub_one_mem g hN hI ht htr

/-- Reduction to the identity at each of a finite set of pairwise coprime ideals suffices
for Bessel unipotence when the product of their norms exceeds `(2 * |X|) ^ [E : ℚ]`.
In particular, one can take the maximal ideals of a finite set of finite places. -/
theorem mem_gradedUnipotent_of_congruent_one_at_ideals (g : gradedBesselGroup X s N)
    (hN : N ≠ 0) (S : Finset (Ideal (𝓞 E))) (hS : (S : Set (Ideal (𝓞 E))).Pairwise IsCoprime)
    (hnorm : (2 * Fintype.card X) ^ finrank ℚ E < ∏ w ∈ S, Ideal.absNorm w)
    (x : GL (X ⊕ Fin s) 𝔸ᶠ[𝓞 E, E])
    (k : GL (X ⊕ Fin s) (FiniteAdeleRing.integralAdeles (𝓞 E) E))
    (hk : FiniteAdeleRing.integralGL E (X ⊕ Fin s) k =
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[𝓞 E, E])
        (g.val : GL (X ⊕ Fin s) E) * x)
    (hred : ∀ w ∈ S,
      GeneralLinearGroup.map (Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E w)) k = 1) :
    g.val ∈ gradedUnipotent X s N := by
  refine mem_gradedUnipotent_of_congruent_one g hN (I := ∏ w ∈ S, w) (by simpa using hnorm)
    x k hk (MonoidHom.mem_ker.mp ((GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 ?_))
  intro i j
  rw [FiniteAdeleRing.completedIdeal_prod_eq_iInf E (N := fun w ↦ w) hS]
  simp only [Submodule.mem_iInf]
  exact fun w hw ↦
    (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).1 (MonoidHom.mem_ker.mpr (hred w hw)) i j

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Killing.Basic
public import TauCeti.Algebra.Lie.Sl2.Exponents
public import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Regular
import TauCeti.Algebra.Lie.Killing.SymmetricAlgebra
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# The degrees of the basic invariants are the exponents plus one

Let `L` be a Lie algebra with nondegenerate Killing form over a field `K` of characteristic zero,
`H` a splitting Cartan subalgebra, `b` a base of its root system and `t = (2ρ^∨, e, f)` a principal
`sl₂` triple. The nilnegative element `f` is regular (`IsSl2Triple.isCentralizerRegular_f`), so
Kostant's slice theorem applies to the triple `t.symm = (-2ρ^∨, f, e)`: restriction to the classical
Kostant slice `f + ker (ad e)` is the isomorphism

`t.symm.lieInvariantsEquivSlodowySlice t.isCentralizerRegular_f : S(L*)^L ≃ S((ker (ad e))*)`.

The eigenvalues of `ad (2ρ^∨)` on `ker (ad e)` are the doubles `2 dᵢ` of the exponents
(`IsSl2Triple.exponents`), so the invariants restricting to coordinates on the slice are polynomial
generators of `S(L*)^L`, homogeneous of degrees `dᵢ + 1`; transported by the Killing form, the
same holds for `S(L)^L`. The exponents here are defined by the principal grading, or equivalently
by the heights of the roots (`IsSl2Triple.natCard_height_eq_countP_exponents`); the theorem says
that they are also the exponents of the invariant theory of `L`. The field `K` need not be
algebraically closed.

## Main results

* `IsSl2Triple.exists_bijective_aeval_lieInvariants_dual_exponents`: `S(L*)^L` is a polynomial
  algebra on `dim H` homogeneous invariants of degrees `dᵢ + 1`, for the exponents `dᵢ`.
* `IsSl2Triple.exists_bijective_aeval_lieInvariants_exponents`: the same for `S(L)^L`.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4.
-/

public section

open LieAlgebra LieAlgebra.IsKilling Module _root_.SymmetricAlgebra TauCeti
  TauCeti.SymmetricAlgebra

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the finiteness
-- instance that the root system and the exponents take.
attribute [local instance] TauCeti.finite_of_isKilling

namespace IsSl2Triple

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {b : (rootSystem H).Base} {e f : L}

/-- **The degrees of the basic invariants are the exponents plus one.** For a principal `sl₂` triple
`(2ρ^∨, e, f)` in a split semisimple Lie algebra `L` over a field of characteristic zero, the
algebra `S(L*)^L` of invariant polynomial functions is a polynomial algebra on homogeneous
invariants of degrees `dᵢ + 1`, where the `dᵢ` are the exponents of the triple, counted with
multiplicity. -/
theorem exists_bijective_aeval_lieInvariants_dual_exponents
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f) :
    ∃ (g : Fin (finrank K H) → lieInvariants K L (Dual K L)) (d : Fin (finrank K H) → ℕ),
      Finset.univ.val.map d = t.exponents ∧
      (∀ i, (g i : _root_.SymmetricAlgebra K (Dual K L)) ∈
        homogeneousSubmodule K (Dual K L) (d i + 1)) ∧
      Function.Bijective (MvPolynomial.aeval (R := K) g) := by
  obtain ⟨p, d, hp, hd⟩ := t.exists_basis_ker_ad_e
  obtain ⟨g, m, hg, hbij⟩ := t.symm.exists_bijective_aeval_restrictAffine_eq_ι
    t.isCentralizerRegular_f p (n := (2 * d ·)) fun i ↦ by
      rw [neg_lie, hp, neg_smul, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨g, d, hd, fun i ↦ ?_, hbij⟩
  have h : m i = d i + 1 := by have := (hg i).1; omega
  exact h ▸ (hg i).2.1

/-- **The degrees of the basic invariants are the exponents plus one, for `S(L)^L`.** For a
principal `sl₂` triple `(2ρ^∨, e, f)` in a split semisimple Lie algebra `L` over a field of
characteristic zero, the algebra `S(L)^L` of invariant polynomial functions on `L*` is a polynomial
algebra on homogeneous invariants of degrees `dᵢ + 1`, where the `dᵢ` are the exponents of the
triple, counted with multiplicity. -/
theorem exists_bijective_aeval_lieInvariants_exponents
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f) :
    ∃ (P : Fin (finrank K H) → lieInvariants K L L) (d : Fin (finrank K H) → ℕ),
      Finset.univ.val.map d = t.exponents ∧
      (∀ i, (P i : _root_.SymmetricAlgebra K L) ∈ homogeneousSubmodule K L (d i + 1)) ∧
      Function.Bijective (MvPolynomial.aeval (R := K) P) := by
  -- Transport the generators of `S(L*)^L` along the Killing form, which preserves degrees.
  obtain ⟨g, d, hd, hg, hbij⟩ := t.exists_bijective_aeval_lieInvariants_dual_exponents
  refine ⟨(killingLieInvariantsEquiv K L).symm ∘ g, d, hd, fun i ↦ ?_,
    (MvPolynomial.bijective_aeval_algEquiv_comp_iff _).2 hbij⟩
  rw [Function.comp_apply, coe_killingLieInvariantsEquiv_symm_apply, killingSymmetricEquiv_symm,
    mapEquiv_apply]
  exact map_mem_homogeneousSubmodule _ (hg i)

end IsSl2Triple

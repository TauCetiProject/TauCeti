/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.Sl2.WeightString

/-!
# The higher Serre relations in a Noetherian Lie algebra

Let `C` be an integer matrix with diagonal entries `2`, and let `Hᵢ`, `Eᵢ`, `Fᵢ` be elements of a
torsion-free Noetherian Lie algebra over a domain of characteristic zero with
`[Eᵢ, Fⱼ] = δᵢⱼ Hᵢ`, `[Hᵢ, Eⱼ] = Cᵢⱼ Eⱼ` and `[Hᵢ, Fⱼ] = -Cᵢⱼ Fⱼ`. Then the `Hᵢ` commute, because
`Hⱼ = [Eⱼ, Fⱼ]` and the weights of `Eⱼ` and `Fⱼ` for `Hᵢ` add up to zero. Moreover the higher Serre
relations `(ad Eᵢ)^(1 + max(0, -Cᵢⱼ)) Eⱼ = 0` and `(ad Fᵢ)^(1 + max(0, -Cᵢⱼ)) Fⱼ = 0`, `i ≠ j`,
hold. If `Hᵢ = 0`, then `Eᵢ = Fᵢ = 0`, and they are trivial. Otherwise `Eᵢ`, `Hᵢ` and `Fᵢ` span an
`sl₂`, and `Eⱼ` is a lowest-weight vector of weight `Cᵢⱼ` for its adjoint action, or zero; so
`Cᵢⱼ ≤ 0` if `Eⱼ ≠ 0`.

This applies to operators on a finite-dimensional vector space, where the higher relations are the
hard ones to check. For the generators of a `LieAlgebra.Basis` the relations are
`TauCeti.isSerreSystem_lieBasis`. For the relations with the full Cartan space of a realization, see
`TauCeti.KacMoody.SatisfiesRelations.of_isNoetherian`.

## Main results

* `TauCeti.IsSerreSystem.of_isNoetherian`: the relations between the `Hᵢ` and the higher relations
  follow from the others.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972, §18.1.
-/

public section

namespace TauCeti

variable {ι K L : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [Module.IsTorsionFree K L] [IsNoetherian K L] {C : Matrix ι ι ℤ} {H E F : ι → L}

/-- **In a torsion-free Noetherian Lie algebra over a domain of characteristic zero the relations
`[Hᵢ, Hⱼ] = 0` and the higher Serre relations follow from the other ones**, if the matrix `C` has
diagonal entries `2`. In particular this holds in a finite-dimensional Lie algebra over a field of
characteristic zero. -/
theorem IsSerreSystem.of_isNoetherian (hC : ∀ i, C i i = 2)
    (hEF : ∀ i, ⁅E i, F i⁆ = H i) (hEF' : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0)
    (hHE : ∀ i j, ⁅H i, E j⁆ = C i j • E j) (hHF : ∀ i j, ⁅H i, F j⁆ = -(C i j • F j)) :
    IsSerreSystem K C H E F := by
  have hHH (i j : ι) : ⁅H i, H j⁆ = 0 := by
    rw [← hEF j, leibniz_lie, hHE, hHF, zsmul_lie, lie_neg, lie_zsmul, add_neg_cancel]
  have ht (i : ι) : IsSl2TripleOrZero (H i) (E i) (F i) :=
    ⟨hEF i, by rw [hHE, hC, ofNat_zsmul], by rw [hHF, hC, ofNat_zsmul]⟩
  -- The relation for one triple `(h, e, f)` and a vector `y` of weight `a` killed by `f`.
  have key {h e f y : L} {a : ℤ} (t : IsSl2TripleOrZero h e f) (hy : ⁅h, y⁆ = a • y)
      (hfy : ⁅f, y⁆ = 0) : (LieAlgebra.ad K L e ^ (-a).toNat) ⁅e, y⁆ = 0 := by
    have : HasUniqueDiv L := .of_isTorsionFree K L
    rcases isSl2TripleOrZero_iff.1 t with ⟨_, he, _⟩ | ht
    · rw [he, zero_lie, map_zero]
    · exact ad_pow_lie_eq_zero_of_isSl2Triple_of_lie_h_eq_smul_of_lie_f_eq_zero ht
        (by rw [hy, Int.cast_smul_eq_zsmul]) hfy
  refine ⟨hHH, hEF, hEF', hHE, hHF, fun i j => ?_, fun i j => ?_⟩
  · obtain rfl | hij := eq_or_ne i j
    · rw [lie_self, map_zero]
    · exact key (ht i) (hHE i j) (by rw [← lie_skew, hEF' j i hij.symm, neg_zero])
  · obtain rfl | hij := eq_or_ne i j
    · rw [lie_self, map_zero]
    · exact key (ht i).symm (by rw [neg_lie, hHF, neg_neg]) (hEF' i j hij)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Smooth

/-!
# Parabolic subgroups inside closed subgroups

A parabolic subgroup of an affine group of finite type over a field is also a parabolic subgroup of
every closed subgroup that contains it (`TauCeti.HopfIdeal.IsParabolic.map_of_le`). This allows
arguments about parabolic subgroups to pass to smaller ambient groups. The analogue for Borel
subgroups is in `TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {I J : HopfIdeal k H}

/-- A parabolic subgroup of an affine group of finite type is a parabolic subgroup of every closed
subgroup containing it. In the order on Hopf ideals, `J ≤ I` says that the subgroup cut out by `J`
contains the parabolic subgroup cut out by `I`. -/
theorem IsParabolic.map_of_le (hI : IsParabolic k H I) (hJI : J ≤ I) :
    IsParabolic k (CommHopfAlgCat.quotient H J)
      (I.map (Bialgebra.Quotient.mkBialgHom J.toIdeal)) := by
  let K := AlgebraicClosure k
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  let q := CommHopfAlgCat.mkQuotient H J
  let qK := CommHopfAlgCat.baseChangeMap (K := K) q
  have hq : Function.Surjective q.hom := CommHopfAlgCat.mkQuotient_surjective H J
  have hqK : Function.Surjective qK.hom := CommHopfAlgCat.baseChangeMap_surjective q hq
  have hJB : CommHopfAlgCat.baseChangeHopfIdeal (K := K) J ≤ B :=
    (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI).trans hIB
  refine (isParabolic_iff k _ _).mpr ⟨?_, B.map qK.hom, ?_, ?_⟩
  · have h := hI.smooth
    rw [← comapOfSurjective_map_mkBialgHom hJI, smoothCommHopfAlgProperty_iff] at h
    exact (smoothCommHopfAlgProperty_iff _).mpr
      ((q.smooth_quotient_comapOfSurjective_iff hq _).mp h)
  · refine IsBorelOverAlgClosed.of_comapOfSurjective
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := K)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (K := FiniteTypeCommHopfAlgCat.baseChange (K := K)
        ⟨CommHopfAlgCat.quotient H J, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩)
      (ObjectProperty.homMk qK) hqK ?_
    convert hB using 1
    refine (comapOfSurjective_map B qK.hom hqK).trans (sup_eq_left.mpr ?_)
    refine le_trans (fun x hx ↦ ?_) hJB
    rw [CommHopfAlgCat.mem_baseChangeHopfIdeal_iff]
    exact (mem_kerOfSurjective ..).mp hx
  · exact (CommHopfAlgCat.baseChangeHopfIdeal_map q I).trans_le (map_mono _ hIB)

end TauCeti.HopfIdeal

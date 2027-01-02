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

universe u v

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{v} k} [Algebra.FiniteType k H]
  {I J : HopfIdeal k H}

/-- A parabolic subgroup of an affine group of finite type is a parabolic subgroup of every closed
subgroup containing it. In the order on Hopf ideals, `J ≤ I` says that the subgroup cut out by `J`
contains the parabolic subgroup cut out by `I`. -/
theorem IsParabolic.map_of_le (hI : IsParabolic k H I) (hJI : J ≤ I) :
    IsParabolic k (CommHopfAlgCat.quotient H J)
      (I.map (Bialgebra.Quotient.mkBialgHom J.toIdeal)) := by
  let K := AlgebraicClosure k
  let G : FiniteTypeCommHopfAlgCat k := ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  let f := FiniteTypeCommHopfAlgCat.mkQuotient G J
  let F := FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) f
  have hf : Function.Surjective f.hom.hom := CommHopfAlgCat.mkQuotient_surjective H J
  have hF : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom F) :=
    CommHopfAlgCat.baseChangeMap_surjective f.hom hf
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  have hker : kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom F) hF ≤ B := fun x hx ↦
    hIB (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI
      ((CommHopfAlgCat.mem_baseChangeHopfIdeal_iff J x).mpr ((mem_kerOfSurjective _ _).mp hx)))
  refine (isParabolic_iff k _ _).mpr
    ⟨?_, B.map (FiniteTypeCommHopfAlgCat.toBialgHom F), .of_comapOfSurjective F hF ?_, ?_⟩
  · have h := hI.smooth
    rw [← comapOfSurjective_map_mkBialgHom hJI, smoothCommHopfAlgProperty_iff] at h
    exact (smoothCommHopfAlgProperty_iff _).mpr
      ((f.hom.smooth_quotient_comapOfSurjective_iff hf _).mp h)
  · rwa [comapOfSurjective_map, sup_eq_left.mpr hker]
  · exact (CommHopfAlgCat.baseChangeHopfIdeal_map f.hom I).trans_le (map_mono _ hIB)

end TauCeti.HopfIdeal

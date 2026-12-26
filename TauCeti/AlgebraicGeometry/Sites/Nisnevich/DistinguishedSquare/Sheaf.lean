/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.CategoryTheory.Sites.Descent.Square.Basic

/-!
# Nisnevich sheaves on elementary distinguished squares

Every sheaf of sets `F` for the Nisnevich topology sends an elementary distinguished square
`U ×_X V → U, V → X` to a pullback square: the map `F(X) → F(U) ×_{F(U ×_X V)} F(V)` is bijective
(Morel–Voevodsky, §3.1, the only-if direction of Proposition 1.4). This is the sheaf condition for
the Nisnevich covering `{j, p}`, and needs no sheafification.

As `j` is a monomorphism, this is a case of the statement on squares in a site
`CategoryTheory.Presieve.IsSheaf.isPullback_map_of_square`. The only point to check is that
`V ×_X V` is covered by the morphisms which equalise the two projections or lie over `U`. It is
covered by the diagonal `V ⟶ V ×_X V`, an open immersion because `p` is étale, and by its open part
over `U`
(`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isNisnevichCovering_diagonal`):
over the reduced closed complement `Z` of `U`, the base change of `p` is an isomorphism, so
`V ×_X V` restricted to `Z` lies in the diagonal.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isNisnevichCovering_diagonal`:
  the diagonal of `p` and the base change of `j` to `V ×_X V` form a Nisnevich covering.
* `TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isPullback_of_isSheaf`:
  a Nisnevich sheaf of sets sends an elementary distinguished square to a pullback square.

## References

* F. Morel and V. Voevodsky, *𝔸¹-homotopy theory of schemes*, Publ. Math. IHÉS 90 (1999),
  §3.1, Proposition 1.4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.IdealSheafData
  (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff)

universe v u

namespace TauCeti.AlgebraicGeometry.Scheme

namespace ElementaryDistinguishedSquare

variable {X : AlgebraicGeometry.Scheme.{u}} (Q : ElementaryDistinguishedSquare X)

/-- The two morphisms covering `V ×_X V`, indexed by `Bool`: the diagonal of `p`
(`true`) and the base change of `j` along `V ×_X V ⟶ X` (`false`). -/
noncomputable abbrev diagonalArrows : ∀ b : Bool,
    (Bool.rec (Limits.pullback (Limits.pullback.fst Q.p Q.p ≫ Q.p) Q.j) Q.V b :
      AlgebraicGeometry.Scheme.{u}) ⟶ Limits.pullback Q.p Q.p :=
  Bool.rec (motive := fun b ↦ (Bool.rec (Limits.pullback (Limits.pullback.fst Q.p Q.p ≫ Q.p) Q.j)
      Q.V b : AlgebraicGeometry.Scheme.{u}) ⟶ Limits.pullback Q.p Q.p)
    (Limits.pullback.fst _ _) (Limits.pullback.diagonal Q.p)

/-- Both morphisms covering `V ×_X V` are open immersions: the diagonal because `p` is étale,
and the base change of the open immersion `j`. -/
instance isOpenImmersion_diagonalArrows (c : Bool) : IsOpenImmersion (Q.diagonalArrows c) := by
  cases c <;> dsimp <;> infer_instance

/-- **The diagonal of `p` and the part of `V ×_X V` over `U` cover `V ×_X V`**: both are open
immersions, and every point of `V ×_X V` over the reduced closed complement of `U` lies in the
diagonal, since the base change of `p` to that complement is an isomorphism. -/
theorem isNisnevichCovering_diagonal : IsNisnevichCovering Q.diagonalArrows := by
  apply isNisnevichCovering_of_zariski
  rw [AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun w ↦ ?_, inferInstance⟩
  set I := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Q.j.opensRange.compl
  by_cases hw : (Limits.pullback.fst Q.p Q.p ≫ Q.p) w ∈ Set.range Q.j
  · obtain ⟨u, hu⟩ := hw
    obtain ⟨w', hw', -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback w u hu.symm
    exact ⟨false, w', hw'⟩
  · refine ⟨true, ?_⟩
    have hz : (Limits.pullback.fst Q.p Q.p ≫ Q.p) w ∈ Set.range I.subschemeι :=
      (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff _ _).2 hw
    obtain ⟨z, hz⟩ := hz
    obtain ⟨w', hw', -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback w z hz.symm
    have hd := Limits.pullback.fst_eq_comp_diagonal_of_mono_snd Q.p I.subschemeι
    refine ⟨(Limits.pullback.fst (Limits.pullback.fst Q.p Q.p ≫ Q.p) I.subschemeι ≫
      Limits.pullback.fst Q.p Q.p) w', ?_⟩
    rw [← hw']
    conv_rhs => rw [hd]
    exact (AlgebraicGeometry.Scheme.Hom.comp_apply _ _ _).symm

variable {F : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type v} (hF : Presieve.IsSheaf nisnevichTopology F)
include hF

/-- A Nisnevich sheaf is separated for the covering `{j, p}`: sections over `X` agreeing on `U` and
on `V` are equal. -/
theorem ext_of_isSheaf {s t : F.obj (op X)} (hj : F.map Q.j.op s = F.map Q.j.op t)
    (hp : F.map Q.p.op s = F.map Q.p.op t) : s = t := by
  refine ((Presieve.isSheafFor_iff_generate _).2
    (hF _ Q.ofArrows_mem_nisnevichTopology)).isSeparatedFor.ext ?_
  rintro _ _ ⟨b⟩
  cases b
  · exact hp
  · exact hj

/-- **Nisnevich sheaves on elementary distinguished squares** (Morel–Voevodsky, §3.1, the
only-if direction of Proposition 1.4): a sheaf of sets `F` for the Nisnevich topology sends an
elementary distinguished square to a pullback square, so
`F(X) → F(U) ×_{F(U ×_X V)} F(V)` is bijective. -/
theorem isPullback_of_isSheaf :
    IsPullback (F.map Q.j.op) (F.map Q.p.op) (F.map (Limits.pullback.fst Q.j Q.p).op)
      (F.map (Limits.pullback.snd Q.j Q.p).op) := by
  have hp : Sieve.ofTwoArrows Q.p Q.j ∈ nisnevichTopology X := by
    refine GrothendieckTopology.superset_covering _ ?_ Q.ofArrows_mem_nisnevichTopology
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨c⟩
    cases c
    exacts [Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right]
  -- The covering of `V ×_X V` by the diagonal and by its part over `U`.
  have hd : Sieve.eqOrFactorsThru (Limits.pullback.fst Q.p Q.p) (Limits.pullback.snd Q.p Q.p)
      (Limits.pullback.fst Q.p Q.p ≫ Q.p) Q.j ∈ nisnevichTopology (Limits.pullback Q.p Q.p) := by
    refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck
      (ofArrows_mem_nisnevichPrecoverage_iff.2 Q.isNisnevichCovering_diagonal))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨c⟩
    cases c
    · exact (Sieve.eqOrFactorsThru_apply ..).2
        (Or.inr ⟨Limits.pullback.snd _ _, Limits.pullback.condition.symm⟩)
    · exact (Sieve.eqOrFactorsThru_apply ..).2 (Or.inl (by simp))
  exact (hF.isPullback_map_of_square Q.isPullback.flip (.of_hasPullback Q.p Q.p) hd hp).flip

end ElementaryDistinguishedSquare

end TauCeti.AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.RingTheory.Pure.Basic

/-!
# The centralizer of a split torus is the centralizer of a cocharacter

Let `S` be a split torus in an affine group `G` of finite type over a commutative ring. Choose
finitely many generators of the coordinate ring of `G`. Only finitely many characters of `S` occur
in their conjugation defects, and the coefficients at these characters cut out the centralizer of
`S`. If a cocharacter `l` of `S` pairs to a nonzero integer with every nontrivial ratio `χ / χ'` of
two of these characters, then distinct characters among them remain distinct along `l`, and `l` has
the same centralizer as `S`: the dynamic Levi subgroup `Z(l)` is `Z_G(S)`. Such an `l` exists
because the cocharacter lattice of `S` is not the union of the finitely many proper subgroups
`(χ / χ')^⊥`.

The group `G` is not assumed to be reductive, connected or smooth, and `S` need not be maximal. Over
an algebraically closed field every torus is split (`TauCeti.torusCommHopfAlgProperty.split`), so
the results apply to all tori.

## Main results

* `TauCeti.HopfIdeal.exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`: the centralizer of a
  split torus is the centralizer of one of its cocharacters.
* `TauCeti.HopfIdeal.exists_levi_eq_centralizer_quotientPointsSubgroup`: the same statement for the
  groups of rational points, over a domain with infinitely many units.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 17.
-/

public section

open CategoryTheory TauCeti

universe u

namespace TauCeti.HopfIdeal

variable {k : Type u} [CommRing k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H.obj}

/-- **The centralizer of a split torus is the centralizer of a cocharacter.** Let `I` cut out a
split torus `S` in an affine group of finite type over a commutative ring. There is a cocharacter
`l` of `S` whose centralizer `Z(l)` is the centralizer of `S`. The coordinate ring of `S` is always
projective; this is an instance argument because the centralizer cannot be stated without it. -/
theorem exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal
    [Module.Projective k (H.obj ⧸ I.toIdeal)]
    (hI : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ l : H.obj →ₐc[k] LaurentPolynomial k, (∀ x ∈ I, l x = 0) ∧
      Cocharacter.leviDefiningHopfIdeal l =
        BialgHom.centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal) := by
  obtain ⟨r, ⟨q⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).mp hI
  -- Present the torus by `π`, the quotient map `m` followed by an isomorphism `e`.
  let m := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let e : (H.obj ⧸ I.toIdeal) ≃ₐc[k]
      MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
    CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso q).symm
  let π := e.toBialgHom.comp m
  obtain ⟨t, ht, ht₁, hZ⟩ :=
    π.exists_finite_forall_centralizerHopfIdeal_mapDomainBialgHom_comp_eq
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero ht ht₁
  refine ⟨π.cocharacter ψ, fun x hx ↦ π.ker_le_ker_cocharacter ψ ?_, ?_⟩
  · have hm : m x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact (congrArg e hm).trans (map_zero e)
  · rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
      BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter, hZ ψ fun χ hχ h ↦ hψ χ hχ ?_]
    · exact BialgHom.centralizerHopfIdeal_comp_eq_of_isPure m e.toBialgHom
        e.toAlgEquiv.toLinearEquiv.isPure
    · rw [DiagonalizableGroup.pairing_def, h, toAdd_one]

/-- **The centralizer of a split torus is the centralizer of a cocharacter, on points.** Let `I` cut
out a split torus `S` in an affine group `G` of finite type over a domain `k` with infinitely many
units, for instance an infinite field. There is a cocharacter `l` of `S` such that `Z(l)(k)` is the
centralizer of `S(k)` in `G(k)`. -/
theorem exists_levi_eq_centralizer_quotientPointsSubgroup [IsDomain k] [Infinite kˣ]
    (hI : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ l : H.obj →ₐc[k] LaurentPolynomial k, (∀ x ∈ I, l x = 0) ∧ Cocharacter.levi k l =
      Subgroup.centralizer (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) := by
  have : Module.Projective k (H.obj ⧸ I.toIdeal) := by
    obtain ⟨r, ⟨q⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).mp hI
    let e : MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r))) ≃ₐc[k]
        (H.obj ⧸ I.toIdeal) := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso q)
    exact .of_equiv e.toAlgEquiv.toLinearEquiv
  obtain ⟨l, hlI, hl⟩ := exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal hI
  refine ⟨l, hlI, le_antisymm (fun g hg ↦ ?_) fun g hg ↦ ?_⟩
  · rw [← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal l (.of k k), hl,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker] at hg
    rw [← CommHopfAlgCat.range_mapDomain_mkQuotient, CommHopfAlgCat.hom_mkQuotient,
      Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    have h := BialgHom.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker _ hg
      (AlgHom.id k k) t
    rw [AlgHom.mapValue_id, MonoidHom.id_apply] at h
    exact h.symm
  · refine l.mem_levi_of_infinite_commute_pointsHom (Set.infinite_univ.mono fun t _ ↦ ?_)
    exact (Subgroup.mem_centralizer_iff.mp hg _
      ((Cocharacter.range_pointsHom_le_quotientPointsSubgroup_iff I l).mpr hlI ⟨t, rfl⟩)).symm

end TauCeti.HopfIdeal

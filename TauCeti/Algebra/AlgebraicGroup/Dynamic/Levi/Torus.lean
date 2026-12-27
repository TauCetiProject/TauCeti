/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed

/-!
# The centralizer of a torus is the centralizer of a cocharacter

Let `S` be a torus in an affine group `G` of finite type over an algebraically closed field. Only
finitely many characters of `S` occur in the equations of its centralizer, and the cocharacter
lattice of `S` is not a finite union of the proper subgroups `χ^⊥`. A cocharacter `l` of `S` outside
these subgroups has the same centralizer as `S`: the dynamic Levi subgroup `Z(l)` is `Z_G(S)`.

The group `G` is not assumed to be reductive, connected or smooth, and `S` need not be maximal.

## Main results

* `TauCeti.HopfIdeal.exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`: the centralizer of a
  torus over an algebraically closed field is the centralizer of one of its cocharacters.
* `TauCeti.HopfIdeal.exists_levi_eq_centralizer_quotientPointsSubgroup`: the same statement for the
  groups of rational points.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 17.
-/

public section

open CategoryTheory TauCeti

universe u

/-- **The centralizer of a torus is the centralizer of a cocharacter.** Let `I` cut out a torus `S`
in an affine group of finite type over an algebraically closed field. There is a cocharacter `l` of
`S` whose centralizer `Z(l)` is the centralizer of `S`. -/
theorem TauCeti.HopfIdeal.exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal {k : Type u}
    [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ l : H.obj →ₐc[k] LaurentPolynomial k, (∀ x ∈ I, l x = 0) ∧
      Cocharacter.leviDefiningHopfIdeal l =
        BialgHom.centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal) := by
  obtain ⟨r, ⟨q⟩⟩ :=
    (splitTorusCommHopfAlgProperty_iff k _).mp (torusCommHopfAlgProperty.split k _ hI)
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
    · refine le_antisymm (BialgHom.centralizerHopfIdeal_comp_le _ _) ?_
      have h : e.symm.toBialgHom.comp π = m := BialgHom.ext fun x ↦ e.symm_apply_apply (m x)
      exact (congrArg _ h.symm).trans_le (BialgHom.centralizerHopfIdeal_comp_le π e.symm.toBialgHom)
    · rw [DiagonalizableGroup.pairing_def, h, toAdd_one]

/-- **The centralizer of a torus is the centralizer of a cocharacter, on points.** Let `I` cut out a
torus `S` in an affine group `G` of finite type over an algebraically closed field `k`. There is a
cocharacter `l` of `S` such that `Z(l)(k)` is the centralizer of `S(k)` in `G(k)`. -/
theorem TauCeti.HopfIdeal.exists_levi_eq_centralizer_quotientPointsSubgroup {k : Type u}
    [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ l : H.obj →ₐc[k] LaurentPolynomial k, (∀ x ∈ I, l x = 0) ∧ Cocharacter.levi k l =
      Subgroup.centralizer (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) := by
  obtain ⟨l, hlI, hl⟩ := exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal hI
  refine ⟨l, hlI, le_antisymm (fun g hg ↦ ?_) fun g hg ↦ ?_⟩
  · rw [← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal l (.of k k), hl,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker] at hg
    rintro _ ⟨t, rfl⟩
    have h := BialgHom.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker _ hg
      (AlgHom.id k k) t
    rw [AlgHom.mapValue_id, MonoidHom.id_apply] at h
    exact h.symm
  · have : Infinite kˣ :=
      unitsEquivNeZero.infinite_iff.mpr (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
    refine l.mem_levi_of_infinite_commute_pointsHom (Set.infinite_univ.mono fun t _ ↦ ?_)
    exact (Subgroup.mem_centralizer_iff.mp hg _
      ((Cocharacter.range_pointsHom_le_quotientPointsSubgroup_iff I l).mpr hlI ⟨t, rfl⟩)).symm

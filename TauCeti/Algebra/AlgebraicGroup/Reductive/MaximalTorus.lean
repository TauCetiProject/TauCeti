/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Functorial
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence

/-!
# Maximal tori of reductive groups are their own centralizers

Let `G` be a reductive group over an algebraically closed field of characteristic zero. If `G` is
not a torus, its Lie algebra contains an `sl₂` triple
(`TauCeti.reductiveCommHopfAlgProperty.exists_isSl2Triple`). The semisimple element of the triple is
tangent to a torus and is not central, so a central maximal torus of `G` is all of `G`.

The centralizer `C` of a maximal torus `T` is a connected reductive group: it is the centralizer of
a cocharacter of `T` that pairs nontrivially with every root. The torus `T` is central and
maximal in `C`, hence `C = T`.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.eq_bot_of_isMaximalTorus_of_isCentral`: a reductive group
  with a central maximal torus is that torus.
* `TauCeti.SplitMaximalTorus.centralizerHopfIdeal_eq_definingIdeal`: a split maximal torus of a
  reductive group is its own centralizer.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.84 and Section 21.
* T. A. Springer, *Linear Algebraic Groups* (second edition), Corollary 7.6.4.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace reductiveCommHopfAlgProperty

/-- **A reductive group with a central maximal torus is that torus.** Here `I` cuts out the maximal
torus, and `I = ⊥` says that it is the whole group. -/
theorem eq_bot_of_isMaximalTorus_of_isCentral (hH : reductiveCommHopfAlgProperty k H)
    {I : HopfIdeal k H} (hI : HopfIdeal.IsMaximalTorus k H.obj I) (hcentral : I.IsCentral) :
    I = ⊥ := by
  by_cases htorus : torusCommHopfAlgProperty k H
  · exact le_bot_iff.mp <| ((HopfIdeal.isMaximalTorus_iff _ _ _).mp hI).2 ⊥
      ((torusCommHopfAlgProperty k).prop_of_iso
        (FiniteTypeCommHopfAlgCat.quotientBotIso H).symm htorus) bot_le
  exfalso
  obtain ⟨h, e, f, t⟩ := hH.exists_isSl2Triple htorus
  let l : H.obj ⟶ CommHopfAlgCat.of k (LaurentPolynomial k) := CommHopfAlgCat.ofHom t.cocharacter
  obtain ⟨J, hJl, hJ⟩ :=
    HopfIdeal.exists_isMaximalTorus_le _ (HopfIdeal.torusCommHopfAlgProperty_quotient_ker l)
  obtain ⟨g, hg⟩ := hI.exists_conjugate_eq hJ
  -- The central torus is its own conjugate, so it contains the image of the cocharacter of the
  -- triple, and `h` is tangent to the center.
  have hIl : I ≤ HopfIdeal.ker l.hom :=
    ((hcentral.isNormal.le_conjugate g).trans hg.le).trans hJl
  have hh : h ∈ I.lieSubalgebra (B := k) := by
    rw [HopfIdeal.mem_lieSubalgebra_iff]
    intro x hx
    have hlx : t.cocharacter x = 0 := (HopfIdeal.mem_ker _).mp (hIl hx)
    rw [← t.derivationComp_cocharacter_unit]
    apply (Bialgebra.CounitAlgebra.algEquivSelf k H k).injective
    rw [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, hlx, map_zero, map_zero, map_zero]
  have hcenter := hcentral.lieSubalgebra_le_center hh
  have he : ⁅h, e⁆ = 0 := by
    rw [← lie_skew, neg_eq_zero]
    exact (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hcenter e
  rw [t.lie_h_e_smul k, smul_eq_zero] at he
  exact he.elim two_ne_zero t.e_ne_zero

end reductiveCommHopfAlgProperty

namespace SplitMaximalTorus

variable {r : ℕ}

/-- **A maximal torus of a reductive group is its own centralizer**, as a closed subgroup
scheme. -/
theorem centralizerHopfIdeal_eq_definingIdeal (hH : reductiveCommHopfAlgProperty k H)
    (T : SplitMaximalTorus k H.obj r) :
    BialgHom.centralizerHopfIdeal T.coordinateMap.hom = T.definingIdeal := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  set C := BialgHom.centralizerHopfIdeal T.coordinateMap.hom
  have hCT : C ≤ T.definingIdeal :=
    T.definingIdeal_def ▸ BialgHom.centralizerHopfIdeal_le_kerOfSurjective _ T.surjective
  have hC : C.identityComponent = C := by
    refine le_antisymm (HopfIdeal.identityComponent_le_of_le le_rfl ?_) C.le_identityComponent
    obtain ⟨l, hl⟩ := T.exists_centralizerHopfIdeal_eq_leviDefiningHopfIdeal
    rw [show C = _ from hl]
    exact BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _
  have hred := hH.identityComponent_centralizerHopfIdeal T.coordinateMap.hom
  rw [hC] at hred
  let T' := T.restrict C hCT
  have hcentral : T'.definingIdeal.IsCentral := by
    rw [T'.definingIdeal_def]
    refine (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral _ T'.surjective).mp ?_
    have hcomp : T'.coordinateMap.hom.comp (CommHopfAlgCat.mkQuotient H.obj C).hom =
        T.coordinateMap.hom := BialgHom.ext fun x ↦ T.restrict_coordinateMap_mk C hCT x
    have hle := (BialgHom.centralizerHopfIdeal_comp_le_ker_iff
      (CommHopfAlgCat.mkQuotient H.obj C).hom (CommHopfAlgCat.mkQuotient_surjective _ _)
      T'.coordinateMap.hom (WithConv.toConv (AlgHom.id k _))).mp ?_
    · exact le_bot_iff.mp fun x hx ↦ (RingHom.mem_ker.mp (hle hx) : _)
    · rw [hcomp]
      intro x hx
      rw [RingHom.mem_ker, BialgHom.mapDomain_apply]
      exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hx
  have hbot := hred.eq_bot_of_isMaximalTorus_of_isCentral (I := T'.definingIdeal) ?_ hcentral
  · refine le_antisymm hCT ?_
    intro x hx
    rw [← T.comapOfSurjective_definingIdeal_restrict C hCT, HopfIdeal.mem_comapOfSurjective,
      hbot, HopfIdeal.mem_bot] at hx
    exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mp hx
  · have hmax := T'.isMaximalTorus_geometricFiber k
    exact HopfIdeal.isMaximalTorus_of_baseChange _ _ (Iso.refl _)
      ((splitTorusCommHopfAlgProperty.torus k _) T'.splitTorus_quotient) (HopfIdeal.map_id _) hmax

end SplitMaximalTorus

end TauCeti

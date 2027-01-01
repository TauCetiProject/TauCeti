/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Fiberwise
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Bijective
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Reductive groups without roots are tori

A connected reductive group is a torus exactly when it has no roots. Over a field this is a
statement on the absolute roots of a maximal torus, and neither the group nor the torus has to
split. Over a commutative ring `R` it is a statement on a reductive group scheme `G` with a chosen
split maximal torus `T`: there are no nontrivial adjoint weights exactly when `T = G`.

Over an algebraically closed field, a maximal torus without roots is central, because the
centralizer of a torus in a connected group is determined by the adjoint weights. A connected group
with a normal maximal torus is its own Borel subgroup, hence solvable, and a solvable reductive
group is a torus. Over a ring, the adjoint weights of a fibre are adjoint weights of `T`, so every
fibre of `G` is a torus and is equal to the fibre of `T`. Since `T` is flat and finitely presented
over `R`, it follows that `T = G` (`TauCeti.HopfIdeal.eq_bot_of_forall_residueField`).

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.torus_of_isMaximalTorus_of_isNormal`: a reductive group with
  a normal maximal torus is a torus.
* `TauCeti.reductiveCommHopfAlgProperty.torus_iff_absoluteRoots_eq_empty`: a reductive group over a
  field is a torus exactly when it has no absolute roots.
* `TauCeti.SplitMaximalTorus.definingIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: a
  reductive group scheme over a ring is equal to a chosen split maximal torus exactly when it has no
  roots.

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XIX.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 and 21.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The case of an algebraically closed field. The group is its own Borel subgroup, hence
solvable. -/
private theorem torus_of_isMaximalTorus_of_isNormal_aux [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k H) {J : HopfIdeal k H}
    (hJ : HopfIdeal.IsMaximalTorus k H.obj J) (hN : J.IsNormal) :
    torusCommHopfAlgProperty k H := by
  have : Algebra.Smooth k H := hH.smooth
  have : IsReduced H := isReduced_of_smooth k H
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  obtain ⟨B, -, hB⟩ := hJ.exists_isBorelOverAlgClosed_le
  have hsolv := ((HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop.geometricallySolvable
  rw [hB.eq_bot_of_isMaximalTorus_of_isNormal hJ hN] at hsolv
  exact hH.torus_of_geometricallySolvable <|
    ObjectProperty.prop_of_iso _ (CommHopfAlgCat.quotientBotIso H.obj) hsolv

/-- **A reductive group with a normal maximal torus is a torus.** The torus is cut out by a Hopf
ideal over the ground field, and it is maximal over the algebraic closure. -/
theorem torus_of_isMaximalTorus_of_isNormal (hH : reductiveCommHopfAlgProperty k H)
    {J : HopfIdeal k H.obj} (hJ : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) J)) (hN : J.IsNormal) :
    torusCommHopfAlgProperty k H :=
  .of_torus_baseChange k (AlgebraicClosure k) H <|
    hH.baseChange.torus_of_isMaximalTorus_of_isNormal_aux hJ
      (CommHopfAlgCat.isNormal_baseChangeHopfIdeal hN)

/-- A reductive group over an algebraically closed field is a torus if a maximal torus, presented as
a diagonalizable group, has no nontrivial adjoint weights. -/
private theorem torus_of_nontrivialAdjointWeights_eq_empty [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k H) {X : Type u} [CommGroup X]
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    (h : Derivation.nontrivialAdjointWeights π = ∅) : torusCommHopfAlgProperty k H := by
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  exact hH.torus_of_isMaximalTorus_of_isNormal_aux hT <| HopfIdeal.IsCentral.isNormal <|
    (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral π hπ).mp <|
      (BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty π).mpr h

/-- **A reductive group is a torus exactly when it has no absolute roots.** Here `T` is a torus of
the reductive group `G` over a field, which need not split, and `T` is maximal over the algebraic
closure. -/
theorem torus_iff_absoluteRoots_eq_empty (hH : reductiveCommHopfAlgProperty k H)
    (T : HopfIdeal k H.obj) (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T)) :
    torusCommHopfAlgProperty k H ↔
      T.absoluteRoots hT.of_baseChange_of_isAlgebraic.torus = ∅ := by
  have hT' := hT.of_baseChange_of_isAlgebraic.torus
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.isCocomm k H
    exact T.absoluteRoots_eq_empty_of_isCocomm _
  · refine .of_torus_baseChange k (AlgebraicClosure k) H <|
      hH.baseChange.torus_of_nontrivialAdjointWeights_eq_empty
        ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
          (hT'.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top)
        (BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _))
        ?_ (Set.eq_empty_of_forall_notMem fun χ hχ ↦ ?_)
    · convert hT using 1
      ext x
      rw [HopfIdeal.mem_kerOfSurjective, BialgHom.characterRestriction_mkQuotient_eq_zero_iff]
    · exact Set.eq_empty_iff_forall_notMem.mp h (.ofMul χ) ((T.mem_absoluteRoots_iff hT').mpr hχ)

end reductiveCommHopfAlgProperty

namespace SplitMaximalTorus

section Ring

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **A reductive group scheme without roots is its split maximal torus**, over every base. Here
`G` is a reductive group scheme over `R` and `T` is a chosen split maximal torus without nontrivial
adjoint weights. Every fibre of `G` is then a torus, so it is equal to the fibre of `T`. -/
theorem definingIdeal_eq_bot_of_nontrivialAdjointWeights_eq_empty (T : SplitMaximalTorus R H r)
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (h : Derivation.nontrivialAdjointWeights T.coordinateMap.hom = ∅) :
    T.definingIdeal = ⊥ := by
  have hgeom (K : Type u) [Field K] [Algebra R K] [IsAlgClosed K] :
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) T.definingIdeal = ⊥ := by
    have hT := (T.baseChange K).isMaximalTorus_definingIdeal
    rw [definingIdeal_eq_kerOfSurjective] at hT
    rw [← T.definingIdeal_baseChange K]
    refine (T.baseChange K).isMaximalTorus_definingIdeal.eq_bot <|
      (hH.fiber K).torus_of_nontrivialAdjointWeights_eq_empty _ _ hT <|
        Set.eq_empty_of_subset (Derivation.nontrivialAdjointWeights_baseChange_subset _ _
          (T.baseChange_coordinateMap_hom_one_tmul K)) h
  have : Algebra.Smooth R H := hH.smooth
  have hsmooth := SplitTorus.algebraSmooth_coordinateRing R (ULift.{u} (Fin r))
  have : Algebra.FinitePresentation R (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj := hsmooth.finitePresentation
  have : Module.Flat R (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj :=
    inferInstanceAs (Module.Flat R (MonoidAlgebra R _))
  have : Module.Flat R (H ⧸ T.definingIdeal.toIdeal) := by
    rw [definingIdeal_eq_kerOfSurjective]
    exact .of_linearEquiv (CommHopfAlgCat.ofIso (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso
      T.coordinateMap T.surjective)).toLinearEquiv
  have hfg : T.definingIdeal.toIdeal.FG := by
    rw [definingIdeal_eq_kerOfSurjective, HopfIdeal.kerOfSurjective_toIdeal]
    exact Algebra.FinitePresentation.ker_fG_of_surjective T.coordinateMap.hom.toAlgHom T.surjective
  refine T.definingIdeal.eq_bot_of_forall_residueField hfg fun p ↦ ?_
  let κ := p.asIdeal.ResidueField
  let K := AlgebraicClosure κ
  refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K) ?_
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := κ) R K, hgeom K,
    CommHopfAlgCat.baseChangeHopfIdeal_bot]
  ext x
  simp [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (CommHopfAlgCat.baseChangeTowerIso (E := κ) R K H).hom).1]

/-- **A reductive group scheme is equal to a chosen split maximal torus exactly when it has no
roots**, over every base. -/
theorem definingIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty (T : SplitMaximalTorus R H r)
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H)) :
    T.definingIdeal = ⊥ ↔ Derivation.nontrivialAdjointWeights T.coordinateMap.hom = ∅ := by
  refine ⟨fun h ↦ ?_, T.definingIdeal_eq_bot_of_nontrivialAdjointWeights_eq_empty hH⟩
  have := T.isCocomm_of_definingIdeal_eq_bot h
  exact Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm _

end Ring

end SplitMaximalTorus

end TauCeti

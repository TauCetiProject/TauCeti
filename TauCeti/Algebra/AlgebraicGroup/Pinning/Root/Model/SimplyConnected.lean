/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.AbsoluteRootData
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsogenyTheorem
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Isogeny.Source
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Coroot
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.DualAction.FundamentalGroup
import TauCeti.LinearAlgebra.RootSystem.RootSpan
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Cover

/-!
# Simply connected split semisimple groups in terms of root data

Let `G` be a semisimple group over a field of characteristic zero, with a split maximal torus and
its root datum `P`. This file proves that `G` is simply connected if and only if the
coroots of `P` span the cocharacter lattice of the torus.

If the coroots span, then every central isogeny onto `G` from a semisimple group is an isomorphism
by `TauCeti.SplitMaximalTorus.simplyConnected_of_corootSpan_eq_top`. Conversely, the existence
theorem gives a pinned group `G'` whose root datum is the simply connected cover of `P`, and by the
isogeny theorem there is a central isogeny `G' → G`. If `G` is simply connected, then `G'` and `G`
are isomorphic, so they have isomorphic root data, and the coroots of the cover span.

## Main results

* `TauCeti.SplitMaximalTorus.simplyConnected_iff_corootSpan_eq_top`: the criterion.
* `TauCeti.SplitMaximalTorus.RootModel.simplyConnected_iff_corootSpan_eq_top`: the criterion for a
  root model.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.4 and Chapter 23.
* T. A. Springer, *Reductive groups*, §2.15.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

namespace RootModel

/-- If a pinned semisimple group is simply connected, then its coroots span the cocharacter lattice
of the torus. -/
private theorem corootSpan_eq_top_of_simplyConnected [Algebra.Smooth k H] {p : Pinning k H r}
    (M : p.torus.RootModel p.borel b)
    (hH : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (h : simplyConnectedSemisimpleCommHopfAlgProperty k ⟨FiniteTypeCommHopfAlgCat.of k H, hH⟩) :
    P.corootSpan ℤ = ⊤ := by
  classical
  have := M.finite_index
  have := M.isReduced
  have hred := hH.reductive
  have : Module.Finite ℤ X := .equiv M.characterEquiv.symm
  have : Module.Finite ℤ Y := .equiv M.cocharacterEquiv.symm
  have := (M.semisimple_iff_finite_quotient_rootSpan hred).mp hH
  have := P.finite_quotient_rootSpan_iff_finite_quotient_corootSpan.mp this
  have := Fintype.ofFinite P.Component
  -- The morphism to the simply connected cover is injective on weights because `G` is semisimple.
  let f := b.simplyConnectedCoverHom
  have hw : Function.Injective f.weightMap := by
    rw [← LinearMap.ker_eq_bot, b.ker_simplyConnectedCoverHom_weightMap,
      P.corootKer_eq_bot_of_isTorsion_quotient_corootSpan
        (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)]
  -- A pinned group with the covering root datum has a central isogeny onto `G`, which is an
  -- isomorphism by assumption. So the two root data are isomorphic.
  obtain ⟨H', _, _, p', ⟨M'⟩⟩ := b.simplyConnectedCoverBase.exists_pinning_rootModel k
  obtain ⟨φ, hφ, -⟩ := M.exists_isCentralIsogeny_of_rootPairingHom M' f
    (fun i hi ↦ by simpa [f] using hi) hw
    b.simplyConnectedCoverHom_coweightMap_injective
  have hH' : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H') :=
    hH.of_isIsogeny φ hφ.isIsogeny inferInstance
      p'.reductive.reductiveCommHopfAlgProperty.geometricallyConnected
  have : IsIso φ := hφ.isIsogeny.isIso_iff_surjective.mpr <|
    h.surjective (K := ⟨FiniteTypeCommHopfAlgCat.of k H', hH'⟩) ⟨⟨φ⟩⟩ hφ
  obtain ⟨e⟩ := M.nonempty_equiv_of_baseChange_iso M' hred
    ((CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure k)).mapIso (asIso φ))
  have : Subsingleton (_ ⧸ b.simplyConnectedCover.corootSpan ℤ) :=
    Submodule.Quotient.subsingleton_iff.mpr b.corootSpan_simplyConnectedCover
  exact Submodule.Quotient.subsingleton_iff.mp e.fundamentalGroupEquiv.toEquiv.subsingleton

end RootModel

/-- **A semisimple group is simply connected exactly when its coroots span the cocharacter
lattice** of a split maximal torus `T`, over a field of characteristic zero. Here `P` is a root
datum whose weight lattice is identified with the characters of `T` by `e`, such that the roots are
the nontrivial adjoint weights of `T`, and the simple reflections are induced by rational points
normalizing `T`. -/
theorem simplyConnected_iff_corootSpan_eq_top (b : P.Base)
    (hH : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ))
    (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (e (P.root i))) =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    (hrefl : ∀ i ∈ b.support, ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
      ∀ x, w (.ofAdd (e x)) = .ofAdd (e (P.reflection i x))) :
    simplyConnectedSemisimpleCommHopfAlgProperty k ⟨FiniteTypeCommHopfAlgCat.of k H, hH⟩ ↔
      P.corootSpan ℤ = ⊤ := by
  refine ⟨fun h ↦ ?_, T.simplyConnected_of_corootSpan_eq_top b hH e
    (fun i _ ↦ hroot.le (Set.mem_range_self i)) hrefl⟩
  have : Algebra.Smooth k H := hH.smooth
  obtain ⟨p, -, ⟨M⟩⟩ := T.exists_pinning_rootModel b hH.reductive e hroot hrefl
  exact M.corootSpan_eq_top_of_simplyConnected hH h

/-- **A semisimple group with a root model is simply connected exactly when its coroots span the
cocharacter lattice** of the torus, over a field of characteristic zero. -/
theorem RootModel.simplyConnected_iff_corootSpan_eq_top {T : SplitMaximalTorus k H r}
    {B : HopfIdeal k H} (M : T.RootModel B b)
    (hH : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    simplyConnectedSemisimpleCommHopfAlgProperty k ⟨FiniteTypeCommHopfAlgCat.of k H, hH⟩ ↔
      P.corootSpan ℤ = ⊤ :=
  T.simplyConnected_iff_corootSpan_eq_top b hH M.characterEquiv M.range_root_eq fun i _ ↦
    have ⟨g, hg⟩ := M.exists_normalizerCharacterHom_apply_eq_reflection i
    ⟨_, (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ _).mpr ⟨g, rfl⟩, hg⟩

end TauCeti.SplitMaximalTorus

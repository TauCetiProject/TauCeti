/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# The based root datum of a split reductive group does not depend on choices

A root model (`TauCeti.SplitMaximalTorus.RootModel`) of a reductive group over a field depends on a
split maximal torus and on a subgroup which determines the base. This file compares two root models,
on two groups which are isomorphic over the algebraic closure. Their based root data are isomorphic,
in every characteristic. So the tori have the same rank, and the Cartan matrices agree up to a
bijection of the simple roots. The proof compares the absolute root data of the groups
(`TauCeti.AbsoluteRootData.existsUnique_isConjugation_map_base_eq`).

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.exists_equiv_map_eq_of_baseChange_iso`: the based root data
  are isomorphic.
* `TauCeti.SplitMaximalTorus.RootModel.exists_supportEquiv_cartanMatrix_eq_of_baseChange_iso`: the
  Cartan matrices agree up to a bijection of the simple roots.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
* T. A. Springer, *Reductive groups*, in *Automorphic forms, representations and L-functions*
  (1979), 2.3.
-/

public section

open CategoryTheory Module RootPairing.Base

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {k : Type u} [Field k] {H L : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k L] {r s : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {T' : SplitMaximalTorus k L s}
  {B' : HopfIdeal k L}

/-- The based root datum of a root model is that of an absolute root datum of the group. -/
private theorem exists_absoluteRootData (M : T.RootModel B b)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    ∃ (D : AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k H) ι (ULift.{u} (Fin r) →₀ ℤ)
      (Dual ℤ (ULift.{u} (Fin r) →₀ ℤ))) (g : P.Equiv D.rootDatum), b.map g = D.base := by
  let g := P.equivMapDual (.refl ι) M.characterEquiv
  refine ⟨.ofSplit hH T (P.mapDual (.refl ι) M.characterEquiv) (b.map g) ?_ fun i _ ↦ ?_, g, ?_⟩
  · simpa using M.range_root_eq
  · refine ⟨_, (M.weylGroupEquiv.symm (RootPairing.weylGroup.ofIdx P i)).property, fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
    have h := g.weightEquiv_reflection i x
    rw [RootPairing.equivMapDual_weightEquiv, RootPairing.equivMapDual_indexEquiv,
      Equiv.refl_apply] at h
    refine (M.weylGroupEquiv_symm_apply _ x).trans ?_
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
    exact congrArg Multiplicative.ofAdd h
  · exact (AbsoluteRootData.base_ofSplit ..).symm

/-- **The based root datum of a split reductive group does not depend on choices.** If two reductive
groups over a field are isomorphic over the algebraic closure, then the based root data of root
models on any split maximal tori are isomorphic. -/
theorem exists_equiv_map_eq_of_baseChange_iso (M : T.RootModel B b) (N : T'.RootModel B' c)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) L) :
    ∃ g : P.Equiv Q, b.map g = c := by
  have hL : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k L) :=
    .of_baseChange ((reductiveCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
      (ObjectProperty.isoMk _ f) hH.baseChange)
  obtain ⟨D, g, hg⟩ := M.exists_absoluteRootData hH
  obtain ⟨D', g', hg'⟩ := N.exists_absoluteRootData hL
  obtain ⟨F, -, hF⟩ := (D.existsUnique_isConjugation_map_base_eq D' f.symm).exists
  exact ⟨.comp (.symm _ _ g') (.comp F g), by
    rw [RootPairing.Base.map_comp, RootPairing.Base.map_comp, hg, hF, ← hg', map_symm_map]⟩

/-- **The Cartan matrix of a split reductive group does not depend on choices.** If two reductive
groups over a field are isomorphic over the algebraic closure, then the Cartan matrices given by
root models on any split maximal tori agree up to a bijection of the simple roots. -/
theorem exists_supportEquiv_cartanMatrix_eq_of_baseChange_iso (M : T.RootModel B b)
    (N : T'.RootModel B' c)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) L) :
    ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j := by
  classical
  obtain ⟨g, rfl⟩ := M.exists_equiv_map_eq_of_baseChange_iso N hH f
  exact ⟨b.supportMapEquiv g, b.cartanMatrixIn_apply_eq_of_indexEquiv_eq ℤ _ g.toHom
    fun i ↦ (b.supportMapEquiv_apply_coe g i).symm⟩

end TauCeti.SplitMaximalTorus.RootModel

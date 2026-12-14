/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.TranslatedAffineCover.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Chart

import Mathlib.RingTheory.Localization.InvSubmonoid
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# A principal-open parameter space for translated affine covers

An irreducible group scheme locally of finite type over an algebraically closed field
admits a finite flat parameter chart such that the rational restrictions of the
translated open form an affine open cover. The parameter space is a nonempty
principal open of affine space.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §6, Theorem 6.4, for affine translates in
  the projectivity argument.
* The Stacks Project, Tags 00OW (Noether normalization) and 051R (generic freeness).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- There is an affine open immersion into the group and a finite flat surjective parameter
map from that open to a nonempty principal open of affine space. The rational restrictions
of the translated open form an affine open cover of the group. -/
theorem exists_translatedAffineCover (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]
    {U : G.left.Opens} (hU : IsAffineOpen U) (hne : (U : Set G.left).Nonempty) :
    ∃ (n : ℕ) (r : MvPolynomial (Fin n) k) (C : Over (Spec (.of k)))
      (i : C ⟶ G),
      let T := Over.mk (Spec.algebraMap k (Localization.Away r))
      ∃ (p : C ⟶ T) (hf : IsFinite p.left),
        r ≠ 0 ∧ IsOpenImmersion i.left ∧ IsAffine C.left ∧ Flat p.left ∧ Surjective p.left ∧
        (∀ q : 𝟙_ (Over (Spec (.of k))) ⟶ T, IsAffineOpen
          ((lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U)) ∧
        (⨆ q : 𝟙_ (Over (Spec (.of k))) ⟶ T,
          (lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U) = ⊤ := by
  obtain ⟨W, i, n, r, p, hi, hWa, hWn, hr, hp, hflat, hsurj, -, hw⟩ :=
    G.hom.exists_isOpenImmersion_isFinite_flat_surjective_localizationAway_mvPolynomial
  let C := Over.mk (i ≫ G.hom)
  let T := Over.mk (Spec.algebraMap k (Localization.Away r))
  let j : C ⟶ G := Over.homMk i rfl
  let q : C ⟶ T := Over.homMk p hw.symm
  have : IrreducibleSpace C.left := i.isOpenEmbedding.irreducibleSpace
  have : IsDominant j.left := isDominant_of_isOpenImmersion i
  have : LocallyOfFiniteType T.hom := by
    apply LocallyOfFiniteType.Spec_algebraMap_iff.mpr
    let R := MvPolynomial (Fin n) k
    have : Algebra.FiniteType R (Localization.Away r) :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers r) _
    exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k R) this
  let hq : IsFinite q.left := by simpa only [q, Over.homMk_left] using hp
  let hqSurj : Surjective q.left := by simpa only [q, Over.homMk_left] using hsurj
  have hj : IsOpenImmersion j.left := by simpa only [j, Over.homMk_left] using hi
  have hqFlat : Flat q.left := by simpa only [q, Over.homMk_left] using hflat
  refine ⟨n, r, C, j, q, hq, hr, hj, hWa, hqFlat, hqSurj, ?_, ?_⟩
  · exact fun s ↦ isAffineOpen_preimage_translatedFiberSubsetOpen j q hU s
  · exact iSup_preimage_translatedFiberSubsetOpen_eq_top j q U hne

end TauCeti.GroupScheme

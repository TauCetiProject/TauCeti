/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import Mathlib.GroupTheory.Torsion
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Continuous
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Rational
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.SeparableDescent
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.Topology.Algebra.Group.OpenStabilizer

/-!
# Rational characters of a group of multiplicative type are detected by a split torus

Let `M = Spec H` be a group of multiplicative type over a field `k`. There are a split torus `T` and
a homomorphism `T → M` such that a rational character of `M` pulls back to the trivial character of
`T` exactly when it has finite order
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_splitTorus_hom`). Hence a rational character
of `M` which is trivial on every split subtorus has finite order.

In the proof, `T` is the split torus with character group `X / X_tors`, where `X = X*_k(M)` is the
group of rational characters. The geometric characters of `M` form a finitely generated group on
which the absolute Galois group acts through a finite quotient. The product over this quotient is an
equivariant map to the rational characters, which gives the homomorphism `T → M` by descent. No
hypothesis on `k` is needed.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15-16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.multiplicativeTypeCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- For an injective homomorphism `e` on the quotient of `X` by its torsion subgroup and `n ≠ 0`, the
`n`-th power of the image of `x` is trivial exactly when `x` has finite order. -/
private theorem map_mk_torsion_pow_eq_one_iff {X Y : Type*} [CommGroup X] [Group Y]
    {e : X ⧸ CommGroup.torsion X →* Y} (he : Function.Injective e) {n : ℕ} (hn : n ≠ 0) (x : X) :
    e (QuotientGroup.mk' _ x) ^ n = 1 ↔ IsOfFinOrder x := by
  rw [← map_pow, map_eq_one_iff e he, pow_eq_one_iff_left hn, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact CommGroup.mem_torsion _

/-- **The rational characters of a group of multiplicative type are detected, up to finite order, by
a homomorphism from a split torus.** In coordinates, `ν : H → T` is the homomorphism `Spec T → M`
from a split torus to `M = Spec H`, and a rational character of `M` pulls back to the trivial
character exactly when it has finite order. -/
theorem exists_splitTorus_hom (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ (T : FiniteTypeCommHopfAlgCat.{u, u} k) (ν : H.obj ⟶ T.obj),
      splitTorusCommHopfAlgProperty k T ∧
        ∀ χ : GroupLike k H.obj, ν.hom.mapGroupLike χ = 1 ↔ IsOfFinOrder χ := by
  -- The Galois action on the geometric characters factors through a finite group.
  have : Group.FG (CommHopfAlgCat.geometricCharacterGroup H.obj) := inferInstance
  let Γ := (MulDistribMulAction.toMulAut (Field.absoluteGaloisGroup k)
    (CommHopfAlgCat.geometricCharacterGroup H.obj)).range
  have : Finite Γ :=
    finite_range_toMulAut_of_isOpen_stabilizer CommHopfAlgCat.stabilizer_groupLike_isOpen
  have := Fintype.ofFinite Γ
  -- By definition, the image of `σ` in `Γ` acts as `σ`.
  have hΓ (σ) (x : CommHopfAlgCat.geometricCharacterGroup H.obj) :
      (⟨_, σ, rfl⟩ : Γ) • x = σ • x := rfl
  let X := GroupLike k H.obj
  let L := X ⧸ CommGroup.torsion X
  have : IsMulTorsionFree L := inferInstance
  let T : FiniteTypeCommHopfAlgCat.{u, u} k :=
    DiagonalizableGroup.coordinateRing k (FGCommGrpCat.of L)
  have hT : splitTorusCommHopfAlgProperty k T := splitTorusCommHopfAlgProperty_coordinateRing k _
  -- The norm over the finite group `Γ`, from the geometric characters to the rational ones.
  let N' : CommHopfAlgCat.geometricCharacterGroup H.obj →* X :=
    hH.groupLikeEquivFixedPoints.symm.toMonoidHom.comp
      ((MonoidHom.mk' (orbitProd Γ) (orbitProd_mul Γ)).codRestrict _ fun x ↦
        (FixedPoints.mem_subgroup _ _ _).2 fun σ ↦ (hΓ σ _).symm.trans (smul_orbitProd Γ _ x))
  -- The value of `N'` is the descent of the orbit product, by definition of `N'`.
  have hN'_apply (x) : groupLikeBaseChange (N' x) = orbitProd Γ x :=
    hH.groupLikeBaseChange_groupLikeEquivFixedPoints_symm _
  let e : L →* GroupLike k T.obj :=
    (MonoidAlgebra.groupLikeEquiv (R := k) (H := L)).symm.toMonoidHom
  have he : Function.Injective e := by
    simpa [e] using (MonoidAlgebra.groupLikeEquiv (R := k) (H := L)).symm.injective
  let f : CommHopfAlgCat.geometricCharacterGroup H.obj →*
      CommHopfAlgCat.geometricCharacterGroup T.obj :=
    groupLikeBaseChange.comp (e.comp ((QuotientGroup.mk' (CommGroup.torsion X)).comp N'))
  -- `f` is by definition the composite of these maps.
  have hf_apply (x) : f x = groupLikeBaseChange (e (QuotientGroup.mk' _ (N' x))) := rfl
  have hN' (χ : X) : N' (groupLikeBaseChange χ) = χ ^ Fintype.card Γ := by
    refine groupLikeBaseChange_injective (K := AlgebraicClosure k) ?_
    rw [hN'_apply, map_pow, orbitProd_eq_pow_card Γ]
    rintro ⟨_, σ, rfl⟩
    rw [hΓ, CommHopfAlgCat.smul_groupLikeBaseChange]
  have hf (σ : Field.absoluteGaloisGroup k) (x) : f (σ • x) = σ • f x := by
    have hx : N' (σ • x) = N' x := groupLikeBaseChange_injective (K := AlgebraicClosure k) <| by
      rw [hN'_apply, hN'_apply, ← hΓ, orbitProd_smul]
    rw [hf_apply, hf_apply, hx, CommHopfAlgCat.smul_groupLikeBaseChange]
  obtain ⟨ν, hν, -⟩ := existsUnique_geometricCharacterMap_eq_of_multiplicativeType hH
    (hT.torus.multiplicativeType k T) f hf
  refine ⟨T, ν, hT, fun χ ↦ ?_⟩
  have key : ν.hom.mapGroupLike χ = e (QuotientGroup.mk' _ χ) ^ Fintype.card Γ := by
    refine groupLikeBaseChange_injective (K := AlgebraicClosure k) ?_
    rw [← CommHopfAlgCat.geometricCharacterMap_groupLikeBaseChange, hν, hf_apply, hN', map_pow,
      map_pow]
  rw [key, map_mk_torsion_pow_eq_one_iff he Fintype.card_ne_zero]

end TauCeti.multiplicativeTypeCommHopfAlgProperty

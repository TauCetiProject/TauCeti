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
        (FixedPoints.mem_subgroup _ _ _).2 fun σ ↦ smul_orbitProd Γ ⟨_, σ, rfl⟩ x)
  let e : L →* GroupLike k T.obj :=
    (MonoidAlgebra.groupLikeEquiv (R := k) (H := L)).symm.toMonoidHom
  let f : CommHopfAlgCat.geometricCharacterGroup H.obj →*
      CommHopfAlgCat.geometricCharacterGroup T.obj :=
    groupLikeBaseChange.comp (e.comp ((QuotientGroup.mk' (CommGroup.torsion X)).comp N'))
  -- `f` is by definition the composite of these maps.
  have hf_apply (x) : f x = groupLikeBaseChange (e (QuotientGroup.mk' _ (N' x))) := rfl
  have hN' (χ : X) : N' (groupLikeBaseChange χ) = χ ^ Fintype.card Γ := by
    refine (MulEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    rw [coe_groupLikeEquivFixedPoints_apply, map_pow]
    refine orbitProd_eq_pow_card Γ ?_
    rintro ⟨_, σ, rfl⟩
    exact CommHopfAlgCat.smul_groupLikeBaseChange σ χ
  have hf (σ : Field.absoluteGaloisGroup k) (x) : f (σ • x) = σ • f x := by
    have hx : N' (σ • x) = N' x :=
      congrArg hH.groupLikeEquivFixedPoints.symm
        (Subtype.ext (orbitProd_smul Γ ⟨_, σ, rfl⟩ x))
    rw [hf_apply, hf_apply, hx, CommHopfAlgCat.smul_groupLikeBaseChange]
  obtain ⟨ν, hν, -⟩ := existsUnique_geometricCharacterMap_eq_of_multiplicativeType hH
    (hT.torus.multiplicativeType k T) f hf
  refine ⟨T, ν, hT, fun χ ↦ ?_⟩
  have key : ν.hom.mapGroupLike χ = e (QuotientGroup.mk' _ χ) ^ Fintype.card Γ := by
    refine groupLikeBaseChange_injective (K := AlgebraicClosure k) ?_
    rw [← CommHopfAlgCat.geometricCharacterMap_groupLikeBaseChange, hν, hf_apply, hN', map_pow,
      map_pow]
  rw [key, ← map_pow, map_eq_one_iff e (MulEquiv.injective _),
    pow_eq_one_iff_left Fintype.card_ne_zero, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact CommGroup.mem_torsion _

end TauCeti.multiplicativeTypeCommHopfAlgProperty

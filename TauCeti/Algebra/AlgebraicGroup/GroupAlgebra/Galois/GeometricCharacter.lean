/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Character
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.HomEquiv
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Geometric characters of a descended group algebra

The characters of a group algebra descended along a finite Galois extension `L/k`
recover its exponent group over every `L`-algebra `K` with connected prime spectrum. Compatible
scalar automorphisms of `K` and `L` act on those characters by the prescribed action
on exponents. In particular, taking `K` to be an algebraic closure recovers the
absolute-Galois module of geometric characters, not just the characters over `L`.

The comparison `groupAlgebraInvariantsPointsMulEquiv` identifies points over an
algebra of the splitting field with homomorphisms from the exponent group to units.
It is natural in the exponent group and equivariant on points over the splitting field.

No finite generation or torsion-freeness assumption on the exponent group is needed.
The comparison uses `groupAlgebraInvariantsCharacterEquiv` over `L` and the
scalar-tower equivalence for characters.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Appendix A.64.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k L K M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
  [FiniteDimensional k L] [IsGalois k L]
  [CommRing K] [ConnectedSpace (PrimeSpectrum K)] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
  (ρ : Representation ℤ (L ≃ₐ[k] L) M)

private theorem splitting_groupLike_span_eq_top :
    Submodule.span L (Set.range (_root_.GroupLike.val
      (R := L) (A := L ⊗[k] groupAlgebraInvariants ρ))) = ⊤ := by
  rw [← Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
  exact CoalgHom.groupLikeSetSpan_eq_top_of_surjective
    (groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm.toCoalgHom
    (groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm.surjective
    (TauCeti.MonoidAlgebra.groupLikeSetSpan_eq_top L _)

/-- Characters of a descended group algebra over any algebra over the splitting field
with connected prime spectrum are its original exponent group. -/
noncomputable def groupAlgebraInvariantsGeometricCharacterEquiv :
    GroupLike K (K ⊗[k] groupAlgebraInvariants ρ) ≃* Multiplicative M :=
  (groupLikeScalarTowerEquiv (K := K) (splitting_groupLike_span_eq_top ρ)).symm.trans
    (groupAlgebraInvariantsCharacterEquiv ρ)

/-- The inverse character comparison is the coefficient extension of the character
with the same exponent over the splitting field. -/
@[simp]
theorem groupAlgebraInvariantsGeometricCharacterEquiv_symm_apply_val (m : Multiplicative M) :
    ((groupAlgebraInvariantsGeometricCharacterEquiv (K := K) ρ).symm m).val =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K)
        (AlgHom.id k (groupAlgebraInvariants ρ))
        ((groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm
          (MonoidAlgebra.single m 1)) := by
  simp only [groupAlgebraInvariantsGeometricCharacterEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, val_groupLikeScalarTowerEquiv,
    groupAlgebraInvariantsCharacterEquiv_symm_apply_val]

/-- A geometric character has exponent `m` exactly when it is the extension of the
splitting-field character indexed by `m`. -/
@[simp]
theorem groupAlgebraInvariantsGeometricCharacterEquiv_apply_eq_iff
    (x : GroupLike K (K ⊗[k] groupAlgebraInvariants ρ)) (m : Multiplicative M) :
    groupAlgebraInvariantsGeometricCharacterEquiv (K := K) ρ x = m ↔
      x.val = Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K)
        (AlgHom.id k (groupAlgebraInvariants ρ))
        ((groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm
          (MonoidAlgebra.single m 1)) := by
  rw [← groupAlgebraInvariantsGeometricCharacterEquiv_symm_apply_val]
  exact (groupAlgebraInvariantsGeometricCharacterEquiv (K := K) ρ).toEquiv.eq_symm_apply.symm.trans
    _root_.GroupLike.val_injective.eq_iff.symm

/-- The character comparison intertwines compatible scalar automorphisms with the
given action on exponents. -/
theorem groupAlgebraInvariantsGeometricCharacterEquiv_smul
    (σ : K ≃ₐ[k] K) (τ : L ≃ₐ[k] L)
    (hστ : ∀ a, σ (algebraMap L K a) = algebraMap L K (τ a))
    (x : GroupLike K (K ⊗[k] groupAlgebraInvariants ρ)) :
    groupAlgebraInvariantsGeometricCharacterEquiv (K := K) ρ (σ • x) =
      Multiplicative.ofAdd
        (ρ τ (groupAlgebraInvariantsGeometricCharacterEquiv (K := K) ρ x).toAdd) := by
  obtain ⟨y, rfl⟩ :=
    (groupLikeScalarTowerEquiv (K := K) (splitting_groupLike_span_eq_top ρ)).surjective x
  rw [← groupLikeScalarTowerEquiv_smul _ σ τ hστ]
  simp only [groupAlgebraInvariantsGeometricCharacterEquiv, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, groupAlgebraInvariantsCharacterEquiv_smul]

section Points

open MultiplicativeType

variable (A : Type*) [CommSemiring A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]

/-- Points of the descended group algebra over a splitting algebra are characters
of the exponent group. Convolution corresponds to pointwise multiplication. -/
noncomputable def groupAlgebraInvariantsPointsMulEquiv :
    WithConv (groupAlgebraInvariants ρ →ₐ[k] A) ≃* (Multiplicative M →* Aˣ) :=
  (splitPointsMulEquiv A (splitting_groupLike_span_eq_top ρ)).trans
    (groupAlgebraInvariantsCharacterEquiv ρ).monoidHomCongrLeft

/-- The character at exponent `m` evaluates the extended point on the inverse
image of the monomial indexed by `m` under the splitting. -/
@[simp]
theorem val_groupAlgebraInvariantsPointsMulEquiv_apply
    (b : WithConv (groupAlgebraInvariants ρ →ₐ[k] A)) (m : Multiplicative M) :
    (groupAlgebraInvariantsPointsMulEquiv ρ A b m : A) =
      AlgHom.liftEquiv k L (groupAlgebraInvariants ρ) A b.ofConv
        ((groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm (MonoidAlgebra.single m 1)) := by
  simp [groupAlgebraInvariantsPointsMulEquiv]

variable {A ρ} {N : Type*} [AddCommGroup N] {τ : Representation ℤ (L ≃ₐ[k] L) N}

/-- The map of points induced by an intertwiner is precomposition on characters. -/
theorem groupAlgebraInvariantsPointsMulEquiv_mapDomain
    (f : Representation.IntertwiningMap ρ τ) (b : WithConv (groupAlgebraInvariants τ →ₐ[k] A)) :
    groupAlgebraInvariantsPointsMulEquiv ρ A
        (BialgHom.mapDomain f.groupAlgebraInvariantsBialgHom b) =
      (groupAlgebraInvariantsPointsMulEquiv τ A b).comp
        f.toLinearMap.toAddMonoidHom.toMultiplicative := by
  refine MonoidHom.ext fun m ↦ ?_
  simp only [groupAlgebraInvariantsPointsMulEquiv, MulEquiv.trans_apply,
    splitPointsMulEquiv_mapDomain A _ (splitting_groupLike_span_eq_top τ),
    MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply]
  apply congrArg (splitPointsMulEquiv A (splitting_groupLike_span_eq_top τ) b)
  apply (groupAlgebraInvariantsCharacterEquiv τ).injective
  have hχ : characterMap L f.groupAlgebraInvariantsBialgHom =
      (Bialgebra.TensorProduct.map (.id L L) f.groupAlgebraInvariantsBialgHom).mapGroupLike :=
    MonoidHom.ext fun _ ↦ _root_.GroupLike.val_injective <| by
      rw [val_characterMap_apply, BialgHom.val_mapGroupLike]
  simp [hχ, f.groupAlgebraInvariantsCharacterEquiv_map]

/-- On points over the splitting field the comparison intertwines the Galois action
and the diagonalizable points action. -/
theorem groupAlgebraInvariantsPointsMulEquiv_mapValue_algEquiv
    (σ : L ≃ₐ[k] L) (b : WithConv (groupAlgebraInvariants ρ →ₐ[k] L)) :
    groupAlgebraInvariantsPointsMulEquiv ρ L (AlgHom.mapValue (σ : L →ₐ[k] L) b) =
      ρ.diagonalizablePointsAction σ (groupAlgebraInvariantsPointsMulEquiv ρ L b) := by
  refine MonoidHom.ext fun m ↦ Units.ext ?_
  rw [Representation.coe_diagonalizablePointsAction_apply]
  simp only [groupAlgebraInvariantsPointsMulEquiv, MulEquiv.trans_apply,
    splitPointsMulEquiv_mapValue_algEquiv, MulEquiv.monoidHomCongrLeft_apply,
    MonoidHom.comp_apply, MonoidHom.conjComp_apply_apply]
  simp

end Points

end TauCeti.GaloisDescent

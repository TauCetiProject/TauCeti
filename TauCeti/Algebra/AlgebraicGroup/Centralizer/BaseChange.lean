/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.RingTheory.Pure.Basic

/-!
# Base change of the centralizer of a homomorphism

Let `L → G` be a homomorphism of affine groups over a commutative ring `R`, given by a morphism
`π : H →ₐc[R] C` of coordinate algebras with `C` projective over `R`, and let `S` be a commutative
`R`-algebra. The centralizer of `L_S` in `G_S` is the base change of the centralizer of `L` in `G`,
as a closed subgroup scheme of `G_S`. No flatness of `S` or `G` is needed.

A point of `G` with values in an `S`-algebra `A` centralizes `L` if and only if it commutes with the
universal point of `L`, which has values in `A ⊗[R] C`. This is also the condition for the
corresponding point of `G_S` to centralize `L_S`, because `A ⊗[S] (S ⊗[R] C)` is `A ⊗[R] C`.

## Main results

* `BialgHom.baseChangePointsMulEquiv_mem_centralizerPointsSubgroup_iff`: the comparison of points.
* `BialgHom.baseChangeHopfIdeal_centralizerHopfIdeal`: the equality of Hopf ideals.
* `BialgHom.centralizerHopfIdeal_monoidAlgebraBaseChange`: the same equality for a homomorphism
  `D(X) → G` from the diagonalizable monoid scheme `D(X) = Spec R[X]` of a commutative monoid `X`,
  whose base change is given by a map to `S[X]`. If `X` is a group, `D(X)` is a diagonalizable
  group.
* `TauCeti.HopfIdeal.baseChangeHopfIdeal_centralizerHopfIdeal_mkBialgHom`: the same for a closed
  subgroup given by its defining ideal.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.k.
-/

public section

open TensorProduct WithConv TauCeti

namespace BialgHom

variable {R S H C : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [HopfAlgebra R H]
  [CommRing C] [Bialgebra R C] [Module.Projective R C]

/-- Let `A` be an `S`-algebra. An `A`-valued point `g` of `G` centralizes `L → G` if and only if the
corresponding point of `G_S` centralizes `L_S → G_S`. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_centralizerPointsSubgroup_iff (π : H →ₐc[R] C) {A : Type*}
    [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] (g : WithConv (H →ₐ[R] A)) :
    -- `no_index` hides the carriers of `.of S A` and `.of S (S ⊗[R] H)` from the index of `simp`,
    -- which does not match them with `A` and `S ⊗[R] H`. The statement is a plain `_ ∈ _`.
    Membership.mem (γ := no_index _)
        (no_index (centralizerPointsSubgroup (Bialgebra.TensorProduct.map (.id S S) π) (.of S A)))
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) g) ↔
      g ∈ centralizerPointsSubgroup π (.of R A) := by
  -- `e` identifies the value algebras `A ⊗[S] (S ⊗[R] C)` and `A ⊗[R] C` of the universal points.
  let e := Algebra.TensorProduct.cancelBaseChange R S S A C
  have hleft : (e.toAlgHom.comp Algebra.TensorProduct.includeLeft).restrictScalars R =
      Algebra.TensorProduct.includeLeft := by
    ext
    simp [e, Algebra.TensorProduct.one_def]
  have hright : toConv (e.toAlgHom.comp Algebra.TensorProduct.includeRight) =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := S)
        (toConv (Algebra.TensorProduct.includeRight : C →ₐ[R] A ⊗[R] C)) := by
    ext
    simp [e]
  -- Both sides say that `g` commutes with the universal point.
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [centralizerHopfIdeal_le_ker_iff_commute_of_injective _ _ e.toAlgHom e.injective,
    centralizerHopfIdeal_le_ker_iff_commute_of_injective π g (.id R _) Function.injective_id]
  simp only [AlgHom.id_comp]
  -- Base change of points is natural in the value algebra and in the group.
  rw [hright, ← BialgHom.baseChangePointsMulEquiv_mapDomain,
    AlgHom.mapValue_baseChangePointsMulEquiv, hleft]
  exact commute_map_iff (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)).injective

/-- **Formation of the centralizer commutes with base change.** The base change to `S` of the
centralizer of `L → G` is the centralizer of `L_S → G_S`. -/
@[simp]
theorem baseChangeHopfIdeal_centralizerHopfIdeal (π : H →ₐc[R] C) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := .of R H) (K := S)
        (centralizerHopfIdeal (H := H) π) =
      centralizerHopfIdeal (Bialgebra.TensorProduct.map (.id S S) π) := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq ?_
  rintro ⟨A, _, _⟩
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  ext g
  obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)).surjective g
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
    (H := .of R H) (K := S) (centralizerHopfIdeal π) g).symm.trans
      (baseChangePointsMulEquiv_mem_centralizerPointsSubgroup_iff π g).symm

variable (S) in
/-- **Base change of the centralizer of a homomorphism from a diagonalizable monoid scheme.** Let
`X` be a commutative monoid and let `π` be the coordinate map of a homomorphism `D(X) → G` over `R`,
where `D(X) = Spec R[X]`. The centralizer in `G_S` of its base change `D(X)_S → G_S`, given by a map
to `S[X]`, is the base change of the centralizer of `D(X) → G`. If `X` is a group, `D(X)` is a
diagonalizable group. -/
@[simp]
theorem centralizerHopfIdeal_monoidAlgebraBaseChange {X : Type*} [CommMonoid X]
    (π : H →ₐc[R] MonoidAlgebra R X) :
    centralizerHopfIdeal (H := S ⊗[R] H) (π.monoidAlgebraBaseChange S) =
      CommHopfAlgCat.baseChangeHopfIdeal (H := .of R H) (K := S) (centralizerHopfIdeal π) := by
  rw [monoidAlgebraBaseChange_def, baseChangeHopfIdeal_centralizerHopfIdeal]
  exact centralizerHopfIdeal_comp_eq_of_isPure _ _ <| LinearMap.isPure_of_comp_eq_id
    (g := (MonoidAlgebra.scalarTensorBialgEquiv R S (G := X)).symm.toLinearMap)
    (LinearMap.ext fun x ↦ (MonoidAlgebra.scalarTensorBialgEquiv R S).symm_apply_apply x)

end BialgHom

namespace TauCeti.HopfIdeal

open BialgHom

universe u v w

/-- **The centralizer of a closed subgroup commutes with base change.** Let `L` be the closed
subgroup of `G` cut out by `I`. The base change to `S` of the centralizer of `L` is the centralizer
of the closed subgroup `L_S` of `G_S`, which is cut out by the base change of `I`.

This is not a `simp` lemma: `BialgHom.baseChangeHopfIdeal_centralizerHopfIdeal` already rewrites the
left-hand side, to the centralizer of the base change of the quotient map. -/
theorem baseChangeHopfIdeal_centralizerHopfIdeal_mkBialgHom {R : Type u} {S : Type w} [CommRing R]
    [CommRing S] [Algebra R S] {H : CommHopfAlgCat.{v} R} (I : HopfIdeal R H)
    [Module.Projective R (H ⧸ I.toIdeal)]
    [Module.Projective S (S ⊗[R] H ⧸ (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I).toIdeal)] :
    CommHopfAlgCat.baseChangeHopfIdeal (K := S) (H := H)
        (centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom I.toIdeal)) =
      centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I).toIdeal) := by
  have hker := CommHopfAlgCat.baseChangeHopfIdeal_kerOfSurjective (K := S) (H := H)
    (Bialgebra.Quotient.mkBialgHom I.toIdeal) (Bialgebra.Quotient.mkBialgHom_surjective _)
  rw [kerOfSurjective_mkBialgHom] at hker
  rw [baseChangeHopfIdeal_centralizerHopfIdeal,
    centralizerHopfIdeal_mkBialgHom_of_kerOfSurjective_eq hker.symm]

end TauCeti.HopfIdeal

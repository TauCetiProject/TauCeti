/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.LinearAlgebra.TensorAlgebra.MixedTensor
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Representation.MixedTensorStabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.MixedTensor

/-!
# Reductive groups as pointwise stabilizers of finitely many mixed tensors

Let `G` be an affine group over a field `k` of characteristic zero, with coordinate Hopf algebra
`H`, and let `V` be a faithful finite-dimensional representation. If `G` is linearly reductive,
then there are finitely many mixed tensors `t₁, …, tₙ` of `V`, elements of
`TensorAlgebra k (V × Vᵛ)`, such that over every commutative `k`-algebra `A`, nonreduced ones
included, an `A`-linear automorphism `g` of `A ⊗[k] V` fixes each scalar-extended tensor
`TauCeti.mixedTensorBaseChange A tᵢ` exactly when `g` is the action of a point of `G(A)`. So `G` is
the scheme-theoretic pointwise stabilizer of the `tᵢ` in `GL(V)`. This is Deligne's theorem.

In characteristic zero a finite-type affine group is linearly reductive exactly when its geometric
identity component is reductive
(`TauCeti.linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent`), so the theorem
covers reductive groups that need not be connected; the connected case is stated separately for
`TauCeti.reductiveCommHopfAlgProperty`.

## Implementation notes

The group `G` is the closed subgroup of `GLₙ` cut out by the kernel of the coordinate morphism
`O(GLₙ) → H` of `V` in a basis, which is surjective because `V` is faithful. Since `GLₙ` and `G` are
linearly reductive, this subgroup is the common stabilizer of finitely many mixed tensors of `V`,
with `V` regarded as the standard representation of `GLₙ`
(`TauCeti.HopfIdeal.exists_mixedTensor_mem_quotientPointsSubgroup_iff`). Every automorphism of
`A ⊗[k] V` is the action of a point of `GLₙ` through the basis
(`TauCeti.Comodule.pointsMulEquivOfBasis_mapDomain_coordinateBialgHom`), and a point fixes a mixed
tensor in the comodule exactly when its automorphism fixes the scalar-extended tensor
(`TauCeti.Comodule.mixedTensorAction_pointsAction_mixedTensorBaseChange_eq_iff`).

## Main results

* `TauCeti.Comodule.IsFaithful.exists_mixedTensor_forall_mixedTensorAction_eq_iff`: a linearly
  reductive group in characteristic zero is the pointwise stabilizer of finitely many mixed tensors
  of a faithful representation, over every commutative coefficient algebra.
* `TauCeti.reductiveCommHopfAlgProperty.exists_mixedTensor_forall_mixedTensorAction_eq_iff`: the
  same statement for a connected reductive group.

## References

* P. Deligne, *Hodge cycles on abelian varieties* (notes by J. S. Milne), §3, Proposition 3.1(a–c),
  pp. 22–23, <https://jmilne.org/math/Documents/Deligne82.pdf>.
-/

public section

open scoped TensorProduct

universe u w

namespace TauCeti

variable {k : Type u} [Field k] [CharZero k]

namespace Comodule

/-- **Deligne's theorem: linearly reductive groups are tensor stabilizers.** Let `V` be a faithful
finite-dimensional representation of a linearly reductive affine group `G` over a field of
characteristic zero. There are finitely many mixed tensors of `V` such that, over every commutative
coefficient algebra `A`, an automorphism of `A ⊗[k] V` fixes each of their scalar extensions exactly
when it is the action of a point of `G(A)`. -/
theorem IsFaithful.exists_mixedTensor_forall_mixedTensorAction_eq_iff
    {H : _root_.CommHopfAlgCat.{u} k} {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : IsFaithful (k := k) (H := H) (V := V))
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    ∃ (n : ℕ) (t : Fin n → TensorAlgebra k (V × Module.Dual k V)),
      ∀ (A : Type w) [CommRing A] [Algebra k A] (g : (A ⊗[k] V) ≃ₗ[A] (A ⊗[k] V)),
        (∀ i, g.mixedTensorAction (mixedTensorBaseChange A (t i)) =
            mixedTensorBaseChange A (t i)) ↔
          ∃ x : WithConv (H →ₐ[k] A), pointsAction V x = g := by
  let : Module.Finite k V := hV.finite
  let b := Module.finBasis k V
  let GLn := GeneralLinear.coordinateHopfAlgebra k (Module.finrank k V)
  -- The represented group is the closed subgroup of `GLₙ` cut out by the kernel of `φ`.
  let φ := coordinateBialgHom (H := H) b
  have hφ : Function.Surjective φ := (coordinateBialgHom_surjective_iff_isFaithful b).mpr hV
  have hred : Coalgebra.IsLinearlyReductive.{u, u, u} k
      (GLn ⧸ (HopfIdeal.kerOfSurjective φ hφ).toIdeal) :=
    (Coalgebra.isLinearlyReductive_iff_of_coalgEquiv k
      (HopfIdeal.kerLiftBialgEquiv φ hφ).toCoalgEquiv).mpr hH
  -- `V` as the standard representation of `GLₙ`, through the basis `b`.
  let : Comodule k GLn V := b.comoduleOfCoordinateBialgHom (BialgHom.id k GLn)
  have hb : coordinateBialgHom (H := GLn) b = BialgHom.id k GLn :=
    b.coordinateBialgHom_comoduleOfCoordinateBialgHom _
  have hVG : IsFaithful (k := k) (H := GLn) (V := V) :=
    (coordinateBialgHom_surjective_iff_isFaithful b).mp (hb ▸ Function.surjective_id)
  have hpoints {A : Type w} [CommRing A] [Algebra k A] (γ : WithConv (GLn →ₐ[k] A)) :
      pointsAction V γ = GeneralLinear.pointsMulEquivOfBasis b A γ := by
    rw [← pointsMulEquivOfBasis_mapDomain_coordinateBialgHom b, hb, BialgHom.mapDomain_id,
      MonoidHom.id_apply]
  obtain ⟨n, t, ht⟩ := HopfIdeal.exists_mixedTensor_mem_quotientPointsSubgroup_iff hVG
    (GeneralLinear.isLinearlyReductive_coordinateHopfAlgebra k _) _ hred
  refine ⟨n, t, fun A _ _ g ↦ ?_⟩
  -- `g` is the action of a point `γ` of `GLₙ`.
  obtain ⟨γ, rfl⟩ : ∃ γ : WithConv (GLn →ₐ[k] A), pointsAction V γ = g :=
    ⟨(GeneralLinear.pointsMulEquivOfBasis b A).symm g, by rw [hpoints, MulEquiv.apply_symm_apply]⟩
  -- Fixing the tensors means lying in the represented group, i.e. factoring through `φ`.
  simp only [mixedTensorAction_pointsAction_mixedTensorBaseChange_eq_iff]
  rw [← ht A γ, HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range, MonoidHom.mem_range]
  refine exists_congr fun x ↦ ?_
  rw [hpoints, ← pointsMulEquivOfBasis_mapDomain_coordinateBialgHom b x,
    (GeneralLinear.pointsMulEquivOfBasis b A).injective.eq_iff]

end Comodule

/-- **Deligne's theorem for connected reductive groups.** Let `V` be a faithful
finite-dimensional representation of a connected reductive group `G` over a field of characteristic
zero. There are finitely many mixed tensors of `V` such that, over every commutative coefficient
algebra `A`, an automorphism of `A ⊗[k] V` fixes each of their scalar extensions exactly when it is
the action of a point of `G(A)`. -/
theorem reductiveCommHopfAlgProperty.exists_mixedTensor_forall_mixedTensorAction_eq_iff
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : reductiveCommHopfAlgProperty k H)
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) :
    ∃ (n : ℕ) (t : Fin n → TensorAlgebra k (V × Module.Dual k V)),
      ∀ (A : Type w) [CommRing A] [Algebra k A] (g : (A ⊗[k] V) ≃ₗ[A] (A ⊗[k] V)),
        (∀ i, g.mixedTensorAction (mixedTensorBaseChange A (t i)) =
            mixedTensorBaseChange A (t i)) ↔
          ∃ x : WithConv (H →ₐ[k] A), Comodule.pointsAction V x = g :=
  hV.exists_mixedTensor_forall_mixedTensorAction_eq_iff
    ((linearlyReductiveCommHopfAlgProperty_iff k H.obj).mp hH.linearlyReductive)

end TauCeti

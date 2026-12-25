/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Center
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints

/-!
# The centre of the unipotent radical

Let `G` be a finite-type affine group over a field `k`, with unipotent radical `U = R_u(G)`.

## The centre

The centre `Z(U)` of `U`, viewed as a closed subgroup of `G`, is cut out by
`(unipotentRadicalDefiningIdeal G).center`. It is normal in `G`
(`TauCeti.HopfIdeal.IsNormal.center`) and nontrivial as soon as `U` is
(`center_unipotentRadicalDefiningIdeal_eq_augmentation_iff`), over every field. In characteristic
zero it is a connected normal smooth unipotent subgroup of `G`
(`isUnipotentRadicalCandidate_center_unipotentRadicalDefiningIdeal`) and a vector group
(`TauCeti.HopfAlgebra.symmetricAlgebraPrimitiveBialgEquiv` applied to
`TauCeti.HopfIdeal.unipotent_center`). No algebraic closedness is needed,
so `Z(U)` starts inductions along the unipotent radical over an arbitrary field of characteristic
zero.

## The reduced connected centre

Over an algebraically closed field `k`, let `N = Z(U)°_red` be the reduced connected centre of
`U`, viewed as a closed subgroup of `G` and cut out by
`(unipotentRadicalDefiningIdeal G).reducedConnectedCenter`. This file shows that `N` has the
properties used to start the induction in the structure theory of connected solvable groups:

* `N` is nontrivial as soon as `U` is
  (`reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff`, a special case of
  `TauCeti.HopfIdeal.reducedConnectedCenter_eq_augmentation_iff_of_geometricallyUnipotent` from
  `TauCeti.Algebra.AlgebraicGroup.Unipotent.Center`);
* `N` is smooth and unipotent (`TauCeti.HopfIdeal.smoothUnipotent_reducedConnectedCenter`) and
  commutative (`TauCeti.HopfIdeal.isCocomm_reducedConnectedCenter`), and it is central in `U` by
  construction (`TauCeti.FiniteTypeCommHopfAlgCat.isCentral_reducedConnectedCenterDefiningIdeal`);
* when `G` is reduced, for instance in characteristic zero, `N` is normal in `G`, being
  characteristic in the normal subgroup `U`
  (`isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal`);
* in characteristic zero, `N` is a vector group, the spectrum of the symmetric algebra on the
  primitive elements of its coordinate ring
  (`TauCeti.HopfIdeal.liftBialgHom_primitive_bijective_reducedConnectedCenter`), and `G` acts on
  it linearly by conjugation
  (`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenterConjLinearAut`).

The primitive elements of the coordinate ring of `N` are its additive characters, the
homomorphisms `N → 𝔾ₐ`, and a point `n` of `N` is read as the linear form `p ↦ n(p)` on them.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.center_unipotentRadicalDefiningIdeal_eq_augmentation_iff`:
  the centre of the unipotent radical is trivial exactly when the unipotent radical is.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    isUnipotentRadicalCandidate_center_unipotentRadicalDefiningIdeal`: in characteristic zero, it
  is a connected normal smooth unipotent subgroup.
* `reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff`:
  the reduced connected centre of the unipotent radical is trivial exactly when the unipotent
  radical is.
* `TauCeti.FiniteTypeCommHopfAlgCat.isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal`:
  for reduced `G`, it is normal in `G`.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal`: for reduced
  `G`, it is a connected normal smooth unipotent subgroup.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenterVectorGroupEquiv`: in characteristic
  zero, the identification of the centre with the vector group on its primitive elements.
* `TauCeti.FiniteTypeCommHopfAlgCat.finite_skewPrimitive_unipotentRadicalCenter`:
  in characteristic zero, the space of these primitive elements is finite-dimensional.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenterConjLinearAut`: in characteristic
  zero, the action of `G` on the reduced connected centre of its unipotent radical by
  conjugation, as linear automorphisms.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.21 for the nilpotence of unipotent
  groups, §14.c for commutative unipotent groups in characteristic zero, and the proof of
  Theorem 16.33, which starts from the centre of the unipotent radical.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §10.6.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u x

noncomputable section

variable {k : Type u} [Field k]

namespace FiniteTypeCommHopfAlgCat

variable (G : FiniteTypeCommHopfAlgCat.{u, u} k)

section Center

/-- **The centre of a nontrivial unipotent radical is nontrivial.** Over any field, the centre
of the unipotent radical `R_u(G)` of a finite-type affine group `G`, as a closed subgroup of `G`,
is trivial exactly when `R_u(G)` is trivial. -/
theorem center_unipotentRadicalDefiningIdeal_eq_augmentation_iff :
    (unipotentRadicalDefiningIdeal G).center = HopfIdeal.augmentation k G ↔
      unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G :=
  HopfIdeal.center_eq_augmentation_iff_of_smoothUnipotent
    (geometricallyConnected_unipotentRadical G) (smoothUnipotent_unipotentRadical G)

/-- In characteristic zero, the centre of the unipotent radical of an affine group `G` of finite
type is a connected normal smooth unipotent subgroup of `G`. -/
theorem isUnipotentRadicalCandidate_center_unipotentRadicalDefiningIdeal [CharZero k] :
    HopfIdeal.IsUnipotentRadicalCandidate G (unipotentRadicalDefiningIdeal G).center :=
  have h := HopfIdeal.smoothUnipotent_center (geometricallyUnipotent_unipotentRadical G)
  .mk (isNormal_unipotentRadicalDefiningIdeal G).center h.geometricallyConnected h

end Center

section ReducedConnectedCenter

variable [IsAlgClosed k]

/-- **The centre of a nontrivial unipotent radical is nontrivial.** Over an algebraically closed
field, the reduced connected centre of the unipotent radical `R_u(G)` of a finite-type affine
group `G`, as a closed subgroup of `G`, is trivial exactly when `R_u(G)` is trivial. -/
theorem reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff :
    (unipotentRadicalDefiningIdeal G).reducedConnectedCenter = HopfIdeal.augmentation k G ↔
      unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G :=
  let _ : Algebra.Smooth k (unipotentRadical G) :=
    ((smoothUnipotentCommHopfAlgProperty_iff k _).mp (smoothUnipotent_unipotentRadical G)).1
  let _ : IsReduced (unipotentRadical G) := isReduced_of_smooth k _
  HopfIdeal.reducedConnectedCenter_eq_augmentation_iff_of_geometricallyUnipotent
    (geometricallyConnected_unipotentRadical G) (geometricallyUnipotent_unipotentRadical G)

/-- The reduced connected centre of the unipotent radical is normal in a reduced `G`, for
instance in characteristic zero (`TauCeti.HopfAlgebra.isReduced_of_charZero`), being
characteristic in the normal subgroup `R_u(G)`. -/
theorem isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal [IsReduced G] :
    (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.IsNormal :=
  (isNormal_unipotentRadicalDefiningIdeal G).reducedConnectedCenter

/-- The reduced connected centre of the unipotent radical of a reduced affine group `G` is a
connected normal smooth unipotent subgroup of `G`. -/
theorem isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal
    [IsReduced G] :
    HopfIdeal.IsUnipotentRadicalCandidate G
      (unipotentRadicalDefiningIdeal G).reducedConnectedCenter :=
  .mk (isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal G)
    (HopfIdeal.geometricallyConnected_reducedConnectedCenter _)
    (HopfIdeal.smoothUnipotent_reducedConnectedCenter (geometricallyUnipotent_unipotentRadical G))

variable [CharZero k]

/-- **The centre of the unipotent radical is a vector group.** In characteristic zero, the
identification of the coordinate Hopf algebra of the reduced connected centre of the unipotent
radical with the symmetric algebra on its primitive elements, which sends each primitive element
to itself (`unipotentRadicalCenterVectorGroupEquiv_ι`). -/
noncomputable def unipotentRadicalCenterVectorGroupEquiv :
    SymmetricAlgebra k (Coalgebra.skewPrimitive k
        (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1) ≃ₐc[k]
      G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal :=
  BialgEquiv.ofBijective _ (HopfIdeal.liftBialgHom_primitive_bijective_reducedConnectedCenter
    (geometricallyUnipotent_unipotentRadical G))

/-- The identification of the centre of the unipotent radical with a vector group sends each
generator of the symmetric algebra to the primitive element it is. -/
@[simp]
theorem unipotentRadicalCenterVectorGroupEquiv_ι
    (p : Coalgebra.skewPrimitive k
      (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1) :
    unipotentRadicalCenterVectorGroupEquiv G (SymmetricAlgebra.ι k _ p) = p := by
  rw [unipotentRadicalCenterVectorGroupEquiv, BialgEquiv.coe_ofBijective]
  exact SymmetricAlgebra.liftBialgHom_ι _ (fun p ↦ p.property) p

/-- In characteristic zero, the space of primitive elements of the coordinate Hopf algebra of the
reduced connected centre of the unipotent radical is finite-dimensional: the centre is the vector
group on this space, and it is of finite type. -/
instance finite_skewPrimitive_unipotentRadicalCenter :
    Module.Finite k (Coalgebra.skewPrimitive k
      (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1) :=
  HopfAlgebra.finite_skewPrimitive_of_unipotent
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      (HopfIdeal.smoothUnipotent_reducedConnectedCenter
        (geometricallyUnipotent_unipotentRadical G))).2

/-- **A group acts linearly on the centre of its unipotent radical.** Over an algebraically
closed field of characteristic zero, let `N` be the reduced connected centre of the unipotent
radical of a finite-type affine group `G`, a vector group whose points are the linear
forms on the space `P` of primitive elements of its coordinate Hopf algebra. Each point
`g ∈ G(A)` acts on these linear forms by the `A`-linear automorphism induced by conjugation
`n ↦ g * n * g⁻¹` on `N` (`unipotentRadicalCenterConjLinearAut_apply`), naturally in `A`
(`unipotentRadicalCenterConjLinearAut_mapValue`). -/
noncomputable def unipotentRadicalCenterConjLinearAut (A : Type x) [CommRing A] [Algebra k A] :
    WithConv (G →ₐ[k] A) →*
      ((Coalgebra.skewPrimitive k
          (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1 →ₗ[k] A)
        ≃ₗ[A] (Coalgebra.skewPrimitive k
          (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1 →ₗ[k] A)) :=
  let _ := HopfAlgebra.isReduced_of_charZero k G
  (isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal G).conjLinearAut
    (unipotentRadicalCenterVectorGroupEquiv G) A

/-- The linear automorphism through which a point `g` of `G` acts sends the linear form
`p ↦ n(p)` of a point `n` of the centre `N` of the unipotent radical to the linear form of the
conjugate `g * n * g⁻¹`, computed by `TauCeti.HopfIdeal.IsNormal.conjPoints` for any proof `hN`
that `N` is normal in `G`. -/
theorem unipotentRadicalCenterConjLinearAut_apply
    (hN : (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.IsNormal) (A : Type x)
    [CommRing A] [Algebra k A] (g : WithConv (G →ₐ[k] A))
    (n : WithConv ((G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) →ₐ[k]
      A)) :
    unipotentRadicalCenterConjLinearAut G A g
        (n.ofConv.toLinearMap ∘ₗ (Coalgebra.skewPrimitive k
          (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1).subtype) =
      (hN.conjPoints A g n).ofConv.toLinearMap ∘ₗ (Coalgebra.skewPrimitive k
        (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1).subtype := by
  -- A point of `N`, read in the vector group, is its restriction to the primitive elements.
  have hlin (m : WithConv ((G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal)
      →ₐ[k] A)) :
      (BialgHom.mapDomain (unipotentRadicalCenterVectorGroupEquiv G).toBialgHom
          m).ofConv.toLinearMap ∘ₗ SymmetricAlgebra.ι k _ =
        m.ofConv.toLinearMap ∘ₗ (Coalgebra.skewPrimitive k
        (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1).subtype := by
    ext p
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, BialgHom.mapDomain_apply_apply]
    exact congrArg m.ofConv (unipotentRadicalCenterVectorGroupEquiv_ι G p)
  rw [← hlin, ← hlin]
  exact hN.conjLinearAut_apply (unipotentRadicalCenterVectorGroupEquiv G) A g n

/-- The linear automorphisms through which `G` acts on the centre of its unipotent radical are
natural in the value algebra. -/
theorem unipotentRadicalCenterConjLinearAut_mapValue (A B : Type x) [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (g : WithConv (G →ₐ[k] A))
    (f : Coalgebra.skewPrimitive k
      (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1 →ₗ[k] A) :
    φ.toLinearMap ∘ₗ unipotentRadicalCenterConjLinearAut G A g f =
      unipotentRadicalCenterConjLinearAut G B (AlgHom.mapValue φ g) (φ.toLinearMap ∘ₗ f) :=
  HopfIdeal.IsNormal.conjLinearAut_mapValue _ _ A B φ g f

end ReducedConnectedCenter

end FiniteTypeCommHopfAlgCat

end

end TauCeti

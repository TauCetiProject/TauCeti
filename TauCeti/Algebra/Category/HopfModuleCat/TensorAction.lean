/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Hom.RingAut
public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Basic
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The tensor action of a group of bialgebra automorphisms on modules

Let `k` be a field, let `H` be a `k`-bialgebra and let a group `G` act on `H` by bialgebra
automorphisms, through a homomorphism `φ : G →* (H →ₐc[k] H)`. The twist `T_g M` of an `H`-module
`M` is the vector space `M` on which `h : H` acts as `φ g⁻¹ h`. This file proves that the twists are
an action of `G` on the category of all `H`-modules by monoidal functors, for the tensor product
over `k`.

The action itself is the twisting action of `G` on `ModuleCat H`
(`MonoidHom.restrictScalarsMonoidalLeftAction`). The tensor comparison
`T_g (M ⊗ N) ≅ T_g M ⊗ T_g N` and the unit comparison `T_g 𝟙 ≅ 𝟙` are the identity on the underlying
vector spaces. They are `H`-linear because `φ g⁻¹` preserves the coproduct and the counit.

## Main definitions

* `MonoidHom.hopfModuleCatMonoidalLeftAction φ`: the action of `Discrete G` on `H`-modules.
* `MonoidHom.hopfModuleCatTensorAction φ`: the action is by monoidal functors, and its associator is
  monoidal.

## Main results

* `MonoidHom.actionTensorObjIso_hom_twistElem_tmul` and
  `MonoidHom.actionTensorUnitIso_hom_twistElem`: both comparisons and their inverses act as
  the identity on the underlying vector spaces.

Use `φ.bialgHomToRingAut.twistElem c` to view elements in a twist. The evaluation lemmas for
morphisms, associators and unitors are those of `MonoidHom.restrictScalarsMonoidalLeftAction`.
For a linear identification use `MonoidHom.twistLinearEquiv` with the algebra map preserved by
`AlgHomClass.commutes`.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS, 2015, §2.7 and
  Exercise 5.5.10.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open TauCeti TauCeti.BialgebraModule TauCeti.HopfModuleCat

namespace MonoidHom

universe u v

variable {G : Type*} [Group G]

section Action

variable {k : Type u} [CommSemiring k] {H : Type v} [Ring H] [Bialgebra k H] (φ : G →* (H →ₐc[k] H))

/-- **The twisting action on modules over a bialgebra.** An element `g` acts by restricting scalars
along `φ g⁻¹`. This is the twisting action on the category of modules over the ring `H`. -/
-- The body is exposed, so that the results on the twisting action on `ModuleCat H` apply.
@[instance_reducible, expose]
def hopfModuleCatMonoidalLeftAction : MonoidalLeftAction (Discrete G) (HopfModuleCat k H) :=
  φ.bialgHomToRingAut.restrictScalarsMonoidalLeftAction.{u}

/-- Twisting is additive because it restricts scalars along a ring map. -/
instance additive_actionLeft_hopfModuleCatMonoidalLeftAction (c : Discrete G) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    (actionLeft (HopfModuleCat k H) c).Additive :=
  inferInstanceAs (restrictScalars (φ c.as⁻¹ : H →ₐ[k] H)).Additive

/-- Twisting is linear because each bialgebra automorphism fixes the scalars. -/
instance linear_actionLeft_hopfModuleCatMonoidalLeftAction (c : Discrete G) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    (actionLeft (HopfModuleCat k H) c).Linear k :=
  (inferInstance : (restrictScalars (φ c.as⁻¹ : H →ₐ[k] H)).Linear k)

end Action

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] (φ : G →* (H →ₐc[k] H))

/-- The twisting functors are monoidal, because `φ g⁻¹` is a map of bialgebras. -/
@[instance_reducible]
private def monoidalActionLeft (c : Discrete G) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    (actionLeft (HopfModuleCat k H) c).Monoidal :=
  inferInstanceAs (restrictScalars (φ c.as⁻¹ : H →ₐ[k] H)).Monoidal

/- The twist by `c` is restriction along `φ c.as⁻¹` by definition. The carrier cast in
`restrictScalarsEquiv_apply` is the identity by definition, just like `twistElem`. -/
private theorem restrictScalarsEquiv_twistElem (c : Discrete G) (M : HopfModuleCat k H) (m : M) :
    restrictScalarsEquiv (φ c.as⁻¹ : H →ₐ[k] H) M (φ.bialgHomToRingAut.twistElem c m) = m :=
  restrictScalarsEquiv_apply (φ c.as⁻¹ : H →ₐ[k] H) M (φ.bialgHomToRingAut.twistElem c m)

private theorem restrictScalarsEquiv_symm_eq_twistElem (c : Discrete G) (M : HopfModuleCat k H)
    (m : M) :
    (restrictScalarsEquiv (φ c.as⁻¹ : H →ₐ[k] H) M).symm m = φ.bialgHomToRingAut.twistElem c m :=
  (restrictScalarsEquiv (φ c.as⁻¹ : H →ₐ[k] H) M).symm_apply_eq.mpr
    (φ.restrictScalarsEquiv_twistElem c M m).symm

-- The action functor and its monoidal structure reduce to those of restriction of scalars.
private theorem μ_twistElem_tmul (c : Discrete G) (M N : HopfModuleCat k H) (m : M) (n : N) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft c
    (Functor.LaxMonoidal.μ (actionLeft (HopfModuleCat k H) c) M N).hom
        (tmul k H (φ.bialgHomToRingAut.twistElem c m) (φ.bialgHomToRingAut.twistElem c n)) =
      φ.bialgHomToRingAut.twistElem c (tmul k H m n) := by
  apply (restrictScalarsEquiv (φ c.as⁻¹ : H →ₐ[k] H) (M ⊗ N)).injective
  refine (restrictScalarsEquiv_μ_tmul (φ c.as⁻¹) M N
    (φ.bialgHomToRingAut.twistElem c m) (φ.bialgHomToRingAut.twistElem c n)).trans ?_
  exact (congrArg₂ (tmul k H) (φ.restrictScalarsEquiv_twistElem c M m)
    (φ.restrictScalarsEquiv_twistElem c N n)).trans
      (φ.restrictScalarsEquiv_twistElem c (M ⊗ N) (tmul k H m n)).symm

private theorem ε_eq_twistElem (c : Discrete G) (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft c
    (Functor.LaxMonoidal.ε (actionLeft (HopfModuleCat k H) c)).hom y =
      φ.bialgHomToRingAut.twistElem c y := by
  apply (restrictScalarsEquiv (φ c.as⁻¹ : H →ₐ[k] H) (𝟙_ (HopfModuleCat k H))).injective
  exact ((trivialEquiv k H).injective (trivialEquiv_restrictScalarsEquiv_ε (φ c.as⁻¹) y)).trans
    (φ.restrictScalarsEquiv_twistElem c (𝟙_ (HopfModuleCat k H)) y).symm

/- The associator is the identity on the common carriers. Twisting a morphism leaves its
underlying map unchanged.
We compare both composites there. The tensor map on the composite functor first applies
the comparison for `c` and then the twist of the comparison for `d`. -/
private theorem map_μ_twistElem_tmul (c d : Discrete G) (M N : HopfModuleCat k H)
    (m : M) (n : N) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft
    (c ⊴ₗ Functor.LaxMonoidal.μ (actionLeft (HopfModuleCat k H) d) M N).hom
        ((Functor.LaxMonoidal.μ (actionLeft (HopfModuleCat k H) c) (d ⊙ₗ M) (d ⊙ₗ N)).hom
          (((αₗ c d M).hom ⊗ₘ (αₗ c d N).hom).hom (tmul k H
            (φ.bialgHomToRingAut.twistElem (c ⊗ d) m)
            (φ.bialgHomToRingAut.twistElem (c ⊗ d) n)))) =
      φ.bialgHomToRingAut.twistElem c (φ.bialgHomToRingAut.twistElem d (tmul k H m n)) := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.monoidalActionLeft
  rw [tensorHom_tmul]
  refine (congrArg (c ⊴ₗ Functor.LaxMonoidal.μ (actionLeft (HopfModuleCat k H) d) M N).hom
    (φ.μ_twistElem_tmul c (d ⊙ₗ M) (d ⊙ₗ N)
      (φ.bialgHomToRingAut.twistElem d m) (φ.bialgHomToRingAut.twistElem d n))).trans ?_
  exact congrArg (φ.bialgHomToRingAut.twistElem c) (φ.μ_twistElem_tmul d M N m n)

/-- **A group of bialgebra automorphisms acts on modules by monoidal functors.** For
`φ : G →* (H →ₐc[k] H)` the twisting action of `G` on the `H`-modules is a tensor action, for the
tensor product over `k`. -/
@[instance_reducible]
def hopfModuleCatTensorAction :
    letI := φ.hopfModuleCatMonoidalLeftAction
    TensorAction (Discrete G) (HopfModuleCat k H) :=
  letI := φ.hopfModuleCatMonoidalLeftAction
  letI := φ.monoidalActionLeft
  .ofIsDiscrete fun c d =>
    NatTrans.IsMonoidal.of_tensor (actionLeftTensorIso (HopfModuleCat k H) c d).hom fun M N => by
      ext m n
      rw [Functor.LaxMonoidal.comp_μ, actionLeftTensorIso_hom_app, actionLeftTensorIso_hom_app,
        actionLeftTensorIso_hom_app]
      exact (congrArg (αₗ c d (M ⊗ N)).hom.hom
        (φ.μ_twistElem_tmul (c ⊗ d) M N m n)).trans
          ((φ.bialgHomToRingAut.actionAssocIso_hom_twistElem c d
            (X := (M ⊗ N : HopfModuleCat k H)) (tmul k H m n)).trans
            (φ.map_μ_twistElem_tmul c d M N m n).symm)

section Comparison

variable (c : Discrete G) (M N : HopfModuleCat k H)

/-- The inverse of the tensor comparison of the twisting action is the identity on pure tensors. -/
@[simp]
theorem actionTensorObjIso_inv_tmul_twistElem (m : M) (n : N) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    (TensorAction.actionTensorObjIso c M N).inv.hom
        (tmul k H (φ.bialgHomToRingAut.twistElem c m) (φ.bialgHomToRingAut.twistElem c n)) =
      φ.bialgHomToRingAut.twistElem c (tmul k H m n) := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorObjIso_inv]
  exact φ.μ_twistElem_tmul c M N m n

/-- The tensor comparison of the twisting action is the identity on pure tensors. -/
@[simp]
theorem actionTensorObjIso_hom_twistElem_tmul (m : M) (n : N) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    (TensorAction.actionTensorObjIso c M N).hom.hom
        (φ.bialgHomToRingAut.twistElem c (tmul k H m n)) =
      tmul k H (φ.bialgHomToRingAut.twistElem c m) (φ.bialgHomToRingAut.twistElem c n) := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorObjIso_hom]
  have h := δ_restrictScalarsEquiv_symm_tmul (φ c.as⁻¹) M N m n
  simp only [φ.restrictScalarsEquiv_symm_eq_twistElem c] at h
  exact h

/-- The inverse unit comparison views each element in the twist of the tensor unit. -/
@[simp]
theorem actionTensorUnitIso_inv_apply (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    (TensorAction.actionTensorUnitIso (HopfModuleCat k H) c).inv.hom y =
      φ.bialgHomToRingAut.twistElem c y := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorUnitIso_inv]
  exact φ.ε_eq_twistElem c y

/-- The unit comparison sends a twisted element of the tensor unit back to itself. -/
@[simp]
theorem actionTensorUnitIso_hom_twistElem (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    (TensorAction.actionTensorUnitIso (HopfModuleCat k H) c).hom.hom
        (φ.bialgHomToRingAut.twistElem c y) = y := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorUnitIso_hom]
  have h := (trivialEquiv k H).injective
    (trivialEquiv_restrictScalars_η (φ c.as⁻¹) (φ.bialgHomToRingAut.twistElem c y))
  exact h.trans (φ.restrictScalarsEquiv_twistElem c (𝟙_ (HopfModuleCat k H)) y)

end Comparison

end MonoidHom

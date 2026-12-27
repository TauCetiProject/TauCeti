/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Hom.RingAut
public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction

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
* `MonoidHom.hopfModuleCatTwistEquiv φ c M`: the `k`-linear identification of a twist of `M`
  with `M`.
* `MonoidHom.hopfModuleCatTensorAction φ`: the action is by monoidal functors, and its associator is
  monoidal.

## Main results

* `MonoidHom.hopfModuleCatTwistEquiv_smul`: the action of `H` on a twist.
* `MonoidHom.hom_hopfModuleCatTwistEquiv_symm_smul`: a morphism `u : T_g M ⟶ N` satisfies
  `u (h • m) = φ g h • u m`.
* `MonoidHom.hopfModuleCatTwistEquiv_actionTensorObjIso_inv_tmul` and
  `MonoidHom.trivialEquiv_hopfModuleCatTwistEquiv_actionTensorUnitIso_inv`: the comparisons are the
  identity on underlying vector spaces.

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

end Action

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] (φ : G →* (H →ₐc[k] H))

section Twist

variable (c d : Discrete G) (M : HopfModuleCat k H) {N : HopfModuleCat k H}

/-- The `k`-linear identification of the twist `c ⊙ₗ M` with `M`. -/
def hopfModuleCatTwistEquiv :
    letI := φ.hopfModuleCatMonoidalLeftAction
    (c ⊙ₗ M : HopfModuleCat k H) ≃ₗ[k] M :=
  restrictScalarsEquiv (φ c.as⁻¹ : H →ₐ[k] H) M

/-- `hopfModuleCatTwistEquiv` is the identity on the common carrier. -/
-- No simp attribute here or on the inverse. Rewriting to the common carrier would
-- hide the equivalence from the lemmas for scalar multiplication and morphisms.
theorem hopfModuleCatTwistEquiv_apply :
    letI := φ.hopfModuleCatMonoidalLeftAction
    ∀ x : (c ⊙ₗ M : HopfModuleCat k H), φ.hopfModuleCatTwistEquiv c M x = (x : M) :=
  fun x => restrictScalarsEquiv_apply (φ c.as⁻¹ : H →ₐ[k] H) M x

/-- The inverse of the twist equivalence views an element of `M` in its twist. -/
theorem hopfModuleCatTwistEquiv_symm_apply (x : M) :
    (φ.hopfModuleCatTwistEquiv c M).symm x = φ.bialgHomToRingAut.twistElem c x :=
  restrictScalarsEquiv_symm_apply (φ c.as⁻¹ : H →ₐ[k] H) M x

/-- An element `h` of `H` acts on the twist by `c` as `φ c⁻¹ h`. -/
@[simp]
theorem hopfModuleCatTwistEquiv_smul :
    letI := φ.hopfModuleCatMonoidalLeftAction
    ∀ (h : H) (x : (c ⊙ₗ M : HopfModuleCat k H)),
      φ.hopfModuleCatTwistEquiv c M (h • x) = φ c.as⁻¹ h • φ.hopfModuleCatTwistEquiv c M x :=
  fun h x => restrictScalarsEquiv_smul (φ c.as⁻¹ : H →ₐ[k] H) M h x

variable {M} in
/-- The twist of a morphism is the same map of the underlying vector spaces. -/
@[simp]
theorem hopfModuleCatTwistEquiv_actionHomRight (f : M ⟶ N) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    ∀ x : (c ⊙ₗ M : HopfModuleCat k H),
      φ.hopfModuleCatTwistEquiv c N ((c ⊴ₗ f).hom x) = f.hom (φ.hopfModuleCatTwistEquiv c M x) :=
  fun x => restrictScalarsEquiv_map (φ c.as⁻¹ : H →ₐ[k] H) f x

/-- The associator of the twisting action is the identity on the underlying vector spaces. -/
@[simp]
theorem hopfModuleCatTwistEquiv_actionAssocIso_hom :
    letI := φ.hopfModuleCatMonoidalLeftAction
    ∀ x : ((c ⊗ d) ⊙ₗ M : HopfModuleCat k H),
      φ.hopfModuleCatTwistEquiv d M (φ.hopfModuleCatTwistEquiv c _ ((αₗ c d M).hom.hom x)) =
        φ.hopfModuleCatTwistEquiv (c ⊗ d) M x :=
  letI := φ.hopfModuleCatMonoidalLeftAction
  fun x => by
    refine (φ.hopfModuleCatTwistEquiv_apply d M _).trans ?_
    refine (φ.hopfModuleCatTwistEquiv_apply c (d ⊙ₗ M) _).trans ?_
    exact (φ.bialgHomToRingAut.restrictScalarsMonoidalLeftAction_actionAssocIso_hom_apply
      c d M x).trans (φ.hopfModuleCatTwistEquiv_apply (c ⊗ d) M x).symm

/-- The unitor of the twisting action is the identity on the underlying vector spaces. -/
@[simp]
theorem actionUnitIso_hom_eq_hopfModuleCatTwistEquiv :
    letI := φ.hopfModuleCatMonoidalLeftAction
    ∀ x : (𝟙_ (Discrete G) ⊙ₗ M : HopfModuleCat k H),
      (λₗ[Discrete G] M).hom.hom x = φ.hopfModuleCatTwistEquiv (𝟙_ (Discrete G)) M x :=
  fun x =>
    (φ.bialgHomToRingAut.restrictScalarsMonoidalLeftAction_actionUnitIso_hom_apply M x).trans
      (φ.hopfModuleCatTwistEquiv_apply (𝟙_ (Discrete G)) M x).symm

variable {M} in
/-- A morphism from the twist of `M` by `c` to `N` is semilinear for `φ c`, as a map from `M`. -/
theorem hom_hopfModuleCatTwistEquiv_symm_smul :
    letI := φ.hopfModuleCatMonoidalLeftAction
    ∀ (u : c ⊙ₗ M ⟶ N) (h : H) (m : M),
      u.hom ((φ.hopfModuleCatTwistEquiv c M).symm (h • m)) =
        φ c.as h • u.hom ((φ.hopfModuleCatTwistEquiv c M).symm m) := by
  intro u h m
  rw [hopfModuleCatTwistEquiv_symm_apply, hopfModuleCatTwistEquiv_symm_apply,
    hom_twistElem_smul, bialgHomToRingAut_apply]

end Twist

/-- The twisting functors are monoidal, because `φ g⁻¹` is a map of bialgebras. -/
@[instance_reducible]
private def monoidalActionLeft (c : Discrete G) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    (actionLeft (HopfModuleCat k H) c).Monoidal :=
  inferInstanceAs (restrictScalars (φ c.as⁻¹ : H →ₐ[k] H)).Monoidal

private theorem twistEquiv_μ_tmul (c : Discrete G) (M N : HopfModuleCat k H) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft c
    ∀ (m : (c ⊙ₗ M : HopfModuleCat k H)) (n : (c ⊙ₗ N : HopfModuleCat k H)),
      φ.hopfModuleCatTwistEquiv c (M ⊗ N)
          ((Functor.LaxMonoidal.μ (actionLeft (HopfModuleCat k H) c) M N).hom (tmul k H m n)) =
        tmul k H (φ.hopfModuleCatTwistEquiv c M m) (φ.hopfModuleCatTwistEquiv c N n) :=
  fun m n => restrictScalarsEquiv_μ_tmul (φ c.as⁻¹) M N m n

private theorem trivialEquiv_twistEquiv_ε (c : Discrete G) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft c
    ∀ y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H),
      trivialEquiv k H (φ.hopfModuleCatTwistEquiv c (𝟙_ (HopfModuleCat k H))
        ((Functor.LaxMonoidal.ε (actionLeft (HopfModuleCat k H) c)).hom y)) = trivialEquiv k H y :=
  fun y => trivialEquiv_restrictScalarsEquiv_ε (φ c.as⁻¹) y

/-! The two sides of the laws for the associator of the action, on elements. The proofs are terms,
because `(actionLeft C c).obj M` and `(actionLeft C c).map f` are `c ⊙ₗ M` and `c ⊴ₗ f` only after
unfolding `actionLeft`, so that `rw` does not find the lemmas on the action. -/

section Associator

variable (c d : Discrete G) (M N : HopfModuleCat k H)

private theorem trivialEquiv_twistEquiv_assoc_ε (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft (c ⊗ d)
    trivialEquiv k H (φ.hopfModuleCatTwistEquiv d (𝟙_ _) (φ.hopfModuleCatTwistEquiv c _
      ((αₗ c d (𝟙_ (HopfModuleCat k H))).hom.hom
        ((Functor.LaxMonoidal.ε (actionLeft (HopfModuleCat k H) (c ⊗ d))).hom y)))) =
      trivialEquiv k H y := by
  exact (congrArg _ (φ.hopfModuleCatTwistEquiv_actionAssocIso_hom c d _ _)).trans
    (φ.trivialEquiv_twistEquiv_ε (c ⊗ d) y)

private theorem trivialEquiv_twistEquiv_map_ε (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft
    trivialEquiv k H (φ.hopfModuleCatTwistEquiv d (𝟙_ _) (φ.hopfModuleCatTwistEquiv c _
      ((c ⊴ₗ Functor.LaxMonoidal.ε (actionLeft (HopfModuleCat k H) d)).hom
        ((Functor.LaxMonoidal.ε (actionLeft (HopfModuleCat k H) c)).hom y)))) =
      trivialEquiv k H y := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.monoidalActionLeft
  refine (congrArg (fun z => trivialEquiv k H (φ.hopfModuleCatTwistEquiv d (𝟙_ _) z))
    (φ.hopfModuleCatTwistEquiv_actionHomRight c
      (Functor.LaxMonoidal.ε (actionLeft (HopfModuleCat k H) d)) _)).trans ?_
  exact (φ.trivialEquiv_twistEquiv_ε d _).trans (φ.trivialEquiv_twistEquiv_ε c y)

private theorem twistEquiv_assoc_μ_tmul :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft (c ⊗ d)
    ∀ (m : ((c ⊗ d) ⊙ₗ M : HopfModuleCat k H)) (n : ((c ⊗ d) ⊙ₗ N : HopfModuleCat k H)),
      φ.hopfModuleCatTwistEquiv d (M ⊗ N) (φ.hopfModuleCatTwistEquiv c _
        ((αₗ c d (M ⊗ N)).hom.hom ((Functor.LaxMonoidal.μ
          (actionLeft (HopfModuleCat k H) (c ⊗ d)) M N).hom (tmul k H m n)))) =
        tmul k H (φ.hopfModuleCatTwistEquiv (c ⊗ d) M m)
          (φ.hopfModuleCatTwistEquiv (c ⊗ d) N n) := by
  intro m n
  exact (φ.hopfModuleCatTwistEquiv_actionAssocIso_hom c d _ _).trans
    (φ.twistEquiv_μ_tmul (c ⊗ d) M N m n)

private theorem twistEquiv_map_μ_tmul :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.monoidalActionLeft
    ∀ (m : ((c ⊗ d) ⊙ₗ M : HopfModuleCat k H)) (n : ((c ⊗ d) ⊙ₗ N : HopfModuleCat k H)),
      φ.hopfModuleCatTwistEquiv d (M ⊗ N) (φ.hopfModuleCatTwistEquiv c _
        ((c ⊴ₗ Functor.LaxMonoidal.μ (actionLeft (HopfModuleCat k H) d) M N).hom
          ((Functor.LaxMonoidal.μ (actionLeft (HopfModuleCat k H) c) (d ⊙ₗ M) (d ⊙ₗ N)).hom
            (((αₗ c d M).hom ⊗ₘ (αₗ c d N).hom).hom (tmul k H m n))))) =
        tmul k H (φ.hopfModuleCatTwistEquiv (c ⊗ d) M m)
          (φ.hopfModuleCatTwistEquiv (c ⊗ d) N n) := by
  intro m n
  rw [tensorHom_tmul]
  refine (congrArg (φ.hopfModuleCatTwistEquiv d (M ⊗ N))
    ((φ.hopfModuleCatTwistEquiv_actionHomRight c _ _).trans
      (congrArg _ (φ.twistEquiv_μ_tmul c _ _ _ _)))).trans ?_
  exact (φ.twistEquiv_μ_tmul d M N _ _).trans <| congrArg₂ (tmul k H)
    (φ.hopfModuleCatTwistEquiv_actionAssocIso_hom c d M m)
    (φ.hopfModuleCatTwistEquiv_actionAssocIso_hom c d N n)

end Associator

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
    { unit := by
        ext y
        apply (φ.hopfModuleCatTwistEquiv c (d ⊙ₗ 𝟙_ (HopfModuleCat k H))).injective
        apply (φ.hopfModuleCatTwistEquiv d (𝟙_ (HopfModuleCat k H))).injective
        apply (trivialEquiv k H).injective
        rw [Functor.LaxMonoidal.comp_ε, actionLeftTensorIso_hom_app]
        exact (φ.trivialEquiv_twistEquiv_assoc_ε c d y).trans
          (φ.trivialEquiv_twistEquiv_map_ε c d y).symm
      tensor M N := by
        ext m n
        apply (φ.hopfModuleCatTwistEquiv c (d ⊙ₗ (M ⊗ N))).injective
        apply (φ.hopfModuleCatTwistEquiv d (M ⊗ N)).injective
        rw [Functor.LaxMonoidal.comp_μ, actionLeftTensorIso_hom_app, actionLeftTensorIso_hom_app,
          actionLeftTensorIso_hom_app]
        exact (φ.twistEquiv_assoc_μ_tmul c d M N m n).trans
          (φ.twistEquiv_map_μ_tmul c d M N m n).symm }

section Comparison

variable (c : Discrete G) (M N : HopfModuleCat k H)

/-- The inverse of the tensor comparison of the twisting action is the identity on pure tensors. -/
@[simp]
theorem hopfModuleCatTwistEquiv_actionTensorObjIso_inv_tmul :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    ∀ (m : (c ⊙ₗ M : HopfModuleCat k H)) (n : (c ⊙ₗ N : HopfModuleCat k H)),
      φ.hopfModuleCatTwistEquiv c (M ⊗ N)
          ((TensorAction.actionTensorObjIso c M N).inv.hom (tmul k H m n)) =
        tmul k H (φ.hopfModuleCatTwistEquiv c M m) (φ.hopfModuleCatTwistEquiv c N n) := by
  intro m n
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorObjIso_inv]
  exact φ.twistEquiv_μ_tmul c M N m n

/-- The tensor comparison of the twisting action is the identity on pure tensors. -/
@[simp]
theorem actionTensorObjIso_hom_hopfModuleCatTwistEquiv_symm_tmul (m : M) (n : N) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    (TensorAction.actionTensorObjIso c M N).hom.hom
        ((φ.hopfModuleCatTwistEquiv c (M ⊗ N)).symm (tmul k H m n)) =
      tmul k H ((φ.hopfModuleCatTwistEquiv c M).symm m)
        ((φ.hopfModuleCatTwistEquiv c N).symm n) := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorObjIso_hom]
  exact δ_restrictScalarsEquiv_symm_tmul (φ c.as⁻¹) M N m n

/-- The inverse of the unit comparison of the twisting action is the identity of `k`. -/
@[simp]
theorem trivialEquiv_hopfModuleCatTwistEquiv_actionTensorUnitIso_inv
    (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    trivialEquiv k H (φ.hopfModuleCatTwistEquiv c (𝟙_ (HopfModuleCat k H))
      ((TensorAction.actionTensorUnitIso (HopfModuleCat k H) c).inv.hom y)) =
      trivialEquiv k H y := by
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorUnitIso_inv]
  exact φ.trivialEquiv_twistEquiv_ε c y

/-- The unit comparison of the twisting action is the identity of `k`. -/
@[simp]
theorem trivialEquiv_actionTensorUnitIso_hom :
    letI := φ.hopfModuleCatMonoidalLeftAction
    letI := φ.hopfModuleCatTensorAction
    ∀ y : (c ⊙ₗ 𝟙_ (HopfModuleCat k H) : HopfModuleCat k H),
      trivialEquiv k H ((TensorAction.actionTensorUnitIso (HopfModuleCat k H) c).hom.hom y) =
        trivialEquiv k H (φ.hopfModuleCatTwistEquiv c (𝟙_ (HopfModuleCat k H)) y) := by
  intro y
  let _ := φ.hopfModuleCatMonoidalLeftAction
  let _ := φ.hopfModuleCatTensorAction
  rw [TensorAction.actionTensorUnitIso_hom]
  exact trivialEquiv_restrictScalars_η (φ c.as⁻¹) y

end Comparison

end MonoidHom

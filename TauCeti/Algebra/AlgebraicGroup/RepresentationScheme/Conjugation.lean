/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic

/-!
# The conjugation action on the representation scheme

Let `G` be an affine group scheme over `k` with coordinate Hopf algebra `A`, and let `Γ` be a group
with a finite generating family `s`. The group scheme `G` acts on the right on the representation
scheme `Hom(Γ, G)` by conjugation, `(ρ, g) ↦ g⁻¹ ρ g`. This file gives the action as a comodule
algebra structure of the representing algebra over `A`. The acted-on variable is the first tensor
factor of the coaction, as `TauCeti.ComoduleAlgebra` requires, and conjugating by the inverse point
makes the coaction coassociative.

## Main declarations

* `TauCeti.RepresentationScheme.conjugationCoactAlgHom`: the coordinate map of the action.
* `TauCeti.RepresentationScheme.homEquiv_productMap_comp_conjugationCoactAlgHom`: on points the
  action is `(ρ, g) ↦ g⁻¹ ρ g`.
* `TauCeti.RepresentationScheme.conjugationComoduleAlgebra`: the action as a comodule algebra.
* `TauCeti.RepresentationScheme.conjugationCoactAlgHom_universalHom`,
  `TauCeti.RepresentationScheme.conjugationCoactAlgHom_mk_singleAlgHom`: evaluation at an
  element of `Γ`, and on the generators, is equivariant.
* `TauCeti.RepresentationScheme.universalHom_mem_coinvariants`: a class function on `G`, evaluated
  at the image of an element of `Γ`, is an invariant function on the representation scheme.
-/

public section

open PiTensorProduct WithConv
open scoped TensorProduct

namespace TauCeti

namespace RepresentationScheme

variable {k A : Type*} [CommRing k] [CommRing A] [_root_.HopfAlgebra k A]
  {Γ S : Type*} [Group Γ] [Fintype S] [DecidableEq S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤) {R : Type*} [CommRing R] [Algebra k R]

variable (k A) in
/-- The coordinate map of the right action `(ρ, g) ↦ g⁻¹ ρ g` of an affine group scheme on the
representation scheme. -/
noncomputable def conjugationCoactAlgHom :
    RepresentationAlgebra k A s →ₐ[k] RepresentationAlgebra k A s ⊗[k] A :=
  ofHom s <| (MulAut.conj (toConv (Algebra.TensorProduct.includeRight :
      A →ₐ[k] RepresentationAlgebra k A s ⊗[k] A))⁻¹).toMonoidHom.comp
    ((AlgHom.mapValue Algebra.TensorProduct.includeLeft).comp (universalHom k A hs))

/-- The coaction carries the universal homomorphism to its conjugate by the universal point. -/
theorem mapValue_conjugationCoactAlgHom_universalHom (γ : Γ) :
    AlgHom.mapValue (conjugationCoactAlgHom k A hs) (universalHom k A hs γ) =
      (toConv (Algebra.TensorProduct.includeRight :
          A →ₐ[k] RepresentationAlgebra k A s ⊗[k] A))⁻¹ *
        AlgHom.mapValue Algebra.TensorProduct.includeLeft (universalHom k A hs γ) *
        toConv Algebra.TensorProduct.includeRight := by
  rw [← MonoidHom.comp_apply, ← homEquiv_apply, conjugationCoactAlgHom, ← homEquiv_symm_apply hs,
    Equiv.apply_symm_apply]
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulAut.conj_apply, inv_inv]

/-- For each `γ` the evaluation `ρ ↦ ρ γ` from the representation scheme to `G` is equivariant for
the conjugation actions. -/
theorem conjugationCoactAlgHom_universalHom (γ : Γ) (a : A) :
    conjugationCoactAlgHom k A hs ((universalHom k A hs γ).ofConv a) =
      Algebra.TensorProduct.map (universalHom k A hs γ).ofConv (AlgHom.id k A)
        (HopfAlgebra.conjugationCoactAlgHom k A a) := by
  have h : AlgHom.mapValue (conjugationCoactAlgHom k A hs) (universalHom k A hs γ) =
      AlgHom.mapValue (Algebra.TensorProduct.map (universalHom k A hs γ).ofConv (AlgHom.id k A))
        (toConv (HopfAlgebra.conjugationCoactAlgHom k A)) := by
    rw [mapValue_conjugationCoactAlgHom_universalHom, HopfAlgebra.toConv_conjugationCoactAlgHom,
      map_mul, map_mul, map_inv]
    simp only [AlgHom.mapValue_apply, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] using
    AlgHom.congr_fun (congrArg WithConv.ofConv h) a

/-- Evaluation on the generators is equivariant for conjugation: the coaction on the coordinates of
the `i`-th generator is the conjugation coaction of `G` on itself. -/
theorem conjugationCoactAlgHom_mk_singleAlgHom (i : S) (a : A) :
    conjugationCoactAlgHom k A hs
        (mk k A s (singleAlgHom (R := k) (A := fun _ : S ↦ A) i a)) =
      Algebra.TensorProduct.map ((mk k A s).comp (singleAlgHom (A := fun _ : S ↦ A) i))
        (AlgHom.id k A) (HopfAlgebra.conjugationCoactAlgHom k A a) := by
  have h : (universalHom k A hs (s i)).ofConv =
      (mk k A s).comp (singleAlgHom (A := fun _ : S ↦ A) i) :=
    AlgHom.ext fun b ↦ universalHom_apply_generator hs i b
  rw [← universalHom_apply_generator hs, conjugationCoactAlgHom_universalHom, h]

/-- An algebra homomorphism on `Hom(Γ, G) × G`, after the coaction, sends the universal homomorphism
to the conjugate of its first component by its second component. -/
theorem mapValue_comp_conjugationCoactAlgHom_universalHom
    (f : RepresentationAlgebra k A s ⊗[k] A →ₐ[k] R) (γ : Γ) :
    AlgHom.mapValue (f.comp (conjugationCoactAlgHom k A hs)) (universalHom k A hs γ) =
      (toConv (f.comp Algebra.TensorProduct.includeRight))⁻¹ *
        AlgHom.mapValue (f.comp Algebra.TensorProduct.includeLeft) (universalHom k A hs γ) *
        toConv (f.comp Algebra.TensorProduct.includeRight) := by
  rw [AlgHom.mapValue_comp, MonoidHom.comp_apply, mapValue_conjugationCoactAlgHom_universalHom,
    map_mul, map_mul, map_inv, AlgHom.mapValue_comp, MonoidHom.comp_apply]
  simp only [AlgHom.mapValue_apply]

/-- **The conjugation action on points** sends a homomorphism `ρ : Γ →* G(R)` and `g : G(R)` to
`g⁻¹ ρ g`. -/
theorem homEquiv_productMap_comp_conjugationCoactAlgHom
    (f : RepresentationAlgebra k A s →ₐ[k] R) (g : WithConv (A →ₐ[k] R)) :
    homEquiv hs ((Algebra.TensorProduct.productMap f g.ofConv).comp
        (conjugationCoactAlgHom k A hs)) =
      (MulAut.conj g⁻¹).toMonoidHom.comp (homEquiv hs f) := by
  refine MonoidHom.ext fun γ ↦ ?_
  rw [homEquiv_apply, MonoidHom.comp_apply, mapValue_comp_conjugationCoactAlgHom_universalHom,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right, toConv_ofConv]
  simp [homEquiv_apply]

private theorem coassoc_conjugationCoactAlgHom :
    ((Algebra.TensorProduct.assoc k k k (RepresentationAlgebra k A s) A A).toAlgHom.comp
        (Algebra.TensorProduct.map (conjugationCoactAlgHom k A hs) (AlgHom.id k A))).comp
        (conjugationCoactAlgHom k A hs) =
      (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k A)).comp
        (conjugationCoactAlgHom k A hs) := by
  refine (homEquiv hs).injective <| MonoidHom.ext fun γ ↦ ?_
  rw [homEquiv_apply, homEquiv_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    mapValue_comp_conjugationCoactAlgHom_universalHom,
    mapValue_comp_conjugationCoactAlgHom_universalHom]
  let J : RepresentationAlgebra k A s ⊗[k] A →ₐ[k] RepresentationAlgebra k A s ⊗[k] (A ⊗[k] A) :=
    Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeLeft
  -- The first component of the left-hand side is the coaction with the first acting variable.
  have hl : ((Algebra.TensorProduct.assoc k k k (RepresentationAlgebra k A s) A A).toAlgHom.comp
      (Algebra.TensorProduct.map (conjugationCoactAlgHom k A hs) (AlgHom.id k A))).comp
        Algebra.TensorProduct.includeLeft = J.comp (conjugationCoactAlgHom k A hs) := by
    have hJ : (Algebra.TensorProduct.assoc k k k (RepresentationAlgebra k A s) A A).toAlgHom.comp
        Algebra.TensorProduct.includeLeft = J := by
      ext <;> simp [J, Algebra.TensorProduct.one_def]
    rw [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft, ← AlgHom.comp_assoc, hJ]
  have hr : ((Algebra.TensorProduct.assoc k k k (RepresentationAlgebra k A s) A A).toAlgHom.comp
      (Algebra.TensorProduct.map (conjugationCoactAlgHom k A hs) (AlgHom.id k A))).comp
        Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight := by
    ext a
    simp [Algebra.TensorProduct.one_def]
  rw [hl, hr, mapValue_comp_conjugationCoactAlgHom_universalHom,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id, AlgHom.toConv_comp_comulAlgHom]
  -- The identity is proved in a general group: the rewriting does not see through the group
  -- structure of the convolution points.
  have h {M : Type _} [Group M] (x y m : M) :
      y⁻¹ * (x⁻¹ * m * x) * y = (x * y)⁻¹ * m * (x * y) := by
    simp only [mul_inv_rev, mul_assoc]
  exact h (M := WithConv (A →ₐ[k] RepresentationAlgebra k A s ⊗[k] (A ⊗[k] A))) _ _ _

private theorem counit_conjugationCoactAlgHom :
    (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.counitAlgHom k A)).comp
        (conjugationCoactAlgHom k A hs) = Algebra.TensorProduct.includeLeft := by
  refine (homEquiv hs).injective <| MonoidHom.ext fun γ ↦ ?_
  have hr : toConv ((Algebra.TensorProduct.includeRight :
      k →ₐ[k] RepresentationAlgebra k A s ⊗[k] k).comp (Bialgebra.counitAlgHom k A)) = 1 := by
    refine WithConv.ext (AlgHom.ext fun a ↦ ?_)
    simp [AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      ← TensorProduct.tmul_smul]
  rw [homEquiv_apply, homEquiv_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    mapValue_comp_conjugationCoactAlgHom_universalHom,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id, hr, inv_one, one_mul, mul_one]

/-- **The conjugation action of an affine group scheme on the representation scheme**, as a
comodule algebra structure on the representing algebra. Its coaction is
`TauCeti.RepresentationScheme.conjugationCoactAlgHom`. It is not an instance, since it depends on
the proof that `s` generates `Γ`. -/
@[implicit_reducible]
noncomputable def conjugationComoduleAlgebra :
    ComoduleAlgebra k A (RepresentationAlgebra k A s) where
  coact := (conjugationCoactAlgHom k A hs).toLinearMap
  coassoc := by
    simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq, AlgEquiv.toAlgHom_toLinearMap,
      Algebra.TensorProduct.assoc_toLinearEquiv, TensorProduct.AlgebraTensorModule.assoc_eq,
      AlgHom.toLinearMap_id, Bialgebra.toLinearMap_comulAlgHom, LinearMap.comp_assoc,
      ← LinearMap.rTensor_def, ← LinearMap.lTensor_def] using
      congrArg AlgHom.toLinearMap (coassoc_conjugationCoactAlgHom (k := k) (A := A) hs)
  lTensor_counit_comp_coact := by
    have h := congrArg AlgHom.toLinearMap (counit_conjugationCoactAlgHom (k := k) (A := A) hs)
    rw [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq, AlgHom.toLinearMap_id,
      Bialgebra.toLinearMap_counitAlgHom, ← LinearMap.lTensor_def] at h
    rw [h]
    ext x
    simp
  coact_one := map_one (conjugationCoactAlgHom k A hs)
  coact_mul := map_mul (conjugationCoactAlgHom k A hs)

/-- The coaction of the conjugation comodule algebra is `conjugationCoactAlgHom`. -/
@[simp]
theorem conjugationComoduleAlgebra_coactAlgHom :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    ComoduleAlgebra.coactAlgHom k A (RepresentationAlgebra k A s) =
      conjugationCoactAlgHom k A hs := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  exact AlgHom.ext fun x ↦ ComoduleAlgebra.coactAlgHom_apply x

/-- **Class functions give invariant functions on the representation scheme.** If `a` is a
conjugation-invariant function on `G`, then `ρ ↦ a (ρ γ)` is invariant under conjugation for every
`γ : Γ`. -/
theorem universalHom_mem_coinvariants (γ : Γ) {a : A}
    (ha : a ∈ HopfAlgebra.conjugationInvariants k A) :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    (universalHom k A hs γ).ofConv a ∈
      ComoduleAlgebra.coinvariants k A (RepresentationAlgebra k A s) := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  rw [ComoduleAlgebra.mem_coinvariants, ← ComoduleAlgebra.coactAlgHom_apply,
    conjugationComoduleAlgebra_coactAlgHom, conjugationCoactAlgHom_universalHom,
    HopfAlgebra.mem_conjugationInvariants.mp ha, Algebra.TensorProduct.map_tmul, map_one]

end RepresentationScheme

end TauCeti

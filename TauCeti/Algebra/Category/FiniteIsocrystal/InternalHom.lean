/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Dual
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Hom
import TauCeti.LinearAlgebra.Contraction

/-!
# The internal Hom of finite isocrystals and its Newton slopes

The internal Hom of `D` and `D'` is the vector space of all `L`-linear maps from `D` to `D'`,
with Frobenius `f ↦ Φ' ∘ f ∘ Φ⁻¹`. Its fixed vectors are exactly morphisms of isocrystals.
Its Newton slopes are all differences `t j - s i` when the source has slopes `s` and the target
has slopes `t`. In particular the internal Hom between isoclinic objects is isoclinic.

This internal Hom is an isocrystal, rather than the vector space of Frobenius-equivariant
maps. It is the ambient object whose slope truncation occurs in the rational Dieudonné module
of an internal Hom of `p`-divisible groups. The tensor presentation `D^∨ ⊗ D'` identifies it with
the internal Hom of the rigid monoidal category.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §4.1, Lemma 4.1.8.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidalCategory

universe u

namespace TauCeti.FiniteIsocrystal

section Frobenius

variable {E L : Type*} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}

variable (D D' : FiniteIsocrystal.{u} σ)

/-- The Frobenius of the internal Hom: conjugate a linear map by the two Frobenii. -/
noncomputable def homFrobenius : (D →ₗ[L] D') →ₛₗ[(σ : L →+* L)] (D →ₗ[L] D') :=
  (D.frobeniusEquiv.arrowCongr D'.frobeniusEquiv :
    (D →ₗ[L] D') ≃ₛₗ[(σ : L →+* L)] (D →ₗ[L] D')).toLinearMap

/-- The internal Hom Frobenius is postcomposition with `Φ'` and precomposition with `Φ⁻¹`. -/
theorem homFrobenius_apply (f : D →ₗ[L] D') (x : D) :
    homFrobenius D D' f x = D'.frobenius (f (D.frobeniusEquiv.symm x)) := by
  simp only [homFrobenius, LinearEquiv.coe_toLinearMap, LinearEquiv.arrowCongr_apply,
    frobeniusEquiv_apply]

/-- Evaluation intertwines the internal Hom Frobenius and the Frobenii of its two arguments. -/
@[simp]
theorem homFrobenius_apply_frobenius (f : D →ₗ[L] D') (x : D) :
    homFrobenius D D' f (D.frobenius x) = D'.frobenius (f x) := by
  simp [homFrobenius_apply]

/-- A linear map is fixed by the internal Hom Frobenius precisely when it intertwines Frobenii. -/
theorem homFrobenius_eq_self_iff (f : D →ₗ[L] D') :
    homFrobenius D D' f = f ↔ ∀ x, f (D.frobenius x) = D'.frobenius (f x) := by
  rw [DFunLike.ext_iff, D.frobenius_surjective.forall]
  simp only [homFrobenius_apply_frobenius, eq_comm]

/-- The internal Hom Frobenius is bijective. -/
theorem homFrobenius_bijective : Function.Bijective (homFrobenius D D') :=
  (D.frobeniusEquiv.arrowCongr D'.frobeniusEquiv :
    (D →ₗ[L] D') ≃ₛₗ[(σ : L →+* L)] (D →ₗ[L] D')).bijective

end Frobenius

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L]
  {σ : L ≃ₐ[E] L}

section Construction

variable (D D' : FiniteIsocrystal.{u} σ)

/-- The internal Hom isocrystal: all linear maps, with Frobenius `f ↦ Φ' ∘ f ∘ Φ⁻¹`. -/
noncomputable abbrev internalHom : FiniteIsocrystal.{u} σ :=
  of σ (D →ₗ[L] D') (homFrobenius D D') (homFrobenius_bijective D D')

@[simp]
theorem internalHom_frobenius : (internalHom D D').frobenius = homFrobenius D D' := (rfl)

/-- The rank of the internal Hom is the product of the source and target ranks. -/
theorem finrank_internalHom :
    Module.finrank L (internalHom D D') = Module.finrank L D * Module.finrank L D' :=
  Module.finrank_linearMap L L D D'

end Construction

section Functoriality

variable {D₁ D₂ D₃ D₁' D₂' D₃' : FiniteIsocrystal.{u} σ}

/-- The internal Hom is contravariant in the source and covariant in the target. -/
noncomputable def internalHomMap (f : D₂ ⟶ D₁) (g : D₁' ⟶ D₂') :
    internalHom D₁ D₁' ⟶ internalHom D₂ D₂' :=
  ofHom ((g.hom.compRight L).comp (f.hom.lcomp L D₁')) fun t => by
    ext x
    simp [homFrobenius_apply, hom_frobeniusEquiv_symm]

@[simp]
theorem internalHomMap_apply (f : D₂ ⟶ D₁) (g : D₁' ⟶ D₂') (t : D₁ →ₗ[L] D₁') (x : D₂) :
    (internalHomMap f g).hom t x = g.hom (t (f.hom x)) := (rfl)

@[simp]
theorem internalHomMap_id (D D' : FiniteIsocrystal.{u} σ) :
    internalHomMap (𝟙 D) (𝟙 D') = 𝟙 (internalHom D D') := by
  ext t x
  rfl

@[simp]
theorem internalHomMap_comp (f : D₂ ⟶ D₁) (f' : D₃ ⟶ D₂)
    (g : D₁' ⟶ D₂') (g' : D₂' ⟶ D₃') :
    internalHomMap (f' ≫ f) (g ≫ g') = internalHomMap f g ≫ internalHomMap f' g' := by
  ext t x
  rfl

end Functoriality

section TensorPresentation

variable (D D' : FiniteIsocrystal.{u} σ)

/-- The tensor presentation of the internal Hom: `D^∨ ⊗ D' ≅ Hom(D, D')`.
The map sends `ℓ ⊗ y` to `x ↦ ℓ x • y`. -/
noncomputable def dualTensorIsoInternalHom : D.dual ⊗ D' ≅ internalHom D D' :=
  isoMk (dualTensorHomEquiv L D D') fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul ℓ y =>
      ext x
      rw [tensorObj_frobenius, TensorProduct.map_tmul, internalHom_frobenius,
        homFrobenius_apply]
      -- Normalize the bundled dual carrier so simplification can match tensor evaluation.
      change dualTensorHomEquiv L D D' (D.dualFrobenius ℓ ⊗ₜ[L] D'.frobenius y) x =
        D'.frobenius (dualTensorHomEquiv L D D' (ℓ ⊗ₜ[L] y) (D.frobeniusEquiv.symm x))
      simp only [dualTensorHomEquiv_tmul, dualFrobenius_apply, map_smulₛₗ, RingHom.coe_coe]
    | add t t' ht ht' => simp_all

@[simp]
theorem dualTensorIsoInternalHom_hom_tmul (ℓ : Module.Dual L D) (y : D') (x : D) :
    (dualTensorIsoInternalHom D D').hom.hom (ℓ ⊗ₜ[L] y) x = ℓ x • y := by
  rw [dualTensorIsoInternalHom, isoMk_hom_hom]
  exact dualTensorHomEquiv_tmul ℓ x y

end TensorPresentation

section Closed

/-- The internal Hom functor, covariant in its target. -/
noncomputable abbrev internalHomFunctor (D : FiniteIsocrystal.{u} σ) :
    FiniteIsocrystal.{u} σ ⥤ FiniteIsocrystal.{u} σ where
  obj := internalHom D
  map := internalHomMap (𝟙 D)
  map_id _ := internalHomMap_id _ _
  map_comp f g := by simp only [← internalHomMap_comp, Category.id_comp]

/-- The tensor presentation is natural in the target. -/
noncomputable def dualTensorNatIsoInternalHom (D : FiniteIsocrystal.{u} σ) :
    MonoidalCategory.tensorLeft D.dual ≅ internalHomFunctor D :=
  NatIso.ofComponents (dualTensorIsoInternalHom D) (by
    intro D₁ D₂ f
    apply hom_ext
    simp only [hom_comp, dualTensorIsoInternalHom, isoMk_hom_hom,
      toLinearMap_dualTensorHomEquiv, internalHomFunctor, MonoidalCategory.tensorLeft,
      internalHomMap]
    -- Normalize the bundled tensor and Hom carriers before using the linear-algebra identity.
    change (dualTensorHom L D D₂).comp (f.hom.lTensor _) =
      ((f.hom.compRight L).comp ((LinearMap.id : D →ₗ[L] D).lcomp L D₁)).comp
        (dualTensorHom L D D₁)
    apply LinearMap.ext
    intro t
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (DFunLike.congr_fun
      (dualTensorHom_comp_lTensor (M := D) f.hom) t) x)

@[simp]
theorem dualTensorNatIsoInternalHom_hom_app (D D' : FiniteIsocrystal.{u} σ) :
    (dualTensorNatIsoInternalHom D).hom.app D' = (dualTensorIsoInternalHom D D').hom := (rfl)

@[simp]
theorem dualTensorNatIsoInternalHom_inv_app (D D' : FiniteIsocrystal.{u} σ) :
    (dualTensorNatIsoInternalHom D).inv.app D' = (dualTensorIsoInternalHom D D').inv := (rfl)

/-- Finite isocrystals are monoidal closed, with the concrete linear-map internal Hom.
The adjunction is transported from the existing rigid structure. -/
noncomputable instance instMonoidalClosed : MonoidalClosed (FiniteIsocrystal.{u} σ) where
  closed D :=
    { rightAdj := internalHomFunctor D
      adj := (tensorLeftAdjunction (ᘁD) D).ofNatIsoRight
        (dualTensorNatIsoInternalHom D) }

@[simp]
theorem ihom_obj (D D' : FiniteIsocrystal.{u} σ) :
    (ihom D).obj D' = internalHom D D' := (rfl)

@[simp]
theorem ihom_map (D : FiniteIsocrystal.{u} σ) {D₁ D₂ : FiniteIsocrystal.{u} σ}
    (f : D₁ ⟶ D₂) : (ihom D).map f = internalHomMap (𝟙 D) f := (rfl)

variable {D₁ D₂ D₃ : FiniteIsocrystal.{u} σ}

/-- The internal Hom adjunction transports the rigid tensor adjunction through its tensor
presentation. -/
theorem ihom_adjunction_homEquiv_symm_apply (f : D₂ ⟶ internalHom D₁ D₃) :
    ((ihom.adjunction D₁).homEquiv D₂ D₃).symm f =
      (tensorLeftHomEquiv D₂ (ᘁD₁) D₁ D₃).symm
        (f ≫ (dualTensorIsoInternalHom D₁ D₃).inv) := by
  -- Identify the chosen closed structure with its transported adjunction once, at its API boundary.
  change (((tensorLeftAdjunction (ᘁD₁) D₁).ofNatIsoRight
    (dualTensorNatIsoInternalHom D₁)).homEquiv D₂ D₃).symm f = _
  simpa only [tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
    dualTensorNatIsoInternalHom_inv_app] using
    (Adjunction.homEquiv_ofNatIsoRight_symm_apply (tensorLeftAdjunction (ᘁD₁) D₁)
      (dualTensorNatIsoInternalHom D₁) f)

@[simp]
theorem uncurry_hom_tmul (f : D₂ ⟶ internalHom D₁ D₃) (x : D₁) (y : D₂) :
    (MonoidalClosed.uncurry f).hom (x ⊗ₜ[L] y) = f.hom y x := by
  -- Uncurrying uses the chosen closed structure, whose right adjoint has the concrete Hom carrier.
  change (((ihom.adjunction D₁).homEquiv D₂ D₃).symm f).hom (x ⊗ₜ[L] y) = _
  rw [ihom_adjunction_homEquiv_symm_apply]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, hom_comp, LinearMap.comp_apply,
    hom_whiskerLeft, hom_whiskerRight, hom_inv_associator, hom_hom_leftUnitor,
    hom_exactPairing_leftDual_evaluation]
  -- The structural maps have bundled carriers; normalize them to the concrete tensor spaces.
  change (TensorProduct.lid L D₃)
    ((contractRight L D₁).rTensor D₃
      ((TensorProduct.assoc L D₁ D₁.dual D₃).symm
        (x ⊗ₜ[L] (dualTensorIsoInternalHom D₁ D₃).inv.hom (f.hom y)))) = f.hom y x
  rw [TensorProduct.lid_contractRight_rTensor_assoc_symm]
  simp only [dualTensorIsoInternalHom, isoMk_inv_hom, LinearEquiv.coe_toLinearMap]
  exact congrArg (fun h : D₁ →ₗ[L] D₃ => h x)
    (dualTensorHom_dualTensorHomEquiv_symm (f.hom y))

@[simp]
theorem curry_hom (f : D₁ ⊗ D₂ ⟶ D₃) :
    (MonoidalClosed.curry f).hom = (TensorProduct.curry f.hom).flip := by
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  have h := uncurry_hom_tmul (MonoidalClosed.curry f) x y
  rw [MonoidalClosed.uncurry_curry] at h
  exact h.symm

end Closed

section Slopes

variable {D D' : FiniteIsocrystal.{u} σ} {ι κ : Type*} [Finite ι] [Finite κ]
  {π : L} {s : ι → ℚ} {t : κ → ℚ}

/-- The slopes of the internal Hom are the target slopes minus the source slopes,
with the multiplicities indexed by target times source. -/
theorem hasNewtonSlopes_internalHom (hπ : π ≠ 0) (hσπ : σ π = π)
    (hs : D.frobenius.HasNewtonSlopes π s) (ht : D'.frobenius.HasNewtonSlopes π t) :
    (internalHom D D').frobenius.HasNewtonSlopes π (fun p : κ × ι => t p.1 - s p.2) := by
  rw [internalHom_frobenius, homFrobenius]
  apply LinearMap.HasNewtonSlopes.arrowCongr (σ := σ.toRingEquiv)
    (Φ := D.frobeniusEquiv) (Ψ := D'.frobeniusEquiv) hπ hσπ
  · simpa only [toLinearMap_frobeniusEquiv, AlgEquiv.toRingEquiv_toRingHom] using hs
  · simpa only [toLinearMap_frobeniusEquiv, AlgEquiv.toRingEquiv_toRingHom] using ht

end Slopes

end TauCeti.FiniteIsocrystal

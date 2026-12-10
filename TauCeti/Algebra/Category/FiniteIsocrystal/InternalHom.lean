/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Dual
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Hom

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

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L]
  {σ : L ≃ₐ[E] L}

section Construction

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

section Currying

variable {D₁ D₂ D₃ : FiniteIsocrystal.{u} σ}

/-- Currying a Frobenius-equivariant bilinear map gives a morphism to the internal Hom. -/
noncomputable def curry (f : D₁ ⊗ D₂ ⟶ D₃) : D₁ ⟶ internalHom D₂ D₃ :=
  ofHom (TensorProduct.curry f.hom) fun x => by
    ext y
    obtain ⟨y, rfl⟩ := D₂.frobenius_surjective y
    have h := f.hom_frobenius (x ⊗ₜ[L] y)
    rw [tensorObj_frobenius, TensorProduct.map_tmul] at h
    simpa only [TensorProduct.curry_apply, internalHom_frobenius,
      homFrobenius_apply_frobenius] using h

@[simp]
theorem curry_hom_apply (f : D₁ ⊗ D₂ ⟶ D₃) (x : D₁) (y : D₂) :
    (curry f).hom x y = f.hom (x ⊗ₜ[L] y) := (rfl)

/-- A morphism to the internal Hom determines a Frobenius-equivariant bilinear map. -/
noncomputable def uncurry (f : D₁ ⟶ internalHom D₂ D₃) : D₁ ⊗ D₂ ⟶ D₃ :=
  ofHom (TensorProduct.uncurry (RingHom.id L) D₁ D₂ D₃ f.hom) fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      have h := congrArg (fun t : D₂ →ₗ[L] D₃ => t (D₂.frobenius y)) (f.hom_frobenius x)
      rw [tensorObj_frobenius, TensorProduct.map_tmul, TensorProduct.uncurry_apply,
        TensorProduct.uncurry_apply]
      simpa only [internalHom_frobenius, homFrobenius_apply_frobenius] using h
    | add t t' ht ht' => simp_all

@[simp]
theorem uncurry_hom_tmul (f : D₁ ⟶ internalHom D₂ D₃) (x : D₁) (y : D₂) :
    (uncurry f).hom (x ⊗ₜ[L] y) = f.hom x y := (rfl)

@[simp]
theorem curry_uncurry (f : D₁ ⟶ internalHom D₂ D₃) : curry (uncurry f) = f := by
  ext x y
  rfl

@[simp]
theorem uncurry_curry (f : D₁ ⊗ D₂ ⟶ D₃) : uncurry (curry f) = f :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The universal property of the internal Hom: morphisms from a tensor product correspond
to morphisms to the internal Hom. -/
noncomputable def curryEquiv : (D₁ ⊗ D₂ ⟶ D₃) ≃ (D₁ ⟶ internalHom D₂ D₃) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry

@[simp]
theorem curryEquiv_apply (f : D₁ ⊗ D₂ ⟶ D₃) : curryEquiv f = curry f := (rfl)

@[simp]
theorem curryEquiv_symm_apply (f : D₁ ⟶ internalHom D₂ D₃) :
    curryEquiv.symm f = uncurry f := (rfl)

end Currying

section TensorPresentation

variable (D D' : FiniteIsocrystal.{u} σ)

/-- The tensor presentation of the internal Hom: `D^∨ ⊗ D' ≅ Hom(D, D')`.
The map sends `ℓ ⊗ y` to `x ↦ ℓ x • y`. -/
noncomputable def dualTensorIsoInternalHom : D.dual ⊗ D' ≅ internalHom D D' :=
  isoMk (dualTensorHomEquiv L D D') fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul ℓ y =>
      ext x
      -- The evaluation lemmas need the concrete dual and Hom carriers, so rewrite the bundled
      -- structure maps first rather than relying on simplification through their definitions.
      rw [tensorObj_frobenius, TensorProduct.map_tmul, dualTensorHomEquiv_tmul,
        internalHom_frobenius, homFrobenius_apply, dualTensorHomEquiv_tmul,
        dualFrobenius_apply, map_smulₛₗ]
      rfl
    | add t t' ht ht' => simp_all

@[simp]
theorem dualTensorIsoInternalHom_hom_tmul (ℓ : Module.Dual L D) (y : D') (x : D) :
    (dualTensorIsoInternalHom D D').hom.hom (ℓ ⊗ₜ[L] y) x = ℓ x • y := by
  rw [dualTensorIsoInternalHom, isoMk_hom_hom]
  exact dualTensorHomEquiv_tmul ℓ x y

end TensorPresentation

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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.Algebra.Algebra.Pi
import Mathlib.AlgebraicGeometry.Limits

/-!
# Sections of finite schemes over a field

For a finite scheme over a field, a family of distinct rational sections numbering its rank
determines morphisms from the finite scheme into any scheme.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- A family of distinct rational sections of a finite scheme over a field determines
morphisms into any scheme when the number of sections equals the rank. -/
theorem Scheme.Hom.hom_ext_of_finrank_eq_card_sections (f : X ⟶ Spec (.of K)) [IsFinite f]
    {ι : Type*} [Fintype ι] (x : ι → (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f))
    (hx : Function.Injective x) (p : Spec (.of K)) (hrank : f.finrank p = Fintype.card ι)
    {a b : X ⟶ Y}
    (h : ∀ i, (x i).left ≫ a = (x i).left ≫ b) : a = b := by
  classical
  have : IsAffine X := isAffine_of_isAffineHom f
  let : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  have hf : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := rfl
  have : Module.Finite K Γ(X, ⊤) := f.moduleFinite_appTop hf
  let I := ULift.{u} (Fin (Fintype.card ι))
  let e : I ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  let ψ : I → Γ(X, ⊤) →ₐ[K] K := f.pointsEquivAlgHom hf ∘ x ∘ e
  have hψ : Function.Injective ψ := (f.pointsEquivAlgHom hf).injective.comp (hx.comp e.injective)
  have hdim : Module.finrank K Γ(X, ⊤) = Nat.card I := by
    rw [← f.finrank_eq_finrank_of_field hf p, hrank, Nat.card_eq_fintype_card]
    simp [I]
  let E := AlgEquiv.ofBijective (AlgHom.pi ψ)
    (TauCeti.AlgHom.pi_bijective_of_finrank_le_natCard ψ hψ hdim.le)
  let R : I → CommRingCat := fun _ ↦ .of K
  have : Finite I := inferInstanceAs (Finite (ULift.{u} (Fin (Fintype.card ι))))
  have hσ : IsIso (sigmaSpec R) := inferInstance
  have hE : IsIso (Spec.map E.toRingEquiv.toCommRingCatIso.hom) :=
    (Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op).isIso_hom
  let g := sigmaSpec R ≫ Spec.map E.toRingEquiv.toCommRingCatIso.hom ≫ X.isoSpec.inv
  have : IsIso g := IsIso.comp_isIso' hσ (IsIso.comp_isIso' hE X.isoSpec.isIso_inv)
  apply (cancel_epi g).mp
  apply Sigma.hom_ext
  intro i
  have hi : ((f.pointsEquivAlgHom hf).symm (ψ i)).left = (x (e i)).left :=
    congrArg (fun a ↦ a.left) ((f.pointsEquivAlgHom hf).symm_apply_apply (x (e i)))
  have hχ : Spec.map (CommRingCat.ofHom (ψ i).toRingHom) ≫ X.isoSpec.inv = (x (e i)).left :=
    (f.pointsEquivAlgHom_symm_apply_left hf (ψ i)).symm.trans hi
  have hEval : (Pi.evalRingHom (fun j ↦ ↥(R j)) i).comp E.toRingEquiv =
      (ψ i).toRingHom := by
    ext z
    -- View the composite of the underlying ring maps as evaluation of the algebra equivalence.
    change E z i = ψ i z
    simp only [E, AlgEquiv.ofBijective_apply, AlgHom.pi_apply]
  have hg : Sigma.ι (fun i ↦ Spec (R i)) i ≫ g = (x (e i)).left := by
    dsimp only [g]
    rw [ι_sigmaSpec_assoc, RingEquiv.toCommRingCatIso_hom, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, hEval]
    exact hχ
  simpa only [← Category.assoc, hg] using h (e i)


end AlgebraicGeometry

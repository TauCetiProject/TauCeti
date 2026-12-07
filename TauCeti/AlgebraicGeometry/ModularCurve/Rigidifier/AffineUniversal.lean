/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Quotient

/-!
# Universality of the rigidifier quotient for affine targets

The affine coequalizer identifies morphisms to an affine scheme with compatible morphisms out of
the source. Applied to a represented rigidification this gives the coarse universal property for
affine targets even when level structures have automorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X R : Scheme.{u}} (p q : R ⟶ X)

private theorem affineCoequalizerπ_appTop_eq :
    (Scheme.ΓSpecIso _).inv ≫ (p.affineCoequalizerπ q).appTop =
      CommRingCat.ofHom (p.appTop.hom.eqLocus q.appTop.hom).subtype := by
  rw [affineCoequalizerπ_def, comp_appTop, Scheme.toSpecΓ_appTop,
    ← Scheme.ΓSpecIso_inv_naturality_assoc]
  simp

/-- Every morphism into an affine scheme that agrees on the two arrows descends uniquely to their
affine coequalizer. -/
theorem existsUnique_affineCoequalizer_desc {T : Scheme.{u}} [IsAffine T]
    (t : X ⟶ T) (ht : p ≫ t = q ≫ t) :
    ∃! k : p.affineCoequalizer q ⟶ T, p.affineCoequalizerπ q ≫ k = t := by
  let φ : Γ(T, ⊤) →+* p.appTop.hom.eqLocus q.appTop.hom :=
    t.appTop.hom.codRestrict _ fun x ↦ by
      simpa only [RingHom.mem_eqLocus, ← CommRingCat.comp_apply, ← comp_appTop] using
        congrArg (fun f : R ⟶ T ↦ f.appTop x) ht
  let k : p.affineCoequalizer q ⟶ T := Spec.map (CommRingCat.ofHom φ) ≫ T.isoSpec.inv
  have hk : p.affineCoequalizerπ q ≫ k = t := by
    apply (cancel_mono T.isoSpec.hom).mp
    simp only [k, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [affineCoequalizerπ_def, Category.assoc, ← Spec.map_comp]
    exact (Scheme.toSpecΓ_naturality t).symm
  refine ⟨k, hk, ?_⟩
  intro g hg
  apply ext_of_isAffine
  ext x
  have eq := congrArg (fun m : X ⟶ T ↦ m.appTop x) (hg.trans hk.symm)
  simp only [comp_appTop, CommRingCat.comp_apply] at eq
  have hinj : Function.Injective (p.affineCoequalizerπ q).appTop := by
    have h := p.affineCoequalizerπ_appTop_eq q
    have h' := congrArg ((Scheme.ΓSpecIso _).hom ≫ ·) h
    rw [Iso.hom_inv_id_assoc] at h'
    rw [h']
    exact Subtype.val_injective.comp (ConcreteCategory.bijective_of_isIso _).injective
  exact hinj eq

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P Q : ModuliProblem B} (D : Q.RelRepData)
  {V : EllObj B} (R : (P ⊗ Q).RepresentableBy V)

/-- A natural assignment of a morphism from the base of a level structure to an affine
scheme factors uniquely through the quotient of a represented fppf rigidification. -/
theorem existsUnique_toDoubleQuotient_desc {T : Scheme.{u}} [IsAffine T]
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (t : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X) (a : P.obj (op X)),
      f.base ≫ t X a = t W (P.map f.op a)) :
    ∃! k : D.doubleQuotient R ⟶ T, ∀ (X : EllObj B) (a : P.obj (op X)),
      D.toDoubleQuotient R hf hl hs a ≫ k = t X a := by
  let τ := t V (R.homEquiv (𝟙 V)).1
  have rep {W : EllObj B} (g : W ⟶ V) : g.base ≫ τ = t W (R.homEquiv g).1 := by
    rw [show g = g ≫ 𝟙 V from (Category.comp_id g).symm, R.homEquiv_comp]
    rw [Functor.Monoidal.tensorObj_map_apply_fst]
    simpa [τ] using ht g (R.homEquiv (𝟙 V)).1
  have hτ : (D.rep V).hom ≫ τ = (D.doubleSnd R).base ≫ τ := by
    let g := V.baseChangeFunctorHom (D.rep V)
    have he : (R.homEquiv g).1 = (R.homEquiv (D.doubleSnd R)).1 := by
      simpa [g] using (D.fst_homEquiv_comp_doubleSnd R (𝟙 _)).symm
    exact (congrArg (· ≫ τ) (EllObj.baseChangeFunctorHom_base _).symm).trans
      ((rep g).trans ((congrArg (t _) he).trans (rep (D.doubleSnd R)).symm))
  obtain ⟨k, hk, uniq⟩ := Scheme.Hom.existsUnique_affineCoequalizer_desc _ _ τ hτ
  refine ⟨k, ?_, ?_⟩
  · intro X a
    have := D.hasProperty_iff.mp hf X
    have := D.hasProperty_iff.mp hl X
    have := D.hasProperty_iff.mp hs X
    let g := X.baseChangeFunctorHom (D.rep X)
    change D.toDoubleQuotient R hf hl hs a ≫ k = _
    apply (cancel_epi (D.rep X).hom).mp
    let φ := R.homEquiv.symm (P.map g.op a, D.universal X)
    have hc := D.comp_toDoubleQuotient R hf hl hs a g (D.universal X)
    have hlhs : g.base ≫ D.toDoubleQuotient R hf hl hs a ≫ k = g.base ≫ t X a := calc
      _ = (g.base ≫ D.toDoubleQuotient R hf hl hs a) ≫ k := (Category.assoc _ _ _).symm
      _ = (φ.base ≫ D.doubleQuotientπ R) ≫ k := congrArg (· ≫ k) hc
      _ = φ.base ≫ τ := by rw [Category.assoc, hk]
      _ = t _ (P.map g.op a) := by simpa [φ] using rep φ
      _ = _ := (ht g a).symm
    have hbase : g.base = (D.rep X).hom := EllObj.baseChangeFunctorHom_base _
    exact (congrArg (· ≫ D.toDoubleQuotient R hf hl hs a ≫ k) hbase.symm).trans
      (hlhs.trans (congrArg (· ≫ t X a) hbase))
  · intro k' hk'
    apply uniq
    simpa [τ, D.toDoubleQuotient_fst_homEquiv R hf hl hs] using hk' V (R.homEquiv (𝟙 V)).1

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

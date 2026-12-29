/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Degree
public import TauCeti.AlgebraicTopology.Singular.Torus.Exterior

/-!
# The top exterior power of torus homology

The Pontryagin product identifies the top exterior power of first homology of the standard torus
with its top homology. Both sides transform by the determinant on first homology, so transport
along a torus parametrization is independent of the parametrization. The resulting equivalence
is natural for arbitrary continuous maps of tori of the same dimension.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module

namespace TauCeti

local notation "H" i:arg => Functor.obj (singularHomologyFunctor (ModuleCat ℤ) i) (ModuleCat.of ℤ ℤ)

variable {n : ℕ}

local notation "standardTorus" i:arg => TopCat.of (UnitAddTorus (Fin i))

private def standardTopExteriorEquiv (n : ℕ) :
    ⋀[ℤ]^n ((H 1).obj (standardTorus n)) ≃ₗ[ℤ] (H n).obj (standardTorus n) :=
  LinearEquiv.ofBijective
    (TopCat.pontryaginExteriorPower ℤ
      (TopCat.of (Multiplicative (UnitAddTorus (Fin n)))) n)
    (AddCircle.bijective_pontryaginExteriorPower_pi (Fin n) one_ne_zero n)

/-- On the top exterior power and the top homology, every self-map of the standard torus
acts by the same determinant. -/
private theorem standardTopExteriorEquiv_natural (f : (standardTorus n) ⟶ (standardTorus n))
    (w : ⋀[ℤ]^n ((H 1).obj (standardTorus n))) :
    standardTopExteriorEquiv n (exteriorPower.map n ((H 1).map f).hom w) =
      (H n).map f (standardTopExteriorEquiv n w) := by
  let b : Basis (Fin n) ℤ ((H 1).obj (standardTorus n)) :=
    .ofEquivFun (torusFirstHomologyEquiv (fun _ ↦ 1) (fun _ ↦ one_ne_zero))
  have h (z : (H n).obj (standardTorus n)) :
      (H n).map f z = LinearMap.det ((H 1).map f).hom • z :=
    AddCircle.singularHomologyMap_pi_eq_det_smul 1 f z
  rw [b.map_exteriorPower_top_eq_det_smul, LinearMap.smul_apply, LinearMap.id_apply,
    h]
  exact map_zsmul (standardTopExteriorEquiv n) _ _

variable {X Y : TopCat.{0}}

private def topExteriorEquivOfIso (e : (standardTorus n) ≅ X) :
    ⋀[ℤ]^n ((H 1).obj X) ≃ₗ[ℤ] (H n).obj X :=
  (((H 1).mapIso e.symm).toLinearEquiv.exteriorPower n).trans
    ((standardTopExteriorEquiv n).trans ((H n).mapIso e).toLinearEquiv)

private theorem topExteriorEquivOfIso_natural (e : (standardTorus n) ≅ X)
    (e' : (standardTorus n) ≅ Y) (f : X ⟶ Y) (w : ⋀[ℤ]^n ((H 1).obj X)) :
    topExteriorEquivOfIso e' (exteriorPower.map n ((H 1).map f).hom w) =
      (H n).map f (topExteriorEquivOfIso e w) := by
  let g := e.hom ≫ f ≫ e'.inv
  have h₁ : ((H 1).map e'.inv).hom ∘ₗ ((H 1).map f).hom =
      ((H 1).map g).hom ∘ₗ ((H 1).map e.inv).hom := by
    have h : f ≫ e'.inv = e.inv ≫ g := by simp [g]
    simpa only [Functor.map_comp, ModuleCat.hom_comp] using
      congrArg (fun k ↦ ((H 1).map k).hom) h
  have h₂ : g ≫ e'.hom = e.hom ≫ f := by simp [g]
  -- Express the transported equivalence using homology maps to apply functoriality.
  change (H n).map e'.hom (standardTopExteriorEquiv n
      (exteriorPower.map n ((H 1).map e'.inv).hom (exteriorPower.map n ((H 1).map f).hom w))) =
    (H n).map f ((H n).map e.hom (standardTopExteriorEquiv n
      (exteriorPower.map n ((H 1).map e.inv).hom w)))
  rw [exteriorPower.map_apply_map_of_comp_eq h₁ w, standardTopExteriorEquiv_natural]
  simpa only [Functor.map_comp, ModuleCat.comp_apply] using congrArg
    (fun k ↦ (H n).map k
      (standardTopExteriorEquiv n (exteriorPower.map n ((H 1).map e.inv).hom w))) h₂

/-- The canonical identification of the top exterior power of first integral homology with
top integral homology on a space homeomorphic to the standard torus. -/
def torusTopExteriorEquiv (hX : Nonempty (X ≃ₜ UnitAddTorus (Fin n))) :
    ⋀[ℤ]^n ((H 1).obj X) ≃ₗ[ℤ] (H n).obj X :=
  topExteriorEquivOfIso (TopCat.isoOfHomeo hX.some).symm

/-- The top exterior power identification commutes with the maps on homology induced by
continuous maps of tori of the same dimension. -/
theorem torusTopExteriorEquiv_natural (hX : Nonempty (X ≃ₜ UnitAddTorus (Fin n)))
    (hY : Nonempty (Y ≃ₜ UnitAddTorus (Fin n))) (f : X ⟶ Y) (w : ⋀[ℤ]^n ((H 1).obj X)) :
    torusTopExteriorEquiv hY (exteriorPower.map n ((H 1).map f).hom w) =
      (H n).map f (torusTopExteriorEquiv hX w) :=
  topExteriorEquivOfIso_natural _ _ f w

/-- In standard coordinates, the canonical identification is the iterated Pontryagin product. -/
theorem torusTopExteriorEquiv_standard (w : ⋀[ℤ]^n ((H 1).obj (standardTorus n))) :
    torusTopExteriorEquiv (X := (standardTorus n)) ⟨Homeomorph.refl (UnitAddTorus (Fin n))⟩ w =
      TopCat.pontryaginExteriorPower ℤ (TopCat.of (Multiplicative (UnitAddTorus (Fin n)))) n w := by
  let e : (standardTorus n) ≅ (standardTorus n) := (TopCat.isoOfHomeo
    (Nonempty.some (⟨Homeomorph.refl (UnitAddTorus (Fin n))⟩ :
      Nonempty (UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n))))).symm
  have he (i : ℕ) : (Iso.refl ((H i).obj (standardTorus n))).toLinearEquiv =
      LinearEquiv.refl ℤ _ := by
    apply LinearEquiv.ext
    intro x
    simp
  have h := topExteriorEquivOfIso_natural (Iso.refl _) e (𝟙 _) w
  have h' : torusTopExteriorEquiv ⟨Homeomorph.refl (UnitAddTorus (Fin n))⟩ w =
      topExteriorEquivOfIso (Iso.refl (standardTorus n)) w := by
    simpa [torusTopExteriorEquiv, e] using h
  rw [h']
  simp [topExteriorEquivOfIso, he, standardTopExteriorEquiv]
  rfl

end TauCeti

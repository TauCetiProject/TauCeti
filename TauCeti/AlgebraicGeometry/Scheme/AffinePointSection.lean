/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Rational points of affine parameter schemes

A point of an affine parameter scheme over a ring gives a section of the first projection
on its base change of a scheme. A ring map induces a map of base changes, and composing a
point section with that map corresponds to composing the ring homomorphisms.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {X : Scheme.{u}}

local notation "Specₐ[" k "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap k B))

local notation "sectionAt[" f "," p "]" =>
  baseChangeSection _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)

/-- The section induced by an affine parameter point splits the projection to the base. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.baseChangeSection_affinePoint_fst
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k) :
    sectionAt[f,p] ≫ pullback.fst f Specₐ[k,B] = 𝟙 X :=
  baseChangeSection_fst _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)

/-- Projecting an affine parameter section to the parameter scheme gives the chosen point
after the structure morphism of the base. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.baseChangeSection_affinePoint_snd
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k) :
    sectionAt[f,p] ≫ pullback.snd f Specₐ[k,B] =
      f ≫ Spec.map (CommRingCat.ofHom (p : B →+* k)) :=
  baseChangeSection_snd _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)

/-- Pulling a base-ring section back along an affine point section evaluates it at that point. -/
@[simp↓]
theorem _root_.AlgebraicGeometry.Scheme.Hom.appLE_baseChangeSection_baseRingToStructurePresheaf_app
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k)
    (U : X.Opens) (b : B) :
    sectionAt[f,p].appLE _ U
        (preimage_preimage_of_comp_eq_id (pullback.fst f Specₐ[k,B])
          (f.baseChangeSection_affinePoint_fst p) U).ge
        ((@Scheme.baseRingToStructurePresheaf B _ (Limits.pullback f Specₐ[k,B])
          ⟨pullback.snd f Specₐ[k,B]⟩).app (op (pullback.fst f Specₐ[k,B] ⁻¹ᵁ U)) b) =
      (@Scheme.baseRingToStructurePresheaf k _ X ⟨f⟩).app (op U) (p b) := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  simp only [CommRingCat.comp_apply]
  let π := pullback.fst f Specₐ[k,B]
  let q := pullback.snd f Specₐ[k,B]
  let s := sectionAt[f,p]
  let g := Spec.map (CommRingCat.ofHom (p : B →+* k))
  let a := (Scheme.ΓSpecIso (.of B)).inv b
  have hq : π ⁻¹ᵁ U ≤ q ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top q).ge
  have hu : U ≤ f ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top f).ge
  have ht : ⊤ ≤ g ⁻¹ᵁ ⊤ := (Scheme.Hom.preimage_top g).ge
  -- The structure morphism on the pullback is the second projection.
  change s.appLE (π ⁻¹ᵁ U) U _ (q.appLE ⊤ (π ⁻¹ᵁ U) hq a) =
    f.appLE ⊤ U hu ((Scheme.ΓSpecIso (.of k)).inv (p b))
  have hg : g.appLE ⊤ ⊤ ht = g.appTop := by
    apply eq_of_heq
    apply (g.appLE_congr (V' := g ⁻¹ᵁ ⊤) _ rfl (Scheme.Hom.preimage_top g).symm
      (fun m ↦ HEq m g.appTop)).mpr
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appTop]
    exact HEq.rfl
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE s q ⊤ (π ⁻¹ᵁ U) U hq _,
    Scheme.Hom.congr_appLE _ (f.baseChangeSection_affinePoint_snd p) ⊤ U _
      (le_top.trans (Scheme.Hom.preimage_top (f ≫ g)).ge),
    ← Scheme.Hom.appLE_comp_appLE f g ⊤ ⊤ U ht hu, hg,
    CommRingCat.comp_apply]
  congr 1
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (p : B →+* k))).symm) b

/-- A map of affine parameter rings induces a map in the opposite direction on base changes. -/
def _root_.AlgebraicGeometry.Scheme.Hom.mapAffineParameter (f : X ⟶ Spec (.of k))
    {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] B) :
    Limits.pullback f Specₐ[k,B] ⟶ Limits.pullback f Specₐ[k,A] :=
  pullback.map f Specₐ[k,B] f Specₐ[k,A]
    (𝟙 X) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
    (by simp) (by
      rw [Category.comp_id, AlgHom.toRingHom_eq_coe, Spec.map_algHom_comp_map_algebraMap φ])

/-- The parameter map preserves the projection to the base scheme. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.mapAffineParameter_fst
    (f : X ⟶ Spec (.of k)) {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] B) :
    f.mapAffineParameter φ ≫ pullback.fst f Specₐ[k,A] = pullback.fst f Specₐ[k,B] := by
  simp [Scheme.Hom.mapAffineParameter]

/-- The parameter projection of the induced base-change map is given by `Spec.map`. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.mapAffineParameter_snd
    (f : X ⟶ Spec (.of k)) {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] B) :
    f.mapAffineParameter φ ≫ pullback.snd f Specₐ[k,A] =
      pullback.snd f Specₐ[k,B] ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  simp [Scheme.Hom.mapAffineParameter, pullback.map]

/-- Composing an affine point section with a parameter map evaluates the composite ring map. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.baseChangeSection_comp_mapAffineParameter
    (f : X ⟶ Spec (.of k)) {A : Type u} [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] B) (p : B →ₐ[k] k) :
    sectionAt[f,p] ≫ f.mapAffineParameter φ = sectionAt[f,p.comp φ] := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Scheme.Hom.mapAffineParameter_fst,
      Scheme.Hom.baseChangeSection_affinePoint_fst]
  · rw [Category.assoc, Scheme.Hom.mapAffineParameter_snd, ← Category.assoc,
      f.baseChangeSection_affinePoint_snd p, f.baseChangeSection_affinePoint_snd (p.comp φ),
      Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun m : A →+* k ↦ f ≫ Spec.map (CommRingCat.ofHom m))
      (AlgHom.comp_toRingHom p φ).symm

end TauCeti.AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Equality

/-!
# Homogeneous coordinate ratios on projective charts

Two elements of the same degree give a regular ratio on the chart where the denominator
does not vanish. Its basic open is the overlap of the two charts. The ratios satisfy
the multiplication law for changing denominators, including after pulling back to a scheme.
-/

public section

open CategoryTheory Opposite HomogeneousLocalization

namespace AlgebraicGeometry.Proj

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {a b c : A}

/-- The regular function given by the ratio `b/a` on the chart `D₊(a)`. -/
noncomputable def coordinateRatio (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) :
    Γ(Proj 𝒜, basicOpen 𝒜 a) :=
  awayToSection 𝒜 a (Away.mk 𝒜 ha 1 b (by simpa using hb))

/-- The coordinate ratio is the section of the degree-zero homogeneous fraction. -/
theorem coordinateRatio_def (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) :
    coordinateRatio ha hb = awayToSection 𝒜 a (Away.mk 𝒜 ha 1 b (by simpa using hb)) :=
  (rfl)

@[simp]
theorem coordinateRatio_self (ha : a ∈ 𝒜 d) :
    coordinateRatio ha ha = 1 := by
  simp [coordinateRatio_def]

/-- The nonvanishing open of a homogeneous ratio is the overlap of the corresponding charts. -/
@[simp]
theorem basicOpen_coordinateRatio (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) :
    (Proj 𝒜).basicOpen (coordinateRatio ha hb) = basicOpen 𝒜 a ⊓ basicOpen 𝒜 b := by
  rw [coordinateRatio_def, basicOpen_awayToSection_mk, basicOpen_mul]

/-- Changing from the denominator `a` to the denominator `b` multiplies the two
ratios on the intersection of their charts. -/
theorem coordinateRatio_mul (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) (hc : c ∈ 𝒜 d) :
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      basicOpen 𝒜 a ⊓ basicOpen 𝒜 b ≤ basicOpen 𝒜 a)).op (coordinateRatio ha hb) *
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
        basicOpen 𝒜 a ⊓ basicOpen 𝒜 b ≤ basicOpen 𝒜 b)).op (coordinateRatio hb hc) =
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      basicOpen 𝒜 a ⊓ basicOpen 𝒜 b ≤ basicOpen 𝒜 a)).op (coordinateRatio ha hc) := by
  have hOpen : basicOpen 𝒜 (b * a) = basicOpen 𝒜 a ⊓ basicOpen 𝒜 b := by
    rw [basicOpen_mul, inf_comm]
  have hIso : IsIso (homOfLE hOpen.le) := by
    rw [Subsingleton.elim (homOfLE hOpen.le) (eqToIso hOpen).hom]
    infer_instance
  apply (ConcreteCategory.bijective_of_isIso
    ((Proj 𝒜).presheaf.map (homOfLE hOpen.le).op)).injective
  rw [map_mul]
  simp only [coordinateRatio_def, ← RingHom.comp_apply, ← RingHom.comp_assoc,
    Scheme.presheaf_map_homOfLE_comp]
  simp only [RingHom.comp_apply]
  have hLeft := ConcreteCategory.congr_hom
    (awayMap_awayToSection 𝒜 hb (mul_comm b a))
      (Away.mk 𝒜 ha 1 b (by simpa using hb))
  have hRight := ConcreteCategory.congr_hom
    (awayMap_awayToSection 𝒜 ha (rfl : b * a = b * a))
      (Away.mk 𝒜 hb 1 c (by simpa using hc))
  have hProduct := ConcreteCategory.congr_hom
    (awayMap_awayToSection 𝒜 hb (mul_comm b a))
      (Away.mk 𝒜 ha 1 c (by simpa using hc))
  simp only [ConcreteCategory.comp_apply] at hLeft hRight hProduct
  rw [← hLeft, ← hRight, ← hProduct, ← map_mul]
  exact congrArg (awayToSection 𝒜 (b * a))
    ((awayMap_mk_one_eq_mul 𝒜 hb ha _).trans (mul_comm _ _)).symm

/-- The pullbacks of homogeneous coordinate ratios satisfy the same multiplication law
on the intersection of the preimages of the two charts. -/
theorem app_coordinateRatio_mul {Y : Scheme.{u}} (e : Y ⟶ Proj 𝒜)
    (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) (hc : c ∈ 𝒜 d) :
    Y.presheaf.map (homOfLE (inf_le_left :
        e ⁻¹ᵁ basicOpen 𝒜 a ⊓ e ⁻¹ᵁ basicOpen 𝒜 b ≤ e ⁻¹ᵁ basicOpen 𝒜 a)).op
        (e.app (basicOpen 𝒜 a) (coordinateRatio ha hb)) *
      Y.presheaf.map (homOfLE (inf_le_right :
        e ⁻¹ᵁ basicOpen 𝒜 a ⊓ e ⁻¹ᵁ basicOpen 𝒜 b ≤ e ⁻¹ᵁ basicOpen 𝒜 b)).op
        (e.app (basicOpen 𝒜 b) (coordinateRatio hb hc)) =
    Y.presheaf.map (homOfLE (inf_le_left :
        e ⁻¹ᵁ basicOpen 𝒜 a ⊓ e ⁻¹ᵁ basicOpen 𝒜 b ≤ e ⁻¹ᵁ basicOpen 𝒜 a)).op
      (e.app (basicOpen 𝒜 a) (coordinateRatio ha hc)) := by
  let D := basicOpen 𝒜 a
  let E := basicOpen 𝒜 b
  have restrict_app {V W : (Proj 𝒜).Opens} (h : W ≤ V) (t : Γ(Proj 𝒜, V)) :
      Y.presheaf.map (homOfLE (e.preimage_mono h)).op (e.app V t) =
        e.app W ((Proj 𝒜).presheaf.map (homOfLE h).op t) :=
    (ConcreteCategory.congr_hom (e.naturality (homOfLE h).op) t).symm
  have h := congrArg (e.app (D ⊓ E)) (coordinateRatio_mul ha hb hc)
  rw [map_mul, ← restrict_app, ← restrict_app, ← restrict_app] at h
  have hT : e ⁻¹ᵁ D ⊓ e ⁻¹ᵁ E ≤ e ⁻¹ᵁ (D ⊓ E) := e.preimage_inf.ge
  have hre := congrArg (Y.presheaf.map (homOfLE hT).op) h
  simp only [map_mul, ← RingHom.comp_apply, ← RingHom.comp_assoc,
    Scheme.presheaf_map_homOfLE_comp] at hre
  simpa only [RingHom.comp_apply] using hre

end AlgebraicGeometry.Proj

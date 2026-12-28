/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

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
  rw [mul_comm]
  exact map_awayToSection_mk_mul_map_awayToSection_mk ha hb (by simpa using hb) (by simpa using hc)
    (by simpa using hc) inf_le_left inf_le_right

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
  have h := congrArg (e.app (basicOpen 𝒜 a ⊓ basicOpen 𝒜 b)) (coordinateRatio_mul ha hb hc)
  rw [map_mul, e.app_presheaf_map_apply, e.app_presheaf_map_apply, e.app_presheaf_map_apply] at h
  exact h

end AlgebraicGeometry.Proj

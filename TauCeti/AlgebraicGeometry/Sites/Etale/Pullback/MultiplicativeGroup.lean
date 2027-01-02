/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.MultiplicativeGroup
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Cohomology

/-!
# Pullback of étale cohomology with coefficients in `𝔾_m` and `μ_n`

Let `f : X ⟶ Y` be a morphism of schemes and `f⁻¹` the inverse image of abelian sheaves on the
small étale sites. The pullback of étale cohomology along `f` (`CategoryTheory.Sheaf.H.pullback`
for the exact functor `f⁻¹`) followed by the comparison maps `f⁻¹ 𝔾_(m,Y) ⟶ 𝔾_(m,X)` and
`f⁻¹ μ_(n,Y) ⟶ μ_(n,X)` (`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToGmEtale`,
`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToMuEtale`) is the pullback

`f^* : Hᵠ(Y_ét, 𝔾_m) → Hᵠ(X_ét, 𝔾_m)`, `f^* : Hᵠ(Y_ét, μ_n) → Hᵠ(X_ét, μ_n)`

(`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH`, `AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH`).
It is functorial in `f` (`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH_id_apply`,
`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH_comp_apply` and their `μ_n` versions), and it
commutes with the map induced by `μ_n ⊂ 𝔾_m`, with the maps `ζ ↦ ζ ^ m` and with the inclusions
between the sheaves of roots of unity of different orders
(`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH_map_muToGmEtale`,
`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_map_muPowEtale`,
`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_map_muInclEtale`).

## References

* [Stacks Project, Remark 21.14.4 (08J6)](https://stacks.math.columbia.edu/tag/08J6), for the
  identification `RΓ(X_ét, F) = RΓ(Y_ét, Rf_* F)`, through which the pullback of cohomology can also
  be described (`CategoryTheory.Sheaf.H.pullback_eq_unit_comp`).
-/

public noncomputable section

open CategoryTheory Sheaf

namespace AlgebraicGeometry.Scheme.Hom

universe u w₁ w₂ w₃

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

section Cohomology

variable [HasExt.{w₁} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]
  [HasExt.{w₂} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]

/-- The pullback `f^* : Hᵠ(Y_ét, 𝔾_m) → Hᵠ(X_ét, 𝔾_m)`: the pullback of cohomology along the
inverse image `f⁻¹`, followed by the comparison map `f⁻¹ 𝔾_m ⟶ 𝔾_m`. -/
def pullbackGmEtaleH (q : ℕ) : (GmEtale Y).H q →+ (GmEtale X).H q :=
  (H.map f.smallEtalePullbackToGmEtale q).comp (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
    (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
    (GmEtale Y) q)

/-- The pullback on `Hᵠ(−, 𝔾_m)` is the pullback along `f⁻¹` followed by the comparison map. -/
theorem pullbackGmEtaleH_apply (q : ℕ) (x : (GmEtale Y).H q) :
    f.pullbackGmEtaleH q x = H.map f.smallEtalePullbackToGmEtale q
      (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
        (GmEtale Y) q x) :=
  (rfl)

/-- The pullback `f^* : Hᵠ(Y_ét, μ_n) → Hᵠ(X_ét, μ_n)`: the pullback of cohomology along the
inverse image `f⁻¹`, followed by the comparison map `f⁻¹ μ_n ⟶ μ_n`. -/
def pullbackMuEtaleH (n q : ℕ) : (muEtale Y n).H q →+ (muEtale X n).H q :=
  (H.map (f.smallEtalePullbackToMuEtale n) q).comp
    (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
      (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
      (muEtale Y n) q)

/-- The pullback on `Hᵠ(−, μ_n)` is the pullback along `f⁻¹` followed by the comparison map. -/
theorem pullbackMuEtaleH_apply (n q : ℕ) (y : (muEtale Y n).H q) :
    f.pullbackMuEtaleH n q y = H.map (f.smallEtalePullbackToMuEtale n) q
      (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
        (muEtale Y n) q y) :=
  (rfl)

/-- In every degree, the pullback commutes with the maps induced by the inclusions
`μ_n ⟶ 𝔾_m`. -/
@[simp]
theorem pullbackGmEtaleH_map_muToGmEtale (n q : ℕ) (y : (muEtale Y n).H q) :
    f.pullbackGmEtaleH q (H.map (muToGmEtale Y n) q y) =
      H.map (muToGmEtale X n) q (f.pullbackMuEtaleH n q y) :=
  H.map_pullback_map _ _ _ _ _ _ (f.smallEtalePullbackToMuEtale_comp_muToGmEtale n).symm y

/-- In every degree, the pullback commutes with the maps `ζ ↦ ζ ^ m` from `μ_k` to `μ_n`, for
`k ∣ m * n`. -/
@[simp]
theorem pullbackMuEtaleH_map_muPowEtale {k n : ℕ} (m : ℕ) (h : k ∣ m * n) (q : ℕ)
    (y : (muEtale Y k).H q) :
    f.pullbackMuEtaleH n q (H.map (muPowEtale Y m h) q y) =
      H.map (muPowEtale X m h) q (f.pullbackMuEtaleH k q y) :=
  H.map_pullback_map _ _ _ _ _ _ (f.map_muPowEtale_comp_smallEtalePullbackToMuEtale m h) y

/-- In every degree, the pullback commutes with the inclusions `μ_n ⟶ μ_k`, for `n ∣ k`. -/
@[simp]
theorem pullbackMuEtaleH_map_muInclEtale {k n : ℕ} (h : n ∣ k) (q : ℕ)
    (y : (muEtale Y n).H q) :
    f.pullbackMuEtaleH k q (H.map (muInclEtale Y h) q y) =
      H.map (muInclEtale X h) q (f.pullbackMuEtaleH n q y) := by
  simpa only [muPowEtale_one] using
    f.pullbackMuEtaleH_map_muPowEtale 1 (h.trans (one_mul k).symm.dvd) q y

end Cohomology

section Functoriality

variable (X) [HasExt.{w₁} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- **Pullback along the identity on `Hᵠ(−, 𝔾_m)`.** -/
@[simp]
theorem pullbackGmEtaleH_id_apply (q : ℕ) (x : (GmEtale X).H q) :
    pullbackGmEtaleH (𝟙 X) q x = x := by
  rw [pullbackGmEtaleH_apply, smallEtalePullbackToGmEtale_id]
  exact H.map_sheafPullbackId'_hom_app_pullback (smallEtaleBaseChangeId X) _ q x

/-- **Pullback along the identity on `Hᵠ(−, μ_n)`.** -/
@[simp]
theorem pullbackMuEtaleH_id_apply (n q : ℕ) (y : (muEtale X n).H q) :
    pullbackMuEtaleH (𝟙 X) n q y = y := by
  rw [pullbackMuEtaleH_apply, smallEtalePullbackToMuEtale_id]
  exact H.map_sheafPullbackId'_hom_app_pullback (smallEtaleBaseChangeId X) _ q y

variable {X} (g : Y ⟶ Z) [HasExt.{w₂} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w₃} (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u})]

/-- **Pullback along a composite on `Hᵠ(−, 𝔾_m)`.** -/
theorem pullbackGmEtaleH_comp_apply (q : ℕ) (x : (GmEtale Z).H q) :
    (f ≫ g).pullbackGmEtaleH q x = f.pullbackGmEtaleH q (g.pullbackGmEtaleH q x) := by
  rw [pullbackGmEtaleH_apply, pullbackGmEtaleH_apply, pullbackGmEtaleH_apply,
    ← smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToGmEtale, H.map_comp_apply,
    H.map_comp_apply, map_smallEtalePullbackComp_hom_app_pullback, H.pullback_naturality]

/-- **Pullback along a composite on `Hᵠ(−, μ_n)`.** -/
theorem pullbackMuEtaleH_comp_apply (n q : ℕ) (y : (muEtale Z n).H q) :
    (f ≫ g).pullbackMuEtaleH n q y = f.pullbackMuEtaleH n q (g.pullbackMuEtaleH n q y) := by
  rw [pullbackMuEtaleH_apply, pullbackMuEtaleH_apply, pullbackMuEtaleH_apply,
    ← smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToMuEtale, H.map_comp_apply,
    H.map_comp_apply, map_smallEtalePullbackComp_hom_app_pullback, H.pullback_naturality]

end Functoriality

end AlgebraicGeometry.Scheme.Hom

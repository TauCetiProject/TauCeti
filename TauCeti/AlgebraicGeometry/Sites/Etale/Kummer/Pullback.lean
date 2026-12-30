/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.Kummer.Transition
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Pullback of the étale Kummer sequence

Let `f : X ⟶ Y` be a morphism of schemes and `f⁻¹` the inverse image of abelian sheaves on the
small étale sites. Pulling a unit back along the projection `V ×_Y X ⟶ V` defines the map
`𝔾_(m,Y) ⟶ f_* 𝔾_(m,X)` (`AlgebraicGeometry.Scheme.Hom.gmEtaleRestrict`); its adjoint is the
comparison map `f⁻¹ 𝔾_(m,Y) ⟶ 𝔾_(m,X)`
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToGmEtale`). It commutes with the power maps, so
it restricts to the comparison map `f⁻¹ μ_(n,Y) ⟶ μ_(n,X)` on the kernels
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToMuEtale`), for every `n`. The pullback of
étale cohomology along `f` (`CategoryTheory.Sheaf.H.pullback` for the exact functor `f⁻¹`)
followed by these comparison maps is the pullback

`f^* : Hᵠ(Y_ét, 𝔾_m) → Hᵠ(X_ét, 𝔾_m)`, `f^* : Hᵠ(Y_ét, μ_n) → Hᵠ(X_ét, μ_n)`

(`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH`, `AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH`).

The comparison maps form a morphism from the inverse image of the Kummer sequence
`0 → μ_n → 𝔾_m → 𝔾_m → 0` of `Y` to the Kummer sequence of `X`. Hence, for `n` invertible on `Y`,
`f^*` commutes in every degree with the Kummer connecting maps
(`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_δ`), and with the map induced by `μ_n ⊂ 𝔾_m`
(`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH_map_muToGmEtale`), so with the last map
`H²(−, μ_n) → H²(−, 𝔾_m)[n]` of the second Kummer sequence
(`AlgebraicGeometry.Scheme.Hom.coe_etaleBrauerKummerProj_pullbackMuEtaleH`). On first Chern
classes, `f^* c₁(L)` is the Kummer boundary of the pullback of the Hilbert 90 class of `L`
(`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_etaleFirstChernClass`). The pullback also commutes
with the maps `ζ ↦ ζ ^ m` and the inclusions between the sheaves of roots of unity of different
orders (`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_map_muPowEtale`,
`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_map_muInclEtale`), so with the transition maps of
the `ℓ`-adic Kummer tower.

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK), for the
  Kummer sequence.
* [Stacks Project, Remark 21.14.4 (08J6)](https://stacks.math.columbia.edu/tag/08J6), for the
  pullback of cohomology along a morphism of sites.
-/

public noncomputable section

open CategoryTheory Limits Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u w₁ w₂

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section Sheaves

/-- The comparison map `f⁻¹ 𝔾_(m,Y) ⟶ 𝔾_(m,X)` on the small étale site of `X`: the adjoint of the
restriction of units `𝔾_(m,Y) ⟶ f_* 𝔾_(m,X)`. -/
def smallEtalePullbackToGmEtale :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (GmEtale Y) ⟶ GmEtale X :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _).symm f.gmEtaleRestrict

/-- The comparison map for `𝔾_m` is adjoint to the restriction of units: the unit of
`f⁻¹ ⊣ f_*` followed by its direct image is `gmEtaleRestrict`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_map_smallEtalePullbackToGmEtale :
    (f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app (GmEtale Y) ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map f.smallEtalePullbackToGmEtale =
      f.gmEtaleRestrict :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

/-- The comparison map for `𝔾_m` commutes with the `m`-th power maps. -/
@[reassoc]
theorem map_powHomEtale_comp_smallEtalePullbackToGmEtale (m : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (powHomEtale Y m) ≫
        f.smallEtalePullbackToGmEtale =
      f.smallEtalePullbackToGmEtale ≫ powHomEtale X m := by
  rw [powHomEtale_eq_nsmul_id, powHomEtale_eq_nsmul_id, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

/-- The comparison map `f⁻¹ μ_(n,Y) ⟶ μ_(n,X)` on the small étale site of `X`: the restriction of
the comparison map for `𝔾_m` to the kernels of the `n`-th power maps. -/
def smallEtalePullbackToMuEtale (n : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (muEtale Y n) ⟶ muEtale X n :=
  (isLimitMuEtaleKernelFork X n).lift
    (KernelFork.ofι ((f.smallEtalePullback AddCommGrpCat.{u}).map (muToGmEtale Y n) ≫
      f.smallEtalePullbackToGmEtale) (by
        rw [Category.assoc, ← map_powHomEtale_comp_smallEtalePullbackToGmEtale,
          ← Functor.map_comp_assoc, muToGmEtale_comp_powHomEtale, Functor.map_zero,
          zero_comp]))

/-- The comparison maps for `μ_n` and `𝔾_m` are compatible with the inclusions `μ_n ⟶ 𝔾_m`. -/
@[reassoc (attr := simp)]
theorem smallEtalePullbackToMuEtale_comp_muToGmEtale (n : ℕ) :
    f.smallEtalePullbackToMuEtale n ≫ muToGmEtale X n =
      (f.smallEtalePullback AddCommGrpCat.{u}).map (muToGmEtale Y n) ≫
        f.smallEtalePullbackToGmEtale :=
  Fork.IsLimit.lift_ι _

/-- The comparison maps for `μ_k` and `μ_n` commute with the maps `ζ ↦ ζ ^ m`, for
`k ∣ m * n`. -/
@[reassoc]
theorem map_muPowEtale_comp_smallEtalePullbackToMuEtale {k n : ℕ} (m : ℕ) (h : k ∣ m * n) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (muPowEtale Y m h) ≫
        f.smallEtalePullbackToMuEtale n =
      f.smallEtalePullbackToMuEtale k ≫ muPowEtale X m h := by
  apply muEtale_hom_ext
  simp only [Category.assoc, smallEtalePullbackToMuEtale_comp_muToGmEtale,
    muPowEtale_comp_muToGmEtale, smallEtalePullbackToMuEtale_comp_muToGmEtale_assoc,
    ← map_powHomEtale_comp_smallEtalePullbackToGmEtale, ← Functor.map_comp_assoc]

/-- The comparison maps for `μ_n` and `μ_k` commute with the inclusions `μ_n ⟶ μ_k`, for
`n ∣ k`. -/
@[reassoc]
theorem map_muInclEtale_comp_smallEtalePullbackToMuEtale {k n : ℕ} (h : n ∣ k) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (muInclEtale Y h) ≫
        f.smallEtalePullbackToMuEtale k =
      f.smallEtalePullbackToMuEtale n ≫ muInclEtale X h := by
  apply muEtale_hom_ext
  simp only [Category.assoc, smallEtalePullbackToMuEtale_comp_muToGmEtale,
    muInclEtale_comp_muToGmEtale, ← Functor.map_comp_assoc]

end Sheaves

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
      H.map (muToGmEtale X n) q (f.pullbackMuEtaleH n q y) := by
  rw [pullbackGmEtaleH_apply, pullbackMuEtaleH_apply, H.pullback_naturality, ← H.map_comp_apply,
    ← H.map_comp_apply, smallEtalePullbackToMuEtale_comp_muToGmEtale]

/-- **Naturality of the Kummer connecting maps.** For `n` invertible on `Y`, in every degree the
pullback commutes with the connecting maps `Hᵠ(−, 𝔾_m) → Hᵠ⁺¹(−, μ_n)` of the Kummer sequences
of `Y` and `X`. -/
theorem pullbackMuEtaleH_δ {n : ℕ} (hn : IsUnit (n : Γ(Y, ⊤))) (q : ℕ) (x : (GmEtale Y).H q) :
    f.pullbackMuEtaleH n (q + 1)
        (H.δ (shortExact_muToGmEtale_powHomEtale Y hn) q (q + 1) rfl x) =
      H.δ (shortExact_muToGmEtale_powHomEtale X (by simpa using hn.map f.appTop.hom)) q (q + 1)
        rfl (f.pullbackGmEtaleH q x) := by
  rw [pullbackMuEtaleH_apply, pullbackGmEtaleH_apply]
  -- The comparison maps form a morphism from the inverse image of the Kummer sequence of `Y` to
  -- the Kummer sequence of `X`.
  let φ : (ShortComplex.mk (muToGmEtale Y n) (powHomEtale Y n)
        (muToGmEtale_comp_powHomEtale Y n)).map (f.smallEtalePullback AddCommGrpCat.{u}) ⟶
      ShortComplex.mk (muToGmEtale X n) (powHomEtale X n) (muToGmEtale_comp_powHomEtale X n) :=
    { τ₁ := f.smallEtalePullbackToMuEtale n
      τ₂ := f.smallEtalePullbackToGmEtale
      τ₃ := f.smallEtalePullbackToGmEtale
      comm₁₂ := f.smallEtalePullbackToMuEtale_comp_muToGmEtale n
      comm₂₃ := (f.map_powHomEtale_comp_smallEtalePullbackToGmEtale n).symm }
  exact H.map_pullback_δ (f.smallEtalePullback AddCommGrpCat.{u})
    (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
    (shortExact_muToGmEtale_powHomEtale Y hn) _ φ q (q + 1) rfl x

/-- In every degree, the pullback commutes with the maps `ζ ↦ ζ ^ m` from `μ_k` to `μ_n`, for
`k ∣ m * n`. -/
@[simp]
theorem pullbackMuEtaleH_map_muPowEtale {k n : ℕ} (m : ℕ) (h : k ∣ m * n) (q : ℕ)
    (y : (muEtale Y k).H q) :
    f.pullbackMuEtaleH n q (H.map (muPowEtale Y m h) q y) =
      H.map (muPowEtale X m h) q (f.pullbackMuEtaleH k q y) := by
  rw [pullbackMuEtaleH_apply, pullbackMuEtaleH_apply, H.pullback_naturality, ← H.map_comp_apply,
    ← H.map_comp_apply, map_muPowEtale_comp_smallEtalePullbackToMuEtale]

/-- In every degree, the pullback commutes with the inclusions `μ_n ⟶ μ_k`, for `n ∣ k`. -/
@[simp]
theorem pullbackMuEtaleH_map_muInclEtale {k n : ℕ} (h : n ∣ k) (q : ℕ)
    (y : (muEtale Y n).H q) :
    f.pullbackMuEtaleH k q (H.map (muInclEtale Y h) q y) =
      H.map (muInclEtale X h) q (f.pullbackMuEtaleH n q y) := by
  rw [pullbackMuEtaleH_apply, pullbackMuEtaleH_apply, H.pullback_naturality, ← H.map_comp_apply,
    ← H.map_comp_apply, map_muInclEtale_comp_smallEtalePullbackToMuEtale]

/-- On the second Kummer sequence, the pullback commutes with the maps
`H²(−, μ_n) → H²(−, 𝔾_m)[n]` induced by `μ_n ⊂ 𝔾_m`. -/
theorem coe_etaleBrauerKummerProj_pullbackMuEtaleH (n : ℕ) (y : (muEtale Y n).H 2) :
    (etaleBrauerKummerProj X n (.ofAdd (f.pullbackMuEtaleH n 2 y)) :
        Multiplicative ((GmEtale X).H 2)) =
      .ofAdd (f.pullbackGmEtaleH 2
        (etaleBrauerKummerProj Y n (.ofAdd y) : Multiplicative ((GmEtale Y).H 2)).toAdd) := by
  simp only [coe_etaleBrauerKummerProj, toAdd_ofAdd, pullbackGmEtaleH_map_muToGmEtale]

end Cohomology

/-- **Pullback of first Chern classes.** For `n` invertible on `Y` and a line bundle `L` on `Y`,
the pullback of `c₁(L) ∈ H²(Y_ét, μ_n)` is the Kummer boundary of the pullback to
`H¹(X_ét, 𝔾_m)` of the Hilbert 90 class of `L`. -/
theorem pullbackMuEtaleH_etaleFirstChernClass {n : ℕ} (hn : IsUnit (n : Γ(Y, ⊤)))
    (L : LineBundleClass Y) :
    f.pullbackMuEtaleH n 2 (etaleFirstChernClass Y hn L).toAdd =
      H.δ (shortExact_muToGmEtale_powHomEtale X (by simpa using hn.map f.appTop.hom)) 1 2 rfl
        (f.pullbackGmEtaleH 1 (Y.hilbert90 L).toAdd) := by
  rw [etaleFirstChernClass_apply, toAdd_ofAdd]
  exact f.pullbackMuEtaleH_δ hn 1 _

end AlgebraicGeometry.Scheme.Hom

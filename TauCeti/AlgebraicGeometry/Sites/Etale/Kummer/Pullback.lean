/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Kummer.Brauer
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.MultiplicativeGroup

/-!
# Pullback of the étale Kummer sequence

Let `f : X ⟶ Y` be a morphism of schemes. The comparison maps `f⁻¹ 𝔾_(m,Y) ⟶ 𝔾_(m,X)` and
`f⁻¹ μ_(n,Y) ⟶ μ_(n,X)` (`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToGmEtale`,
`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToMuEtale`) form a morphism from the inverse image
of the Kummer sequence `0 → μ_n → 𝔾_m → 𝔾_m → 0` of `Y` to the Kummer sequence of `X`. Hence, for
`n` invertible on `Y`, the pullbacks `f^*` on `Hᵠ(−, 𝔾_m)` and `Hᵠ(−, μ_n)`
(`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH`, `AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH`)
commute in every degree with the Kummer connecting maps
(`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_δ`), and with the last map
`H²(−, μ_n) → H²(−, 𝔾_m)[n]` of the second Kummer sequence
(`AlgebraicGeometry.Scheme.Hom.coe_etaleBrauerKummerProj_pullbackMuEtaleH`). On first Chern
classes, `f^* c₁(L)` is the Kummer boundary of the pullback of the Hilbert 90 class of `L`
(`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_etaleFirstChernClass`).

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK), for the
  Kummer sequence.
* [Stacks Project, Remark 21.14.4 (08J6)](https://stacks.math.columbia.edu/tag/08J6), for the
  identification `RΓ(X_ét, F) = RΓ(Y_ét, Rf_* F)`, through which the pullback of cohomology can also
  be described (`CategoryTheory.Sheaf.H.pullback_eq_unit_comp`).
-/

public noncomputable section

open CategoryTheory Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u w₁ w₂

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section Cohomology

variable [HasExt.{w₁} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]
  [HasExt.{w₂} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]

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

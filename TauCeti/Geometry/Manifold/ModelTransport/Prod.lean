/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd

/-!
# Laws of the Euclidean product charts

`TauCeti.prodEuclideanChartedSpace` charts a product `M × N` of manifolds modelled on `𝕜ⁿ` and `𝕜ᵐ`
on the single Euclidean space `𝕜ⁿ⁺ᵐ`. This file proves that this model transport is compatible
with the structural maps of products: each is a `C^r` diffeomorphism between the Euclidean product
atlases.

* Block permutation: `TauCeti.prodEuclideanComm r : M × N ≃ N × M`, modelled on `𝕜ⁿ⁺ᵐ` and `𝕜ᵐ⁺ⁿ`.
* Associativity: `TauCeti.prodEuclideanAssoc r : (M × N) × P ≃ M × (N × P)`, modelled on
  `𝕜⁽ⁿ⁺ᵐ⁾⁺ᵏ` and `𝕜ⁿ⁺⁽ᵐ⁺ᵏ⁾`.
* Identity: `TauCeti.prodEuclideanUnique r : M × O ≃ M` for a one-point space `O` charted on `𝕜⁰`.

Each is the corresponding diffeomorphism of Mathlib's product manifolds (`Diffeomorph.prodComm`,
`Diffeomorph.prodAssoc`), conjugated by the identity diffeomorphisms
`TauCeti.prodEuclideanDiffeomorph` between the Euclidean and the native product atlases, so its
underlying map is `Prod.swap`, `Equiv.prodAssoc` or `Prod.fst`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m k : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace 𝕜 (Fin k)) P]

attribute [local instance] prodEuclideanChartedSpace

/-- The product of two diffeomorphisms, with independent models on all four sides (Mathlib's
`Diffeomorph.prodCongr` keeps the model vector space of the second factor). -/
private def prodCongr' {E E' F F' H H' G G' M' N' X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G] [TopologicalSpace G']
    {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
    {J' : ModelWithCorners 𝕜 F' G'} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace Y] [ChartedSpace G Y]
    [TopologicalSpace N'] [ChartedSpace G' N'] {r : ℕ∞ω}
    (h₁ : X ≃ₘ^r⟮I, I'⟯ M') (h₂ : Y ≃ₘ^r⟮J, J'⟯ N') :
    (X × Y) ≃ₘ^r⟮I.prod J, I'.prod J'⟯ M' × N' where
  contMDiff_toFun := (h₁.contMDiff.comp contMDiff_fst).prodMk (h₂.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    (h₁.symm.contMDiff.comp contMDiff_fst).prodMk (h₂.symm.contMDiff.comp contMDiff_snd)
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv

private theorem coe_prodCongr' {E E' F F' H H' G G' M' N' X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G] [TopologicalSpace G']
    {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
    {J' : ModelWithCorners 𝕜 F' G'} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace Y] [ChartedSpace G Y]
    [TopologicalSpace N'] [ChartedSpace G' N'] {r : ℕ∞ω}
    (h₁ : X ≃ₘ^r⟮I, I'⟯ M') (h₂ : Y ≃ₘ^r⟮J, J'⟯ N') : ⇑(prodCongr' h₁ h₂) = Prod.map h₁ h₂ :=
  rfl

/-- **Block permutation of the Euclidean product charts.** The swap `M × N → N × M` is a `C^r`
diffeomorphism from the Euclidean product atlas on `𝕜ⁿ⁺ᵐ` to the one on `𝕜ᵐ⁺ⁿ`. -/
noncomputable def prodEuclideanComm (r : ℕ∞ω) :
    (M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (m + n)))⟯
      (N × M) :=
  ((prodEuclideanDiffeomorph r).trans (Diffeomorph.prodComm _ _ M N r)).trans
    (prodEuclideanDiffeomorph r).symm

@[simp]
theorem coe_prodEuclideanComm (r : ℕ∞ω) :
    ⇑(prodEuclideanComm (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r) = Prod.swap := by
  simp [prodEuclideanComm, Diffeomorph.coe_trans]

/-- The inverse of the block permutation is the block permutation of the swapped product. -/
@[simp]
theorem prodEuclideanComm_symm (r : ℕ∞ω) :
    (prodEuclideanComm (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).symm =
      prodEuclideanComm r :=
  Diffeomorph.ext fun _ ↦ rfl

/-- The reassociation of a triple product of native product manifolds, with independent models
(Mathlib's `Diffeomorph.prodAssoc` uses one model vector space for the last two factors). -/
private def prodAssoc' (M N P : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace 𝕜 (Fin k)) P] (r : ℕ∞ω) :
    ((M × N) × P) ≃ₘ^r⟮(𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)),
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod (𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)).prod
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)))⟯ (M × (N × P)) where
  toEquiv := Equiv.prodAssoc M N P
  contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd)

private theorem coe_prodAssoc' (r : ℕ∞ω) :
    ⇑(prodAssoc' (𝕜 := 𝕜) (n := n) (m := m) (k := k) M N P r) = Equiv.prodAssoc M N P :=
  rfl

/-- **Associativity of the Euclidean product charts.** The reassociation
`(M × N) × P → M × (N × P)` is a `C^r` diffeomorphism from the Euclidean product atlas on
`𝕜⁽ⁿ⁺ᵐ⁾⁺ᵏ` to the one on `𝕜ⁿ⁺⁽ᵐ⁺ᵏ⁾`. -/
noncomputable def prodEuclideanAssoc (r : ℕ∞ω) :
    ((M × N) × P) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m + k))),
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + (m + k))))⟯ (M × (N × P)) :=
  ((((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n + m) (m := k) (M := M × N) (N := P) r).trans
    ((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).prodCongr
      (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)) P r))).trans
      (prodAssoc' (𝕜 := 𝕜) (n := n) (m := m) (k := k) M N P r)).trans
        (prodCongr' (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) M r)
          (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := m) (m := k) (M := N) (N := P) r).symm)).trans
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m + k) (M := M) (N := N × P) r).symm

@[simp]
theorem coe_prodEuclideanAssoc (r : ℕ∞ω) :
    ⇑(prodEuclideanAssoc (𝕜 := 𝕜) (n := n) (m := m) (k := k) (M := M) (N := N) (P := P) r) =
      Equiv.prodAssoc M N P := by
  ext ⟨⟨x, y⟩, z⟩ <;>
    simp [prodEuclideanAssoc, Diffeomorph.coe_trans, Diffeomorph.coe_prodCongr, coe_prodCongr',
      coe_prodAssoc']

variable {O : Type*} [TopologicalSpace O] [ChartedSpace (EuclideanSpace 𝕜 (Fin 0)) O] [Unique O]

/-- **Identity law of the Euclidean product charts.** For a one-point space `O` charted on `𝕜⁰`,
the projection `M × O → M` is a `C^r` diffeomorphism from the Euclidean product atlas on `𝕜ⁿ⁺⁰`
to the atlas of `M`. -/
noncomputable def prodEuclideanUnique (r : ℕ∞ω) :
    (M × O) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + 0))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M :=
  (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := 0) (M := M) (N := O) r).trans
    { toEquiv := Equiv.prodUnique M O
      contMDiff_toFun := contMDiff_fst
      contMDiff_invFun := contMDiff_id.prodMk contMDiff_const }

@[simp]
theorem coe_prodEuclideanUnique (r : ℕ∞ω) :
    ⇑(prodEuclideanUnique (𝕜 := 𝕜) (n := n) (M := M) (O := O) r) = Prod.fst := by
  rw [prodEuclideanUnique, Diffeomorph.coe_trans, coe_prodEuclideanDiffeomorph]
  rfl

end TauCeti

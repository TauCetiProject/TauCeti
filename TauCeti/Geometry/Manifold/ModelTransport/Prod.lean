/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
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

Each is a native product diffeomorphism conjugated by the identity diffeomorphisms
`TauCeti.prodEuclideanDiffeomorph` between the Euclidean and the native product atlases: Mathlib's
`Diffeomorph.prodComm` for the swap, `Diffeomorph.prodAssocOfModels` for associativity (the three
factors have different models), and the projection `Equiv.prodUnique` for the identity law.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m k : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace 𝕜 (Fin k)) P]

attribute [local instance] prodEuclideanChartedSpace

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
  Diffeomorph.ext fun _ ↦ (prodEuclideanComm r).toEquiv.symm_apply_eq.2 (by simp)

/-- **Associativity of the Euclidean product charts.** The reassociation
`(M × N) × P → M × (N × P)` is a `C^r` diffeomorphism from the Euclidean product atlas on
`𝕜⁽ⁿ⁺ᵐ⁾⁺ᵏ` to the one on `𝕜ⁿ⁺⁽ᵐ⁺ᵏ⁾`. -/
noncomputable def prodEuclideanAssoc (r : ℕ∞ω) :
    ((M × N) × P) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m + k))),
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + (m + k))))⟯ (M × (N × P)) :=
  ((((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n + m) (m := k) (M := M × N) (N := P) r).trans
    ((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).prodCongrOfModels
      (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)) P r))).trans
      (Diffeomorph.prodAssocOfModels 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)) M N P r)).trans
        (Diffeomorph.prodCongrOfModels (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) M r)
          (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := m) (m := k) (M := N) (N := P) r).symm)).trans
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m + k) (M := M) (N := N × P) r).symm

@[simp]
theorem coe_prodEuclideanAssoc (r : ℕ∞ω) :
    ⇑(prodEuclideanAssoc (𝕜 := 𝕜) (n := n) (m := m) (k := k) (M := M) (N := N) (P := P) r) =
      Equiv.prodAssoc M N P := by
  ext ⟨⟨x, y⟩, z⟩ <;>
    simp [prodEuclideanAssoc, Diffeomorph.coe_trans]

variable {O : Type*} [TopologicalSpace O] [ChartedSpace (EuclideanSpace 𝕜 (Fin 0)) O] [Unique O]

/-- The inverse of the reassociation is `(Equiv.prodAssoc M N P).symm`. -/
@[simp]
theorem coe_prodEuclideanAssoc_symm (r : ℕ∞ω) :
    ⇑(prodEuclideanAssoc (𝕜 := 𝕜) (n := n) (m := m) (k := k) (M := M) (N := N) (P := P) r).symm =
      (Equiv.prodAssoc M N P).symm := by
  funext x
  exact (prodEuclideanAssoc r).toEquiv.symm_apply_eq.2 (by simp)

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

/-- The inverse of the identity law is the inclusion `x ↦ (x, default)`. -/
@[simp]
theorem coe_prodEuclideanUnique_symm (r : ℕ∞ω) :
    ⇑(prodEuclideanUnique (𝕜 := 𝕜) (n := n) (M := M) (O := O) r).symm = fun x ↦ (x, default) := by
  funext x
  exact (prodEuclideanUnique r).toEquiv.symm_apply_eq.2 (by simp)

end TauCeti

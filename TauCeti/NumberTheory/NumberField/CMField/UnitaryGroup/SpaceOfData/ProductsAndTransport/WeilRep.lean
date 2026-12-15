/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.OrthogonalSum

/-!
# The adelic Weil representation on products of data and under transport

Let `E` be a CM field with Weil data `(j, α, υ)`. The product of data
(`TauCeti.WeilData.boxProd`) and the transport along a change of coordinates
(`TauCeti.WeilData.CoordChange.map`) intertwine the adelic Weil representations `ω_V`
(`TauCeti.WeilData.dataWeilRep`).

**Products.** Let `e : n₁ ⊕ n₂ ≃ n` be a bijection with `s ∘ e = s₁ ⊔ s₂`. If `g ∈ G(s)` is the
block-diagonal element `diag(g₁, g₂)` reindexed along `e`, then it acts on the two parts separately
(`TauCeti.adelicUnitaryGroup.smul_adelicSplitEquiv_of_blocks`) and `Δ(g) = Δ(g₁) Δ(g₂)`
(`TauCeti.WeilData.weilMultiplier_eq_mul_of_blocks`), so
`ω_V(g)(f₁ ⊠ f₂) = ω_{V₁}(g₁) f₁ ⊠ ω_{V₂}(g₂) f₂`.

**Transport.** Let `φ` be a change of coordinates with twist `σ`. If `φ(g x) = g₁ φ(x)` for all
`x` and `σ(Δ(g₁)) = c Δ(g)`, then `D_φ(ω(g₁) f) = c ω(g) D_φ(f)`.

## Main results

* `TauCeti.WeilData.dataWeilRep_boxProd`, `TauCeti.WeilData.CoordChange.map_dataWeilRep`: the
  adelic Weil representation on products of data and under transport.

## Attribution

Ported from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, revision bc0e48a9c6, Apache 2.0), file
`src/Lib/Weil/Construction/ProductsAndTransport.lean` (`New.Space.omega_boxProd`,
`New.CoordChange.map_omega`). That repository descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). Here both laws
are the abstract `TauCeti.HeisenbergDatum.OrthogonalSum.weilRep_tmul` and
`TauCeti.ReproducingModel.transport_weilRep`.
-/

public section

open NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₁ n₂ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **`ω_V` on products of data**: if `g ∈ G(s)` is the block-diagonal element `diag(g₁, g₂)`
reindexed along a splitting `e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = s₁ ⊔ s₂`, then
`ω_V(g)(f₁ ⊠ f₂) = ω_{V₁}(g₁) f₁ ⊠ ω_{V₂}(g₂) f₂`. -/
theorem dataWeilRep_boxProd {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₂)
    {g : adelicUnitaryGroup E s} {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂}
    (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
        (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)))
    (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.dataWeilRep s h₄ h₇ g (W.boxProd hs f₁ f₂) =
      W.boxProd hs (W.dataWeilRep s₁ h₄ h₇ g₁ f₁) (W.dataWeilRep s₂ h₄ h₇ g₂ f₂) := by
  rw [dataWeilRep_eq, dataWeilRep_eq, dataWeilRep_eq, boxProd_eq]
  exact (W.splitOrthogonalSum hs).weilRep_tmul f₁ f₂ (W.adelicMultiplier s)
    (W.adelicMultiplier s₁) (W.adelicMultiplier s₂) _ _ _
    (by simp only [adelicMultiplier_apply]; exact W.weilMultiplier_eq_mul_of_blocks hs hg)
    (fun x ↦ by
      rw [splitOrthogonalSum_equiv]
      exact adelicUnitaryGroup.smul_adelicSplitEquiv_of_blocks hg x)

/-- **`ω_V` under transport**: for a change of coordinates `φ` with twist `σ`, if
`φ(g x) = g₁ φ(x)` for all `x` and `σ(Δ(g₁)) = c Δ(g)`, then `D_φ(ω(g₁) f) = c ω(g) D_φ(f)`. -/
theorem CoordChange.map_dataWeilRep [DecidableEq (InfinitePlace E)] {σ : ℂ →+* ℂ}
    [RingHomIsometric σ] (D : W.CoordChange s s₁ σ) {g : adelicUnitaryGroup E s}
    {g₁ : adelicUnitaryGroup E s₁} (hφ : ∀ x, D.equiv (g • x) = g₁ • D.equiv x) {c : ℂ}
    (hc : σ (W.weilMultiplier g₁) = c * W.weilMultiplier g) (f : W.spaceOfData s₁) :
    D.map (W.dataWeilRep s₁ h₄ h₇ g₁ f) = c • W.dataWeilRep s h₄ h₇ g (D.map f) := by
  rw [dataWeilRep_eq, dataWeilRep_eq, CoordChange.map_eq]
  exact ReproducingModel.transport_weilRep D.map_adelicHeisenbergDatum_equiv D.adelicVacuum_equiv
    (W.adelicMultiplier s₁) (W.adelicMultiplier s) g₁ g (fun x ↦ (hφ x).symm) _ _
    (by simpa only [adelicMultiplier_apply] using hc) f

end WeilData

end TauCeti

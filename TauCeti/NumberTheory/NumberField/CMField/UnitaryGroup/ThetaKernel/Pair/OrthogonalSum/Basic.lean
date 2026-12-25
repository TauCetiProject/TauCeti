/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Hom
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Products
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep

/-!
# Theta kernels of orthogonal sums

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, with Weil
data, and let `S` and `T` be hermitian spaces with adelic frames of signs `s` on `n` and `s'` on
`n'`. When one of the two spaces is an orthogonal sum, the theta kernel of the pair is the product
of the theta kernels of the summands with the other space, up to a constant of modulus one.

**Target.** Let `e : n₁ ⊕ n₂ ≃ n'` split the coordinates of `T` compatibly with the signs, and let
`h` be the block-diagonal point `diag(h₁, h₂)`, reindexed along `e`. Then
`θ_{a, b b'}[Ψ₁ ⊗ Ψ₂, P₁ P₂](g, h) = c · θ¹_{a,b}[Ψ₁, P₁](g, h₁) · θ²_{a,b'}[Ψ₂, P₂](g, h₂)`, where
`(Ψ₁ ⊗ Ψ₂)(r) = Ψ₁(r₁) Ψ₂(r₂)` for the two blocks of rows `r₁`, `r₂` of `r`, and the variables of
`P₁` and `P₂` are those of the two blocks of rows.

**Source.** Let `e : n₁ ⊕ n₂ ≃ n` split the coordinates of `S` and let `g` be `diag(g₁, g₂)`,
reindexed along `e`. Then
`θ_{a a', b}[Ψ₁ ⊗ Ψ₂, P₁ P₂](g, h) = c · θ¹_{a,b}[Ψ₁, P₁](g₁, h) · θ²_{a',b}[Ψ₂, P₂](g₂, h)`, now
with blocks of columns.

The linear forms `θ`, `θ¹`, `θ²` are parameters, as in `TauCeti.WeilData.pairTheta`, and `c` is the
constant with `θ(f₁ ⊠ f₂) = c · θ¹(f₁) · θ²(f₂)`. For theta functionals of the spaces of maps such a
`c` exists and has modulus one as soon as the frame of the split space is block diagonal along `e`,
in particular for the orthogonal sums `TauCeti.FramedHermitianSpace.sum`.

## Main results

* `TauCeti.WeilData.pairWeilRep_boxProd_of_target_blocks`,
  `TauCeti.WeilData.pairWeilRep_boxProd_of_source_blocks`: the Weil operators of block-diagonal
  points act factorwise on products of data.
* `TauCeti.WeilData.pairTheta_boxProd_of_target_blocks`,
  `TauCeti.WeilData.pairTheta_boxProd_of_source_blocks`,
  `TauCeti.WeilData.modKernel_of_target_blocks`, `TauCeti.WeilData.modKernel_of_source_blocks`: the
  product formulas for the theta kernel and for the kernel modulo an ideal, for arbitrary linear
  forms that factor over products of data.
* `TauCeti.WeilData.exists_norm_eq_one_modKernel_of_target_blocks`,
  `TauCeti.WeilData.exists_norm_eq_one_modKernel_of_source_blocks`: the product formulas for theta
  functionals, with a constant of modulus one.
* `TauCeti.WeilData.exists_norm_eq_one_modKernel_sum_mul_of_source_blocks`: the product formula
  for a finite sum of products of polynomials, read as one kernel of the first summand with a
  polynomial weighted by kernels of the second.
* `TauCeti.WeilData.exists_norm_eq_one_modKernel_sum_right`,
  `TauCeti.WeilData.exists_norm_eq_one_modKernel_sum_left`: the cases of the orthogonal sums
  `T ⊕ T'` and `S ⊕ S'`.

## Attribution

Ported from `New.modKernel_block_right`, `New.modKernel_sum_right` and `New.modKernel_sum_left` in
`src/Lib/Weil/DualPair/KernelLaws.lean`, and from `New.theta_boxProd_target`,
`New.theta_boxProd_source`, `New.pairWeil_boxProd_target` and `New.pairWeil_boxProd_source` in
`src/Lib/Weil/DualPair/FiniteAction.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the theta functionals are fixed by the
spaces and the constant is `1`; here they are arbitrary. The splitting of the source along an
arbitrary bijection is added here.
`TauCeti.WeilData.exists_norm_eq_one_modKernel_sum_mul_of_source_blocks` is adapted from the use of
`New.modKernel_sum_left` over the sum of `leftSideSeries` coordinates in
`New.Data.stdClassSum_thirdExchangeKernel_productDatum`, in
`src/New/OneLift/ComparisonOperator/ThreeExchanges.lean` of the same repository and commit.

The product laws follow the compatibility of the splittings of the Weil representation with
orthogonal sums in M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*,
J. Amer. Math. Soc. 9 (1996), §1.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ}
  {s₂ : n₂ → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-! ### Splitting the target -/

section Target

variable {e : n₁ ⊕ n₂ ≃ n'} (hs : s' ∘ e = Sum.elim s₁ s₂) (a b b' : normOneAutomorphicCharacters E)
  (g : adelicUnitaryGroup E s) {h : adelicUnitaryGroup E s'} {h₁ : adelicUnitaryGroup E s₁}
  {h₂ : adelicUnitaryGroup E s₂}
  (hh : (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) =
    reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (h₁, h₂)))

include hh in
/-- **Block-diagonal points of the target act factorwise**: if `h` is `diag(h₁, h₂)` reindexed along
a splitting `e` of the coordinates of the target, then
`ω_{a, b b'}(g, h)(f₁ ⊠ f₂) = ω_{a,b}(g, h₁) f₁ ⊠ ω_{a,b'}(g, h₂) f₂`. -/
theorem pairWeilRep_boxProd_of_target_blocks (f₁ : W.spaceOfData (pairSigns s₁ s))
    (f₂ : W.spaceOfData (pairSigns s₂ s)) :
    W.pairWeilRep s s' a (b * b') h₄ h₇ (g, h)
        (W.boxProd (pairSigns_comp_sumProdDistrib hs s) f₁ f₂) =
      W.boxProd (pairSigns_comp_sumProdDistrib hs s) (W.pairWeilRep s s₁ a b h₄ h₇ (g, h₁) f₁)
        (W.pairWeilRep s s₂ a b' h₄ h₇ (g, h₂) f₂) := by
  have hχ : pairCharacter s s' a (b * b') (g, h) =
      pairCharacter s s₁ a b (g, h₁) * pairCharacter s s₂ a b' (g, h₂) := by
    simp only [pairCharacter_apply, det_eq_mul_of_blocks hh, map_mul, Subgroup.coe_mul,
      _root_.mul_apply, mul_inv]
    ac_rfl
  rw [pairWeilRep_apply, pairWeilRep_apply, pairWeilRep_apply, hχ,
    W.dataWeilRep_boxProd h₄ h₇ _ (coe_onHom_of_target_blocks g hh),
    ContinuousLinearMap.map_smul₂, map_smul, smul_smul, Units.val_mul]

variable {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  {θ₁ : W.spaceOfData (pairSigns s₁ s) →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns s₂ s) →L[ℂ] ℂ}
  {c : ℂ} (hθ : ∀ f₁ f₂, θ (W.boxProd (pairSigns_comp_sumProdDistrib hs s) f₁ f₂) =
    c * θ₁ f₁ * θ₂ f₂)

include hh hθ

/-- **The theta kernel at block-diagonal points of the target**: if `θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)`
and `h` is `diag(h₁, h₂)` reindexed along `e`, then
`θ_{a, b b'}(f₁ ⊠ f₂; g, h) = c · θ₁_{a,b}(f₁; g, h₁) · θ₂_{a,b'}(f₂; g, h₂)`. -/
theorem pairTheta_boxProd_of_target_blocks (f₁ : W.spaceOfData (pairSigns s₁ s))
    (f₂ : W.spaceOfData (pairSigns s₂ s)) :
    W.pairTheta a (b * b') h₄ h₇ θ (W.boxProd (pairSigns_comp_sumProdDistrib hs s) f₁ f₂) (g, h) =
      c * W.pairTheta a b h₄ h₇ θ₁ f₁ (g, h₁) * W.pairTheta a b' h₄ h₇ θ₂ f₂ (g, h₂) := by
  rw [pairTheta_apply, W.pairWeilRep_boxProd_of_target_blocks h₄ h₇ hs a b b' g hh, hθ,
    pairTheta_apply, pairTheta_apply]

/-- **The kernel modulo `𝔪` at block-diagonal points of the target**: if
`θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)` and `h` is `diag(h₁, h₂)` reindexed along `e`, then
`θ_{a, b b'}[Ψ₁ ⊗ Ψ₂, P₁ P₂](g, h) = c · θ₁_{a,b}[Ψ₁, P₁](g, h₁) · θ₂_{a,b'}[Ψ₂, P₂](g, h₂)`, where
`Ψ₁`, `P₁` and `Ψ₂`, `P₂` are read on the two blocks of rows. -/
theorem modKernel_of_target_blocks [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E}
    (h𝔪 : 𝔪.IsConjFree)
    (Ψ₁ : (n₁ × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (Ψ₂ : (n₂ × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ) :
    W.modKernel a (b * b') h₄ h₇ θ h𝔪
        (fun r ↦ Ψ₁ (r ∘ Prod.map (e ∘ Sum.inl) id) * Ψ₂ (r ∘ Prod.map (e ∘ Sum.inr) id))
        (MvPolynomial.rename (Prod.map id (Prod.map (e ∘ Sum.inl) id)) P₁ *
          MvPolynomial.rename (Prod.map id (Prod.map (e ∘ Sum.inr) id)) P₂) (g, h) =
      c * W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ₁ P₁ (g, h₁) *
        W.modKernel a b' h₄ h₇ θ₂ h𝔪 Ψ₂ P₂ (g, h₂) := by
  -- The two parts of the splitting of the coordinates of the maps are the two blocks of rows.
  have hl : ⇑((Equiv.sumProdDistrib n₁ n₂ n).symm.trans (e.prodCongr (.refl n))) ∘ Sum.inl =
      Prod.map (e ∘ Sum.inl) id := funext fun _ ↦ by simp [Prod.map]
  have hr : ⇑((Equiv.sumProdDistrib n₁ n₂ n).symm.trans (e.prodCongr (.refl n))) ∘ Sum.inr =
      Prod.map (e ∘ Sum.inr) id := funext fun _ ↦ by simp [Prod.map]
  have key := W.pairTheta_boxProd_of_target_blocks h₄ h₇ hs a b b' g hh hθ
    (W.modDatum h𝔪 Ψ₁ (Fock.polyVector _ P₁)) (W.modDatum h𝔪 Ψ₂ (Fock.polyVector _ P₂))
  rw [boxProd_modDatum_polyVector, hl, hr] at key
  rw [modKernel_apply, modKernel_apply, modKernel_apply, key]

end Target

/-! ### Splitting the source -/

section Source

variable {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₂) (a a' b : normOneAutomorphicCharacters E)
  {g : adelicUnitaryGroup E s} {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂}
  (h : adelicUnitaryGroup E s')
  (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
    reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (g₁, g₂)))

include hg in
/-- **Block-diagonal points of the source act factorwise**: if `g` is `diag(g₁, g₂)` reindexed along
a splitting `e` of the coordinates of the source, then
`ω_{a a', b}(g, h)(f₁ ⊠ f₂) = ω_{a,b}(g₁, h) f₁ ⊠ ω_{a',b}(g₂, h) f₂`. -/
theorem pairWeilRep_boxProd_of_source_blocks (f₁ : W.spaceOfData (pairSigns s' s₁))
    (f₂ : W.spaceOfData (pairSigns s' s₂)) :
    W.pairWeilRep s s' (a * a') b h₄ h₇ (g, h)
        (W.boxProd (pairSigns_comp_prodSumDistrib s' hs) f₁ f₂) =
      W.boxProd (pairSigns_comp_prodSumDistrib s' hs) (W.pairWeilRep s₁ s' a b h₄ h₇ (g₁, h) f₁)
        (W.pairWeilRep s₂ s' a' b h₄ h₇ (g₂, h) f₂) := by
  have hχ : pairCharacter s s' (a * a') b (g, h) =
      pairCharacter s₁ s' a b (g₁, h) * pairCharacter s₂ s' a' b (g₂, h) := by
    simp only [pairCharacter_apply, det_eq_mul_of_blocks hg, map_mul, Subgroup.coe_mul,
      _root_.mul_apply, mul_inv]
    ac_rfl
  rw [pairWeilRep_apply, pairWeilRep_apply, pairWeilRep_apply, hχ,
    W.dataWeilRep_boxProd h₄ h₇ _ (coe_onHom_of_source_blocks h hg),
    ContinuousLinearMap.map_smul₂, map_smul, smul_smul, Units.val_mul]

variable {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns s' s₂) →L[ℂ] ℂ}
  {c : ℂ} (hθ : ∀ f₁ f₂, θ (W.boxProd (pairSigns_comp_prodSumDistrib s' hs) f₁ f₂) =
    c * θ₁ f₁ * θ₂ f₂)

include hg hθ

/-- **The theta kernel at block-diagonal points of the source**: if `θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)`
and `g` is `diag(g₁, g₂)` reindexed along `e`, then
`θ_{a a', b}(f₁ ⊠ f₂; g, h) = c · θ₁_{a,b}(f₁; g₁, h) · θ₂_{a',b}(f₂; g₂, h)`. -/
theorem pairTheta_boxProd_of_source_blocks (f₁ : W.spaceOfData (pairSigns s' s₁))
    (f₂ : W.spaceOfData (pairSigns s' s₂)) :
    W.pairTheta (a * a') b h₄ h₇ θ (W.boxProd (pairSigns_comp_prodSumDistrib s' hs) f₁ f₂) (g, h) =
      c * W.pairTheta a b h₄ h₇ θ₁ f₁ (g₁, h) * W.pairTheta a' b h₄ h₇ θ₂ f₂ (g₂, h) := by
  rw [pairTheta_apply, W.pairWeilRep_boxProd_of_source_blocks h₄ h₇ hs a a' b h hg, hθ,
    pairTheta_apply, pairTheta_apply]

/-- **The kernel modulo `𝔪` at block-diagonal points of the source**: if
`θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)` and `g` is `diag(g₁, g₂)` reindexed along `e`, then
`θ_{a a', b}[Ψ₁ ⊗ Ψ₂, P₁ P₂](g, h) = c · θ₁_{a,b}[Ψ₁, P₁](g₁, h) · θ₂_{a',b}[Ψ₂, P₂](g₂, h)`, where
`Ψ₁`, `P₁` and `Ψ₂`, `P₂` are read on the two blocks of columns. -/
theorem modKernel_of_source_blocks [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E}
    (h𝔪 : 𝔪.IsConjFree)
    (Ψ₁ : (n' × n₁ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (Ψ₂ : (n' × n₂ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ) :
    W.modKernel (a * a') b h₄ h₇ θ h𝔪
        (fun r ↦ Ψ₁ (r ∘ Prod.map id (e ∘ Sum.inl)) * Ψ₂ (r ∘ Prod.map id (e ∘ Sum.inr)))
        (MvPolynomial.rename (Prod.map id (Prod.map id (e ∘ Sum.inl))) P₁ *
          MvPolynomial.rename (Prod.map id (Prod.map id (e ∘ Sum.inr))) P₂) (g, h) =
      c * W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ₁ P₁ (g₁, h) *
        W.modKernel a' b h₄ h₇ θ₂ h𝔪 Ψ₂ P₂ (g₂, h) := by
  -- The two parts of the splitting of the coordinates of the maps are the two blocks of columns.
  have hl : ⇑((Equiv.prodSumDistrib n' n₁ n₂).symm.trans ((Equiv.refl n').prodCongr e)) ∘ Sum.inl =
      Prod.map id (e ∘ Sum.inl) := funext fun _ ↦ by simp [Prod.map]
  have hr : ⇑((Equiv.prodSumDistrib n' n₁ n₂).symm.trans ((Equiv.refl n').prodCongr e)) ∘ Sum.inr =
      Prod.map id (e ∘ Sum.inr) := funext fun _ ↦ by simp [Prod.map]
  have key := W.pairTheta_boxProd_of_source_blocks h₄ h₇ hs a a' b h hg hθ
    (W.modDatum h𝔪 Ψ₁ (Fock.polyVector _ P₁)) (W.modDatum h𝔪 Ψ₂ (Fock.polyVector _ P₂))
  rw [boxProd_modDatum_polyVector, hl, hr] at key
  rw [modKernel_apply, modKernel_apply, modKernel_apply, key]

end Source

/-! ### Theta functionals -/

section ThetaFunctional

variable [DecidableEq (InfinitePlace E)] {S : FramedHermitianSpace E s}
  {T : FramedHermitianSpace E s'}

/-- **The kernel modulo `𝔪` at block-diagonal points of a split target.** Let the frame of `T` be
that of `T₁ ⊕ T₂` reindexed along `e : n₁ ⊕ n₂ ≃ n'`, and `θ`, `θ₁`, `θ₂` theta functionals of
`Hom(S, T)`, `Hom(S, T₁)`, `Hom(S, T₂)`. There is `c` of modulus one such that, for all characters,
all `𝔪`, `Ψ₁`, `Ψ₂`, `P₁`, `P₂` and all points with `h` equal to `diag(h₁, h₂)` reindexed along `e`,
`θ_{a, b b'}[Ψ₁ ⊗ Ψ₂, P₁ P₂](g, h) = c · θ₁_{a,b}[Ψ₁, P₁](g, h₁) · θ₂_{a,b'}[Ψ₂, P₂](g, h₂)`. -/
theorem exists_norm_eq_one_modKernel_of_target_blocks {e : n₁ ⊕ n₂ ≃ n'}
    {T₁ : FramedHermitianSpace E s₁} {T₂ : FramedHermitianSpace E s₂}
    (hT : T.frame = ((T₁.sum T₂).reindex e).frame)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ν θ)
    {ν₁ : Measure (((n₁ × n → InfiniteAdeleRing E) × (n₁ × n → 𝔸ᶠ[E])) ⧸
      (S.hom T₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s₁ s) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (S.hom T₁).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n₂ × n → InfiniteAdeleRing E) × (n₂ × n → 𝔸ᶠ[E])) ⧸
      (S.hom T₂).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s₂ s) →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (S.hom T₂).rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b b' : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ₁ : (n₁ × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (Ψ₂ : (n₂ × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
      (P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s') (h₁ : adelicUnitaryGroup E s₁) (h₂ : adelicUnitaryGroup E s₂),
      (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) =
          reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (h₁, h₂)) →
        W.modKernel a (b * b') h₄ h₇ θ h𝔪
            (fun r ↦ Ψ₁ (r ∘ Prod.map (e ∘ Sum.inl) id) * Ψ₂ (r ∘ Prod.map (e ∘ Sum.inr) id))
            (MvPolynomial.rename (Prod.map id (Prod.map (e ∘ Sum.inl) id)) P₁ *
              MvPolynomial.rename (Prod.map id (Prod.map (e ∘ Sum.inr) id)) P₂) (g, h) =
          c * W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ₁ P₁ (g, h₁) *
            W.modKernel a b' h₄ h₇ θ₂ h𝔪 Ψ₂ P₂ (g, h₂) := by
  -- The frame determines the signs, so `e` splits them.
  have hs : s' ∘ e = Sum.elim s₁ s₂ := by
    simp [FramedHermitianSpace.signs_eq_of_frame_eq hT, Function.comp_assoc]
  obtain ⟨c, hc, hθc⟩ := hθ.exists_norm_eq_one_apply_boxProd_of_blocks
    (pairSigns_comp_sumProdDistrib hs s) (S.frame_hom_of_target_blocks hT) hθ₁ hθ₂
  exact ⟨c, hc, fun a b b' _ h𝔪 Ψ₁ Ψ₂ P₁ P₂ g _ _ _ hh ↦
    W.modKernel_of_target_blocks h₄ h₇ hs a b b' g hh hθc h𝔪 Ψ₁ Ψ₂ P₁ P₂⟩

/-- **The kernel modulo `𝔪` at block-diagonal points of a split source.** Let the frame of `S` be
that of `S₁ ⊕ S₂` reindexed along `e : n₁ ⊕ n₂ ≃ n`, and `θ`, `θ₁`, `θ₂` theta functionals of
`Hom(S, T)`, `Hom(S₁, T)`, `Hom(S₂, T)`. There is `c` of modulus one such that, for all characters,
all `𝔪`, `Ψ₁`, `Ψ₂`, `P₁`, `P₂` and all points with `g` equal to `diag(g₁, g₂)` reindexed along `e`,
`θ_{a a', b}[Ψ₁ ⊗ Ψ₂, P₁ P₂](g, h) = c · θ₁_{a,b}[Ψ₁, P₁](g₁, h) · θ₂_{a',b}[Ψ₂, P₂](g₂, h)`. -/
theorem exists_norm_eq_one_modKernel_of_source_blocks {e : n₁ ⊕ n₂ ≃ n}
    {S₁ : FramedHermitianSpace E s₁} {S₂ : FramedHermitianSpace E s₂}
    (hS : S.frame = ((S₁.sum S₂).reindex e).frame)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ν θ)
    {ν₁ : Measure (((n' × n₁ → InfiniteAdeleRing E) × (n' × n₁ → 𝔸ᶠ[E])) ⧸
      (S₁.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (S₁.hom T).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n' × n₂ → InfiniteAdeleRing E) × (n' × n₂ → 𝔸ᶠ[E])) ⧸
      (S₂.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s' s₂) →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (S₂.hom T).rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a a' b : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ₁ : (n' × n₁ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (Ψ₂ : (n' × n₂ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
      (P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ) (g : adelicUnitaryGroup E s)
      (g₁ : adelicUnitaryGroup E s₁) (g₂ : adelicUnitaryGroup E s₂) (h : adelicUnitaryGroup E s'),
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
          reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (g₁, g₂)) →
        W.modKernel (a * a') b h₄ h₇ θ h𝔪
            (fun r ↦ Ψ₁ (r ∘ Prod.map id (e ∘ Sum.inl)) * Ψ₂ (r ∘ Prod.map id (e ∘ Sum.inr)))
            (MvPolynomial.rename (Prod.map id (Prod.map id (e ∘ Sum.inl))) P₁ *
              MvPolynomial.rename (Prod.map id (Prod.map id (e ∘ Sum.inr))) P₂) (g, h) =
          c * W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ₁ P₁ (g₁, h) *
            W.modKernel a' b h₄ h₇ θ₂ h𝔪 Ψ₂ P₂ (g₂, h) := by
  -- The frame determines the signs, so `e` splits them.
  have hs : s ∘ e = Sum.elim s₁ s₂ := by
    simp [FramedHermitianSpace.signs_eq_of_frame_eq hS, Function.comp_assoc]
  obtain ⟨c, hc, hθc⟩ := hθ.exists_norm_eq_one_apply_boxProd_of_blocks
    (pairSigns_comp_prodSumDistrib s' hs) (FramedHermitianSpace.frame_hom_of_source_blocks T hS)
    hθ₁ hθ₂
  exact ⟨c, hc, fun a a' b _ h𝔪 Ψ₁ Ψ₂ P₁ P₂ _ _ _ h hg ↦
    W.modKernel_of_source_blocks h₄ h₇ hs a a' b h hg hθc h𝔪 Ψ₁ Ψ₂ P₁ P₂⟩

/-- **The kernel of a split source with a sum of product polynomials.** Let the frame of `S` be
that of `S₁ ⊕ S₂` reindexed along `e : n₁ ⊕ n₂ ≃ n`, and `θ`, `θ₁`, `θ₂` theta functionals of
`Hom(S, T)`, `Hom(S₁, T)`, `Hom(S₂, T)`. There is `c` of modulus one such that for all finite
families of polynomials `P₁ t`, `P₂ t` and points with `g = diag(g₁, g₂)` reindexed along `e`,
`θ_{a a', b}[Ψ₁ ⊗ Ψ₂, Σ_t P₁ t P₂ t](g, h) =
c · θ₁_{a,b}[Ψ₁, Σ_t θ₂_{a',b}[Ψ₂, P₂ t](g₂, h) P₁ t](g₁, h)`. -/
theorem exists_norm_eq_one_modKernel_sum_mul_of_source_blocks {e : n₁ ⊕ n₂ ≃ n}
    {S₁ : FramedHermitianSpace E s₁} {S₂ : FramedHermitianSpace E s₂}
    (hS : S.frame = ((S₁.sum S₂).reindex e).frame)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ν θ)
    {ν₁ : Measure (((n' × n₁ → InfiniteAdeleRing E) × (n' × n₁ → 𝔸ᶠ[E])) ⧸
      (S₁.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (S₁.hom T).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n' × n₂ → InfiniteAdeleRing E) × (n' × n₂ → 𝔸ᶠ[E])) ⧸
      (S₂.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s' s₂) →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (S₂.hom T).rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a a' b : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ₁ : (n' × n₁ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (Ψ₂ : (n' × n₂ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      {ι : Type*} (A : Finset ι) (P₁ : ι → MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
      (P₂ : ι → MvPolynomial (InfinitePlace E × n' × n₂) ℂ) (g : adelicUnitaryGroup E s)
      (g₁ : adelicUnitaryGroup E s₁) (g₂ : adelicUnitaryGroup E s₂) (h : adelicUnitaryGroup E s'),
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
          reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (g₁, g₂)) →
        W.modKernel (a * a') b h₄ h₇ θ h𝔪
            (fun r ↦ Ψ₁ (r ∘ Prod.map id (e ∘ Sum.inl)) * Ψ₂ (r ∘ Prod.map id (e ∘ Sum.inr)))
            (∑ t ∈ A, MvPolynomial.rename (Prod.map id (Prod.map id (e ∘ Sum.inl))) (P₁ t) *
              MvPolynomial.rename (Prod.map id (Prod.map id (e ∘ Sum.inr))) (P₂ t)) (g, h) =
          c * W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ₁
            (∑ t ∈ A, W.modKernel a' b h₄ h₇ θ₂ h𝔪 Ψ₂ (P₂ t) (g₂, h) • P₁ t) (g₁, h) := by
  obtain ⟨c, hc, hker⟩ := W.exists_norm_eq_one_modKernel_of_source_blocks h₄ h₇ hS hθ hθ₁ hθ₂
  refine ⟨c, hc, fun a a' b 𝔪 h𝔪 Ψ₁ Ψ₂ ι A P₁ P₂ g g₁ g₂ h hg ↦ ?_⟩
  rw [modKernel_sum_right, modKernel_sum_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hker a a' b 𝔪 h𝔪 Ψ₁ Ψ₂ (P₁ t) (P₂ t) g g₁ g₂ h hg]
  ring

/-- **The kernel modulo `𝔪` of an orthogonal sum of targets.** For theta functionals `θ`, `θ₁`, `θ₂`
of `Hom(S, T₁ ⊕ T₂)`, `Hom(S, T₁)`, `Hom(S, T₂)` there is `c` of modulus one with
`θ_{a, b b'}[Ψ₁ ⊗ Ψ₂, P₁ P₂](g, diag(h₁, h₂)) =
c · θ₁_{a,b}[Ψ₁, P₁](g, h₁) · θ₂_{a,b'}[Ψ₂, P₂](g, h₂)`
for all characters, all `𝔪`, `Ψ₁`, `Ψ₂`, `P₁`, `P₂` and all points, where `Ψ₁`, `P₁` and `Ψ₂`, `P₂`
are read on the two blocks of rows. -/
theorem exists_norm_eq_one_modKernel_sum_right {T₁ : FramedHermitianSpace E s₁}
    {T₂ : FramedHermitianSpace E s₂}
    {ν : Measure ((((n₁ ⊕ n₂) × n → InfiniteAdeleRing E) × ((n₁ ⊕ n₂) × n → 𝔸ᶠ[E])) ⧸
      (S.hom (T₁.sum T₂)).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (Sum.elim s₁ s₂) s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom (T₁.sum T₂)).rationalVectors ν θ)
    {ν₁ : Measure (((n₁ × n → InfiniteAdeleRing E) × (n₁ × n → 𝔸ᶠ[E])) ⧸
      (S.hom T₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s₁ s) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (S.hom T₁).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n₂ × n → InfiniteAdeleRing E) × (n₂ × n → 𝔸ᶠ[E])) ⧸
      (S.hom T₂).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s₂ s) →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (S.hom T₂).rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b b' : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ₁ : (n₁ × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (Ψ₂ : (n₂ × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
      (P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ) (g : adelicUnitaryGroup E s)
      (h₁ : adelicUnitaryGroup E s₁) (h₂ : adelicUnitaryGroup E s₂),
        W.modKernel a (b * b') h₄ h₇ θ h𝔪
            (fun r ↦ Ψ₁ (r ∘ Prod.map Sum.inl id) * Ψ₂ (r ∘ Prod.map Sum.inr id))
            (MvPolynomial.rename (Prod.map id (Prod.map Sum.inl id)) P₁ *
              MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) P₂)
            (g, sumHom E s₁ s₂ (h₁, h₂)) =
          c * W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ₁ P₁ (g, h₁) *
            W.modKernel a b' h₄ h₇ θ₂ h𝔪 Ψ₂ P₂ (g, h₂) := by
  obtain ⟨c, hc, hker⟩ := W.exists_norm_eq_one_modKernel_of_target_blocks h₄ h₇
    (e := Equiv.refl _) (T₁ := T₁) (T₂ := T₂) (by simp) hθ hθ₁ hθ₂
  refine ⟨c, hc, fun a b b' 𝔪 h𝔪 Ψ₁ Ψ₂ P₁ P₂ g h₁ h₂ ↦ ?_⟩
  -- Reindexing along the identity changes nothing.
  have hh : (sumHom E s₁ s₂ (h₁, h₂) : GL (n₁ ⊕ n₂) (InfiniteAdeleRing E) ×
      GL (n₁ ⊕ n₂) 𝔸ᶠ[E]) =
        reindexEquiv E (.refl _) (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (h₁, h₂)) := by
    rw [coe_reindexEquiv]; simp
  -- What is left is to read `Equiv.refl _ ∘ Sum.inl` as `Sum.inl`, and likewise for `Sum.inr`.
  simpa only [Equiv.coe_refl, Function.id_comp] using
    hker a b b' 𝔪 h𝔪 Ψ₁ Ψ₂ P₁ P₂ g (sumHom E s₁ s₂ (h₁, h₂)) h₁ h₂ hh

/-- **The kernel modulo `𝔪` of an orthogonal sum of sources.** For theta functionals `θ`, `θ₁`, `θ₂`
of `Hom(S₁ ⊕ S₂, T)`, `Hom(S₁, T)`, `Hom(S₂, T)` there is `c` of modulus one with
`θ_{a a', b}[Ψ₁ ⊗ Ψ₂, P₁ P₂](diag(g₁, g₂), h) =
c · θ₁_{a,b}[Ψ₁, P₁](g₁, h) · θ₂_{a',b}[Ψ₂, P₂](g₂, h)`
for all characters, all `𝔪`, `Ψ₁`, `Ψ₂`, `P₁`, `P₂` and all points, where `Ψ₁`, `P₁` and `Ψ₂`, `P₂`
are read on the two blocks of columns. -/
theorem exists_norm_eq_one_modKernel_sum_left {S₁ : FramedHermitianSpace E s₁}
    {S₂ : FramedHermitianSpace E s₂}
    {ν : Measure (((n' × (n₁ ⊕ n₂) → InfiniteAdeleRing E) × (n' × (n₁ ⊕ n₂) → 𝔸ᶠ[E])) ⧸
      ((S₁.sum S₂).hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' (Sum.elim s₁ s₂)) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional ((S₁.sum S₂).hom T).rationalVectors ν θ)
    {ν₁ : Measure (((n' × n₁ → InfiniteAdeleRing E) × (n' × n₁ → 𝔸ᶠ[E])) ⧸
      (S₁.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (S₁.hom T).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n' × n₂ → InfiniteAdeleRing E) × (n' × n₂ → 𝔸ᶠ[E])) ⧸
      (S₂.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s' s₂) →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (S₂.hom T).rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a a' b : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ₁ : (n' × n₁ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (Ψ₂ : (n' × n₂ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
      (P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ) (g₁ : adelicUnitaryGroup E s₁)
      (g₂ : adelicUnitaryGroup E s₂) (h : adelicUnitaryGroup E s'),
        W.modKernel (a * a') b h₄ h₇ θ h𝔪
            (fun r ↦ Ψ₁ (r ∘ Prod.map id Sum.inl) * Ψ₂ (r ∘ Prod.map id Sum.inr))
            (MvPolynomial.rename (Prod.map id (Prod.map id Sum.inl)) P₁ *
              MvPolynomial.rename (Prod.map id (Prod.map id Sum.inr)) P₂)
            (sumHom E s₁ s₂ (g₁, g₂), h) =
          c * W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ₁ P₁ (g₁, h) *
            W.modKernel a' b h₄ h₇ θ₂ h𝔪 Ψ₂ P₂ (g₂, h) := by
  obtain ⟨c, hc, hker⟩ := W.exists_norm_eq_one_modKernel_of_source_blocks h₄ h₇
    (e := Equiv.refl _) (S₁ := S₁) (S₂ := S₂) (by simp) hθ hθ₁ hθ₂
  refine ⟨c, hc, fun a a' b 𝔪 h𝔪 Ψ₁ Ψ₂ P₁ P₂ g₁ g₂ h ↦ ?_⟩
  -- Reindexing along the identity changes nothing.
  have hg : (sumHom E s₁ s₂ (g₁, g₂) : GL (n₁ ⊕ n₂) (InfiniteAdeleRing E) ×
      GL (n₁ ⊕ n₂) 𝔸ᶠ[E]) =
        reindexEquiv E (.refl _) (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (g₁, g₂)) := by
    rw [coe_reindexEquiv]; simp
  -- What is left is to read `Equiv.refl _ ∘ Sum.inl` as `Sum.inl`, and likewise for `Sum.inr`.
  simpa only [Equiv.coe_refl, Function.id_comp] using
    hker a a' b 𝔪 h𝔪 Ψ₁ Ψ₂ P₁ P₂ (sumHom E s₁ s₂ (g₁, g₂)) g₁ g₂ h hg

end ThetaFunctional

end TauCeti.WeilData

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry

/-!
# The theta functional on real data

Let `E` be a CM field with Weil data `W`, and `V`, `U` hermitian spaces of signs `s` on `n` and
`t` on `b`. For a bounded form `θ` on the data `𝒮(Hom(V, U))`, characters `α`, `γ`, a datum `F`, an
adelic `b × n` matrix `x` and a point `p` of `G(s) × G(t)`, the **theta functional on real data**
(`TauCeti.WeilData.thetaOnRealData`) is the bounded linear form

  `φ ↦ θ(ϱ(x) ω_{α,γ}(p)(φ ⊗ F))`

on the Fock space of the real coordinates of `Hom(V, U)`: the Fock vector `φ` is inserted into `F`
(`TauCeti.WeilData.realIntegrated`), moved by the Weil representation of the pair
(`TauCeti.WeilData.pairWeilRep`) and by the Heisenberg operator of `x`
(`TauCeti.WeilData.dataHeisenbergRep`), and evaluated by `θ`.

For maps into a direct sum `U₁ ⊕ U₂`, split along `e : b₁ ⊕ b₂ ≃ b`, it factors: if
`θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)`, as for theta functionals
(`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd_sum`), then on the
datum `f ⊠ F`, the translation `(x; 0)`, the point `(g, diag(u, l))` and the real datum `φ ⊠ v`
the functional is `c` times the functional of `(V, U₁)` at `f`, `x`, `(g, u)`, `φ`, times
`θ₂(ω(g, l)(v ⊗ F))`.

## Main definitions

* `TauCeti.WeilData.thetaOnRealData`: the theta functional on real data.

## Main results

* `TauCeti.WeilData.thetaOnRealData_apply`: the functional, unfolded.
* `TauCeti.WeilData.thetaOnRealData_smul`: it is linear in the datum `F`.
* `TauCeti.WeilData.thetaOnRealData_boxProd_eq_mul`: the product formula for maps into a direct
  sum.

## Attribution

Adapted from `New.Exchange.thetaOnRealData`, `New.Exchange.thetaOnRealData_smul` and
`New.Exchange.thetaOnRealData_boxProd_eq_mul` in `src/New/Determinant/Exchange/LargeTriple.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `θ` is the theta distribution of the
space, which factors over products with constant `1`; here `θ` is any bounded form and the product
formula takes its factorization as a hypothesis.
-/

public section

open NumberField Matrix TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {n b c : Type*} [Fintype n] [DecidableEq n] [Fintype b]
  [DecidableEq b] [Fintype c] [DecidableEq c] {s : n → ℤˣ} {t : b → ℤˣ} {r : c → ℤˣ}

/-- The **theta functional on real data** `φ ↦ θ(ϱ(x) ω_{α,γ}(p)(φ ⊗ F))` of the pair `(V, U)`:
the Fock vector `φ` of the real coordinates is inserted into the datum `F`, moved by the Weil
representation of the pair at `p` with the characters `α`, `γ` and by the Heisenberg operator of
the adelic `b × n` matrix `x`, and evaluated by the form `θ`. -/
noncomputable def thetaOnRealData (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (α γ : normOneAutomorphicCharacters E) (F : W.spaceOfData (pairSigns t s))
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) →L[ℂ] ℂ :=
  θ ∘L W.dataHeisenbergRep (pairSigns t s) (adelicUncurry E b n x) ∘L
    (W.pairWeilRep s t α γ h₄ h₇).toContRepresentation p ∘L
      (W.realIntegrated (pairSigns t s)).flip F

/-- The theta functional on real data, unfolded: `θ(ϱ(x) ω_{α,γ}(p)(φ ⊗ F))`. -/
theorem thetaOnRealData_apply (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (α γ : normOneAutomorphicCharacters E) (F : W.spaceOfData (pairSigns t s))
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.thetaOnRealData h₄ h₇ θ α γ F x p φ =
      θ (W.dataHeisenbergRep (pairSigns t s) (adelicUncurry E b n x)
        (W.pairWeilRep s t α γ h₄ h₇ p (W.realIntegrated (pairSigns t s) φ F))) := by
  simp only [thetaOnRealData, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousRep.toContRepresentation_apply]

/-- The theta functional on real data is linear in the datum `F`. -/
theorem thetaOnRealData_smul (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (α γ : normOneAutomorphicCharacters E) (κ : ℂ) (F : W.spaceOfData (pairSigns t s))
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.thetaOnRealData h₄ h₇ θ α γ (κ • F) x p φ = κ * W.thetaOnRealData h₄ h₇ θ α γ F x p φ := by
  simp only [thetaOnRealData_apply, map_smul, smul_eq_mul]

/-- **The theta functional on real data of a product.** Let `U` split as `U₁ ⊕ U₂` along
`e : b₁ ⊕ b₂ ≃ b`, and let the form `θ` on the maps into `U` factor as
`θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)`. For a datum `f ⊠ F`, the translation `(x; 0)` (the rows `x` at
`b₁` and `0` at `b₂`), a point `(g, h)` with `h = diag(u, l)` along `e` and a product `φ ⊠ v` of
real data, the functional with the characters `α`, `γ₁ γ₂` is `c` times the functional of the maps
into `U₁` with `α`, `γ₁` at `f`, `x`, `(g, u)`, `φ`, times `θ₂(ω_{α,γ₂}(g, l)(v ⊗ F))`. -/
theorem thetaOnRealData_boxProd_eq_mul {b₁ b₂ : Type*} [Fintype b₁] [DecidableEq b₁] [Fintype b₂]
    [DecidableEq b₂] {t₁ : b₁ → ℤˣ} {t₂ : b₂ → ℤˣ} {e : b₁ ⊕ b₂ ≃ b}
    (hs : t ∘ e = Sum.elim t₁ t₂) {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {θ₁ : W.spaceOfData (pairSigns t₁ s) →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t₂ s) →L[ℂ] ℂ}
    {c₀ : ℂ}
    (hθ : ∀ f₁ f₂, θ (W.boxProd (pairSigns_comp_sumProdDistrib hs s) f₁ f₂) =
      c₀ * θ₁ f₁ * θ₂ f₂)
    (α γ₁ γ₂ : normOneAutomorphicCharacters E) (f : W.spaceOfData (pairSigns t₁ s))
    (F : W.spaceOfData (pairSigns t₂ s)) (x : Matrix b₁ n (InfiniteAdeleRing E) × Matrix b₁ n 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) {h : adelicUnitaryGroup E t} {u : adelicUnitaryGroup E t₁}
    {l : adelicUnitaryGroup E t₂}
    (hh : (h : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim t₁ t₂)
        (adelicUnitaryGroup.sumHom E t₁ t₂ (u, l)))
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t₁ s)))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t₂ s))) :
    W.thetaOnRealData h₄ h₇ θ α (γ₁ * γ₂)
        (W.boxProd (pairSigns_comp_sumProdDistrib hs s) f F)
        ((fromRows x.1 0).submatrix e.symm id, (fromRows x.2 0).submatrix e.symm id) (g, h)
        (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _
          (pairSigns_comp_sumProdDistrib hs s)) φ v) =
      c₀ * W.thetaOnRealData h₄ h₇ θ₁ α γ₁ f x (g, u) φ *
        θ₂ (W.pairWeilRep s t₂ α γ₂ h₄ h₇ (g, l) (W.realIntegrated (pairSigns t₂ s) v F)) := by
  -- The translation `(x; 0)` has the parts `x` and `0` along the splitting of the coordinates.
  have hx : (adelicSplitEquiv E ((Equiv.sumProdDistrib b₁ b₂ n).symm.trans
      (e.prodCongr (.refl n)))).symm (adelicUncurry E b n
        ((fromRows x.1 0).submatrix e.symm id, (fromRows x.2 0).submatrix e.symm id)) =
        (adelicUncurry E b₁ n x, 0) := by
    ext ⟨i, j⟩ <;> simp [adelicUncurry_apply, vec]
  rw [thetaOnRealData_apply, thetaOnRealData_apply, ← boxProd_realIntegrated,
    W.pairWeilRep_boxProd_of_target_blocks h₄ h₇ hs _ _ _ _ hh, dataHeisenbergRep_boxProd, hx, hθ]
  simp only [HeisenbergDatum.Representation.zero_apply]

end TauCeti.WeilData

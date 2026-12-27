/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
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
(`TauCeti.WeilData.dataHeisenbergRep`), and evaluated by `θ`. At the translation `x = 0` it is the
theta kernel `θ_{α,γ}(φ ⊗ F; p)` (`TauCeti.WeilData.pairTheta`) of the datum `φ ⊗ F`.

The functional isolates the dependence of a translated theta kernel on the archimedean part of its
datum, with the finite part `F`, the translation `x` and the point `p` fixed. Real points of
`G(s) × G(t)` act on it through the real Weil action on `φ`, and it is linear in `F`.

For maps into a direct sum `U₁ ⊕ U₂`, split along `e : b₁ ⊕ b₂ ≃ b`, it factors: if
`θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)`, as for theta functionals
(`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd_of_blocks`), then on
the datum `f ⊠ F`, the translation `(x₁; x₂)`, the point `(g, diag(u, l))` and the real datum
`φ ⊠ v` the functional is `c` times the functional of `(V, U₁)` at `f`, `x₁`, `(g, u)`, `φ`, times
that of `(V, U₂)` at `F`, `x₂`, `(g, l)`, `v`. So the theta integral of a product datum over the
split space `U₁ ⊕ U₂` factors through the functional of `(V, U₁)`; at `x₂ = 0` the second factor
is a theta kernel of `(V, U₂)`.

## Main definitions

* `TauCeti.WeilData.thetaOnRealData`: the theta functional on real data.

## Main results

* `TauCeti.WeilData.thetaOnRealData_apply`: the functional, unfolded.
* `TauCeti.WeilData.thetaOnRealData_add`, `TauCeti.WeilData.thetaOnRealData_smul`,
  `TauCeti.WeilData.thetaOnRealData_zero`: it is linear in the datum `F`.
* `TauCeti.WeilData.thetaOnRealData_zero_translate_apply`: at the translation `0` it is the theta
  kernel `pairTheta` of `φ ⊗ F`.
* `TauCeti.WeilData.thetaOnRealData_mul_ofInfinite`: a real point of `G(s) × G(t)` acts through
  the real Weil action on the real datum.
* `TauCeti.WeilData.thetaOnRealData_boxProd_eq_mul`: the product formula for maps into a direct
  sum, and `TauCeti.WeilData.thetaOnRealData_boxProd_eq_mul_pairTheta` its case `x₂ = 0`.
* `TauCeti.WeilData.thetaOnRealData_twist`: twisting the two characters multiplies it by the
  character of the pair, and `TauCeti.WeilData.thetaOnRealData_twist_left` the case of the first
  one.

## Attribution

Adapted from `New.Exchange.thetaOnRealData`, `New.Exchange.thetaOnRealData_smul`,
`New.Exchange.thetaOnRealData_mul_real` and `New.Exchange.thetaOnRealData_boxProd_eq_mul` in
`src/New/Determinant/Exchange/LargeTriple.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `θ` is the theta distribution of the
space, which factors over products with constant `1`, and the product formula is stated at the
translation `(x; 0)`; here `θ` is any bounded form, the product formula takes its factorization as a
hypothesis and holds at every translation `(x₁; x₂)`.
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

/-- The theta functional on real data is additive in the datum `F`. -/
theorem thetaOnRealData_add (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (α γ : normOneAutomorphicCharacters E) (F F' : W.spaceOfData (pairSigns t s))
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t) :
    W.thetaOnRealData h₄ h₇ θ α γ (F + F') x p =
      W.thetaOnRealData h₄ h₇ θ α γ F x p + W.thetaOnRealData h₄ h₇ θ α γ F' x p := by
  simp only [thetaOnRealData, map_add, ContinuousLinearMap.comp_add]

/-- The theta functional on real data of the zero datum is zero. -/
@[simp]
theorem thetaOnRealData_zero (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (α γ : normOneAutomorphicCharacters E)
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t) :
    W.thetaOnRealData h₄ h₇ θ α γ 0 x p = 0 := by
  simp only [thetaOnRealData, map_zero, ContinuousLinearMap.comp_zero]

/-- Scaling the datum `F` by `κ` scales the theta functional on real data by `κ`. -/
theorem thetaOnRealData_smul (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (α γ : normOneAutomorphicCharacters E) (κ : ℂ) (F : W.spaceOfData (pairSigns t s))
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.thetaOnRealData h₄ h₇ θ α γ (κ • F) x p φ = κ * W.thetaOnRealData h₄ h₇ θ α γ F x p φ := by
  simp only [thetaOnRealData_apply, map_smul, smul_eq_mul]

/-- At the translation `0`, the theta functional on real data is the theta kernel
`θ_{α,γ}(φ ⊗ F; p)` of the datum `φ ⊗ F`. -/
theorem thetaOnRealData_zero_translate_apply (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (α γ : normOneAutomorphicCharacters E) (F : W.spaceOfData (pairSigns t s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.thetaOnRealData h₄ h₇ θ α γ F 0 p φ =
      W.pairTheta α γ h₄ h₇ θ (W.realIntegrated (pairSigns t s) φ F) p := by
  rw [thetaOnRealData_apply, pairTheta_apply, map_zero, HeisenbergDatum.Representation.zero_apply]

/-- **Real points act through the real datum.** If `α` and `γ` have the weights `γα`, `γγ` at the
real points, then moving the point `p` by a real point `(v, w)` of `G(s) × G(t)` moves the real
datum `φ` by the real Weil action of `(v, w)`. -/
theorem thetaOnRealData_mul_ofInfinite (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    {α γ : normOneAutomorphicCharacters E} {γα γγ : InfinitePlace E → ℤ}
    (hα : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α.val u : ℂ) = Φ.normOneWeightCharacter γα u)
    (hγ : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (γ.val u : ℂ) = Φ.normOneWeightCharacter γγ u)
    (F : W.spaceOfData (pairSigns t s)) (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t) (v : infiniteAdelicUnitaryGroup E s)
    (w : infiniteAdelicUnitaryGroup E t)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.thetaOnRealData h₄ h₇ θ α γ F x
        (p * (adelicUnitaryGroup.ofInfinite E s v, adelicUnitaryGroup.ofInfinite E t w)) φ =
      W.thetaOnRealData h₄ h₇ θ α γ F x p (realPairWeil Φ s t γα γγ (v, w) φ) := by
  rw [thetaOnRealData_apply, thetaOnRealData_apply, map_mul, mul_apply_eq_comp,
    W.pairWeilRep_ofInfinite_realIntegrated α γ h₄ h₇ hα hγ]

/-- **The theta functional on real data of a product.** Let `U` split as `U₁ ⊕ U₂` along
`e : b₁ ⊕ b₂ ≃ b`, and let the form `θ` on the maps into `U` factor as
`θ(f₁ ⊠ f₂) = c θ₁(f₁) θ₂(f₂)`. For a datum `f ⊠ F`, the translation `(x₁; x₂)` (the rows `x₁` at
`b₁` and `x₂` at `b₂`), a point `(g, h)` with `h = diag(u, l)` along `e` and a product `φ ⊠ v` of
real data, the functional with the characters `α`, `γ₁ γ₂` is `c` times the functional of the maps
into `U₁` with `α`, `γ₁` at `f`, `x₁`, `(g, u)`, `φ`, times the functional of the maps into `U₂`
with `α`, `γ₂` at `F`, `x₂`, `(g, l)`, `v`. -/
theorem thetaOnRealData_boxProd_eq_mul {b₁ b₂ : Type*} [Fintype b₁] [DecidableEq b₁] [Fintype b₂]
    [DecidableEq b₂] {t₁ : b₁ → ℤˣ} {t₂ : b₂ → ℤˣ} {e : b₁ ⊕ b₂ ≃ b}
    (hs : t ∘ e = Sum.elim t₁ t₂) {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {θ₁ : W.spaceOfData (pairSigns t₁ s) →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t₂ s) →L[ℂ] ℂ}
    {c₀ : ℂ}
    (hθ : ∀ f₁ f₂, θ (W.boxProd (pairSigns_comp_sumProdDistrib hs s) f₁ f₂) =
      c₀ * θ₁ f₁ * θ₂ f₂)
    (α γ₁ γ₂ : normOneAutomorphicCharacters E) (f : W.spaceOfData (pairSigns t₁ s))
    (F : W.spaceOfData (pairSigns t₂ s))
    (x₁ : Matrix b₁ n (InfiniteAdeleRing E) × Matrix b₁ n 𝔸ᶠ[E])
    (x₂ : Matrix b₂ n (InfiniteAdeleRing E) × Matrix b₂ n 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) {h : adelicUnitaryGroup E t} {u : adelicUnitaryGroup E t₁}
    {l : adelicUnitaryGroup E t₂}
    (hh : (h : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim t₁ t₂)
        (adelicUnitaryGroup.sumHom E t₁ t₂ (u, l)))
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t₁ s)))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t₂ s))) :
    W.thetaOnRealData h₄ h₇ θ α (γ₁ * γ₂)
        (W.boxProd (pairSigns_comp_sumProdDistrib hs s) f F)
        ((fromRows x₁.1 x₂.1).submatrix e.symm id, (fromRows x₁.2 x₂.2).submatrix e.symm id) (g, h)
        (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _
          (pairSigns_comp_sumProdDistrib hs s)) φ v) =
      c₀ * W.thetaOnRealData h₄ h₇ θ₁ α γ₁ f x₁ (g, u) φ *
        W.thetaOnRealData h₄ h₇ θ₂ α γ₂ F x₂ (g, l) v := by
  -- The translation `(x₁; x₂)` has the parts `x₁` and `x₂` along the splitting of the coordinates.
  have hx : (adelicSplitEquiv E ((Equiv.sumProdDistrib b₁ b₂ n).symm.trans
      (e.prodCongr (.refl n)))).symm (adelicUncurry E b n
        ((fromRows x₁.1 x₂.1).submatrix e.symm id, (fromRows x₁.2 x₂.2).submatrix e.symm id)) =
        (adelicUncurry E b₁ n x₁, adelicUncurry E b₂ n x₂) := by
    ext ⟨i, j⟩ <;> simp [adelicUncurry_apply, vec]
  rw [thetaOnRealData_apply, thetaOnRealData_apply, thetaOnRealData_apply,
    ← boxProd_realIntegrated, W.pairWeilRep_boxProd_of_target_blocks h₄ h₇ hs _ _ _ _ hh,
    dataHeisenbergRep_boxProd, hx, hθ]

/-- The product formula `thetaOnRealData_boxProd_eq_mul` at the translation `(x; 0)`: the second
factor is the theta kernel `θ₂(ω_{α,γ₂}(g, l)(v ⊗ F))` of the maps into `U₂`. -/
theorem thetaOnRealData_boxProd_eq_mul_pairTheta {b₁ b₂ : Type*} [Fintype b₁] [DecidableEq b₁]
    [Fintype b₂] [DecidableEq b₂] {t₁ : b₁ → ℤˣ} {t₂ : b₂ → ℤˣ} {e : b₁ ⊕ b₂ ≃ b}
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
        W.pairTheta α γ₂ h₄ h₇ θ₂ (W.realIntegrated (pairSigns t₂ s) v F) (g, l) := by
  rw [← thetaOnRealData_zero_translate_apply]
  exact W.thetaOnRealData_boxProd_eq_mul h₄ h₇ hs hθ α γ₁ γ₂ f F x 0 g hh φ v

end TauCeti.WeilData

section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {n b : Type*} [Fintype n] [DecidableEq n] [Fintype b]
  [DecidableEq b] {s : n → ℤˣ} {t : b → ℤˣ}

/-- **Twisting the characters.** Multiplying the characters `a, β` by `μ, μ′` multiplies the theta
functional on real data at `p` by the character `μ(det p₂) μ′(det p₁)⁻¹` of the pair. -/
theorem thetaOnRealData_twist (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (a β μ μ' : normOneAutomorphicCharacters E) (F : W.spaceOfData (pairSigns t s))
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E])
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.thetaOnRealData h₄ h₇ θ (a * μ) (β * μ') F x p φ =
      (pairCharacter s t μ μ' p : ℂ) * W.thetaOnRealData h₄ h₇ θ a β F x p φ := by
  rw [thetaOnRealData_apply, thetaOnRealData_apply, pairWeilRep_twist, map_smul, map_smul,
    smul_eq_mul]

/-- **Twisting the first character.** Multiplying the first character by `χ` multiplies the theta
functional on real data at `(g, h)` by `χ(det h)`. -/
theorem thetaOnRealData_twist_left (θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
    (a χ β : normOneAutomorphicCharacters E) (F : W.spaceOfData (pairSigns t s))
    (x : Matrix b n (InfiniteAdeleRing E) × Matrix b n 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E t)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.thetaOnRealData h₄ h₇ θ (a * χ) β F x (g, h) φ =
      (χ.val (adelicUnitaryGroup.det E t h) : ℂ) * W.thetaOnRealData h₄ h₇ θ a β F x (g, h) φ := by
  simpa [pairCharacter_apply] using W.thetaOnRealData_twist h₄ h₇ θ a β χ 1 F x (g, h) φ

end WeilData

end TauCeti

end

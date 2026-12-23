/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AgreesOnCut
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean.ShearInvariance
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Support

/-!
# Straightening a point at which a partial mean does not vanish

Let `E` be a CM field, `D` a rational isotropic splitting of a hermitian space `V` over `V₀` along
`p`, `u` a column of the core of `D`, and `A`, `C` splittings of `V` with frames `ι u` and
`(ι u, k)`. Let `f` be continuous, left invariant under the rational points and right invariant
under the points of `K₀` supported on a set `S` of finite places stable under conjugation, and let
the partial mean `f⁺` along `u` (`TauCeti.IsotropicSplitting.partialMean`) be shear invariant along
`ι u` at the points fixing the frame of `D` off `S`.

If `f⁺(X) ≠ 0` and `X` agrees on `S` with a point `g`
(`TauCeti.IsotropicSplitting.AgreesOnCut`), write the finite part of `g κ`, for some `κ ∈ K₀`,
as `n m` with `n` unipotent and `m` a Levi element of `A` (the Levi decomposition
`TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`). Removing `κ` by the level of `f` and
`n` by the shear invariance gives a point `Y` with `f⁺(Y) ≠ 0` that agrees on `S` with a point
acting on the finite adelic frames through the Levi element alone: by the diagonal blocks of the
action of `g κ` on `(ι u, k)`.

## Main results

* `TauCeti.IsotropicSplitting.exists_agreesOnCut_partialMean_ne_zero_of_mul_k`: if `f⁺(X) ≠ 0`,
  then `f⁺(Y) ≠ 0` at a point `Y` agreeing on `S` with a point `Z` that acts on the finite adelic
  frames `ι u`, `l_A` and `k` by `α`, `α⁻*` and `γ`, the diagonal blocks of `g κ`.

## References

This adapts `New.Exchange.exists_straightPoint` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean). There the hypothesis that the frame of `D` lies in
the core of `A` is `hD`; here it is `A.kCoord * D.k = 0`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ n₁ n₂ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}
  {D : IsotropicSplitting V.gram V₀.gram p} {S : Set (HeightOneSpectrum (𝓞 E))}
  {hS : conjPlace ⁻¹' S = S} {j : Eˣ} {u : Matrix n₀ Unit E}
  {A : IsotropicSplitting V.gram V₁.gram Unit} {C : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)}
  {f : adelicUnitaryGroup E s → ℂ} {T : Matrix p p E} {U : Set (HeightOneSpectrum (𝓞 E))}

/-- **Straightening.** Let `u` be a column of the core of `D`, let `A` and `C` be splittings of the
same space with frames `ι u` and `(ι u, k)`, with `k` orthogonal to the dual frame of `A`, and let
`f` be continuous, left invariant under the rational points and right invariant under the points of
`K₀` supported on `S`. Suppose that the partial mean `f⁺` along `u` is shear invariant along `ι u`
at the points of the stabiliser of `(1 - e_S) k`, for a nonempty set of finite places. Let `X` agree
on `S` with `g`, and let `g κ`, for `κ ∈ K₀`, act on the finite adelic frame `(ι u, k)` by a block
upper triangular matrix with diagonal blocks `α` and `γ`. If `f⁺(X) ≠ 0`, then `f⁺(Y) ≠ 0` for a
point `Y` that agrees on `S` with a point `Z` acting on the finite adelic frames `ι u`, `l_A`
and `k` by `α`, `α⁻*` and `γ`. -/
theorem exists_agreesOnCut_partialMean_ne_zero_of_mul_k (hj : star (j : E) = -j)
    (hA : A.k = D.ι * u) (hC : C.k = fromCols (D.ι * u) D.k)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f) (hU : U.Nonempty)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hAD : A.kCoord * D.k = 0)
    (h_shear : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g)
    {κ : finiteAdelicUnitaryGroup E n} (hκ : κ ∈ integralAdelicUnitaryGroup E n)
    {α : Matrix Unit Unit 𝔸ᶠ[E]} {β : Matrix Unit p 𝔸ᶠ[E]} {γ : Matrix p p 𝔸ᶠ[E]}
    (hα : ((adelicUnitaryGroup.finitePart E s (g * adelicUnitaryGroup.ofFinite E s κ) :
      GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * A.finiteSplitting.k = A.finiteSplitting.k * α)
    (hγ : ((adelicUnitaryGroup.finitePart E s (g * adelicUnitaryGroup.ofFinite E s κ) :
      GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k =
        A.finiteSplitting.k * β + D.finiteSplitting.k * γ)
    (h_ne : D.partialMean hj u T f X ≠ 0) :
    ∃ Y Z : adelicUnitaryGroup E s, AgreesOnCut D hS Y Z ∧
      ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        A.finiteSplitting.k = A.finiteSplitting.k * α ∧
      ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        A.finiteSplitting.l = A.finiteSplitting.l * α⁻¹ᴴ ∧
      ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        D.finiteSplitting.k = D.finiteSplitting.k * γ ∧
      D.partialMean hj u T f Y ≠ 0 := by
  set W := g * adelicUnitaryGroup.ofFinite E s κ
  -- the finite part of `g κ` is `n m` with `n` unipotent and `m` a Levi element of `A`
  obtain ⟨c, b, x, hx, hxα, hx₀⟩ := A.finiteSplitting.exists_eq_unipotent_mul_levi
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
    (MulEquiv.subgroupCongr unitaryGroupOf_one.symm (adelicUnitaryGroup.finitePart E s W)) hα
  set N := A.adelicUnipotent hj (0, c) (0, b)
  have hW : ((adelicUnitaryGroup.finitePart E s (N⁻¹ * W) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) =
      ((A.finiteSplitting.levi x : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
    have hx' : (adelicUnitaryGroup.finitePart E s W : GL n 𝔸ᶠ[E]) =
        (A.finiteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c b :
          GL n 𝔸ᶠ[E]) * A.finiteSplitting.levi x := by
      simpa only [MulEquiv.subgroupCongr_apply, Subgroup.coe_mul] using
        congrArg (fun y : unitaryGroupOf (1 : Matrix n n 𝔸ᶠ[E]) ↦ (y : GL n 𝔸ᶠ[E])) hx
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hx',
      adelicUnitaryGroup.coe_finitePart, adelicUnipotent_snd, inv_mul_cancel_left]
  -- the frame `k` of `D` lies in the core of `A`
  have hk : A.finiteSplitting.kCoord * D.finiteSplitting.k = 0 := by
    rw [finiteSplitting_kCoord, finiteSplitting_k D]
    simp [Matrix.mul_assoc, ← Matrix.map_mul, hAD]
  have hl : A.finiteSplitting.lCoord * D.finiteSplitting.k = 0 := by
    rw [finiteSplitting_lCoord, finiteSplitting_k D]
    simp [Matrix.mul_assoc, ← Matrix.map_mul, D.lCoord_mul_k_of_k_eq hA]
  have hXκ : AgreesOnCut D hS (X * adelicUnitaryGroup.cut E s S hS
      (adelicUnitaryGroup.ofFinite E s κ)) W := hX.mul (AgreesOnCut.cut_self _)
  have hY := (AgreesOnCut.cut_self (D := D) (hS := hS) N⁻¹).mul hXκ
  refine ⟨_, _, hY, ?_, ?_, ?_, ?_⟩
  · rw [hW, levi_mul_k, hxα]
  · rw [hW, levi_mul_l, hxα]
  · rw [hW]
    exact A.finiteSplitting.levi_mul_eq_of_mul x hk hl hγ hx₀
  -- the shear invariance removes `n`, and the level of `f` removes `κ`
  have hκS : finiteAdelicUnitaryGroup.cut E n S hS κ ∈
      integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S :=
    ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup hS hκ,
      finiteAdelicUnitaryGroup.cut_mem_supportedOn hS κ⟩
  have hYX := hXκ.mem_frameStabilizer
  have hYm := hY.mem_frameStabilizer
  rw [adelicUnipotent_inv, cut_adelicUnipotent] at hYm ⊢
  rwa [partialMean_adelicUnipotent_mul_of_shearInvariant hj hA hC hΓ hf hU h_shear hYX hYm,
    adelicUnitaryGroup.cut_apply, adelicUnitaryGroup.finitePart_ofFinite,
    D.partialMean_mul_of_forall_mul hj u T (hK _ hκS)]

end IsotropicSplitting

end TauCeti

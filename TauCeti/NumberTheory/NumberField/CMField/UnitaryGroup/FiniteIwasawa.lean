/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Iwasawa
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralWitt
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# The Iwasawa decomposition of the finite adelic unitary group

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `Ô`
its integral finite adeles, `G_f = U(1_n)(𝔸_f)` the finite adelic unitary group and
`K₀ = G_f ∩ GL_n(Ô)` its integral subgroup (`TauCeti.integralAdelicUnitaryGroup`). Let `S` be an
isotropic splitting (`TauCeti.IsotropicSplitting`) of the standard form `1_n` over `𝔸_f` along
`p`, with isotropic frame `k`, for instance the finite adelic frames
`TauCeti.IsotropicSplitting.finiteSplitting` of a rational splitting. This file proves the finite
component of the Iwasawa decomposition `G = P K_max`: for every ranking `wt` of the frame and
every `g ∈ G_f` there is `κ ∈ K₀` such that `g κ k = k b` with `b ∈ GL_p(𝔸_f)` block upper
triangular for `wt`, and `g κ` is then a unipotent element times the Levi element of `b`.

## Main results

* `TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`: the Iwasawa
  decomposition at the finite places, `g κ k = k b` with `κ ∈ K₀` and `b` block triangular.
* `TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_eq_unipotent_mul_levi`:
  the same, with `g κ = n(c, z) m(b, g₀)` a unipotent element times a Levi element.

## Method

The first statement is the abstract Witt-to-Iwasawa factorization
`TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`, with the primitive frames as
distinguished class. A left invertible frame is made primitive by a block triangular change of
basis since `Ô ⊆ 𝔸_f` is a valuation pair
(`Subring.IsValuationPair.exists_mem_blockTriangularGroup_mul_eq_map`), and two isotropic
primitive frames are carried to each other by `K₀` by Witt's theorem over `Ô`
(`TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq`, Gram matrix `0`). The second is then the
Levi decomposition `TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`.

## Provenance

The finite component of `New.Space.Splitting.exists_mem_maxCompact_actsOnFrame` and
`New.Space.Splitting.iwasawa` in `src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here the finite places are treated on their own, for any isotropic splitting of `1_n`
over `𝔸_f`.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.
* U. A. First, *Witt's extension theorem for quadratic spaces over semiperfect rings*, J. Pure
  Appl. Algebra 219 (2015), Corollary 4.9.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open IsDedekindDomain FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p α : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] [LinearOrder α]
  {A₀ : Matrix n₀ n₀ 𝔸ᶠ[E]}

/-- **The Iwasawa decomposition at the finite places.** Let `E` contain a primitive fourth and a
primitive seventh root of unity, and let `S` be an isotropic splitting of `1_n` over `𝔸_f` with
isotropic frame `k`. For every ranking `wt` of the frame and every `g ∈ G_f` there is `κ ∈ K₀` such
that `g κ k = k b` for some `b ∈ GL_p(𝔸_f)` block upper triangular for `wt`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (S : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) A₀ p) (wt : p → α)
    (g : finiteAdelicUnitaryGroup E n) :
    ∃ κ ∈ integralAdelicUnitaryGroup E n, ∃ b ∈ blockTriangularGroup 𝔸ᶠ[E] wt,
      (((g * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * S.k =
        S.k * (b : Matrix p p 𝔸ᶠ[E]) := by
  -- The distinguished frames are the primitive ones, the compact set is `K₀`.
  let P : Matrix n p 𝔸ᶠ[E] → Prop := fun X ↦ ∃ (Y : Matrix n p (integralAdeles (𝓞 E) E))
    (M : Matrix p n (integralAdeles (𝓞 E) E)), M * Y = 1 ∧ X = Y.map Subtype.val
  let C : Set (unitaryGroupOf (1 : Matrix n n 𝔸ᶠ[E])) :=
    {κ | MulEquiv.subgroupCongr unitaryGroupOf_one κ ∈ integralAdelicUnitaryGroup E n}
  have hB {X : Matrix n p 𝔸ᶠ[E]} (hX : ∃ L : Matrix p n 𝔸ᶠ[E], L * X = 1) :
      ∃ b ∈ blockTriangularGroup 𝔸ᶠ[E] wt, P (X * (b : Matrix p p 𝔸ᶠ[E])) :=
    let ⟨_, hL⟩ := hX
    (isValuationPair_integralAdeles (𝓞 E) E).exists_mem_blockTriangularGroup_mul_eq_map wt hL
  have hgram (Y : Matrix n p (integralAdeles (𝓞 E) E)) :
      (Yᴴ * Y).map Subtype.val = (Y.map Subtype.val)ᴴ * (1 : Matrix n n 𝔸ᶠ[E]) *
        Y.map Subtype.val := by
    rw [Matrix.mul_one,
      ← conjTranspose_map _ fun a ↦ (NumberField.IsCMField.coe_star_integralAdeles a).symm]
    exact Matrix.map_mul (f := (integralAdeles (𝓞 E) E).val)
  have hWitt {X Y : Matrix n p 𝔸ᶠ[E]} (hX : P X) (hY : P Y)
      (hX₀ : Xᴴ * (1 : Matrix n n 𝔸ᶠ[E]) * X = 0) (hY₀ : Yᴴ * (1 : Matrix n n 𝔸ᶠ[E]) * Y = 0) :
      ∃ κ ∈ C, ((κ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * X = Y := by
    obtain ⟨X', M, hM, rfl⟩ := hX
    obtain ⟨Y', N, hN, rfl⟩ := hY
    have h_gram : X'ᴴ * X' = Y'ᴴ * Y' :=
      Matrix.map_injective Subtype.val_injective <| by
        change (X'ᴴ * X').map Subtype.val = (Y'ᴴ * Y').map Subtype.val
        rw [hgram, hgram, hX₀, hY₀]
    obtain ⟨κ, hκ, hκX⟩ := exists_mem_integralAdelicUnitaryGroup_mul_eq h₄ h₇ hM hN h_gram
    exact ⟨MulEquiv.subgroupCongr unitaryGroupOf_one.symm κ, hκ, hκX⟩
  obtain ⟨κ, hκ, b, hb, h⟩ := S.exists_mul_mul_k_eq_k_mul_of_witt (P := P) (C := C)
    (MulEquiv.subgroupCongr unitaryGroupOf_one.symm g) hB hWitt
  exact ⟨MulEquiv.subgroupCongr unitaryGroupOf_one κ, hκ, b, hb, h⟩

/-- **The Iwasawa decomposition at the finite places, with the Levi decomposition.** Under the
hypotheses of `exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`, for a unit `j` of
`𝔸_f` with `star j = -j`, every `g ∈ G_f` has a right translate `g κ`, `κ ∈ K₀`, that is the
product `n(c, z) m(b, g₀)` of a unipotent element and the Levi element of some `b ∈ GL_p(𝔸_f)`
block upper triangular for `wt` and some `g₀` in the unitary group of the core. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq_unipotent_mul_levi {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (S : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) A₀ p) {j : 𝔸ᶠ[E]ˣ}
    (hj : star (j : 𝔸ᶠ[E]) = -j) (wt : p → α) (g : finiteAdelicUnitaryGroup E n) :
    ∃ κ ∈ integralAdelicUnitaryGroup E n, ∃ b ∈ blockTriangularGroup 𝔸ᶠ[E] wt,
      ∃ (c : Matrix n₀ p 𝔸ᶠ[E]) (z : Matrix p p 𝔸ᶠ[E]) (g₀ : unitaryGroupOf A₀),
        ((g * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) =
          ((S.unipotent hj c z * S.levi (b, g₀) : unitaryGroupOf _) : GL n 𝔸ᶠ[E]) := by
  obtain ⟨κ, hκ, b, hb, h⟩ := S.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul h₄ h₇ wt g
  obtain ⟨c, z, x, hx, hx₁, -⟩ := S.exists_eq_unipotent_mul_levi hj
    (MulEquiv.subgroupCongr unitaryGroupOf_one.symm (g * κ)) h
  obtain rfl : x.1 = b := Units.ext hx₁
  exact ⟨κ, hκ, x.1, hb, c, z, x.2, congrArg Subtype.val hx⟩

end TauCeti.IsotropicSplitting

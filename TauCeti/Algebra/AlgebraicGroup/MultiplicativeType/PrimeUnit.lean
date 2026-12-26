/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.PrimeWeilPoint
public import TauCeti.Algebra.AlgebraicGroup.PrimeUnit
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.CompactPowers
import TauCeti.NumberTheory.Padics.AlgebraicClosure.AlgebraicInteger

/-!
# Prime-units of groups of multiplicative type

Let `H` be a commutative Hopf algebra over `ℚ`, the coordinate algebra of an affine group `G`,
and let `l` be a prime. Let `L` be an algebraic extension of `ℚ`, such as a number field or the
algebraic closure `ℚ^al`. A character of `G` over `L` is a group-like element `χ` of
`L ⊗[ℚ] H`, with value `χ(γ) ∈ Lˣ` at a rational point `γ ∈ G(ℚ)`.

When `G` is of multiplicative type, for instance a torus, and `L` splits it, the characters over
`L` span `L ⊗[ℚ] H`. This file proves that a rational point `γ` of such a group is an `l`-unit
(`TauCeti.HopfAlgebra.IsPrimeUnit`) exactly when every character value `χ(γ)` is a unit at every
finite place not above `l`: some `lⁿ χ(γ)` and `lⁿ χ(γ)⁻¹` are integral over `ℤ`
(`TauCeti.HopfAlgebra.isPrimeUnit_iff_forall_characterValue`). Over `L = ℚ^al` this is the unit
condition in the definition of an `l`-Weil number (`TauCeti.IsPrimeWeilNumber`), so `l`-Weil points
of such a group are `l`-units
(`TauCeti.HopfAlgebra.IsPrimeWeilPoint.isPrimeUnit_of_groupLikeSetSpan`).
The converse fails without a further condition on the torus: on the norm-one torus of `ℚ(√3)`,
`2 + √3` is an `l`-unit for every `l`, but its conjugates have absolute values `2 ± √3`.

At a prime `v ≠ l`, the powers of `γ` are relatively compact in `G(ℚ_v)` exactly when
`‖ι (χ(γ))‖ = 1` for every character `χ` and one, equivalently every, embedding
`ι : L →ₐ[ℚ] PadicAlgCl v`
(`TauCeti.HopfAlgebra.isCompact_closure_zpowers_mapValue_iff_forall_norm_characterValue`). This
gives the description by norms (`TauCeti.HopfAlgebra.isPrimeUnit_iff_forall_norm_characterValue`).
An element of `L` has norm at most `1` under every embedding into `PadicAlgCl v`, for every
prime `v ≠ l`, exactly when it becomes integral over `ℤ` after multiplication by a power of `l`
(`TauCeti.exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one`).

## Main declarations

* `TauCeti.HopfAlgebra.isPrimeUnit_iff_forall_norm_characterValue`: on a group split by an
  algebraic extension `L` of `ℚ`, a rational point is an `l`-unit exactly when every character
  value has norm one under every embedding of `L` into `PadicAlgCl v`, for every prime `v ≠ l`.
* `TauCeti.HopfAlgebra.isPrimeUnit_iff_forall_characterValue`: equivalently, every character value
  is a unit away from `l`.
* `TauCeti.HopfAlgebra.isPrimeUnit_iff_forall_characterValue_of_multiplicativeType`: the same
  criterion over `ℚ^al` for a finite-type group of multiplicative type, in particular for a torus.
* `TauCeti.HopfAlgebra.IsPrimeWeilPoint.isPrimeUnit_of_groupLikeSetSpan`: on a group whose
  geometric characters span, every `l`-Weil point is an `l`-unit.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.2.3 and proof of Lemma 2.2.4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

variable {l : ℕ}

section General

variable {H L : Type*} [CommRing H] [_root_.HopfAlgebra ℚ H] [Field L] [Algebra ℚ L]
  [Algebra.IsAlgebraic ℚ L]

/-- **Prime-units by norms of character values.** Let `H` be a commutative Hopf algebra over `ℚ`
and `L` an algebraic extension of `ℚ` over which `H` splits: `L ⊗[ℚ] H` is spanned by its
group-like elements, the characters over `L`. A rational point `γ` is an `l`-unit exactly when,
for every prime `v ≠ l` and every embedding `ι : L →ₐ[ℚ] PadicAlgCl v`, every character value at
`γ` has norm one under `ι`. -/
theorem isPrimeUnit_iff_forall_norm_characterValue
    (hH : Subcoalgebra.groupLikeSetSpan (R := L) (C := L ⊗[ℚ] H) Set.univ = ⊤)
    {γ : WithConv (H →ₐ[ℚ] ℚ)} :
    IsPrimeUnit l γ ↔ ∀ (v : ℕ) [Fact v.Prime], v ≠ l →
      ∀ (ι : L →ₐ[ℚ] PadicAlgCl v) (χ : GroupLike L (L ⊗[ℚ] H)),
        ‖ι (χ.characterValue L (AlgHom.pointsBaseChange L γ) : L)‖ = 1 := by
  rw [isPrimeUnit_iff]
  refine forall_congr' fun v ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ⟨fun h ι ↦ ?_, ?_⟩
  · exact (isCompact_closure_zpowers_mapValue_iff_forall_norm_characterValue hH ι γ).mp h
  · -- Some embedding `L → PadicAlgCl v` exists, and any one detects compactness.
    intro h
    exact (isCompact_closure_zpowers_mapValue_iff_forall_norm_characterValue hH
      (IsAlgClosed.lift : L →ₐ[ℚ] PadicAlgCl v) γ).mpr (h _)

/-- **Prime-units by character values.** Let `l` be a prime, `H` a commutative Hopf algebra over
`ℚ`, and `L` an algebraic extension of `ℚ` such that `L ⊗[ℚ] H` is spanned by the characters over
`L`. A rational point `γ` is an `l`-unit exactly when every character value `χ(γ) ∈ Lˣ` is a unit
at every finite place not above `l`: some `lⁿ χ(γ)` and `lⁿ χ(γ)⁻¹` are integral over `ℤ`. -/
theorem isPrimeUnit_iff_forall_characterValue [Fact l.Prime]
    (hH : Subcoalgebra.groupLikeSetSpan (R := L) (C := L ⊗[ℚ] H) Set.univ = ⊤)
    {γ : WithConv (H →ₐ[ℚ] ℚ)} :
    IsPrimeUnit l γ ↔ ∀ χ : GroupLike L (L ⊗[ℚ] H), ∃ n : ℕ,
      IsIntegral ℤ ((l : L) ^ n * χ.characterValue L (AlgHom.pointsBaseChange L γ)) ∧
        IsIntegral ℤ ((l : L) ^ n * (χ.characterValue L (AlgHom.pointsBaseChange L γ) : L)⁻¹) := by
  have hl : l.Prime := Fact.out
  set g := AlgHom.pointsBaseChange L γ
  rw [isPrimeUnit_iff_forall_norm_characterValue hH]
  constructor
  · intro h χ
    obtain ⟨m, hm⟩ := (exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one hl
      (x := (χ.characterValue L g : L))).mpr fun v _ hv ι ↦ (h v hv ι χ).le
    obtain ⟨n, hn⟩ := (exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one hl
      (x := (χ.characterValue L g : L)⁻¹)).mpr
      fun v _ hv ι ↦ by rw [map_inv₀, norm_inv, h v hv ι χ, inv_one]
    -- A larger power of `l` keeps both elements integral.
    refine ⟨m + n, ?_, ?_⟩
    · rw [pow_add, mul_comm ((l : L) ^ m), mul_assoc]
      exact ((isIntegral_natCast l).pow n).mul hm
    · rw [pow_add, mul_assoc]
      exact ((isIntegral_natCast l).pow m).mul hn
  · intro h v _ hv ι χ
    obtain ⟨n, hn, hn'⟩ := h χ
    have hle := (exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one hl).mp ⟨n, hn⟩ v hv ι
    have hle' := (exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one hl).mp ⟨n, hn'⟩ v hv ι
    rw [map_inv₀, norm_inv] at hle'
    have hpos : 0 < ‖ι (χ.characterValue L g : L)‖ :=
      norm_pos_iff.mpr (((χ.characterValue L g).isUnit.map ι).ne_zero)
    exact le_antisymm hle ((inv_le_one₀ hpos).mp hle')

end General

/-- **Prime-units of a group of multiplicative type.** For a prime `l` and a finite-type affine
group `G` of multiplicative type over `ℚ`, for instance a torus, a rational point is an `l`-unit
exactly when every geometric character value at it is a unit at every finite place not above
`l`. -/
theorem isPrimeUnit_iff_forall_characterValue_of_multiplicativeType [Fact l.Prime]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} ℚ} (hG : multiplicativeTypeCommHopfAlgProperty ℚ G)
    {γ : WithConv (G.obj →ₐ[ℚ] ℚ)} :
    IsPrimeUnit l γ ↔ ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup G.obj,
      ∃ n : ℕ,
        IsIntegral ℤ ((l : AlgebraicClosure ℚ) ^ n * χ.characterValue (AlgebraicClosure ℚ)
          (AlgHom.pointsBaseChange (AlgebraicClosure ℚ) γ)) ∧
        IsIntegral ℤ ((l : AlgebraicClosure ℚ) ^ n * (χ.characterValue (AlgebraicClosure ℚ)
          (AlgHom.pointsBaseChange (AlgebraicClosure ℚ) γ) : AlgebraicClosure ℚ)⁻¹) :=
  isPrimeUnit_iff_forall_characterValue
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
      ((multiplicativeTypeCommHopfAlgProperty_iff ℚ G).mp hG))

section WeilPoint

variable {H : Type} [CommRing H] [_root_.HopfAlgebra ℚ H]

/-- On a group whose geometric characters span `ℚ^al ⊗[ℚ] H`, such as a torus, every `l`-Weil
point is an `l`-unit for a prime `l`: the character values of an `l`-Weil point are `l`-Weil
numbers, which are units at every finite place not above `l`. -/
theorem IsPrimeWeilPoint.isPrimeUnit_of_groupLikeSetSpan [Fact l.Prime]
    (hH : Subcoalgebra.groupLikeSetSpan (R := AlgebraicClosure ℚ)
      (C := AlgebraicClosure ℚ ⊗[ℚ] H) Set.univ = ⊤)
    {γ : WithConv (H →ₐ[ℚ] ℚ)} (hγ : IsPrimeWeilPoint l γ) : IsPrimeUnit l γ := by
  rw [isPrimeWeilPoint_iff_forall_characterValue hH] at hγ
  refine (isPrimeUnit_iff_forall_characterValue hH).mpr fun χ ↦ ?_
  obtain ⟨_, hw⟩ := hγ χ
  rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact hw.exists_isIntegral

end WeilPoint

end TauCeti.HopfAlgebra

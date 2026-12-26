/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.PrimeWeilPoint
public import TauCeti.Algebra.AlgebraicGroup.PrimeUnit
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.CompactPowers
import TauCeti.Algebra.Coalgebra.GroupLike.Finite
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure
import TauCeti.NumberTheory.Padics.AlgebraicClosure.AlgebraicInteger
import TauCeti.NumberTheory.WeilNumber.ComplexConj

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
It holds under the Serre condition, in the form that for a complex conjugation `c` of `ℚ^al`,
every geometric character fixed by `c` is fixed by the whole Galois group
(`TauCeti.HopfAlgebra.isPrimeWeilPoint_iff_isPrimeUnit_of_groupLikeSetSpan`). Indeed, for a
character `χ` and `g` in the Galois group, the character `g χ · c (g χ)` is then defined over `ℚ`,
so its value at an `l`-unit is a rational `l`-unit, and nonnegative since it is `|ι (g χ(γ))|²`
for the complex embedding `ι` that `c` conjugates. These rationals share a power, so they all
equal one power `l ^ w`, and `χ(γ)` is a Weil `l`-number of weight `w`.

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
* `TauCeti.HopfAlgebra.isPrimeWeilPoint_iff_isPrimeUnit_of_groupLikeSetSpan`: if moreover the
  geometric characters fixed by a complex conjugation are fixed by the whole Galois group, the
  `l`-Weil points are exactly the `l`-units.
* `TauCeti.HopfAlgebra.isPrimeWeilPoint_iff_isPrimeUnit_of_multiplicativeType`: the same for a
  finite-type group of multiplicative type, in particular for a torus.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.2.3 and Lemma 2.2.4.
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

section GaloisConjugation

/-- Let a group act on a commutative group `X`, and let `c` be an involution whose fixed points
are fixed by the whole group. Then every product `χ · c χ` is fixed by the whole group. -/
private theorem smul_mul_smul_eq {G X : Type*} [Group G] [CommGroup X]
    [MulDistribMulAction G X] {c : G} (hc : c * c = 1)
    (hS : ∀ x : X, c • x = x → ∀ σ : G, σ • x = x) (χ : X) (σ : G) :
    σ • (χ * c • χ) = χ * c • χ :=
  hS _ (by rw [smul_mul', smul_smul, hc, one_smul, mul_comm]) σ

/-- Let a group act on a commutative group `X` with finite orbits, and let `c` be an involution
whose fixed points are fixed by the whole group. Then for every `χ` and `g`, the products
`g χ · c (g χ)` and `χ · c χ` have a common power. -/
private theorem exists_pow_smul_mul_eq_pow {G X : Type*} [Group G] [CommGroup X]
    [MulDistribMulAction G X] {c : G} (hc : c * c = 1)
    (hS : ∀ x : X, c • x = x → ∀ σ : G, σ • x = x) {χ : X} (hχ : (MulAction.orbit G χ).Finite)
    (g : G) : ∃ m : ℕ, 0 < m ∧ (g • χ * c • g • χ) ^ m = (χ * c • χ) ^ m := by
  have hfix (k σ : G) : σ • (k • χ * c • k • χ) = k • χ * c • k • χ :=
    smul_mul_smul_eq hc hS _ σ
  -- With `c' = g⁻¹ c g`, the fixed quotient `δ = c' χ / c χ` of the two products is `u χ / χ` for
  -- `u = c c'`, so it is fixed by `u` and its `n`-th power is `uⁿ χ / χ`.
  set u := c * (g⁻¹ * c * g)
  have hδ : g • χ * c • g • χ / (χ * c • χ) = (g⁻¹ * c * g) • χ / c • χ := by
    rw [← hfix g g⁻¹, smul_mul', smul_smul, smul_smul, smul_smul, inv_mul_cancel, one_smul,
      mul_assoc, mul_div_mul_left_eq_div]
  have hδfix (σ : G) : σ • ((g⁻¹ * c * g) • χ / c • χ) = (g⁻¹ * c * g) • χ / c • χ := by
    rw [← hδ, smul_div', hfix, smul_mul_smul_eq hc hS]
  have hδu : u • χ / χ = (g⁻¹ * c * g) • χ / c • χ := by
    rw [← hδfix c, smul_div', smul_smul, smul_smul, hc, one_smul]
  have hufix (n : ℕ) : u ^ n • (u • χ / χ) = u • χ / χ := by
    rw [hδu, hδfix]
  have hpow (n : ℕ) : u ^ n • χ / χ = (u • χ / χ) ^ n := by
    induction n with
    | zero => rw [pow_zero, one_smul, div_self', pow_zero]
    | succ n ih =>
      rw [pow_succ, mul_smul, ← div_mul_div_cancel _ (u ^ n • χ) χ, ← smul_div', hufix, ih,
        pow_succ']
  refine ⟨MulAction.period u χ, MulAction.period_pos_of_finite_orbit hχ u, ?_⟩
  rw [← div_eq_one, ← div_pow, hδ, ← hδu, ← hpow, MulAction.pow_period_smul, div_self']

end GaloisConjugation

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

/-- If `c` is the complex conjugation of an embedding `ι` of `ℚ^al` into `ℂ`, a rational number
of the form `y · c y` is nonnegative: under `ι` it is `‖ι y‖ ^ 2`. -/
private theorem ratCast_nonneg_of_mul_apply_eq {ι : AlgebraicClosure ℚ →+* ℂ}
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hι : NumberField.ComplexEmbedding.IsConj ι c)
    {y : AlgebraicClosure ℚ} {s : ℚ} (hs : y * c y = s) : 0 ≤ s := by
  have h : ((s : ℝ) : ℂ) = ((‖ι y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_ratCast, ← map_ratCast ι, ← hs, map_mul, hι.eq, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  exact_mod_cast (Complex.ofReal_injective h).symm ▸ sq_nonneg _

/-- Let `c` be a complex conjugation of `ℚ^al` such that every geometric character fixed by `c`
is fixed by the whole Galois group. For a rational point `γ` and a geometric character `χ` with
value `α = χ(γ)`, all the products `g α · c (g α)`, for `g` in the Galois group, are one
nonnegative rational number. -/
private theorem exists_rat_forall_mul_apply_eq {c : Gal(AlgebraicClosure ℚ/ℚ)}
    (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H), c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ)
    (γ : WithConv (H →ₐ[ℚ] ℚ)) (χ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H)) :
    ∃ r : ℚ, 0 ≤ r ∧ ∀ g : Gal(AlgebraicClosure ℚ/ℚ),
      g (AlgHom.pointsBaseChange (AlgebraicClosure ℚ) γ χ) *
        c (g (AlgHom.pointsBaseChange (AlgebraicClosure ℚ) γ χ)) = r := by
  have hc2 : c * c = 1 := NumberField.mul_self_eq_one_of_mem_complexConjugations hc
  obtain ⟨ι, hι⟩ := NumberField.mem_complexConjugations_iff.mp hc
  set f := AlgHom.pointsBaseChange (AlgebraicClosure ℚ) γ
  -- Character values at `γ` are Galois equivariant, and rational for Galois-fixed characters.
  have hsmul (σ : Gal(AlgebraicClosure ℚ/ℚ)) (ψ : GroupLike (AlgebraicClosure ℚ)
      (AlgebraicClosure ℚ ⊗[ℚ] H)) : f (σ • ψ : GroupLike _ _) = σ (f ψ) := by
    rw [ScalarAut.val_smul, AlgHom.pointsBaseChange_smul]
  have hψval (ψ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H)) :
      f (ψ * c • ψ : GroupLike _ _) = f ψ * c (f ψ) := by
    rw [GroupLike.val_mul, map_mul, hsmul]
  -- The characters `g χ · c (g χ)` are fixed by `c`, hence by the whole Galois group, so their
  -- values at `γ` are rational.
  have hrat (ψ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H)) :
      ∃ r : ℚ, f ψ * c (f ψ) = r := by
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (f ψ * c (f ψ))).mpr
      fun σ ↦ by
        rw [← hψval, ← hsmul, smul_mul_smul_eq
          (X := GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H)) hc2 hS ψ σ]
    exact ⟨r, by rw [← hr, eq_ratCast]⟩
  obtain ⟨r, hr⟩ := hrat χ
  refine ⟨r, ratCast_nonneg_of_mul_apply_eq hι hr, fun g ↦ ?_⟩
  -- Some power of `g χ · c (g χ)` is that of `χ · c χ`, and both values are nonnegative.
  obtain ⟨m, hm, hpm⟩ := exists_pow_smul_mul_eq_pow
    (X := GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H)) hc2 hS
    (ScalarAut.finite_orbit_groupLike χ) g
  obtain ⟨s, hs⟩ := hrat (g • χ)
  have h := congrArg (fun ψ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H) ↦
    f ψ) hpm
  simp only [GroupLike.val_pow, map_pow] at h
  rw [hψval, hψval, hs, hr] at h
  rw [← hsmul, hs, (pow_left_inj₀ (ratCast_nonneg_of_mul_apply_eq hι hs)
    (ratCast_nonneg_of_mul_apply_eq hι hr) hm.ne').mp (by exact_mod_cast h)]

/-- **Weil points from the Serre condition**, prime-unit direction. Let `l` be a prime and `H`
a commutative Hopf algebra over `ℚ` whose geometric characters span `ℚ^al ⊗[ℚ] H`, such as the
coordinate algebra of a torus. Let `c` be a complex conjugation of `ℚ^al`, and suppose that every
geometric character fixed by `c` is fixed by the whole Galois group, which is the Serre condition
on the character lattice. Then every `l`-unit is an `l`-Weil point.

For a character `χ`, the characters `g χ · c (g χ)` are fixed by `c`, so their values at an
`l`-unit are rational; they share a power and are nonnegative, so they are one positive rational
`l`-unit, a power `l ^ w` of `l`. So `χ(γ)` is a Weil `l`-number of weight `w`. -/
theorem IsPrimeUnit.isPrimeWeilPoint_of_groupLikeSetSpan [Fact l.Prime]
    (hH : Subcoalgebra.groupLikeSetSpan (R := AlgebraicClosure ℚ)
      (C := AlgebraicClosure ℚ ⊗[ℚ] H) Set.univ = ⊤)
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H), c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ)
    {γ : WithConv (H →ₐ[ℚ] ℚ)} (hγ : IsPrimeUnit l γ) : IsPrimeWeilPoint l γ := by
  have hl : l.Prime := Fact.out
  obtain ⟨ι, hι⟩ := NumberField.mem_complexConjugations_iff.mp hc
  have hunit := (isPrimeUnit_iff_forall_characterValue hH).mp hγ
  have hnorm := (isPrimeUnit_iff_forall_norm_characterValue hH).mp hγ
  rw [isPrimeWeilPoint_iff_forall_characterValue hH]
  intro χ
  rw [GroupLike.val_characterValue, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.comp_apply,
    ← AlgHom.pointsBaseChange_def]
  obtain ⟨r, hr0, hall⟩ := exists_rat_forall_mul_apply_eq hc hS γ χ
  have hr := hall 1
  rw [AlgEquiv.one_apply] at hr
  -- `r = χ(γ) · c χ(γ)` is a nonnegative rational unit away from `l`, so it is a power of `l`.
  obtain ⟨w, hw | hw⟩ := Padic.forall_norm_rat_eq_one_iff_exists_zpow (l := l) (q := r) |>.mp
    fun p hp ↦ by
      have : Fact (p : ℕ).Prime := ⟨p.prop⟩
      have h := hnorm p hp (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) (χ * c • χ)
      rwa [GroupLike.val_characterValue, GroupLike.val_mul, map_mul, ScalarAut.val_smul,
        AlgHom.pointsBaseChange_smul, hr, map_ratCast,
        ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends] at h
  swap
  · rw [hw, Left.nonneg_neg_iff] at hr0
    exact absurd hr0 (not_le.mpr (zpow_pos (by exact_mod_cast hl.pos) w))
  refine ⟨w, ?_, ?_⟩
  · have h := (isWeilNumber_iff_forall_mul_apply_eq hι (q := (l : ℚ)) (n := w)).mpr
      ⟨by exact_mod_cast hl.one_lt, fun g ↦ by rw [hall g, hw, Rat.cast_zpow, Rat.cast_natCast]⟩
    rwa [Rat.cast_natCast] at h
  · simpa only [GroupLike.val_characterValue] using hunit χ

/-- **Weil points from the Serre condition.** Let `l` be a prime and `H` a commutative Hopf
algebra over `ℚ` whose geometric characters span `ℚ^al ⊗[ℚ] H`, such as the coordinate algebra
of a torus. If, for a complex conjugation `c` of `ℚ^al`, every geometric character fixed by `c`
is fixed by the whole Galois group, then the `l`-Weil points are exactly the `l`-units. -/
theorem isPrimeWeilPoint_iff_isPrimeUnit_of_groupLikeSetSpan [Fact l.Prime]
    (hH : Subcoalgebra.groupLikeSetSpan (R := AlgebraicClosure ℚ)
      (C := AlgebraicClosure ℚ ⊗[ℚ] H) Set.univ = ⊤)
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H), c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ)
    {γ : WithConv (H →ₐ[ℚ] ℚ)} : IsPrimeWeilPoint l γ ↔ IsPrimeUnit l γ :=
  ⟨fun h ↦ h.isPrimeUnit_of_groupLikeSetSpan hH,
    fun h ↦ h.isPrimeWeilPoint_of_groupLikeSetSpan hH hc hS⟩

end WeilPoint

/-- **Weil points of a group of multiplicative type with the Serre condition.** Let `l` be a
prime and `G` a finite-type affine group of multiplicative type over `ℚ`, for instance a torus.
If, for a complex conjugation `c` of `ℚ^al`, every geometric character of `G` fixed by `c` is
fixed by the whole Galois group, then the `l`-Weil points of `G` are exactly its `l`-units. -/
theorem isPrimeWeilPoint_iff_isPrimeUnit_of_multiplicativeType [Fact l.Prime]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} ℚ} (hG : multiplicativeTypeCommHopfAlgProperty ℚ G)
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup G.obj, c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ)
    {γ : WithConv (G.obj →ₐ[ℚ] ℚ)} : IsPrimeWeilPoint l γ ↔ IsPrimeUnit l γ :=
  isPrimeWeilPoint_iff_isPrimeUnit_of_groupLikeSetSpan
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
      ((multiplicativeTypeCommHopfAlgProperty_iff ℚ G).mp hG)) hc hS

end TauCeti.HopfAlgebra

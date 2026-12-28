/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NatAntidiagonal
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Mass
public import TauCeti.CategoryTheory.Groupoid.Mass.Pi
public import TauCeti.FieldTheory.FunctionField.Zeta.Basic
import TauCeti.Data.Finsupp.Weight
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.PowerSeries.InvOneSubPow
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.PiTopology.Rescale
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The mass of torsion sheaves on a curve over a finite field

Let `F / k` be an algebraic function field over a finite field with `q` elements, and let `X` be the
complete regular curve with function field `F`, whose closed points are the places of `F`. A
torsion coherent sheaf on `X` is the direct sum of its stalks, so it is the same thing as a family
of modules `M P` of finite length over the local rings `𝒪_P`, almost all of them zero, and a
morphism is a family of `𝒪_P`-linear maps. This file works with these families. The degree of the
sheaf, `dim_k H⁰(X, M)`, is `∑_P deg P * length (M P)`. The comparison with sheaves of modules on a
scheme `X` is not made here.

For each `l` there are finitely many torsion sheaves of degree `l` up to isomorphism. Their mass
`vol(Coh_{0,l}) = ∑_{[M]} 1 / |Aut M|` is `TauCeti.groupoidMass` of the category
`TauCeti.torsionSheafOfDegree k F l`, and the generating series of these masses is an infinite
product of values of the zeta series:

`∑_{l ≥ 0} vol(Coh_{0,l}) sˡ = ∏_{i ≥ 1} Z_F(q⁻ⁱ s)`.

The proof has two steps. Sorting a torsion sheaf by its support writes the left side `M(s)` as the
product over the places `P` of the mass series of the modules of finite length over `𝒪_P`, which is
`U(q_P⁻¹ s ^ deg P)` with `q_P = q ^ deg P` and `U(t) = ∑ₙ tⁿ / (q_P⁻¹; q_P⁻¹)ₙ`. The shift identity
`(1 - t) U(t) = U(q_P⁻¹ t)` turns this Euler product and that of `Z_F` into the functional equation
`M(s) = Z_F(q⁻¹ s) M(q⁻¹ s)`, and iterating it gives the infinite product.

Comparing coefficients in the functional equation gives a recursion for the masses,
`q ^ l * vol(Coh_{0,l}) = ∑_{i + j = l} A_i * vol(Coh_{0,j})`, with `A_i` the number of effective
divisors of degree `i`. In degree one the mass is `N₁ / (q - 1)`: the torsion sheaves of degree one
are the skyscrapers at the `N₁` rational points, each with automorphism group `kˣ`.

## Main definitions

* `TauCeti.torsionSheafOfDegree k F l`: the torsion sheaves of degree `l`, as families of modules.
* `TauCeti.torsionMassSeries k F`: the generating series `∑_l vol(Coh_{0,l}) Xˡ ∈ ℚ⟦X⟧`.

## Main results

* `TauCeti.torsionSheafOfDegree_eq_piOfWeight`: torsion sheaves as families of total weight `l`.
* `TauCeti.torsionSheafOfDegree_iff_finite`: the defining conditions, spelled out.
* `TauCeti.finite_isomorphismClasses_torsionSheafOfDegree`: finitely many isomorphism classes.
* `TauCeti.hasProd_torsionMassSeries`: the Euler product over the places.
* `TauCeti.torsionMassSeries_eq_mul`: the functional equation `M(X) = Z_F(q⁻¹ X) M(q⁻¹ X)`.
* `TauCeti.hasProd_rescale_zetaSeries`: `M(X) = ∏_{i ≥ 1} Z_F(q⁻ⁱ X)`.
* `TauCeti.natCard_pow_mul_groupoidMass_torsionSheafOfDegree`: the recursion for the masses.
* `TauCeti.groupoidMass_torsionSheafOfDegree_zero`, `TauCeti.groupoidMass_torsionSheafOfDegree_one`:
  the masses in degrees zero and one.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §4.2, Theorem 4.1, and Appendix A.
* H. Cohen and H. W. Lenstra, *Heuristics on class groups of number fields*, in *Number Theory
  Noordwijkerhout 1983*, Lecture Notes in Math. 1068, Springer, 1984, §3 (the analogous product of
  zeta values for the finite modules over a ring of integers).
-/

public section

open CategoryTheory Finset PowerSeries
open scoped PowerSeries.WithPiTopology

universe v u

namespace TauCeti

section Defs

variable (k : Type v) (F : Type u) [Field k] [Field F] [Algebra k F]

/-- **Torsion sheaves of degree `l`** on the complete regular curve with function field `F / k`,
given by their stalks: the families of modules `M P` over the local rings `𝒪_P` of the places, of
finite length `ν P` and almost all zero, with `∑_P ν P * deg P = l`. As a full subcategory of
families of modules, its morphisms are the families of `𝒪_P`-linear maps. -/
def torsionSheafOfDegree (l : ℕ) : ObjectProperty (∀ P : Place k F, ModuleCat.{u} P.integers) :=
  piOfWeight (fun P n ↦ ModuleCat.hasLength P.integers n) Place.degree l

/-- The torsion sheaves of degree `l` are the families of total weight `l`, for the grading of
modules by length and the places weighted by their degrees. This makes the general results on
`TauCeti.piOfWeight` available for torsion sheaves. -/
theorem torsionSheafOfDegree_eq_piOfWeight (l : ℕ) :
    torsionSheafOfDegree k F l =
      piOfWeight (fun P n ↦ ModuleCat.hasLength P.integers n) Place.degree l :=
  (rfl)

/-- **The mass series of torsion sheaves** `∑_{l ≥ 0} vol(Coh_{0,l}) Xˡ`, where `vol(Coh_{0,l})` is
the sum of `1 / |Aut M|` over the isomorphism classes of torsion sheaves `M` of degree `l`. -/
noncomputable def torsionMassSeries : ℚ⟦X⟧ :=
  mk fun l ↦ groupoidMass (torsionSheafOfDegree k F l).FullSubcategory

variable {k F}

/-- A family of modules is a torsion sheaf of degree `l` exactly when its lengths are given by an
effective divisor of degree `l`. -/
@[simp]
theorem torsionSheafOfDegree_iff {l : ℕ} {M : ∀ P : Place k F, ModuleCat.{u} P.integers} :
    torsionSheafOfDegree k F l M ↔ ∃ ν : Place k F →₀ ℕ,
      (∀ P, Module.length P.integers (M P) = ν P) ∧ Finsupp.weight Place.degree ν = l := by
  simp_rw [torsionSheafOfDegree_eq_piOfWeight, piOfWeight_iff, ModuleCat.hasLength_iff]

/-- A family of modules `M P` over the local rings of the places is a torsion sheaf of degree `l`
exactly when every `M P` has finite length, only finitely many are nonzero, and
`∑_P deg P * length (M P) = l`. -/
theorem torsionSheafOfDegree_iff_finite {l : ℕ} {M : ∀ P : Place k F, ModuleCat.{u} P.integers} :
    torsionSheafOfDegree k F l M ↔ (∀ P, IsFiniteLength P.integers (M P)) ∧
      {P | Nontrivial (M P)}.Finite ∧
        ∑ᶠ P, P.degree * (Module.length P.integers (M P)).toNat = l := by
  rw [torsionSheafOfDegree_iff]
  have hsupp (P : Place k F) (h : (Module.length P.integers (M P)).toNat ≠ 0) :
      Nontrivial (M P) :=
    Module.length_pos_iff.mp (pos_of_ne_zero fun h0 ↦ h (by rw [h0, ENat.toNat_zero]))
  constructor
  · rintro ⟨ν, hν, hl⟩
    refine ⟨fun P ↦ Module.length_ne_top_iff.mp (hν P ▸ ENat.natCast_ne_top _),
      ν.support.finite_toSet.subset fun P (hP : Nontrivial (M P)) ↦ ?_, ?_⟩
    · have := Module.length_pos_iff (R := P.integers).mpr hP
      rw [hν, Nat.cast_pos] at this
      exact Finsupp.mem_support_iff.mpr this.ne'
    · simp_rw [hν, ENat.toNat_natCast]
      rw [← hl, Finsupp.weight_eq_finsum]
      exact finsum_congr fun P ↦ by rw [smul_eq_mul, mul_comm]
  · rintro ⟨hM, hfin, hl⟩
    let ν : Place k F →₀ ℕ := .ofSupportFinite
      (fun P ↦ (Module.length P.integers (M P)).toNat) (hfin.subset hsupp)
    refine ⟨ν, fun P ↦ (ENat.natCast_toNat (Module.length_ne_top_iff.mpr (hM P))).symm, ?_⟩
    rw [← hl, Finsupp.weight_eq_finsum]
    exact finsum_congr fun P ↦ by rw [smul_eq_mul, mul_comm, Finsupp.ofSupportFinite_coe]

/-- The degree of a torsion sheaf is well defined. -/
theorem torsionSheafOfDegree.unique {l l' : ℕ} {M : ∀ P : Place k F, ModuleCat.{u} P.integers}
    (h : torsionSheafOfDegree k F l M) (h' : torsionSheafOfDegree k F l' M) : l = l' := by
  obtain ⟨-, -, rfl⟩ := torsionSheafOfDegree_iff_finite.mp h
  exact (torsionSheafOfDegree_iff_finite.mp h').2.2

instance (l : ℕ) : (torsionSheafOfDegree k F l).IsClosedUnderIsomorphisms :=
  torsionSheafOfDegree_eq_piOfWeight k F l ▸ inferInstance

@[simp]
theorem coeff_torsionMassSeries (l : ℕ) :
    coeff l (torsionMassSeries k F) =
      groupoidMass (torsionSheafOfDegree k F l).FullSubcategory := by
  rw [torsionMassSeries, coeff_mk]

end Defs

variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F]

/-- The torsion sheaves of degree zero, being zero, have mass one. -/
@[simp]
theorem groupoidMass_torsionSheafOfDegree_zero (hF : IsFunctionField k F) :
    groupoidMass (torsionSheafOfDegree k F 0).FullSubcategory = 1 :=
  groupoidMass_piOfWeight_zero
    (P := fun (P : Place k F) n ↦ ModuleCat.hasLength.{u} P.integers n)
    (m := fun P ↦ ⟨P.degree, P.one_le_degree_of_isFunctionField hF⟩) fun _ _ ↦
      ModuleCat.hasLength_zero_iff

/-- The mass series of torsion sheaves has constant coefficient one. -/
@[simp]
theorem constantCoeff_torsionMassSeries (hF : IsFunctionField k F) :
    constantCoeff (torsionMassSeries k F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_torsionMassSeries,
    groupoidMass_torsionSheafOfDegree_zero hF]

variable [Finite k]

/-- Over a finite constant field there are finitely many torsion sheaves of each degree up to
isomorphism. -/
theorem finite_isomorphismClasses_torsionSheafOfDegree (hF : IsFunctionField k F) (l : ℕ) :
    Finite (_root_.Quotient (isIsomorphicSetoid (torsionSheafOfDegree k F l).FullSubcategory)) :=
  finite_isomorphismClasses_piOfWeight
    (P := fun (P : Place k F) n ↦ ModuleCat.hasLength.{u} P.integers n)
    (m := fun P ↦ ⟨P.degree, P.one_le_degree_of_isFunctionField hF⟩)
    (fun _ _ ↦ ModuleCat.hasLength_zero_iff.mp)
    (Place.finite_setOf_degree_le hF l)

/-- **The Euler product of the mass series of torsion sheaves.** The factor at a place `P` of degree
`d` is the mass series `∑ₙ (q⁻ᵈ)ⁿ / (q⁻ᵈ; q⁻ᵈ)ₙ X ^ (d n)` of the torsion sheaves supported at
`P`. -/
theorem hasProd_torsionMassSeries (hF : IsFunctionField k F) :
    HasProd (fun P : Place k F ↦ expand P.degree
        (Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF))
        (rescale ((Nat.card k : ℚ)⁻¹ ^ P.degree)
          (qPochhammerInvSeries ((Nat.card k : ℚ)⁻¹ ^ P.degree))))
      (torsionMassSeries k F) := by
  have (P : Place k F) : Finite (IsLocalRing.ResidueField P.integers) :=
    have := P.finiteDimensional_residueField hF
    Module.finite_of_finite k
  have h := hasProd_mk_groupoidMass_piOfWeight
    (P := fun (P : Place k F) n ↦ ModuleCat.hasLength.{u} P.integers n)
    (fun P m n M ↦ ModuleCat.hasLength.unique)
    (fun P M ↦ ModuleCat.hasLength_zero_iff)
    (m := fun P ↦ ⟨P.degree, P.one_le_degree_of_isFunctionField hF⟩)
    (Place.finite_setOf_degree_le hF)
  refine h.congr_fun fun P ↦ ?_
  have := P.finiteDimensional_residueField hF
  rw [ModuleCat.mk_groupoidMass_hasLength, P.natCard_residueField, Nat.cast_pow, inv_pow]
  -- The exponent on the right is the value of the positive integer `⟨P.degree, _⟩`.
  simp only [PNat.mk_coe]

/-- **The functional equation of the mass series** `M` of torsion sheaves:
`M(X) = Z_F(q⁻¹ X) M(q⁻¹ X)`. -/
theorem torsionMassSeries_eq_mul (hF : IsFunctionField k F) :
    torsionMassSeries k F =
      rescale (Nat.card k : ℚ)⁻¹ ((zetaSeries k F).map (Int.castRingHom ℚ)) *
        rescale (Nat.card k : ℚ)⁻¹ (torsionMassSeries k F) := by
  set r := (Nat.card k : ℚ)⁻¹
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast Finite.one_lt_card)
  have hM := hasProd_torsionMassSeries hF
  have hZ := ((hasProd_zetaSeries hF).map (PowerSeries.map (Int.castRingHom ℚ))
    (WithPiTopology.continuous_map continuous_of_discreteTopology)).map (rescale r)
      (WithPiTopology.continuous_coe_rescale r)
  refine hM.unique ((hZ.mul (hM.map (rescale r)
    (WithPiTopology.continuous_coe_rescale r))).congr_fun fun P ↦ ?_)
  have hd : P.degree ≠ 0 := Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF)
  -- At `P` this is the shift identity `(1 - X) U(X) = U(r ^ deg P X)`.
  have h := one_sub_X_mul_qPochhammerInvSeries (q := r ^ P.degree) fun n ↦
    (sub_ne_zero.mpr (pow_lt_one₀ (by positivity) (pow_lt_one₀ (by positivity) hr1 hd)
      n.succ_ne_zero).ne').isUnit
  have hinv : (↑(invOneSubPow ℚ 1) : ℚ⟦X⟧) * (1 - X) = 1 := by
    have h := (invOneSubPow ℚ 1).val_inv
    rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have h' : qPochhammerInvSeries (r ^ P.degree) = ↑(invOneSubPow ℚ 1) *
      rescale (r ^ P.degree) (qPochhammerInvSeries (r ^ P.degree)) := by
    rw [← h, ← mul_assoc, hinv, one_mul]
  simp only [Function.comp_apply]
  rw [map_expand, map_invOneSubPow, rescale_expand, rescale_expand, ← map_mul, ← map_mul, ← h']

/-- **The mass of torsion sheaves as a product of zeta values**:
`∑_{l ≥ 0} vol(Coh_{0,l}) Xˡ = ∏_{i ≥ 1} Z_F(q⁻ⁱ X)`, converging for the coefficientwise topology of
`ℚ⟦X⟧`, with the usual topology on `ℚ` (Schiffmann, Theorem 4.1). -/
theorem hasProd_rescale_zetaSeries (hF : IsFunctionField k F) :
    HasProd (fun i : ℕ ↦ rescale ((Nat.card k : ℚ)⁻¹ ^ (i + 1))
      ((zetaSeries k F).map (Int.castRingHom ℚ))) (torsionMassSeries k F) :=
  WithPiTopology.hasProd_rescale_pow
    (by
      rw [norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Finite.one_lt_card))
    (constantCoeff_torsionMassSeries hF) (torsionMassSeries_eq_mul hF)

/-- **The recursion for the masses of torsion sheaves**:
`q ^ l * vol(Coh_{0,l}) = ∑_{i + j = l} A_i * vol(Coh_{0,j})`, where `A_i` is the number of
effective divisors of degree `i`. The term `i = 0` on the right is `vol(Coh_{0,l})`. -/
theorem natCard_pow_mul_groupoidMass_torsionSheafOfDegree (hF : IsFunctionField k F) (l : ℕ) :
    (Nat.card k : ℚ) ^ l * groupoidMass (torsionSheafOfDegree k F l).FullSubcategory =
      ∑ p ∈ antidiagonal l, (effectiveDivisorCount k F p.1 : ℚ) *
        groupoidMass (torsionSheafOfDegree k F p.2).FullSubcategory := by
  have hq : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := congrArg (coeff l) (torsionMassSeries_eq_mul hF)
  rw [coeff_mul, coeff_torsionMassSeries] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, coeff_rescale, coeff_rescale, coeff_map,
    coeff_torsionMassSeries, coeff_zetaSeries, pow_add, Int.coe_castRingHom, Int.cast_natCast,
    inv_pow, inv_pow]
  field_simp

/-- The torsion sheaves of degree one have mass `N₁ / (q - 1)`, where `N₁` is the number of rational
places. -/
theorem groupoidMass_torsionSheafOfDegree_one (hF : IsFunctionField k F) :
    groupoidMass (torsionSheafOfDegree k F 1).FullSubcategory =
      (pointCount k F 1 : ℚ) / (Nat.card k - 1) := by
  have hq : (Nat.card k : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast Finite.one_lt_card.ne')
  have h := natCard_pow_mul_groupoidMass_torsionSheafOfDegree hF 1
  have hA := mul_effectiveDivisorCount_eq_sum hF 1
  simp only [Icc_self, sum_singleton, one_mul, Nat.sub_self,
    effectiveDivisorCount_zero hF, mul_one] at hA
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_one, pow_one, hA,
    effectiveDivisorCount_zero hF, groupoidMass_torsionSheafOfDegree_zero hF] at h
  rw [eq_div_iff hq]
  linear_combination h

end TauCeti

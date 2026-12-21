/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Character
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.NormalizedMap

/-!
# The Weyl modules of `SL₂`: formal character, simple head and radical

Let `R_d = k[x, y]_d` be the binary forms of degree `d` over a field `k`, a rational
representation of `SL₂` (`TauCeti.SpecialLinear.binaryForms`). Classically `R_d` is the induced
module `∇(d)`, its dual representation `R_d*` is the Weyl module `Δ(d)`, and the socle of `R_d`
(`TauCeti.SpecialLinear.binaryFormsSocle`) is the simple module `L(d)`. The normalized morphism
`R_d* → R_d` (`TauCeti.SpecialLinear.dualBinaryFormsHom`) has image the socle, and its kernel is
the unique maximal proper subrepresentation of `R_d*`, the radical of the Weyl module.

This file computes the action of the diagonal torus `T = {diag(t, t⁻¹)}` on the Weyl module and
on its radical.

* The Weyl module has the formal character `e(d) + e(d - 2) + ⋯ + e(-d)` of the induced module,
  the Weyl character of highest weight `d`, in every characteristic. Duality negates the weights
  (`TauCeti.DiagonalizableGroup.formalCharacter_dual`), and this set of weights is symmetric.
* The normalized morphism, with its codomain restricted to the socle, is a surjective morphism of
  representations `R_d* → L(d)` with the same kernel
  (`TauCeti.SpecialLinear.dualBinaryFormsSocleHom`): the simple module `L(d)` is the head of the
  Weyl module.
* The radical has the character of the Weyl module minus the character of the simple module: its
  weights are the `d - 2i` for the `0 ≤ i ≤ d` whose binomial coefficient `d choose i` vanishes in
  `k`, each of multiplicity one. Its dimension is the number of these `i`; in characteristic `p`
  it is `d + 1 - ∏ⱼ (dⱼ + 1)`, for the base-`p` digits `dⱼ` of `d`.

In characteristic zero no binomial coefficient vanishes, so the radical is zero; the normalized
morphism is then bijective (`TauCeti.SpecialLinear.dualBinaryFormsHom_bijective_of_charZero`). In
characteristic `2` the Weyl module of highest weight `2` has the weights `2, 0, -2` and dimension
`3`, its simple head has the weights `±2` only
(`TauCeti.SpecialLinear.formalCharacter_binaryFormsSocle_two_of_charP_two`), and its radical is
the line of weight `0`: the normalized morphism `R_2* → R_2` has a one-dimensional kernel, so a
Weyl module need not be simple.

A character of `T` is written `TauCeti.SplitTorus.weightCharacter fun _ ↦ n`, the character
`diag(t, t⁻¹) ↦ tⁿ`, for an integer `n`.

## Main declarations

* `TauCeti.SpecialLinear.formalCharacter_dual_binaryForms`: the formal character of the dual
  binary forms of degree `d` is `∑ i ≤ d, e(d - 2i)`.
* `TauCeti.SpecialLinear.dualBinaryFormsSocleHom`: the normalized morphism as a morphism from the
  dual binary forms onto the socle of the binary forms, with
  `TauCeti.SpecialLinear.dualBinaryFormsSocleHom_surjective` and
  `TauCeti.SpecialLinear.ker_dualBinaryFormsSocleHom`.
* `TauCeti.SpecialLinear.formalCharacter_ker_dualBinaryFormsHom`: the formal character of the
  kernel of the normalized morphism is the sum of the `e(d - 2i)` with `d choose i` zero in `k`;
  `TauCeti.SpecialLinear.formalCharacter_ker_dualBinaryFormsHom_of_charP` restates it in
  characteristic `p`.
* `TauCeti.SpecialLinear.finrank_ker_dualBinaryFormsHom_add_finrank_binaryFormsSocle`: the
  dimensions of the kernel and of the socle add up to `d + 1`;
  `TauCeti.SpecialLinear.finrank_ker_dualBinaryFormsHom`: the dimension of the kernel is the
  number of `i ≤ d` with `d choose i` zero in `k`;
  `TauCeti.SpecialLinear.finrank_ker_dualBinaryFormsHom_add_prod_digits` is the digit formula in
  characteristic `p`.
* `TauCeti.SpecialLinear.formalCharacter_ker_dualBinaryFormsHom_two_of_charP_two` and
  `TauCeti.SpecialLinear.finrank_ker_dualBinaryFormsHom_two_of_charP_two`: the example in
  characteristic `2`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, 2.13 and 2.14
  (Weyl modules and their simple heads), 2.16 (the example of `SL₂`) and 5.7 (formal characters).
-/

public section

open Module

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] polynomialComodule Comodule.dual

variable (k : Type u) [Field k] (d : ℕ)

/-! ### The formal character of the Weyl module -/

/-- **The formal character of the dual binary forms.** On the diagonal torus `{diag(t, t⁻¹)}` of
`SL₂` the dual `R_d*` of the binary forms of degree `d`, the Weyl module of highest weight `d`,
has the formal character `e(d) + e(d - 2) + ⋯ + e(-d)` of the binary forms themselves, in every
characteristic. -/
theorem formalCharacter_dual_binaryForms :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (Module.Dual k (binaryForms k d)) :=
      Comodule.Corestrict (M := Module.Dual k (binaryForms k d))
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))
        (Module.Dual k (binaryForms k d)) =
      ∑ i ∈ Finset.range (d + 1),
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) 1 := by
  -- Inversion of characters is a monoid homomorphism, so it acts on the character termwise.
  have hinv : (fun x : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) ↦ x⁻¹) = ⇑invMonoidHom :=
    coe_invMonoidHom.symm
  rw [DiagonalizableGroup.formalCharacter_dual (diagonalTorusCoordinateMap 1 k).hom,
    formalCharacter_binaryForms, hinv, ← MonoidAlgebra.mapDomainRingHom_apply, map_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  -- Inverting the weight `d - 2(d - i)` gives the weight `d - 2i`.
  have hw : (-fun _ : ULift.{u} (Fin 1) ↦ (d : ℤ) - 2 * ((d + 1 - 1 - i : ℕ) : ℤ)) =
      fun _ ↦ (d : ℤ) - 2 * i := by
    funext
    have := Finset.mem_range.mp hi
    simp only [Pi.neg_apply]
    omega
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, invMonoidHom_apply,
    ← SplitTorus.weightCharacter_neg, hw]

/-! ### The simple head of the Weyl module -/

/-- **The projection of the dual binary forms onto the socle of the binary forms.** The
normalized morphism `R_d* → R_d` of representations of `SL₂`, with its codomain restricted to the
socle of `R_d`, which is its image. Classically it is the projection of the Weyl module `Δ(d)`
onto its simple head `L(d)`. -/
noncomputable def dualBinaryFormsSocleHom :
    Comodule.Hom k (coordinateHopfAlgebra k 2) (Module.Dual k (binaryForms k d))
      (binaryFormsSocle k d) :=
  ((Subcomodule.subtype (binaryForms k d)).comp (dualBinaryFormsHom k d)).codRestrict
    (binaryFormsSocle k d) fun φ ↦ by
      rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
      exact coe_dualBinaryFormsHom_mem_binaryFormsSocle φ

variable {k d}

/-- The projection `R_d* → L(d)` is the normalized morphism `R_d* → R_d`, read in the socle. -/
@[simp]
theorem coe_dualBinaryFormsSocleHom_apply (φ : Module.Dual k (binaryForms k d)) :
    (dualBinaryFormsSocleHom k d φ : MvPolynomial (Fin 2) k) =
      (dualBinaryFormsHom k d φ : binaryForms k d) := by
  rw [dualBinaryFormsSocleHom, Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
    Subcomodule.subtype_apply]

variable (k d)

/-- **The socle of the binary forms is a quotient of the dual binary forms.** The projection
`R_d* → L(d)` is surjective. -/
theorem dualBinaryFormsSocleHom_surjective :
    Function.Surjective (dualBinaryFormsSocleHom k d) := by
  rintro ⟨f, hf⟩
  have hmem : (⟨f, binaryFormsSocle_le_binaryForms hf⟩ : binaryForms k d) ∈
      (dualBinaryFormsHom k d).range := by
    rw [range_dualBinaryFormsHom, Subcomodule.mem_comap, Subcomodule.subtype_apply]
    exact hf
  obtain ⟨φ, hφ⟩ := Comodule.Hom.mem_range.mp hmem
  exact ⟨φ, Subtype.ext <| by rw [coe_dualBinaryFormsSocleHom_apply, hφ]⟩

/-- The projection `R_d* → L(d)` has the kernel of the normalized morphism `R_d* → R_d`, the
unique maximal proper subrepresentation of the dual binary forms. -/
@[simp]
theorem ker_dualBinaryFormsSocleHom :
    (dualBinaryFormsSocleHom k d).ker = (dualBinaryFormsHom k d).ker := by
  ext φ
  rw [Comodule.Hom.mem_ker, Comodule.Hom.mem_ker, ← Subtype.coe_inj,
    coe_dualBinaryFormsSocleHom_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_eq_zero]

/-! ### The radical of the Weyl module -/

/-- **The formal character of the radical of the Weyl module.** On the diagonal torus of `SL₂`
the kernel of the normalized morphism `R_d* → R_d` has as formal character the sum of the
`e(d - 2i)` over the `0 ≤ i ≤ d` whose binomial coefficient `d choose i` vanishes in `k`. This
is the formal character of the dual binary forms minus that of the socle of the binary forms. -/
theorem formalCharacter_ker_dualBinaryFormsHom [DecidableEq k] :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (dualBinaryFormsHom k d).ker :=
      Comodule.Corestrict (M := (dualBinaryFormsHom k d).ker)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))
        (dualBinaryFormsHom k d).ker =
      ∑ i ∈ (Finset.range (d + 1)).filter fun i ↦ (d.choose i : k) = 0,
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) 1 := by
  have h := Comodule.formalCharacter_corestrict_ker_add_formalCharacter
    (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom (dualBinaryFormsSocleHom k d)
    (dualBinaryFormsSocleHom_surjective k d)
  rw [ker_dualBinaryFormsSocleHom, formalCharacter_dual_binaryForms,
    formalCharacter_binaryFormsSocle, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (d + 1)) fun i ↦ (d.choose i : k) = 0] at h
  exact add_right_cancel h

/-- **The formal character of the radical of the Weyl module in characteristic `p`** is the sum
of the `e(d - 2i)` over the `0 ≤ i ≤ d` whose binomial coefficient `d choose i` is divisible by
`p`. -/
theorem formalCharacter_ker_dualBinaryFormsHom_of_charP (p : ℕ) [CharP k p] :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (dualBinaryFormsHom k d).ker :=
      Comodule.Corestrict (M := (dualBinaryFormsHom k d).ker)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))
        (dualBinaryFormsHom k d).ker =
      ∑ i ∈ (Finset.range (d + 1)).filter fun i ↦ p ∣ d.choose i,
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) 1 := by
  classical
  rw [formalCharacter_ker_dualBinaryFormsHom,
    Finset.filter_congr fun i _ ↦ CharP.cast_eq_zero_iff k p (d.choose i)]

/-- **The dimensions of the radical and of the head of the Weyl module add up to `d + 1`.** The
kernel of the normalized morphism `R_d* → R_d` and the socle of the binary forms of degree `d`
have dimensions adding up to the dimension `d + 1` of the dual binary forms. -/
theorem finrank_ker_dualBinaryFormsHom_add_finrank_binaryFormsSocle :
    finrank k (dualBinaryFormsHom k d).ker + finrank k (binaryFormsSocle k d).toSubmodule =
      d + 1 := by
  have hsurj : Function.Surjective (dualBinaryFormsSocleHom k d).toLinearMap := by
    rw [Comodule.Hom.coe_toLinearMap]
    exact dualBinaryFormsSocleHom_surjective k d
  have h := (dualBinaryFormsSocleHom k d).toLinearMap.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
    finrank_binaryForms, ← Comodule.Hom.ker_toSubmodule, ker_dualBinaryFormsSocleHom,
    ← (dualBinaryFormsHom k d).ker.toSubmoduleEquiv.finrank_eq,
    (binaryFormsSocle k d).toSubmoduleEquiv.finrank_eq, add_comm] at h

/-- **The dimension of the radical of the Weyl module.** The kernel of the normalized morphism
`R_d* → R_d` has dimension the number of `n ≤ d` for which `d choose n` vanishes in `k`. -/
theorem finrank_ker_dualBinaryFormsHom [DecidableEq k] :
    finrank k (dualBinaryFormsHom k d).ker =
      ((Finset.range (d + 1)).filter fun n ↦ (d.choose n : k) = 0).card := by
  have h := finrank_ker_dualBinaryFormsHom_add_finrank_binaryFormsSocle k d
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range (d + 1))
    fun n ↦ (d.choose n : k) = 0
  rw [finrank_binaryFormsSocle] at h
  rw [Finset.card_range] at hcard
  exact Nat.add_right_cancel (h.trans hcard.symm)

/-- **The dimension of the radical of the Weyl module in characteristic `p`.** The kernel of the
normalized morphism `R_d* → R_d` and the simple module of highest weight `d`, of dimension
`∏ⱼ (dⱼ + 1)` for the base-`p` digits `dⱼ` of `d`, have dimensions adding up to `d + 1`. -/
theorem finrank_ker_dualBinaryFormsHom_add_prod_digits (p : ℕ) [Fact p.Prime] [CharP k p] :
    finrank k (dualBinaryFormsHom k d).ker + ((p.digits d).map (· + 1)).prod = d + 1 := by
  rw [← finrank_binaryFormsSocle_eq_prod_digits (k := k) p]
  exact finrank_ker_dualBinaryFormsHom_add_finrank_binaryFormsSocle k d

/-! ### The Weyl module of highest weight two in characteristic two -/

/-- In characteristic `2` the radical of the Weyl module of highest weight `2`, the kernel of the
normalized morphism `R_2* → R_2`, has the weight `0` only. -/
theorem formalCharacter_ker_dualBinaryFormsHom_two_of_charP_two [CharP k 2] :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (dualBinaryFormsHom k 2).ker :=
      Comodule.Corestrict (M := (dualBinaryFormsHom k 2).ker)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))
        (dualBinaryFormsHom k 2).ker =
      MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ 0) 1 := by
  rw [formalCharacter_ker_dualBinaryFormsHom_of_charP k 2 2,
    show (Finset.range (2 + 1)).filter (fun i ↦ 2 ∣ Nat.choose 2 i) = {1} by decide]
  simp

/-- In characteristic `2` the normalized morphism `R_2* → R_2` from the Weyl module of highest
weight `2` to the induced module has a one-dimensional kernel. -/
theorem finrank_ker_dualBinaryFormsHom_two_of_charP_two [CharP k 2] :
    finrank k (dualBinaryFormsHom k 2).ker = 1 := by
  classical
  rw [finrank_ker_dualBinaryFormsHom,
    Finset.filter_congr fun i _ ↦ CharP.cast_eq_zero_iff k 2 (Nat.choose 2 i)]
  decide

end TauCeti.SpecialLinear

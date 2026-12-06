/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.RootChart
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Colimit

/-!
# The unity-root colimit is the group algebra of `ℚ/ℤ`

For a commutative ring `A`, the unity-root colimit `H_A = C_A(1) = colimᵢ A[h]/(h^((i + 1)!) - 1)`
(`TauCeti.factorialRootChart A 1`) is the coordinate ring of the diagonalizable group
`D(ℚ/ℤ) = lim μ_n`. This file makes that precise: the roots `hᵢ` of `H_A` and the basis elements
`e_[1/(i + 1)!]` of the group algebra `A[ℚ/ℤ]` satisfy the same relations, so the universal property
of the colimit gives the character map `F : H_A → A[ℚ/ℤ]`, `hᵢ ↦ e_[1/(i + 1)!]`
(`TauCeti.factorialRootChart.ratCharacter`). On every finite chart it restricts to the finite
character map `F_n : A[h]/(hⁿ - 1) → A[ℚ/ℤ]` (`TauCeti.RootsOfUnityGroup.rootChartRatCharacter`),
which is injective; and every basis element `e_[k/n]` is in the image of `F_n`. Hence `F` is an
isomorphism of `A`-algebras `E : H_A ≃ A[ℚ/ℤ]` (`TauCeti.factorialRootChart.ratCharacterEquiv`),
under which the comultiplication `Δ_A = ρ_1`, the augmentation `ε_A` and the antipode `S_A` of
`H_A` become the comultiplication, counit and antipode of the group algebra.

Nothing is assumed of `A`: it may be the zero ring, nonreduced, or of positive characteristic,
and the nilpotents of the finite charts (for instance `h - 1` in `𝔽₂[h]/(h² - 1)`) are kept. Here
`ℚ/ℤ` is `AddCircle (1 : ℚ)`.

## Main definitions

* `TauCeti.factorialRootChart.ratCharacter`: the character map `F : H_A → A[ℚ/ℤ]`,
  `hᵢ ↦ e_[1/(i + 1)!]`.
* `TauCeti.factorialRootChart.ratCharacterEquiv`: the `A`-algebra isomorphism `E : H_A ≃ A[ℚ/ℤ]`
  with underlying map `F`.

## Main results

* `TauCeti.factorialRootChart.ratCharacter_root_pow`: `F(hᵢᵏ) = e_[k/(i + 1)!]`.
* `TauCeti.factorialRootChart.ratCharacter_comp_ofRootChart`: for `n ≠ 0`, `F ∘ eₙ = F_n`, where
  `eₙ : A[h]/(hⁿ - 1) → H_A` is the extension of the `n`th chart.
* `TauCeti.factorialRootChart.ratCharacter_injective`,
  `TauCeti.factorialRootChart.ratCharacter_surjective`: `F` is bijective, for every `A`.
* `TauCeti.factorialRootChart.ratCharacterEquiv_symm_single`: the inverse of `E` sends
  `a e_[k/n]` (`k ∈ ℤ/n`) to the image of `a hᵛ` under `eₙ`, where `v ∈ [0, n)` represents `k`.
* `TauCeti.factorialRootChart.comulAlgHom_comp_ratCharacter`,
  `TauCeti.factorialRootChart.counitAlgHom_comp_ratCharacter`,
  `TauCeti.factorialRootChart.antipodeAlgHom_comp_ratCharacter`: `F` intertwines `Δ_A`, `ε_A` and
  `S_A` with the Hopf algebra structure of `A[ℚ/ℤ]`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the infinite root chart
  as a colimit of the finite root charts, graded by `ℚ/ℤ`, the character group of `lim μ_n`.
-/

public section

open scoped Nat TensorProduct

namespace TauCeti.factorialRootChart

variable (A : Type*) [CommRing A]

/-- In `A[ℚ/ℤ]`, `e_[1/m] ^ k = e_[k/m]`. -/
private theorem single_one_div_pow (m : ℚ) (k : ℕ) :
    MonoidAlgebra.single (Multiplicative.ofAdd (((1 / m : ℚ)) : AddCircle (1 : ℚ))) (1 : A) ^ k =
      MonoidAlgebra.single (Multiplicative.ofAdd (((k / m : ℚ)) : AddCircle (1 : ℚ))) 1 := by
  rw [MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_one_div]

/-- The character map `F : C_A(1) → A[ℚ/ℤ]` of the unity-root colimit: the `A`-algebra map
sending the root `hᵢ` to the basis element `e_[1/(i + 1)!]`. It restricts to the character maps
`F_n : A[h]/(hⁿ - 1) → A[ℚ/ℤ]`, `h ↦ e_[1/n]`, of the finite charts
(`TauCeti.factorialRootChart.ratCharacter_comp_ofRootChart`), and it is an isomorphism
(`TauCeti.factorialRootChart.ratCharacterEquiv`). Here `ℚ/ℤ` is `AddCircle (1 : ℚ)`. -/
noncomputable def ratCharacter :
    factorialRootChart A 1 →ₐ[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  lift (fun i => MonoidAlgebra.single
      (Multiplicative.ofAdd (((1 / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1)
    (by simp [AddCircle.coe_period]) fun i => by
      -- `(i + 2) • [1/(i + 2)!] = [1/(i + 1)!]` in `ℚ/ℤ`.
      rw [single_one_div_pow, Nat.factorial_succ (i + 1)]
      congr 3
      push_cast
      field_simp
      ring

/-- The character map sends the root `hᵢ` to the basis element `e_[1/(i + 1)!]`. -/
@[simp]
theorem ratCharacter_root (i : ℕ) :
    ratCharacter A (root A 1 i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((1 / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 :=
  lift_root _ _ i

/-- The character map sends `hᵢᵏ` to the basis element `e_[k/(i + 1)!]`. -/
theorem ratCharacter_root_pow (i k : ℕ) :
    ratCharacter A (root A 1 i ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((k / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 := by
  rw [map_pow, ratCharacter_root, single_one_div_pow]

/-- On the `i`th finite chart, the character map is the finite character map:
`F ∘ ιᵢ = F_{(i + 1)!}`. -/
theorem ratCharacter_comp_of (i : ℕ) :
    (ratCharacter A).comp (of A 1 i) = RootsOfUnityGroup.rootChartRatCharacter A (i + 1)! :=
  AdjoinRoot.algHom_ext <| by simp

/-- On the `i`th finite chart, the character map is the finite character map, elementwise:
`F(ιᵢ x) = F_{(i + 1)!}(x)`. -/
@[simp]
theorem ratCharacter_of (i : ℕ) (x : rootChart A 1 (i + 1)!) :
    ratCharacter A (of A 1 i x) = RootsOfUnityGroup.rootChartRatCharacter A (i + 1)! x := by
  rw [← AlgHom.comp_apply, ratCharacter_comp_of]

/-- For `n ≠ 0`, the character map restricts along the extension
`eₙ : A[h]/(hⁿ - 1) → C_A(1)` to the finite character map: `F ∘ eₙ = F_n`. -/
theorem ratCharacter_comp_ofRootChart (n : ℕ) [NeZero n] :
    (ratCharacter A).comp (ofRootChart A 1 n) = RootsOfUnityGroup.rootChartRatCharacter A n := by
  rw [ofRootChart_eq_comp (n - 1) (Nat.dvd_factorial_sub_one_add_one n), ← AlgHom.comp_assoc,
    ratCharacter_comp_of, RootsOfUnityGroup.rootChartRatCharacter_comp_rootChartTransition]

/-- For `n ≠ 0`, the character map restricts along the extension `eₙ` to the finite character
map, elementwise: `F(eₙ x) = F_n(x)`. -/
@[simp]
theorem ratCharacter_ofRootChart (n : ℕ) [NeZero n] (x : rootChart A 1 n) :
    ratCharacter A (ofRootChart A 1 n x) = RootsOfUnityGroup.rootChartRatCharacter A n x := by
  rw [← AlgHom.comp_apply, ratCharacter_comp_ofRootChart]

/-- The character map `C_A(1) → A[ℚ/ℤ]` is injective, for every commutative ring `A`: every
element comes from a finite chart, on which it is the injective finite character map. -/
theorem ratCharacter_injective : Function.Injective (ratCharacter A) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨i, y, rfl⟩ := exists_of x
  rw [ratCharacter_of] at hx
  rw [RootsOfUnityGroup.rootChartRatCharacter_injective A _ (hx.trans (map_zero _).symm),
    map_zero]

/-- For `n ≠ 0` and `k ∈ ℤ/n`, the basis element `a e_[k/n]` of `A[ℚ/ℤ]` is the image under the
character map of `eₙ(a hᵛ)`, where `v ∈ [0, n)` represents `k`. -/
theorem ratCharacter_ofRootChart_smul_root_pow (n : ℕ) [NeZero n] (k : ZMod n) (a : A) :
    ratCharacter A (ofRootChart A 1 n (a • AdjoinRoot.root _ ^ k.val)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (ZMod.toRatAddCircle n k)) a := by
  rw [ratCharacter_ofRootChart, map_smul, RootsOfUnityGroup.rootChartRatCharacter_root_pow,
    ZMod.toRatAddCircle_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The character map `C_A(1) → A[ℚ/ℤ]` is surjective, for every commutative ring `A`: every
element of `ℚ/ℤ` is `k/n` for some `n ≠ 0` and `k ∈ ℤ/n`, and `a e_[k/n]` is the image of an
element of the `n`th chart. -/
theorem ratCharacter_surjective : Function.Surjective (ratCharacter A) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single g a =>
    obtain ⟨n, hn, k, hk⟩ := ZMod.exists_toRatAddCircle_eq g.toAdd
    have : NeZero n := ⟨hn⟩
    refine ⟨ofRootChart A 1 n (a • AdjoinRoot.root _ ^ k.val), ?_⟩
    rw [ratCharacter_ofRootChart_smul_root_pow, hk, ofAdd_toAdd]

/-- The unity-root colimit `C_A(1) = colimᵢ A[h]/(h^((i + 1)!) - 1)` is the group algebra
`A[ℚ/ℤ]` of the character group of `lim μ_n`, for every commutative ring `A`: the `A`-algebra
isomorphism whose underlying map is the character map `TauCeti.factorialRootChart.ratCharacter`,
`hᵢ ↦ e_[1/(i + 1)!]`. -/
noncomputable def ratCharacterEquiv :
    factorialRootChart A 1 ≃ₐ[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  AlgEquiv.ofBijective (ratCharacter A) ⟨ratCharacter_injective A, ratCharacter_surjective A⟩

/-- The underlying map of `TauCeti.factorialRootChart.ratCharacterEquiv` is the character map. -/
@[simp]
theorem ratCharacterEquiv_apply (x : factorialRootChart A 1) :
    ratCharacterEquiv A x = ratCharacter A x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The underlying algebra map of `TauCeti.factorialRootChart.ratCharacterEquiv` is the character
map. -/
@[simp]
theorem toAlgHom_ratCharacterEquiv : (ratCharacterEquiv A).toAlgHom = ratCharacter A :=
  AlgHom.ext (ratCharacterEquiv_apply A)

/-- The inverse of `TauCeti.factorialRootChart.ratCharacterEquiv` on basis elements: for `n ≠ 0`
and `k ∈ ℤ/n`, it sends `a e_[k/n]` to `eₙ(a hᵛ)`, where `eₙ : A[h]/(hⁿ - 1) → C_A(1)` is the
extension of the `n`th chart and `v ∈ [0, n)` represents `k`. Every element of `ℚ/ℤ` has this form
(`ZMod.exists_toRatAddCircle_eq`), for instance a rational `q` with `n = q.den` and
`k = q.num mod q.den`. -/
@[simp]
theorem ratCharacterEquiv_symm_single (n : ℕ) [NeZero n] (k : ZMod n) (a : A) :
    (ratCharacterEquiv A).symm
        (MonoidAlgebra.single (Multiplicative.ofAdd (ZMod.toRatAddCircle n k)) a) =
      ofRootChart A 1 n (a • AdjoinRoot.root _ ^ k.val) := by
  rw [AlgEquiv.symm_apply_eq, ratCharacterEquiv_apply, ratCharacter_ofRootChart_smul_root_pow]

/-- The character map intertwines the comultiplication `Δ_A = ρ_1` of the unity-root colimit with
the comultiplication of the group algebra: `Δ ∘ F = (F ⊗ F) ∘ Δ_A`. -/
theorem comulAlgHom_comp_ratCharacter :
    (Bialgebra.comulAlgHom A _).comp (ratCharacter A) =
      (Algebra.TensorProduct.map (ratCharacter A) (ratCharacter A)).comp (coaction A 1) :=
  algHom_ext fun i => by simp

/-- The counit of the group algebra after the character map is the augmentation of the
unity-root colimit: `ε ∘ F = ε_A`. -/
theorem counitAlgHom_comp_ratCharacter :
    (Bialgebra.counitAlgHom A _).comp (ratCharacter A) = counit A :=
  algHom_ext fun i => by simp

/-- The character map intertwines the antipode `S_A` of the unity-root colimit with the antipode
`e_u ↦ e_{-u}` of the group algebra: `S ∘ F = F ∘ S_A`. -/
theorem antipodeAlgHom_comp_ratCharacter :
    (HopfAlgebra.antipodeAlgHom A _).comp (ratCharacter A) = (ratCharacter A).comp (antipode A) :=
  algHom_ext fun i => by
    -- Both sides are inverse to `F(hᵢ) = e_[1/(i + 1)!]`.
    refine inv_unique (x := ratCharacter A (root A 1 i)) ?_ ?_
    · rw [AlgHom.comp_apply, HopfAlgebra.antipodeAlgHom_apply, ratCharacter_root,
        MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, MonoidAlgebra.single_mul_single,
        mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def]
    · rw [AlgHom.comp_apply, ← map_mul, root_mul_antipode_root, map_one]

/-- The character map intertwines the antipodes, elementwise: `S(F x) = F(S_A x)`. -/
theorem antipode_ratCharacter (x : factorialRootChart A 1) :
    HopfAlgebra.antipode A (ratCharacter A x) = ratCharacter A (antipode A x) := by
  rw [← HopfAlgebra.antipodeAlgHom_apply, ← AlgHom.comp_apply, antipodeAlgHom_comp_ratCharacter,
    AlgHom.comp_apply]

end TauCeti.factorialRootChart

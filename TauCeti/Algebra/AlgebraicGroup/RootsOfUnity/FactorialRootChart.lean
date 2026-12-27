/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.RootChart
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Colimit

import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.MonoidAlgebra.AddCircle

/-!
# The unity-root colimit is the group algebra of `ℚ/ℤ`; invariants of the infinite root chart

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
`H_A` become the comultiplication, counit and antipode of the group algebra. So `E` is an
isomorphism of bialgebras for the bialgebra structure `TauCeti.factorialRootChart.bialgebra` of
`H_A` (`TauCeti.factorialRootChart.ratCharacterBialgEquiv`).

Composing the universal coaction `ρ_f : C_A(f) → H_A ⊗[A] C_A(f)` of `H_A` on the factorial root
chart `C_A(f)` with `F ⊗ id` gives the rational-character coaction
`η_f : C_A(f) → A[ℚ/ℤ] ⊗[A] C_A(f)`, `uᵢ ↦ e_[1/(i + 1)!] ⊗ uᵢ`
(`TauCeti.factorialRootChart.ratCharacterCoaction`), the `ℚ/ℤ`-grading of the infinite root chart.
It is counital and coassociative for the Hopf algebra `A[ℚ/ℤ]`. Its coinvariants are exactly the
constants: `η_f(x) = 1 ⊗ x` if and only if `x ∈ A`, and likewise for `ρ_f`. Since `H_A ≅ A[ℚ/ℤ]` is
free, `ρ_f(x) = 1 ⊗ x` can be checked on a finite chart containing `x`, where the coinvariants are
the constants by `TauCeti.rootChartCoaction_eq_includeRight_iff`. So the coefficient ring `A` is
the invariant algebra of the infinite root chart (`TauCeti.factorialRootChart.invariantEquiv`).

Nothing is assumed of `A`: it may be the zero ring, nonreduced, or of positive characteristic,
and the nilpotents of the finite charts (for instance `h - 1` in `𝔽₂[h]/(h² - 1)`) are kept. Here
`ℚ/ℤ` is `AddCircle (1 : ℚ)`.

## Main definitions

* `TauCeti.factorialRootChart.ratCharacter`: the character map `F : H_A → A[ℚ/ℤ]`,
  `hᵢ ↦ e_[1/(i + 1)!]`.
* `TauCeti.factorialRootChart.ratCharacterEquiv`: the `A`-algebra isomorphism `E : H_A ≃ A[ℚ/ℤ]`
  with underlying map `F`.
* `TauCeti.factorialRootChart.ratCharacterBialgEquiv`: `E` as an isomorphism of bialgebras.
* `TauCeti.factorialRootChart.ratCharacterCoaction`: the rational-character coaction
  `η_f = (F ⊗ id) ∘ ρ_f : C_A(f) → A[ℚ/ℤ] ⊗[A] C_A(f)`.
* `TauCeti.factorialRootChart.invariantEquiv`: the isomorphism of `A` with the equalizer of `η_f`
  and `x ↦ 1 ⊗ x`.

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
* `TauCeti.factorialRootChart.instModuleFree`: `H_A` is a free `A`-module.
* `TauCeti.factorialRootChart.ratCharacterCoaction_root_pow`: `η_f(uᵢᵏ) = e_[k/(i + 1)!] ⊗ uᵢᵏ`.
* `TauCeti.factorialRootChart.lid_comp_map_counitAlgHom_comp_ratCharacterCoaction`,
  `TauCeti.factorialRootChart.assoc_comp_map_comulAlgHom_comp_ratCharacterCoaction`: counitality
  and coassociativity of `η_f`.
* `TauCeti.factorialRootChart.coaction_eq_includeRight_iff`: `ρ_f(x) = 1 ⊗ x` iff `x ∈ A`.
* `TauCeti.factorialRootChart.ratCharacterCoaction_eq_includeRight_iff`: the infinite affine
  coinvariants, `η_f(x) = 1 ⊗ x` iff `x ∈ A`, for every `A` and `f`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the infinite root chart
  as a colimit of the finite root charts, graded by `ℚ/ℤ`, the character group of `lim μ_n`, with
  invariant ring the coefficient ring.
-/

public section

open scoped Nat TensorProduct

namespace TauCeti.factorialRootChart

variable (A : Type*) [CommRing A]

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
      rw [MonoidAlgebra.single_ofAdd_coe_pow, one_pow, Nat.factorial_succ (i + 1)]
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
  rw [map_pow, ratCharacter_root, MonoidAlgebra.single_ofAdd_coe_pow, one_pow, mul_one_div]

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
  rw [ratCharacter_ofRootChart, map_smul, RootsOfUnityGroup.rootChartRatCharacter_root_pow]
  simp [ZMod.toRatAddCircle_apply, MonoidAlgebra.smul_single]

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
    · simp [MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single,
        ← MonoidAlgebra.one_def]
    · rw [AlgHom.comp_apply, ← map_mul, root_mul_antipode_root, map_one]

/-- The character map intertwines the antipodes, elementwise: `S(F x) = F(S_A x)`. -/
theorem antipode_ratCharacter (x : factorialRootChart A 1) :
    HopfAlgebra.antipode A (ratCharacter A x) = ratCharacter A (antipode A x) := by
  rw [← HopfAlgebra.antipodeAlgHom_apply, ← AlgHom.comp_apply, antipodeAlgHom_comp_ratCharacter,
    AlgHom.comp_apply]

/-- The character isomorphism `TauCeti.factorialRootChart.ratCharacterEquiv` is an isomorphism of
bialgebras `C_A(1) ≃ A[ℚ/ℤ]`, for the bialgebra structure `TauCeti.factorialRootChart.bialgebra`
(comultiplication `Δ_A = ρ_1`, counit `ε_A`) of the unity-root colimit and the group-algebra
bialgebra of `A[ℚ/ℤ]`. It also intertwines the antipodes
(`TauCeti.factorialRootChart.antipode_ratCharacter`), so it identifies the Hopf algebra
`TauCeti.factorialRootChart.hopfAlgebra` with the group algebra `A[ℚ/ℤ]`. -/
noncomputable def ratCharacterBialgEquiv :
    letI := bialgebra A
    factorialRootChart A 1 ≃ₐc[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  letI := bialgebra A
  BialgEquiv.ofAlgEquiv (ratCharacterEquiv A)
    (by rw [toAlgHom_ratCharacterEquiv, counitAlgHom_comp_ratCharacter,
      bialgebra_counitAlgHom])
    (by rw [toAlgHom_ratCharacterEquiv, comulAlgHom_comp_ratCharacter,
      bialgebra_comulAlgHom])

/-- The underlying map of `TauCeti.factorialRootChart.ratCharacterBialgEquiv` is the character
map. -/
@[simp]
theorem ratCharacterBialgEquiv_apply (x : factorialRootChart A 1) :
    letI := bialgebra A
    ratCharacterBialgEquiv A x = ratCharacter A x := by
  simp [ratCharacterBialgEquiv]

/-- The underlying algebra isomorphism of `TauCeti.factorialRootChart.ratCharacterBialgEquiv` is
`TauCeti.factorialRootChart.ratCharacterEquiv`. -/
@[simp]
theorem toAlgEquiv_ratCharacterBialgEquiv :
    letI := bialgebra A
    (ratCharacterBialgEquiv A : factorialRootChart A 1 ≃ₐ[A] _) = ratCharacterEquiv A :=
  AlgEquiv.ext fun x => by simp

/-- The unity-root colimit `C_A(1)` is a free `A`-module, for every commutative ring `A`: it is
isomorphic to the group algebra `A[ℚ/ℤ]` (`TauCeti.factorialRootChart.ratCharacterEquiv`). -/
instance instModuleFree : Module.Free A (factorialRootChart A 1) :=
  Module.Free.of_equiv (ratCharacterEquiv A).symm.toLinearEquiv

section Coinvariants

/-! ### Coinvariants of the universal coaction -/

variable {A} {f : A}

/-- The tensor product `ιᵢ ⊗ ιᵢ` of the insertions of the `i`th unity-root chart and the `i`th
root chart is injective: `C_A(1)` and `A[t]/(t^((i + 1)!) - f)` are free, hence flat. -/
private theorem map_of_of_injective (i : ℕ) :
    Function.Injective (Algebra.TensorProduct.map (of A 1 i) (of A f i)) := by
  have : Module.Free A (rootChart A f (i + 1)!) :=
    (Polynomial.monic_X_pow_sub_C f (Nat.factorial_ne_zero _)).free_adjoinRoot
  exact TensorProduct.map_injective_of_flat_flat (of A 1 i).toLinearMap (of A f i).toLinearMap
    (of_injective i) (of_injective i)

/-- **Coinvariants in unity-root coordinates.** An element `x` of the factorial root chart
`C_A(f)` is coinvariant for the universal coaction, `ρ_f(x) = 1 ⊗ x` in `C_A(1) ⊗[A] C_A(f)`, if
and only if it is a constant from `A`. This holds for every commutative ring `A` and every
`f ∈ A`: the zero ring, nilpotent and nonunit `f`, and positive residue characteristics are all
allowed. It is an equality of universal coactions, not invariance under points of `lim μ_n`. -/
theorem coaction_eq_includeRight_iff (x : factorialRootChart A f) :
    coaction A f x = Algebra.TensorProduct.includeRight x ↔
      x ∈ (algebraMap A (factorialRootChart A f)).range := by
  -- Reduce to a finite chart, where the invariants are the constants.
  obtain ⟨i, y, rfl⟩ := exists_of x
  have h : Algebra.TensorProduct.includeRight (of A f i y) =
      Algebra.TensorProduct.map (of A 1 i) (of A f i) (Algebra.TensorProduct.includeRight y) := by
    simp
  rw [coaction_of, h, (map_of_of_injective i).eq_iff, rootChartCoaction_eq_includeRight_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, ((of A f i).commutes a).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, of_injective i (by rw [AlgHom.commutes]; exact ha)⟩

end Coinvariants

section RatCharacterCoaction

/-! ### The rational-character coaction -/

variable {A} {f : A}

variable (A f) in
/-- The rational-character coaction `η_f : C_A(f) → A[ℚ/ℤ] ⊗[A] C_A(f)` on the factorial root
chart: the universal coaction `ρ_f` (`TauCeti.factorialRootChart.coaction`) followed by the
character map `C_A(1) → A[ℚ/ℤ]` on the first factor. It sends the root `uᵢ` to
`e_[1/(i + 1)!] ⊗ uᵢ`, so it records the `ℚ/ℤ`-grading of the infinite root chart: it is the
coordinate ring map of the action of `D(ℚ/ℤ) = lim μ_n`, written in the characters of
`lim μ_n`. -/
noncomputable def ratCharacterCoaction :
    factorialRootChart A f →ₐ[A]
      MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) ⊗[A] factorialRootChart A f :=
  (Algebra.TensorProduct.map (ratCharacter A) (AlgHom.id A _)).comp (coaction A f)

/-- The rational-character coaction is the universal coaction followed by the character map on
the first factor: `η_f = (F ⊗ id) ∘ ρ_f`. -/
theorem ratCharacterCoaction_def :
    ratCharacterCoaction A f =
      (Algebra.TensorProduct.map (ratCharacter A) (AlgHom.id A _)).comp (coaction A f) :=
  (rfl)

/-- The rational-character coaction is the universal coaction followed by the character map on
the first factor, elementwise: `η_f(x) = (F ⊗ id)(ρ_f(x))`. -/
theorem ratCharacterCoaction_apply (x : factorialRootChart A f) :
    ratCharacterCoaction A f x =
      Algebra.TensorProduct.map (ratCharacter A) (AlgHom.id A _) (coaction A f x) :=
  (rfl)

/-- The rational-character coaction sends the root `uᵢ` to `e_[1/(i + 1)!] ⊗ uᵢ`. -/
@[simp]
theorem ratCharacterCoaction_root (i : ℕ) :
    ratCharacterCoaction A f (root A f i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((1 / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 ⊗ₜ
        root A f i := by
  simp [ratCharacterCoaction_apply]

/-- The rational-character coaction sends `uᵢᵏ` to `e_[k/(i + 1)!] ⊗ uᵢᵏ`. -/
theorem ratCharacterCoaction_root_pow (i k : ℕ) :
    ratCharacterCoaction A f (root A f i ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((k / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 ⊗ₜ
        (root A f i ^ k) := by
  rw [ratCharacterCoaction_apply, map_pow, coaction_root, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.map_tmul, ratCharacter_root_pow, AlgHom.id_apply]

/-- The rational-character coaction fixes constants: `η_f(a) = 1 ⊗ a`. -/
theorem ratCharacterCoaction_algebraMap (a : A) :
    ratCharacterCoaction A f (algebraMap A _ a) = 1 ⊗ₜ algebraMap A _ a := by
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply']

/-- On the `i`th finite chart, the rational-character coaction is the root-chart coaction
followed by the finite character map and the insertion:
`η_f ∘ ιᵢ = (F_{(i + 1)!} ⊗ ιᵢ) ∘ δ`. -/
theorem ratCharacterCoaction_comp_of (i : ℕ) :
    (ratCharacterCoaction A f).comp (of A f i) =
      (Algebra.TensorProduct.map (RootsOfUnityGroup.rootChartRatCharacter A (i + 1)!)
        (of A f i)).comp (rootChartCoaction A f (i + 1)!) :=
  AdjoinRoot.algHom_ext <| by simp

/-- On the `i`th finite chart, the rational-character coaction is the root-chart coaction
followed by the finite character map and the insertion, elementwise:
`η_f(ιᵢ y) = (F_{(i + 1)!} ⊗ ιᵢ)(δ y)`. -/
@[simp]
theorem ratCharacterCoaction_of (i : ℕ) (y : rootChart A f (i + 1)!) :
    ratCharacterCoaction A f (of A f i y) =
      Algebra.TensorProduct.map (RootsOfUnityGroup.rootChartRatCharacter A (i + 1)!) (of A f i)
        (rootChartCoaction A f (i + 1)! y) := by
  rw [← AlgHom.comp_apply, ratCharacterCoaction_comp_of, AlgHom.comp_apply]

/-- **Counitality.** The counit of the group algebra `A[ℚ/ℤ]` is a counit for the
rational-character coaction: the composite `C_A(f) → A[ℚ/ℤ] ⊗[A] C_A(f) → A ⊗[A] C_A(f) ≃ C_A(f)`
of `η_f`, `ε ⊗ id` and the left unitor is the identity. -/
theorem lid_comp_map_counitAlgHom_comp_ratCharacterCoaction :
    (Algebra.TensorProduct.lid A (factorialRootChart A f)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom A _) (AlgHom.id A _)).comp
          (ratCharacterCoaction A f)) =
      AlgHom.id A _ :=
  algHom_ext fun i => by simp

/-- **Coassociativity.** The rational-character coaction is coassociative for the
comultiplication `Δ` of the group algebra `A[ℚ/ℤ]`: the two maps
`C_A(f) → A[ℚ/ℤ] ⊗[A] (A[ℚ/ℤ] ⊗[A] C_A(f))` given by `(Δ ⊗ id) ∘ η_f` followed by the associator,
and by `(id ⊗ η_f) ∘ η_f`, agree. -/
theorem assoc_comp_map_comulAlgHom_comp_ratCharacterCoaction :
    (Algebra.TensorProduct.assoc A A A _ _ (factorialRootChart A f)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom A _) (AlgHom.id A _)).comp
          (ratCharacterCoaction A f)) =
      (Algebra.TensorProduct.map (AlgHom.id A _) (ratCharacterCoaction A f)).comp
        (ratCharacterCoaction A f) :=
  algHom_ext fun i => by simp

/-- The rational-character coaction is injective, for every commutative ring `A` and every `f`:
the counit gives it a left inverse. -/
theorem ratCharacterCoaction_injective : Function.Injective (ratCharacterCoaction A f) :=
  Function.LeftInverse.injective (g := (Algebra.TensorProduct.lid A _).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom A _) (AlgHom.id A _))) fun x => by
    rw [← AlgHom.comp_apply, AlgHom.comp_assoc,
      lid_comp_map_counitAlgHom_comp_ratCharacterCoaction, AlgHom.id_apply]

variable (A) in
/-- At `f = 1`, transporting the second factor of `η_1` along the character map gives the
comultiplication of the group algebra: `(id ⊗ F) ∘ η_1 = Δ ∘ F`. -/
theorem map_id_ratCharacter_comp_ratCharacterCoaction :
    (Algebra.TensorProduct.map (AlgHom.id A _) (ratCharacter A)).comp
        (ratCharacterCoaction A 1) =
      (Bialgebra.comulAlgHom A _).comp (ratCharacter A) := by
  rw [comulAlgHom_comp_ratCharacter, ratCharacterCoaction_def, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]

/-- An element `x` of `C_A(f)` is coinvariant for the rational-character coaction,
`η_f(x) = 1 ⊗ x`, if and only if it is coinvariant for the universal coaction, `ρ_f(x) = 1 ⊗ x`:
the character map is an isomorphism. -/
theorem ratCharacterCoaction_eq_includeRight_iff_coaction (x : factorialRootChart A f) :
    ratCharacterCoaction A f x = Algebra.TensorProduct.includeRight x ↔
      coaction A f x = Algebra.TensorProduct.includeRight x := by
  rw [ratCharacterCoaction_apply, ← (Algebra.TensorProduct.map_bijective
    (g := AlgHom.id A (factorialRootChart A f)) ⟨ratCharacter_injective A,
      ratCharacter_surjective A⟩ Function.bijective_id).injective.eq_iff]
  simp

/-- **Infinite affine coinvariants.** An element `x` of the factorial root chart `C_A(f)` is
coinvariant for the rational-character coaction, `η_f(x) = 1 ⊗ x` in `A[ℚ/ℤ] ⊗[A] C_A(f)`, if and
only if it is a constant from `A`. This holds for every commutative ring `A` and every `f ∈ A`:
the zero ring, nilpotent and nonunit `f`, and positive residue characteristics are all allowed.
It is an equality of universal coactions, not invariance under points of `lim μ_n`. -/
theorem ratCharacterCoaction_eq_includeRight_iff (x : factorialRootChart A f) :
    ratCharacterCoaction A f x = Algebra.TensorProduct.includeRight x ↔
      x ∈ (algebraMap A (factorialRootChart A f)).range := by
  rw [ratCharacterCoaction_eq_includeRight_iff_coaction, coaction_eq_includeRight_iff]

variable (A f) in
/-- The invariant subalgebra of the factorial root chart, the equalizer of the rational-character
coaction `η_f` and `x ↦ 1 ⊗ x`, is the subalgebra `⊥` of constants. -/
theorem equalizer_ratCharacterCoaction_includeRight :
    AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight = ⊥ := by
  ext x
  rw [AlgHom.mem_equalizer, ratCharacterCoaction_eq_includeRight_iff, Algebra.mem_bot,
    RingHom.mem_range, Set.mem_range]

variable (A f) in
/-- The coefficient ring `A` is isomorphic, by the structure map, to the invariant subalgebra of
the factorial root chart, the equalizer of the rational-character coaction `η_f` and
`x ↦ 1 ⊗ x`: the ring of invariants of the infinite root chart is `A`. -/
noncomputable def invariantEquiv :
    A ≃ₐ[A] AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight :=
  ((Subalgebra.equivOfEq _ _ (equalizer_ratCharacterCoaction_includeRight A f)).trans
    (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective A _))).symm

/-- The invariant attached to `a ∈ A` by `TauCeti.factorialRootChart.invariantEquiv` is the
constant `a`. -/
@[simp]
theorem coe_invariantEquiv_apply (a : A) :
    (invariantEquiv A f a : factorialRootChart A f) = algebraMap A _ a :=
  -- An `A`-algebra equivalence commutes with the structure maps, and `algebraMap A A a` is `a`.
  congrArg Subtype.val ((invariantEquiv A f).commutes a)

/-- An invariant element of the factorial root chart is the constant given by its coefficient
under `TauCeti.factorialRootChart.invariantEquiv`. -/
@[simp]
theorem algebraMap_invariantEquiv_symm
    (x : AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight) :
    algebraMap A (factorialRootChart A f) ((invariantEquiv A f).symm x) = x := by
  rw [← coe_invariantEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The coefficient of an invariant element `x` under `TauCeti.factorialRootChart.invariantEquiv`
is `a` exactly when `x` is the constant `a`. -/
theorem invariantEquiv_symm_eq_iff
    (x : AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight) (a : A) :
    (invariantEquiv A f).symm x = a ↔ (x : factorialRootChart A f) = algebraMap A _ a := by
  rw [AlgEquiv.symm_apply_eq, ← coe_invariantEquiv_apply, Subtype.ext_iff, eq_comm]

end RatCharacterCoaction

end TauCeti.factorialRootChart

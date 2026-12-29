/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Enriques.IsotropicTenSequence
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic

/-!
# The normal form `U ⊕ E₇(-1) ⊕ ⟨-2⟩` of the Reye lattice

Let `f₁, …, f₁₀, δ` be an isotropic 10-sequence for a `ℤ`-valued bilinear form `B`
(`LinearMap.BilinForm.IsotropicTenSequence`), and let `R` be the Reye lattice spanned by the roots
`β₀ = δ - f₁ - f₂ - f₃ - f₄` and `βᵢ = fᵢ - fᵢ₊₁`, whose intersection matrix is the negative of
the Cartan matrix of the T246 diagram. This file proves that `R` is isometric to the orthogonal sum
`U ⊕ E₇(-1) ⊕ ⟨-2⟩` of the hyperbolic plane, the `E₇` root lattice with its form negated and the
rank-one lattice of norm `-2`, by an explicit isometry with an explicit inverse.

The decomposition is

`R = ⟨u, v⟩ ⊕ ⟨β₀, …, β₆⟩ ⊕ ⟨r⟩`,

where

* `u = f₉ + f₁₀ - δ` and `v = f₈ + f₁₀ - δ` (`reyeHyperbolic`) satisfy `u² = v² = 0` and
  `u · v = 1`. The vector `u` is `2β₀ + β₁ + 2β₂ + 3β₃ + 4β₄ + 3β₅ + 2β₆ + β₇`, the null root of
  the affine `E₇` diagram on the nodes `0, …, 7` (`reyeHyperbolic_zero_eq_sum`), and `v = u + β₈`;
* the roots `β₀, …, β₆` span a copy of `E₇(-1)`: the nodes `0, …, 6` of T246 form the `E₇`
  diagram with branch node `4`. In Bourbaki's numbering the simple roots are
  `α₁, …, α₇ = β₆, β₀, β₅, β₄, β₃, β₂, β₁` (`reyeE₇Root`);
* `r = δ - 2 f₁₀ = β₉ - u` is the root `LinearMap.BilinForm.IsotropicTenSequence.extraRoot`.

These ten vectors are orthogonal across the three groups, and they are obtained from the basis
`β₀, …, β₉` by a unimodular change of coordinates: `β₇ = u - θ` for the highest root
`θ = 2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆ + α₇` of `E₇`, `β₈ = v - u` and `β₉ = r + u`.

As in `LinearMap.BilinForm.IsotropicTenSequence`, no symmetry or nondegeneracy of `B` is assumed:
every pairing is computed from the defining pairings of the `fᵢ`.

## Main definitions

* `LinearMap.BilinForm.IsotropicTenSequence.reyeHyperbolic`: the hyperbolic pair `u, v`.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeE₇Root`: the simple roots `β₀, …, β₆` of the `E₇`
  sublattice, in Bourbaki's numbering.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeLatticeIsometry`: the isometry of `R` with
  `U ⊕ E₇(-1) ⊕ ⟨-2⟩`.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeExtraRoot`: the root `r` as a vector of `R`.

## Main results

* `reyeBasis_repr_reyeExtraRoot`: the coordinates
  `r = -(2β₀ + β₁ + 2β₂ + 3β₃ + 4β₄ + 3β₅ + 2β₆ + β₇) + β₉` of `r` in the basis `β`.
* `apply_reyeHyperbolic_reyeHyperbolic`, `apply_reyeE₇Root_reyeE₇Root`: the Gram matrices of the
  two summands `U` and `E₇(-1)`.
* `reyeLatticeIsometry_reyeBasis_reyeE₇`, `reyeLatticeIsometry_reyeBasis_seven`,
  `reyeLatticeIsometry_reyeBasis_eight`, `reyeLatticeIsometry_reyeBasis_nine`: the image of each
  root `βⱼ` in `U ⊕ E₇(-1) ⊕ ⟨-2⟩`.
* `coe_reyeLatticeIsometry_symm_orthogonalSumInl` and its two analogues: the inverse sends the
  standard basis of `U ⊕ E₇(-1) ⊕ ⟨-2⟩` to `u, v`, the simple roots of `E₇` and `r`.

## References

* C. Peters, H. Sterk, *On K3 double planes covering Enriques surfaces*, Math. Ann. 376 (2020),
  1599–1628, Appendix A.2, Lemma A.5.
* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249.
-/

public section

open Module Submodule TauCeti TauCeti.IntegralLattice

namespace LinearMap.BilinForm.IsotropicTenSequence

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M} (s : IsotropicTenSequence B)

/-! ### The hyperbolic pair -/

/-- The hyperbolic pair `u = f₉ + f₁₀ - δ`, `v = f₈ + f₁₀ - δ` of the Reye lattice:
`u² = v² = 0` and `u · v = 1` (`apply_reyeHyperbolic_reyeHyperbolic`). -/
def reyeHyperbolic : Fin 2 → M :=
  ![s.f 8 + s.f 9 - s.δ, s.f 7 + s.f 9 - s.δ]

/-- `u = f₉ + f₁₀ - δ`. -/
theorem reyeHyperbolic_zero : s.reyeHyperbolic 0 = s.f 8 + s.f 9 - s.δ := (rfl)

/-- `v = f₈ + f₁₀ - δ`. -/
theorem reyeHyperbolic_one : s.reyeHyperbolic 1 = s.f 7 + s.f 9 - s.δ := (rfl)

/-- `u = 2β₀ + β₁ + 2β₂ + 3β₃ + 4β₄ + 3β₅ + 2β₆ + β₇`: the vector `u` is the null root of the
affine `E₇` diagram formed by the nodes `0, …, 7` of T246. -/
theorem reyeHyperbolic_zero_eq_sum :
    s.reyeHyperbolic 0 =
      (2 : ℤ) • s.reyeRoot 0 + s.reyeRoot 1 + (2 : ℤ) • s.reyeRoot 2 + (3 : ℤ) • s.reyeRoot 3 +
        (4 : ℤ) • s.reyeRoot 4 + (3 : ℤ) • s.reyeRoot 5 + (2 : ℤ) • s.reyeRoot 6 +
          s.reyeRoot 7 := by
  have h := s.three_smul_δ
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Fin.succ_zero_eq_one,
    add_zero] at h
  rw [reyeHyperbolic_zero, reyeRoot_zero, reyeRoot_one, reyeRoot_two, reyeRoot_three,
    reyeRoot_four, reyeRoot_five, reyeRoot_six, reyeRoot_seven]
  linear_combination (norm := module) (-1 : ℤ) • h

/-- `v = u + β₈`. -/
theorem reyeHyperbolic_one_eq_add : s.reyeHyperbolic 1 = s.reyeHyperbolic 0 + s.reyeRoot 8 := by
  rw [reyeHyperbolic_zero, reyeHyperbolic_one, reyeRoot_eight]
  abel

/-- `r = β₉ - u`. -/
theorem extraRoot_eq_sub : s.extraRoot = s.reyeRoot 9 - s.reyeHyperbolic 0 := by
  rw [extraRoot_def, reyeHyperbolic_zero, reyeRoot_nine]
  module

/-- The hyperbolic pair lies in the Reye lattice. -/
theorem reyeHyperbolic_mem_reyeLattice (j : Fin 2) : s.reyeHyperbolic j ∈ s.reyeLattice := by
  have h0 : s.reyeHyperbolic 0 ∈ s.reyeLattice := by
    have h := s.reyeRoot_mem_reyeLattice
    rw [reyeHyperbolic_zero_eq_sum]
    apply_rules [add_mem, zsmul_mem]
  match j with
  | 0 => exact h0
  | 1 => rw [reyeHyperbolic_one_eq_add]; exact add_mem h0 (s.reyeRoot_mem_reyeLattice 8)

/-- The root `r` lies in the Reye lattice. -/
theorem extraRoot_mem_reyeLattice : s.extraRoot ∈ s.reyeLattice := by
  rw [extraRoot_eq_sub]
  exact sub_mem (s.reyeRoot_mem_reyeLattice 9) (s.reyeHyperbolic_mem_reyeLattice 0)

/-- The root `r = δ - 2 f₁₀`, as a vector of the Reye lattice. -/
def reyeExtraRoot : s.reyeLattice :=
  ⟨s.extraRoot, s.extraRoot_mem_reyeLattice⟩

/-- The vector `reyeExtraRoot` of the Reye lattice is `r`. -/
@[simp]
theorem coe_reyeExtraRoot : (s.reyeExtraRoot : M) = s.extraRoot :=
  (rfl)

/-- The coefficients of `r` in the basis of roots `β`. -/
private def extraRootCoeff : Fin 10 → ℤ :=
  ![-2, -1, -2, -3, -4, -3, -2, -1, 0, 1]

/-- `r = -(2β₀ + β₁ + 2β₂ + 3β₃ + 4β₄ + 3β₅ + 2β₆ + β₇) + β₉`. -/
private theorem extraRoot_eq_sum :
    s.extraRoot = ∑ i, extraRootCoeff i • s.reyeRoot i := by
  rw [extraRoot_eq_sub, reyeHyperbolic_zero_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, extraRootCoeff]
  simp
  module

/-- **The coordinates of `r` in the basis of roots**:
`r = -(2β₀ + β₁ + 2β₂ + 3β₃ + 4β₄ + 3β₅ + 2β₆ + β₇) + β₉`. -/
theorem reyeBasis_repr_reyeExtraRoot (i : Fin 10) :
    s.reyeBasis.repr s.reyeExtraRoot i = ![-2, -1, -2, -3, -4, -3, -2, -1, 0, 1] i := by
  have h : s.reyeExtraRoot = ∑ i, extraRootCoeff i • s.reyeBasis i :=
    Subtype.ext (by simp [s.extraRoot_eq_sum])
  rw [h, s.reyeBasis.repr_sum_self]
  rfl

/-- The hyperbolic pair spans a hyperbolic plane: `u² = v² = 0` and `u · v = v · u = 1`. -/
theorem apply_reyeHyperbolic_reyeHyperbolic (i j : Fin 2) :
    B (s.reyeHyperbolic i) (s.reyeHyperbolic j) = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [reyeHyperbolic_zero, reyeHyperbolic_one, s.apply_f_f]

/-- `βᵢ · u` is `1` for `i = 8` and `0` otherwise. -/
theorem apply_reyeRoot_reyeHyperbolic_zero (i : Fin 10) :
    B (s.reyeRoot i) (s.reyeHyperbolic 0) = if i = 8 then 1 else 0 := by
  cases i using Fin.cases with
  | zero => simp [reyeHyperbolic_zero, s.apply_f_f]
  | succ i =>
    simp only [reyeRoot_succ, reyeHyperbolic_zero, map_sub, map_add, LinearMap.sub_apply,
      apply_f_δ]
    fin_cases i <;> simp [s.apply_f_f]

/-- `u · βᵢ` is `1` for `i = 8` and `0` otherwise. -/
theorem apply_reyeHyperbolic_zero_reyeRoot (i : Fin 10) :
    B (s.reyeHyperbolic 0) (s.reyeRoot i) = if i = 8 then 1 else 0 := by
  cases i using Fin.cases with
  | zero => simp [reyeHyperbolic_zero, s.apply_f_f]
  | succ i =>
    simp only [reyeRoot_succ, reyeHyperbolic_zero, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, apply_δ_f]
    fin_cases i <;> simp [s.apply_f_f]

/-- `βᵢ · v` is `1` for `i ∈ {7, 9}`, `-1` for `i = 8` and `0` otherwise. -/
theorem apply_reyeRoot_reyeHyperbolic_one (i : Fin 10) :
    B (s.reyeRoot i) (s.reyeHyperbolic 1) =
      if i = 7 ∨ i = 9 then 1 else if i = 8 then -1 else 0 := by
  cases i using Fin.cases with
  | zero => simp [reyeHyperbolic_one, s.apply_f_f]
  | succ i =>
    simp only [reyeRoot_succ, reyeHyperbolic_one, map_sub, map_add, LinearMap.sub_apply,
      apply_f_δ]
    fin_cases i <;> simp [s.apply_f_f]

/-- `v · βᵢ` is `1` for `i ∈ {7, 9}`, `-1` for `i = 8` and `0` otherwise. -/
theorem apply_reyeHyperbolic_one_reyeRoot (i : Fin 10) :
    B (s.reyeHyperbolic 1) (s.reyeRoot i) =
      if i = 7 ∨ i = 9 then 1 else if i = 8 then -1 else 0 := by
  cases i using Fin.cases with
  | zero => simp [reyeHyperbolic_one, s.apply_f_f]
  | succ i =>
    simp only [reyeRoot_succ, reyeHyperbolic_one, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, apply_δ_f]
    fin_cases i <;> simp [s.apply_f_f]

/-- The root `r` is orthogonal to the hyperbolic pair. -/
@[simp]
theorem apply_extraRoot_reyeHyperbolic (j : Fin 2) : B s.extraRoot (s.reyeHyperbolic j) = 0 := by
  fin_cases j <;> simp [reyeHyperbolic_zero, reyeHyperbolic_one, extraRoot_def, s.apply_f_f]

/-- The hyperbolic pair is orthogonal to the root `r`. -/
@[simp]
theorem apply_reyeHyperbolic_extraRoot (j : Fin 2) : B (s.reyeHyperbolic j) s.extraRoot = 0 := by
  fin_cases j <;> simp [reyeHyperbolic_zero, reyeHyperbolic_one, extraRoot_def, s.apply_f_f]

/-! ### The `E₇` sublattice -/

/-- The simple roots `α₁, …, α₇ = β₆, β₀, β₅, β₄, β₃, β₂, β₁` of the `E₇` sublattice of the Reye
lattice, in Bourbaki's numbering: the nodes `0, …, 6` of the T246 diagram form the `E₇` diagram
with branch node `β₄ = α₄`, short arm `β₀ = α₂` and long arm `β₃, β₂, β₁ = α₅, α₆, α₇`. -/
def reyeE₇Root (k : Fin 7) : M :=
  s.reyeRoot (![6, 0, 5, 4, 3, 2, 1] k)

/-- Unfold `reyeE₇Root` as a reindexing of the roots `βᵢ`. -/
theorem reyeE₇Root_def (k : Fin 7) : s.reyeE₇Root k = s.reyeRoot (![6, 0, 5, 4, 3, 2, 1] k) :=
  (rfl)

/-- The roots `β₀, …, β₆` span `E₇(-1)`: in Bourbaki's numbering their intersection matrix is the
negative of the Cartan matrix of type `E₇`. -/
theorem apply_reyeE₇Root_reyeE₇Root (k l : Fin 7) :
    B (s.reyeE₇Root k) (s.reyeE₇Root l) = -CartanMatrix.E 7 k l := by
  rw [reyeE₇Root_def, reyeE₇Root_def, apply_reyeRoot_reyeRoot]
  revert k l
  decide

/-- The `E₇` roots are orthogonal to the hyperbolic pair. -/
@[simp]
theorem apply_reyeE₇Root_reyeHyperbolic (k : Fin 7) (j : Fin 2) :
    B (s.reyeE₇Root k) (s.reyeHyperbolic j) = 0 := by
  rw [reyeE₇Root_def]
  match j with
  | 0 => rw [apply_reyeRoot_reyeHyperbolic_zero]; fin_cases k <;> decide
  | 1 => rw [apply_reyeRoot_reyeHyperbolic_one]; fin_cases k <;> decide

/-- The hyperbolic pair is orthogonal to the `E₇` roots. -/
@[simp]
theorem apply_reyeHyperbolic_reyeE₇Root (j : Fin 2) (k : Fin 7) :
    B (s.reyeHyperbolic j) (s.reyeE₇Root k) = 0 := by
  rw [reyeE₇Root_def]
  match j with
  | 0 => rw [apply_reyeHyperbolic_zero_reyeRoot]; fin_cases k <;> decide
  | 1 => rw [apply_reyeHyperbolic_one_reyeRoot]; fin_cases k <;> decide

/-- The `E₇` roots are orthogonal to the root `r`. -/
@[simp]
theorem apply_reyeE₇Root_extraRoot (k : Fin 7) : B (s.reyeE₇Root k) s.extraRoot = 0 := by
  rw [reyeE₇Root_def, apply_reyeRoot_extraRoot]
  fin_cases k <;> decide

/-- The root `r` is orthogonal to the `E₇` roots. -/
@[simp]
theorem apply_extraRoot_reyeE₇Root (k : Fin 7) : B s.extraRoot (s.reyeE₇Root k) = 0 := by
  rw [reyeE₇Root_def, apply_extraRoot_reyeRoot]
  fin_cases k <;> decide

/-- The `E₇` roots lie in the Reye lattice. -/
theorem reyeE₇Root_mem_reyeLattice (k : Fin 7) : s.reyeE₇Root k ∈ s.reyeLattice :=
  s.reyeRoot_mem_reyeLattice _

/-! ### The isometry with `U ⊕ E₇(-1) ⊕ ⟨-2⟩` -/

/-- The lattice `U ⊕ E₇(-1) ⊕ ⟨-2⟩`. -/
local notation "𝕃" =>
  orthogonalSum hyperbolicPlane (orthogonalSum (-typeE₇RootLattice) negativeA1)

/-- The standard basis of `U ⊕ E₇(-1) ⊕ ⟨-2⟩`: the isotropic basis `e, f` of `U`, the simple roots
of `E₇` in Bourbaki's numbering, and the generator of `⟨-2⟩`. -/
local notation "𝔟" =>
  orthogonalSumBasis hyperbolicPlane (orthogonalSum (-typeE₇RootLattice) negativeA1)
    hyperbolicPlaneBasis
    (orthogonalSumBasis (-typeE₇RootLattice) negativeA1 typeE₇SimpleRootBasis negativeA1Basis)

/-- The Gram matrix of the standard basis of `U ⊕ E₇(-1) ⊕ ⟨-2⟩`. -/
private theorem integralForm_basis (a b : Fin 2 ⊕ (Fin 7 ⊕ Fin 1)) :
    (𝕃).integralForm (𝔟 a) (𝔟 b) =
      Matrix.fromBlocks !![0, 1; 1, 0] 0 0
        (Matrix.fromBlocks (-CartanMatrix.E 7) 0 0 !![-2]) a b := by
  rw [← gramMatrix_apply, gramMatrix_orthogonalSum, gramMatrix_orthogonalSum, gramMatrix_neg,
    gramMatrix_hyperbolicPlaneBasis, gramMatrix_typeE₇SimpleRootBasis, gramMatrix_negativeA1Basis]

/-- The vectors `u, v`, `α₁, …, α₇` and `r` of the Reye lattice, indexed like the standard basis
of `U ⊕ E₇(-1) ⊕ ⟨-2⟩`. -/
private def normalVec : Fin 2 ⊕ (Fin 7 ⊕ Fin 1) → M
  | .inl j => s.reyeHyperbolic j
  | .inr (.inl k) => s.reyeE₇Root k
  | .inr (.inr _) => s.extraRoot

private theorem normalVec_mem (a : Fin 2 ⊕ (Fin 7 ⊕ Fin 1)) : s.normalVec a ∈ s.reyeLattice := by
  rcases a with j | k | _
  exacts [s.reyeHyperbolic_mem_reyeLattice j, s.reyeE₇Root_mem_reyeLattice k,
    s.extraRoot_mem_reyeLattice]

/-- The vectors `u, v`, `α₁, …, α₇` and `r` have the Gram matrix of the standard basis of
`U ⊕ E₇(-1) ⊕ ⟨-2⟩`. -/
private theorem apply_normalVec_normalVec (a b : Fin 2 ⊕ (Fin 7 ⊕ Fin 1)) :
    B (s.normalVec a) (s.normalVec b) =
      Matrix.fromBlocks !![0, 1; 1, 0] 0 0
        (Matrix.fromBlocks (-CartanMatrix.E 7) 0 0 !![-2]) a b := by
  rcases a with i | k | _ <;> rcases b with j | l | _
  · rw [Matrix.fromBlocks_apply₁₁]
    exact (s.apply_reyeHyperbolic_reyeHyperbolic i j).trans (by fin_cases i <;> fin_cases j <;> rfl)
  all_goals simp [normalVec, apply_reyeE₇Root_reyeE₇Root]

/-- The images of `β₀, …, β₉` in `U ⊕ E₇(-1) ⊕ ⟨-2⟩`: `βⱼ` for `j ≤ 6` is a simple root of `E₇`,
`β₇ = e - θ` for the highest root `θ = 2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆ + α₇` of `E₇`,
`β₈ = f - e` and `β₉ = ρ + e`, where `ρ` generates `⟨-2⟩`. -/
private noncomputable def modelImage : Fin 10 → 𝕃 :=
  ![𝔟 (.inr (.inl 1)), 𝔟 (.inr (.inl 6)), 𝔟 (.inr (.inl 5)), 𝔟 (.inr (.inl 4)),
    𝔟 (.inr (.inl 3)), 𝔟 (.inr (.inl 2)), 𝔟 (.inr (.inl 0)),
    𝔟 (.inl 0) - ((2 : ℤ) • 𝔟 (.inr (.inl 0)) + (2 : ℤ) • 𝔟 (.inr (.inl 1)) +
      (3 : ℤ) • 𝔟 (.inr (.inl 2)) + (4 : ℤ) • 𝔟 (.inr (.inl 3)) + (3 : ℤ) • 𝔟 (.inr (.inl 4)) +
      (2 : ℤ) • 𝔟 (.inr (.inl 5)) + 𝔟 (.inr (.inl 6))),
    𝔟 (.inl 1) - 𝔟 (.inl 0), 𝔟 (.inr (.inr 0)) + 𝔟 (.inl 0)]

/-- The coordinate map of the Reye lattice onto `U ⊕ E₇(-1) ⊕ ⟨-2⟩`. -/
private noncomputable def toModel : s.reyeLattice →ₗ[ℤ] 𝕃 :=
  s.reyeBasis.constr ℤ modelImage

private theorem toModel_reyeBasis (j : Fin 10) : s.toModel (s.reyeBasis j) = modelImage j :=
  Basis.constr_basis _ _ _ _

/-- The inverse coordinate map, sending the standard basis to `u, v`, `α₁, …, α₇` and `r`. -/
private noncomputable def ofModel : 𝕃 →ₗ[ℤ] s.reyeLattice :=
  (𝔟).constr ℤ fun a ↦ ⟨s.normalVec a, s.normalVec_mem a⟩

private theorem mk_reyeHyperbolic_zero :
    (⟨s.reyeHyperbolic 0, s.reyeHyperbolic_mem_reyeLattice 0⟩ : s.reyeLattice) =
      (2 : ℤ) • s.reyeBasis 0 + s.reyeBasis 1 + (2 : ℤ) • s.reyeBasis 2 +
        (3 : ℤ) • s.reyeBasis 3 + (4 : ℤ) • s.reyeBasis 4 + (3 : ℤ) • s.reyeBasis 5 +
          (2 : ℤ) • s.reyeBasis 6 + s.reyeBasis 7 := by
  ext
  simpa using s.reyeHyperbolic_zero_eq_sum

private theorem toModel_normalVec (a : Fin 2 ⊕ (Fin 7 ⊕ Fin 1)) :
    s.toModel ⟨s.normalVec a, s.normalVec_mem a⟩ = 𝔟 a := by
  have hu : s.toModel ⟨s.reyeHyperbolic 0, s.reyeHyperbolic_mem_reyeLattice 0⟩ = 𝔟 (.inl 0) := by
    rw [mk_reyeHyperbolic_zero]
    simp only [map_add, map_zsmul, toModel_reyeBasis, modelImage, Matrix.cons_val]
    abel
  rcases a with j | k | i
  · match j with
    | 0 => exact hu
    | 1 =>
      have h : (⟨s.normalVec (.inl 1), s.normalVec_mem (.inl 1)⟩ : s.reyeLattice) =
          ⟨s.reyeHyperbolic 0, s.reyeHyperbolic_mem_reyeLattice 0⟩ + s.reyeBasis 8 := by
        ext
        exact s.reyeHyperbolic_one_eq_add.trans (by simp)
      rw [h, map_add, hu, toModel_reyeBasis]
      simp [modelImage]
  · have h : (⟨s.normalVec (.inr (.inl k)), s.normalVec_mem (.inr (.inl k))⟩ : s.reyeLattice) =
        s.reyeBasis (![6, 0, 5, 4, 3, 2, 1] k) := by
      ext
      simp [normalVec, reyeE₇Root_def]
    rw [h, toModel_reyeBasis]
    fin_cases k <;> simp [modelImage]
  · have h : (⟨s.normalVec (.inr (.inr i)), s.normalVec_mem (.inr (.inr i))⟩ : s.reyeLattice) =
        s.reyeBasis 9 - ⟨s.reyeHyperbolic 0, s.reyeHyperbolic_mem_reyeLattice 0⟩ := by
      ext
      simp [normalVec, extraRoot_eq_sub]
    rw [h, map_sub, hu, toModel_reyeBasis]
    fin_cases i
    simp [modelImage]

private theorem ofModel_basis (a : Fin 2 ⊕ (Fin 7 ⊕ Fin 1)) :
    s.ofModel (𝔟 a) = ⟨s.normalVec a, s.normalVec_mem a⟩ :=
  Basis.constr_basis _ _ _ _

private theorem ofModel_modelImage (j : Fin 10) : s.ofModel (modelImage j) = s.reyeBasis j := by
  ext
  fin_cases j <;>
    simp only [modelImage, Matrix.cons_val, map_sub, map_add, map_zsmul, ofModel_basis,
      Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, normalVec, reyeE₇Root_def,
      coe_reyeBasis, Fin.reduceFinMk, Fin.isValue]
  · rw [reyeHyperbolic_zero_eq_sum]
    abel
  · rw [reyeHyperbolic_one_eq_add]
    abel
  · rw [extraRoot_eq_sub]
    abel

private theorem toModel_comp_ofModel : s.toModel ∘ₗ s.ofModel = LinearMap.id :=
  (𝔟).ext fun a ↦ by
    rw [LinearMap.comp_apply, ofModel_basis, toModel_normalVec, LinearMap.id_apply]

private theorem ofModel_comp_toModel : s.ofModel ∘ₗ s.toModel = LinearMap.id :=
  s.reyeBasis.ext fun j ↦ by
    rw [LinearMap.comp_apply, toModel_reyeBasis, ofModel_modelImage, LinearMap.id_apply]

/-- The basis `u, v`, `α₁, …, α₇`, `r` of the Reye lattice, the image of the standard basis of
`U ⊕ E₇(-1) ⊕ ⟨-2⟩` under `ofModel`. -/
private noncomputable def normalBasis : Basis (Fin 2 ⊕ (Fin 7 ⊕ Fin 1)) ℤ s.reyeLattice :=
  (𝔟).map (LinearEquiv.ofLinearMap s.ofModel s.toModel s.ofModel_comp_toModel
    s.toModel_comp_ofModel)

private theorem normalBasis_apply (a : Fin 2 ⊕ (Fin 7 ⊕ Fin 1)) :
    s.normalBasis a = ⟨s.normalVec a, s.normalVec_mem a⟩ := by
  rw [normalBasis, Basis.map_apply, LinearEquiv.coe_ofLinearMap, ofModel_basis]

/-- **The Reye lattice is isometric to `U ⊕ E₇(-1) ⊕ ⟨-2⟩`**: the restriction of `B` to the span
`R` of `β₀, …, β₉` is isometric to the orthogonal sum of the hyperbolic plane, the `E₇` root lattice
with its form negated and the rank-one lattice of norm `-2`. The inverse sends the isotropic basis
of the hyperbolic plane to `u = f₉ + f₁₀ - δ` and `v = f₈ + f₁₀ - δ`, the simple roots of `E₇` to
`β₆, β₀, β₅, β₄, β₃, β₂, β₁`, and the generator of `⟨-2⟩` to `r = δ - 2 f₁₀`. -/
noncomputable def reyeLatticeIsometry :
    (B.restrict s.reyeLattice).IsometryEquiv (𝕃).integralForm :=
  s.normalBasis.isometryEquivOfToMatrixEq 𝔟 <| by
    ext a b
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply, normalBasis_apply,
      normalBasis_apply, LinearMap.BilinForm.restrict_apply, integralForm_basis]
    exact s.apply_normalVec_normalVec a b

private theorem reyeLatticeIsometry_apply (x : s.reyeLattice) :
    s.reyeLatticeIsometry x = s.toModel x := by
  rw [reyeLatticeIsometry, Basis.isometryEquivOfToMatrixEq_apply]
  refine LinearMap.congr_fun (s.normalBasis.ext (f₁ := (s.normalBasis.equiv 𝔟 (.refl _) :
    s.reyeLattice →ₗ[ℤ] 𝕃)) fun a ↦ ?_) x
  rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, normalBasis_apply, ← ofModel_basis,
    ← LinearMap.comp_apply, toModel_comp_ofModel, Equiv.refl_apply, LinearMap.id_apply]

/-- The inclusion in `U ⊕ E₇(-1) ⊕ ⟨-2⟩` of the isotropic basis vector `e` or `f` of `U`. -/
local notation "𝔲 " j:max =>
  orthogonalSumInl hyperbolicPlane (orthogonalSum (-typeE₇RootLattice) negativeA1)
    (hyperbolicPlaneBasis j)

/-- The inclusion in `U ⊕ E₇(-1) ⊕ ⟨-2⟩` of the simple root `αₖ₊₁` of `E₇`. -/
local notation "𝔞 " k:max =>
  orthogonalSumInr hyperbolicPlane (orthogonalSum (-typeE₇RootLattice) negativeA1)
    (orthogonalSumInl (-typeE₇RootLattice) negativeA1 (typeE₇SimpleRootBasis k))

/-- The inclusion in `U ⊕ E₇(-1) ⊕ ⟨-2⟩` of the generator `ρ` of `⟨-2⟩`. -/
local notation "𝔯" =>
  orthogonalSumInr hyperbolicPlane (orthogonalSum (-typeE₇RootLattice) negativeA1)
    (orthogonalSumInr (-typeE₇RootLattice) negativeA1 (negativeA1Basis 0))

private theorem reyeLatticeIsometry_symm_apply (y : 𝕃) :
    s.reyeLatticeIsometry.symm y = s.ofModel y :=
  (s.reyeLatticeIsometry : s.reyeLattice ≃ₗ[ℤ] 𝕃).symm_apply_eq.2 <| by
    rw [LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, reyeLatticeIsometry_apply,
      ← LinearMap.comp_apply, toModel_comp_ofModel, LinearMap.id_apply]

/-- The inverse isometry sends the isotropic basis `e, f` of the hyperbolic plane to `u, v`. -/
@[simp]
theorem coe_reyeLatticeIsometry_symm_orthogonalSumInl (j : Fin 2) :
    (s.reyeLatticeIsometry.symm (orthogonalSumInl hyperbolicPlane
      (orthogonalSum (-typeE₇RootLattice) negativeA1) (hyperbolicPlaneBasis j)) : M) =
      s.reyeHyperbolic j := by
  have h := s.ofModel_basis (.inl j)
  simp only [orthogonalSumBasis_apply_inl] at h
  rw [reyeLatticeIsometry_symm_apply, h]
  rfl

/-- The inverse isometry sends the simple roots `α₁, …, α₇` of `E₇` to `β₆, β₀, β₅, β₄, β₃, β₂, β₁`.
-/
@[simp]
theorem coe_reyeLatticeIsometry_symm_orthogonalSumInr_orthogonalSumInl (k : Fin 7) :
    (s.reyeLatticeIsometry.symm (orthogonalSumInr hyperbolicPlane
      (orthogonalSum (-typeE₇RootLattice) negativeA1)
      (orthogonalSumInl (-typeE₇RootLattice) negativeA1 (typeE₇SimpleRootBasis k))) : M) =
      s.reyeE₇Root k := by
  have h := s.ofModel_basis (.inr (.inl k))
  simp only [orthogonalSumBasis_apply_inl, orthogonalSumBasis_apply_inr] at h
  rw [reyeLatticeIsometry_symm_apply, h]
  rfl

/-- The inverse isometry sends the generator of `⟨-2⟩` to `r = δ - 2 f₁₀`. -/
@[simp]
theorem coe_reyeLatticeIsometry_symm_orthogonalSumInr_orthogonalSumInr (i : Fin 1) :
    (s.reyeLatticeIsometry.symm (orthogonalSumInr hyperbolicPlane
      (orthogonalSum (-typeE₇RootLattice) negativeA1)
      (orthogonalSumInr (-typeE₇RootLattice) negativeA1 (negativeA1Basis i))) : M) =
      s.extraRoot := by
  have h := s.ofModel_basis (.inr (.inr i))
  simp only [orthogonalSumBasis_apply_inr] at h
  rw [reyeLatticeIsometry_symm_apply, h]
  rfl

/-- The isometry sends the roots `β₆, β₀, β₅, β₄, β₃, β₂, β₁` to the simple roots `α₁, …, α₇` of
`E₇`. -/
theorem reyeLatticeIsometry_reyeBasis_reyeE₇ (k : Fin 7) :
    s.reyeLatticeIsometry (s.reyeBasis (![6, 0, 5, 4, 3, 2, 1] k)) = 𝔞 k := by
  have h : modelImage (![6, 0, 5, 4, 3, 2, 1] k) = 𝔟 (.inr (.inl k)) := by
    fin_cases k <;> rfl
  rw [reyeLatticeIsometry_apply, toModel_reyeBasis, h, orthogonalSumBasis_apply_inr,
    orthogonalSumBasis_apply_inl]

/-- The isometry sends `β₇` to `e - θ`, where `θ = 2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆ + α₇` is the
highest root of `E₇`. -/
@[simp]
theorem reyeLatticeIsometry_reyeBasis_seven :
    s.reyeLatticeIsometry (s.reyeBasis 7) =
      𝔲 0 - ((2 : ℤ) • 𝔞 0 + (2 : ℤ) • 𝔞 1 + (3 : ℤ) • 𝔞 2 + (4 : ℤ) • 𝔞 3 + (3 : ℤ) • 𝔞 4 +
        (2 : ℤ) • 𝔞 5 + 𝔞 6) := by
  rw [reyeLatticeIsometry_apply, toModel_reyeBasis]
  simp only [modelImage, Matrix.cons_val, orthogonalSumBasis_apply_inl,
    orthogonalSumBasis_apply_inr]

/-- The isometry sends `β₈` to `f - e`. -/
@[simp]
theorem reyeLatticeIsometry_reyeBasis_eight :
    s.reyeLatticeIsometry (s.reyeBasis 8) = 𝔲 1 - 𝔲 0 := by
  rw [reyeLatticeIsometry_apply, toModel_reyeBasis]
  simp only [modelImage, Matrix.cons_val, orthogonalSumBasis_apply_inl]

/-- The isometry sends `β₉` to `ρ + e`, where `ρ` generates `⟨-2⟩`. -/
@[simp]
theorem reyeLatticeIsometry_reyeBasis_nine :
    s.reyeLatticeIsometry (s.reyeBasis 9) = 𝔯 + 𝔲 0 := by
  rw [reyeLatticeIsometry_apply, toModel_reyeBasis]
  simp only [modelImage, Matrix.cons_val, orthogonalSumBasis_apply_inl,
    orthogonalSumBasis_apply_inr]

end LinearMap.BilinForm.IsotropicTenSequence

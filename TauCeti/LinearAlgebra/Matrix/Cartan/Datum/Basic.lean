/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Matrix
import TauCeti.LinearAlgebra.LinearIndependent.NatSpan

/-!
# Symmetrizable Cartan data on full lattices

A Cartan datum in the sense of Lusztig is the lattice-level input of a quantized enveloping
algebra `U_v(A, X, Y)`: a weight lattice `X` and a coweight lattice `Y` in perfect duality, simple
roots `αᵢ ∈ X` and simple coroots `hᵢ ∈ Y`, each family linearly independent, whose pairings
`aᵢⱼ = ⟨αⱼ, hᵢ⟩` form a generalized Cartan matrix, together with a chosen positive symmetrizer
`dᵢ aᵢⱼ = dⱼ aⱼᵢ`.

Unlike a Mathlib `RootPairing`, only the simple roots are recorded, and the matrix may be of any
symmetrizable type, finite, affine or indefinite. Unlike a realization of a Cartan matrix over a
field, `Y` is the full coweight lattice: it is not replaced by the coroot lattice, and central and
isogeny directions of `Y` (vectors annihilated by every root, or a lattice strictly between the
coroot lattice and its saturation) are part of the datum. The quantum group has a toral generator
`K_y` for every `y ∈ Y`, so these directions matter.

The perfect pairing is recorded as a bilinear map with `LinearMap.IsPerfPair`, as for
`CartanMatrix.Realisation`. No finiteness or freeness of `X` and `Y` is imposed: nothing below
uses it, and the lattices of root data are the case of free `ℤ`-modules of finite rank.

## Main definitions

* `TauCeti.CartanDatum ι X Y`: a symmetrizable Cartan datum with index type `ι`, weight lattice
  `X` and coweight lattice `Y`.
* `TauCeti.CartanDatum.cartan`: its generalized Cartan matrix, `cartan i j = ⟨αⱼ, hᵢ⟩`.
* `TauCeti.CartanDatum.coreflection`: the simple reflection `y ↦ y − ⟨αᵢ, y⟩ hᵢ` of `Y`, and
  `TauCeti.CartanDatum.reflection`: the simple reflection `λ ↦ λ − ⟨λ, hᵢ⟩ αᵢ` of `X`, both
  Mathlib's `Module.reflection`; `TauCeti.CartanDatum.rootLatticeReflection`: the simple
  reflection of the root lattice `ι →₀ ℤ`.
* `TauCeti.CartanDatum.simpleTorus`: the toral direction `dᵢ hᵢ ∈ Y`.
* `TauCeti.CartanDatum.coweight`: the value `⟨λ, hᵢ⟩` of a weight on a simple coroot, and
  `TauCeti.CartanDatum.IsDominant`: `⟨λ, hᵢ⟩ ≥ 0` for every `i`.
* `TauCeti.CartanDatum.dominantWeights`: the submonoid `X⁺` of dominant weights.
* `TauCeti.CartanDatum.Hom`: a morphism of Cartan data, a linear map of coweight lattices carrying
  coroots to coroots and compatible with the roots, such as the one induced by a central isogeny.

## Main results

* `TauCeti.CartanDatum.cartan_eq_zero_iff`: the zero pattern of the Cartan matrix is symmetric.
* `TauCeti.CartanDatum.ne_of_cartan_ne_two`: an entry other than `2` is off the diagonal.
* `TauCeti.CartanDatum.cartan_pair_cases_of_mul_lt_four`: the six pairs `(aᵢⱼ, aⱼᵢ)` with
  `aᵢⱼ aⱼᵢ < 4`.
* `TauCeti.CartanDatum.pairing_reflection_coreflection`: the two reflections preserve the pairing.
* `TauCeti.CartanDatum.pairing_reflection_coroot_self`: `⟨sᵢ λ, hᵢ⟩ = -⟨λ, hᵢ⟩`.
* `TauCeti.CartanDatum.pairing_linearCombination_root_coroot_eq_mulVec`: `⟨Σⱼ cⱼαⱼ, hᵢ⟩` is the
  entry at `i` of the Cartan matrix applied to `c`.
* `TauCeti.CartanDatum.linearIndependent_simpleTorus`: the toral directions `dᵢ hᵢ` are linearly
  independent.
* `TauCeti.CartanDatum.pairing_root_linearCombination_eq_symmetrizer_mul`: `y = Σ cⱼdⱼhⱼ` satisfies
  `⟨αᵢ, y⟩ = dᵢ⟨x, hᵢ⟩` for `x = Σ cⱼαⱼ`.
* `TauCeti.CartanDatum.coreflection_simpleTorus`:
  `sᵢ(dⱼ hⱼ) = dⱼ hⱼ − aᵢⱼ dᵢ hᵢ`, by symmetrizability.
* `TauCeti.CartanDatum.finite_setOf_exists_add_eq_and_exists_eq_sub`: `(λ - Q⁺) ∩ (ν + Q⁺)` is
  finite, where `Q⁺` is the cone of nonnegative integral combinations of the simple roots.
* `TauCeti.CartanDatum.coxeterMatrixOfGeneralizedCartanMatrix_cartan_apply_eq_zero_iff`: the
  length of the braid relation between two distinct nodes, an entry of
  `TauCeti.coxeterMatrixOfGeneralizedCartanMatrix`, is one of `2, 3, 4, 6` exactly when their
  Cartan product `aᵢⱼ aⱼᵢ` is at most `3`.
* `TauCeti.CartanDatum.Hom.weightMap`: the induced map of weight lattices, the transpose of a
  morphism, which carries roots to roots (`TauCeti.CartanDatum.Hom.weightMap_root`).
* `TauCeti.CartanDatum.Hom.cartan_eq`, `TauCeti.CartanDatum.Hom.map_coreflection` and
  `TauCeti.CartanDatum.Hom.weightMap_reflection`: morphisms preserve the Cartan matrix and
  intertwine the reflections.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1 (Cartan data) and §2.2 (root data).
* V. G. Kac, *Infinite Dimensional Lie Algebras*, 3rd ed., Cambridge University Press, 1990,
  §1.1 and §2.1 (generalized Cartan matrices and symmetrizers).
-/

public section

namespace TauCeti

open Module

/-- A **symmetrizable Cartan datum** on full lattices: a perfect pairing `⟨-, -⟩ : X × Y → ℤ`,
linearly independent simple roots `αᵢ ∈ X` and simple coroots `hᵢ ∈ Y` such that the matrix
`aᵢⱼ = ⟨αⱼ, hᵢ⟩` is a generalized Cartan matrix (`aᵢᵢ = 2`, `aᵢⱼ ≤ 0` for `i ≠ j`), and a positive
symmetrizer `d` with `dᵢ aᵢⱼ = dⱼ aⱼᵢ`. The symmetry of the zero pattern of the matrix follows
from the symmetrizer (`TauCeti.CartanDatum.cartan_eq_zero_iff`). -/
structure CartanDatum (ι X Y : Type*) [AddCommGroup X] [AddCommGroup Y] where
  /-- The pairing `⟨-, -⟩` between weights and coweights. -/
  pairing : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ
  [isPerfPair_pairing : pairing.IsPerfPair]
  /-- The simple roots `αᵢ ∈ X`. -/
  root : ι → X
  /-- The simple coroots `hᵢ ∈ Y`. -/
  coroot : ι → Y
  linearIndependent_root : LinearIndependent ℤ root
  linearIndependent_coroot : LinearIndependent ℤ coroot
  pairing_root_coroot_self (i : ι) : pairing (root i) (coroot i) = 2
  pairing_root_coroot_nonpos {i j : ι} (hij : i ≠ j) : pairing (root j) (coroot i) ≤ 0
  /-- The symmetrizer `dᵢ`. -/
  symmetrizer : ι → ℕ
  symmetrizer_pos (i : ι) : 0 < symmetrizer i
  symmetrizer_mul_pairing (i j : ι) :
    (symmetrizer i : ℤ) * pairing (root j) (coroot i) = symmetrizer j * pairing (root i) (coroot j)

attribute [instance] CartanDatum.isPerfPair_pairing

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-! ### The Cartan matrix -/

/-- The generalized Cartan matrix of the datum, in the row convention `aᵢⱼ = ⟨αⱼ, hᵢ⟩`. -/
def cartan : Matrix ι ι ℤ :=
  .of fun i j ↦ D.pairing (D.root j) (D.coroot i)

-- `(rfl)`, not `rfl`: the body of `cartan` is not exposed, and the parenthesised form keeps this
-- proof out of the exported definitional-equality check.
lemma cartan_apply (i j : ι) : D.cartan i j = D.pairing (D.root j) (D.coroot i) := (rfl)

@[simp]
lemma pairing_root_coroot (i j : ι) : D.pairing (D.root j) (D.coroot i) = D.cartan i j :=
  (D.cartan_apply i j).symm

@[simp]
lemma cartan_apply_self (i : ι) : D.cartan i i = 2 := by
  rw [cartan_apply, D.pairing_root_coroot_self]

/-- Adding the simple root `αᵢ` raises the pairing with `hᵢ` by `2`. -/
lemma pairing_add_root_coroot_self (x : X) (i : ι) :
    D.pairing (x + D.root i) (D.coroot i) = D.pairing x (D.coroot i) + 2 := by
  rw [map_add, LinearMap.add_apply, D.pairing_root_coroot_self]

/-- The pairing of `x + nαᵢ` with `hᵢ` is `⟨x, hᵢ⟩ + 2n`. -/
lemma pairing_add_nsmul_root_coroot_self (x : X) (i : ι) (n : ℕ) :
    D.pairing (x + n • D.root i) (D.coroot i) = D.pairing x (D.coroot i) + 2 * n := by
  simp [D.pairing_root_coroot, mul_comm]

/-- The pairing of `x - nαᵢ` with `hᵢ` is `⟨x, hᵢ⟩ - 2n`. -/
lemma pairing_sub_nsmul_root_coroot_self (x : X) (i : ι) (n : ℕ) :
    D.pairing (x - n • D.root i) (D.coroot i) = D.pairing x (D.coroot i) - 2 * n := by
  simp [D.pairing_root_coroot, mul_comm]

/-- If `⟨x, hᵢ⟩ = m` and `⟨y, hᵢ⟩ = n`, then the pairing of `x + y - kαᵢ` with `hᵢ` is
`m + n - 2k`. -/
lemma pairing_add_sub_nsmul_root_coroot_self {x y : X} {i : ι} {m n k l : ℕ}
    (hx : D.pairing x (D.coroot i) = m) (hy : D.pairing y (D.coroot i) = n)
    (hl : l + 2 * k = m + n) : D.pairing (x + y - k • D.root i) (D.coroot i) = l := by
  rw [D.pairing_sub_nsmul_root_coroot_self, map_add, LinearMap.add_apply, hx, hy]
  omega

lemma cartan_nonpos {i j : ι} (hij : i ≠ j) : D.cartan i j ≤ 0 := by
  rw [cartan_apply]
  exact D.pairing_root_coroot_nonpos hij

lemma symmetrizer_mul_cartan (i j : ι) :
    (D.symmetrizer i : ℤ) * D.cartan i j = D.symmetrizer j * D.cartan j i := by
  simpa only [cartan_apply] using D.symmetrizer_mul_pairing i j

/-- The zero pattern of the Cartan matrix is symmetric: `aᵢⱼ = 0 ↔ aⱼᵢ = 0`. -/
lemma cartan_eq_zero_iff (i j : ι) : D.cartan i j = 0 ↔ D.cartan j i = 0 := by
  have hi : (D.symmetrizer i : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos i).ne'
  have hj : (D.symmetrizer j : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos j).ne'
  have h := D.symmetrizer_mul_cartan i j
  constructor <;> intro h₀
  · rw [h₀, mul_zero, eq_comm, mul_eq_zero] at h
    exact h.resolve_left hj
  · rw [h₀, mul_zero, mul_eq_zero] at h
    exact h.resolve_left hi

/-- The Cartan product `aᵢⱼ aⱼᵢ` of two nodes is nonnegative. -/
lemma cartan_mul_cartan_nonneg (i j : ι) : 0 ≤ D.cartan i j * D.cartan j i := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact mul_nonneg_of_nonpos_of_nonpos (D.cartan_nonpos hij) (D.cartan_nonpos hij.symm)

/-- An entry `aᵢⱼ ≠ 2` of the Cartan matrix is off the diagonal, since `aᵢᵢ = 2`. -/
theorem ne_of_cartan_ne_two {i j : ι} (h : D.cartan i j ≠ 2) : i ≠ j := by
  rintro rfl; exact h (D.cartan_apply_self i)

/-- The pairs `(aᵢⱼ, aⱼᵢ)` of off-diagonal Cartan entries with `aᵢⱼ aⱼᵢ < 4`: the types
`A₁ × A₁`, `A₂`, `B₂` (both ways round) and `G₂` (both ways round). -/
theorem cartan_pair_cases_of_mul_lt_four {i j : ι} (h4 : D.cartan i j * D.cartan j i < 4) :
    (D.cartan i j = 0 ∧ D.cartan j i = 0) ∨ (D.cartan i j = -1 ∧ D.cartan j i = -1) ∨
      (D.cartan i j = -2 ∧ D.cartan j i = -1) ∨ (D.cartan i j = -1 ∧ D.cartan j i = -2) ∨
      (D.cartan i j = -3 ∧ D.cartan j i = -1) ∨ (D.cartan i j = -1 ∧ D.cartan j i = -3) := by
  have hij : i ≠ j := by rintro rfl; rw [D.cartan_apply_self] at h4; omega
  have hz := D.cartan_eq_zero_iff i j
  have h1 := D.cartan_nonpos hij
  have h2 := D.cartan_nonpos hij.symm
  generalize D.cartan i j = a at *
  generalize D.cartan j i = b at *
  by_cases ha : a = 0
  · exact Or.inl ⟨ha, hz.mp ha⟩
  have hb : b ≠ 0 := fun hb => ha (hz.mpr hb)
  have ha' : a ≤ -1 := by omega
  have hb' : b ≤ -1 := by omega
  have : -3 ≤ a := by nlinarith
  have : -3 ≤ b := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-! ### Simple reflections -/

/-- The simple reflection `sᵢ y = y − ⟨αᵢ, y⟩ hᵢ` of the coweight lattice. -/
def coreflection (i : ι) : Y ≃ₗ[ℤ] Y :=
  Module.reflection (D.pairing_root_coroot_self i)

/-- The simple reflection `sᵢ λ = λ − ⟨λ, hᵢ⟩ αᵢ` of the weight lattice. -/
def reflection (i : ι) : X ≃ₗ[ℤ] X :=
  Module.reflection (f := D.pairing.flip (D.coroot i)) (x := D.root i) <| by
    rw [LinearMap.flip_apply, D.pairing_root_coroot_self]

lemma coreflection_apply (i : ι) (y : Y) :
    D.coreflection i y = y - D.pairing (D.root i) y • D.coroot i :=
  Module.reflection_apply _ _

lemma reflection_apply (i : ι) (x : X) :
    D.reflection i x = x - D.pairing x (D.coroot i) • D.root i :=
  Module.reflection_apply _ _

/-- The simple reflection of `Y` is Mathlib's `Module.reflection` along `hᵢ` for the form `αᵢ`. -/
lemma coreflection_eq_reflection (i : ι) :
    D.coreflection i = Module.reflection (D.pairing_root_coroot_self i) :=
  (rfl)

/-- The simple reflection of `X` is Mathlib's `Module.reflection` along `αᵢ` for the form `hᵢ`. -/
lemma reflection_eq_reflection (i : ι) :
    D.reflection i = Module.reflection (f := D.pairing.flip (D.coroot i)) (x := D.root i)
      (by rw [LinearMap.flip_apply, D.pairing_root_coroot_self]) :=
  (rfl)

lemma coreflection_coroot (i j : ι) :
    D.coreflection i (D.coroot j) = D.coroot j - D.cartan j i • D.coroot i := by
  rw [coreflection_apply, pairing_root_coroot]

lemma reflection_root (i j : ι) :
    D.reflection i (D.root j) = D.root j - D.cartan i j • D.root i := by
  rw [reflection_apply, pairing_root_coroot]

@[simp]
lemma coreflection_coroot_self (i : ι) : D.coreflection i (D.coroot i) = -D.coroot i :=
  Module.reflection_apply_self _

@[simp]
lemma reflection_root_self (i : ι) : D.reflection i (D.root i) = -D.root i :=
  Module.reflection_apply_self _

@[simp]
lemma coreflection_coreflection (i : ι) (y : Y) : D.coreflection i (D.coreflection i y) = y :=
  Module.involutive_reflection _ y

@[simp]
lemma reflection_reflection (i : ι) (x : X) : D.reflection i (D.reflection i x) = x :=
  Module.involutive_reflection _ x

@[simp]
lemma coreflection_symm (i : ι) : (D.coreflection i).symm = D.coreflection i :=
  Module.reflection_symm _

@[simp]
lemma reflection_symm (i : ι) : (D.reflection i).symm = D.reflection i :=
  Module.reflection_symm _

/-- A coweight annihilated by `αᵢ` is fixed by `sᵢ`. -/
lemma coreflection_of_pairing_eq_zero {i : ι} {y : Y} (h : D.pairing (D.root i) y = 0) :
    D.coreflection i y = y := by
  rw [coreflection_apply, h, zero_smul, sub_zero]

/-- A weight annihilated by `hᵢ` is fixed by `sᵢ`. -/
lemma reflection_of_pairing_eq_zero {i : ι} {x : X} (h : D.pairing x (D.coroot i) = 0) :
    D.reflection i x = x := by
  rw [reflection_apply, h, zero_smul, sub_zero]

/-- If `⟨λ, hᵢ⟩ = n` for a natural number `n`, then `sᵢ λ = λ - n αᵢ`. -/
lemma reflection_of_pairing_eq_natCast {i : ι} {x : X} {n : ℕ}
    (h : D.pairing x (D.coroot i) = n) : D.reflection i x = x - n • D.root i := by
  rw [reflection_apply, h, natCast_zsmul]

/-- If `⟨λ, hᵢ⟩ = -n` for a natural number `n`, then `sᵢ λ = λ + n αᵢ`. -/
lemma reflection_of_pairing_eq_neg_natCast {i : ι} {x : X} {n : ℕ}
    (h : D.pairing x (D.coroot i) = -n) : D.reflection i x = x + n • D.root i := by
  rw [reflection_apply, h, neg_smul, natCast_zsmul, sub_neg_eq_add]

/-- The simple reflection `sᵢ` of the root lattice `ι →₀ ℤ`: `sᵢ c = c - ⟨c, hᵢ⟩ εᵢ`, where
`⟨εⱼ, hᵢ⟩ = aᵢⱼ` and `εᵢ = Finsupp.single i 1`. It is Mathlib's `Module.reflection`. -/
noncomputable def rootLatticeReflection (i : ι) : (ι →₀ ℤ) ≃ₗ[ℤ] (ι →₀ ℤ) :=
  Module.reflection (f := Finsupp.linearCombination ℤ (D.cartan i)) (x := Finsupp.single i 1)
    (by simp)

lemma rootLatticeReflection_apply (i : ι) (c : ι →₀ ℤ) :
    D.rootLatticeReflection i c =
      c - Finsupp.linearCombination ℤ (D.cartan i) c • Finsupp.single i 1 :=
  Module.reflection_apply c _

@[simp]
lemma rootLatticeReflection_single (i j : ι) :
    D.rootLatticeReflection i (Finsupp.single j 1) =
      Finsupp.single j 1 - D.cartan i j • Finsupp.single i 1 := by
  simp [rootLatticeReflection_apply]

@[simp]
lemma rootLatticeReflection_rootLatticeReflection (i : ι) (c : ι →₀ ℤ) :
    D.rootLatticeReflection i (D.rootLatticeReflection i c) = c :=
  Module.involutive_reflection _ c

/-- `⟨sᵢ c, hᵢ⟩ = -⟨c, hᵢ⟩` for `c` in the root lattice. -/
@[simp]
lemma linearCombination_cartan_rootLatticeReflection (i : ι) (c : ι →₀ ℤ) :
    Finsupp.linearCombination ℤ (D.cartan i) (D.rootLatticeReflection i c) =
      -Finsupp.linearCombination ℤ (D.cartan i) c := by
  simp only [rootLatticeReflection_apply, map_sub, map_smul, Finsupp.linearCombination_single,
    cartan_apply_self, smul_eq_mul]
  ring

/-- The two simple reflections at a node are adjoint for the pairing. -/
lemma pairing_reflection (i : ι) (x : X) (y : Y) :
    D.pairing (D.reflection i x) y = D.pairing x (D.coreflection i y) := by
  simp only [reflection_apply, coreflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The simple reflection `sᵢ` changes the sign of the value of a weight on `hᵢ`. -/
@[simp]
lemma pairing_reflection_coroot_self (i : ι) (x : X) :
    D.pairing (D.reflection i x) (D.coroot i) = -D.pairing x (D.coroot i) := by
  rw [pairing_reflection, coreflection_coroot_self, map_neg]

/-- The simple reflections preserve the pairing: `⟨sᵢλ, sᵢy⟩ = ⟨λ, y⟩`. -/
@[simp]
lemma pairing_reflection_coreflection (i : ι) (x : X) (y : Y) :
    D.pairing (D.reflection i x) (D.coreflection i y) = D.pairing x y := by
  rw [pairing_reflection, coreflection_coreflection]

/-! ### Integral combinations of simple roots -/

/-- The pairing of an integral combination `Σⱼ cⱼ αⱼ` of simple roots with the coroot `hᵢ` is
`Σⱼ cⱼ aᵢⱼ`. -/
theorem pairing_linearCombination_root_coroot (c : ι →₀ ℤ) (i : ι) :
    D.pairing (Finsupp.linearCombination ℤ D.root c) (D.coroot i) =
      Finsupp.linearCombination ℤ (fun j ↦ D.cartan i j) c := by
  rw [← LinearMap.flip_apply, Finsupp.apply_linearCombination]
  simp only [Function.comp_def, LinearMap.flip_apply, pairing_root_coroot]

/-- For a finite index set, the pairing of `Σⱼ cⱼ αⱼ` with the coroot `hᵢ` is the entry at `i` of
the product of the Cartan matrix with the vector `c`. -/
theorem pairing_linearCombination_root_coroot_eq_mulVec [Fintype ι] (c : ι →₀ ℤ) (i : ι) :
    D.pairing (Finsupp.linearCombination ℤ D.root c) (D.coroot i) = D.cartan.mulVec c i := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Matrix.mulVec, dotProduct, mul_comm]

/-- The pairing of the simple root `αⱼ` with an integral combination `Σᵢ cᵢ hᵢ` of simple coroots is
the `j`-th entry of `Aᵀ c`. -/
theorem pairing_root_sum_smul_coroot [Fintype ι] (c : ι → ℤ) (j : ι) :
    D.pairing (D.root j) (∑ i, c i • D.coroot i) = (D.cartan.transpose.mulVec c) j := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The simple reflection `sᵢ` of `X` on an integral combination of the simple roots changes the
coefficient of `αᵢ` by `−Σⱼ cⱼ aᵢⱼ`. -/
theorem reflection_linearCombination_root (i : ι) (c : ι →₀ ℤ) :
    D.reflection i (Finsupp.linearCombination ℤ D.root c) =
      Finsupp.linearCombination ℤ D.root
        (c - Finsupp.linearCombination ℤ (fun j ↦ D.cartan i j) c • Finsupp.single i 1) := by
  rw [CartanDatum.reflection_apply, pairing_linearCombination_root_coroot, map_sub, map_zsmul,
    Finsupp.linearCombination_single, one_smul]

/-! ### Toral directions -/

/-- The toral direction `dᵢ hᵢ ∈ Y`, whose toral generator is `Kᵢ = K_(dᵢ hᵢ)` in the quantized
enveloping algebra. -/
def simpleTorus (i : ι) : Y :=
  D.symmetrizer i • D.coroot i

lemma simpleTorus_def (i : ι) : D.simpleTorus i = D.symmetrizer i • D.coroot i := (rfl)

/-- `⟨αᵢ, dⱼ hⱼ⟩ = dⱼ aⱼᵢ = dᵢ aᵢⱼ`. -/
lemma pairing_root_simpleTorus (i j : ι) :
    D.pairing (D.root i) (D.simpleTorus j) = D.symmetrizer i * D.cartan i j := by
  rw [simpleTorus_def, map_nsmul, pairing_root_coroot, nsmul_eq_mul, D.symmetrizer_mul_cartan]

@[simp]
lemma pairing_root_simpleTorus_self (i : ι) :
    D.pairing (D.root i) (D.simpleTorus i) = 2 * D.symmetrizer i := by
  rw [pairing_root_simpleTorus, cartan_apply_self, mul_comm]

/-- The simple toral directions `dᵢhᵢ` are linearly independent. -/
lemma linearIndependent_simpleTorus : LinearIndependent ℤ D.simpleTorus := by
  have h := D.linearIndependent_coroot.smul_of_isRightRegular
    (w := fun i => (D.symmetrizer i : ℤ)) fun i =>
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.2 (D.symmetrizer_pos i).ne')).right
  convert h using 1
  ext i
  simp [simpleTorus_def]

/-- The pairing of a simple root with a simple toral direction is symmetric in the two indices:
`⟨αᵢ, dⱼhⱼ⟩ = dᵢaᵢⱼ = dⱼaⱼᵢ = ⟨αⱼ, dᵢhᵢ⟩`. -/
lemma pairing_root_simpleTorus_comm (i j : ι) :
    D.pairing (D.root i) (D.simpleTorus j) = D.pairing (D.root j) (D.simpleTorus i) := by
  rw [pairing_root_simpleTorus, pairing_root_simpleTorus, D.symmetrizer_mul_cartan]

/-- `⟨αᵢ, ∑ cⱼdⱼhⱼ⟩ = ⟨∑ cⱼαⱼ, dᵢhᵢ⟩`: the symmetry of the pairing of simple roots with simple toral
directions, for an integral combination of simple roots. -/
lemma pairing_root_linearCombination (i : ι) (c : ι →₀ ℤ) :
    D.pairing (D.root i) (Finsupp.linearCombination ℤ D.simpleTorus c) =
      D.pairing (Finsupp.linearCombination ℤ D.root c) (D.simpleTorus i) := by
  have h : D.pairing (D.root i) ∘ D.simpleTorus = D.pairing.flip (D.simpleTorus i) ∘ D.root :=
    funext fun j => D.pairing_root_simpleTorus_comm i j
  rw [Finsupp.apply_linearCombination, h, ← Finsupp.apply_linearCombination, LinearMap.flip_apply]

/-- Replacing each `αⱼ` by the toral direction `dⱼhⱼ` in the root lattice vector `x = Σ cⱼαⱼ` gives
`y = Σ cⱼdⱼhⱼ` with `⟨αᵢ, y⟩ = dᵢ⟨x, hᵢ⟩` for all `i`. -/
lemma pairing_root_linearCombination_eq_symmetrizer_mul (c : ι →₀ ℤ) (i : ι) :
    D.pairing (D.root i) (Finsupp.linearCombination ℤ D.simpleTorus c) =
      D.symmetrizer i * D.pairing (Finsupp.linearCombination ℤ D.root c) (D.coroot i) := by
  rw [pairing_root_linearCombination, simpleTorus_def, map_nsmul, nsmul_eq_mul]

/-- Taking the linear combination of simple toral directions intertwines the simple
reflections on the root and coweight lattices. -/
theorem linearCombination_simpleTorus_rootLatticeReflection (i : ι) (c : ι →₀ ℤ) :
    Finsupp.linearCombination ℤ D.simpleTorus (D.rootLatticeReflection i c) =
      D.coreflection i (Finsupp.linearCombination ℤ D.simpleTorus c) := by
  rw [coreflection_apply, pairing_root_linearCombination_eq_symmetrizer_mul,
    pairing_linearCombination_root_coroot, mul_smul, smul_comm]
  simp [rootLatticeReflection_apply, simpleTorus_def]

/-- Taking the linear combination of simple toral directions carries a word of root lattice
reflections to the corresponding product of coweight reflections. -/
theorem linearCombination_simpleTorus_reflected (w : List ι) (c : ι →₀ ℤ) :
    Finsupp.linearCombination ℤ D.simpleTorus ((w.map D.rootLatticeReflection).prod c) =
      (w.map D.coreflection).prod (Finsupp.linearCombination ℤ D.simpleTorus c) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      D.linearCombination_simpleTorus_rootLatticeReflection, ih]

/-- The toral direction `κ(ν) = Σ νᵢ dᵢ hᵢ` of a positive degree `ν`. -/
noncomputable def degreeTorus (ν : ι →₀ ℕ) : Y :=
  Finsupp.linearCombination ℕ D.simpleTorus ν

lemma degreeTorus_def (ν : ι →₀ ℕ) :
    D.degreeTorus ν = Finsupp.linearCombination ℕ D.simpleTorus ν := (rfl)

@[simp]
lemma degreeTorus_zero : D.degreeTorus 0 = 0 :=
  map_zero _

@[simp]
lemma degreeTorus_add (μ ν : ι →₀ ℕ) : D.degreeTorus (μ + ν) = D.degreeTorus μ + D.degreeTorus ν :=
  map_add _ _ _

@[simp]
lemma degreeTorus_single (i : ι) (n : ℕ) :
    D.degreeTorus (Finsupp.single i n) = n • D.simpleTorus i :=
  Finsupp.linearCombination_single _ _ _

/-- The pairing with `κ(ν) = ∑ᵢ νᵢ dᵢ hᵢ` as a sum over the simple coroots. -/
theorem pairing_degreeTorus (μ : X) (ν : ι →₀ ℕ) :
    D.pairing μ (D.degreeTorus ν) =
      Finsupp.linearCombination ℕ (fun i => D.pairing μ (D.simpleTorus i)) ν := by
  rw [degreeTorus_def]
  exact Finsupp.apply_linearCombination ℕ (D.pairing μ).toAddMonoidHom.toNatLinearMap
    D.simpleTorus ν

/-- The toral direction `dᵢ hᵢ` has infinite order: `n ↦ n • dᵢ hᵢ` is injective, since
`⟨αᵢ, n dᵢ hᵢ⟩ = 2 dᵢ n`. -/
lemma zsmul_simpleTorus_injective (i : ι) :
    Function.Injective fun n : ℤ => n • D.simpleTorus i := by
  intro m n h
  have h' := congrArg (D.pairing (D.root i)) h
  simp only [map_zsmul, pairing_root_simpleTorus_self, smul_eq_mul] at h'
  have : (2 * D.symmetrizer i : ℤ) ≠ 0 := by have := D.symmetrizer_pos i; positivity
  exact mul_right_cancel₀ this h'

/-- `sᵢ (dⱼ hⱼ) = dⱼ hⱼ − aᵢⱼ (dᵢ hᵢ)`: by symmetrizability the reflections permute the toral
directions up to multiples of one another. -/
lemma coreflection_simpleTorus (i j : ι) :
    D.coreflection i (D.simpleTorus j) = D.simpleTorus j - D.cartan i j • D.simpleTorus i := by
  rw [coreflection_apply, pairing_root_simpleTorus, simpleTorus_def D i, smul_comm, ← natCast_zsmul,
    smul_smul]

@[simp]
lemma coreflection_simpleTorus_self (i : ι) :
    D.coreflection i (D.simpleTorus i) = -D.simpleTorus i := by
  rw [simpleTorus_def, map_nsmul, coreflection_coroot_self, smul_neg]

/-! ### Serre lengths -/

/-- The Serre exponent `(1 - aᵢⱼ).toNat`: equal to `1 - aᵢⱼ ≥ 1` for `i ≠ j` and `0` on the
diagonal `aᵢᵢ = 2`. -/
def serreLength (i j : ι) : ℕ := (1 - D.cartan i j).toNat

lemma serreLength_def (i j : ι) : D.serreLength i j = (1 - D.cartan i j).toNat := (rfl)

@[simp] lemma serreLength_self (i : ι) : D.serreLength i i = 0 := by simp [serreLength_def]

lemma one_le_serreLength {i j : ι} (hij : i ≠ j) : 1 ≤ D.serreLength i j := by
  have := D.cartan_nonpos hij; rw [serreLength_def]; omega

lemma serreLength_ne_zero {i j : ι} (hij : i ≠ j) : D.serreLength i j ≠ 0 :=
  Nat.ne_of_gt (D.one_le_serreLength hij)

lemma natCast_serreLength {i j : ι} (hij : i ≠ j) :
    (D.serreLength i j : ℤ) = 1 - D.cartan i j := by
  have := D.cartan_nonpos hij; rw [serreLength_def]; omega

/-- For `i ≠ j`, `n = (-aᵢⱼ).toNat` satisfies `(n : ℤ) = -aᵢⱼ`. -/
lemma natCast_toNat_neg_cartan {i j : ι} (hij : i ≠ j) :
    ((-D.cartan i j).toNat : ℤ) = -D.cartan i j :=
  Int.toNat_of_nonneg (neg_nonneg.mpr (D.cartan_nonpos hij))

/-- For `i ≠ j`, `sᵢ (dⱼ hⱼ) = dⱼ hⱼ + n (dᵢ hᵢ)` with the natural number `n = (-aᵢⱼ).toNat`. -/
lemma coreflection_simpleTorus_of_ne {i j : ι} (hij : i ≠ j) :
    D.coreflection i (D.simpleTorus j) =
      D.simpleTorus j + (-D.cartan i j).toNat • D.simpleTorus i := by
  rw [D.coreflection_simpleTorus, ← natCast_zsmul, D.natCast_toNat_neg_cartan hij, neg_smul,
    sub_eq_add_neg]

/-- For `i ≠ j`, the Serre length is `-aᵢⱼ + 1`. -/
lemma serreLength_eq_toNat_add_one {i j : ι} (hij : i ≠ j) :
    D.serreLength i j = (-D.cartan i j).toNat + 1 := by
  have := D.natCast_serreLength hij; have := D.natCast_toNat_neg_cartan hij; omega

lemma serreLength_of_cartan_eq_zero {i j : ι} (h : D.cartan i j = 0) : D.serreLength i j = 1 := by
  simp [serreLength_def, h]

/-! ### Dominant weights -/

/-- The value `⟨λ, hᵢ⟩ = D.pairing λ (D.coroot i)` of a weight `λ ∈ X` on the simple coroot
`hᵢ`. -/
def coweight (lam : X) (i : ι) : ℤ := D.pairing lam (D.coroot i)

-- `(rfl)`, not `rfl`: the body of `coweight` is not exposed.
lemma coweight_def (lam : X) (i : ι) : D.coweight lam i = D.pairing lam (D.coroot i) := (rfl)

@[simp] lemma coweight_zero (i : ι) : D.coweight 0 i = 0 := by
  rw [coweight_def, map_zero, LinearMap.zero_apply]

@[simp] lemma coweight_add (lam mu : X) (i : ι) :
    D.coweight (lam + mu) i = D.coweight lam i + D.coweight mu i := by
  simp only [coweight_def, map_add, LinearMap.add_apply]

@[simp] lemma coweight_root (i j : ι) : D.coweight (D.root j) i = D.cartan i j := by
  rw [coweight_def, pairing_root_coroot]

@[simp] lemma coweight_neg (lam : X) (i : ι) : D.coweight (-lam) i = -D.coweight lam i := by
  simp only [coweight_def, map_neg, LinearMap.neg_apply]

@[simp] lemma coweight_sub (lam mu : X) (i : ι) :
    D.coweight (lam - mu) i = D.coweight lam i - D.coweight mu i := by
  simp only [coweight_def, map_sub, LinearMap.sub_apply]

@[simp] lemma coweight_nsmul (n : ℕ) (lam : X) (i : ι) :
    D.coweight (n • lam) i = n • D.coweight lam i := by
  simp only [coweight_def, map_nsmul, LinearMap.smul_apply]

/-- If `⟨λ, hᵢ⟩ = 1`, then `⟨n λ, hᵢ⟩ = n`. -/
lemma coweight_nsmul_of_coweight_eq_one {lam : X} {i : ι} (h : D.coweight lam i = 1) (n : ℕ) :
    D.coweight (n • lam) i = n := by
  rw [coweight_nsmul, h, nsmul_one]

/-- For a natural number `n` and a weight `λ`, the integers `⟨n λ, hᵢ⟩` are divisible by `n`. -/
lemma dvd_coweight_nsmul (n : ℕ) (lam : X) (i : ι) : (n : ℤ) ∣ D.coweight (n • lam) i := by
  rw [coweight_nsmul, nsmul_eq_mul]
  exact dvd_mul_right _ _

@[simp] lemma coweight_zsmul (n : ℤ) (lam : X) (i : ι) :
    D.coweight (n • lam) i = n • D.coweight lam i := by
  simp only [coweight_def, map_zsmul, LinearMap.smul_apply]

/-- A weight `λ ∈ X` is **dominant** if `⟨λ, hᵢ⟩ ≥ 0` for every simple coroot `hᵢ`. -/
def IsDominant (lam : X) : Prop := ∀ i, 0 ≤ D.coweight lam i

/-- The defining property of a dominant weight. -/
theorem isDominant_iff {lam : X} : D.IsDominant lam ↔ ∀ i, 0 ≤ D.coweight lam i :=
  Iff.rfl

/-- The zero weight is dominant. -/
@[simp] theorem isDominant_zero : D.IsDominant 0 := fun _ => by
  rw [coweight_zero]

variable {D} in
/-- A sum of dominant weights is dominant. -/
theorem IsDominant.add {lam mu : X} (hlam : D.IsDominant lam) (hmu : D.IsDominant mu) :
    D.IsDominant (lam + mu) := fun i => by
  rw [coweight_add]
  exact add_nonneg (hlam i) (hmu i)

variable {D} in
/-- A natural multiple of a dominant weight is dominant. -/
theorem IsDominant.nsmul {lam : X} (hlam : D.IsDominant lam) (n : ℕ) :
    D.IsDominant (n • lam) := fun i => by
  rw [coweight_nsmul]
  exact nsmul_nonneg (hlam i) n

/-- The submonoid `X⁺` of dominant weights: the `λ ∈ X` with `⟨λ, hᵢ⟩ ≥ 0` for every simple
coroot `hᵢ`. -/
def dominantWeights : AddSubmonoid X where
  carrier := {lam | D.IsDominant lam}
  zero_mem' := D.isDominant_zero
  add_mem' h h' := h.add h'

@[simp]
theorem mem_dominantWeights {lam : X} : lam ∈ D.dominantWeights ↔ D.IsDominant lam := Iff.rfl

/-- A sum of simple roots along a nonempty word is nonzero, as the simple roots are linearly
independent. -/
theorem list_sum_map_root_ne_zero {w : List ι} (hw : w ≠ []) :
    (w.map D.root).sum ≠ 0 := by
  classical
  intro h
  rw [Finset.sum_list_map_count] at h
  replace h : ∑ i ∈ w.toFinset, (w.count i : ℤ) • D.root i = 0 := by simpa [natCast_zsmul] using h
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil w hw
  have := linearIndependent_iff'.mp D.linearIndependent_root w.toFinset _ h i
    (List.mem_toFinset.mpr hi)
  exact (List.count_pos_iff.mpr hi).ne' (by exact_mod_cast this)

/-- The cone of nonnegative integral combinations of the simple roots is pointed. -/
theorem eq_zero_of_mem_closure_of_neg_mem {x : X}
    (h : x ∈ AddSubmonoid.closure (Set.range D.root))
    (h' : -x ∈ AddSubmonoid.closure (Set.range D.root)) : x = 0 := by
  rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid] at h h'
  exact (D.linearIndependent_root.restrict_scalars' ℕ).eq_zero_of_mem_natSpan_of_neg_mem h h'

/-- A multiple `n αᵢ`, `n ≥ 0`, of a simple root is a sum of simple roots. -/
theorem nsmul_root_mem_closure (i : ι) (n : ℕ) :
    n • D.root i ∈ AddSubmonoid.closure (Set.range D.root) :=
  nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) n

/-- A sum of simple roots with a positive multiple of a simple root among them is nonzero. -/
theorem add_succ_nsmul_root_ne_zero {x : X} (hx : x ∈ AddSubmonoid.closure (Set.range D.root))
    (i : ι) (n : ℕ) : x + (n + 1) • D.root i ≠ 0 := by
  intro h
  refine D.list_sum_map_root_ne_zero (List.cons_ne_nil i (List.replicate n i)) ?_
  rw [← List.replicate_succ, List.map_replicate, List.sum_replicate]
  exact D.eq_zero_of_mem_closure_of_neg_mem (D.nsmul_root_mem_closure i _)
    (by rwa [neg_eq_of_add_eq_zero_left h])

/-- Only finitely many weights `κ` satisfy `κ ∈ λ - Q⁺` and `κ ∈ ν + Q⁺`, where `Q⁺ = ⊕ ℕ αᵢ`. -/
theorem finite_setOf_exists_add_eq_and_exists_eq_sub (lam ν : X) :
    {κ : X | (∃ γ : ι →₀ ℕ, κ + Finsupp.linearCombination ℕ D.root γ = lam) ∧
      ∃ δ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root δ = κ - ν}.Finite := by
  have hmem (γ : ι →₀ ℕ) : Finsupp.linearCombination ℕ D.root γ ∈
      Submodule.span ℕ (Set.range D.root) :=
    Finsupp.range_linearCombination ℕ (v := D.root) ▸ LinearMap.mem_range_self _ γ
  have hv : LinearIndependent ℕ D.root := D.linearIndependent_root.restrict_scalars' ℕ
  refine ((hv.finite_pairs_sub_mem_natSpan lam 0 ν).image Prod.fst).subset ?_
  rintro κ ⟨⟨γ, hγ⟩, δ, hδ⟩
  refine ⟨(κ, ν - κ), ⟨?_, ?_, add_sub_cancel κ ν⟩, rfl⟩
  · rw [← hγ, add_sub_cancel_left]
    exact hmem γ
  · rw [zero_sub, neg_sub, ← hδ]
    exact hmem δ

/-! ### Braid lengths -/

variable [DecidableEq ι]

/-- The length of the braid relation between two distinct nodes, the entry of the Coxeter matrix
`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix` of the Cartan matrix, is one of `2, 3, 4, 6`
exactly when their Cartan product `aᵢⱼ aⱼᵢ` is at most `3`, and `0`, an infinite order, otherwise.
For two distinct nodes the Cartan product `4` means an affine pair such as `A₁^(1)`, where no braid
relation holds. -/
lemma coxeterMatrixOfGeneralizedCartanMatrix_cartan_apply_eq_zero_iff {i j : ι} (hij : i ≠ j) :
    coxeterMatrixOfGeneralizedCartanMatrix D.cartan i j = 0 ↔
      3 < D.cartan i j * D.cartan j i := by
  refine ⟨fun h ↦ not_le.mp fun hle ↦ ?_, fun h ↦
    coxeterMatrixOfGeneralizedCartanMatrix_apply_of_four_le _ hij (by omega)⟩
  have hmem := mem_zero_one_two_three_iff.mpr ⟨D.cartan_mul_cartan_nonneg i j, by omega⟩
  have := two_le_coxeterOrder hmem
  rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four _ hij (by omega)] at h
  omega

end CartanDatum

end TauCeti

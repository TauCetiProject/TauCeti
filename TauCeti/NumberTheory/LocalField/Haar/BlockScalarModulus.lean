/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.CentralTorus
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus

/-!
# The modulus character on the block-scalar torus of a parabolic subgroup of `GL_n`

Let `F` be a nonarchimedean local field, let `P = M N` be the parabolic subgroup of `GL m F` of the
block upper triangular matrices for a ranking `b : m → α` of the indices, and let `δ_P` be its
modulus character: `δ_P(p)` is the factor by which `u ↦ p u p⁻¹` scales Haar measure on `N`. This
file computes `δ_P` on the split central torus of `M`, which consists of the block-scalar matrices
with entry `a (b i)` in row `i` for families of units `a : α → Fˣ`, and defines the *negative cone*
of the families for which conjugation by `a` contracts `N`. On this cone `δ_P` is at most `1`, and
it is `1` on the families which are compact modulo the centre of `GL m F`. The growth conditions on
exponents of representations of `GL m F` are inequalities on the negative cone in terms of `δ_P`.

## Main definitions

* `TauCeti.blockNegativeCone F b`: the negative cone of the block-scalar torus.
* `TauCeti.blockCompactModCenter F b`: the families which are compact modulo the centre.
* `TauCeti.blockScalarModulus F b`: the homomorphism `a ↦ δ_P(a)`.

## Main results

* `TauCeti.val_blockModulusChar_blockScalar`: `δ_P(a)` is the value of `TauCeti.blockModulusChar` at
  the block-scalar matrix of `a`.
* `TauCeti.dominantTorus_le_blockNegativeCone`: the dominant torus lies in the negative cone.
* `TauCeti.blockScalarModulus_eq_prod`: `δ_P(a) = ∏_{b i < b j} |a (b i)| / |a (b j)|`.
* `TauCeti.blockScalarModulus_le_one`, `TauCeti.blockScalarModulus_lt_one`,
  `TauCeti.blockScalarModulus_lt_one_of_notMem_blockCompactModCenter`: the modulus on the negative
  cone.
* `TauCeti.blockScalarModulus_comp_of_monotone`: the modulus for a coarser ranking.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and §4.4.
-/

public section

open Matrix ValuativeRel

namespace TauCeti

open BlockTriangularGroup

variable (F : Type*) {m α : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α)

/-- **The negative cone** of the block-scalar torus for a ranking `b`: the families `a` with
`|a (b i)| ≤ |a (b j)|` whenever `b i < b j`. For these the roots of the torus in the unipotent
radical, `a (b i) / a (b j)`, have absolute value at most `1`, so that conjugation by `a` contracts
the unipotent radical. The walls are included. -/
def blockNegativeCone : Submonoid (α → Fˣ) where
  carrier := {a | ∀ i j, b i < b j →
    normalizedAbsoluteValue F (a (b i) : F) ≤ normalizedAbsoluteValue F (a (b j) : F)}
  one_mem' := by simp
  mul_mem' ha hc i j hij := by
    simpa using mul_le_mul' (ha i j hij) (hc i j hij)

variable {F b}

omit [Fintype m] [DecidableEq m] in
/-- Membership in the negative cone. -/
@[simp]
theorem mem_blockNegativeCone_iff {a : α → Fˣ} : a ∈ blockNegativeCone F b ↔ ∀ i j, b i < b j →
    normalizedAbsoluteValue F (a (b i) : F) ≤ normalizedAbsoluteValue F (a (b j) : F) :=
  .rfl

omit [Fintype m] [DecidableEq m] in
variable (F b) in
/-- The families with monotone valuations, which form the dominant torus, lie in the negative cone
of every ranking. -/
theorem dominantTorus_le_blockNegativeCone :
    dominantTorus α (valuation F) ≤ blockNegativeCone F b := fun _ ha ↦
  mem_blockNegativeCone_iff.2 fun _ _ hij ↦
    (normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff _ _).2 <|
      (mem_dominantTorus_iff _ _).1 ha hij.le

omit [Fintype m] [DecidableEq m] in
/-- Relabelling the indices does not change the negative cone. -/
@[simp]
theorem blockNegativeCone_comp_symm {n : Type*} (e : m ≃ n) :
    blockNegativeCone F (b ∘ e.symm) = blockNegativeCone F b := by
  ext a
  simp only [mem_blockNegativeCone_iff, Function.comp_apply]
  exact ⟨fun h i j hij ↦ by simpa using h (e i) (e j) (by simpa using hij), fun h i j ↦ h _ _⟩

variable (F b)

/-- **The families which are compact modulo the centre**: the families `a` whose values at the ranks
of `b` which occur all have the same absolute value. Their block-scalar matrices are the products of
a scalar matrix and a block-scalar matrix with entries in the units of the ring of integers. -/
def blockCompactModCenter : Subgroup (α → Fˣ) where
  carrier := {a | ∀ i j,
    normalizedAbsoluteValue F (a (b i) : F) = normalizedAbsoluteValue F (a (b j) : F)}
  one_mem' := by simp
  mul_mem' ha hc i j := by simp [ha i j, hc i j]
  inv_mem' ha i j := by simp [ha i j]

variable {F b}

omit [Fintype m] [DecidableEq m] [LinearOrder α] in
/-- Membership in the subgroup of families which are compact modulo the centre. -/
@[simp]
theorem mem_blockCompactModCenter_iff {a : α → Fˣ} : a ∈ blockCompactModCenter F b ↔ ∀ i j,
    normalizedAbsoluteValue F (a (b i) : F) = normalizedAbsoluteValue F (a (b j) : F) :=
  .rfl

omit [Fintype m] [DecidableEq m] [LinearOrder α] in
/-- Relabelling the indices does not change which families are compact modulo the centre. -/
@[simp]
theorem blockCompactModCenter_comp_symm {n : Type*} (e : m ≃ n) :
    blockCompactModCenter F (b ∘ e.symm) = blockCompactModCenter F b := by
  ext a
  simp [← e.forall_congr_right]

variable (F b)

/-- **The modulus of a block-scalar matrix** for the parabolic subgroup `P = M N` of a ranking `b`:
the factor `δ_P(a) = |det(Ad(a) | Lie N)|` by which `u ↦ a u a⁻¹` scales Haar measure on `N`, as a
homomorphism in `a`. It is the restriction of `TauCeti.blockModulusChar` to the block-scalar torus
(`TauCeti.val_blockModulusChar_blockScalar`). -/
noncomputable def blockScalarModulus : (α → Fˣ) →* ℚ≥0 :=
  (normalizedAbsoluteValue F : F →* ℚ≥0).comp <|
    (Units.coeHom F).comp <| (blockRadicalAdDet F b).comp (blockScalar b)

variable {F b}

/-- Unfolding of `TauCeti.blockScalarModulus`. -/
theorem blockScalarModulus_def (a : α → Fˣ) : blockScalarModulus F b a =
    normalizedAbsoluteValue F (blockRadicalAdDet F b (blockScalar b a) : F) :=
  (rfl)

/-- The modulus of a block-scalar matrix is the factor by which its conjugation scales Haar measure
on the unipotent radical. -/
theorem conjModulus_blockScalar (a : α → Fˣ) :
    (unitriangularSubgroup b F).conjModulus (Subgroup.inclusion
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) (blockScalar b a)) =
      blockScalarModulus F b a :=
  conjModulus_unitriangularSubgroup _

/-- **The modulus of a block-scalar matrix is the value of the modulus character** `δ_P` of the
parabolic subgroup, `TauCeti.blockModulusChar` for the unit `u = q`, with coefficients in a division
semiring. -/
theorem val_blockModulusChar_blockScalar {K : Type*} [DivisionSemiring K] {u : Kˣ}
    (hu : (u : K) = Nat.card 𝓀[F]) (a : α → Fˣ) :
    (blockModulusChar F b u (blockScalar b a) : K) = blockScalarModulus F b a := by
  rw [val_blockModulusChar_eq_normalizedAbsoluteValue hu, blockScalarModulus_def]

/-- The modulus of a block-scalar matrix is the product of the absolute values of the ratios
`a (b i) / a (b j)` over the entries `(i, j)` above the diagonal blocks. -/
theorem blockScalarModulus_eq_prod (a : α → Fˣ) :
    blockScalarModulus F b a = ∏ p : m × m with b p.1 < b p.2,
      normalizedAbsoluteValue F (a (b p.1) : F) / normalizedAbsoluteValue F (a (b p.2) : F) := by
  simp only [blockScalarModulus_def, blockRadicalAdDet_blockScalar, Units.coe_prod, map_prod,
    Units.val_div_eq_div_val, map_div₀]

/-- The modulus of a block-scalar matrix is positive. -/
theorem blockScalarModulus_pos (a : α → Fˣ) : 0 < blockScalarModulus F b a :=
  (normalizedAbsoluteValue F).pos (Units.ne_zero _)

/-- The modulus is at most `1` on the negative cone. -/
theorem blockScalarModulus_le_one {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) :
    blockScalarModulus F b a ≤ 1 := by
  rw [blockScalarModulus_eq_prod]
  exact Finset.prod_le_one fun p hp ↦
    div_le_one_of_le₀ (mem_blockNegativeCone_iff.1 ha _ _ (by simpa using hp)) zero_le

/-- The modulus is less than `1` at an element of the negative cone for which some root in the
unipotent radical has absolute value less than `1`. -/
theorem blockScalarModulus_lt_one {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) {i j : m}
    (hij : b i < b j)
    (h : normalizedAbsoluteValue F (a (b i) : F) < normalizedAbsoluteValue F (a (b j) : F)) :
    blockScalarModulus F b a < 1 := by
  have hpos (x : α) : 0 < normalizedAbsoluteValue F (a x : F) :=
    (normalizedAbsoluteValue F).pos (a x).ne_zero
  rw [blockScalarModulus_eq_prod, ← Finset.prod_const_one]
  exact Finset.prod_lt_prod₀ (fun p _ ↦ div_pos (hpos _) (hpos _))
    (fun p hp ↦ div_le_one_of_le₀ (mem_blockNegativeCone_iff.1 ha _ _ (by simpa using hp)) zero_le)
    ⟨(i, j), by simpa using hij, (div_lt_one (hpos _)).2 h⟩

/-- The modulus is less than `1` at the elements of the negative cone which are not compact modulo
the centre. -/
theorem blockScalarModulus_lt_one_of_notMem_blockCompactModCenter {a : α → Fˣ}
    (ha : a ∈ blockNegativeCone F b) (ha' : a ∉ blockCompactModCenter F b) :
    blockScalarModulus F b a < 1 := by
  rw [mem_blockCompactModCenter_iff] at ha'
  push Not at ha'
  obtain ⟨i, j, hij⟩ := ha'
  have hb : b i ≠ b j := fun h ↦ hij (by rw [h])
  obtain h | h := hb.lt_or_gt
  · exact blockScalarModulus_lt_one ha h ((mem_blockNegativeCone_iff.1 ha _ _ h).lt_of_ne hij)
  · exact blockScalarModulus_lt_one ha h ((mem_blockNegativeCone_iff.1 ha _ _ h).lt_of_ne hij.symm)

/-- The modulus is `1` at a family which is compact modulo the centre. -/
theorem blockScalarModulus_eq_one {a : α → Fˣ} (ha : a ∈ blockCompactModCenter F b) :
    blockScalarModulus F b a = 1 := by
  rw [blockScalarModulus_eq_prod]
  exact Finset.prod_eq_one fun p _ ↦ by
    rw [mem_blockCompactModCenter_iff.1 ha p.1 p.2,
      div_self ((normalizedAbsoluteValue F).ne_zero (Units.ne_zero _))]

/-- Relabelling the indices does not change the modulus. -/
@[simp]
theorem blockScalarModulus_comp_symm {n : Type*} [Fintype n] [DecidableEq n] (e : m ≃ n)
    (a : α → Fˣ) :
    blockScalarModulus F (b ∘ e.symm) a = blockScalarModulus F b a := by
  simp only [blockScalarModulus_eq_prod, Finset.prod_filter]
  exact Fintype.prod_equiv (e.prodCongr e).symm _ _ fun p ↦ by simp

/-- **The modulus of a coarser ranking.** For a monotone map `g` of ranks, the modulus along `g ∘ b`
of a family `a` is the modulus along `b` of the family `a ∘ g`: the roots on which the two products
differ have the value `1` on `a ∘ g`. -/
theorem blockScalarModulus_comp_of_monotone {β : Type*} [LinearOrder β] {g : α → β}
    (hg : Monotone g) (a : β → Fˣ) :
    blockScalarModulus F b (a ∘ g) = blockScalarModulus F (g ∘ b) a := by
  rw [blockScalarModulus_eq_prod, blockScalarModulus_eq_prod]
  refine (Finset.prod_subset (fun p hp ↦ ?_) fun p hp hp' ↦ ?_).symm
  · simpa using hg.reflect_lt (by simpa using hp)
  · have h : g (b p.1) = g (b p.2) :=
      le_antisymm (hg (by simpa using hp : b p.1 < b p.2).le) (by simpa using hp')
    simp only [Function.comp_apply, h]
    exact div_self ((normalizedAbsoluteValue F).ne_zero (Units.ne_zero _))

end TauCeti

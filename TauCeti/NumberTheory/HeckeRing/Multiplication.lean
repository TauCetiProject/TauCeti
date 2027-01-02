/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support

/-!
# Hecke rings: the convolution product

The convolution product
`HeckeCosetModule Δ H₁ H₂ R × HeckeCosetModule Δ H₂ H₃ R → HeckeCosetModule Δ H₁ H₃ R`
of Hecke coset modules with coefficients in a semiring `R`, following [Shimura][shimura1971],
Chapter 3. On basis elements the product is `[D₁] * [D₂] = ∑_D m(D₁, D₂; D) [D]`, where the
structure constants `m` are Shimura's multiplicities cast into `R`. On the diagonal
`H₁ = H₂ = H₃` this is the multiplication of the Hecke ring.

Vendored from mathlib4 PR
[#41277](https://github.com/leanprover-community/mathlib4/pull/41277) (Chris Birkbeck).

## Main definitions

* `HeckeCosetModule.structureConstants`: the formal sum `∑_D m(g₁, g₂; D) [D]` of the structure
  constants of a product of two double cosets.
* `HeckeCosetModule.mul`: the convolution product
  `HeckeCosetModule Δ H₁ H₂ R → HeckeCosetModule Δ H₂ H₃ R → HeckeCosetModule Δ H₁ H₃ R`.

## Main results

* `HeckeCosetModule.mul_single_one_single_one`: the convolution of two unit basis elements is
  their sum of structure constants.
* `HeckeCosetModule.single_mul_single`: the product of two basis elements.
* `HeckeCosetModule.mul_apply_eq_sum`: the coefficients of a product, expanded along the support
  of the left factor.
* `HeckeCosetModule.exists_mul_eq_of_mul_apply_ne_zero`: an element of a double coset in the
  support of a convolution product is a product of elements of double cosets in the supports of the
  factors — stated for three subgroups and `mul`.
* `HeckeCosetModule.mul_single_single_eq_single_of_mulMap_eq`: when every pair lands in
  `D₃`, the product of the unit basis elements is supported there with the cast multiplicity.
* `HeckeCosetModule.mul_single_single_eq_single_of_mul_subset_doubleCoset`: the same formula when
  the product of the double cosets of `g₁` and `g₂` is contained in the double coset of `g₃`.
* `HeckeCosetModule.mul_single_single_of_mulMap_eq`: when the coset decomposition of `D₁ · D₂`
  multiplies into a single coset `D₃` with multiplicity at most one, `[D₁] · [D₂] = [D₃]` —
  stated for three subgroups and `mul`, so it covers the bimodule case, not only the ring.
* the `NonUnitalNonAssocSemiring (𝕋 Δ H R)` instance.
-/

public section

open DoubleCoset Finsupp
open scoped Pointwise

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ H₃ : Subgroup G}

variable (R : Type*) [Semiring R]

open Classical in
/-- The structure constants of the Hecke product: `structureConstants H₁ H₂ H₃ R g₁ g₂` is the
formal sum `∑_D m(g₁, g₂; D) [D]` over mixed double cosets, with Shimura's multiplicities cast
into `R`. -/
noncomputable def structureConstants (H₁ H₂ H₃ : Subgroup G) [IsHeckeTriple Δ H₁ H₂]
    [IsHeckeTriple Δ H₂ H₃] (g₁ g₂ : Δ) : HeckeCosetModule Δ H₁ H₃ R :=
  Finsupp.onFinset (Finset.univ.image (HeckeCoset.mulMap H₁ H₂ H₃ g₁ g₂))
    (fun D ↦ (multiplicity H₁ H₂ H₃ (g₁ : G) (g₂ : G) (D.rep : G) : R))
    (fun D hD ↦ (HeckeCoset.mem_image_mulMap_iff g₁ g₂ D).mpr
      fun h0 ↦ hD (by rw [h0, Nat.cast_zero]))

@[simp] lemma structureConstants_apply [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (g₁ g₂ : Δ) (D : HeckeCoset Δ H₁ H₃) :
    structureConstants R H₁ H₂ H₃ g₁ g₂ D =
      (multiplicity H₁ H₂ H₃ (g₁ : G) (g₂ : G) (D.rep : G) : R) := (rfl)

/-- **The structure constants collapse to one basis element when the multiplicity does.** Given
that the multiplicity at `D` is one and vanishes at every other coset, `g₁ * g₂` has `D`'s basis
element for its structure constants. -/
lemma structureConstants_eq_single [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    {g₁ g₂ : Δ} {D : HeckeCoset Δ H₁ H₃}
    (hone : multiplicity H₁ H₂ H₃ (g₁ : G) (g₂ : G) (D.rep : G) = 1)
    (hzero : ∀ A : HeckeCoset Δ H₁ H₃, D ≠ A →
      multiplicity H₁ H₂ H₃ (g₁ : G) (g₂ : G) (A.rep : G) = 0) :
    structureConstants R H₁ H₂ H₃ g₁ g₂ = single R D 1 := by
  classical
  ext A
  rw [structureConstants_apply, single_apply]
  split_ifs with h
  · rw [← h, hone, Nat.cast_one]
  · rw [hzero A h, Nat.cast_zero]

open Classical in
/-- The support of the structure constants is contained in the image of `mulMap`. -/
lemma support_structureConstants_subset [IsHeckeTriple Δ H₁ H₂]
    [IsHeckeTriple Δ H₂ H₃] (g₁ g₂ : Δ) :
    (structureConstants R H₁ H₂ H₃ g₁ g₂).support ⊆
      Finset.univ.image (HeckeCoset.mulMap H₁ H₂ H₃ g₁ g₂) :=
  Finsupp.support_onFinset_subset

/-- The convolution product of Hecke coset modules, defined via the structure constants. The
diagonal case is the multiplication of the Hecke ring; see the `Mul (𝕋 Δ H R)` instance. -/
noncomputable def mul [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) :
    HeckeCosetModule Δ H₁ H₃ R :=
  f.sum fun D₁ b₁ ↦ g.sum fun D₂ b₂ ↦ b₁ • b₂ • structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep

lemma mul_eq_sum [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) : mul R f g =
      f.sum fun D₁ b₁ ↦ g.sum fun D₂ b₂ ↦ b₁ • b₂ • structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep :=
  (rfl)

/-- The multiplication of the Hecke ring: the diagonal case of the convolution product
`HeckeCosetModule.mul`. -/
noncomputable instance instMulHeckeRing {H : Subgroup G} [IsHeckeTriple Δ H H] :
    Mul (𝕋 Δ H R) where
  mul f g := mul R f g

lemma mul_def {H : Subgroup G} [IsHeckeTriple Δ H H] (f g : 𝕋 Δ H R) :
    f * g = mul R f g := (rfl)

/-- The convolution product of two basis elements. -/
lemma mul_single_single [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) (a b : R) :
    mul R (single R D₁ a) (single R D₂ b) =
      a • b • structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep := by
  rw [mul_eq_sum, sum_single_index, sum_single_index]
  · simp
  · rw [sum_single_index] <;> simp

/-- The convolution of two basis elements with unit coefficients gives the structure constants. -/
lemma mul_single_one_single_one [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) :
    mul R (single R D₁ 1) (single R D₂ 1) =
      structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep := by
  rw [mul_single_single, one_smul, one_smul]

/-- The coefficients of a convolution product, expanded along the support of the left factor:
the coefficient of `E` in `f * g` is `∑_D f(D) · ([D] * g)(E)`. -/
lemma mul_apply_eq_sum [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) (E : HeckeCoset Δ H₁ H₃) :
    mul R f g E = ∑ D ∈ f.support, f D * mul R (single R D 1) g E := by
  rw [mul_eq_sum, sum_apply, sum_def]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [mul_eq_sum, sum_single_index, sum_apply, sum_apply, sum_def, sum_def, Finset.mul_sum]
  · simp only [smul_apply, one_mul]
  · simp only [zero_smul]
    exact Finsupp.sum_fun_zero (f := g)

/-- The product of two basis elements of the Hecke ring. -/
lemma single_mul_single {H : Subgroup G} [IsHeckeTriple Δ H H]
    (D₁ D₂ : HeckeCoset Δ H H) (a b : R) :
    single R D₁ a * single R D₂ b = a • b • structureConstants R H H H D₁.rep D₂.rep :=
  mul_single_single R D₁ D₂ a b

variable {R} in
/-- **The support of a convolution product.** If the product of `f` and `g` is nonzero at the double
coset `D`, every element of `D` is a product `x₁ x₂` with `x₁` and `x₂` in double cosets where `f`,
respectively `g`, is nonzero. For the product `f * g` of the Hecke ring, rewrite with
`HeckeCosetModule.mul_def` first. -/
theorem exists_mul_eq_of_mul_apply_ne_zero [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    {f : HeckeCosetModule Δ H₁ H₂ R} {g : HeckeCosetModule Δ H₂ H₃ R} {D : HeckeCoset Δ H₁ H₃}
    (h : mul R f g D ≠ 0) {x : G} (hx : x ∈ D.toSet) :
    ∃ (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃), f D₁ ≠ 0 ∧ g D₂ ≠ 0 ∧
      ∃ x₁ ∈ D₁.toSet, ∃ x₂ ∈ D₂.toSet, x₁ * x₂ = x := by
  rw [mul_eq_sum, sum_apply, sum_def] at h
  obtain ⟨D₁, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [sum_apply, sum_def] at h
  obtain ⟨D₂, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [smul_apply, structureConstants_apply] at h
  have h_mult : multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (D.rep : G) ≠ 0 := fun h0 ↦
    h (by simp [h0])
  refine ⟨D₁, D₂, left_ne_zero_of_mul h, left_ne_zero_of_mul (right_ne_zero_of_mul h), ?_⟩
  obtain ⟨y, hy, k, hk, h_rep⟩ := mem_doubleCoset.1 (multiplicity_ne_zero_iff.1 h_mult)
  rw [HeckeCoset.toSet_eq_doubleCoset_rep] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.1 hx
  refine ⟨a * y, ?_, D₂.rep * (k * b), ?_, by simp only [h_rep, mul_assoc]⟩
  · rw [HeckeCoset.toSet_eq_doubleCoset_rep]
    exact (mul_mem_doubleCoset_iff ha).2 hy
  · rw [HeckeCoset.toSet_eq_doubleCoset_rep]
    exact (mul_mem_doubleCoset_iff_right (mul_mem hk hb)).2 (mem_doubleCoset_self H₂ H₃ _)

/-- If every pair in the coset decomposition of `D₁ · D₂` lands in `D₃`, the convolution of
the two unit basis elements is the single term at `D₃` with its multiplicity cast to `R`. -/
lemma mul_single_single_eq_single_of_mulMap_eq [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) (D₃ : HeckeCoset Δ H₁ H₃)
    (hmulMap : ∀ p, HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep p = D₃) :
    mul R (single R D₁ 1) (single R D₂ 1) =
      single R D₃ (multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (D₃.rep : G) : R) := by
  classical
  rw [mul_single_one_single_one, ← structureConstants_apply R D₁.rep D₂.rep D₃]
  have hs : (structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep).support ⊆ {D₃} :=
    (support_structureConstants_subset R D₁.rep D₂.rep).trans
      (Finset.image_subset_iff.mpr fun p _ ↦ Finset.mem_singleton.mpr (hmulMap p))
  -- The wrapper's single is opaque here. Summing the raw singleton in the wrapper basis
  -- converts it to the corresponding basis element, even if its coefficient is zero.
  refine (sum_single R _).symm.trans ?_
  conv_lhs => rw [Finsupp.support_subset_singleton.mp hs]
  exact Finsupp.sum_single_index (single_zero R D₃)

/-- If the product of `H₁ g₁ H₂` and `H₂ g₂ H₃` is contained in `H₁ g₃ H₃`, the convolution of the
two unit basis elements is the single term at `H₁ g₃ H₃` with its multiplicity cast to `R`. -/
lemma mul_single_single_eq_single_of_mul_subset_doubleCoset [IsHeckeTriple Δ H₁ H₂]
    [IsHeckeTriple Δ H₂ H₃] {g₁ g₂ g₃ : Δ}
    (h : doubleCoset (g₁ : G) H₁ H₂ * doubleCoset (g₂ : G) H₂ H₃ ⊆ doubleCoset (g₃ : G) H₁ H₃) :
    mul R (single R (HeckeCoset.mk H₁ H₂ g₁) 1) (single R (HeckeCoset.mk H₂ H₃ g₂) 1) =
      single R (HeckeCoset.mk H₁ H₃ g₃) (multiplicity H₁ H₂ H₃ ((HeckeCoset.mk H₁ H₂ g₁).rep : G)
        (HeckeCoset.mk H₂ H₃ g₂).rep (HeckeCoset.mk H₁ H₃ g₃).rep : R) := by
  refine mul_single_single_eq_single_of_mulMap_eq R _ _ _
    (HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset ?_)
  simpa only [HeckeCoset.doubleCoset_rep_mk] using h

/-- **The single-basis-element product criterion.** If every pair in the coset decomposition of
`D₁ · D₂` multiplies into the single double coset `D₃`, and `D₃` occurs there with multiplicity
at most one, then the product of the two basis elements is the third basis element.

This criterion applies to three subgroups and uses `mul R`. The coefficient formula is
`mul_single_single_eq_single_of_mulMap_eq`. -/
lemma mul_single_single_of_mulMap_eq [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) (D₃ : HeckeCoset Δ H₁ H₃)
    (hmulMap : ∀ p, HeckeCoset.mulMap H₁ H₂ H₃ D₁.rep D₂.rep p = D₃)
    (hmul : multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (D₃.rep : G) ≤ 1) :
    mul R (single R D₁ 1) (single R D₂ 1) = single R D₃ 1 := by
  classical
  have hne : multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (D₃.rep : G) ≠ 0 := by
    rw [← HeckeCoset.mem_image_mulMap_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(Classical.arbitrary _, Classical.arbitrary _), hmulMap _⟩
  have hone : multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (D₃.rep : G) = 1 := by omega
  rw [mul_single_single_eq_single_of_mulMap_eq R D₁ D₂ D₃ hmulMap, hone, Nat.cast_one]

/-- The convolution product distributes over addition on the right. -/
lemma mul_add [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) (g h : HeckeCosetModule Δ H₂ H₃ R) :
    mul R f (g + h) = mul R f g + mul R f h := by
  classical
  simp only [mul_eq_sum]
  exact (Finsupp.sum_congr fun D₁ _ ↦ Finsupp.sum_add_index (fun _ _ ↦ by simp)
    (fun _ _ b b' ↦ by rw [add_smul, smul_add])).trans Finsupp.sum_add

/-- The convolution product distributes over addition on the left. -/
lemma add_mul [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f g : HeckeCosetModule Δ H₁ H₂ R) (h : HeckeCosetModule Δ H₂ H₃ R) :
    mul R (f + g) h = mul R f h + mul R g h := by
  classical
  simp only [mul_eq_sum]
  exact Finsupp.sum_add_index
    (fun _ _ ↦ by simp only [zero_smul]; exact Finsupp.sum_fun_zero (f := h))
    fun _ _ b b' ↦ (Finsupp.sum_congr fun D₂ _ ↦ by rw [add_smul]).trans Finsupp.sum_add

/-- The convolution product vanishes on the left zero. -/
lemma zero_mul [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₂ H₃ R) : mul R (0 : HeckeCosetModule Δ H₁ H₂ R) f = 0 := by
  simp only [mul_eq_sum]
  exact Finsupp.sum_zero_index

/-- The convolution product vanishes on the right zero. -/
lemma mul_zero [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) : mul R f (0 : HeckeCosetModule Δ H₂ H₃ R) = 0 := by
  simp only [mul_eq_sum]
  exact (congrArg (Finsupp.sum f) (funext₂ fun _ _ ↦ Finsupp.sum_zero_index)).trans
    (Finsupp.sum_fun_zero f)

/-- The Hecke ring is a non-unital non-associative semiring (distributivity and zero laws). -/
noncomputable instance instNonUnitalNonAssocSemiringHeckeRing {H : Subgroup G}
    [IsHeckeTriple Δ H H] :
    NonUnitalNonAssocSemiring (𝕋 Δ H R) :=
  { (inferInstance : AddCommMonoid (𝕋 Δ H R)), (inferInstance : Mul (𝕋 Δ H R)) with
    left_distrib := fun f g h ↦ mul_add R f g h
    right_distrib := fun f g h ↦ add_mul R f g h
    zero_mul := fun f ↦ zero_mul R f
    mul_zero := fun f ↦ mul_zero R f }

end HeckeCosetModule

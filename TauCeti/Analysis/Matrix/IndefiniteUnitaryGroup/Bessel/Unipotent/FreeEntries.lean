/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The free entries of the unipotent Bessel group `U`

Let `U = TauCeti.besselU ϱ T` be the group of isometries of the split form of `T` (basis `e_a`,
`x_i`, `z`, `e*_a`, of levels `a`, `ϱ`, `ϱ`, `2ϱ - a`) that are block upper unitriangular for the
levels. The **free entries** of a complex matrix `M` (`Matrix.besselUFreeEntries`) are

* the complex entries `M (e_a, i)` at the positions `(a, i)` with `a < level i < 2ϱ - a`
  (`TauCeti.IsBesselUFreePos`): the columns `e_b` and `e*_b` with `a < b`, and the columns `x_i`
  and `z`;
* the real numbers `Im M (e_a, e*_a)`.

They take values in `TauCeti.BesselUFreeCoords ϱ κ`, a product of copies of `ℂ` and `ℝ` with its
Lebesgue measure, and they are `ℝ`-linear in `M`. They contain the free entries of the subgroup
`U⁰` of `U` fixing the frame (`Matrix.besselFreeEntries`), together with the entries of the block
of `M` on the frame `(e₀, …, e_{ϱ-1}, z)` above its diagonal.

Right multiplication by a block unitriangular matrix `G` acts on the free entries of block
unitriangular matrices by the affine map `c ↦ L_G c + c(G)` (`TauCeti.besselUFreeEntries_mul`),
whose linear part `L_G = Matrix.besselUFreeCoordsMulRight G` preserves Lebesgue measure
(`TauCeti.measurePreserving_besselUFreeCoordsMulRight`): on the complex entries `L_G` is a matrix
that is unitriangular for the levels of the columns, hence of determinant one, and on the real
entries it adds a function of the complex ones. It follows that the free entries are injective on
`U`, for the split form of `diag(1_κ, -N)` with `N ≠ 0` (`TauCeti.injective_besselUFreeEntries`):
if `u` and `v` have the same free entries, then `u v⁻¹` has those of `1`, so it fixes the frame
and has the free entries of `1` as an element of `U⁰`, on which the free entries are injective.

For `N` real and nonzero the free entries are also onto (`TauCeti.surjective_besselUFreeEntries`).
Given coordinates `c`, there is `g ∈ U` whose block on the frame has the entries of `c` above its
diagonal (`TauCeti.exists_mem_besselU_submatrix_besselFrame_eq`), so `c - c(g)` vanishes at the
positions whose column is a frame vector. These coordinates are the free entries of the elements
of `U⁰` (`TauCeti.exists_mem_besselU0_besselUFreeEntries_eq`, by the Eichler matrices), and `L_g`
maps them injectively, hence onto, themselves. So `c - c(g) = L_g c(w)` with `w ∈ U⁰`, and
`c = c(w g)`.

## Main definitions

* `TauCeti.IsBesselUFreePos`: the positions of the complex free entries.
* `TauCeti.BesselUFreeCoords ϱ κ`: the space of free coordinates of `U`.
* `Matrix.besselUFreeEntries`: the free entries of a matrix, as an `ℝ`-linear map.
* `Matrix.besselUFreeCoordsMulRight G`: the `ℝ`-linear map on all the free coordinates by which
  right multiplication by `G` acts on the free entries.
* `Matrix.besselUFreeMulRightMatrix G`: the complex matrix by which that linear map acts on the
  complex coordinates.
* `TauCeti.besselUFreeCoordsOffFrame`: the free coordinates vanishing at the positions whose column
  is a frame vector.

## Main results

* `TauCeti.besselUFreeEntries_mul`: right multiplication by `G` acts on the free entries of block
  unitriangular matrices by `c ↦ Matrix.besselUFreeCoordsMulRight G c + c(G)`.
* `TauCeti.measurePreserving_besselUFreeCoordsMulRight`: that linear map preserves Lebesgue
  measure.
* `TauCeti.eq_one_of_besselUFreeEntries_eq_zero`, `TauCeti.injective_besselUFreeEntries`: the free
  entries are injective on `U`.
* `TauCeti.exists_mem_besselU0_besselUFreeEntries_eq`: the free coordinates vanishing at the frame
  positions (`TauCeti.besselUFreeCoordsOffFrame`) are free entries of elements of `U⁰`.
* `TauCeti.surjective_besselUFreeEntries`: the free entries are onto on `U`, for `N` real and
  nonzero.

## References

* The free entries and the statements follow the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean) at revision `bc0e48a9c6`: file
  `src/Lib/DiscreteSeries/Bessel/Basic.lean`, declarations `New.RealPlace.freeEntries` and
  `New.RealPlace.IsFreeEntry`, and file `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`,
  declarations `New.RealPlace.exists_measurePreserving_freeEntries` and
  `New.RealPlace.injective_freeEntries_besselU`, whose proofs are followed here, and
  `New.RealPlace.measurePreserving_freeEntries_besselHaar`, whose lift of the frame block
  (`New.RealPlace.liftUnitriangular`) is the one used for the surjectivity. There the
  coordinates are stated for the real group `G₁` (`N = 1`) and for a subgroup cut out by
  prescribed entries, with the action of a right translation an unnamed measure preserving map;
  here the action is stated for block unitriangular complex matrices, as an explicit affine map,
  and the positions of the complex entries are described by the levels.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*}

/-- The positions `(a, i)`, for the entry in row `e_a` and column `i`, of the complex free
entries of the unipotent Bessel group: those with `a < level i < 2ϱ - a`. These are the columns
`e_b` and `e*_b` with `a < b`, and the columns `x_i` and `z`. -/
def IsBesselUFreePos (x : Fin ϱ × BesselIndex ϱ κ) : Prop :=
  (x.1 : ℕ) < splitLevel x.2 ∧ splitLevel x.2 < 2 * ϱ - x.1

@[simp] theorem isBesselUFreePos_iff {x : Fin ϱ × BesselIndex ϱ κ} :
    IsBesselUFreePos x ↔ (x.1 : ℕ) < splitLevel x.2 ∧ splitLevel x.2 < 2 * ϱ - x.1 :=
  Iff.rfl

/-- The column of a free position `(a, j)` is not `e_a`, as its level is above `a`. -/
theorem inl_ne_of_isBesselUFreePos {a : Fin ϱ} {j : BesselIndex ϱ κ}
    (hx : IsBesselUFreePos (a, j)) : (.inl a : BesselIndex ϱ κ) ≠ j := fun h ↦ by
  have := hx.1
  rw [← h, splitLevel_inl] at this
  exact this.false

instance : DecidablePred (IsBesselUFreePos (ϱ := ϱ) (κ := κ)) :=
  fun x ↦ inferInstanceAs
    (Decidable ((x.1 : ℕ) < splitLevel x.2 ∧ splitLevel x.2 < 2 * ϱ - x.1))

/-- The space of the free coordinates of the unipotent Bessel group: a complex number for each
position `(a, i)` with `a < level i < 2ϱ - a`, and a real number for each `a < ϱ`. -/
abbrev BesselUFreeCoords (ϱ : ℕ) (κ : Type*) : Type _ :=
  ({x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} → ℂ) × (Fin ϱ → ℝ)

/-- Lebesgue measure on the free coordinates of `U` is an additive Haar measure. -/
instance [Fintype κ] : (volume : Measure (BesselUFreeCoords ϱ κ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The frame vectors `e_b`, `z` have level at most `ϱ`. -/
theorem splitLevel_le_of_mem_range_besselFrame {j : BesselIndex ϱ κ}
    (hj : j ∈ Set.range besselFrame) : splitLevel j ≤ ϱ := by
  obtain ⟨b, rfl⟩ := hj
  rw [splitLevel_besselFrame]
  exact Nat.lt_succ_iff.1 b.isLt

/-- The basis vectors off the frame, the `x_i` and the `e*_a`, have level at least `ϱ`. -/
theorem le_splitLevel_of_notMem_range_besselFrame {j : BesselIndex ϱ κ}
    (hj : j ∉ Set.range besselFrame) : ϱ ≤ splitLevel j := by
  rcases j with b | (i | ⟨⟩) | b
  · exact absurd ⟨b.castSucc, besselFrame_castSucc b⟩ hj
  · exact (splitLevel_middle _).ge
  · exact absurd ⟨Fin.last ϱ, besselFrame_last⟩ hj
  · exact (lt_splitLevel_eStar b).le

variable (ϱ κ) in
/-- The free coordinates of `U` that vanish at the free positions `(a, j)` whose column `j` is a
frame vector `e_b` or `z`. They are the free entries of the elements of the subgroup `U⁰` fixing
the frame (`TauCeti.exists_mem_besselU0_besselUFreeEntries_eq`). -/
def besselUFreeCoordsOffFrame : Submodule ℝ (BesselUFreeCoords ϱ κ) where
  carrier := {q | ∀ x : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x},
    x.val.2 ∈ Set.range besselFrame → q.1 x = 0}
  add_mem' hq hq' x hx := by simp [hq x hx, hq' x hx]
  zero_mem' _ _ := rfl
  smul_mem' c q hq x hx := by simp [hq x hx]

/-- Membership in `TauCeti.besselUFreeCoordsOffFrame`. -/
theorem mem_besselUFreeCoordsOffFrame {q : BesselUFreeCoords ϱ κ} :
    q ∈ besselUFreeCoordsOffFrame ϱ κ ↔ ∀ x : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x},
      x.val.2 ∈ Set.range besselFrame → q.1 x = 0 :=
  Iff.rfl

end TauCeti

namespace Matrix

open TauCeti

variable {ϱ : ℕ} {κ : Type*}

/-- The **free entries** of a matrix `M` for the unipotent Bessel group, as an `ℝ`-linear map: the
entries `M (e_a, i)` with `a < level i < 2ϱ - a`, and the imaginary parts of the entries
`M (e_a, e*_a)`. -/
def besselUFreeEntries :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ →ₗ[ℝ] BesselUFreeCoords ϱ κ where
  toFun M := (fun x ↦ M (.inl x.val.1) x.val.2, fun a ↦ (M (.inl a) (.inr (.inr a))).im)
  map_add' M M' := by ext <;> simp
  map_smul' c M := by ext <;> simp

/-- The complex free entries of `M` are its entries at the free positions. -/
@[simp] theorem besselUFreeEntries_fst_apply (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (x : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x}) :
    (besselUFreeEntries M).1 x = M (.inl x.val.1) x.val.2 :=
  (rfl)

/-- The real free entries of `M` are the imaginary parts of its entries `M (e_a, e*_a)`. -/
@[simp] theorem besselUFreeEntries_snd_apply (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (a : Fin ϱ) : (besselUFreeEntries M).2 a = (M (.inl a) (.inr (.inr a))).im :=
  (rfl)

/-- The free entries of the identity matrix vanish. -/
@[simp] theorem besselUFreeEntries_one [DecidableEq κ] :
    besselUFreeEntries (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = 0 := by
  refine Prod.ext (funext fun x ↦ ?_) (funext fun a ↦ ?_)
  · simp [one_apply_ne (inl_ne_of_isBesselUFreePos x.property)]
  · simp

/-- The free entries depend continuously on the matrix. -/
@[fun_prop]
theorem continuous_besselUFreeEntries :
    Continuous (besselUFreeEntries : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ → _) := by
  simp only [besselUFreeEntries, LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

section MulRight

variable [DecidableEq κ]

/-- The complex part of the linear map by which right multiplication by `G` acts on the free
entries (`TauCeti.besselUFreeEntries_mul`): the matrix with entry `δ_{xy} + (G - 1)(y₂, x₂)` at
free positions `x = (a, x₂)` and `y = (a, y₂)` in the same row, and `δ_{xy}` at free positions in
different rows. -/
def besselUFreeMulRightMatrix (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    Matrix {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x}
      {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} ℂ :=
  1 + of fun x y ↦ if y.val.1 = x.val.1 then (G - 1) y.val.2 x.val.2 else 0

/-- The entry of `Matrix.besselUFreeMulRightMatrix G` at free positions `x` and `y`. -/
@[simp] theorem besselUFreeMulRightMatrix_apply (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (x y : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x}) :
    besselUFreeMulRightMatrix G x y =
      (if x = y then 1 else 0) + if y.val.1 = x.val.1 then (G - 1) y.val.2 x.val.2 else 0 :=
  (rfl)

variable [Fintype κ]

/-- The linear map by which right multiplication by `G` acts on the free entries
(`TauCeti.besselUFreeEntries_mul`): `Matrix.besselUFreeMulRightMatrix G` on the complex entries,
and on the real entry at `a` the addition of the imaginary part of `Σ_y (G - 1)(y₂, e*_a) q_y`,
the sum over the free positions `y = (a, y₂)` in row `a`. -/
def besselUFreeCoordsMulRight (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    BesselUFreeCoords ϱ κ →ₗ[ℝ] BesselUFreeCoords ϱ κ where
  toFun q := (besselUFreeMulRightMatrix G *ᵥ q.1, q.2 + fun a ↦
    ((fun y ↦ if y.val.1 = a then (G - 1) y.val.2 (.inr (.inr a)) else 0) ⬝ᵥ q.1).im)
  map_add' q q' := by
    refine Prod.ext (mulVec_add _ _ _) (funext fun a ↦ ?_)
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, dotProduct_add, Complex.add_im]
    ring
  map_smul' c q := by
    refine Prod.ext (mulVec_smul _ _ _) (funext fun a ↦ ?_)
    simp [dotProduct_smul]

/-- The complex part of `Matrix.besselUFreeCoordsMulRight G q` is
`Matrix.besselUFreeMulRightMatrix G *ᵥ q.1`. -/
@[simp] theorem besselUFreeCoordsMulRight_fst (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (q : BesselUFreeCoords ϱ κ) :
    (besselUFreeCoordsMulRight G q).1 = besselUFreeMulRightMatrix G *ᵥ q.1 :=
  (rfl)

/-- The real part of `Matrix.besselUFreeCoordsMulRight G q` at `a` adds to `q.2 a` the imaginary
part of `Σ_y (G - 1)(y₂, e*_a) q_y`, over the free positions `y = (a, y₂)` in row `a`. -/
@[simp] theorem besselUFreeCoordsMulRight_snd (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (q : BesselUFreeCoords ϱ κ) (a : Fin ϱ) :
    (besselUFreeCoordsMulRight G q).2 a = q.2 a +
      ((fun y ↦ if y.val.1 = a then (G - 1) y.val.2 (.inr (.inr a)) else 0) ⬝ᵥ q.1).im :=
  (rfl)

end MulRight

end Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The matrix `Matrix.besselUFreeMulRightMatrix G` has determinant one** when `G` is block
unitriangular for the levels. -/
theorem det_besselUFreeMulRightMatrix {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
    (hG : G.BlockUnitriangular splitLevel) : (besselUFreeMulRightMatrix G).det = 1 :=
  BlockUnitriangular.det_eq_one (b := fun x ↦ -(splitLevel x.val.2 : ℤ)) <|
    blockUnitriangular_iff_forall_le.2 fun x y hxy ↦ by
      simp [besselUFreeMulRightMatrix,
        blockUnitriangular_iff_forall_le.1 hG y.val.2 x.val.2 (by simpa using hxy)]

/-- **The linear map `Matrix.besselUFreeCoordsMulRight G` preserves Lebesgue measure** when `G` is
block unitriangular for the levels. -/
theorem measurePreserving_besselUFreeCoordsMulRight
    {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ} (hG : G.BlockUnitriangular splitLevel) :
    MeasurePreserving (besselUFreeCoordsMulRight G) :=
  MeasurePreserving.skew_product (μa := volume) (μc := volume)
    (f := (besselUFreeMulRightMatrix G *ᵥ ·))
    ⟨by fun_prop, by simp [map_mulVec_addHaar_eq_smul, det_besselUFreeMulRightMatrix hG]⟩
    (g := fun v w ↦ w + fun a ↦
      ((fun y ↦ if y.val.1 = a then (G - 1) y.val.2 (.inr (.inr a)) else 0) ⬝ᵥ v).im)
    (by fun_prop) (.of_forall fun v ↦ map_add_right_eq_self _ _)

open Finset in
/-- For block unitriangular `M` and `G`, the entry of `(M - 1) (G - 1)` in row `e_a` and a column
`j` of level at most `2ϱ - a` only involves the free entries of `M` in row `a`: it is
`Σ_y (G - 1)(y₂, j) M(e_a, y₂)`, the sum over the free positions `y = (a, y₂)`. -/
private theorem sub_one_mul_sub_one_apply_inl {M G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
    (hM : M.BlockUnitriangular splitLevel) (hG : G.BlockUnitriangular splitLevel) (a : Fin ϱ)
    {j : BesselIndex ϱ κ} (hj : splitLevel j ≤ 2 * ϱ - a) :
    ((M - 1) * (G - 1)) (.inl a) j =
      (fun y ↦ if y.val.1 = a then (G - 1) y.val.2 j else 0) ⬝ᵥ (besselUFreeEntries M).1 := by
  have h_sub {X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
      (hX : X.BlockUnitriangular splitLevel) {i k : BesselIndex ϱ κ}
      (h : splitLevel k ≤ splitLevel i) : (X - 1) i k = 0 := by
    rw [Matrix.sub_apply, blockUnitriangular_iff_forall_le.1 hX i k h, sub_self]
  have h_fst {x : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x}}
      (hx : (if x.val.1 = a then (G - 1) x.val.2 j else 0) * (besselUFreeEntries M).1 x ≠ 0) :
      x.val.1 = a :=
    of_not_not fun h ↦ hx (by simp [h])
  simp only [dotProduct, Matrix.mul_apply]
  symm
  refine sum_bij_ne_zero (fun x _ _ ↦ x.val.2) (by simp) (fun x _ hx y _ hy hxy ↦ ?_)
    (fun i _ hi ↦ ?_) ?_
  · exact Subtype.ext (Prod.ext ((h_fst hx).trans (h_fst hy).symm) hxy)
  · -- a nonzero summand `i` lies at a free position `(a, i)`
    obtain ⟨hMi, hGi⟩ := mul_ne_zero_iff.1 hi
    have hx : IsBesselUFreePos (a, i) :=
      ⟨lt_of_not_ge fun h ↦ hMi (h_sub hM (by simpa using h)),
        (lt_of_not_ge fun h ↦ hGi (h_sub hG h)).trans_le hj⟩
    have hMi' : M (.inl a) i ≠ 0 := by
      rwa [Matrix.sub_apply, one_apply_ne (inl_ne_of_isBesselUFreePos hx), sub_zero] at hMi
    refine ⟨⟨(a, i), hx⟩, mem_univ _, ?_, rfl⟩
    simp only [besselUFreeEntries_fst_apply, ↓reduceIte]
    exact mul_ne_zero hGi hMi'
  · rintro ⟨⟨a', i⟩, hx⟩ _ hx0
    obtain rfl : a' = a := h_fst hx0
    simp only [besselUFreeEntries_fst_apply, ↓reduceIte]
    rw [Matrix.sub_apply M, one_apply_ne (inl_ne_of_isBesselUFreePos hx), sub_zero, mul_comm]

/-- **Right multiplication acts on the free entries by an affine map preserving Lebesgue
measure**: for complex matrices `M` and `G` that are block unitriangular for the levels,
`c(M G) = L (c(M)) + c(G)`, where `c` is `Matrix.besselUFreeEntries` and `L` is the linear map
`Matrix.besselUFreeCoordsMulRight G`, which preserves Lebesgue measure
(`TauCeti.measurePreserving_besselUFreeCoordsMulRight`). -/
theorem besselUFreeEntries_mul {M G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
    (hM : M.BlockUnitriangular splitLevel) (hG : G.BlockUnitriangular splitLevel) :
    besselUFreeEntries (M * G) =
      besselUFreeCoordsMulRight G (besselUFreeEntries M) + besselUFreeEntries G := by
  have key : besselUFreeCoordsMulRight G (besselUFreeEntries M) =
      besselUFreeEntries M + besselUFreeEntries ((M - 1) * (G - 1)) := by
    refine Prod.ext (funext fun x ↦ ?_) (funext fun a ↦ ?_)
    · -- a complex coordinate, at a free position: a row of `1 + (G - 1)ᵀ` read in row `x₁`
      rw [besselUFreeCoordsMulRight_fst, besselUFreeMulRightMatrix, add_mulVec, one_mulVec,
        Prod.fst_add, Pi.add_apply, Pi.add_apply, besselUFreeEntries_fst_apply (_ * _),
        sub_one_mul_sub_one_apply_inl hM hG _ x.property.2.le]
      simp [mulVec]
    · -- a real coordinate, at the position `(e_a, e*_a)`
      rw [besselUFreeCoordsMulRight_snd, Prod.snd_add, Pi.add_apply,
        besselUFreeEntries_snd_apply ((M - 1) * (G - 1)),
        sub_one_mul_sub_one_apply_inl hM hG _ (splitLevel_eStar a).le]
  have h_prod : M * G = (M - 1) * (G - 1) + M + G - 1 := by noncomm_ring
  rw [h_prod, map_sub, map_add, map_add, besselUFreeEntries_one, sub_zero, key]
  abel

/-- **An element of the unipotent Bessel group `U` whose free entries vanish is `1`**, for the
split form of `diag(1_κ, -N)` with `N ≠ 0`. -/
theorem eq_one_of_besselUFreeEntries_eq_zero {N : ℂ} (hN : N ≠ 0)
    {w : besselU ϱ (middleGram (κ := κ) N)}
    (hw : besselUFreeEntries (((w : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
      GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = 0) :
    w = 1 := by
  have hentry {a : Fin ϱ} {j : BesselIndex ϱ κ} (hj : IsBesselUFreePos (a, j)) :
      (((w : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (.inl a) j = 0 :=
    congrFun (congrArg Prod.fst hw) ⟨(a, j), hj⟩
  -- the frame columns above the levels are free entries, so `w` fixes the frame
  have hw_frame : (w : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) ∈
      frameFixingSubgroup ϱ (middleGram (κ := κ) N) := by
    refine (mem_frameFixingSubgroup ϱ _).2 ?_
    rintro i j ⟨b, rfl⟩
    rcases le_or_gt (splitLevel (besselFrame (κ := κ) b)) (splitLevel i) with h | h
    · exact (mem_besselU_iff_forall_le ϱ _).1 w.property i _ h
    · rw [splitLevel_besselFrame] at h
      obtain ⟨a, rfl⟩ := exists_eq_inl_of_splitLevel_lt h (Nat.lt_succ_iff.1 b.isLt)
      rw [splitLevel_inl] at h
      have hne : (.inl a : BesselIndex ϱ κ) ≠ besselFrame b := fun he ↦ by
        have := congrArg splitLevel he
        rw [splitLevel_inl, splitLevel_besselFrame] at this
        omega
      rw [one_apply_ne hne, hentry ⟨by rwa [splitLevel_besselFrame], by
        rw [splitLevel_besselFrame]; omega⟩]
  -- as an element of `U⁰`, `w` has the free entries of `1`
  have hw1 : (⟨w, (mem_besselU0 ϱ _).2 ⟨w.property, hw_frame⟩⟩ :
      besselU0 ϱ (middleGram (κ := κ) N)) = 1 := by
    refine injective_besselFreeEntries hN ?_
    refine Prod.ext (funext₂ fun a i ↦ ?_) (Prod.ext (funext fun p ↦ ?_) (funext fun a ↦ ?_))
    · simpa [besselFreeEntries_def] using
        hentry (j := .inr (.inl (.inl i))) ⟨by simp, by simp; omega⟩
    · simpa [besselFreeEntries_def, one_apply] using
        hentry (j := .inr (.inr p.val.2)) ⟨by simp; omega, by simp; omega⟩
    · simpa [besselFreeEntries_def] using congrFun (congrArg Prod.snd hw) a
  exact Subtype.ext (congrArg Subtype.val hw1 :)

/-- **The free entries are injective on the unipotent Bessel group `U`**, for the split form of
`diag(1_κ, -N)` with `N ≠ 0`. -/
theorem injective_besselUFreeEntries {N : ℂ} (hN : N ≠ 0) :
    Function.Injective fun u : besselU ϱ (middleGram (κ := κ) N) ↦
      besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  intro u v (huv : besselUFreeEntries _ = besselUFreeEntries _)
  -- right multiplication by `v⁻¹` sends `u` and `v` to `u v⁻¹` and `1`
  have hv' := (mem_besselU ϱ _).1 (v⁻¹).property
  have hmat (x : besselU ϱ (middleGram (κ := κ) N)) :
      ((((x * v⁻¹ : besselU ϱ (middleGram (κ := κ) N)) :
          unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      (((x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((((v⁻¹ : besselU ϱ (middleGram (κ := κ) N)) :
          unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
    simp only [Subgroup.coe_mul, Units.val_mul]
  have h1 := hmat v
  rw [mul_inv_cancel, OneMemClass.coe_one, OneMemClass.coe_one, Units.val_one] at h1
  refine mul_inv_eq_one.1 (eq_one_of_besselUFreeEntries_eq_zero hN ?_)
  rw [hmat, besselUFreeEntries_mul ((mem_besselU ϱ _).1 u.property) hv', huv,
    ← besselUFreeEntries_mul ((mem_besselU ϱ _).1 v.property) hv', ← h1, besselUFreeEntries_one]

/-! ### Surjectivity -/

/-- **The linear map `Matrix.besselUFreeCoordsMulRight G` is injective** when `G` is block
unitriangular for the levels. -/
theorem injective_besselUFreeCoordsMulRight {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
    (hG : G.BlockUnitriangular splitLevel) : Function.Injective (besselUFreeCoordsMulRight G) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  have h1 : q.1 = 0 := eq_zero_of_mulVec_eq_zero
    (by rw [det_besselUFreeMulRightMatrix hG]; exact one_ne_zero)
    (by simpa using congrArg Prod.fst hq)
  exact Prod.ext h1 (funext fun a ↦ by simpa [h1] using congrFun (congrArg Prod.snd hq) a)

/-- **The linear map `Matrix.besselUFreeCoordsMulRight G` keeps the coordinates vanishing at the
frame positions** when `G` is block unitriangular for the levels: at a frame position the matrix
`Matrix.besselUFreeMulRightMatrix G` only involves frame positions, as the frame vectors have
level at most `ϱ` and the other columns level at least `ϱ`. -/
theorem besselUFreeCoordsMulRight_mem_besselUFreeCoordsOffFrame
    {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ} (hG : G.BlockUnitriangular splitLevel)
    {q : BesselUFreeCoords ϱ κ} (hq : q ∈ besselUFreeCoordsOffFrame ϱ κ) :
    besselUFreeCoordsMulRight G q ∈ besselUFreeCoordsOffFrame ϱ κ := by
  intro x hx
  rw [besselUFreeCoordsMulRight_fst]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y.val.2 ∈ Set.range besselFrame
  · rw [hq y hy, mul_zero]
  have hxy : x ≠ y := fun h ↦ hy (by rwa [← h])
  have hG0 : (G - 1) y.val.2 x.val.2 = 0 := by
    rw [Matrix.sub_apply, blockUnitriangular_iff_forall_le.1 hG _ _
      ((splitLevel_le_of_mem_range_besselFrame hx).trans
        (le_splitLevel_of_notMem_range_besselFrame hy)), sub_self]
  simp [hxy, hG0]

/-- **Every free coordinate vanishing at the frame positions is the free entries of an element of
`U⁰`**, the subgroup of `U` fixing the frame, for the split form of `diag(1_κ, -N)`: an Eichler
matrix. -/
theorem exists_mem_besselU0_besselUFreeEntries_eq (N : ℂ) {v : BesselUFreeCoords ϱ κ}
    (hv : v ∈ besselUFreeCoordsOffFrame ϱ κ) :
    ∃ w ∈ besselU0 ϱ (middleGram (κ := κ) N),
      besselUFreeEntries ((w : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = v := by
  -- the free coordinates of `U⁰` read off `v`
  let c : BesselFreeCoords ϱ κ :=
    (fun a i ↦ v.1 ⟨(a, .inr (.inl (.inl i))), by simp; omega⟩,
      fun p ↦ v.1 ⟨(p.val.1, .inr (.inr p.val.2)), by simp; omega⟩, v.2)
  set w := besselEichlerU0 N (besselMuOfFreeCoords_add_conjTranspose c)
  have hw : besselFreeEntries ((w : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = c := by
    rw [coe_besselEichlerU0,
      besselFreeEntries_besselEichler_besselOmegaOfFreeCoords_besselMuOfFreeCoords]
  have hframe := ((mem_besselU0 ϱ _).1 w.property).2
  refine ⟨w, w.property, Prod.ext (funext fun ⟨⟨a, j⟩, hx⟩ ↦ ?_) (funext fun a ↦ ?_)⟩
  · by_cases hj : j ∈ Set.range besselFrame
    · -- at a frame column, `w` has the entries of `1`
      rw [hv _ hj, besselUFreeEntries_fst_apply,
        (mem_frameFixingSubgroup ϱ _).1 hframe _ _ hj, one_apply_ne (inl_ne_of_isBesselUFreePos hx)]
    rcases j with b | (i | ⟨⟩) | b
    · exact absurd ⟨b.castSucc, besselFrame_castSucc b⟩ hj
    · simpa [besselFreeEntries_def, c] using congrFun (congrFun (congrArg Prod.fst hw) a) i
    · exact absurd ⟨Fin.last ϱ, besselFrame_last⟩ hj
    · have hab : a < b := by
        have := hx.2
        simp only [splitLevel_eStar] at this
        omega
      simpa [besselFreeEntries_def, c] using congrFun (congrArg (fun c ↦ c.2.1) hw) ⟨(a, b), hab⟩
  · simpa [besselFreeEntries_def, c] using congrFun (congrArg (fun c ↦ c.2.2) hw) a

/-- **The free entries are onto the free coordinates on the unipotent Bessel group `U`**, for the
split form of `diag(1_κ, -N)` with `N` real and nonzero. -/
theorem surjective_besselUFreeEntries {N : ℂ} (hN : N ≠ 0) (hNs : star N = N) :
    Function.Surjective fun u : besselU ϱ (middleGram (κ := κ) N) ↦
      besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  intro c
  -- an element `g` of `U` whose block on the frame has the entries of `c` above its diagonal
  let M : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ := of fun i j ↦
    if h : i < j then c.1 ⟨(⟨i, by omega⟩, besselFrame j), by simp; omega⟩
    else (1 : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) i j
  have hM : M.BlockUnitriangular id :=
    blockUnitriangular_iff_forall_le.2 fun i j hij ↦ by
      simp only [M, of_apply]
      exact dite_eq_right (not_lt.2 hij)
  obtain ⟨g, hg, hgM⟩ := exists_mem_besselU_submatrix_besselFrame_eq (κ := κ) (τ := (1 / 2 : ℂ))
    (by norm_num [Complex.ext_iff]) hN.isUnit hNs hM
  have hG := (mem_besselU ϱ _).1 hg
  -- `c - c(g)` vanishes at the frame positions, so it is `L_g v` with `v = c(w)`, `w ∈ U⁰`
  have hd : c - besselUFreeEntries ((g : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈ besselUFreeCoordsOffFrame ϱ κ := by
    rintro ⟨⟨a, j⟩, hx⟩ ⟨b, rfl⟩
    have hab : a.castSucc < b := by
      have := hx.1
      rw [splitLevel_besselFrame] at this
      exact this
    have hgab := congrFun₂ hgM a.castSucc b
    simp only [submatrix_apply, besselFrame_castSucc, M, of_apply, hab, ↓reduceDIte] at hgab
    simp [hgab]
  let L := (besselUFreeCoordsMulRight ((g : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).restrict
    fun _ hq ↦ besselUFreeCoordsMulRight_mem_besselUFreeCoordsOffFrame hG hq
  have hL : Function.Injective L := fun v v' h ↦ Subtype.ext <|
    injective_besselUFreeCoordsMulRight hG <| by
      simpa only [L, LinearMap.coe_restrict_apply] using congrArg Subtype.val h
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hL ⟨_, hd⟩
  obtain ⟨w, hw, hwv⟩ := exists_mem_besselU0_besselUFreeEntries_eq N v.property
  refine ⟨⟨w, ((mem_besselU0 ϱ _).1 hw).1⟩ * ⟨g, hg⟩, ?_⟩
  have hmat : (((((⟨w, ((mem_besselU0 ϱ _).1 hw).1⟩ * ⟨g, hg⟩ :
      besselU ϱ (middleGram (κ := κ) N)) : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
        GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      ((w : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
    simp only [Subgroup.coe_mul, Units.val_mul]
  have hLv := congrArg Subtype.val hv
  rw [LinearMap.coe_restrict_apply] at hLv
  -- beta reduce the free entries of `w g`
  dsimp only
  rw [hmat, besselUFreeEntries_mul ((mem_besselU ϱ _).1 ((mem_besselU0 ϱ _).1 hw).1) hG, hwv,
    hLv, sub_add_cancel]

end TauCeti

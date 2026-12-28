/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.SiegelTransvection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi

/-!
# Adelic Eichler transformations in the graded coordinates

For a framed hermitian space `V` over a CM field `E` with a grading `Y` of its Gram matrix, the
graded coordinates `G(s) → U(gradedGram)(E_∞) × U(gradedGram)(𝔸_f)` are jointly surjective, so
the matrix-level Eichler (Siegel) transformations at the infinite and at the finite places lift to
a single element of `G(s)`.

The row of `g ∈ G(s)` along a map `v` from a type `q` to the string indices collects the entries
of the graded coordinates of `g` in the rows `v j` and the columns of `X`. When the indices `v j`
have grade `1`, the row is additive on the unipotent subgroup `U`. The string grades are pairwise
distinct, so there is at most one string index of grade `1`, and an embedding `v` into the indices
of grade `1` has `q` empty or a singleton: rows have at most one string row. Every such row `b` is
the row of an explicit Eichler transformation in `U`, the row transvection, which depends
continuously on `b`.

## Main definitions

* `TauCeti.FramedHermitianSpace.besselRow`: the row of `g ∈ G(s)` along `v`.
* `TauCeti.FramedHermitianSpace.besselRowTransvection`: the row transvection with row `b`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_gradedCoords_eq_siegelTransvection`: given vectors `x, y`
  of suitable grades at the infinite and at the finite places, some `g ∈ G(s)` has graded
  coordinates in `gradedUnipotent` equal to the Eichler maps `S(x, -y, -h(y, y) / 2)` at both.
* `TauCeti.FramedHermitianSpace.besselRow_mul`, `TauCeti.FramedHermitianSpace.besselRow_one`: the
  row is additive on `U`, and vanishes at `1`.
* `TauCeti.FramedHermitianSpace.besselRowTransvection_mem_besselUnipotent`,
  `TauCeti.FramedHermitianSpace.besselRow_besselRowTransvection`,
  `TauCeti.FramedHermitianSpace.continuous_besselRowTransvection`: the row transvection with row
  `b` lies in `U`, has row `b`, and depends continuously on `b`.

## Attribution

This follows `exists_ratCoordMatrix_eq_eichlerMap` in `src/Lib/Weil/Periods/BesselIntegral.lean`
of grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC),
where the adele ring is a single ring; here the lift is split over the infinite and finite places.
The row and the row transvections follow `New.Grading.besselRow`,
`New.Grading.besselRow_mul_of_mem_unipotent`,
`New.Grading.besselRow_eq_of_ratCoordMatrix_eq_eichlerMap` and
`New.Grading.exists_continuous_unipotent_besselRow_mul` in the same file of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0, descended from
grh-lean); there the row carries a factor `genericConst` and the Eichler elements are chosen,
here the row has no factor and the row transvections are explicit.
-/

public section
noncomputable section

open Matrix NumberField TauCeti
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {X : Type*} [Fintype X] [DecidableEq X] {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

variable {x₁ y₁ : X ⊕ Fin m → InfiniteAdeleRing E} {x₂ y₂ : X ⊕ Fin m → 𝔸ᶠ[E]} {d : ℤ}

omit [Fintype X] in
include V Y in
/-- The graded Gram matrix, mapped to a star `E`-algebra `S`, is hermitian. -/
private theorem isHermitian_gradedGram_algebraMap {S : Type*} [CommRing S] [StarRing S]
    [Algebra E S] [StarModule E S] : (gradedGram X m (algebraMap E S N)).IsHermitian :=
  (Y.map (algebraMap E S)).isHermitian_gradedGram
    (V.isHermitian_gram.map (algebraMap E S) fun z ↦ algebraMap_star_comm z)

/-- **Adelic Eichler transformations.** Let `0 ≤ d`, and let `x` vanish in grades `≤ d` and `y`
in grades `< -d`, at the infinite and at the finite places. Some `g ∈ G(s)` has graded coordinates
in `gradedUnipotent`, whose matrices are the Eichler maps `S(x, -y, -h(y, y) / 2)`, with
`h(y, y) = yᴴ J y` for the graded Gram matrix `J`, at the infinite and at the finite places. -/
theorem exists_gradedCoords_eq_siegelTransvection (hd : 0 ≤ d)
    (hx₁ : ∀ p, gradedGrade X m p ≤ d → x₁ p = 0) (hy₁ : ∀ q, gradedGrade X m q < -d → y₁ q = 0)
    (hx₂ : ∀ p, gradedGrade X m p ≤ d → x₂ p = 0) (hy₂ : ∀ q, gradedGrade X m q < -d → y₂ q = 0) :
    ∃ g : adelicUnitaryGroup E s,
      V.infiniteGradedCoords Y g ∈ gradedUnipotent X m (algebraMap E (InfiniteAdeleRing E) N) ∧
      V.finiteGradedCoords Y g ∈ gradedUnipotent X m (algebraMap E 𝔸ᶠ[E] N) ∧
      ((V.infiniteGradedCoords Y g : GL (X ⊕ Fin m) (InfiniteAdeleRing E)) :
          Matrix (X ⊕ Fin m) (X ⊕ Fin m) (InfiniteAdeleRing E)) =
        (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)).siegelTransvection
          (starRingEnd _) 1 x₁ (-y₁) (-(⅟2 * (star y₁ ⬝ᵥ
            gradedGram X m (algebraMap E (InfiniteAdeleRing E) N) *ᵥ y₁))) ∧
      ((V.finiteGradedCoords Y g : GL (X ⊕ Fin m) 𝔸ᶠ[E]) :
          Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E]) =
        (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)).siegelTransvection
          (starRingEnd _) 1 x₂ (-y₂) (-(⅟2 * (star y₂ ⬝ᵥ
            gradedGram X m (algebraMap E 𝔸ᶠ[E] N) *ᵥ y₂))) := by
  obtain ⟨u₁, hu₁, e₁⟩ := exists_mem_gradedUnipotent_val_eq_siegelTransvection
    (isHermitian_gradedGram_algebraMap V Y) hd hx₁ hy₁
  obtain ⟨u₂, hu₂, e₂⟩ := exists_mem_gradedUnipotent_val_eq_siegelTransvection
    (isHermitian_gradedGram_algebraMap V Y) hd hx₂ hy₂
  obtain ⟨g, rfl, rfl⟩ := V.exists_gradedCoords_eq Y u₁ u₂
  exact ⟨g, hu₁, hu₂, e₁, e₂⟩

/-! ### The row of a unipotent element and row transvections -/

variable {q : Type*}

/-- The **row** of `g ∈ G(s)` along `v : q → Fin m`: the entries of the graded coordinates of `g`
in the rows of the string indices `v j` and the columns of `X`, at the infinite and at the finite
places. In the uses below the `v j` have grade `1`, so there is at most one string row. -/
def besselRow (v : q → Fin m) (g : adelicUnitaryGroup E s) :
    (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E]) :=
  (fun p ↦ (V.infiniteGradedCoords Y g).val.val (.inr (v p.1)) (.inl p.2),
    fun p ↦ (V.finiteGradedCoords Y g).val.val (.inr (v p.1)) (.inl p.2))

/-- The infinite component of the row of `g` at `(j, x')` is the `(v j, x')` entry of the infinite
graded coordinates of `g`. -/
@[simp] theorem besselRow_fst_apply (v : q → Fin m) (g : adelicUnitaryGroup E s) (p : q × X) :
    (V.besselRow Y v g).1 p = (V.infiniteGradedCoords Y g).val.val (.inr (v p.1)) (.inl p.2) := by
  simp [besselRow]

/-- The finite component of the row of `g` at `(j, x')` is the `(v j, x')` entry of the finite
graded coordinates of `g`. -/
@[simp] theorem besselRow_snd_apply (v : q → Fin m) (g : adelicUnitaryGroup E s) (p : q × X) :
    (V.besselRow Y v g).2 p = (V.finiteGradedCoords Y g).val.val (.inr (v p.1)) (.inl p.2) := by
  simp [besselRow]

/-- The row of `1` is `0`. -/
@[simp] theorem besselRow_one (v : q → Fin m) : V.besselRow Y v 1 = 0 := by
  ext p <;> simp

/-- **The row is additive on the unipotent subgroup** when the string indices `v j` have grade
`1`. -/
theorem besselRow_mul {v : q → Fin m} (hv : ∀ j, gradedGrade X m (.inr (v j)) = 1)
    {g h : adelicUnitaryGroup E s} (hg : g ∈ V.besselUnipotent Y) (hh : h ∈ V.besselUnipotent Y) :
    V.besselRow Y v (g * h) = V.besselRow Y v g + V.besselRow Y v h := by
  have hgr (p : q × X) : gradedGrade X m (.inr (v p.1)) < gradedGrade X m (.inl p.2) + 2 := by
    rw [hv]; simp
  rw [mem_besselUnipotent_iff] at hg hh
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_) <;>
    simp only [besselRow_fst_apply, besselRow_snd_apply, map_mul, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
  · exact mul_apply_eq_add_of_mem_gradedUnipotent hg.1 hh.1 Sum.inr_ne_inl (hgr p)
  · exact mul_apply_eq_add_of_mem_gradedUnipotent hg.2 hh.2 Sum.inr_ne_inl (hgr p)

omit [Fintype X] in
/-- The sum of the string basis vectors `e_{v j}` of grade `1` vanishes in grades `≤ 0`. -/
private theorem sum_single_eq_zero_of_gradedGrade_le {R : Type*} [CommRing R] [Fintype q]
    {v : q → Fin m} (hv : ∀ j, gradedGrade X m (.inr (v j)) = 1) (p : X ⊕ Fin m)
    (hp : gradedGrade X m p ≤ 0) :
    (∑ j, Pi.single (.inr (v j)) (1 : R) : X ⊕ Fin m → R) p = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne ?_ _
  rintro rfl
  have := hv j
  omega

variable [Fintype q] (v : q ↪ Fin m) (hv : ∀ j, gradedGrade X m (.inr (v j)) = 1)

/-- The **row transvection** of `G(s)` with row `b` along an embedding `v` of `q` into the string
indices of grade `1`: at each place, the row transvection along `x = Σ_j e_{v j}` of
`y x' = Σ_j star (b (j, x'))`. There is at most one string index of grade `1`, so `q` is empty or
a singleton and these sums have at most one term. -/
def besselRowTransvection (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) :
    adelicUnitaryGroup E s :=
  V.ofGradedCoords Y
    (gradedRowTransvection (isHermitian_gradedGram_algebraMap V Y)
      (sum_single_eq_zero_of_gradedGrade_le hv) fun x' ↦ ∑ j, star (b.1 (j, x')),
    gradedRowTransvection (isHermitian_gradedGram_algebraMap V Y)
      (sum_single_eq_zero_of_gradedGrade_le hv) fun x' ↦ ∑ j, star (b.2 (j, x')))

/-- The row transvection with row `b` lies in the unipotent subgroup `U`. -/
theorem besselRowTransvection_mem_besselUnipotent
    (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) :
    V.besselRowTransvection Y v hv b ∈ V.besselUnipotent Y := by
  rw [mem_besselUnipotent_iff, besselRowTransvection, infiniteGradedCoords_ofGradedCoords,
    finiteGradedCoords_ofGradedCoords]
  exact ⟨gradedRowTransvection_mem_gradedUnipotent _ (sum_single_eq_zero_of_gradedGrade_le hv) _,
    gradedRowTransvection_mem_gradedUnipotent _ (sum_single_eq_zero_of_gradedGrade_le hv) _⟩

/-- **The row transvection with row `b` has row `b`.** -/
theorem besselRow_besselRowTransvection (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) :
    V.besselRow Y v (V.besselRowTransvection Y v hv b) = b := by
  -- There is at most one string index of grade `1`, so `q` is a subsingleton.
  have : Subsingleton q := ⟨fun j j' ↦ v.injective <| Fin.ext <| by
    have := hv j
    have := hv j'
    simp only [gradedGrade_inr] at *
    omega⟩
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_) <;>
    simp [besselRowTransvection, gradedRowTransvection_apply_inr_inl,
      Fintype.sum_subsingleton _ p.1]

/-- The row transvection depends continuously on the row. -/
theorem continuous_besselRowTransvection : Continuous (V.besselRowTransvection Y v hv) :=
  (V.continuous_ofGradedCoords Y).comp <| .prodMk
    ((continuous_gradedRowTransvection _ _).comp (by fun_prop))
    ((continuous_gradedRowTransvection _ _).comp (by fun_prop))

end TauCeti.FramedHermitianSpace

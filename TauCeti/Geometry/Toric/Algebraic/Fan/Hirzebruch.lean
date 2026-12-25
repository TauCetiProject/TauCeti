/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray

/-!
# The fan of a Hirzebruch surface

Let `b = (e₁, e₂)` be an integral basis of a lattice `N` of rank two and let `k` be an integer.
The fan of the Hirzebruch surface `H_k` has the four ray generators

`e₁`, `e₂`, `-e₂`, `-e₁ - k e₂`,

indexed by `Fin 4` in this order (`TauCeti.Toric.hirzebruchGenerator`). In the cyclic order
`e₁, e₂, -e₁ - k e₂, -e₂` of the rays around the origin, consecutive rays span its four
two-dimensional cones, so its cones are the cones spanned by the generators indexed by a set `S`
that contains neither of the two pairs `{1, 2}` and `{0, 3}` of nonadjacent rays
(`TauCeti.Toric.HirzebruchAdmissible`, `TauCeti.Toric.Fan.hirzebruch`). For `k = 0` the rays are
`±e₁` and `±e₂`, the rays of the fan of `ℙ¹ × ℙ¹`. Changing the sign of `k` gives an isomorphic
fan, through the reflection `e₂ ↦ -e₂`; with the generator `-e₁ - k e₂` the rays are the inward
facet normals of the Hirzebruch trapezoid, the moment polytope of `H_k`.

A point of a cone of the fan is a nonnegative combination of its generators with coefficients
`c₀, c₁, c₂, c₃`, and since no cone contains a pair of nonadjacent rays, `c₀ c₃ = 0` and
`c₁ c₂ = 0`. In the coordinates of `b` the point is `(c₀ - c₃) e₁ + (c₁ - c₂ - k c₃) e₂`, so the
first coordinate determines `c₀` and `c₃`, and then the second determines `c₁` and `c₂`. Hence the
coefficients are determined by the point, and two cones meet in the cone of the intersection of
their index sets (`TauCeti.Toric.hirzebruchCone_inf`). Each pair of adjacent generators is an
integral basis, since its determinant in the basis `b` is `±1`, so every cone is regular. The fan
is complete: according to the signs of the first coordinate `x₁` of a point and of `x₂` or
`x₂ - k x₁`, the point lies in one of the four two-dimensional cones.

## Main declarations

* `TauCeti.Toric.hirzebruchGenerator`: the ray generators of the fan of a Hirzebruch surface.
* `TauCeti.Toric.HirzebruchAdmissible`: the index sets containing no pair of nonadjacent rays.
* `TauCeti.Toric.hirzebruchCone`: the cone spanned by the generators indexed by a set.
* `TauCeti.Toric.mem_hirzebruchCone_iff`: membership in such a cone.
* `TauCeti.Toric.hirzebruchCone_inf`: the intersection of two cones is the cone of the
  intersection of their index sets.
* `TauCeti.Toric.hirzebruchCone_le_iff` and `TauCeti.Toric.hirzebruchCone_inj`: a cone determines
  its index set.
* `TauCeti.Toric.isRegularCone_hirzebruchCone`: each cone is regular.
* `TauCeti.Toric.linearIndepOn_hirzebruchGenerator` and `TauCeti.Toric.isFaceOf_hirzebruchCone`:
  the generators of a cone are linearly independent, and those indexed by a subset span a face.
* `TauCeti.Toric.Fan.hirzebruch`: the fan of a Hirzebruch surface.
* `TauCeti.Toric.Fan.isRegular_hirzebruch` and `TauCeti.Toric.Fan.isComplete_hirzebruch`: it is
  regular and complete.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 1.1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, Example 3.1.16.
-/

public section

open Set

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (b : Module.Basis (Fin 2) ℤ N) (k : ℤ)

/-! ### The ray generators -/

/-- The ray generators `e₁`, `e₂`, `-e₂`, `-e₁ - k e₂` of the fan of the Hirzebruch surface `H_k`,
for an integral basis `b = (e₁, e₂)`. -/
noncomputable def hirzebruchGenerator : Fin 4 → N :=
  ![b 0, b 1, -b 1, -b 0 - k • b 1]

@[simp]
theorem hirzebruchGenerator_zero : hirzebruchGenerator b k 0 = b 0 := (rfl)

@[simp]
theorem hirzebruchGenerator_one : hirzebruchGenerator b k 1 = b 1 := (rfl)

@[simp]
theorem hirzebruchGenerator_two : hirzebruchGenerator b k 2 = -b 1 := (rfl)

@[simp]
theorem hirzebruchGenerator_three : hirzebruchGenerator b k 3 = -b 0 - k • b 1 := (rfl)

/-- A linear combination of the real ray generators, written in the real vectors given by `b`. -/
private theorem sum_smul_hirzebruchGenerator (c : Fin 4 → ℝ) :
    ∑ j, c j • i (hirzebruchGenerator b k j) =
      (c 0 - c 3) • i (b 0) + (c 1 - c 2 - k * c 3) • i (b 1) := by
  simp only [Fin.sum_univ_four, hirzebruchGenerator_zero, hirzebruchGenerator_one,
    hirzebruchGenerator_two, hirzebruchGenerator_three, map_neg, map_sub, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℝ]
  module

/-- The nonnegative coefficients of a combination of the real ray generators that uses no pair of
nonadjacent rays are determined by the combination. -/
private theorem eq_of_sum_smul_hirzebruchGenerator_eq (hli : LinearIndependent ℝ fun j ↦ i (b j))
    {c d : Fin 4 → ℝ} (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hc₁₂ : c 1 = 0 ∨ c 2 = 0) (hc₀₃ : c 0 = 0 ∨ c 3 = 0)
    (hd₁₂ : d 1 = 0 ∨ d 2 = 0) (hd₀₃ : d 0 = 0 ∨ d 3 = 0)
    (h : ∑ j, c j • i (hirzebruchGenerator b k j) = ∑ j, d j • i (hirzebruchGenerator b k j)) :
    c = d := by
  rw [sum_smul_hirzebruchGenerator, sum_smul_hirzebruchGenerator] at h
  have hcoord := Fintype.linearIndependent_iffₛ.1 hli ![c 0 - c 3, c 1 - c 2 - k * c 3]
    ![d 0 - d 3, d 1 - d 2 - k * d 3] (by simpa [Fin.sum_univ_two] using h)
  have h₀ := hcoord 0
  have h₁ := hcoord 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  -- The first coordinate fixes `c₀` and `c₃`, and then the second fixes `c₁` and `c₂`.
  have e₃ : c 3 = d 3 := by
    rcases hc₀₃ with h | h <;> rcases hd₀₃ with h' | h' <;> linarith [hc 0, hc 3, hd 0, hd 3]
  have e₀ : c 0 = d 0 := by linarith
  rw [e₃] at h₁
  have e₁ : c 1 = d 1 := by
    rcases hc₁₂ with h | h <;> rcases hd₁₂ with h' | h' <;> linarith [hc 1, hc 2, hd 1, hd 2]
  have e₂ : c 2 = d 2 := by linarith
  ext j
  fin_cases j
  exacts [e₀, e₁, e₂, e₃]

/-! ### Admissible index sets -/

/-- A set `S` of indices of the ray generators of the fan of a Hirzebruch surface is admissible
when it contains neither of the pairs `{1, 2}` and `{0, 3}` of nonadjacent rays. The admissible
sets index the cones of the fan. -/
def HirzebruchAdmissible (S : Set (Fin 4)) : Prop :=
  (1 ∉ S ∨ 2 ∉ S) ∧ (0 ∉ S ∨ 3 ∉ S)

theorem hirzebruchAdmissible_iff {S : Set (Fin 4)} :
    HirzebruchAdmissible S ↔ (1 ∉ S ∨ 2 ∉ S) ∧ (0 ∉ S ∨ 3 ∉ S) :=
  Iff.rfl

/-- A subset of an admissible index set is admissible. -/
theorem HirzebruchAdmissible.mono {S T : Set (Fin 4)} (hTS : T ⊆ S)
    (hS : HirzebruchAdmissible S) : HirzebruchAdmissible T :=
  ⟨hS.1.imp (mt (@hTS 1)) (mt (@hTS 2)), hS.2.imp (mt (@hTS 0)) (mt (@hTS 3))⟩

/-! ### The cones -/

/-- The cone of the fan of a Hirzebruch surface spanned by the ray generators indexed by `S`. It is
a cone of the fan when `S` contains neither of the pairs `{1, 2}` and `{0, 3}` of nonadjacent
rays. -/
noncomputable def hirzebruchCone (i : N →+ V) (S : Set (Fin 4)) : PointedCone ℝ V :=
  PointedCone.hull ℝ (i '' (hirzebruchGenerator b k '' S))

theorem hirzebruchCone_def (S : Set (Fin 4)) :
    hirzebruchCone b k i S = PointedCone.hull ℝ (i '' (hirzebruchGenerator b k '' S)) :=
  (rfl)

private theorem hirzebruchCone_eq_hull (S : Set (Fin 4)) :
    hirzebruchCone b k i S =
      PointedCone.hull ℝ ((fun j ↦ i (hirzebruchGenerator b k j)) '' S) := by
  rw [hirzebruchCone_def, Set.image_image]

/-- A point lies in the cone of the fan of a Hirzebruch surface indexed by `S` exactly when it is a
nonnegative combination of the ray generators with coefficients vanishing outside `S`. -/
theorem mem_hirzebruchCone_iff {S : Set (Fin 4)} {x : V} :
    x ∈ hirzebruchCone b k i S ↔ ∃ c : Fin 4 → ℝ, (∀ j ∉ S, c j = 0) ∧ (∀ j, 0 ≤ c j) ∧
      ∑ j, c j • i (hirzebruchGenerator b k j) = x := by
  rw [hirzebruchCone_eq_hull, PointedCone.mem_hull_image_iff_sum]

@[simp]
theorem hirzebruchCone_empty : hirzebruchCone b k i ∅ = ⊥ := by
  simp [hirzebruchCone_def]

theorem hirzebruchCone_mono {S T : Set (Fin 4)} (h : S ⊆ T) :
    hirzebruchCone b k i S ≤ hirzebruchCone b k i T :=
  Submodule.span_mono (image_mono (image_mono h))

/-- **Intersections of cones.** Two cones of the fan of a Hirzebruch surface, indexed by sets
containing no pair of nonadjacent rays, meet in the cone of the intersection of their index
sets. -/
theorem hirzebruchCone_inf (hli : LinearIndependent ℝ fun j ↦ i (b j)) {S T : Set (Fin 4)}
    (hS : HirzebruchAdmissible S) (hT : HirzebruchAdmissible T) :
    hirzebruchCone b k i S ⊓ hirzebruchCone b k i T = hirzebruchCone b k i (S ∩ T) := by
  refine le_antisymm (fun x ⟨hxS, hxT⟩ ↦ ?_)
    (le_inf (hirzebruchCone_mono b k inter_subset_left)
      (hirzebruchCone_mono b k inter_subset_right))
  obtain ⟨c, hcS, hc0, hc⟩ := (mem_hirzebruchCone_iff b k).1 hxS
  obtain ⟨d, hdT, hd0, hd⟩ := (mem_hirzebruchCone_iff b k).1 hxT
  -- Both coefficient families avoid nonadjacent pairs, so they coincide.
  obtain rfl := eq_of_sum_smul_hirzebruchGenerator_eq b k hli hc0 hd0
    (hS.1.imp (hcS 1) (hcS 2)) (hS.2.imp (hcS 0) (hcS 3))
    (hT.1.imp (hdT 1) (hdT 2)) (hT.2.imp (hdT 0) (hdT 3)) (hc.trans hd.symm)
  refine (mem_hirzebruchCone_iff b k).2 ⟨c, fun j hj ↦ ?_, hc0, hc⟩
  rcases not_and_or.1 hj with hj | hj
  · exact hcS j hj
  · exact hdT j hj

/-- A cone of the fan of a Hirzebruch surface lies in the cone indexed by a set `T` containing no
pair of nonadjacent rays exactly when its index set is contained in `T`. -/
theorem hirzebruchCone_le_iff (hli : LinearIndependent ℝ fun j ↦ i (b j)) {S T : Set (Fin 4)}
    (hT : HirzebruchAdmissible T) :
    hirzebruchCone b k i S ≤ hirzebruchCone b k i T ↔ S ⊆ T := by
  classical
  refine ⟨fun h j hjS ↦ ?_, hirzebruchCone_mono b k⟩
  -- The generator at `j` has the coefficients `Pi.single j 1`, which must be supported in `T`.
  obtain ⟨d, hdT, hd0, hd⟩ := (mem_hirzebruchCone_iff b k).1
    (h (PointedCone.subset_hull (mem_image_of_mem i (mem_image_of_mem _ hjS))))
  have hsingle : ∀ l, 0 ≤ (Pi.single j 1 : Fin 4 → ℝ) l := fun l ↦ by
    by_cases hl : l = j <;> simp [hl]
  have hcd := eq_of_sum_smul_hirzebruchGenerator_eq b k hli hsingle hd0
    (by fin_cases j <;> simp) (by fin_cases j <;> simp)
    (hT.1.imp (hdT 1) (hdT 2)) (hT.2.imp (hdT 0) (hdT 3))
    (by simp [hd, Pi.single_apply, ite_smul])
  by_contra hjT
  simpa [← hcd] using hdT j hjT

/-- A cone of the fan of a Hirzebruch surface indexed by a set `S` containing no pair of
nonadjacent rays coincides with the cone indexed by `T` exactly when `S = T`. -/
@[simp]
theorem hirzebruchCone_inj (hli : LinearIndependent ℝ fun j ↦ i (b j)) {S T : Set (Fin 4)}
    (hS : HirzebruchAdmissible S) :
    hirzebruchCone b k i S = hirzebruchCone b k i T ↔ S = T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  -- `T ⊆ S`, so `T` contains no pair of nonadjacent rays either.
  have hTS := (hirzebruchCone_le_iff b k hli hS).1 h.ge
  exact ((hirzebruchCone_le_iff b k hli (hS.mono hTS)).1 h.le).antisymm hTS

/-- A set of indices containing no pair of nonadjacent rays lies in a pair of adjacent ones, and
the generators of such a pair form an integral basis: their determinant in `b` is `±1`. -/
private theorem exists_basis_hirzebruchGenerator {S : Set (Fin 4)}
    (hS : HirzebruchAdmissible S) :
    ∃ (c : Module.Basis (Fin 2) ℤ N) (g : Fin 2 → Fin 4),
      (∀ m, hirzebruchGenerator b k (g m) = c m) ∧ S ⊆ range g := by
  have hbasis (g : Fin 2 → Fin 4) (hg : IsUnit (b.det (hirzebruchGenerator b k ∘ g)))
      (hS : ∀ j ∈ S, j = g 0 ∨ j = g 1) :
      ∃ (c : Module.Basis (Fin 2) ℤ N) (g' : Fin 2 → Fin 4),
        (∀ m, hirzebruchGenerator b k (g' m) = c m) ∧ S ⊆ range g' := by
    obtain ⟨hli, hspan⟩ := b.is_basis_iff_det.2 hg
    refine ⟨.mk hli hspan.ge, g, fun m ↦ by simp, fun j hj ↦ ?_⟩
    rcases hS j hj with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hdet (g : Fin 2 → Fin 4) : b.det (hirzebruchGenerator b k ∘ g) =
      b.repr (hirzebruchGenerator b k (g 0)) 0 * b.repr (hirzebruchGenerator b k (g 1)) 1 -
        b.repr (hirzebruchGenerator b k (g 1)) 0 * b.repr (hirzebruchGenerator b k (g 0)) 1 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply]
  obtain ⟨h₁₂, h₀₃⟩ := hS
  rcases h₁₂ with h₁ | h₂ <;> rcases h₀₃ with h₀ | h₃
  · -- `S ⊆ {2, 3}`: the generators `-e₂` and `-e₁ - k e₂`.
    refine hbasis ![2, 3] (by simp [hdet]) fun j hj ↦ ?_
    fin_cases j <;> simp_all
  · -- `S ⊆ {0, 2}`: the generators `e₁` and `-e₂`.
    refine hbasis ![0, 2] (by simp [hdet]) fun j hj ↦ ?_
    fin_cases j <;> simp_all
  · -- `S ⊆ {1, 3}`: the generators `e₂` and `-e₁ - k e₂`.
    refine hbasis ![1, 3] (by simp [hdet]) fun j hj ↦ ?_
    fin_cases j <;> simp_all
  · -- `S ⊆ {0, 1}`: the basis `b` itself.
    refine hbasis ![0, 1] (by simp [hdet]) fun j hj ↦ ?_
    fin_cases j <;> simp_all

/-- A cone of the fan of a Hirzebruch surface indexed by a set containing no pair of nonadjacent
rays is regular. -/
theorem isRegularCone_hirzebruchCone (hi : IsIntegralLattice i) {S : Set (Fin 4)}
    (hS : HirzebruchAdmissible S) : IsRegularCone i (hirzebruchCone b k i S) := by
  obtain ⟨c, g, hgc, hg⟩ := exists_basis_hirzebruchGenerator b k hS
  have himage : hirzebruchGenerator b k '' S = c '' (g ⁻¹' S) := by
    conv_lhs => rw [← image_preimage_eq_of_subset hg]
    rw [image_image]
    simp only [hgc]
  rw [hirzebruchCone_def, himage]
  exact isRegularCone_hull_image_basis hi c _

/-- The real ray generators indexed by a set containing no pair of nonadjacent rays are linearly
independent. -/
theorem linearIndepOn_hirzebruchGenerator (hli : LinearIndependent ℝ fun j ↦ i (b j))
    {S : Set (Fin 4)} (hS : HirzebruchAdmissible S) :
    LinearIndepOn ℝ (fun j ↦ i (hirzebruchGenerator b k j)) S := by
  rw [linearIndepOn_iff]
  intro l hlS hl
  rw [Finsupp.mem_supported'] at hlS
  have hsum : ∑ j, l j • i (hirzebruchGenerator b k j) = 0 := by
    rw [← hl, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ fun j ↦ zero_smul ℝ (i (hirzebruchGenerator b k j))]
  rw [sum_smul_hirzebruchGenerator] at hsum
  have hcoord := Fintype.linearIndependent_iffₛ.1 hli ![l 0 - l 3, l 1 - l 2 - k * l 3] 0
    (by simpa [Fin.sum_univ_two] using hsum)
  have h₀ := hcoord 0
  have h₁ := hcoord 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h₀ h₁
  -- One of `l₀, l₃` and one of `l₁, l₂` vanish, so the coordinates force all four to vanish.
  have e₃ : l 3 = 0 := by rcases hS.2 with h | h <;> linarith [hlS _ h]
  rw [e₃] at h₀ h₁
  have e₂ : l 2 = 0 := by rcases hS.1 with h | h <;> linarith [hlS _ h]
  ext j
  fin_cases j <;> simp <;> linarith

/-- For sets `S ⊆ T` of indices, with `T` containing no pair of nonadjacent rays, the cone indexed
by `S` is a face of the cone indexed by `T`. -/
theorem isFaceOf_hirzebruchCone (hli : LinearIndependent ℝ fun j ↦ i (b j)) {S T : Set (Fin 4)}
    (hT : HirzebruchAdmissible T) (hST : S ⊆ T) :
    (hirzebruchCone b k i S).IsFaceOf (hirzebruchCone b k i T) := by
  have h := PointedCone.isFaceOf_hull_image (linearIndepOn_hirzebruchGenerator b k hli hT)
    (C := hirzebruchCone b k i T) (by rw [hirzebruchCone_eq_hull, image_eq_range])
    {j : T | j.val ∈ S}
  convert h using 1
  rw [hirzebruchCone_eq_hull]
  congr 1
  ext x
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_prop]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, ⟨hST hj, hj⟩, rfl⟩
  · rintro ⟨j, ⟨-, hj⟩, rfl⟩
    exact ⟨j, hj, rfl⟩

/-! ### The fan -/

namespace Fan

/-- The fan of the Hirzebruch surface `H_k` attached to an integral basis `b = (e₁, e₂)` of an
integral lattice of rank two: its rays are spanned by `e₁`, `e₂`, `-e₂` and `-e₁ - k e₂`
(`TauCeti.Toric.hirzebruchGenerator`), and its cones by the families of them containing neither
of the pairs of nonadjacent rays `e₂, -e₂` and `e₁, -e₁ - k e₂`. -/
noncomputable def hirzebruch (hi : IsIntegralLattice i) : Fan i where
  lattice := hi
  cones := hirzebruchCone b k i '' {S | HirzebruchAdmissible S}
  finite_cones := toFinite _
  isToricCone := by
    rintro _ ⟨S, hS, rfl⟩
    exact (isRegularCone_hirzebruchCone b k hi hS).toIsToricCone
  mem_of_isFaceOf := by
    rintro _ τ ⟨S, hS, rfl⟩ hτ
    -- A face of a cone is spanned by the generators of the cone that it contains.
    refine ⟨S ∩ (fun j ↦ i (hirzebruchGenerator b k j)) ⁻¹' τ, hS.mono inter_subset_left, ?_⟩
    rw [hirzebruchCone_eq_hull, image_inter_preimage]
    exact (hτ.eq_hull_inter_of_eq_hull (hirzebruchCone_eq_hull b k S)).symm
  inf_isFaceOf_left := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    have hli := hi.linearIndependent_basis b
    rw [hirzebruchCone_inf b k hli hS hT]
    exact isFaceOf_hirzebruchCone b k hli hS inter_subset_left

/-- The cones of the fan of a Hirzebruch surface are the cones spanned by the families of ray
generators containing no pair of nonadjacent rays. -/
@[simp]
theorem mem_hirzebruch_cones (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} :
    σ ∈ (hirzebruch b k hi).cones ↔
      ∃ S, HirzebruchAdmissible S ∧ hirzebruchCone b k i S = σ :=
  Iff.rfl

/-- The fan of a Hirzebruch surface is regular. -/
theorem isRegular_hirzebruch (hi : IsIntegralLattice i) : (hirzebruch b k hi).IsRegular := by
  rw [isRegular_iff]
  rintro _ ⟨S, hS, rfl⟩
  exact isRegularCone_hirzebruchCone b k hi hS

/-- The fan of a Hirzebruch surface is complete. -/
theorem isComplete_hirzebruch (hi : IsIntegralLattice i) : (hirzebruch b k hi).IsComplete := by
  refine (isComplete_iff _).2 fun x ↦ ?_
  let B := hi.isBaseChange.basis b
  have hB (j : Fin 2) : B j = i (b j) := by simpa using hi.isBaseChange.basis_apply b j
  set p := B.repr x 0
  set q := B.repr x 1
  have hx : p • i (b 0) + q • i (b 1) = x := by
    conv_rhs => rw [← B.sum_repr x]
    simp [Fin.sum_univ_two, hB, p, q]
  -- A nonnegative combination with these coordinates, avoiding nonadjacent pairs, places `x` in a
  -- cone of the fan.
  have hmem (S : Set (Fin 4)) (hS : HirzebruchAdmissible S) (c : Fin 4 → ℝ)
      (hcS : ∀ j ∉ S, c j = 0) (hc : ∀ j, 0 ≤ c j) (h₀ : c 0 - c 3 = p)
      (h₁ : c 1 - c 2 - k * c 3 = q) : ∃ σ ∈ (hirzebruch b k hi).cones, x ∈ σ :=
    ⟨_, ⟨S, hS, rfl⟩, (mem_hirzebruchCone_iff b k).2
      ⟨c, hcS, hc, by rw [sum_smul_hirzebruchGenerator, h₀, h₁, hx]⟩⟩
  rcases le_total 0 p with hp | hp
  · rcases le_total 0 q with hq | hq
    · refine hmem {0, 1} (by simp [hirzebruchAdmissible_iff]) ![p, q, 0, 0] (fun j hj ↦ ?_)
        (fun j ↦ ?_) (by simp) (by simp)
      · fin_cases j <;> simp_all
      · fin_cases j <;> simp [hp, hq]
    · refine hmem {0, 2} (by simp [hirzebruchAdmissible_iff]) ![p, 0, -q, 0] (fun j hj ↦ ?_)
        (fun j ↦ ?_) (by simp) (by simp)
      · fin_cases j <;> simp_all
      · fin_cases j <;> simp [hp, hq]
  · rcases le_total 0 (q - k * p) with hq | hq
    · refine hmem {1, 3} (by simp [hirzebruchAdmissible_iff]) ![0, q - k * p, 0, -p]
        (fun j hj ↦ ?_) (fun j ↦ ?_) (by simp) (by simp)
      · fin_cases j <;> simp_all
      · fin_cases j <;> simp [hp, hq]
    · refine hmem {2, 3} (by simp [hirzebruchAdmissible_iff]) ![0, 0, k * p - q, -p]
        (fun j hj ↦ ?_) (fun j ↦ ?_) (by simp) (by simp)
      · fin_cases j <;> simp_all
      · have hq' : q ≤ k * p := by linarith
        fin_cases j <;> simp [hp, hq']

end Fan

variable (hi : IsIntegralLattice i)

/-- The ray of the Hirzebruch fan `Fan.hirzebruch b k hi` corresponding to index `j : Fin 4`. -/
noncomputable def hirzebruchRay (b : Module.Basis (Fin 2) ℤ N) (k : ℤ) (j : Fin 4) :
    (Fan.hirzebruch b k hi).Ray :=
  have hmem : hirzebruchCone b k i {j} ∈ (Fan.hirzebruch b k hi).cones :=
    (Fan.mem_hirzebruch_cones b k hi).mpr
      ⟨{j}, by fin_cases j <;> simp [hirzebruchAdmissible_iff], rfl⟩
  Fan.Ray.ofHullSingleton (Φ := Fan.hirzebruch b k hi) hmem
    (v := i (hirzebruchGenerator b k j)) (by
      exact (linearIndepOn_hirzebruchGenerator b k (hi.linearIndependent_basis b)
        (S := {j}) (by fin_cases j <;> simp [hirzebruchAdmissible_iff])).ne_zero
          (Set.mem_singleton j))
    (by simp [hirzebruchCone_def])

@[simp] theorem hirzebruchRay_toCone_val (b : Module.Basis (Fin 2) ℤ N) (k : ℤ) (j : Fin 4) :
    (hirzebruchRay hi b k j).toCone.val = hirzebruchCone b k i {j} := by
  unfold hirzebruchRay; exact Fan.Ray.toCone_ofHullSingleton _ _ _

theorem hirzebruchRay_injective (b : Module.Basis (Fin 2) ℤ N) (k : ℤ) :
    Function.Injective (hirzebruchRay hi b k) := by
  intro j l he
  have hc := congrArg (fun ρ : (Fan.hirzebruch b k hi).Ray ↦ ρ.toCone.val) he
  rw [hirzebruchRay_toCone_val, hirzebruchRay_toCone_val] at hc
  exact Set.singleton_injective ((hirzebruchCone_inj b k (hi.linearIndependent_basis b)
    (S := {j}) (by fin_cases j <;> simp [hirzebruchAdmissible_iff])).mp hc)

@[simp] theorem hirzebruchRay_inj (b : Module.Basis (Fin 2) ℤ N) (k : ℤ) {j l : Fin 4} :
    hirzebruchRay hi b k j = hirzebruchRay hi b k l ↔ j = l :=
  (hirzebruchRay_injective hi b k).eq_iff

end TauCeti.Toric

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Topology.Algebra.Group.Units

/-!
# The adelic Bessel group of a graded hermitian space

For a hermitian space `V = (J, x)` with an adelic frame over a CM field `E`, with group
`G(s) = G_∞(s) × G_f`, and a grading `Y` of `J` (`Matrix.Grading`), this file defines the **adelic
Bessel group** `R(𝔸) ⊆ G(s)`: the `g` whose rational coordinates `x g x⁻¹`, read in `Y`, lie in
`TauCeti.gradedBesselGroup` at the infinite and at the finite places. Its **rational points** are
`R(E) = Γ_V ∩ R(𝔸)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.infiniteGradedCoords`,
  `TauCeti.FramedHermitianSpace.finiteGradedCoords`: the rational coordinates `x_∞ g_∞ x_∞⁻¹` and
  `x_f g_f x_f⁻¹` of `g ∈ G(s)`, read in the grading (`Matrix.Grading.unitaryGroupEquiv`).
* `TauCeti.FramedHermitianSpace.besselGroup`: the adelic Bessel group `R(𝔸)`.
* `TauCeti.FramedHermitianSpace.besselRationalPoints`: its rational points `R(E)`.

## Main results

* `TauCeti.FramedHermitianSpace.ext_gradedCoords`: an element of `G(s)` is determined by its graded
  coordinates; those of `x⁻¹ γ x` are images of `γ` (`coe_*GradedCoords_rationalEmbedding`).
* `TauCeti.FramedHermitianSpace.exists_gradedCoords_eq`: the graded coordinates at the infinite and
  finite places are jointly surjective; `TauCeti.FramedHermitianSpace.ofGradedCoords` is the
  element with given graded coordinates, inverse to them (`ofGradedCoords_gradedCoords`), and
  depends continuously on them.
* `TauCeti.FramedHermitianSpace.continuous_infiniteGradedCoords`, `continuous_finiteGradedCoords`:
  the coordinates are continuous; `isClosed_besselGroup`: `R(𝔸)` is closed in `G(s)`.
* `TauCeti.FramedHermitianSpace.besselGroup_eq_top_of_eq_zero`: for a grading with an empty string,
  `R(𝔸)` is all of `G(s)`.
* `TauCeti.FramedHermitianSpace.besselGroup_congr_of_symm_inr` and
  `TauCeti.FramedHermitianSpace.besselGroup_congr`: `R(𝔸)` depends on the grading only through the
  string indices `indexEquiv.symm (.inr b)`, so in particular it is invariant under reindexing the
  definite block and independent of the constant `c`.
* `TauCeti.FramedHermitianSpace.rationalEmbedding_mem_besselGroup_iff`,
  `TauCeti.FramedHermitianSpace.mem_besselRationalPoints_iff`: `x⁻¹ γ x ∈ R(𝔸)` exactly when
  `γ`, read in `Y`, lies in the Bessel group over `E`; so `R(E)` is the image of that group.
* `TauCeti.FramedHermitianSpace.discreteTopology_besselRationalPoints`: `R(E)` is discrete.

## Attribution

The groups follow `New.Grading.besselGroup` and `New.Grading.ratBessel` in the file
`src/Lib/Weil/Periods/Grading.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC); here the Bessel group is the preimage of the
matrix-level `TauCeti.gradedBesselGroup` rather than a condition on entries.
-/

public section
noncomputable section

open Matrix NumberField TauCeti
open scoped NumberField.AdeleRing

universe u

namespace TauCeti.FramedHermitianSpace

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The **graded coordinates at the infinite places**: `g ↦ x_∞ g_∞ x_∞⁻¹`, an isometry of `J`
over `E_∞` since the frame pulls `J` back to `diag(s)`, read in the grading `Y`. -/
def infiniteGradedCoords :
    adelicUnitaryGroup E s →*
      unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) :=
  (Y.map (algebraMap E (InfiniteAdeleRing E))).unitaryGroupEquiv.toMonoidHom.comp
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_fst).symm.toMonoidHom.comp
      (adelicUnitaryGroup.infinitePart E s))

/-- The **graded coordinates at the finite places**: `g ↦ x_f g_f x_f⁻¹`, an isometry of `J`
over `𝔸_f` since the frame pulls `J` back to `1_n`, read in the grading `Y`. -/
def finiteGradedCoords :
    adelicUnitaryGroup E s →* unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)) :=
  (Y.map (algebraMap E 𝔸ᶠ[E])).unitaryGroupEquiv.toMonoidHom.comp
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_snd).symm.toMonoidHom.comp
      ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm).toMonoidHom.comp
        (adelicUnitaryGroup.finitePart E s)))

/-- The infinite graded coordinates of `g` are the matrix `x_∞ g_∞ x_∞⁻¹` read in the grading. -/
@[simp]
theorem coe_infiniteGradedCoords (g : adelicUnitaryGroup E s) :
    ((V.infiniteGradedCoords Y g : GL (X ⊕ Fin m) (InfiniteAdeleRing E)) :
        Matrix (X ⊕ Fin m) (X ⊕ Fin m) (InfiniteAdeleRing E)) =
      ((V.frame.1 * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 * V.frame.1⁻¹ :
        GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)).submatrix
          Y.indexEquiv.symm Y.indexEquiv.symm := by
  simp [infiniteGradedCoords]

/-- The finite graded coordinates of `g` are the matrix `x_f g_f x_f⁻¹` read in the grading. -/
@[simp]
theorem coe_finiteGradedCoords (g : adelicUnitaryGroup E s) :
    ((V.finiteGradedCoords Y g : GL (X ⊕ Fin m) 𝔸ᶠ[E]) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E]) =
      ((V.frame.2 * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 * V.frame.2⁻¹ :
        GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).submatrix Y.indexEquiv.symm Y.indexEquiv.symm := by
  simp [finiteGradedCoords]

/-- An element of `G(s)` is determined by its graded coordinates. -/
theorem ext_gradedCoords {a b : adelicUnitaryGroup E s}
    (h₁ : V.infiniteGradedCoords Y a = V.infiniteGradedCoords Y b)
    (h₂ : V.finiteGradedCoords Y a = V.finiteGradedCoords Y b) : a = b := by
  simp only [infiniteGradedCoords, finiteGradedCoords, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] at h₁ h₂
  exact (adelicUnitaryGroup.prodEquiv E s).injective
    (by simpa only [adelicUnitaryGroup.prodEquiv_apply] using Prod.ext h₁ h₂)

/-- The element of `G(s)` with given graded coordinates `(u₁, u₂)`, at the infinite and at the
finite places: `(x_∞⁻¹ u₁ x_∞, x_f⁻¹ u₂ x_f)`, with `u₁` and `u₂` read back from the grading. -/
def ofGradedCoords :
    unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) ×
        unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)) →* adelicUnitaryGroup E s :=
  (adelicUnitaryGroup.prodEquiv E s).symm.toMonoidHom.comp <| MonoidHom.prodMap
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_fst).toMonoidHom.comp
      (Y.map _).unitaryGroupEquiv.symm.toMonoidHom)
    ((MulEquiv.subgroupCongr unitaryGroupOf_one).toMonoidHom.comp <|
      (unitaryGroupOf.frameEquiv V.star_mul_gram_mul_snd).toMonoidHom.comp
        (Y.map _).unitaryGroupEquiv.symm.toMonoidHom)

/-- The infinite graded coordinates of `ofGradedCoords (u₁, u₂)` are `u₁`. -/
@[simp] theorem infiniteGradedCoords_ofGradedCoords
    (u : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) ×
      unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N))) :
    V.infiniteGradedCoords Y (V.ofGradedCoords Y u) = u.1 := by
  ext : 3; simp [ofGradedCoords, mul_assoc]

/-- The finite graded coordinates of `ofGradedCoords (u₁, u₂)` are `u₂`. -/
@[simp] theorem finiteGradedCoords_ofGradedCoords
    (u : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) ×
      unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N))) :
    V.finiteGradedCoords Y (V.ofGradedCoords Y u) = u.2 := by
  ext : 3; simp [ofGradedCoords, mul_assoc]

/-- An element of `G(s)` is the element with its own graded coordinates. -/
@[simp] theorem ofGradedCoords_gradedCoords (g : adelicUnitaryGroup E s) :
    V.ofGradedCoords Y (V.infiniteGradedCoords Y g, V.finiteGradedCoords Y g) = g :=
  V.ext_gradedCoords Y (by simp) (by simp)

/-- The element with given graded coordinates depends continuously on them. -/
theorem continuous_ofGradedCoords : Continuous (V.ofGradedCoords Y) := by
  rw [ofGradedCoords, MonoidHom.coe_comp, MonoidHom.coe_prodMap]
  refine (adelicUnitaryGroup.prodEquiv E s).symm.continuous.comp (.prodMap ?_ ?_) <;>
  refine (MonoidHom.continuous_iff_continuous_val_subgroup _).2 ?_ <;>
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_frameEquiv, Units.val_mul,
    Grading.coe_unitaryGroupEquiv_symm] <;> fun_prop

/-- The graded coordinates at the infinite and at the finite places are jointly surjective. -/
theorem exists_gradedCoords_eq
    (u₁ : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)))
    (u₂ : unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N))) :
    ∃ g : adelicUnitaryGroup E s, V.infiniteGradedCoords Y g = u₁ ∧
      V.finiteGradedCoords Y g = u₂ :=
  ⟨V.ofGradedCoords Y (u₁, u₂), V.infiniteGradedCoords_ofGradedCoords Y _,
    V.finiteGradedCoords_ofGradedCoords Y _⟩

/-- The infinite graded coordinates of `x⁻¹ γ x` are those of `γ` mapped to the adeles. -/
theorem coe_infiniteGradedCoords_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (V.infiniteGradedCoords Y (V.rationalEmbedding γ)).val.val =
      (Y.unitaryGroupEquiv γ).val.val.map (algebraMap E (InfiniteAdeleRing E)) := by
  ext; simp [Grading.coe_unitaryGroupEquiv, mul_assoc]

/-- The finite graded coordinates of `x⁻¹ γ x` are those of `γ` mapped to the adeles. -/
theorem coe_finiteGradedCoords_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (V.finiteGradedCoords Y (V.rationalEmbedding γ)).val.val =
      (Y.unitaryGroupEquiv γ).val.val.map (algebraMap E 𝔸ᶠ[E]) := by
  ext; simp [Grading.coe_unitaryGroupEquiv, mul_assoc]

/-- The infinite graded coordinates are continuous. -/
theorem continuous_infiniteGradedCoords : Continuous (V.infiniteGradedCoords Y) := by
  simp only [MonoidHom.continuous_iff_continuous_val_subgroup, coe_infiniteGradedCoords]; fun_prop

/-- The finite graded coordinates are continuous. -/
theorem continuous_finiteGradedCoords : Continuous (V.finiteGradedCoords Y) := by
  simp only [MonoidHom.continuous_iff_continuous_val_subgroup, coe_finiteGradedCoords]; fun_prop

/-- The **adelic Bessel group** `R(𝔸)` of the grading `Y`: the `g ∈ G(s)` whose rational
coordinates `x g x⁻¹`, read in the grading, lie in the Bessel group of the graded Gram matrix at
the infinite and at the finite places. -/
def besselGroup : Subgroup (adelicUnitaryGroup E s) :=
  (gradedBesselGroup X m _).comap (V.infiniteGradedCoords Y) ⊓
    (gradedBesselGroup X m _).comap (V.finiteGradedCoords Y)

/-- The adelic Bessel group `R(𝔸)` is closed in `G(s)`. -/
theorem isClosed_besselGroup : IsClosed (V.besselGroup Y : Set (adelicUnitaryGroup E s)) :=
  (isClosed_gradedBesselGroup.preimage (V.continuous_infiniteGradedCoords Y)).inter
    (isClosed_gradedBesselGroup.preimage (V.continuous_finiteGradedCoords Y))

/-- The **rational points** `R(E) = Γ_V ∩ R(𝔸)` of the adelic Bessel group. -/
def besselRationalPoints : Subgroup (adelicUnitaryGroup E s) :=
  V.rationalPoints ⊓ V.besselGroup Y

/-- `R(E)` is the intersection of `Γ_V` and `R(𝔸)`. -/
theorem besselRationalPoints_def :
    V.besselRationalPoints Y = V.rationalPoints ⊓ V.besselGroup Y :=
  -- This is the definition.
  (rfl)

/-- `g` lies in `R(𝔸)` exactly when its graded coordinates lie in the Bessel groups of the graded
Gram matrix over the infinite and over the finite adeles. -/
@[simp] theorem mem_besselGroup_iff {g : adelicUnitaryGroup E s} :
    g ∈ V.besselGroup Y ↔ V.infiniteGradedCoords Y g ∈ gradedBesselGroup X m _ ∧
      V.finiteGradedCoords Y g ∈ gradedBesselGroup X m _ :=
  -- `besselGroup` is by definition the intersection of the two preimages.
  Iff.rfl

/-- For a grading with an empty string (`m = 0`) the adelic Bessel group `R(𝔸)` is all of
`G(s)`. -/
theorem besselGroup_eq_top_of_eq_zero (hm : m = 0) : V.besselGroup Y = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun _ ↦ by
    simp only [mem_besselGroup_iff, gradedBesselGroup_eq_top_of_eq_zero hm, Subgroup.mem_top,
      and_self]

/-- **The adelic Bessel group depends on the grading only through the string indices
`indexEquiv.symm (.inr b)`.** Two gradings of the same Gram matrix that identify the string in the
same way — in particular two gradings differing by reindexing the definite block or changing the
constant `c` — have the same Bessel group. -/
theorem besselGroup_congr_of_symm_inr {X' : Type*} [Fintype X'] [DecidableEq X'] {c' : E}
    (Y' : V.gram.Grading X' m N c')
    (h : ∀ b : Fin m, Y.indexEquiv.symm (.inr b) = Y'.indexEquiv.symm (.inr b)) :
    V.besselGroup Y = V.besselGroup Y' := by
  have hgrade (i : ι) : Y.grade i = Y'.grade i := by
    rw [Matrix.Grading.grade_def, Matrix.Grading.grade_def]
    simp only [Function.comp_apply]
    cases hi : Y.indexEquiv i with
    | inl x =>
      cases hi' : Y'.indexEquiv i with
      | inl x' => simp
      | inr b =>
        have hbi : Y.indexEquiv.symm (.inr b) = i :=
          (h b).trans ((Equiv.symm_apply_eq _).2 hi'.symm)
        have := congrArg Y.indexEquiv hbi
        simp [hi] at this
    | inr b =>
      have hbi : Y'.indexEquiv i = .inr b :=
        (Equiv.apply_eq_iff_eq _).1 (by
          rw [Equiv.symm_apply_apply]
          exact (((Equiv.symm_apply_eq _).2 hi.symm).symm.trans (h b)))
      simp [hbi, gradedGrade_inr]
  have hpart {R : Type u} [CommRing R] [StarRing R] [Algebra E R] (M : Matrix ι ι R)
      (u : unitaryGroupOf (gradedGram X m (algebraMap E R N)))
      (u' : unitaryGroupOf (gradedGram X' m (algebraMap E R N)))
      (hu : ((u : GL (X ⊕ Fin m) R) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R) =
        M.submatrix Y.indexEquiv.symm Y.indexEquiv.symm)
      (hu' : ((u' : GL (X' ⊕ Fin m) R) : Matrix (X' ⊕ Fin m) (X' ⊕ Fin m) R) =
        M.submatrix Y'.indexEquiv.symm Y'.indexEquiv.symm) :
      u ∈ gradedBesselGroup X m _ ↔ u' ∈ gradedBesselGroup X' m _ := by
    simp only [mem_gradedBesselGroup_iff, hu, hu', Matrix.submatrix_apply]
    constructor
    · intro hM i b hb hib
      have hg := hgrade (Y'.indexEquiv.symm i)
      simp only [Matrix.Grading.grade_def, Function.comp_apply, Equiv.apply_symm_apply] at hg
      have hbi := hM (Y.indexEquiv (Y'.indexEquiv.symm i)) b (by simpa [gradedGrade_inr] using hb)
        (by simpa [hg, gradedGrade_inr] using hib)
      rw [Equiv.symm_apply_apply, h b] at hbi
      rw [hbi, Matrix.one_apply, Matrix.one_apply]
      have : Y.indexEquiv (Y'.indexEquiv.symm i) = .inr b ↔ i = .inr b := by
        rw [← Equiv.eq_symm_apply, h b, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
      simp [this]
    · intro hM i b hb hib
      have hg := hgrade (Y.indexEquiv.symm i)
      simp only [Matrix.Grading.grade_def, Function.comp_apply, Equiv.apply_symm_apply] at hg
      have hbi := hM (Y'.indexEquiv (Y.indexEquiv.symm i)) b (by simpa [gradedGrade_inr] using hb)
        (by simpa [← hg, gradedGrade_inr] using hib)
      rw [Equiv.symm_apply_apply, ← h b] at hbi
      rw [hbi, Matrix.one_apply, Matrix.one_apply]
      have : Y'.indexEquiv (Y.indexEquiv.symm i) = .inr b ↔ i = .inr b := by
        rw [← Equiv.eq_symm_apply, ← h b, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
      simp [this]
  refine Subgroup.ext fun g ↦ ?_
  rw [mem_besselGroup_iff, mem_besselGroup_iff]
  exact and_congr
    (hpart _ _ _ (V.coe_infiniteGradedCoords Y g) (V.coe_infiniteGradedCoords Y' g))
    (hpart _ _ _ (V.coe_finiteGradedCoords Y g) (V.coe_finiteGradedCoords Y' g))

/-- **The adelic Bessel group depends on the grading only through its identification
`indexEquiv`.** Two gradings of the same Gram matrix with the same `indexEquiv` — in particular
two gradings differing only in the constant `c` — have the same Bessel group, because the graded
coordinates and the graded Bessel group of the matrix do not see `c`. -/
theorem besselGroup_congr {c' : E} (Y' : V.gram.Grading X m N c')
    (h : Y.indexEquiv = Y'.indexEquiv) : V.besselGroup Y = V.besselGroup Y' :=
  V.besselGroup_congr_of_symm_inr Y Y' fun b ↦ by rw [h]

/-- The rational points of `R(𝔸)` are rational points of `G(s)`. -/
theorem besselRationalPoints_le_rationalPoints : V.besselRationalPoints Y ≤ V.rationalPoints :=
  -- `besselRationalPoints` is by definition the intersection.
  inf_le_left

/-- The rational points of `R(𝔸)` lie in `R(𝔸)`. -/
theorem besselRationalPoints_le_besselGroup : V.besselRationalPoints Y ≤ V.besselGroup Y :=
  -- `besselRationalPoints` is by definition the intersection.
  inf_le_right

/-- A rational point `x⁻¹ γ x` lies in the adelic Bessel group exactly when `γ`, read in the
grading, lies in the Bessel group of the graded Gram matrix over `E`. -/
theorem rationalEmbedding_mem_besselGroup_iff (γ : unitaryGroupOf V.gram) :
    V.rationalEmbedding γ ∈ V.besselGroup Y ↔
      Y.unitaryGroupEquiv γ ∈ gradedBesselGroup X m N := by
  -- An entry of `1` over a ring `S` is the image of the entry of `1` over `E`.
  have hone {S : Type u} [CommRing S] [Algebra E S] (i j : X ⊕ Fin m) :
      (1 : Matrix (X ⊕ Fin m) (X ⊕ Fin m) S) i j =
        algebraMap E S ((1 : Matrix (X ⊕ Fin m) (X ⊕ Fin m) E) i j) := by
    rw [← Matrix.map_apply (f := algebraMap E S), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [mem_besselGroup_iff, mem_gradedBesselGroup_iff,
    coe_infiniteGradedCoords_rationalEmbedding, coe_finiteGradedCoords_rationalEmbedding, map_apply,
    hone (S := InfiniteAdeleRing E), hone (S := 𝔸ᶠ[E]),
    (algebraMap E (InfiniteAdeleRing E)).injective.eq_iff]
  -- The infinite component decides; the finite component is then the image of `1`.
  exact ⟨And.left, fun h ↦ ⟨h, fun i b hb hib ↦ by rw [h i b hb hib]⟩⟩

/-- The rational points of the adelic Bessel group are the images `x⁻¹ γ x` of the isometries `γ`
of `J` over `E` that lie, read in the grading, in the Bessel group of the graded Gram matrix. -/
theorem mem_besselRationalPoints_iff {g : adelicUnitaryGroup E s} :
    g ∈ V.besselRationalPoints Y ↔
      ∃ γ, Y.unitaryGroupEquiv γ ∈ gradedBesselGroup X m N ∧ V.rationalEmbedding γ = g := by
  rw [besselRationalPoints_def, Subgroup.mem_inf, rationalPoints_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨⟨γ, rfl⟩, h⟩
    exact ⟨γ, (V.rationalEmbedding_mem_besselGroup_iff Y γ).1 h, rfl⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨⟨γ, rfl⟩, (V.rationalEmbedding_mem_besselGroup_iff Y γ).2 h⟩

/-- The rational points of the adelic Bessel group form a discrete subgroup of `G(s)`, as `Γ_V`
does. -/
instance discreteTopology_besselRationalPoints : DiscreteTopology (V.besselRationalPoints Y) :=
  DiscreteTopology.of_subset V.discreteTopology_rationalPoints
    (V.besselRationalPoints_le_rationalPoints Y)

end TauCeti.FramedHermitianSpace

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The adelic Bessel group of a graded hermitian space

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E`, with adelic unitary
group `G(s) = G_∞(s) × G_f`, and `Y` a grading of `J` by `(X, m, N, c)` (`Matrix.Grading`). An
element `g ∈ G(s)` is read in rational coordinates as `x g x⁻¹`, an isometry of `J` over the
infinite and over the finite adeles, and then in the coordinates of `Y`. This file defines the
**adelic Bessel group** `R(𝔸) ⊆ G(s)` (`TauCeti.FramedHermitianSpace.besselGroup`), the `g` whose
graded rational coordinates lie in the Bessel group `TauCeti.gradedBesselGroup` of the graded Gram
matrix at the infinite and at the finite places, and its **rational points** `R(E) = Γ_V ∩ R(𝔸)`
(`TauCeti.FramedHermitianSpace.ratBessel`).

## Main results

* `TauCeti.FramedHermitianSpace.rationalEmbedding_mem_besselGroup_iff`,
  `TauCeti.FramedHermitianSpace.mem_ratBessel_iff`: `x⁻¹ γ x ∈ R(𝔸)` exactly when `γ`, read in the
  grading, lies in the Bessel group over `E`; so `R(E)` is the image of that group.
* `TauCeti.FramedHermitianSpace.isClosed_besselGroup`: `R(𝔸)` is closed in `G(s)`, and
  `TauCeti.FramedHermitianSpace.discreteTopology_ratBessel`: `R(E)` is discrete, as `Γ_V` is.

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

namespace Matrix.Grading

variable {R ι X : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {m : ℕ} {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-- An isometry of `J` read in the coordinates of a grading `Y` of `J`: reindexing along the
identification of the index set with `X ⊕ Fin m` carries `U(J)` to the unitary group of the
graded Gram matrix. -/
def unitaryGroupHom : unitaryGroupOf J →* unitaryGroupOf (gradedGram X m N) :=
  ((Y.indexEquiv.reindexGL R).toMonoidHom.comp (unitaryGroupOf J).subtype).codRestrict _
    fun g ↦ by
      rw [← Y.submatrix_gram]
      exact Equiv.reindexGL_mem_unitaryGroupOf_iff.mpr g.property

/-- The matrix of `g` in the coordinates of the grading. -/
@[simp]
theorem coe_unitaryGroupHom (g : unitaryGroupOf J) :
    ((Y.unitaryGroupHom g : GL (X ⊕ Fin m) R) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R) =
      ((g : GL ι R) : Matrix ι ι R).submatrix Y.indexEquiv.symm Y.indexEquiv.symm :=
  Equiv.coe_reindexGL _ _ _

end Matrix.Grading

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The **graded coordinates at the infinite places**: `g ↦ x_∞ g_∞ x_∞⁻¹`, an isometry of `J`
over `E_∞` since the frame pulls `J` back to `diag(s)`, read in the grading `Y`. -/
def infiniteGradedCoords :
    adelicUnitaryGroup E s →*
      unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) :=
  (Y.map (algebraMap E (InfiniteAdeleRing E))).unitaryGroupHom.comp
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_fst).symm.toMonoidHom.comp
      (adelicUnitaryGroup.infinitePart E s))

/-- The **graded coordinates at the finite places**: `g ↦ x_f g_f x_f⁻¹`, an isometry of `J`
over `𝔸_f` since the frame pulls `J` back to `1_n`, read in the grading `Y`. -/
def finiteGradedCoords :
    adelicUnitaryGroup E s →* unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)) :=
  (Y.map (algebraMap E 𝔸ᶠ[E])).unitaryGroupHom.comp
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
  simp [infiniteGradedCoords, adelicUnitaryGroup.coe_infinitePart]

/-- The finite graded coordinates of `g` are the matrix `x_f g_f x_f⁻¹` read in the grading. -/
@[simp]
theorem coe_finiteGradedCoords (g : adelicUnitaryGroup E s) :
    ((V.finiteGradedCoords Y g : GL (X ⊕ Fin m) 𝔸ᶠ[E]) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E]) =
      ((V.frame.2 * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 * V.frame.2⁻¹ :
        GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).submatrix Y.indexEquiv.symm Y.indexEquiv.symm := by
  simp [finiteGradedCoords, adelicUnitaryGroup.coe_finitePart]

/-- The **adelic Bessel group** `R(𝔸)` of the grading `Y`: the `g ∈ G(s)` whose rational
coordinates `x g x⁻¹`, read in the grading, lie in the Bessel group of the graded Gram matrix at
the infinite and at the finite places. -/
def besselGroup : Subgroup (adelicUnitaryGroup E s) :=
  (gradedBesselGroup X m _).comap (V.infiniteGradedCoords Y) ⊓
    (gradedBesselGroup X m _).comap (V.finiteGradedCoords Y)

/-- The **rational points** `R(E) = Γ_V ∩ R(𝔸)` of the adelic Bessel group. -/
def ratBessel : Subgroup (adelicUnitaryGroup E s) :=
  V.rationalPoints ⊓ V.besselGroup Y

omit [NumberField E] [IsCMField E] in
/-- An entry of the image of a matrix under an injective ring map is the corresponding entry of
`1` exactly when the entry of the matrix is. -/
private theorem map_eq_one_apply_iff {κ S : Type*} [DecidableEq κ] [Ring S] [Nontrivial S]
    (f : E →+* S) (a : E) (i j : κ) :
    f a = (1 : Matrix κ κ S) i j ↔ a = (1 : Matrix κ κ E) i j := by
  have h : (1 : Matrix κ κ S) i j = f ((1 : Matrix κ κ E) i j) := by
    rw [← Matrix.map_apply (f := f), Matrix.map_one f (map_zero f) (map_one f)]
  rw [h, f.injective.eq_iff]

/-- A rational point `x⁻¹ γ x` lies in the adelic Bessel group exactly when `γ`, read in the
grading, lies in the Bessel group of the graded Gram matrix over `E`: the rational coordinates of
`x⁻¹ γ x` are `γ`, and `E` embeds in the infinite and in the finite adeles. -/
theorem rationalEmbedding_mem_besselGroup_iff (γ : unitaryGroupOf V.gram) :
    V.rationalEmbedding γ ∈ V.besselGroup Y ↔ Y.unitaryGroupHom γ ∈ gradedBesselGroup X m N := by
  simp only [besselGroup, Subgroup.mem_inf, Subgroup.mem_comap, mem_gradedBesselGroup_iff,
    coe_infiniteGradedCoords, coe_finiteGradedCoords, Grading.coe_unitaryGroupHom,
    coe_rationalEmbedding, submatrix_apply, mul_assoc, mul_inv_cancel, mul_one,
    mul_inv_cancel_left, GeneralLinearGroup.map_apply,
    map_eq_one_apply_iff (algebraMap E (InfiniteAdeleRing E))]
  -- The infinite component decides; the finite component is then the image of `1`.
  refine ⟨And.left, fun h ↦ ⟨h, fun i b hb hib ↦ ?_⟩⟩
  rw [h i b hb hib, ← Matrix.map_apply (f := algebraMap E 𝔸ᶠ[E]),
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The rational points of the adelic Bessel group are the images `x⁻¹ γ x` of the isometries `γ`
of `J` over `E` that lie, read in the grading, in the Bessel group of the graded Gram matrix. -/
theorem mem_ratBessel_iff {g : adelicUnitaryGroup E s} :
    g ∈ V.ratBessel Y ↔
      ∃ γ, Y.unitaryGroupHom γ ∈ gradedBesselGroup X m N ∧ V.rationalEmbedding γ = g := by
  rw [ratBessel, Subgroup.mem_inf, rationalPoints_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨⟨γ, rfl⟩, h⟩
    exact ⟨γ, (V.rationalEmbedding_mem_besselGroup_iff Y γ).1 h, rfl⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨⟨γ, rfl⟩, (V.rationalEmbedding_mem_besselGroup_iff Y γ).2 h⟩

/-- The rational points of the adelic Bessel group form a discrete subgroup of `G(s)`, as `Γ_V`
does. -/
instance discreteTopology_ratBessel : DiscreteTopology (V.ratBessel Y) :=
  DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion inf_le_left)
    (continuous_subtypeVal.subtype_mk _) (Subgroup.inclusion_injective _)

/-- The graded coordinates at the infinite places are continuous: they are a conjugation followed
by a reindexing. -/
theorem continuous_infiniteGradedCoords : Continuous (V.infiniteGradedCoords Y) := by
  refine continuous_induced_rng.2 ((Equiv.continuous_reindexGL (e := Y.indexEquiv)).comp
    (f := fun g : adelicUnitaryGroup E s ↦
      V.frame.1 * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 * V.frame.1⁻¹)
    ((continuous_const.mul (continuous_fst.comp continuous_subtypeVal)).mul
      continuous_const) |>.congr fun g ↦ Units.ext ?_)
  simp only [Function.comp_apply, coe_infiniteGradedCoords, MonoidHom.coe_ofClass,
    Equiv.coe_reindexGL]

/-- The graded coordinates at the finite places are continuous. -/
theorem continuous_finiteGradedCoords : Continuous (V.finiteGradedCoords Y) := by
  refine continuous_induced_rng.2 ((Equiv.continuous_reindexGL (e := Y.indexEquiv)).comp
    (f := fun g : adelicUnitaryGroup E s ↦
      V.frame.2 * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 * V.frame.2⁻¹)
    ((continuous_const.mul (continuous_snd.comp continuous_subtypeVal)).mul
      continuous_const) |>.congr fun g ↦ Units.ext ?_)
  simp only [Function.comp_apply, coe_finiteGradedCoords, MonoidHom.coe_ofClass,
    Equiv.coe_reindexGL]

/-- The adelic Bessel group is closed in `G(s)`: it is the preimage of the closed Bessel groups of
the graded Gram matrix under the continuous graded coordinates. -/
theorem isClosed_besselGroup : IsClosed (V.besselGroup Y : Set (adelicUnitaryGroup E s)) :=
  (isClosed_gradedBesselGroup.preimage (V.continuous_infiniteGradedCoords Y)).inter
    (isClosed_gradedBesselGroup.preimage (V.continuous_finiteGradedCoords Y))

end TauCeti.FramedHermitianSpace

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel
public import TauCeti.NumberTheory.Bianchi.Basic

/-!
# The stabilizer of the cusp `∞` in a Bianchi group

For a field `F` embedded in `ℂ` by `ι`, the Bianchi group `bianchi F ι` is the image of
`SL(2, 𝓞 F)` in `PSL(2, ℂ)`. The upper-triangular matrices of `SL(2, 𝓞 F)` form the standard Borel
subgroup `SL2Borel (𝓞 F)`, and their image in `bianchi F ι` is the subgroup `bianchiBorel F ι`,
the stabilizer of the cusp `∞` in the boundary action of `PSL(2, ℂ)` on `ℙ¹(ℂ)`.

An upper-triangular matrix `A = (a b; 0 a⁻¹)` acts on the finite boundary coordinate `w` by the
Möbius transformation `w ↦ (a w + b) / a⁻¹ = a (a w + b)`, which is
`bianchiBoundaryAction F ι A w`. Writing `u = ι a` and `β = ι (a b)` gives the normal form
`w ↦ u² w + β` with `u ∈ (𝓞 F)ˣ` and `β ∈ 𝓞 F`, the form in which the stabilizer is used for
the Bianchi domains.

The kernel of the diagonal map `SL2Borel (𝓞 F) →* (𝓞 F)ˣ` consists of the upper transvections
`[[1, b], [0, 1]]`; its image `bianchiTranslationSubgroup F ι` is the translation subgroup of the
stabilizer, and the map `b ↦ bianchiMap F ι (SL2Borel.mk 1 b)` identifies it with the additive
group `𝓞 F`.

## Main results

* `TauCeti.bianchiBorel`: the Borel subgroup (stabilizer of `∞`) of `bianchi F ι`.
* `TauCeti.mem_bianchiBorel_iff`: its elements are exactly the classes of upper-triangular
  integral matrices.
* `TauCeti.bianchiBorel_le_bianchi`: it is a subgroup of `bianchi F ι`.
* `TauCeti.bianchiBoundaryAction`, `TauCeti.bianchiBoundaryAction_mk`,
  `TauCeti.bianchiBoundaryAction_mk_one`: the action on the boundary coordinate.
* `TauCeti.bianchiBorel_action_form`: every upper-triangular integral matrix acts as
  `w ↦ u² w + β` for some `u : (𝓞 F)ˣ` and `β : 𝓞 F`.
* `TauCeti.bianchiTranslationSubgroup`: the translation subgroup of the stabilizer.
* `TauCeti.bianchiTranslationSubgroup_equiv`: its canonical equivalence with the additive group
  `𝓞 F`.

## References

* J. Elstrodt, F. Grunewald and J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer
  Monographs in Mathematics, 1998, Chapter 7.
-/

public section

noncomputable section

open Matrix NumberField
open scoped MatrixGroups

namespace TauCeti

variable (F : Type*) [Field F] (ι : F →+* ℂ)

/-- The `(i, j)` entry of an upper-triangular integral special linear matrix. -/
def sl2BorelEntry (A : SL2Borel (𝓞 F)) (i j : Fin 2) : 𝓞 F :=
  ((A : SL(2, 𝓞 F)) : Matrix (Fin 2) (Fin 2) (𝓞 F)) i j

private theorem sl2BorelEntry_mk (a : (𝓞 F)ˣ) (b : 𝓞 F) (i j : Fin 2) :
    sl2BorelEntry F (SL2Borel.mk a b) i j =
      (!![(a : 𝓞 F), b; 0, ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F)] : Matrix (Fin 2) (Fin 2) (𝓞 F)) i j := by
  simp [sl2BorelEntry, SL2Borel.coe_mk]

private theorem sl2BorelEntry_mk_zero_zero (a : (𝓞 F)ˣ) (b : 𝓞 F) :
    sl2BorelEntry F (SL2Borel.mk a b) 0 0 = (a : 𝓞 F) := by
  rw [sl2BorelEntry_mk]
  simp

private theorem sl2BorelEntry_mk_zero_one (a : (𝓞 F)ˣ) (b : 𝓞 F) :
    sl2BorelEntry F (SL2Borel.mk a b) 0 1 = b := by
  rw [sl2BorelEntry_mk]
  simp

private theorem sl2BorelEntry_mul_det (A : SL2Borel (𝓞 F)) :
    sl2BorelEntry F A 0 0 * sl2BorelEntry F A 1 1 = 1 := by
  have h := (A : SL(2, 𝓞 F)).property
  have h10 : sl2BorelEntry F A 1 0 = 0 := by
    rw [sl2BorelEntry]
    exact SL2Borel.apply_one_zero A
  rw [Matrix.det_fin_two] at h
  simpa [sl2BorelEntry, h10] using h

/-- The Borel subgroup of the Bianchi group `bianchi F ι`: the image of the upper-triangular
subgroup `SL2Borel (𝓞 F)` of `SL(2, 𝓞 F)`. In the boundary action on `ℙ¹(ℂ)`, it is the
stabilizer of the cusp `∞`. -/
noncomputable def bianchiBorel : Subgroup PSL(2, ℂ) :=
  (SL2Borel (𝓞 F)).map (bianchiMap F ι)

/-- The Borel subgroup is the image of the upper-triangular integral special linear matrices. -/
theorem bianchiBorel_def : bianchiBorel F ι = (SL2Borel (𝓞 F)).map (bianchiMap F ι) :=
  (rfl)

/-- A class lies in the Borel subgroup exactly when it is represented by an upper-triangular
integral matrix. -/
theorem mem_bianchiBorel_iff {g : PSL(2, ℂ)} :
    g ∈ bianchiBorel F ι ↔ ∃ A : SL2Borel (𝓞 F), bianchiMap F ι A = g := by
  rw [bianchiBorel_def, Subgroup.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨A, hA⟩, rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A, A.property, rfl⟩

/-- A class lies in the Borel subgroup exactly when it is represented by an integral matrix
with vanishing lower-left entry, the matrix condition for fixing the cusp `∞`. -/
theorem mem_bianchiBorel_iff_exists_apply_one_zero_eq_zero {g : PSL(2, ℂ)} :
    g ∈ bianchiBorel F ι ↔
      ∃ A : SL(2, 𝓞 F), (A : Matrix (Fin 2) (Fin 2) (𝓞 F)) 1 0 = 0 ∧
        bianchiMap F ι A = g := by
  rw [mem_bianchiBorel_iff]
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A, SL2Borel.apply_one_zero A, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨A, SL2Borel.mem_iff.mpr hA⟩, rfl⟩

/-- The Borel subgroup is a subgroup of the Bianchi group. -/
theorem bianchiBorel_le_bianchi : bianchiBorel F ι ≤ bianchi F ι := by
  intro g hg
  obtain ⟨A, rfl⟩ := (mem_bianchiBorel_iff F ι).mp hg
  exact (mem_bianchi_iff F ι).mpr ⟨A, rfl⟩

/-- The action of an upper-triangular integral matrix on the finite boundary coordinate `w`:
the Möbius transformation `w ↦ (a w + b) / d` of its image in `SL(2, ℂ)`, written as
`w ↦ a (a w + b)` with `a = A 0 0` and `b = A 0 1` using `a * d = 1`. -/
noncomputable def bianchiBoundaryAction (A : SL2Borel (𝓞 F)) (w : ℂ) : ℂ :=
  ι (sl2BorelEntry F A 0 0) *
    (ι (sl2BorelEntry F A 0 0) * w + ι (sl2BorelEntry F A 0 1))

/-- The boundary action of `SL2Borel.mk a b` is `w ↦ a (a w + b)`. -/
@[simp]
theorem bianchiBoundaryAction_mk (a : (𝓞 F)ˣ) (b : 𝓞 F) (w : ℂ) :
    bianchiBoundaryAction F ι (SL2Borel.mk a b) w =
      ι (a : 𝓞 F) * (ι (a : 𝓞 F) * w + ι b) := by
  simp only [bianchiBoundaryAction, sl2BorelEntry_mk_zero_zero,
    sl2BorelEntry_mk_zero_one]

/-- The boundary action of a translation `[[1, b], [0, 1]]` is `w ↦ w + b`. -/
@[simp]
theorem bianchiBoundaryAction_mk_one (b : 𝓞 F) (w : ℂ) :
    bianchiBoundaryAction F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) b) w = w + ι b := by
  rw [bianchiBoundaryAction_mk]
  simp

/-- The boundary action of an upper-triangular matrix is its Möbius transformation
`w ↦ (a w + b) / d` on the finite boundary coordinate. -/
theorem bianchiBoundaryAction_eq_mobius (A : SL2Borel (𝓞 F)) (w : ℂ) :
    bianchiBoundaryAction F ι A w =
      (ι (sl2BorelEntry F A 0 0) * w + ι (sl2BorelEntry F A 0 1)) /
        ι (sl2BorelEntry F A 1 1) := by
  have hdet := sl2BorelEntry_mul_det F A
  have hι : ι (sl2BorelEntry F A 1 1) = (ι (sl2BorelEntry F A 0 0))⁻¹ := by
    have hmul : ι (sl2BorelEntry F A 0 0) * ι (sl2BorelEntry F A 1 1) = 1 := by
      simpa only [map_mul, map_one] using congrArg (fun x : 𝓞 F => ι x) hdet
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hne : ι (sl2BorelEntry F A 0 0) ≠ 0 := by
    intro hzero
    have h : ι (sl2BorelEntry F A 0 0) * ι (sl2BorelEntry F A 1 1) = 1 := by
      simpa only [map_mul, map_one] using congrArg (fun x : 𝓞 F => ι x) hdet
    rw [hzero, zero_mul] at h
    exact zero_ne_one h
  have hne' : ι (sl2BorelEntry F A 1 1) ≠ 0 := by
    rw [hι]
    exact inv_ne_zero hne
  rw [bianchiBoundaryAction, hι]
  field_simp [hne, hne']

/-- Every upper-triangular integral matrix acts on the boundary by `w ↦ u² w + β` with
`u : (𝓞 F)ˣ` and `β : 𝓞 F`. The unit is the diagonal entry and `β = a b`. -/
theorem bianchiBorel_action_form (A : SL2Borel (𝓞 F)) :
    ∃ u : (𝓞 F)ˣ, ∃ b : 𝓞 F, ∀ w : ℂ,
      bianchiBoundaryAction F ι A w = ι (u : 𝓞 F) ^ 2 * w + ι b := by
  refine ⟨SL2Borel.diag A, (SL2Borel.diag A : 𝓞 F) * SL2Borel.upperRight A, fun w ↦ ?_⟩
  conv_lhs => rw [← SL2Borel.mk_diag_upperRight A]
  rw [bianchiBoundaryAction_mk]
  simp only [SL2Borel.diag_val, SL2Borel.upperRight_apply, map_mul]
  ring

/-- Every element of the Borel subgroup is an upper-triangular integral matrix acting on the
boundary coordinate by `w ↦ u² w + β` with `u : (𝓞 F)ˣ` and `β : 𝓞 F`. -/
theorem bianchiBorel_action {g : PSL(2, ℂ)} (hg : g ∈ bianchiBorel F ι) :
    ∃ A : SL2Borel (𝓞 F), bianchiMap F ι A = g ∧
      ∃ u : (𝓞 F)ˣ, ∃ b : 𝓞 F, ∀ w : ℂ,
        bianchiBoundaryAction F ι A w = ι (u : 𝓞 F) ^ 2 * w + ι b := by
  obtain ⟨A, rfl⟩ := (mem_bianchiBorel_iff F ι).mp hg
  exact ⟨A, rfl, bianchiBorel_action_form F ι A⟩

/-- The translation subgroup of the Borel subgroup: the image of the upper transvections
`[[1, b], [0, 1]]` with `b ∈ 𝓞 F`. -/
noncomputable def bianchiTranslationSubgroup : Subgroup PSL(2, ℂ) :=
  (SL2Borel.diag (R := 𝓞 F)).ker.map
    ((bianchiMap F ι).comp (SL2Borel (𝓞 F)).subtype)

/-- The translation subgroup is the image of the kernel of the diagonal map. -/
theorem bianchiTranslationSubgroup_def :
    bianchiTranslationSubgroup F ι =
      (SL2Borel.diag (R := 𝓞 F)).ker.map
        ((bianchiMap F ι).comp (SL2Borel (𝓞 F)).subtype) :=
  (rfl)

/-- The translation subgroup consists of the classes of the upper transvections
`SL2Borel.mk 1 b`. -/
theorem mem_bianchiTranslationSubgroup_iff {g : PSL(2, ℂ)} :
    g ∈ bianchiTranslationSubgroup F ι ↔
      ∃ b : 𝓞 F, bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) b) = g := by
  rw [bianchiTranslationSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hdiag : SL2Borel.diag A = 1 := by
      simpa only [MonoidHom.mem_ker] using hA
    refine ⟨SL2Borel.upperRight A, ?_⟩
    change bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) (SL2Borel.upperRight A)) =
      bianchiMap F ι A
    conv_rhs => rw [← SL2Borel.mk_diag_upperRight A]
    rw [hdiag]
  · rintro ⟨b, rfl⟩
    exact ⟨SL2Borel.mk (1 : (𝓞 F)ˣ) b, by simp [MonoidHom.mem_ker], rfl⟩

/-- The translation subgroup is contained in the Borel subgroup. -/
theorem bianchiTranslationSubgroup_le_bianchiBorel :
    bianchiTranslationSubgroup F ι ≤ bianchiBorel F ι := by
  intro g hg
  obtain ⟨b, rfl⟩ := (mem_bianchiTranslationSubgroup_iff F ι).mp hg
  exact (mem_bianchiBorel_iff F ι).mpr ⟨SL2Borel.mk (1 : (𝓞 F)ˣ) b, rfl⟩

/-- The multiplication law for upper transvections: `b ↦ [[1, b], [0, 1]]` is additive. -/
theorem bianchiMap_mk_one_add (b c : 𝓞 F) :
    bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) (b + c)) =
      bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) b) *
        bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) c) := by
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2Borel.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Upper transvections over `𝓞 F` map injectively into `PSL(2, ℂ)`. -/
theorem bianchiMap_mk_one_injective :
    Function.Injective (fun b : 𝓞 F =>
      bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) b)) := by
  intro b c hbc
  dsimp only at hbc
  have hmem : ((SL2Borel.mk (1 : (𝓞 F)ˣ) b *
      (SL2Borel.mk (1 : (𝓞 F)ˣ) c)⁻¹ : SL2Borel (𝓞 F)) : SL(2, 𝓞 F)) ∈
      (bianchiMap F ι).ker := by
    rw [MonoidHom.mem_ker]
    change (bianchiMap F ι) ((SL2Borel.mk (1 : (𝓞 F)ˣ) b : SL(2, 𝓞 F)) *
      (SL2Borel.mk (1 : (𝓞 F)ˣ) c : SL(2, 𝓞 F))⁻¹) = 1
    rw [map_mul, map_inv, hbc, mul_inv_cancel]
  rw [ker_bianchiMap] at hmem
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | hneg
  · have h := congrArg (fun A : SL(2, 𝓞 F) =>
      (A : Matrix (Fin 2) (Fin 2) (𝓞 F)) 0 1) h1
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      SL2Borel.coe_mk, Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  · have h := congrArg (fun A : SL(2, 𝓞 F) =>
      (A : Matrix (Fin 2) (Fin 2) (𝓞 F)) 0 1) hneg
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      SL2Borel.coe_mk, Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h

/-- The additive group `𝓞 F` acts by translations on the Borel subgroup: `b ↦ [[1, b], [0, 1]]`. -/
def bianchiTranslationHom : Multiplicative (𝓞 F) →* bianchiTranslationSubgroup F ι where
  toFun b :=
    ⟨bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) b.toAdd),
      (mem_bianchiTranslationSubgroup_iff F ι).mpr ⟨b.toAdd, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    have hzero : (1 : Multiplicative (𝓞 F)).toAdd = 0 := rfl
    rw [hzero]
    change (bianchiMap F ι) ((SL2Borel.mk (1 : (𝓞 F)ˣ) (0 : 𝓞 F) :
      SL2Borel (𝓞 F)) : SL(2, 𝓞 F)) = 1
    have hmk : (SL2Borel.mk (1 : (𝓞 F)ˣ) (0 : 𝓞 F) : SL(2, 𝓞 F)) = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SL2Borel.coe_mk]
    rw [hmk, map_one]
  map_mul' b c := by
    apply Subtype.ext
    change bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) (b * c).toAdd) =
      bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) b.toAdd) *
        bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) c.toAdd)
    rw [toAdd_mul]
    exact bianchiMap_mk_one_add F ι b.toAdd c.toAdd

/-- The translation subgroup is canonically isomorphic to the additive group `𝓞 F`. -/
noncomputable def bianchiTranslationSubgroup_equiv :
    Multiplicative (𝓞 F) ≃* bianchiTranslationSubgroup F ι :=
  MulEquiv.ofBijective (bianchiTranslationHom F ι) ⟨by
    intro b c hbc
    have hbc' : bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) b.toAdd) =
        bianchiMap F ι (SL2Borel.mk (1 : (𝓞 F)ˣ) c.toAdd) := by
      simpa [bianchiTranslationHom] using congrArg Subtype.val hbc
    exact congrArg Multiplicative.ofAdd (bianchiMap_mk_one_injective F ι hbc'), by
    intro g
    obtain ⟨b, hb⟩ := (mem_bianchiTranslationSubgroup_iff F ι).mp g.property
    exact ⟨Multiplicative.ofAdd b, Subtype.ext hb⟩⟩

end TauCeti

end

end

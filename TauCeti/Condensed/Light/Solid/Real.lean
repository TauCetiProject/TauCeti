/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Reflection
public import TauCeti.Condensed.Light.Solid.Basic
public import TauCeti.Condensed.Light.TopologicalModule

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# The light solidification of the real line vanishes

Every morphism from the light condensed module of a real topological vector space `E` to a light
solid module is zero (`TauCeti.lightCondModOfTop_hom_eq_zero`). Hence the light solidification of
`E` is zero, and `E` is not light solid unless it is trivial. For `E = ℝ` over `ℤ` this says that
the solidification of the topological group `ℝ` is `0`; in particular `ℝ` is not solid.

The proof uses the double null sequence `b n m = 1 / (m + 1)` for `n ≤ m`, and `0` otherwise.
Each column `b · m` sums to `1`, but the tail sums `∑_{k ≥ n} b k m` do not tend to `0`
uniformly in `m`, so they do not form a null family in `E`. In a solid module `M` the image of
`b • v` under `f : E ⟶ M` has a unique family `x` of tail sums. Its difference in `m` is the image
of the null family `t n m = -n / ((m + 1) (m + 2))` (for `n ≤ m + 1`), which vanishes at `n = 0`.
So `x 0` is a null sequence in `m` fixed by the shift, hence zero; but `x 0 0 = f v`.

The null-sequence criterion for solidity is that of Rodríguez Camargo, *Notes on Solid Geometry*,
Definition 3.2.1.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory CartesianMonoidalCategory LightCondensed
  LightCondMod LightProfinite Opposite Filter Topology OnePoint

namespace TauCeti

/-! ### The double null sequence -/

/-- The double null sequence `b n m = 1 / (m + 1)` for `n ≤ m`, and `0` otherwise. -/
private noncomputable def blockCoeff (n m : ℕ) : ℝ := if n ≤ m then ((m : ℝ) + 1)⁻¹ else 0

/-- The tail sums in `n` of the difference in `m` of `blockCoeff`. -/
private noncomputable def tailCoeff (n m : ℕ) : ℝ :=
  if n ≤ m + 1 then -((n : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) else 0

/-- The difference in `m` of `blockCoeff` is the difference in `n` of `tailCoeff`. -/
private lemma blockCoeff_sub_blockCoeff_succ (n m : ℕ) :
    blockCoeff n m - blockCoeff n (m + 1) = tailCoeff n m - tailCoeff (n + 1) m := by
  unfold blockCoeff tailCoeff
  rcases lt_trichotomy n (m + 1) with h | rfl | h
  · simp only [show n ≤ m by omega, show n ≤ m + 1 by omega, show n + 1 ≤ m + 1 by omega,
      ↓reduceIte]
    push_cast
    field_simp
    ring
  · simp only [show ¬ m + 1 ≤ m by omega, show m + 1 ≤ m + 1 by omega,
      show ¬ m + 1 + 1 ≤ m + 1 by omega, ↓reduceIte]
    push_cast
    field_simp
    ring
  · simp only [show ¬ n ≤ m by omega, show ¬ n ≤ m + 1 by omega,
      show ¬ n + 1 ≤ m + 1 by omega, ↓reduceIte, sub_zero]

private lemma abs_blockCoeff_le (n m : ℕ) :
    |blockCoeff n m| ≤ ((n : ℝ) + 1)⁻¹ ∧ |blockCoeff n m| ≤ ((m : ℝ) + 1)⁻¹ := by
  unfold blockCoeff
  split_ifs with h
  · rw [abs_of_pos (by positivity)]
    exact ⟨inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1), le_rfl⟩
  · simp only [abs_zero]
    exact ⟨by positivity, by positivity⟩

private lemma abs_tailCoeff_le (n m : ℕ) :
    |tailCoeff n m| ≤ ((n : ℝ) + 1)⁻¹ ∧ |tailCoeff n m| ≤ ((m : ℝ) + 1)⁻¹ := by
  unfold tailCoeff
  split_ifs with h
  · have hn : (n : ℝ) ≤ m + 1 := by exact_mod_cast h
    rw [abs_neg, abs_of_nonneg (by positivity)]
    constructor
    · rw [div_le_iff₀ (by positivity)]
      calc (n : ℝ) = ((n : ℝ) + 1)⁻¹ * (n * (n + 1)) := by field_simp
        _ ≤ ((n : ℝ) + 1)⁻¹ * ((m + 1) * (m + 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      calc (n : ℝ) ≤ m + 2 := by linarith
        _ = ((m : ℝ) + 1)⁻¹ * ((m + 1) * (m + 2)) := by field_simp
  · simp only [abs_zero]
    exact ⟨by positivity, by positivity⟩

/-- The decay rate `1 / (n + 1)` on the convergent sequence, vanishing at infinity. -/
private noncomputable def decay (x : OnePoint ℕ) : ℝ := x.elim 0 fun n ↦ ((n : ℝ) + 1)⁻¹

private lemma decay_coe (n : ℕ) : decay n = ((n : ℝ) + 1)⁻¹ := by
  rfl

private lemma decay_infty : decay ∞ = 0 := by
  rfl

private lemma continuous_decay : Continuous decay := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact, cocompact_eq_cofinite,
    Nat.cofinite_eq_atTop]
  refine ⟨?_, continuous_of_discreteTopology⟩
  simpa only [decay_coe, decay_infty, one_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- A double sequence extended by zero to the product of two convergent sequences. -/
private noncomputable def nullExt (F : ℕ → ℕ → ℝ) (p : OnePoint ℕ × OnePoint ℕ) : ℝ :=
  p.1.elim 0 fun n ↦ p.2.elim 0 (F n)

/-- A double sequence decaying like `1 / (n + 1)` and `1 / (m + 1)` extends continuously by zero
to the product of two convergent sequences. -/
private lemma continuous_nullExt (F : ℕ → ℕ → ℝ)
    (hF : ∀ n m, |F n m| ≤ ((n : ℝ) + 1)⁻¹ ∧ |F n m| ≤ ((m : ℝ) + 1)⁻¹) :
    Continuous (nullExt F) := by
  have hle (p : OnePoint ℕ × OnePoint ℕ) :
      ‖nullExt F p‖ ≤ decay p.1 ∧ ‖nullExt F p‖ ≤ decay p.2 := by
    obtain ⟨x, y⟩ := p
    induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
      simp [nullExt, decay_coe, decay_infty, hF, Real.norm_eq_abs, Nat.cast_add_one_pos,
        le_of_lt]
  refine continuous_iff_continuousAt.mpr fun ⟨x, y⟩ ↦ ?_
  induction x using OnePoint.rec with
  | infty =>
    have h : Tendsto (fun p : OnePoint ℕ × OnePoint ℕ ↦ decay p.1) (𝓝 (∞, y)) (𝓝 (decay ∞)) :=
      (continuous_decay.comp continuous_fst).tendsto _
    rw [decay_infty] at h
    exact squeeze_zero_norm (fun p ↦ (hle p).1) h
  | coe n =>
    induction y using OnePoint.rec with
    | infty =>
      have h : Tendsto (fun p : OnePoint ℕ × OnePoint ℕ ↦ decay p.2) (𝓝 (↑n, ∞))
          (𝓝 (decay ∞)) :=
        (continuous_decay.comp continuous_snd).tendsto _
      rw [decay_infty] at h
      exact squeeze_zero_norm (fun p ↦ (hle p).2) h
    | coe m =>
      have hopen (k : ℕ) : IsOpen ({(k : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
        simpa using OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({k} : Set ℕ))
      have h : IsOpen ({((n : OnePoint ℕ), (m : OnePoint ℕ))} : Set (OnePoint ℕ × OnePoint ℕ)) := by
        simpa using (hopen n).prod (hopen m)
      rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure _).mp h]
      exact tendsto_pure_nhds _ _

/-! ### Unique summability in sections -/

section Sections

variable {R : Type u} [CommRing R] {M : LightCondMod R}

/-- Restriction along a composite is the composite of restrictions. -/
private lemma map_map_apply {S T U : LightProfinite.{u}} (f : S ⟶ T) (g : T ⟶ U)
    (x : M.obj.obj (op U)) : M.obj.map f.op (M.obj.map g.op x) = M.obj.map (f ≫ g).op x := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- Restriction to infinity does not see the successor. -/
private lemma map_inftyPoint_map_natShift {S : LightProfinite.{u}}
    (x : M.obj.obj (op (liftedSequence ⊗ S))) :
    M.obj.map (inftyPoint ▷ S).op (M.obj.map (natShift ▷ S).op x) =
      M.obj.map (inftyPoint ▷ S).op x := by
  rw [map_map_apply, ← comp_whiskerRight, inftyPoint_comp_natShift]

/-- In a solid module, families of null sequences are determined by their differences. -/
private lemma eq_of_sub_map_natShift_eq (hM : IsLightSolid M) {S : LightProfinite.{u}}
    {x y : M.obj.obj (op (liftedSequence ⊗ S))} (hx : M.obj.map (inftyPoint ▷ S).op x = 0)
    (hy : M.obj.map (inftyPoint ▷ S).op y = 0)
    (h : x - M.obj.map (natShift ▷ S).op x = y - M.obj.map (natShift ▷ S).op y) : x = y := by
  obtain ⟨z, -, hz⟩ := (isLightSolid_iff_existsUnique M).mp hM S
    (y - M.obj.map (natShift ▷ S).op y) (by rw [map_sub, map_inftyPoint_map_natShift, hy, sub_zero])
  exact (hz x ⟨hx, h⟩).trans (hz y ⟨hy, rfl⟩).symm

/-- Restriction along the projection `* × * × S ⟶ S` is injective, since it has a section. -/
private lemma eq_zero_of_map_snd_snd {S : LightProfinite.{u}} {x : M.obj.obj (op S)}
    (h : M.obj.map (snd _ _ ≫ snd _ _ : LightProfinite.of PUnit.{u + 1} ⊗
      (LightProfinite.of PUnit.{u + 1} ⊗ S) ⟶ S).op x = 0) : x = 0 := by
  let t : S ⟶ LightProfinite.of PUnit.{u + 1} := CompHausLike.const _ PUnit.unit
  have := congrArg (M.obj.map (lift t (lift t (𝟙 S))).op) h
  rwa [map_map_apply, lift_snd_assoc, lift_snd, op_id, M.obj.map_id, map_zero] at this

end Sections

/-! ### Maps from real topological vector spaces into solid modules -/

section Vanishing

variable {R : Type u} [CommRing R] {E : Type u} [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul R E] [Module ℝ E] [ContinuousSMul ℝ E]

/-- The family `(n, m, s) ↦ F n m • v s` of double null sequences in `E`. -/
private noncomputable def doubleNullSection (F : ℕ → ℕ → ℝ)
    (hF : ∀ n m, |F n m| ≤ ((n : ℝ) + 1)⁻¹ ∧ |F n m| ≤ ((m : ℝ) + 1)⁻¹) {S : LightProfinite.{u}}
    (v : C(S, E)) :
    (lightCondModOfTop R E).obj.obj (op (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ S))) :=
  let C := liftedSequence.{u}
  let π₁ : C ⊗ (C ⊗ S) ⟶ C := fst _ _
  let π₂ : C ⊗ (C ⊗ S) ⟶ C := snd _ _ ≫ fst _ _
  let π₃ : C ⊗ (C ⊗ S) ⟶ S := snd _ _ ≫ snd _ _
  (lightCondModOfTopSectionsEquiv R E _).symm
    ⟨fun p ↦ nullExt F (liftedSequenceEquiv (π₁ p), liftedSequenceEquiv (π₂ p)) • v (π₃ p),
      ((continuous_nullExt F hF).comp
        ((liftedSequenceEquiv.continuous.comp (ConcreteCategory.hom π₁).continuous).prodMk
          (liftedSequenceEquiv.continuous.comp (ConcreteCategory.hom π₂).continuous))).smul
        (v.continuous.comp (ConcreteCategory.hom π₃).continuous)⟩

private lemma doubleNullSection_apply (F : ℕ → ℕ → ℝ)
    (hF : ∀ n m, |F n m| ≤ ((n : ℝ) + 1)⁻¹ ∧ |F n m| ≤ ((m : ℝ) + 1)⁻¹) {S : LightProfinite.{u}}
    (v : C(S, E)) (x y : liftedSequence.{u}) (s : S) :
    lightCondModOfTopSectionsEquiv R E _ (doubleNullSection (R := R) F hF v)
        (prodMk x (prodMk y s)) =
      nullExt F (liftedSequenceEquiv x, liftedSequenceEquiv y) • v s := by
  rw [doubleNullSection, LinearEquiv.apply_symm_apply, ContinuousMap.coe_mk,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, fst_prodMk, snd_prodMk, fst_prodMk,
    snd_prodMk]

/-- The first point of the convergent sequence. -/
private noncomputable def pointZero : LightProfinite.of PUnit.{u + 1} ⟶ liftedSequence.{u} :=
  CompHausLike.const _ (sequencePoint 0)

/-- Restriction of a double family to its first row, keeping the second coordinate as the
null-sequence coordinate: `(m, *, s) ↦ (0, m, s)`. -/
private noncomputable def firstRow (S : LightProfinite.{u}) :
    liftedSequence.{u} ⊗ (LightProfinite.of PUnit.{u + 1} ⊗ S) ⟶
      liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ S) :=
  lift (CompHausLike.const _ (sequencePoint 0)) (lift (fst _ _) (snd _ _ ≫ snd _ _))

variable (F : ℕ → ℕ → ℝ)
  (hF : ∀ n m, |F n m| ≤ ((n : ℝ) + 1)⁻¹ ∧ |F n m| ≤ ((m : ℝ) + 1)⁻¹) {S : LightProfinite.{u}}
  (v : C(S, E))

/-- The double family vanishes at `n = ∞`. -/
private lemma doubleNullSection_map_inftyPoint :
    (lightCondModOfTop R E).obj.map (inftyPoint ▷ (liftedSequence ⊗ S)).op
      (doubleNullSection (R := R) F hF v) = 0 := by
  apply (lightCondModOfTopSectionsEquiv R E _).injective
  refine ContinuousMap.ext fun p ↦ ?_
  induction p using prodMk_induction with | h a p
  induction p using prodMk_induction with | h m s
  rw [lightCondModOfTopSectionsEquiv_map_apply, whiskerRight_prodMk, inftyPoint_apply,
    doubleNullSection_apply, map_zero, ContinuousMap.zero_apply]
  simp [nullExt]

/-- The double family vanishes at `m = ∞`. -/
private lemma doubleNullSection_map_whiskerLeft_inftyPoint :
    (lightCondModOfTop R E).obj.map (liftedSequence ◁ (inftyPoint ▷ S)).op
      (doubleNullSection (R := R) F hF v) = 0 := by
  apply (lightCondModOfTopSectionsEquiv R E _).injective
  refine ContinuousMap.ext fun p ↦ ?_
  induction p using prodMk_induction with | h n p
  induction p using prodMk_induction with | h a s
  rw [lightCondModOfTopSectionsEquiv_map_apply, whiskerLeft_prodMk, whiskerRight_prodMk,
    inftyPoint_apply, doubleNullSection_apply, map_zero, ContinuousMap.zero_apply]
  induction n using liftedSequence_cases <;> simp [nullExt]

private lemma pointZero_apply (a : LightProfinite.of PUnit.{u + 1}) :
    pointZero.{u} a = sequencePoint 0 := by
  rfl

private lemma firstRow_prodMk (m : liftedSequence.{u}) (a : LightProfinite.of PUnit.{u + 1})
    (s : S) : firstRow S (prodMk m (prodMk a s)) = prodMk (sequencePoint 0) (prodMk m s) := by
  rw [firstRow, LightProfinite.lift_apply, LightProfinite.lift_apply, fst_prodMk,
    ConcreteCategory.comp_apply, snd_prodMk, snd_prodMk]
  rfl

variable (S) in
/-- The double family `blockCoeff • v`. -/
private noncomputable abbrev blockSection : (lightCondModOfTop R E).obj.obj
    (op (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ S))) :=
  doubleNullSection blockCoeff abs_blockCoeff_le v

/-- The double family `tailCoeff • v`. -/
private noncomputable abbrev tailSection : (lightCondModOfTop R E).obj.obj
    (op (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ S))) :=
  doubleNullSection tailCoeff abs_tailCoeff_le v

/-- The difference in `m` of `blockSection` is the difference in `n` of `tailSection`. -/
private lemma blockSection_sub_map_natShift :
    blockSection (R := R) S v - (lightCondModOfTop R E).obj.map
        (liftedSequence ◁ (natShift ▷ S)).op (blockSection (R := R) S v) =
      tailSection (R := R) v - (lightCondModOfTop R E).obj.map
        (natShift ▷ (liftedSequence ⊗ S)).op (tailSection (R := R) v) := by
  apply (lightCondModOfTopSectionsEquiv R E _).injective
  refine ContinuousMap.ext fun p ↦ ?_
  induction p using prodMk_induction with | h n p
  induction p using prodMk_induction with | h m s
  simp only [map_sub, ContinuousMap.sub_apply, lightCondModOfTopSectionsEquiv_map_apply,
    whiskerLeft_prodMk, whiskerRight_prodMk]
  induction n using liftedSequence_cases <;> induction m using liftedSequence_cases <;>
    simp only [natShift_apply_sequencePoint, natShift_apply_infty, blockSection, tailSection,
      doubleNullSection_apply, liftedSequenceEquiv_apply_point, liftedSequenceEquiv_apply_infty,
      nullExt, OnePoint.elim_some, OnePoint.elim_infty, ← sub_smul, sub_self,
      blockCoeff_sub_blockCoeff_succ]

/-- The first row of `tailSection` vanishes. -/
private lemma tailSection_map_firstRow :
    (lightCondModOfTop R E).obj.map (firstRow S).op (tailSection (R := R) v) = 0 := by
  apply (lightCondModOfTopSectionsEquiv R E _).injective
  refine ContinuousMap.ext fun p ↦ ?_
  induction p using prodMk_induction with | h m p
  induction p using prodMk_induction with | h a s
  rw [lightCondModOfTopSectionsEquiv_map_apply, firstRow_prodMk, tailSection,
    doubleNullSection_apply, map_zero, ContinuousMap.zero_apply]
  induction m using liftedSequence_cases <;> simp [nullExt, tailCoeff]

/-- The column `m = 0` of `blockSection` is `v` at `n = 0` and vanishes after a shift in `n`. -/
private lemma blockSection_map_pointZero :
    (lightCondModOfTop R E).obj.map (natShift ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S)).op
        ((lightCondModOfTop R E).obj.map (liftedSequence ◁ (pointZero ▷ S)).op
          (blockSection (R := R) S v)) = 0 ∧
      (lightCondModOfTop R E).obj.map (inftyPoint ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S)).op
        ((lightCondModOfTop R E).obj.map (liftedSequence ◁ (pointZero ▷ S)).op
          (blockSection (R := R) S v)) = 0 ∧
      (lightCondModOfTop R E).obj.map (pointZero ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S)).op
        ((lightCondModOfTop R E).obj.map (liftedSequence ◁ (pointZero ▷ S)).op
          (blockSection (R := R) S v)) =
        (lightCondModOfTop R E).obj.map (snd _ _ ≫ snd _ _).op
          ((lightCondModOfTopSectionsEquiv R E S).symm v) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply (lightCondModOfTopSectionsEquiv R E _).injective <;>
    refine ContinuousMap.ext fun p ↦ ?_ <;>
    induction p using prodMk_induction with | h n p <;>
    induction p using prodMk_induction with | h a s
  · rw [lightCondModOfTopSectionsEquiv_map_apply, lightCondModOfTopSectionsEquiv_map_apply,
      whiskerRight_prodMk, whiskerLeft_prodMk, whiskerRight_prodMk, pointZero_apply, map_zero,
      ContinuousMap.zero_apply]
    induction n using liftedSequence_cases
    · rw [natShift_apply_sequencePoint, blockSection, doubleNullSection_apply]
      simp [nullExt, blockCoeff]
    · rw [natShift_apply_infty, blockSection, doubleNullSection_apply]
      simp [nullExt]
  · rw [lightCondModOfTopSectionsEquiv_map_apply, lightCondModOfTopSectionsEquiv_map_apply,
      whiskerRight_prodMk, whiskerLeft_prodMk, whiskerRight_prodMk, pointZero_apply,
      inftyPoint_apply, map_zero, ContinuousMap.zero_apply, blockSection, doubleNullSection_apply]
    simp [nullExt]
  · rw [lightCondModOfTopSectionsEquiv_map_apply, lightCondModOfTopSectionsEquiv_map_apply,
      lightCondModOfTopSectionsEquiv_map_apply, whiskerRight_prodMk, whiskerLeft_prodMk,
      whiskerRight_prodMk, pointZero_apply, blockSection, doubleNullSection_apply,
      ConcreteCategory.comp_apply, snd_prodMk, snd_prodMk, LinearEquiv.apply_symm_apply]
    simp [nullExt, blockCoeff]

/-- The first row at `m = ∞` is the column `m = ∞` at `n = 0`. -/
private lemma inftyPoint_whiskerRight_comp_firstRow :
    inftyPoint ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S) ≫ firstRow S =
      pointZero ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S) ≫ liftedSequence ◁ (inftyPoint ▷ S) := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h a p
  induction p using prodMk_induction with | h b s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, whiskerRight_prodMk,
    firstRow_prodMk, whiskerRight_prodMk, whiskerLeft_prodMk, whiskerRight_prodMk,
    pointZero_apply]

/-- Taking the first row commutes with the shifts in `m`. -/
private lemma natShift_whiskerRight_comp_firstRow :
    natShift ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S) ≫ firstRow S =
      firstRow S ≫ liftedSequence ◁ (natShift ▷ S) := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h m p
  induction p using prodMk_induction with | h a s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, whiskerRight_prodMk,
    firstRow_prodMk, firstRow_prodMk, whiskerLeft_prodMk, whiskerRight_prodMk]

/-- The first point of the first row is the first point of the first column. -/
private lemma pointZero_whiskerRight_comp_firstRow :
    pointZero ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S) ≫ firstRow S =
      pointZero ▷ (LightProfinite.of PUnit.{u + 1} ⊗ S) ≫ liftedSequence ◁ (pointZero ▷ S) := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h a p
  induction p using prodMk_induction with | h b s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, whiskerRight_prodMk,
    firstRow_prodMk, whiskerLeft_prodMk, whiskerRight_prodMk, pointZero_apply]

/-- A map from the light condensed module of `E` to a solid module kills every section. -/
private lemma hom_app_eq_zero {M : LightCondMod R} (hM : IsLightSolid M)
    (f : lightCondModOfTop R E ⟶ M) (S : LightProfinite.{u}) (v : C(S, E)) :
    f.hom.app (op S) ((lightCondModOfTopSectionsEquiv R E S).symm v) = 0 := by
  -- Sum `blockSection` in `n` inside the solid module `M`.
  obtain ⟨X, ⟨hX₀, hX⟩, -⟩ := (isLightSolid_iff_existsUnique M).mp hM (liftedSequence ⊗ S)
    (f.hom.app _ (blockSection S v))
    (by rw [← hom_naturality_apply, doubleNullSection_map_inftyPoint, map_zero])
  -- Its difference in `m` is the image of `tailSection`.
  have h₁ : X - M.obj.map (liftedSequence ◁ (natShift ▷ S)).op X =
      f.hom.app _ (tailSection v) := by
    refine eq_of_sub_map_natShift_eq hM ?_ ?_ ?_
    · rw [map_sub, hX₀, map_map_apply, ← whisker_exchange, ← map_map_apply, hX₀, map_zero,
        sub_zero]
    · rw [← hom_naturality_apply, doubleNullSection_map_inftyPoint, map_zero]
    · calc _ = (X - M.obj.map (natShift ▷ _).op X) - M.obj.map (liftedSequence ◁ (natShift ▷ S)).op
              (X - M.obj.map (natShift ▷ _).op X) := by
            rw [map_sub, map_sub, map_map_apply, map_map_apply, whisker_exchange]
            abel
        _ = _ := by
          rw [hX, ← hom_naturality_apply, ← hom_naturality_apply, ← map_sub, ← map_sub,
            blockSection_sub_map_natShift]
  -- At `m = ∞` the sum vanishes.
  have h₂ : M.obj.map (liftedSequence ◁ (inftyPoint ▷ S)).op X = 0 := by
    refine eq_of_sub_map_natShift_eq hM ?_ (map_zero _) ?_
    · rw [map_map_apply, ← whisker_exchange, ← map_map_apply, hX₀, map_zero]
    · rw [map_zero, sub_zero, map_map_apply, ← whisker_exchange, ← map_map_apply, ← map_sub, hX,
        ← hom_naturality_apply, doubleNullSection_map_whiskerLeft_inftyPoint, map_zero]
  -- The first row is a null sequence in `m` fixed by the shift, hence zero.
  have h₃ : M.obj.map (firstRow S).op X = 0 := by
    refine eq_of_sub_map_natShift_eq hM ?_ (map_zero _) ?_
    · rw [map_map_apply, inftyPoint_whiskerRight_comp_firstRow, ← map_map_apply, h₂, map_zero]
    · rw [map_zero, sub_zero, map_map_apply, natShift_whiskerRight_comp_firstRow,
        ← map_map_apply, ← map_sub, h₁, ← hom_naturality_apply, tailSection_map_firstRow, map_zero]
  -- At `m = 0` the sum is the image of the column `m = 0` of `blockSection`.
  have h₄ : M.obj.map (liftedSequence ◁ (pointZero ▷ S)).op X =
      f.hom.app _ ((lightCondModOfTop R E).obj.map (liftedSequence ◁ (pointZero ▷ S)).op
        (blockSection S v)) := by
    refine eq_of_sub_map_natShift_eq hM ?_ ?_ ?_
    · rw [map_map_apply, ← whisker_exchange, ← map_map_apply, hX₀, map_zero]
    · rw [← hom_naturality_apply, (blockSection_map_pointZero v).2.1, map_zero]
    · rw [map_map_apply, ← whisker_exchange, ← map_map_apply, ← map_sub, hX,
        ← hom_naturality_apply, ← hom_naturality_apply,
        (blockSection_map_pointZero v).1, map_zero, sub_zero]
  -- Hence the image of `v`, pulled back to `* × * × S`, is the first point of the first row.
  refine eq_zero_of_map_snd_snd ?_
  rw [← hom_naturality_apply, ← (blockSection_map_pointZero v).2.2, hom_naturality_apply, ← h₄,
    map_map_apply, ← pointZero_whiskerRight_comp_firstRow, ← map_map_apply, h₃, map_zero]

/-- Every morphism from the light condensed module of a real topological vector space to a light
solid module is zero. -/
theorem lightCondModOfTop_hom_eq_zero {M : LightCondMod R} (hM : IsLightSolid M)
    (f : lightCondModOfTop R E ⟶ M) : f = 0 := by
  ext S x
  simpa using hom_app_eq_zero hM f S.unop (lightCondModOfTopSectionsEquiv R E S.unop x)

/-- The light solidification of a real topological vector space is zero. -/
theorem isZero_leftAdjoint_obj_lightCondModOfTop :
    IsZero ((IsLightSolid (R := R)).ι.leftAdjoint.obj (lightCondModOfTop R E)) := by
  let adj := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  let L := (IsLightSolid (R := R)).ι.leftAdjoint.obj (lightCondModOfTop R E)
  rw [IsZero.iff_id_eq_zero]
  -- Both sides correspond to maps from `lightCondModOfTop R E` to the solid module `L`.
  exact (adj.homEquiv _ _).injective <| (lightCondModOfTop_hom_eq_zero L.property _).trans
    (lightCondModOfTop_hom_eq_zero L.property _).symm

/-- A nonzero real topological vector space is not light solid. -/
theorem not_isLightSolid_lightCondModOfTop [Nontrivial E] :
    ¬ IsLightSolid (lightCondModOfTop R E) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h₀ := congrArg (fun g : lightCondModOfTop R E ⟶ lightCondModOfTop R E ↦
    lightCondModOfTopSectionsEquiv R E (LightProfinite.of PUnit.{u + 1})
      (g.hom.app (op (LightProfinite.of PUnit.{u + 1}))
        ((lightCondModOfTopSectionsEquiv R E _).symm (ContinuousMap.const _ x))) PUnit.unit)
    (lightCondModOfTop_hom_eq_zero h (𝟙 _))
  exact hx (by simpa using h₀)

end Vanishing

/-- The light solidification of the topological group `ℝ` is zero. -/
theorem isZero_leftAdjoint_obj_lightCondModOfTop_real :
    IsZero ((IsLightSolid (R := ℤ)).ι.leftAdjoint.obj (lightCondModOfTop ℤ ℝ)) :=
  isZero_leftAdjoint_obj_lightCondModOfTop

/-- The topological group `ℝ` is not light solid. -/
theorem not_isLightSolid_lightCondModOfTop_real : ¬ IsLightSolid (lightCondModOfTop ℤ ℝ) :=
  not_isLightSolid_lightCondModOfTop

end TauCeti

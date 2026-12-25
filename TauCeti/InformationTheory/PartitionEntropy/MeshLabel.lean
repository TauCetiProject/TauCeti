/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Code
public import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Finite labels at each mesh depth

The type `MeshLabel` records the depth and one cell index per coordinate.
The map `meshLabel` computes the indices from the shifted coordinates.
The lemma `meshLabel_eq_iff` characterizes equality by depth and cell indices.

The label is measurable if the coordinates and the depth are measurable.
For finitely many coordinates and an integrable depth, the partition has
finite entropy by `countablePartitionEntropy_meshLabel_ne_top`.

See Margulis and Tomanov, *Invariant measures for actions of unipotent
groups over local fields on homogeneous spaces* (1994), Lemma 9.2 and
Proposition 9.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {q : ℕ} (hq : 1 < q)

/-- A mesh label consists of a depth `n` and one cell index in `Fin (q^(n+1))` per coordinate. -/
abbrev MeshLabel (q : ℕ) (ι : Type*) := Σ n : ℕ, ι → Fin (q ^ (n + 1))

variable {X ι : Type*} {f : ι → X → ℝ} {t : ι → ℝ}
  (hf : ∀ i x, f i x ≤ 1) (ht : ∀ i, t i < 1)
  (d : X → ℕ)

/-- The shifted grid observation with variable depth. -/
noncomputable def meshLabel (x : X) : MeshLabel q ι :=
  ⟨d x, fun i ↦ ⟨_, natFloor_add_mul_pow_lt_pow_succ hq (hf i x) (ht i) (d x)⟩⟩

/-- The first component of the label is its depth. -/
@[simp]
theorem meshLabel_fst (x : X) : (meshLabel hq hf ht d x).1 = d x :=
  (rfl)

/-- The code for each coordinate is the index of its shifted grid cell. -/
@[simp]
theorem meshLabel_snd_val (x : X) (i : ι) :
    ((meshLabel hq hf ht d x).2 i).val = ⌊(f i x + t i) * (q : ℝ) ^ d x⌋₊ :=
  (rfl)

private theorem meshLabel_ext {y x : MeshLabel q ι} (he : y.1 = x.1)
    (h : ∀ i, (y.2 i).val = (x.2 i).val) : y = x := by
  obtain ⟨ny, cy⟩ := y
  obtain ⟨nx, cx⟩ := x
  dsimp only at he
  subst ny
  have : cy = cx := funext fun i ↦ Fin.ext (h i)
  rw [this]

/-- A mesh label records the depth and the integer coordinate codes. -/
theorem meshLabel_eq_iff {x y : X} :
    meshLabel hq hf ht d y = meshLabel hq hf ht d x ↔ d y = d x ∧
      ∀ i, ⌊(f i y + t i) * (q : ℝ) ^ d x⌋₊ = ⌊(f i x + t i) * (q : ℝ) ^ d x⌋₊ := by
  constructor
  · intro h
    have he : d y = d x := by simpa only [meshLabel_fst] using congrArg Sigma.fst h
    refine ⟨he, fun i ↦ ?_⟩
    have hv := congrArg (fun p : MeshLabel q ι ↦ (p.2 i).val) h
    simpa only [meshLabel_snd_val, he] using hv
  · rintro ⟨he, h⟩
    refine meshLabel_ext ?_ fun i ↦ ?_
    · simpa only [meshLabel_fst] using he
    · simpa only [meshLabel_snd_val, he] using h i

variable [MeasurableSpace X]

/-- The mesh label is measurable when the coordinates and the depth are measurable. -/
theorem measurable_meshLabel (hm : ∀ i, Measurable (f i)) (hd : Measurable d) :
    Measurable (meshLabel hq hf ht d) := by
  let g (n : ℕ) (x : X) (i : ι) : Fin (q ^ (n + 1)) :=
    ⟨_, natFloor_add_mul_pow_lt_pow_succ hq (hf i x) (ht i) n⟩
  have hg (n : ℕ) : Measurable (g n) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_to_countable'
    intro k
    have he : (fun x ↦ g n x i) ⁻¹' {k} =
        {x | ⌊(f i x + t i) * (q : ℝ) ^ n⌋₊ = k.val} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Fin.ext_iff, g, mem_ofPred_eq]
    rw [he]
    exact measurableSet_eq_fun (((hm i).add measurable_const).mul measurable_const).nat_floor
      measurable_const
  have h : Measurable (fun p : ℕ × X ↦ (⟨p.1, g p.1 p.2⟩ : MeshLabel q ι)) :=
    measurable_from_prod_countable_right fun n ↦ (measurable_sigmaMk n).comp (hg n)
  -- The pair (d x, x) selects the observation at the prescribed depth.
  exact h.comp (hd.prodMk measurable_id)

/-- Integrability of the depth gives finite entropy for the mesh. -/
theorem countablePartitionEntropy_meshLabel_ne_top [Finite ι] {μ : Measure X}
    [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (f i)) (hd : Measurable d)
    (hfin : (∫⁻ x, (d x : ℝ≥0∞) ∂μ) ≠ ∞) :
    TauCeti.countablePartitionEntropy μ (meshLabel hq hf ht d) ≠ ∞ := by
  classical
  let := Fintype.ofFinite ι
  refine countablePartitionEntropy_ne_top_of_depth (d := q ^ Fintype.card ι)
    ?_ (measurable_meshLabel hq hf ht d hm hd) ?_
  · intro n
    simp [← pow_mul, Nat.mul_comm]
  · simpa only [meshLabel_fst] using hfin

end TauCeti

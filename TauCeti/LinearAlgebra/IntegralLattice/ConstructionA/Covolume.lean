/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Real
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.ZMod

import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Discriminant

/-!
# The covolume of a Construction A lattice

For an additive code `C ≤ (ZMod m)^ι` there are two real realizations of Construction A: the
unscaled one, `ConstructionA.unscaledRealLattice m C`, consisting of the integer vectors whose
reductions lie in `C`, and the normalized one, `ConstructionA.realLattice m C`, which divides
those vectors by `√m`. This file computes the covolumes of both for every nonzero modulus: the
unscaled lattice has covolume equal to the index of `C` in `(ZMod m)^ι`, and the normalization
divides it by `(√m) ^ #ι`. No self-orthogonality is needed.

For a linear code `C` of dimension `k` and length `n` over the prime field `ZMod p`, the two
covolumes are `p ^ (n - k)` and `p ^ (n / 2 - k)`.

## References

* W. Ebeling, *Lattices and Codes*, §1.3.
-/

public section

noncomputable section

namespace TauCeti.ConstructionA

open Module

variable (m : ℕ) {ι : Type*}

/-- The unscaled real Construction A carrier: the integer vectors in `ι → ℝ` reducing to the
additive code `C` modulo `m`. -/
def unscaledRealLattice (C : AddSubgroup (ι → ZMod m)) : Submodule ℤ (ι → ℝ) :=
  (lattice m C).map (((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ)

/-- A real vector belongs to the unscaled Construction A carrier exactly when it is an integer
lift of a codeword. -/
theorem mem_unscaledRealLattice {C : AddSubgroup (ι → ZMod m)} {x : ι → ℝ} :
    x ∈ unscaledRealLattice m C ↔
      ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod m)) ∈ C ∧ (fun i ↦ (z i : ℝ)) = x := by
  simp only [unscaledRealLattice, Submodule.mem_map, mem_lattice]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by ext i; simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun i ↦ (z i : ℚ), ⟨z, hz, rfl⟩, by ext i; simp⟩

/-- An integer vector belongs to the unscaled Construction A carrier exactly when its reduction
is a codeword. -/
@[simp]
theorem intCast_mem_unscaledRealLattice {C : AddSubgroup (ι → ZMod m)} (z : ι → ℤ) :
    (fun i ↦ (z i : ℝ)) ∈ unscaledRealLattice m C ↔ (fun i ↦ (z i : ZMod m)) ∈ C := by
  rw [mem_unscaledRealLattice]
  constructor
  · rintro ⟨w, hw, h⟩
    have : w = z := funext fun i ↦ Int.cast_injective (congrFun h i)
    simpa [this] using hw
  · exact fun h ↦ ⟨z, h, rfl⟩

/-- The unscaled Construction A carrier is discrete, since it consists of integer vectors. -/
instance discreteTopology_unscaledRealLattice [Finite ι] (C : AddSubgroup (ι → ZMod m)) :
    DiscreteTopology (unscaledRealLattice m C) := by
  cases nonempty_fintype ι
  have : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) := inferInstance
  refine DiscreteTopology.of_subset (s := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)))
    this fun x hx ↦ ?_
  obtain ⟨z, -, rfl⟩ := (mem_unscaledRealLattice m).mp hx
  rw [SetLike.mem_coe, Basis.mem_span_iff_repr_mem]
  intro i
  exact ⟨z i, by simp⟩

/-- For a nonzero modulus, the unscaled Construction A carrier is a full lattice. -/
instance isZLattice_unscaledRealLattice [NeZero m] [Fintype ι]
    (C : AddSubgroup (ι → ZMod m)) : IsZLattice ℝ (unscaledRealLattice m C) := by
  classical
  refine ⟨top_unique ?_⟩
  rw [← (Pi.basisFun ℝ ι).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  have h := (Submodule.span ℝ (unscaledRealLattice m C : Set (ι → ℝ))).smul_mem (m : ℝ)⁻¹
    (Submodule.subset_span (Submodule.mem_map_of_mem
      (f := ((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ) (single_mem_lattice m C i)))
  convert h using 1
  congr! 1
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [hm]
  · simp [hj]

/-- A real vector belongs to the normalized Construction A carrier exactly when `√m` times it
belongs to the unscaled one. -/
theorem mem_realLattice_iff_sqrt_smul_mem [NeZero m] {C : AddSubgroup (ι → ZMod m)}
    {x : ι → ℝ} :
    x ∈ realLattice m C ↔ Real.sqrt (m : ℝ) • x ∈ unscaledRealLattice m C := by
  have hm : Real.sqrt (m : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos m)
  rw [mem_realLattice, mem_unscaledRealLattice]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun i ↦ by rw [div_eq_iff hm, mul_comm]

/-- Multiplication by `√m`, as a continuous linear equivalence of the real coordinate space. -/
private def sqrtModulusEquiv [NeZero m] : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt (m : ℝ))
    (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos m)))

/-- The normalized carrier is the preimage of the unscaled one under multiplication by `√m`. -/
private theorem realLattice_eq_comap [NeZero m] [Fintype ι] (C : AddSubgroup (ι → ZMod m)) :
    realLattice m C = ZLattice.comap ℝ (unscaledRealLattice m C)
      (sqrtModulusEquiv m).toLinearMap := by
  ext x
  exact mem_realLattice_iff_sqrt_smul_mem m

/-- The normalized Construction A carrier is discrete. At `m = 0` it is zero. -/
instance discreteTopology_realLattice [Finite ι] (C : AddSubgroup (ι → ZMod m)) :
    DiscreteTopology (realLattice m C) := by
  cases nonempty_fintype ι
  rcases eq_or_ne m 0 with rfl | hm
  · have h : realLattice 0 C = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
      obtain ⟨z, -, rfl⟩ := (mem_realLattice 0).mp hx
      ext i
      simp
    rw [h]
    infer_instance
  · have : NeZero m := ⟨hm⟩
    rw [realLattice_eq_comap]
    infer_instance

/-- The normalized Construction A carrier is a full lattice. -/
instance isZLattice_realLattice [NeZero m] [Fintype ι] (C : AddSubgroup (ι → ZMod m)) :
    IsZLattice ℝ (realLattice m C) := by
  simp only [realLattice_eq_comap]
  infer_instance

variable [Fintype ι] [NeZero m]

/-- **The covolume of the unscaled Construction A lattice** is the index of the code. -/
@[simp]
theorem covolume_unscaledRealLattice (C : AddSubgroup (ι → ZMod m)) :
    ZLattice.covolume (unscaledRealLattice m C) = C.index := by
  classical
  have htop : unscaledRealLattice m (⊤ : AddSubgroup (ι → ZMod m)) =
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
    ext x
    rw [mem_unscaledRealLattice, Basis.mem_span_iff_repr_mem]
    simp only [AddSubgroup.mem_top, true_and, Pi.basisFun_repr, Set.mem_range,
      algebraMap_int_eq, eq_intCast]
    exact ⟨fun ⟨z, hz⟩ i ↦ ⟨z i, congrFun hz i⟩,
      fun h ↦ ⟨fun i ↦ (h i).choose, funext fun i ↦ (h i).choose_spec⟩⟩
  have hone : ZLattice.covolume (unscaledRealLattice m (⊤ : AddSubgroup (ι → ZMod m))) = 1 := by
    have hbox : Matrix.of ⇑(Pi.basisFun ℝ ι) = 1 := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    simp only [htop]
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ MeasureTheory.volume
      (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) MeasureTheory.volume),
      ZSpan.volume_real_fundamentalDomain, hbox, Matrix.det_one, abs_one]
  have hle : unscaledRealLattice m C ≤ unscaledRealLattice m (⊤ : AddSubgroup (ι → ZMod m)) :=
    Submodule.map_mono ((lattice_le_lattice_iff m).mpr le_top)
  have hinj : Function.Injective
      (((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ) :=
    Function.Injective.piMap fun _ ↦ Rat.cast_injective
  refine (ZLattice.covolume_eq_relIndex_mul_covolume hle).trans ?_
  rw [hone, mul_one, unscaledRealLattice,
    unscaledRealLattice, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ hinj, relIndex_lattice,
    AddSubgroup.relIndex_top_right]

/-- The covolume of the unscaled Construction A lattice times the number of codewords is
`m ^ #ι`. -/
theorem covolume_unscaledRealLattice_mul_natCard (C : AddSubgroup (ι → ZMod m)) :
    ZLattice.covolume (unscaledRealLattice m C) * Nat.card C = (m : ℝ) ^ Fintype.card ι := by
  rw [covolume_unscaledRealLattice, ← Nat.cast_mul, C.index_mul_card, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card, Nat.cast_pow]

/-- **The covolume of the normalized Construction A lattice** is the index of the code divided
by `(√m) ^ #ι`. -/
@[simp]
theorem covolume_realLattice (C : AddSubgroup (ι → ZMod m)) :
    ZLattice.covolume (realLattice m C) = C.index / Real.sqrt (m : ℝ) ^ Fintype.card ι := by
  have hdet : LinearMap.det (sqrtModulusEquiv (ι := ι) m).toLinearMap =
      Real.sqrt (m : ℝ) ^ Fintype.card ι := by
    have h : (sqrtModulusEquiv (ι := ι) m).toLinearMap =
        Real.sqrt (m : ℝ) • LinearMap.id := by
      ext
      simp [sqrtModulusEquiv, Units.smul_def]
    rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_fintype_fun_eq_card]
  simp only [realLattice_eq_comap]
  have h := ZLattice.covolume_comap_continuousLinearEquiv (unscaledRealLattice m C)
    (sqrtModulusEquiv (ι := ι) m) MeasureTheory.volume
  refine h.trans ?_
  rw [covolume_unscaledRealLattice, hdet,
    abs_of_nonneg (by positivity), inv_mul_eq_div]

section Prime

variable {p : ℕ} [Fact p.Prime]

private theorem index_toAddSubgroup (C : Submodule (ZMod p) (ι → ZMod p)) :
    C.toAddSubgroup.index = p ^ (Fintype.card ι - finrank (ZMod p) C) := by
  have hp : p.Prime := Fact.out
  have hle : finrank (ZMod p) C ≤ Fintype.card ι :=
    C.finrank_le.trans (finrank_fintype_fun_eq_card (ZMod p)).le
  have h := C.toAddSubgroup.index_mul_card
  have hC : Nat.card C.toAddSubgroup = p ^ finrank (ZMod p) C :=
    (Module.natCard_eq_pow_finrank (K := ZMod p) (V := C)).trans (by rw [Nat.card_zmod])
  rw [hC, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    ← pow_sub_mul_pow p hle] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h

/-- For a linear code of dimension `k` and length `n` over `ZMod p`, the unscaled Construction A
lattice has covolume `p ^ (n - k)`. -/
theorem covolume_unscaledRealLattice_of_prime (C : Submodule (ZMod p) (ι → ZMod p)) :
    ZLattice.covolume (unscaledRealLattice p C.toAddSubgroup) =
      (p : ℝ) ^ (Fintype.card ι - finrank (ZMod p) C) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [covolume_unscaledRealLattice, index_toAddSubgroup, Nat.cast_pow]

/-- For a linear code of dimension `k` and length `n` over `ZMod p`, the normalized
Construction A lattice has covolume `p ^ (n / 2 - k)`. -/
theorem covolume_realLattice_of_prime (C : Submodule (ZMod p) (ι → ZMod p)) :
    ZLattice.covolume (realLattice p C.toAddSubgroup) =
      (p : ℝ) ^ ((Fintype.card ι : ℝ) / 2 - finrank (ZMod p) C) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hle : finrank (ZMod p) C ≤ Fintype.card ι :=
    C.finrank_le.trans (finrank_fintype_fun_eq_card (ZMod p)).le
  rw [covolume_realLattice, index_toAddSubgroup, Nat.cast_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hp.le, ← Real.rpow_sub hp, Nat.cast_sub hle]
  congr 1
  ring

end Prime

end TauCeti.ConstructionA

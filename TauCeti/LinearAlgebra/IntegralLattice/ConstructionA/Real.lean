/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise

import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.LinearAlgebra.Basis.IntSpan
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Discriminant

/-!
# The real normalization of Construction A

The rational Construction A form divides the dot product by the modulus `m`.
Multiplying real coordinates by `1 / √m` instead gives the ordinary dot product.
This file identifies the scalar extension `ℝ ⊗[ℚ] (ι → ℚ)` with `ι → ℝ` by a bilinear
isometry and identifies the image of the rational lattice with the usual real Construction A
carrier: the vectors `z / √m` whose integer coordinates reduce to a codeword.

The comparison applies to every additive code, without self-orthogonality. When the code is
self-orthogonal it also identifies the carrier and form of the bundled integral lattice.
The embedding `realEmbedding` and the carrier `realLattice` are defined for every modulus
`m : ℕ`; at `m = 0` the embedding is zero (`(√0)⁻¹ = 0`), so `realLattice 0 C` is the zero
submodule. Injectivity, the full-lattice and `ℤ`-lattice instances, the inclusion criterion and
relative index for `realLattice`, the expression of the unscaled carrier as `√m` times
`realLattice`, the scalar-extension isometry, and the comparison with the integral lattice assume
`[NeZero m]`. The coordinate type is arbitrary except where it is assumed finite: for
discreteness, the full-lattice and `ℤ`-lattice instances, the carriers of the zero and full codes,
scalar extension, and bilinear forms.

The unscaled real carrier `unscaledRealLattice m C` consists of the integer vectors of `ι → ℝ`
reducing to codewords, and `realLattice m C` is its multiple by `(√m)⁻¹`. When the coordinate
type is finite, both carriers are discrete, and if moreover `m ≠ 0` both are `ℤ`-lattices.

The normalization follows Harada–Munemasa–Venkov, *Classification of ternary extremal
self-dual codes of length 28*, §2, and Munemasa–Tamura, *The codes and the lattices of
Hadamard matrices*, §4. The scalar-extension equivalence uses Mathlib's
`TensorProduct.piScalarRight`.
-/

public section

noncomputable section

open scoped TensorProduct Pointwise

namespace TauCeti.ConstructionA

open Matrix

variable (m : ℕ) {ι : Type*}

/-- The rational-linear embedding into real coordinates scaled by `1 / √m`. -/
def realEmbedding : (ι → ℚ) →ₗ[ℚ] (ι → ℝ) :=
  (Real.sqrt (m : ℝ))⁻¹ • (Algebra.linearMap ℚ ℝ).compLeft ι

/-- The normalized real embedding divides every coordinate by `√m`. -/
@[simp]
theorem realEmbedding_apply (x : ι → ℚ) (i : ι) :
    realEmbedding m x i = (x i : ℝ) / Real.sqrt (m : ℝ) := by
  simp [realEmbedding, div_eq_mul_inv, mul_comm]

/-- The real normalization is injective. -/
theorem realEmbedding_injective [NeZero m] : Function.Injective (realEmbedding m (ι := ι)) := by
  intro x y h
  funext i
  have hcoord := congrFun h i
  simp only [realEmbedding_apply] at hcoord
  exact Rat.cast_injective ((div_left_inj₀ (Real.sqrt_ne_zero'.mpr
    (by exact_mod_cast NeZero.pos m))).mp hcoord)

/-- The real Construction A carrier is the normalized image of its rational carrier. -/
def realLattice (C : AddSubgroup (ι → ZMod m)) : Submodule ℤ (ι → ℝ) :=
  (lattice m C).map ((realEmbedding m).restrictScalars ℤ)

/-- A real vector belongs to Construction A exactly when it is an integer lift of a codeword,
divided coordinatewise by `√m`. -/
theorem mem_realLattice {C : AddSubgroup (ι → ZMod m)} {x : ι → ℝ} :
    x ∈ realLattice m C ↔
      ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod m)) ∈ C ∧
        (fun i ↦ (z i : ℝ) / Real.sqrt (m : ℝ)) = x := by
  simp only [realLattice, Submodule.mem_map, mem_lattice]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by ext i; simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun i ↦ (z i : ℚ), ⟨z, hz, rfl⟩, by ext i; simp⟩

/-- Normalizing an integer vector gives a real lattice vector exactly when its reduction
belongs to the code. -/
@[simp]
theorem intCast_div_sqrt_mem_realLattice [NeZero m] {C : AddSubgroup (ι → ZMod m)} (z : ι → ℤ) :
    (fun i ↦ (z i : ℝ) / Real.sqrt (m : ℝ)) ∈ realLattice m C ↔
      (fun i ↦ (z i : ZMod m)) ∈ C := by
  rw [mem_realLattice]
  constructor
  · rintro ⟨w, hw, h⟩
    have hwz : w = z := by
      funext i
      exact Int.cast_injective ((div_left_inj₀ (Real.sqrt_ne_zero'.mpr
        (by exact_mod_cast NeZero.pos m))).mp (congrFun h i))
    simpa [hwz] using hw
  · exact fun hz ↦ ⟨z, hz, rfl⟩

/-- For a nonzero modulus and finite coordinates, the real Construction A carrier is a full,
finitely generated lattice in `ι → ℝ`. -/
instance isFullLattice_realLattice [NeZero m] [Finite ι] (C : AddSubgroup (ι → ZMod m)) :
    (realLattice m C).IsFullLattice ℝ :=
  have hspan : Submodule.span ℝ (realLattice m C : Set (ι → ℝ)) = ⊤ := by
    classical
    let := Fintype.ofFinite ι
    apply top_unique
    rw [← (Pi.basisFun ℝ ι).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h := (Submodule.span ℝ (realLattice m C : Set (ι → ℝ))).smul_mem
      (Real.sqrt (m : ℝ) / m) (Submodule.subset_span (Submodule.mem_map_of_mem
        (f := (realEmbedding m).restrictScalars ℤ) (single_mem_lattice m C i)))
    convert h using 1
    congr! 1
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [field]
    · simp [hj]
  -- An injective image of a full rational lattice has full real rank, so it is a real lattice.
  have : (realLattice m C).IsLattice ℝ := by
    classical
    let := Fintype.ofFinite ι
    refine (Submodule.IsLattice.iff_fg_and_finrank_span_eq_finrank ℝ _).mpr
      ⟨(Submodule.IsLattice.fg ℚ (lattice m C)).map _, ?_⟩
    rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card, realLattice,
      ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
        ((realEmbedding m).restrictScalars ℤ) (realEmbedding_injective m) (lattice m C)),
      Submodule.IsFullLattice.finrank_eq ℚ, Module.finrank_fintype_fun_eq_card]
  ⟨hspan⟩

/-- Inclusion of normalized real Construction A carriers is equivalent to inclusion of codes. -/
@[simp]
theorem realLattice_le_realLattice_iff [NeZero m] {C D : AddSubgroup (ι → ZMod m)} :
    realLattice m C ≤ realLattice m D ↔ C ≤ D := by
  unfold realLattice
  rw [Submodule.map_le_map_iff_of_injective
    (f := (realEmbedding m).restrictScalars ℤ) (realEmbedding_injective m),
    lattice_le_lattice_iff]

/-- The relative index of the normalized carrier of `C` in that of `D` is the relative index of
`C` in `D`. -/
@[simp]
theorem relIndex_realLattice [NeZero m] (C D : AddSubgroup (ι → ZMod m)) :
    (realLattice m C).toAddSubgroup.relIndex (realLattice m D).toAddSubgroup = C.relIndex D := by
  have hinj : Function.Injective ((realEmbedding m (ι := ι)).restrictScalars ℤ) :=
    realEmbedding_injective m
  simp only [realLattice, Submodule.map_toAddSubgroup]
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ hinj, relIndex_lattice]

/-- The unscaled real Construction A carrier: the integer vectors in `ι → ℝ` reducing to the
additive code `C` modulo `m`. -/
def unscaledRealLattice (C : AddSubgroup (ι → ZMod m)) : Submodule ℤ (ι → ℝ) :=
  (lattice m C).map (((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ)

/-- The unscaled real carrier is the image of the rational carrier under the coordinatewise
embedding of `ℚ` into `ℝ`. -/
theorem unscaledRealLattice_eq_map (C : AddSubgroup (ι → ZMod m)) :
    unscaledRealLattice m C =
      (lattice m C).map (((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ) :=
  (rfl)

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

/-- Inclusion of unscaled real Construction A carriers is equivalent to inclusion of codes. -/
@[simp]
theorem unscaledRealLattice_le_unscaledRealLattice_iff {C D : AddSubgroup (ι → ZMod m)} :
    unscaledRealLattice m C ≤ unscaledRealLattice m D ↔ C ≤ D := by
  unfold unscaledRealLattice
  rw [Submodule.map_le_map_iff_of_injective
    (f := ((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ)
    (Function.Injective.piMap fun _ ↦ Rat.cast_injective), lattice_le_lattice_iff]

/-- The relative index of the unscaled carrier of `C` in that of `D` is the relative index of
`C` in `D`. -/
@[simp]
theorem relIndex_unscaledRealLattice (C D : AddSubgroup (ι → ZMod m)) :
    (unscaledRealLattice m C).toAddSubgroup.relIndex (unscaledRealLattice m D).toAddSubgroup =
      C.relIndex D := by
  have hinj : Function.Injective (((Algebra.linearMap ℚ ℝ).compLeft ι).restrictScalars ℤ) :=
    Function.Injective.piMap fun _ ↦ Rat.cast_injective
  simp only [unscaledRealLattice, Submodule.map_toAddSubgroup]
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ hinj, relIndex_lattice]

/-- The unscaled carrier of the zero code is the lattice `m ℤ^ι`. -/
theorem unscaledRealLattice_bot [Finite ι] :
    unscaledRealLattice m (⊥ : AddSubgroup (ι → ZMod m)) =
      (m : ℝ) • Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
  ext x
  simp only [mem_unscaledRealLattice, Submodule.mem_smul_pointwise_iff_exists,
    ← SetLike.mem_coe (p := Submodule.span ℤ _), Pi.coe_span_int_basisFun]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h (i : ι) : (m : ℤ) ∣ z i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (AddSubgroup.mem_bot.mp hz) i)
    choose w hw using h
    exact ⟨_, ⟨w, rfl⟩, funext fun i ↦ by simp [hw i]⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨fun i ↦ m * w i, AddSubgroup.mem_bot.mpr (funext fun i ↦ by simp),
      funext fun i ↦ by simp⟩

/-- The unscaled carrier of the full code is the standard lattice `ℤ^ι`. -/
theorem unscaledRealLattice_top [Finite ι] :
    unscaledRealLattice m (⊤ : AddSubgroup (ι → ZMod m)) =
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
  refine SetLike.coe_injective ?_
  rw [Pi.coe_span_int_basisFun]
  ext x
  rw [SetLike.mem_coe, mem_unscaledRealLattice]
  simp [funext_iff]

/-- The normalized carrier is the unscaled one multiplied by `(√m)⁻¹`. At `m = 0` both sides
are zero. -/
theorem realLattice_eq_inv_sqrt_smul (C : AddSubgroup (ι → ZMod m)) :
    realLattice m C = (Real.sqrt (m : ℝ))⁻¹ • unscaledRealLattice m C := by
  rw [Submodule.pointwise_smul_def, unscaledRealLattice, ← Submodule.map_comp, realLattice]
  refine congrArg (Submodule.map · (lattice m C)) (LinearMap.ext fun x ↦ funext fun i ↦ ?_)
  simp [div_eq_inv_mul]

/-- The unscaled carrier is the normalized one multiplied by `√m`. -/
theorem unscaledRealLattice_eq_sqrt_smul [NeZero m] (C : AddSubgroup (ι → ZMod m)) :
    unscaledRealLattice m C = Real.sqrt (m : ℝ) • realLattice m C := by
  rw [realLattice_eq_inv_sqrt_smul, smul_smul, mul_inv_cancel₀
    (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos m)), one_smul]

/-- For finite coordinates, the unscaled Construction A carrier is discrete. -/
instance discreteTopology_unscaledRealLattice [Finite ι] (C : AddSubgroup (ι → ZMod m)) :
    DiscreteTopology (unscaledRealLattice m C) := by
  cases nonempty_fintype ι
  have : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) := inferInstance
  refine DiscreteTopology.of_subset (s := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)))
    this ?_
  rw [← unscaledRealLattice_top m]
  exact (unscaledRealLattice_le_unscaledRealLattice_iff m).mpr le_top

/-- For finite coordinates, the normalized Construction A carrier is discrete. -/
instance discreteTopology_realLattice [Finite ι] (C : AddSubgroup (ι → ZMod m)) :
    DiscreteTopology (realLattice m C) := by
  cases nonempty_fintype ι
  rw [realLattice_eq_inv_sqrt_smul]
  infer_instance

variable [Fintype ι]

/-- For a nonzero modulus and finite coordinates, the normalized Construction A carrier is a
`ℤ`-lattice. -/
instance isZLattice_realLattice [NeZero m] (C : AddSubgroup (ι → ZMod m)) :
    IsZLattice ℝ (realLattice m C) :=
  ⟨(isFullLattice_realLattice m C).span_eq_top⟩

/-- For a nonzero modulus and finite coordinates, the unscaled Construction A carrier is a
`ℤ`-lattice. -/
instance isZLattice_unscaledRealLattice [NeZero m] (C : AddSubgroup (ι → ZMod m)) :
    IsZLattice ℝ (unscaledRealLattice m C) := by
  simp only [unscaledRealLattice_eq_sqrt_smul]
  infer_instance

/-- The real embedding carries the rational normalized form to the ordinary real dot product. -/
theorem dotProduct_realEmbedding (x y : ι → ℚ) :
    realEmbedding m x ⬝ᵥ realEmbedding m y = (form m x y : ℝ) := by
  simp only [dotProduct, realEmbedding_apply, div_mul_div_comm, ← pow_two,
    Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity), ← Finset.sum_div,
    form_apply, dotProduct, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

variable [NeZero m]

/-- Real scalar extension followed by the normalization `1 / √m`. -/
private def realScalarExtensionEquiv : ℝ ⊗[ℚ] (ι → ℚ) ≃ₗ[ℝ] (ι → ℝ) := by
  classical
  exact (TensorProduct.piScalarRight ℚ ℝ ℝ ι).trans
    (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (Real.sqrt (m : ℝ))⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos m))))

/-- The scalar-extension equivalence sends a pure tensor to its scaled coordinate vector. -/
private theorem realScalarExtensionEquiv_tmul (r : ℝ) (x : ι → ℚ) (i : ι) :
    realScalarExtensionEquiv m (r ⊗ₜ[ℚ] x) i = r * realEmbedding m x i := by
  classical
  simp [realScalarExtensionEquiv, realEmbedding_apply, div_eq_mul_inv,
    Algebra.smul_def, mul_comm, mul_assoc]

omit [Fintype ι] in
/-- The normalized real embedding realizes extension of scalars from `ℚ` to `ℝ`. -/
theorem isBaseChange_realEmbedding [Finite ι] : IsBaseChange ℝ (realEmbedding m (ι := ι)) := by
  classical
  let _ : Fintype ι := .ofFinite ι
  refine IsBaseChange.of_equiv (realScalarExtensionEquiv m) fun x ↦ ?_
  ext i
  simp [realScalarExtensionEquiv_tmul]

/-- The scalar extension of the rational Construction A space is bilinearly isometric to the
ordinary real coordinate space. -/
def realNormalizationIsometry :
    ((form m (ι := ι)).baseChange ℝ).IsometryEquiv (dotProductBilin (m := ι) ℝ ℝ) where
  toLinearEquiv := (isBaseChange_realEmbedding m).equiv
  map_app' := (isBaseChange_realEmbedding m).bilinForm_baseChange (form m)
    (dotProductBilin ℝ ℝ) (fun x y ↦ by simpa using dotProduct_realEmbedding m x y)

/-- The normalization isometry acts by the scalar-extension equivalence of the real embedding. -/
@[simp]
theorem realNormalizationIsometry_apply (x : ℝ ⊗[ℚ] (ι → ℚ)) :
    realNormalizationIsometry m x = (isBaseChange_realEmbedding m).equiv x := (rfl)

/-- The isometry sends the embedded rational lattice onto the usual real Construction A
carrier, with precisely the integer lifts of codewords as its vectors. -/
theorem image_realNormalizationIsometry_lattice (C : AddSubgroup (ι → ZMod m)) :
    (fun x ↦ realNormalizationIsometry m (1 ⊗ₜ[ℚ] x)) '' (lattice m C : Set (ι → ℚ)) =
      (realLattice m C : Set (ι → ℝ)) := by
  have h (x : ι → ℚ) : realNormalizationIsometry m (1 ⊗ₜ[ℚ] x) = realEmbedding m x := by
    ext i
    simp
  simp only [h, realLattice, Submodule.map_coe, LinearMap.coe_restrictScalars]

end TauCeti.ConstructionA

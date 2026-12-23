/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt.Fibers
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
public import TauCeti.MeasureTheory.Constructions.Polish.Units

/-!
# The unitary group over the completions at finitely many places along fibres

A `CompatibleGram E κ` is a family of invertible middle blocks `T_V` over `E_V = CompletionsAt E V`,
one for each finite set `V` of finite places, such that `T_V` restricts to `T_W` for `W ⊆ V`.
Its unitary group over `E_V` is the unitary group of the split form `TauCeti.splitGram ϱ T_V`.
For a conjugation-invariant map `blk` on places, this group is the product of the unitary groups
over the fibres of `blk`, as a topological group.

## Main definitions

* `NumberField.IsCMField.CompletionsAt.CompatibleGram`: the compatible families of middle blocks,
  and `CompatibleGram.unitary` their unitary groups.
* `NumberField.IsCMField.CompletionsAt.unitaryRestrict`: restriction of unitary groups.
* `NumberField.IsCMField.CompletionsAt.unitaryFibersEquiv`: the group isomorphism from the unitary
  group over `E_V` to the product of the unitary groups over the fibres; gluing uses
  `Matrix.unitaryGroupOf.ofMatrix`.
* `NumberField.IsCMField.CompletionsAt.unitaryFibersHomeomorph`: the same as an isomorphism of
  topological groups.

## Main results

* `NumberField.IsCMField.CompletionsAt.instPolishSpace`: `E_V` is Polish, so for a Borel structure
  on `E_V` the unitary groups over `E_V` are Borel (`Units.borelSpace`).
* `NumberField.IsCMField.CompletionsAt.measurableEmbedding_unitaryFibersEquiv`: for Borel
  measurable structures, the decomposition is a measurable embedding.
* `NumberField.IsCMField.CompletionsAt.exists_map_eq_smul_pi`: it carries a Haar measure to a
  multiple of the product of Haar measures over the fibres.

## Provenance

Adapted from `toFibers`, `toFibers_apply`, `toFibers_surjective` and the product Haar measure part
of `src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the middle block is the lattice middle block of a filling datum; here it is any compatible family.
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable (E) in
/-- A family of invertible middle blocks `T_V` over the completions `E_V` at all finite sets `V` of
finite places, compatible with restriction: `T_V` restricts to `T_W` for `W ⊆ V`. -/
structure CompatibleGram (κ : Type*) [Fintype κ] [DecidableEq κ] where
  /-- The middle block over `E_V`. -/
  gram (V : Finset (HeightOneSpectrum (𝓞 E))) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E V)
  /-- The middle block over `E_V` restricts to the one over `E_W`. -/
  map_restrictTo {W V : Finset (HeightOneSpectrum (𝓞 E))} (h : W ⊆ V) :
    (gram V).map (restrictTo h) = gram W
  /-- The middle blocks are invertible. -/
  isUnit (V : Finset (HeightOneSpectrum (𝓞 E))) : IsUnit (gram V)

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (G : CompatibleGram E κ)

variable (ϱ) in
/-- The unitary group of the split form of the middle block over `E_V`. -/
abbrev CompatibleGram.unitary (V : Finset (HeightOneSpectrum (𝓞 E))) :
    Subgroup (GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :=
  unitaryGroupOf (TauCeti.splitGram ϱ (G.gram V))

variable {W V : Finset (HeightOneSpectrum (𝓞 E))}

/-- Restriction maps the Gram matrix over `E_V` to the one over `E_W`. -/
theorem map_restrictTo_splitGram (h : W ⊆ V) :
    (TauCeti.splitGram ϱ (G.gram V)).map (restrictTo h) = TauCeti.splitGram ϱ (G.gram W) := by
  rw [TauCeti.map_splitGram, G.map_restrictTo h]

/-- Restriction commutes with `star` on matrices. -/
theorem map_restrictTo_star {m : Type*} (h : W ⊆ V) (M : Matrix m m (CompletionsAt E V)) :
    (star M).map (restrictTo h) = star (M.map (restrictTo h)) := by
  ext a b
  simp [Matrix.star_apply, restrictTo_star]

/-- Restriction of unitary groups from `E_V` to `E_W`. -/
def unitaryRestrict (h : W ⊆ V) :
    G.unitary ϱ V →* G.unitary ϱ W :=
  (MulEquiv.subgroupCongr
    (congrArg unitaryGroupOf (map_restrictTo_splitGram G h))).toMonoidHom.comp
      (unitaryGroupOf.map (restrictTo_star h))

/-- The entries of a restricted unitary matrix are the restrictions of the entries. -/
@[simp]
theorem coe_unitaryRestrict_apply (h : W ⊆ V) (g : G.unitary ϱ V)
    (a b : TauCeti.BesselIndex ϱ κ) :
    ((unitaryRestrict G h g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E W)) :
      Matrix _ _ (CompletionsAt E W)) a b =
      restrictTo h (((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix _ _ (CompletionsAt E V)) a b) := by
  change ((unitaryGroupOf.map (restrictTo_star h) g :
    GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E W)) :
      Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ) (CompletionsAt E W)) a b = _
  simp [unitaryGroupOf.coe_map]

/-! ### The fibres -/

variable {ι : Type*} [DecidableEq ι] (V) (blk : HeightOneSpectrum (𝓞 E) → ι)

/-- The components of a unitary matrix over `E_V` at the fibres of `blk`. -/
def unitaryToFibers : G.unitary ϱ V →* ∀ i, G.unitary ϱ (fiber V blk i) :=
  MonoidHom.pi fun i ↦ unitaryRestrict G (fiber_subset V blk i)

/-- The entries of a component at a fibre are the components of the entries. -/
@[simp]
theorem coe_unitaryToFibers_apply (g : G.unitary ϱ V) (i : ι)
    (a b : TauCeti.BesselIndex ϱ κ) :
    ((unitaryToFibers G V blk g i : GL (TauCeti.BesselIndex ϱ κ)
      (CompletionsAt E (fiber V blk i))) : Matrix _ _ (CompletionsAt E (fiber V blk i))) a b =
      toFibers V blk (((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix _ _ (CompletionsAt E V)) a b) i :=
  coe_unitaryRestrict_apply G (fiber_subset V blk i) g a b

variable {V blk}

/-- The matrix over `E_V` with given components at the fibres. -/
def ofFibersMatrix (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*}
    (M : ∀ i, Matrix m m (CompletionsAt E (fiber V blk i))) : Matrix m m (CompletionsAt E V) :=
  Matrix.of fun a b ↦ ofFibers hblk fun i ↦ M i a b

/-- The glued matrix restricts to the given matrix at each fibre. -/
theorem map_restrictTo_ofFibersMatrix (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*}
    (M : ∀ i, Matrix m m (CompletionsAt E (fiber V blk i))) (i : ι) :
    (ofFibersMatrix hblk M).map (restrictTo (fiber_subset V blk i)) = M i := by
  refine Matrix.ext fun a b ↦ ?_
  exact congrFun (toFibers_ofFibers hblk fun i ↦ M i a b) i

/-- Two matrices over `E_V` agree when their restrictions to all the fibres agree. -/
theorem matrix_ext_restrictTo (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*}
    {M M' : Matrix m m (CompletionsAt E V)}
    (h : ∀ i, M.map (restrictTo (fiber_subset V blk i)) =
      M'.map (restrictTo (fiber_subset V blk i))) : M = M' := by
  refine Matrix.ext fun a b ↦ ?_
  rw [← ofFibers_toFibers hblk (M a b), ← ofFibers_toFibers hblk (M' a b)]
  exact congrArg (ofFibers hblk) (funext fun i ↦ congrFun (congrFun (h i) a) b)

/-- Glue unitary matrices over the fibres to one over `E_V`. -/
noncomputable def unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (u : ∀ i, G.unitary ϱ (fiber V blk i)) : G.unitary ϱ V :=
  unitaryGroupOf.ofMatrix (TauCeti.isUnit_splitGram ϱ (G.isUnit _))
    (ofFibersMatrix hblk fun i ↦ (u i).val.val) <| by
      refine matrix_ext_restrictTo hblk fun i ↦ ?_
      rw [Matrix.map_mul, Matrix.map_mul, map_restrictTo_star, map_restrictTo_ofFibersMatrix,
        map_restrictTo_splitGram]
      exact mem_unitaryGroupOf_iff.1 (u i).property

/-- The components of a glued unitary matrix are the given ones. -/
theorem unitaryToFibers_unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (u : ∀ i, G.unitary ϱ (fiber V blk i)) :
    unitaryToFibers G V blk (unitaryOfFibers G hblk u) = u := by
  funext i
  refine unitaryGroupOf.ext (Matrix.ext fun a b ↦ ?_)
  rw [coe_unitaryToFibers_apply, unitaryOfFibers, unitaryGroupOf.val_ofMatrix]
  exact congrFun (toFibers_ofFibers hblk fun i ↦ (u i).val.val a b) i

/-- Gluing the components of a unitary matrix gives it back. -/
theorem unitaryOfFibers_unitaryToFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (g : G.unitary ϱ V) :
    unitaryOfFibers G hblk (unitaryToFibers G V blk g) = g := by
  refine unitaryGroupOf.ext (Matrix.ext fun a b ↦ ?_)
  rw [unitaryOfFibers, unitaryGroupOf.val_ofMatrix]
  change ofFibers hblk (fun i ↦ (unitaryToFibers G V blk g i).val.val a b) = _
  simp only [coe_unitaryToFibers_apply]
  exact ofFibers_toFibers hblk _

variable (V blk) in
/-- The unitary group over `E_V` is the product of the unitary groups over the fibres. -/
noncomputable def unitaryFibersEquiv (hblk : ∀ w, blk w.conjPlace = blk w) :
    G.unitary ϱ V ≃* ∀ i, G.unitary ϱ (fiber V blk i) where
  toFun := unitaryToFibers G V blk
  invFun := unitaryOfFibers G hblk
  left_inv := unitaryOfFibers_unitaryToFibers G hblk
  right_inv := unitaryToFibers_unitaryOfFibers G hblk
  map_mul' := map_mul _

end NumberField.IsCMField.CompletionsAt

open IsDedekindDomain NumberField NumberField.IsCMField Matrix MeasureTheory Topology
open scoped NumberField.AdeleRing ENNReal NNReal

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] (G : CompatibleGram E κ) {W V : Finset (HeightOneSpectrum (𝓞 E))}

/-- `E_V` is Polish, being second countable, locally compact and Hausdorff. With a Borel
structure on `E_V`, the unitary groups over `E_V` are then Borel (`Units.borelSpace`), and additive
Haar measures on `E_V` are regular. -/
instance instPolishSpace (V : Finset (HeightOneSpectrum (𝓞 E))) :
    PolishSpace (CompletionsAt E V) :=
  TauCeti.polishSpace_of_weaklyLocallyCompactSpace _

variable (ϱ) in
/-- The matrix of an element of the unitary group over `E_V` is a closed embedding. -/
theorem isClosedEmbedding_unitary_val (V : Finset (HeightOneSpectrum (𝓞 E))) :
    IsClosedEmbedding fun g : G.unitary ϱ V ↦
      ((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :=
  unitaryGroupOf.isClosedEmbedding_val
    (TauCeti.isUnit_splitGram ϱ (G.isUnit _))

/-- The unitary group over `E_V` is second countable, being closed in the matrices. -/
instance (V : Finset (HeightOneSpectrum (𝓞 E))) :
    SecondCountableTopology (G.unitary ϱ V) :=
  (isClosedEmbedding_unitary_val ϱ G V).isEmbedding.secondCountableTopology

/-- The unitary group over `E_V` is locally compact, being closed in the matrices. -/
instance (V : Finset (HeightOneSpectrum (𝓞 E))) :
    LocallyCompactSpace (G.unitary ϱ V) :=
  (isClosedEmbedding_unitary_val ϱ G V).locallyCompactSpace

/-- Restriction of unitary groups is continuous. -/
theorem continuous_unitaryRestrict (h : W ⊆ V) :
    Continuous (unitaryRestrict (ϱ := ϱ) G h) := by
  refine (isClosedEmbedding_unitary_val ϱ G W).isEmbedding.continuous_iff.mpr ?_
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Function.comp_apply, coe_unitaryRestrict_apply]
  exact (continuous_restrictTo h).comp (unitaryGroupOf.continuous_val.matrix_elem a b)

variable {ι : Type*} [DecidableEq ι] (V) (blk : HeightOneSpectrum (𝓞 E) → ι)

/-- Taking the components at the fibres of a unitary matrix is continuous. -/
theorem continuous_unitaryToFibers : Continuous (unitaryToFibers (ϱ := ϱ) G V blk) :=
  continuous_pi fun i ↦ continuous_unitaryRestrict G (fiber_subset V blk i)

variable {V blk}

/-- Gluing unitary matrices along the fibres is continuous. -/
theorem continuous_unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w) :
    Continuous (unitaryOfFibers (ϱ := ϱ) (V := V) G hblk) := by
  refine (isClosedEmbedding_unitary_val ϱ G V).isEmbedding.continuous_iff.mpr ?_
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Function.comp_apply, unitaryOfFibers, unitaryGroupOf.val_ofMatrix, ofFibersMatrix,
    Matrix.of_apply]
  exact (continuous_ofFibers hblk).comp (continuous_pi fun i ↦
    (unitaryGroupOf.continuous_val.matrix_elem a b).comp (continuous_apply i))

variable (V blk) in
/-- The decomposition along the fibres as an isomorphism of topological groups. -/
def unitaryFibersHomeomorph (hblk : ∀ w, blk w.conjPlace = blk w) :
    G.unitary ϱ V ≃ₜ* ∀ i, G.unitary ϱ (fiber V blk i) where
  __ := unitaryFibersEquiv G V blk hblk
  continuous_toFun := continuous_unitaryToFibers G V blk
  continuous_invFun := continuous_unitaryOfFibers G hblk

/-- The topological group isomorphism is `unitaryFibersEquiv` as a function. -/
theorem coe_unitaryFibersHomeomorph (hblk : ∀ w, blk w.conjPlace = blk w) :
    ⇑(unitaryFibersHomeomorph (ϱ := ϱ) G V blk hblk) = unitaryFibersEquiv G V blk hblk :=
  rfl

variable [MeasureSpace (CompletionsAt E V)]
  [∀ i, MeasureSpace (CompletionsAt E (fiber V blk i))]
  [BorelSpace (G.unitary ϱ V)] [∀ i, BorelSpace (G.unitary ϱ (fiber V blk i))]

/-- The decomposition along the fibres is a measurable embedding. -/
theorem measurableEmbedding_unitaryFibersEquiv [Finite ι] (hblk : ∀ w, blk w.conjPlace = blk w) :
    MeasurableEmbedding (unitaryFibersEquiv (ϱ := ϱ) G V blk hblk) :=
  (unitaryFibersHomeomorph G V blk hblk).toHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- The image of a Haar measure under the decomposition along the fibres is a multiple of the
product of Haar measures at the fibres. -/
theorem exists_map_eq_smul_pi [Fintype ι] (hblk : ∀ w, blk w.conjPlace = blk w)
    (μ : Measure (G.unitary ϱ V)) [μ.IsHaarMeasure]
    (ν : ∀ i, Measure (G.unitary ϱ (fiber V blk i))) [∀ i, (ν i).IsHaarMeasure] :
    ∃ t : ℝ≥0∞, μ.map (unitaryFibersEquiv G V blk hblk) = t • Measure.pi ν := by
  have : (μ.map (unitaryFibersHomeomorph G V blk hblk)).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map μ _
  exact ⟨_, Measure.isMulLeftInvariant_eq_smul
    (μ.map (unitaryFibersHomeomorph G V blk hblk)) (Measure.pi ν)⟩

end NumberField.IsCMField.CompletionsAt

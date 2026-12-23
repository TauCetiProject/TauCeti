/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt.Fibers
public import TauCeti.Data.Matrix.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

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
* `NumberField.IsCMField.CompletionsAt.unitaryFibersContinuousMulEquiv`: the same as an
  isomorphism of topological groups.

## Main results

* `NumberField.IsCMField.CompletionsAt.measurableEmbedding_unitaryFibersEquiv`: for Borel
  measurable structures on the unitary groups, the decomposition is a measurable embedding.

## Provenance

Adapted from `toFibers`, `toFibers_apply`, `toFibers_surjective` and the product Haar measure part
of `src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the middle block is the lattice middle block of a filling datum; here it is any compatible family.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable (E) in
/-- A family of invertible middle blocks `T_V` over the completions `E_V` at all finite sets `V` of
finite places, compatible with restriction: `T_V` restricts to `T_W` for `W ⊆ V`. -/
@[ext]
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
  simp [unitaryRestrict, MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_map]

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
      restrictTo (fiber_subset V blk i) (((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix _ _ (CompletionsAt E V)) a b) :=
  coe_unitaryRestrict_apply G (fiber_subset V blk i) g a b

variable {V blk}

/-- The restriction of the matrix of `x` to a fibre is the matrix of the component of `x`. -/
theorem map_restrictTo_coe (x : G.unitary ϱ V) (i : ι) :
    ((x : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
      Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)).map
      (restrictTo (fiber_subset V blk i)) =
      ((unitaryToFibers G V blk x i :
        GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E (fiber V blk i))) :
          Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ)
            (CompletionsAt E (fiber V blk i))) :=
  Matrix.ext fun a b ↦ (coe_unitaryToFibers_apply G V blk x i a b).symm

/-- The matrix over `E_V` with given components at the fibres. -/
def ofFibersMatrix (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*}
    (M : ∀ i, Matrix m m (CompletionsAt E (fiber V blk i))) : Matrix m m (CompletionsAt E V) :=
  Matrix.of fun a b ↦ ofFibers hblk fun i ↦ M i a b

/-- The entries of the glued matrix are the glued entries. -/
@[simp]
theorem ofFibersMatrix_apply (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*}
    (M : ∀ i, Matrix m m (CompletionsAt E (fiber V blk i))) (a b : m) :
    ofFibersMatrix hblk M a b = ofFibers hblk fun i ↦ M i a b :=
  (rfl)

/-- The glued matrix restricts to the given matrix at each fibre. -/
@[simp]
theorem map_restrictTo_ofFibersMatrix (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*}
    (M : ∀ i, Matrix m m (CompletionsAt E (fiber V blk i))) (i : ι) :
    (ofFibersMatrix hblk M).map (restrictTo (fiber_subset V blk i)) = M i := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.map_apply, ofFibersMatrix_apply, restrictTo_ofFibers]

/-- Two matrices over `E_V` agree when their restrictions to all the fibres agree. -/
theorem matrix_ext_restrictTo (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*}
    {M M' : Matrix m m (CompletionsAt E V)}
    (h : ∀ i, M.map (restrictTo (fiber_subset V blk i)) =
      M'.map (restrictTo (fiber_subset V blk i))) : M = M' :=
  Matrix.ext fun a b ↦ (eq_iff_restrictTo_fibers hblk).2 fun i ↦ congrFun (congrFun (h i) a) b

/-- A matrix over `E_V` is integral exactly when its restrictions to the fibres are. -/
theorem mem_matrix_integers_iff_fibers (hblk : ∀ w, blk w.conjPlace = blk w) {m : Type*} [Fintype m]
    [DecidableEq m] {M : Matrix m m (CompletionsAt E V)} :
    M ∈ (integers V).matrix ↔
      ∀ i, M.map (restrictTo (fiber_subset V blk i)) ∈ (integers (fiber V blk i)).matrix := by
  simp only [Subring.mem_matrix, Matrix.map_apply]
  exact ⟨fun h i a b ↦ (mem_integers_iff_restrictTo_fibers hblk).1 (h a b) i,
    fun h a b ↦ (mem_integers_iff_restrictTo_fibers hblk).2 fun i ↦ h i a b⟩

/-- Glue unitary matrices over the fibres to one over `E_V`. -/
noncomputable def unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (u : ∀ i, G.unitary ϱ (fiber V blk i)) : G.unitary ϱ V :=
  unitaryGroupOf.ofMatrix (TauCeti.isUnit_splitGram ϱ (G.isUnit _))
    (ofFibersMatrix hblk fun i ↦ (u i).val.val) <| by
      refine matrix_ext_restrictTo hblk fun i ↦ ?_
      rw [Matrix.map_mul, Matrix.map_mul, star_eq_conjTranspose,
        conjTranspose_map _ (restrictTo_star (fiber_subset V blk i)), ← star_eq_conjTranspose,
        map_restrictTo_ofFibersMatrix, map_restrictTo_splitGram]
      exact mem_unitaryGroupOf_iff.1 (u i).property

/-- The entries of a glued unitary matrix are the glued entries. -/
@[simp]
theorem coe_unitaryOfFibers_apply (hblk : ∀ w, blk w.conjPlace = blk w)
    (u : ∀ i, G.unitary ϱ (fiber V blk i)) (a b : TauCeti.BesselIndex ϱ κ) :
    ((unitaryOfFibers G hblk u : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
      Matrix _ _ (CompletionsAt E V)) a b =
      ofFibers hblk fun i ↦ ((u i : GL (TauCeti.BesselIndex ϱ κ)
        (CompletionsAt E (fiber V blk i))) : Matrix _ _ (CompletionsAt E (fiber V blk i))) a b := by
  rw [unitaryOfFibers, unitaryGroupOf.val_ofMatrix, ofFibersMatrix_apply]

/-- The components of a glued unitary matrix are the given ones. -/
@[simp]
theorem unitaryToFibers_unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (u : ∀ i, G.unitary ϱ (fiber V blk i)) :
    unitaryToFibers G V blk (unitaryOfFibers G hblk u) = u := by
  funext i
  refine unitaryGroupOf.ext (Matrix.ext fun a b ↦ ?_)
  rw [coe_unitaryToFibers_apply, coe_unitaryOfFibers_apply, restrictTo_ofFibers]

/-- Gluing the components of a unitary matrix gives it back. -/
@[simp]
theorem unitaryOfFibers_unitaryToFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (g : G.unitary ϱ V) :
    unitaryOfFibers G hblk (unitaryToFibers G V blk g) = g := by
  refine unitaryGroupOf.ext (Matrix.ext fun a b ↦ ?_)
  simp only [coe_unitaryOfFibers_apply, coe_unitaryToFibers_apply, ofFibers_restrictTo]

variable (V blk) in
/-- The unitary group over `E_V` is the product of the unitary groups over the fibres. -/
noncomputable def unitaryFibersEquiv (hblk : ∀ w, blk w.conjPlace = blk w) :
    G.unitary ϱ V ≃* ∀ i, G.unitary ϱ (fiber V blk i) where
  toFun := unitaryToFibers G V blk
  invFun := unitaryOfFibers G hblk
  left_inv := unitaryOfFibers_unitaryToFibers G hblk
  right_inv := unitaryToFibers_unitaryOfFibers G hblk
  map_mul' := map_mul _

/-- As a function, `unitaryFibersEquiv` is `unitaryToFibers`. -/
@[simp]
theorem coe_unitaryFibersEquiv (hblk : ∀ w, blk w.conjPlace = blk w) :
    ⇑(unitaryFibersEquiv (ϱ := ϱ) G V blk hblk) = unitaryToFibers G V blk :=
  (rfl)

/-- The inverse of `unitaryFibersEquiv` is gluing. -/
@[simp]
theorem unitaryFibersEquiv_symm_apply (hblk : ∀ w, blk w.conjPlace = blk w)
    (u : ∀ i, G.unitary ϱ (fiber V blk i)) :
    (unitaryFibersEquiv G V blk hblk).symm u = unitaryOfFibers G hblk u :=
  (rfl)

end NumberField.IsCMField.CompletionsAt

open IsDedekindDomain NumberField NumberField.IsCMField Matrix MeasureTheory Topology
open scoped NumberField.AdeleRing ENNReal NNReal

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] (G : CompatibleGram E κ) {W V : Finset (HeightOneSpectrum (𝓞 E))}

variable (ϱ) in
/-- The matrix of an element of the unitary group over `E_V` is a closed embedding. -/
theorem isClosedEmbedding_unitary_val (V : Finset (HeightOneSpectrum (𝓞 E))) :
    IsClosedEmbedding fun g : G.unitary ϱ V ↦
      ((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :=
  unitaryGroupOf.isClosedEmbedding_val
    (TauCeti.isUnit_splitGram ϱ (G.isUnit _))

/-- The unitary group over `E_V` is locally compact, being closed in the matrices. -/
instance (V : Finset (HeightOneSpectrum (𝓞 E))) :
    LocallyCompactSpace (G.unitary ϱ V) :=
  (isClosedEmbedding_unitary_val ϱ G V).locallyCompactSpace

/-- Restriction of unitary groups is continuous. -/
@[fun_prop]
theorem continuous_unitaryRestrict (h : W ⊆ V) :
    Continuous (unitaryRestrict (ϱ := ϱ) G h) := by
  refine (isClosedEmbedding_unitary_val ϱ G W).isEmbedding.continuous_iff.mpr ?_
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Function.comp_apply, coe_unitaryRestrict_apply]
  exact (continuous_restrictTo h).comp (unitaryGroupOf.continuous_val.matrix_elem a b)

variable {ι : Type*} [DecidableEq ι] (V) (blk : HeightOneSpectrum (𝓞 E) → ι)

/-- Taking the components at the fibres of a unitary matrix is continuous. -/
@[fun_prop]
theorem continuous_unitaryToFibers : Continuous (unitaryToFibers (ϱ := ϱ) G V blk) :=
  continuous_pi fun i ↦ continuous_unitaryRestrict G (fiber_subset V blk i)

variable {V blk}

/-- Gluing unitary matrices along the fibres is continuous. -/
@[fun_prop]
theorem continuous_unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w) :
    Continuous (unitaryOfFibers (ϱ := ϱ) (V := V) G hblk) := by
  refine (isClosedEmbedding_unitary_val ϱ G V).isEmbedding.continuous_iff.mpr ?_
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Function.comp_apply, coe_unitaryOfFibers_apply]
  exact (continuous_ofFibers hblk).comp (continuous_pi fun i ↦
    (unitaryGroupOf.continuous_val.matrix_elem a b).comp (continuous_apply i))

variable (V blk) in
/-- The decomposition along the fibres as an isomorphism of topological groups. -/
def unitaryFibersContinuousMulEquiv (hblk : ∀ w, blk w.conjPlace = blk w) :
    G.unitary ϱ V ≃ₜ* ∀ i, G.unitary ϱ (fiber V blk i) where
  __ := unitaryFibersEquiv G V blk hblk
  continuous_toFun := continuous_unitaryToFibers G V blk
  continuous_invFun := continuous_unitaryOfFibers G hblk

/-- The topological group isomorphism is `unitaryFibersEquiv` as a function. -/
@[simp]
theorem coe_unitaryFibersContinuousMulEquiv (hblk : ∀ w, blk w.conjPlace = blk w) :
    ⇑(unitaryFibersContinuousMulEquiv (ϱ := ϱ) G V blk hblk) = unitaryFibersEquiv G V blk hblk :=
  (rfl)

/-- The inverse of `unitaryFibersContinuousMulEquiv` is gluing. -/
@[simp]
theorem unitaryFibersContinuousMulEquiv_symm_apply (hblk : ∀ w, blk w.conjPlace = blk w)
    (u : ∀ i, G.unitary ϱ (fiber V blk i)) :
    (unitaryFibersContinuousMulEquiv G V blk hblk).symm u = unitaryOfFibers G hblk u :=
  (rfl)

variable [MeasurableSpace (CompletionsAt E V)]
  [∀ i, MeasurableSpace (CompletionsAt E (fiber V blk i))]
  [BorelSpace (G.unitary ϱ V)] [∀ i, BorelSpace (G.unitary ϱ (fiber V blk i))]

/-- The decomposition along the fibres is a measurable embedding. -/
theorem measurableEmbedding_unitaryFibersEquiv [Finite ι] (hblk : ∀ w, blk w.conjPlace = blk w) :
    MeasurableEmbedding (unitaryFibersEquiv (ϱ := ϱ) G V blk hblk) :=
  (unitaryFibersContinuousMulEquiv G V blk hblk).toHomeomorph.toMeasurableEquiv.measurableEmbedding

end NumberField.IsCMField.CompletionsAt

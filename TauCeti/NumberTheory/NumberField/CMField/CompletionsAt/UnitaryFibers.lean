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

Let `T` be an invertible middle block over `E_V = CompletionsAt E V` and `blk` a
conjugation-invariant map on places. Name the restriction of `T` to the fibre of `blk` at `i` as
`T' i` (any matrix equal to it, so that a compatible family of blocks can supply its own). Then the
unitary group of the split form `TauCeti.splitGram ϱ T` over `E_V` is the product of the unitary
groups of `TauCeti.splitGram ϱ (T' i)` over the fibres, as a topological group.

## Main definitions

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
the middle block is the lattice middle block of a filling datum; here it is any invertible block.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {W V : Finset (HeightOneSpectrum (𝓞 E))}
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E V)}

/-- Restriction of unitary groups from `E_V` to `E_W`, for a middle block `T'` over `E_W` that is
the restriction of `T`. -/
def unitaryRestrict (h : W ⊆ V) {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E W)}
    (hT' : T.map (restrictTo h) = T') :
    unitaryGroupOf (TauCeti.splitGram ϱ T) →* unitaryGroupOf (TauCeti.splitGram ϱ T') :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf
    ((TauCeti.map_splitGram (restrictTo h) ϱ T).trans (by rw [hT'])))).toMonoidHom.comp
      (unitaryGroupOf.map (restrictTo_star h))

/-- The entries of a restricted unitary matrix are the restrictions of the entries. -/
@[simp]
theorem coe_unitaryRestrict_apply (h : W ⊆ V)
    {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E W)} (hT' : T.map (restrictTo h) = T')
    (g : unitaryGroupOf (TauCeti.splitGram ϱ T)) (a b : TauCeti.BesselIndex ϱ κ) :
    ((unitaryRestrict h hT' g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E W)) :
      Matrix _ _ (CompletionsAt E W)) a b =
      restrictTo h (((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix _ _ (CompletionsAt E V)) a b) := by
  simp [unitaryRestrict, MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_map]

/-! ### The fibres -/

variable {ι : Type*} [DecidableEq ι] {blk : HeightOneSpectrum (𝓞 E) → ι}
  {T' : ∀ i, Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E (fiber V blk i))}

/-- The components of a unitary matrix over `E_V` at the fibres of `blk`, for middle blocks `T' i`
over the fibres that are the restrictions of `T`. -/
def unitaryToFibers (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    unitaryGroupOf (TauCeti.splitGram ϱ T) →* ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i)) :=
  MonoidHom.pi fun i ↦ unitaryRestrict (fiber_subset V blk i) (hT' i)

/-- The entries of a component at a fibre are the components of the entries. -/
@[simp]
theorem coe_unitaryToFibers_apply (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (g : unitaryGroupOf (TauCeti.splitGram ϱ T)) (i : ι) (a b : TauCeti.BesselIndex ϱ κ) :
    ((unitaryToFibers hT' g i : GL (TauCeti.BesselIndex ϱ κ)
      (CompletionsAt E (fiber V blk i))) : Matrix _ _ (CompletionsAt E (fiber V blk i))) a b =
      restrictTo (fiber_subset V blk i) (((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix _ _ (CompletionsAt E V)) a b) :=
  coe_unitaryRestrict_apply (fiber_subset V blk i) (hT' i) g a b

/-- The restriction of the matrix of `x` to a fibre is the matrix of the component of `x`. -/
theorem map_restrictTo_coe (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (x : unitaryGroupOf (TauCeti.splitGram ϱ T)) (i : ι) :
    ((x : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
      Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)).map
      (restrictTo (fiber_subset V blk i)) =
      ((unitaryToFibers hT' x i :
        GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E (fiber V blk i))) :
          Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ)
            (CompletionsAt E (fiber V blk i))) :=
  Matrix.ext fun a b ↦ (coe_unitaryToFibers_apply hT' x i a b).symm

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
noncomputable def unitaryOfFibers (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (u : ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i))) :
    unitaryGroupOf (TauCeti.splitGram ϱ T) :=
  unitaryGroupOf.ofMatrix (TauCeti.isUnit_splitGram ϱ hT)
    (ofFibersMatrix hblk fun i ↦ (u i).val.val) <| by
      refine matrix_ext_restrictTo hblk fun i ↦ ?_
      rw [Matrix.map_mul, Matrix.map_mul, star_eq_conjTranspose,
        conjTranspose_map _ (restrictTo_star (fiber_subset V blk i)), ← star_eq_conjTranspose,
        map_restrictTo_ofFibersMatrix, TauCeti.map_splitGram, hT']
      exact mem_unitaryGroupOf_iff.1 (u i).property

/-- The entries of a glued unitary matrix are the glued entries. -/
@[simp]
theorem coe_unitaryOfFibers_apply (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (u : ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i))) (a b : TauCeti.BesselIndex ϱ κ) :
    ((unitaryOfFibers hT hblk hT' u : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
      Matrix _ _ (CompletionsAt E V)) a b =
      ofFibers hblk fun i ↦ ((u i : GL (TauCeti.BesselIndex ϱ κ)
        (CompletionsAt E (fiber V blk i))) : Matrix _ _ (CompletionsAt E (fiber V blk i))) a b := by
  rw [unitaryOfFibers, unitaryGroupOf.val_ofMatrix, ofFibersMatrix_apply]

/-- The components of a glued unitary matrix are the given ones. -/
@[simp]
theorem unitaryToFibers_unitaryOfFibers (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (u : ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i))) :
    unitaryToFibers hT' (unitaryOfFibers hT hblk hT' u) = u := by
  funext i
  refine unitaryGroupOf.ext (Matrix.ext fun a b ↦ ?_)
  rw [coe_unitaryToFibers_apply, coe_unitaryOfFibers_apply, restrictTo_ofFibers]

/-- Gluing the components of a unitary matrix gives it back. -/
@[simp]
theorem unitaryOfFibers_unitaryToFibers (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (g : unitaryGroupOf (TauCeti.splitGram ϱ T)) :
    unitaryOfFibers hT hblk hT' (unitaryToFibers hT' g) = g := by
  refine unitaryGroupOf.ext (Matrix.ext fun a b ↦ ?_)
  simp only [coe_unitaryOfFibers_apply, coe_unitaryToFibers_apply, ofFibers_restrictTo]

/-- The unitary group over `E_V` is the product of the unitary groups over the fibres. -/
noncomputable def unitaryFibersEquiv (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    unitaryGroupOf (TauCeti.splitGram ϱ T) ≃* ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i)) where
  toFun := unitaryToFibers hT'
  invFun := unitaryOfFibers hT hblk hT'
  left_inv := unitaryOfFibers_unitaryToFibers hT hblk hT'
  right_inv := unitaryToFibers_unitaryOfFibers hT hblk hT'
  map_mul' := map_mul _

/-- As a function, `unitaryFibersEquiv` is `unitaryToFibers`. -/
@[simp]
theorem coe_unitaryFibersEquiv (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    ⇑(unitaryFibersEquiv (ϱ := ϱ) hT hblk hT') = unitaryToFibers hT' :=
  (rfl)

/-- The inverse of `unitaryFibersEquiv` is gluing. -/
@[simp]
theorem unitaryFibersEquiv_symm_apply (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (u : ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i))) :
    (unitaryFibersEquiv hT hblk hT').symm u = unitaryOfFibers hT hblk hT' u :=
  (rfl)

end NumberField.IsCMField.CompletionsAt

open IsDedekindDomain NumberField NumberField.IsCMField Matrix MeasureTheory Topology
open scoped NumberField.AdeleRing ENNReal NNReal

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {W V : Finset (HeightOneSpectrum (𝓞 E))}
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E V)}

variable (ϱ) in
/-- For an invertible middle block, the matrix of an element of the unitary group over `E_V` is a
closed embedding. -/
theorem isClosedEmbedding_unitary_val (hT : IsUnit T) :
    IsClosedEmbedding fun g : unitaryGroupOf (TauCeti.splitGram ϱ T) ↦
      ((g : GL (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :
        Matrix (TauCeti.BesselIndex ϱ κ) (TauCeti.BesselIndex ϱ κ) (CompletionsAt E V)) :=
  unitaryGroupOf.isClosedEmbedding_val (TauCeti.isUnit_splitGram ϱ hT)

variable (ϱ) in
/-- For an invertible middle block, the unitary group over `E_V` is locally compact, being closed
in the matrices. -/
theorem locallyCompactSpace_unitary (hT : IsUnit T) :
    LocallyCompactSpace (unitaryGroupOf (TauCeti.splitGram ϱ T)) :=
  (isClosedEmbedding_unitary_val ϱ hT).locallyCompactSpace

/-- Restriction of unitary groups is continuous. -/
@[fun_prop]
theorem continuous_unitaryRestrict (hT : IsUnit T) (h : W ⊆ V)
    {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E W)} (hT' : T.map (restrictTo h) = T') :
    Continuous (unitaryRestrict (ϱ := ϱ) h hT') := by
  refine (isClosedEmbedding_unitary_val ϱ
    (hT' ▸ hT.map (restrictTo h).mapMatrix)).isEmbedding.continuous_iff.mpr ?_
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Function.comp_apply, coe_unitaryRestrict_apply]
  exact (continuous_restrictTo h).comp (unitaryGroupOf.continuous_val.matrix_elem a b)

variable {ι : Type*} [DecidableEq ι] {blk : HeightOneSpectrum (𝓞 E) → ι}
  {T' : ∀ i, Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E (fiber V blk i))}

/-- Taking the components at the fibres of a unitary matrix is continuous. -/
@[fun_prop]
theorem continuous_unitaryToFibers (hT : IsUnit T)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    Continuous (unitaryToFibers (ϱ := ϱ) hT') :=
  continuous_pi fun i ↦ continuous_unitaryRestrict hT (fiber_subset V blk i) (hT' i)

/-- Gluing unitary matrices along the fibres is continuous. -/
@[fun_prop]
theorem continuous_unitaryOfFibers (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    Continuous (unitaryOfFibers (ϱ := ϱ) hT hblk hT') := by
  refine (isClosedEmbedding_unitary_val ϱ hT).isEmbedding.continuous_iff.mpr ?_
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Function.comp_apply, coe_unitaryOfFibers_apply]
  exact (continuous_ofFibers hblk).comp (continuous_pi fun i ↦
    (unitaryGroupOf.continuous_val.matrix_elem a b).comp (continuous_apply i))

/-- The decomposition along the fibres as an isomorphism of topological groups. -/
def unitaryFibersContinuousMulEquiv (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    unitaryGroupOf (TauCeti.splitGram ϱ T) ≃ₜ*
      ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i)) where
  __ := unitaryFibersEquiv hT hblk hT'
  continuous_toFun := continuous_unitaryToFibers hT hT'
  continuous_invFun := continuous_unitaryOfFibers hT hblk hT'

/-- The topological group isomorphism is `unitaryFibersEquiv` as a function. -/
@[simp]
theorem coe_unitaryFibersContinuousMulEquiv (hT : IsUnit T) (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    ⇑(unitaryFibersContinuousMulEquiv (ϱ := ϱ) hT hblk hT') = unitaryFibersEquiv hT hblk hT' :=
  (rfl)

/-- The inverse of `unitaryFibersContinuousMulEquiv` is gluing. -/
@[simp]
theorem unitaryFibersContinuousMulEquiv_symm_apply (hT : IsUnit T)
    (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    (u : ∀ i, unitaryGroupOf (TauCeti.splitGram ϱ (T' i))) :
    (unitaryFibersContinuousMulEquiv hT hblk hT').symm u = unitaryOfFibers hT hblk hT' u :=
  (rfl)

variable [MeasurableSpace (CompletionsAt E V)]
  [∀ i, MeasurableSpace (CompletionsAt E (fiber V blk i))]
  [BorelSpace (unitaryGroupOf (TauCeti.splitGram ϱ T))]
  [∀ i, BorelSpace (unitaryGroupOf (TauCeti.splitGram ϱ (T' i)))]

/-- The decomposition along the fibres is a measurable embedding. -/
theorem measurableEmbedding_unitaryFibersEquiv [Finite ι] (hT : IsUnit T)
    (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) :
    MeasurableEmbedding (unitaryFibersEquiv (ϱ := ϱ) hT hblk hT') :=
  (unitaryFibersContinuousMulEquiv hT hblk hT').toHomeomorph.toMeasurableEquiv.measurableEmbedding

end NumberField.IsCMField.CompletionsAt

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt.Fibers
public import TauCeti.Data.Matrix.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Pi

/-!
# The unitary group over the completions at finitely many places along fibres

Let `J` be a square matrix over `E_V = CompletionsAt E V` and `blk` a conjugation-invariant map on
places. Name the restriction of `J` to the fibre of `blk` at `i` as `J' i` (any matrix equal to it,
so that a compatible family of forms can supply its own). Then the unitary group
`Matrix.unitaryGroupOf J` over `E_V` is the product of the unitary groups of the `J' i` over the
fibres, as a topological group. The form `J` need not be invertible.

## Main definitions

* `NumberField.IsCMField.CompletionsAt.unitaryRestrict`: restriction of unitary groups.
* `NumberField.IsCMField.CompletionsAt.unitaryFibersEquiv`: the group isomorphism from the unitary
  group over `E_V` to the product of the unitary groups over the fibres, the case of `fibersEquiv`
  of the general `Matrix.unitaryGroupOf.piEquiv`.
* `NumberField.IsCMField.CompletionsAt.unitaryFibersContinuousMulEquiv`: the same as an
  isomorphism of topological groups, from `Matrix.unitaryGroupOf.piContinuousMulEquiv`.

## Main results

* `NumberField.IsCMField.CompletionsAt.measurableEmbedding_unitaryFibersEquiv`: for Borel
  measurable structures on the unitary groups, the decomposition is a measurable embedding.

## Provenance

Adapted from `toFibers`, `toFibers_apply`, `toFibers_surjective` and the product Haar measure part
of `src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the form is the split form of the lattice middle block of a filling datum; here it is any matrix.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable {n : Type*} [Fintype n] [DecidableEq n] {W V : Finset (HeightOneSpectrum (𝓞 E))}
  {J : Matrix n n (CompletionsAt E V)}

/-- Restriction of unitary groups from `E_V` to `E_W`, for a form `J'` over `E_W` that is the
restriction of `J`. -/
def unitaryRestrict (h : W ⊆ V) {J' : Matrix n n (CompletionsAt E W)}
    (hJ' : J.map (restrictTo h) = J') : unitaryGroupOf J →* unitaryGroupOf J' :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf hJ')).toMonoidHom.comp
    (unitaryGroupOf.map (restrictTo_star h))

/-- The entries of a restricted unitary matrix are the restrictions of the entries. -/
@[simp]
theorem coe_unitaryRestrict_apply (h : W ⊆ V) {J' : Matrix n n (CompletionsAt E W)}
    (hJ' : J.map (restrictTo h) = J') (g : unitaryGroupOf J) (a b : n) :
    ((unitaryRestrict h hJ' g : GL n (CompletionsAt E W)) : Matrix n n (CompletionsAt E W)) a b =
      restrictTo h (((g : GL n (CompletionsAt E V)) : Matrix n n (CompletionsAt E V)) a b) := by
  simp [unitaryRestrict, MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_map]

/-- Restriction of unitary groups is continuous. -/
@[fun_prop]
theorem continuous_unitaryRestrict (h : W ⊆ V) {J' : Matrix n n (CompletionsAt E W)}
    (hJ' : J.map (restrictTo h) = J') : Continuous (unitaryRestrict h hJ') :=
  continuous_induced_rng.2 <|
    ((continuous_restrictTo h).generalLinearGroup_map.comp continuous_subtypeVal).congr fun g ↦
      Units.ext <| Matrix.ext fun a b ↦ by simp

/-! ### The fibres -/

variable {ι : Type*} [DecidableEq ι] {blk : HeightOneSpectrum (𝓞 E) → ι}
  {J' : ∀ i, Matrix n n (CompletionsAt E (fiber V blk i))}

/-- The components of a unitary matrix over `E_V` at the fibres of `blk`, for forms `J' i` over the
fibres that are the restrictions of `J`. -/
def unitaryToFibers (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    unitaryGroupOf J →* ∀ i, unitaryGroupOf (J' i) :=
  MonoidHom.pi fun i ↦ unitaryRestrict (fiber_subset V blk i) (hJ' i)

/-- The entries of a component at a fibre are the components of the entries. -/
@[simp]
theorem coe_unitaryToFibers_apply (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i)
    (g : unitaryGroupOf J) (i : ι) (a b : n) :
    ((unitaryToFibers hJ' g i : GL n (CompletionsAt E (fiber V blk i))) :
      Matrix n n (CompletionsAt E (fiber V blk i))) a b =
      restrictTo (fiber_subset V blk i)
        (((g : GL n (CompletionsAt E V)) : Matrix n n (CompletionsAt E V)) a b) :=
  coe_unitaryRestrict_apply (fiber_subset V blk i) (hJ' i) g a b

/-- The restriction of the matrix of `x` to a fibre is the matrix of the component of `x`. -/
theorem map_restrictTo_coe (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i)
    (x : unitaryGroupOf J) (i : ι) :
    ((x : GL n (CompletionsAt E V)) : Matrix n n (CompletionsAt E V)).map
      (restrictTo (fiber_subset V blk i)) =
      ((unitaryToFibers hJ' x i : GL n (CompletionsAt E (fiber V blk i))) :
        Matrix n n (CompletionsAt E (fiber V blk i))) :=
  Matrix.ext fun a b ↦ (coe_unitaryToFibers_apply hJ' x i a b).symm

/-- Taking the components at the fibres of a unitary matrix is continuous. -/
@[fun_prop]
theorem continuous_unitaryToFibers (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    Continuous (unitaryToFibers hJ') :=
  continuous_pi fun i ↦ continuous_unitaryRestrict (fiber_subset V blk i) (hJ' i)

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

/-- The unitary group over `E_V` is the product of the unitary groups over the fibres:
`Matrix.unitaryGroupOf.piEquiv` for the ring isomorphism `fibersEquiv`. -/
def unitaryFibersEquiv (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    unitaryGroupOf J ≃* ∀ i, unitaryGroupOf (J' i) :=
  unitaryGroupOf.piEquiv (fibersEquiv V blk hblk) (fun r i ↦ by simp)
    fun i ↦ by simpa using hJ' i

/-- As a function, `unitaryFibersEquiv` is `unitaryToFibers`. -/
@[simp]
theorem coe_unitaryFibersEquiv (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    ⇑(unitaryFibersEquiv hblk hJ') = unitaryToFibers hJ' :=
  funext fun g ↦ funext fun i ↦ unitaryGroupOf.ext <| Matrix.ext fun a b ↦ by
    simp [unitaryFibersEquiv]

/-- Glue unitary matrices over the fibres to one over `E_V`: the inverse of
`unitaryFibersEquiv`. -/
def unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i)
    (u : ∀ i, unitaryGroupOf (J' i)) : unitaryGroupOf J :=
  (unitaryFibersEquiv hblk hJ').symm u

/-- The inverse of `unitaryFibersEquiv` is gluing. -/
@[simp]
theorem unitaryFibersEquiv_symm_apply (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i)
    (u : ∀ i, unitaryGroupOf (J' i)) :
    (unitaryFibersEquiv hblk hJ').symm u = unitaryOfFibers hblk hJ' u :=
  (rfl)

/-- The entries of a glued unitary matrix are the glued entries. -/
@[simp]
theorem coe_unitaryOfFibers_apply (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i)
    (u : ∀ i, unitaryGroupOf (J' i)) (a b : n) :
    ((unitaryOfFibers hblk hJ' u : GL n (CompletionsAt E V)) :
      Matrix n n (CompletionsAt E V)) a b =
      ofFibers hblk fun i ↦ ((u i : GL n (CompletionsAt E (fiber V blk i))) :
        Matrix n n (CompletionsAt E (fiber V blk i))) a b := by
  simp [unitaryOfFibers, unitaryFibersEquiv, -unitaryFibersEquiv_symm_apply]

/-- The components of a glued unitary matrix are the given ones. -/
@[simp]
theorem unitaryToFibers_unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i)
    (u : ∀ i, unitaryGroupOf (J' i)) :
    unitaryToFibers hJ' (unitaryOfFibers hblk hJ' u) = u := by
  rw [← coe_unitaryFibersEquiv hblk, ← unitaryFibersEquiv_symm_apply, MulEquiv.apply_symm_apply]

/-- Gluing the components of a unitary matrix gives it back. -/
@[simp]
theorem unitaryOfFibers_unitaryToFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) (g : unitaryGroupOf J) :
    unitaryOfFibers hblk hJ' (unitaryToFibers hJ' g) = g := by
  rw [← coe_unitaryFibersEquiv hblk, ← unitaryFibersEquiv_symm_apply, MulEquiv.symm_apply_apply]

/-- The decomposition along the fibres as an isomorphism of topological groups:
`Matrix.unitaryGroupOf.piContinuousMulEquiv` for the ring isomorphism `fibersEquiv`. -/
def unitaryFibersContinuousMulEquiv (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    unitaryGroupOf J ≃ₜ* ∀ i, unitaryGroupOf (J' i) :=
  unitaryGroupOf.piContinuousMulEquiv (fibersEquiv V blk hblk)
    (by simpa using continuous_toFibers V blk) (by simpa using continuous_ofFibers hblk)
    (fun r i ↦ by simp) fun i ↦ by simpa using hJ' i

/-- The topological group isomorphism is `unitaryFibersEquiv` as a function. -/
@[simp]
theorem coe_unitaryFibersContinuousMulEquiv (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    ⇑(unitaryFibersContinuousMulEquiv hblk hJ') = unitaryFibersEquiv hblk hJ' :=
  unitaryGroupOf.coe_piContinuousMulEquiv _ _ _ _

/-- The inverse of `unitaryFibersContinuousMulEquiv` is gluing. -/
@[simp]
theorem unitaryFibersContinuousMulEquiv_symm_apply (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i)
    (u : ∀ i, unitaryGroupOf (J' i)) :
    (unitaryFibersContinuousMulEquiv hblk hJ').symm u = unitaryOfFibers hblk hJ' u :=
  congrFun (unitaryGroupOf.coe_piContinuousMulEquiv_symm _ _ _ _) u

/-- Gluing unitary matrices along the fibres is continuous. -/
@[fun_prop]
theorem continuous_unitaryOfFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    Continuous (unitaryOfFibers hblk hJ') :=
  (unitaryFibersContinuousMulEquiv hblk hJ').symm.continuous.congr
    (unitaryFibersContinuousMulEquiv_symm_apply hblk hJ')

variable [MeasurableSpace (CompletionsAt E V)]
  [∀ i, MeasurableSpace (CompletionsAt E (fiber V blk i))]
  [BorelSpace (unitaryGroupOf J)] [∀ i, BorelSpace (unitaryGroupOf (J' i))]

/-- The decomposition along the fibres is a measurable embedding. -/
theorem measurableEmbedding_unitaryFibersEquiv [Finite ι] (hblk : ∀ w, blk w.conjPlace = blk w)
    (hJ' : ∀ i, J.map (restrictTo (fiber_subset V blk i)) = J' i) :
    MeasurableEmbedding (unitaryFibersEquiv hblk hJ') := by
  rw [← coe_unitaryFibersContinuousMulEquiv]
  exact (unitaryFibersContinuousMulEquiv hblk hJ').toHomeomorph.measurableEmbedding

end NumberField.IsCMField.CompletionsAt

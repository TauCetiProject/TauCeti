/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Standard
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import Mathlib.Algebra.Order.Group.Action.End
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.Topology.Algebra.GroupAction.Discrete
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Lattice classes over a nonarchimedean local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪[F]`. The group `GL_n(F)` acts on
the homothety classes of `𝒪[F]`-lattices in `Fⁿ`. The orbit maps of this action are locally
constant, and the stabilizers are compact modulo the centre.

## Main results

* `TauCeti.LatticeClass.isLocallyConstant_glToGraphIso_apply`: the orbit maps are locally constant.
* `TauCeti.LatticeClass.isCompact_setOf_glToGraphIso_apply_eq_and_normalizedValuation_det_eq`: the
  elements which carry one lattice class to another and have determinant of a given valuation form a
  compact set.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.
-/

public section

open Matrix Set ValuativeRel
open Matrix.GeneralLinearGroup (det)

open scoped Pointwise MatrixGroups

namespace TauCeti.LatticeClass

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orbit maps of `GL_n(F)` on lattice classes are locally constant. -/
theorem isLocallyConstant_glToGraphIso_apply (x : LatticeClass 𝒪[F] F (ι → F)) :
    IsLocallyConstant fun g : GL ι F ↦ glToGraphIso 𝒪[F] F ι g x := by
  obtain ⟨h, rfl⟩ := exists_glToGraphIso_apply_eq (mk (stdLattice 𝒪[F] F ι)) x
  -- The stabilizer of the standard vertex contains the open subgroup `GL_n(𝒪)`.
  have hstd : IsLocallyConstant fun g : GL ι F ↦
      glToGraphIso 𝒪[F] F ι g (mk (stdLattice 𝒪[F] F ι)) := by
    let _ : MulAction (GL ι F) (LatticeClass 𝒪[F] F (ι → F)) :=
      .compHom _ (glToGraphIso 𝒪[F] F ι)
    have hle : HeckeRing.GLn.integralGL 𝒪[F] F ι ≤
        MulAction.stabilizer (GL ι F) (mk (stdLattice 𝒪[F] F ι)) := fun k hk ↦
      glToGraphIso_apply_mk_stdLattice_eq_iff.2 ⟨1, k, hk, by rw [map_one, one_mul]⟩
    -- The action just defined is by definition that through `glToGraphIso`.
    exact isLocallyConstant_smul_of_isOpen_stabilizer
      (Subgroup.isOpen_mono hle (HeckeRing.GLn.isOpen_integralGL_integer F ι))
  simpa only [Function.comp_def, map_mul, RelIso.mul_apply] using
    hstd.comp_continuous (continuous_mul_const h)

/-- The elements of `GL_n(F)` which carry one lattice class to another and have determinant of a
given valuation form a compact set. -/
theorem isCompact_setOf_glToGraphIso_apply_eq_and_normalizedValuation_det_eq
    (x y : LatticeClass 𝒪[F] F (ι → F)) (n : ℤ) :
    IsCompact {g : GL ι F | glToGraphIso 𝒪[F] F ι g x = y ∧
      normalizedValuation F (det g) = .ofAdd n} := by
  cases isEmpty_or_nonempty ι
  · exact (Set.toFinite _).isCompact
  have hclosed : IsClosed {g : GL ι F | glToGraphIso 𝒪[F] F ι g x = y ∧
      normalizedValuation F (det g) = .ofAdd n} :=
    ((isLocallyConstant_glToGraphIso_apply x).isClosed_fiber y).inter
      (isClosed_singleton.preimage ((TauCeti.continuous_normalizedValuation F).comp
        GeneralLinearGroup.continuous_det))
  obtain ⟨h, rfl⟩ := exists_glToGraphIso_apply_eq (mk (stdLattice 𝒪[F] F ι)) x
  obtain ⟨h', rfl⟩ := exists_glToGraphIso_apply_eq (mk (stdLattice 𝒪[F] F ι)) y
  -- After translation, the set consists of products `a k` with `k ∈ GL_n(𝒪)` and `a` a scalar of
  -- fixed valuation.
  let m : ℤ := (n + (normalizedValuation F (det h)).toAdd -
    (normalizedValuation F (det h')).toAdd) / Fintype.card ι
  refine (((((isCompact_valuationShell (K := F) m).image
    (GeneralLinearGroup.continuous_scalar (n := ι))).mul
    (HeckeRing.GLn.isCompact_integralGL_integer F ι)).image
      ((continuous_const_mul h').mul_const h⁻¹))).of_isClosed_subset hclosed ?_
  rintro g ⟨hg, hdet⟩
  have hfix : glToGraphIso 𝒪[F] F ι (h'⁻¹ * g * h) (mk (stdLattice 𝒪[F] F ι)) =
      mk (stdLattice 𝒪[F] F ι) := by
    simp [hg]
  obtain ⟨a, k, hk, hak⟩ := glToGraphIso_apply_mk_stdLattice_eq_iff.1 hfix
  have hval := congrArg (fun g ↦ (normalizedValuation F (det g)).toAdd) hak
  simp only [map_mul, map_inv, hdet, GeneralLinearGroup.det_scalar, map_pow,
    HeckeRing.GLn.normalizedValuation_det_eq_one_of_mem_integralGL hk, mul_one, toAdd_mul,
    toAdd_inv, toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at hval
  have ha : a ∈ valuationShell F m := by
    rw [mem_valuationShell]
    refine (Int.ediv_eq_of_eq_mul_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ?_).symm
    linarith
  refine ⟨h'⁻¹ * g * h, hak ▸ mul_mem_mul (mem_image_of_mem _ ha) hk, ?_⟩
  simp [mul_assoc]

end TauCeti.LatticeClass

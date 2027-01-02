/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.Monoidal.Homology.Coefficients.Basic
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import TauCeti.Algebra.Category.ModuleCat.Flat.TensorKernel
import TauCeti.Algebra.Homology.ModuleCat.Exact
import TauCeti.Algebra.Homology.ModuleCat.FlatCycles

/-!
# Homology with arbitrary coefficients and flat higher homology

Let `K` be a complex of modules over a commutative ring `R`, of any shape `c`.
If the term and opcycles at `c.next i` are flat, then for every `R`-module `M` the
canonical map from the tensor product of homology in degree `i` with `M` to the
homology of `K ⊗ M` in degree `i` is an isomorphism.

For a bounded above cochain complex indexed by `ℤ`, suppose the terms and homology
are flat in every degree strictly greater than `i`. The term at `i + 1` is then flat
by hypothesis, and descending induction gives flat opcycles there. Thus the comparison
is an isomorphism without any flatness assumption in degree `i`.

For a chain complex indexed by `ℕ` which has flat terms in the degrees below `n` and is exact in the
degrees at most `n`, the opcycles in the degrees at most `n` are flat. So `K ⊗ M` is exact in degree
`n`, see
`ChainComplex.exactAt_mapHomologicalComplex_tensorRight_of_exactAt`.

The algebra case is treated by
`HomologicalComplex.homologyBaseChange_bijective_of_flat_quotient` in
`TauCeti.Algebra.Homology.ModuleCat.FlatQuotient`. We adapt the quotient identification
and the application of `CochainComplex.flat_opcycles_of_flat_homology_of_isStrictlyLE`
from the proof of `CochainComplex.homologyBaseChange_bijective_of_flat_homology_of_isStrictlyLE`
there, by the Tau Ceti contributors.

Adapted from Richard Eager’s unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory MonoidalCategory HomologicalComplex

universe u

variable {R : Type u} [CommRing R]

/-- The coefficient comparison is invertible if the next term and its opcycles are flat. -/
theorem HomologicalComplex.isIso_homologyTensorToHomology_of_flat_opcycles
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{u} R) c)
    (i : ι) [Module.Flat R (K.X (c.next i))] [Module.Flat R (K.opcycles (c.next i))]
    (M : ModuleCat.{u} R) : IsIso (K.homologyTensorToHomology M i) := by
  by_cases hi : c.Rel i (c.next i)
  · have := K.flat_range_d_of_flat_opcycles i (c.next i)
    have : Module.Flat R (K.X (c.next i) ⧸ LinearMap.range (K.d i (c.next i)).hom) :=
      .of_linearEquiv ((K.moduleCat_exact_d_pOpcycles (c.prev_eq' hi)).linearEquivOfSurjective
        (K.moduleCat_pOpcycles_surjective (c.next i)))
    have := ModuleCat.preservesLimit_tensorLeft_of_flat_range_of_flat_quotient
      (K.d i (c.next i)) M
    have : (tensorRight M).PreservesLeftHomologyOf (K.sc i) :=
      ⟨fun _ ↦ ⟨inferInstanceAs (Limits.PreservesLimit
        (Limits.parallelPair (K.d i (c.next i)) 0) (tensorRight M)), inferInstance⟩⟩
    exact K.isIso_homologyTensorToHomology_of_preservesLeftHomologyOf M i
  · exact K.isIso_homologyTensorToHomology_of_d_eq_zero M i (K.shape _ _ hi)

/-- Suppose a bounded above cochain complex has both flat terms and flat homology in
every degree strictly greater than `i`. Then the comparison in degree `i` from the tensor
product of homology to homology with coefficients is an isomorphism for every module. -/
theorem CochainComplex.isIso_homologyTensorToHomology_of_flat_homology_of_isStrictlyLE
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n i : ℤ) [K.IsStrictlyLE n]
    (hX : ∀ j, i < j → Module.Flat R (K.X j)) (hH : ∀ j, i < j → Module.Flat R (K.homology j))
    (M : ModuleCat.{u} R) : IsIso (K.homologyTensorToHomology M i) := by
  have hi : i < (ComplexShape.up ℤ).next i := by simp
  have := hX _ hi
  have := K.flat_opcycles_of_flat_homology_of_isStrictlyLE n _ (fun j hj ↦ hX j (hi.trans hj))
    fun j hj ↦ hH j (hi.trans_le hj)
  exact K.isIso_homologyTensorToHomology_of_flat_opcycles i M

/-- If a chain complex of modules has flat terms in the degrees below `n` and is exact in the degrees
at most `n`, then it stays exact in degree `n` after the tensor product with any module. -/
theorem ChainComplex.exactAt_mapHomologicalComplex_tensorRight_of_exactAt
    (K : ChainComplex (ModuleCat.{u} R) ℕ) {n : ℕ} (hX : ∀ p < n, Module.Flat R (K.X p))
    (hK : ∀ p ≤ n, K.ExactAt p) (M : ModuleCat.{u} R) :
    (((tensorRight M).mapHomologicalComplex _).obj K).ExactAt n := by
  have : IsIso (K.homologyTensorToHomology M n) := by
    cases n with
    | zero => exact K.isIso_homologyTensorToHomology_of_d_eq_zero M 0 (K.shape _ _ (by simp))
    | succ n =>
      have hn : (ComplexShape.down ℕ).next (n + 1) = n := by simp
      have : Module.Flat R (K.X ((ComplexShape.down ℕ).next (n + 1))) := by
        rw [hn]
        exact hX n n.lt_succ_self
      have : Module.Flat R (K.opcycles ((ComplexShape.down ℕ).next (n + 1))) :=
        K.flat_opcycles_of_flat_homology _ (fun q hq ↦ hX q (by omega)) fun q hq ↦
          have := ModuleCat.subsingleton_of_isZero (hK q (by omega)).isZero_homology
          inferInstance
      exact K.isIso_homologyTensorToHomology_of_flat_opcycles (n + 1) M
  rw [exactAt_iff_isZero_homology]
  exact ((tensorRight M).map_isZero (hK n le_rfl).isZero_homology).of_iso
    (asIso (K.homologyTensorToHomology M n)).symm

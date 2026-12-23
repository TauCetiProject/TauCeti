/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basic
import Mathlib.Data.List.FinRange
import TauCeti.CategoryTheory.Abelian.Subobject.Coatom
import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder

/-!
# The Jordan–Hölder theorem for finite flags

Two finite flags of isomorphic objects of an abelian category whose factors are all simple have the
same factors, up to permutation and isomorphism. The stages of such a flag form a composition series
of subobjects, so this follows from the Jordan–Hölder theorem for subobjects,
`CategoryTheory.Subobject.jordan_holder`.

`TauCeti.ExactStructure.FiniteFlag.perm_factors_of_iso` has the same conclusion for flags in an
essentially small exact category whose factors have linearly independent classes in exact `K₀`. The
theorem here assumes neither smallness nor independence.

## Main results

* `TauCeti.ExactStructure.FiniteFlag.perm_factors_of_simple`: the Jordan–Hölder theorem for flags.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure.FiniteFlag

variable {C : Type*} [Category* C] [Abelian C] {P Q : ObjectProperty C} {X Y : C} {n m : ℕ}

/-- Consecutive stages of a flag, as subobjects of the ambient object. -/
private theorem mk_le_mk (F : FiniteFlag (abelian C) P X n) (i : Fin n) :
    Subobject.mk (F.filtration.ι.app i.castSucc) ≤ Subobject.mk (F.filtration.ι.app i.succ) :=
  Subobject.mk_le_mk_of_comm (F.filtration.flagStep i) (F.filtration.flagStep_ι_app i)

/-- The quotient of consecutive stages, computed with subobjects, is the factor of the flag. -/
private theorem nonempty_cokernel_iso_piece (F : FiniteFlag (abelian C) P X n) (i : Fin n) :
    Nonempty (cokernel (Subobject.ofLE _ _ (F.mk_le_mk i)) ≅ F.piece i) := by
  have hS := (abelian_conflation _).mp (F.conflation i)
  have := hS.epi_g
  refine ⟨cokernel.mapIso _ (F.filtration.flagStep i) (Subobject.underlyingIso _)
    (Subobject.underlyingIso _) ?_ ≪≫
      (cokernelIsCokernel _).coconePointUniqueUpToIso hS.exact.gIsCokernel⟩
  rw [← cancel_mono (F.filtration.ι.app i.succ)]
  simp

/-- The stages of a flag with simple factors form a composition series of subobjects. -/
private noncomputable def compositionSeries (F : FiniteFlag (abelian C) P X n)
    (hF : ∀ i, Simple (F.piece i)) : CompositionSeries (Subobject X) where
  length := n
  toFun i := Subobject.mk (F.filtration.ι.app i)
  -- In the Jordan–Hölder lattice of a modular lattice, `IsMaximal` is `⋖` by definition.
  step i := (Subobject.covBy_iff_simple_cokernel (F.mk_le_mk i)).mpr
    (have := hF i; Simple.of_iso (F.nonempty_cokernel_iso_piece i).some)

/-- The composition series of a flag starts at `⊥`. -/
private theorem head_compositionSeries (F : FiniteFlag (abelian C) P X n)
    (hF : ∀ i, Simple (F.piece i)) : (F.compositionSeries hF).head = ⊥ := by
  -- The first term is the stage at `0` by definition of `compositionSeries`.
  change Subobject.mk (F.filtration.ι.app (0 : Fin (n + 1))) = ⊥
  exact Subobject.mk_eq_bot_iff_zero.mpr (F.bottom.eq_of_src _ _)

/-- The composition series of a flag ends at `⊤`. -/
private theorem last_compositionSeries (F : FiniteFlag (abelian C) P X n)
    (hF : ∀ i, Simple (F.piece i)) : (F.compositionSeries hF).last = ⊤ := by
  have := F.top
  -- The last term is the stage at `n` by definition of `compositionSeries`.
  change Subobject.mk (F.filtration.ι.app (Fin.last n)) = ⊤
  exact Subobject.mk_eq_top_of_isIso _

/-- **The Jordan–Hölder theorem for finite flags** in an abelian category: two flags of isomorphic
objects whose factors are simple have the same factors, up to permutation and isomorphism. -/
theorem perm_factors_of_simple (F : FiniteFlag (abelian C) P X n)
    (G : FiniteFlag (abelian C) Q Y m) (e : X ≅ Y) (hF : ∀ i, Simple (F.piece i))
    (hG : ∀ i, Simple (G.piece i)) : F.factors.Perm G.factors := by
  -- Transport `F` to `Y`; this does not change its factors.
  have hF' (i) : Simple ((F.ofIso e).piece i) := by rw [piece_ofIso]; exact hF i
  obtain ⟨σ, hσ⟩ := Subobject.jordan_holder ((F.ofIso e).compositionSeries hF')
    (G.compositionSeries hG) (by rw [head_compositionSeries, head_compositionSeries])
    (by rw [last_compositionSeries, last_compositionSeries])
  -- The lengths of the two series are `n` and `m` by definition.
  change Fin n ≃ Fin m at σ
  obtain rfl : n = m := Fin.equiv_iff_eq.mp ⟨σ⟩
  have h : (fun i => toSkeleton (F.piece i)) = (fun i => toSkeleton (G.piece i)) ∘ σ := by
    funext i
    rw [Function.comp_apply, toSkeleton_eq_toSkeleton_iff, ← piece_ofIso F e]
    exact ⟨((F.ofIso e).nonempty_cokernel_iso_piece i).some.symm ≪≫ (hσ i).some ≪≫
      (G.nonempty_cokernel_iso_piece (σ i)).some⟩
  rw [factors_def, factors_def, h]
  exact Equiv.Perm.ofFn_comp_perm σ _

end TauCeti.ExactStructure.FiniteFlag

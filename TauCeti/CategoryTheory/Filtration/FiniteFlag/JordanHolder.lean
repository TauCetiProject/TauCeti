/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basic
import Mathlib.Data.List.FinRange
import TauCeti.CategoryTheory.Abelian.Subobject.Coatom

/-!
# The Jordan–Hölder theorem for finite flags

Let `C` be an abelian category, and consider finite flags for any exact structure on `C`. The stages
of a flag whose factors are all simple form a composition series of subobjects, with the same
factors. So the Jordan–Hölder theorem for subobjects, `CategoryTheory.Subobject.jordan_holder`,
gives one for flags: two flags of isomorphic objects whose factors are all simple have the same
factors, up to permutation and isomorphism. The two flags may belong to different exact structures.

`TauCeti.ExactStructure.FiniteFlag.perm_factors_of_iso` has the same conclusion for flags in an
essentially small exact category whose factors have linearly independent classes in exact `K₀`. The
theorem here assumes neither smallness nor independence.

## Main definitions

* `TauCeti.ExactStructure.FiniteFlag.compositionSeries`: the composition series of subobjects given
  by a flag with simple factors.

## Main results

* `TauCeti.ExactStructure.FiniteFlag.isCompositionFactorAt_compositionSeries`: the factors of this
  composition series are the factors of the flag.
* `TauCeti.ExactStructure.FiniteFlag.perm_factors_of_simple`: the Jordan–Hölder theorem for flags.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure.FiniteFlag

variable {C : Type*} [Category* C] [Abelian C] {E E' : ExactStructure C} {P Q : ObjectProperty C}
  {X Y : C} {n m : ℕ}

/-- Consecutive stages of a flag, as subobjects of the ambient object. -/
private theorem mk_le_mk (F : FiniteFlag E P X n) (i : Fin n) :
    Subobject.mk (F.filtration.ι.app i.castSucc) ≤ Subobject.mk (F.filtration.ι.app i.succ) :=
  Subobject.mk_le_mk_of_comm (F.filtration.flagStep i) (F.filtration.flagStep_ι_app i)

/-- The quotient of consecutive stages, computed with subobjects, is the factor of the flag. -/
private theorem nonempty_cokernel_iso_piece (F : FiniteFlag E P X n) (i : Fin n) :
    Nonempty (cokernel (Subobject.ofLE _ _ (F.mk_le_mk i)) ≅ F.piece i) := by
  refine ⟨cokernel.mapIso _ (F.filtration.flagStep i) (Subobject.underlyingIso _)
    (Subobject.underlyingIso _) ?_ ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso
      (E.isKernelCokernelPair _ (F.conflation i)).gIsCokernel⟩
  rw [← cancel_mono (F.filtration.ι.app i.succ)]
  simp

/-- The composition series of subobjects given by the stages of a flag with simple factors. -/
noncomputable def compositionSeries (F : FiniteFlag E P X n) (hF : ∀ i, Simple (F.piece i)) :
    CompositionSeries (Subobject X) where
  length := n
  toFun i := Subobject.mk (F.filtration.ι.app i)
  -- In the Jordan–Hölder lattice of a modular lattice, `IsMaximal` is `⋖` by definition.
  step i := (Subobject.covBy_iff_simple_cokernel (F.mk_le_mk i)).mpr
    (have := hF i; Simple.of_iso (F.nonempty_cokernel_iso_piece i).some)

section compositionSeries

variable (F : FiniteFlag E P X n) (hF : ∀ i, Simple (F.piece i))

/-- The composition series of a flag has as many steps as the flag. -/
@[simp]
theorem length_compositionSeries : (F.compositionSeries hF).length = n := (rfl)

/-- The terms of the composition series of a flag are the stages of the flag. -/
@[simp]
theorem compositionSeries_apply (i : Fin ((F.compositionSeries hF).length + 1)) :
    F.compositionSeries hF i = Subobject.mk
      (F.filtration.ι.app (i.cast (congrArg (· + 1) (F.length_compositionSeries hF)))) := (rfl)

/-- The composition series of a flag starts at `⊥`. -/
@[simp]
theorem head_compositionSeries : (F.compositionSeries hF).head = ⊥ := by
  -- The first term is the stage at `0` by definition of `compositionSeries`.
  change Subobject.mk (F.filtration.ι.app (0 : Fin (n + 1))) = ⊥
  exact Subobject.mk_eq_bot_iff_zero.mpr (F.bottom.eq_of_src _ _)

/-- The composition series of a flag ends at `⊤`. -/
@[simp]
theorem last_compositionSeries : (F.compositionSeries hF).last = ⊤ := by
  have := F.top
  -- The last term is the stage at `n` by definition of `compositionSeries`.
  change Subobject.mk (F.filtration.ι.app (Fin.last n)) = ⊤
  exact Subobject.mk_eq_top_of_isIso _

/-- The factors of the composition series of a flag are the factors of the flag. -/
theorem isCompositionFactorAt_compositionSeries (i : Fin (F.compositionSeries hF).length) :
    Subobject.IsCompositionFactorAt (F.compositionSeries hF) i
      (F.piece (i.cast (F.length_compositionSeries hF))) :=
  -- The terms of the series are the stages of the flag by definition of `compositionSeries`.
  Subobject.isCompositionFactorAt_iff.mpr (F.nonempty_cokernel_iso_piece _)

end compositionSeries

/-- The Jordan–Hölder theorem for two flags of the same object. -/
private theorem perm_factors_of_simple_aux (F : FiniteFlag E P X n) (G : FiniteFlag E' Q X m)
    (hF : ∀ i, Simple (F.piece i)) (hG : ∀ i, Simple (G.piece i)) :
    F.factors.Perm G.factors := by
  obtain ⟨σ, hσ⟩ := Subobject.jordan_holder (F.compositionSeries hF) (G.compositionSeries hG)
    (by simp) (by simp)
  obtain rfl : n = m := by simpa using Fin.equiv_iff_eq.mp ⟨σ⟩
  -- View `σ` as a permutation of the steps of the flags.
  let τ : Equiv.Perm (Fin n) := (finCongr (F.length_compositionSeries hF)).symm.trans
    (σ.trans (finCongr (G.length_compositionSeries hG)))
  have h : (fun i => toSkeleton (F.piece i)) = (fun i => toSkeleton (G.piece i)) ∘ τ := by
    funext i
    let j := i.cast (F.length_compositionSeries hF).symm
    obtain ⟨a⟩ := Subobject.isCompositionFactorAt_iff.mp
      (F.isCompositionFactorAt_compositionSeries hF j)
    obtain ⟨b⟩ := Subobject.isCompositionFactorAt_iff.mp
      (G.isCompositionFactorAt_compositionSeries hG (σ j))
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨a.symm ≪≫ (hσ j).some ≪≫ b⟩
  rw [factors_def, factors_def, h]
  exact Equiv.Perm.ofFn_comp_perm τ _

/-- **The Jordan–Hölder theorem for finite flags** in an abelian category: two flags of isomorphic
objects whose factors are simple have the same factors, up to permutation and isomorphism. The flags
may belong to different exact structures. -/
theorem perm_factors_of_simple (F : FiniteFlag E P X n) (G : FiniteFlag E' Q Y m) (e : X ≅ Y)
    (hF : ∀ i, Simple (F.piece i)) (hG : ∀ i, Simple (G.piece i)) :
    F.factors.Perm G.factors := by
  -- Transport `F` to `Y`; this does not change its factors.
  rw [← factors_ofIso F e]
  exact perm_factors_of_simple_aux _ G (fun i => by rw [piece_ofIso]; exact hF i) hG

end TauCeti.ExactStructure.FiniteFlag

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.ArchimedeanCoordinates

/-!
# The first minimum and the height of an orthogonal sum

Let `V` and `V′` be hermitian spaces with an adelic frame over a CM field `E`, and `V ⊕ V′` their
orthogonal sum (`TauCeti.FramedHermitianSpace.sum`). A nonzero lattice vector of either summand,
padded with zeros, is a lattice vector of `V ⊕ V′` of the same length, and a nonzero lattice vector
of `V ⊕ V′` has a nonzero component no longer than itself
(`TauCeti.FramedHermitianSpace.max_vectorLength_le_vectorLength_sum`). Hence the first minimum of
`V ⊕ V′`, truncated at one, is the smaller of the two first minima.

Since moving `V ⊕ V′` by `diag(g, g′)` moves the summands by `g` and `g′`, the height of the
orthogonal sum at `diag(g, g′)` is the larger of the two heights, and so it is at most their
product.

## Main results

* `TauCeti.FramedHermitianSpace.firstMinimum_sum`: `λ(V ⊕ V′) = min(λ(V), λ(V′))`.
* `TauCeti.FramedHermitianSpace.height_sum`: `ht_{V ⊕ V′}(diag(g, g′)) = max(ht_V(g), ht_{V′}(g′))`.
* `TauCeti.FramedHermitianSpace.height_sum_le_mul`:
  `ht_{V ⊕ V′}(diag(g, g′)) ≤ ht_V(g) · ht_{V′}(g′)`.
* `TauCeti.FramedHermitianSpace.firstMinimum_reindex`,
  `TauCeti.FramedHermitianSpace.height_reindex`: reindexing preserves the first minimum and the
  height.

## Attribution

Ported from `New.Rows.firstMinimum_sum` in `src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
and `New.Space.height_sum` in `src/Lib/Weil/DualPair/KernelDecay.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at
commit `bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public noncomputable section

open NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {s' : κ → ℤˣ} (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')

/-- **The first minimum of an orthogonal sum** is the smaller of the first minima of the two
summands, all truncated at one. -/
@[simp]
theorem firstMinimum_sum :
    (V.sum V').firstMinimum = min V.firstMinimum V'.firstMinimum := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine V.le_firstMinimum_iff.2 ⟨firstMinimum_le_one _, fun y hy hy_ne ↦ ?_⟩
    rw [← vectorLength_sum_elim_zero_right V V']
    refine firstMinimum_le_vectorLength _ ((mem_lattice_sum_iff V V').2 ?_) ?_
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨hy, zero_mem _⟩
    · exact fun h ↦ hy_ne (by simpa using congrArg (· ∘ Sum.inl) h)
  · refine V'.le_firstMinimum_iff.2 ⟨firstMinimum_le_one _, fun y hy hy_ne ↦ ?_⟩
    rw [← vectorLength_sum_elim_zero_left V V']
    refine firstMinimum_le_vectorLength _ ((mem_lattice_sum_iff V V').2 ?_) ?_
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨zero_mem _, hy⟩
    · exact fun h ↦ hy_ne (by simpa using congrArg (· ∘ Sum.inr) h)
  · refine (V.sum V').le_firstMinimum_iff.2
      ⟨min_le_left _ _ |>.trans (firstMinimum_le_one _), fun y hy hy_ne ↦ ?_⟩
    obtain ⟨h_inl, h_inr⟩ := (mem_lattice_sum_iff V V').1 hy
    -- Some component of `y` is nonzero, and it is no longer than `y`.
    have h_le := max_vectorLength_le_vectorLength_sum V V' y
    by_cases h_ne : y ∘ Sum.inl = 0
    · have h_ne' : y ∘ Sum.inr ≠ 0 := fun h ↦
        hy_ne ((Equiv.sumArrowEquivProdArrow ι κ E).injective (Prod.ext h_ne h))
      exact (min_le_right _ _).trans ((V'.firstMinimum_le_vectorLength h_inr h_ne').trans
        ((le_max_right _ _).trans h_le))
    · exact (min_le_left _ _).trans ((V.firstMinimum_le_vectorLength h_inl h_ne).trans
        ((le_max_left _ _).trans h_le))

/-- **The height of an orthogonal sum** at a block-diagonal point `diag(p.1, p.2)` is the larger
of the heights of `p.1` in `V` and of `p.2` in `V′`. -/
@[simp]
theorem height_sum (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (V.sum V').height (adelicUnitaryGroup.sumHom E s s' p) =
      max (V.height p.1) (V'.height p.2) := by
  obtain ⟨g, g'⟩ := p
  simp only [height_def, sum_smul, firstMinimum_sum]
  exact antitoneOn_inv_pos.map_min (firstMinimum_pos _) (firstMinimum_pos _)

/-- The height of an orthogonal sum at a block-diagonal point `diag(g, g′)` is at most the product
of the heights of `g` in `V` and of `g′` in `V′`. -/
theorem height_sum_le_mul (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') :
    (V.sum V').height (adelicUnitaryGroup.sumHom E s s' (g, g')) ≤ V.height g * V'.height g' := by
  rw [height_sum]
  exact max_le (le_mul_of_one_le_right (height_pos _ _).le (one_le_height _ _))
    (le_mul_of_one_le_left (height_pos _ _).le (one_le_height _ _))

/-- Reindexing a framed hermitian space preserves its first minimum. -/
@[simp]
theorem firstMinimum_reindex (e : ι ≃ κ) : (V.reindex e).firstMinimum = V.firstMinimum := by
  simp only [firstMinimum_def]
  congr 2
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_lattice_reindex_iff, vectorLength_reindex]
  refine ⟨fun ⟨y, hy, hr⟩ ↦
      ⟨y ∘ e, ⟨hy.1, fun h ↦ hy.2 (funext fun k ↦ by simpa using congrFun h (e.symm k))⟩, hr⟩,
    fun ⟨y, hy, hr⟩ ↦ ⟨y ∘ e.symm, ⟨by simpa [Function.comp_assoc] using hy.1, fun h ↦ hy.2 <| by
      simpa [Function.comp_assoc] using congrArg (· ∘ e) h⟩,
      by simpa [Function.comp_assoc] using hr⟩⟩

/-- Reindexing a framed hermitian space preserves heights under the reindexed group isomorphism. -/
@[simp]
theorem height_reindex (e : ι ≃ κ) (g : adelicUnitaryGroup E s) :
    (V.reindex e).height (adelicUnitaryGroup.reindexEquiv E e s g) = V.height g := by
  rw [height_def, height_def, reindex_smul, firstMinimum_reindex]

end TauCeti.FramedHermitianSpace

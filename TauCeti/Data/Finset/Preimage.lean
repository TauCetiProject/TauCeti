/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Preimage
import Mathlib.Logic.Embedding.Basic

/-!
# Fibres of a finite set of dependent pairs

`Finset.sigmaPreimageEmbedding` indexes a finset by its first coordinates and the preimages
of the finset under `Sigma.mk` at each such coordinate.
-/

namespace Finset

/-- Embed the sum of the fibres of a finite set of dependent pairs into the ambient sum. -/
public def sigmaPreimageEmbedding {o : Type*} {m : o → Type*} [DecidableEq o]
    (s : Finset (Σ k, m k)) :
    (Σ k : s.image Sigma.fst, s.preimage (Sigma.mk k.val) sigma_mk_injective.injOn) ↪ Σ k, m k :=
  Function.Embedding.sigmaMap (Function.Embedding.subtype _) fun _ ↦ Function.Embedding.subtype _

/-- The embedding forgets the membership proofs for both coordinates. -/
@[simp]
public theorem sigmaPreimageEmbedding_apply {o : Type*} {m : o → Type*}
    [DecidableEq o] (s : Finset (Σ k, m k))
    (x : Σ k : s.image Sigma.fst, s.preimage (Sigma.mk k.val) sigma_mk_injective.injOn) :
    sigmaPreimageEmbedding s x = ⟨x.1.val, x.2.val⟩ := (rfl)

/-- The range of the fibre embedding is the original finset. -/
@[simp]
public theorem range_sigmaPreimageEmbedding {o : Type*} {m : o → Type*}
    [DecidableEq o] (s : Finset (Σ k, m k)) :
    Set.range (sigmaPreimageEmbedding s) = (s : Set (Σ k, m k)) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun x ↦ ?_) fun x hx ↦ ?_
  · rw [sigmaPreimageEmbedding_apply]
    exact Finset.mem_preimage.mp x.2.property
  · exact ⟨⟨⟨x.1, Finset.mem_image_of_mem _ hx⟩, x.2, Finset.mem_preimage.mpr hx⟩, rfl⟩

end Finset

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Embeddings at roots over a CM type

Embeddings obtained by lifting a CM type to distinct roots give distinct infinite places.
Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/Adelic/TraceFormula/ChangingSigns.lean`,
`New.Variety.eq_of_mk_lift_numberedRoots_eq`.
-/

public section

open Polynomial NumberField AdjoinRoot

namespace TauCeti.CMType

variable {E : Type*} [Field E] {P : E[X]} [Fact (Irreducible P)]

/-- Embeddings over the chosen CM type sending the adjoined root to distinct roots give distinct
infinite places. The proof uses injectivity of places on the induced CM type. -/
theorem infinitePlace_mk_lift_injective {ι : Type*} (Φ : TauCeti.CMType E)
    {r : InfinitePlace E → ι → ℂ} (hr : ∀ w i, P.eval₂ (Φ.embedding w) (r w i) = 0)
    (hinj : ∀ w, Function.Injective (r w)) :
    Function.Injective fun p : InfinitePlace E × ι ↦
      InfinitePlace.mk (lift (Φ.embedding p.1) (r p.1 p.2) (hr p.1 p.2)) := by
  let ψ (p : InfinitePlace E × ι) : Φ.induced (of P) :=
    ⟨lift (Φ.embedding p.1) (r p.1 p.2) (hr p.1 p.2), by
      simpa only [mem_induced, lift_comp_of] using Φ.embedding_mem p.1⟩
  rintro ⟨w, i⟩ ⟨w', i'⟩ heq
  have h1 := congrArg Subtype.val ((Φ.induced (of P)).equivInfinitePlace.injective
    (a₁ := ψ (w, i)) (a₂ := ψ (w', i')) (by
      simpa only [equivInfinitePlace_apply] using heq))
  have hres := congrArg (fun φ : AdjoinRoot P →+* ℂ ↦ φ.comp (of P)) h1
  simp only [ψ, lift_comp_of] at hres
  have hw : w = w' := by
    simpa only [mk_embedding] using congrArg InfinitePlace.mk hres
  subst hw
  have hroot := RingHom.congr_fun h1 (root P)
  simp only [ψ, lift_root] at hroot
  exact Prod.ext rfl (hinj w hroot)

end TauCeti.CMType

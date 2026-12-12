/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import TauCeti.CategoryTheory.Sites.Descent.Pair

/-!
# Two-member Zariski covers

Two open subschemes whose union is the ambient scheme generate a covering sieve.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- The inclusions of two opens that cover a scheme generate a Zariski covering sieve. -/
theorem ofTwoArrows_mem_zariskiTopology {X : Scheme.{u}} {U V : X.Opens} (h : U ⊔ V = ⊤) :
    Sieve.ofTwoArrows U.ι V.ι ∈ zariskiTopology X := by
  let 𝒰 : X.OpenCover := Cover.mkOfCovers WalkingPair (pairFunction U.toScheme V.toScheme)
    (fun j ↦ WalkingPair.casesOn j U.ι V.ι) (fun x ↦ by
      have hx : x ∈ U ⊔ V := by rw [h]; trivial
      rcases hx with hx | hx
      · exact ⟨.left, ⟨x, hx⟩, rfl⟩
      · exact ⟨.right, ⟨x, hx⟩, rfl⟩) (fun j ↦ by
      cases j
      · exact inferInstanceAs (IsOpenImmersion U.ι)
      · exact inferInstanceAs (IsOpenImmersion V.ι))
  exact 𝒰.mem_grothendieckTopology

end AlgebraicGeometry.Scheme

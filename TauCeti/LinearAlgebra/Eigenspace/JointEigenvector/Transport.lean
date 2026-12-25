/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Transporting joint eigenspaces along surjective intertwining maps

Let `e : V → W` be a surjective linear map that intertwines two families `f i` and `g i` of
endomorphisms, over a domain and with `W` torsion-free. If `V` is the sum of the joint eigenspaces
of the `f i`, then `e` maps each of them onto the joint eigenspace of the `g i` with the same
eigenvalues. The families need not commute.

This is the form for families of `TauCeti.map_eigenspace_eq_of_intertwine`.

## Main results

* `TauCeti.map_iInf_eigenspace_eq_of_intertwine`: the image of a joint eigenspace under a surjective
  intertwining map.
-/

public section

namespace TauCeti

/-- A surjective linear map `e` that intertwines the families `f` and `g` maps the joint eigenspace
of `f` for each eigenvalue function `χ` onto that of `g`, provided the joint eigenspaces of `f` span
the source. -/
theorem map_iInf_eigenspace_eq_of_intertwine {ι K V W : Type*} [CommRing K] [IsDomain K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module.IsTorsionFree K W]
    {e : V →ₗ[K] W} (he : Function.Surjective e) {f : ι → Module.End K V} {g : ι → Module.End K W}
    (h : ∀ i x, e (f i x) = g i (e x))
    (hf : ⨆ χ : ι → K, ⨅ i, (f i).eigenspace (χ i) = ⊤) (χ : ι → K) :
    (⨅ i, (f i).eigenspace (χ i)).map e = ⨅ i, (g i).eigenspace (χ i) := by
  have hle (ψ : ι → K) :
      (⨅ i, (f i).eigenspace (ψ i)).map e ≤ ⨅ i, (g i).eigenspace (ψ i) := by
    refine Submodule.map_le_iff_le_comap.mpr fun x hx => ?_
    simp only [Submodule.mem_comap, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hx ⊢
    exact fun i => by rw [← h, hx i, map_smul]
  have htop : ⨆ ψ : ι → K, (⨅ i, (f i).eigenspace (ψ i)).map e = ⊤ := by
    rw [← Submodule.map_iSup, hf, Submodule.map_top, LinearMap.range_eq_top.mpr he]
  exact (iInf_eigenspace_eq_of_iSup_eq_top g hle htop (fun _ _ hψ => hψ) χ).symm

end TauCeti

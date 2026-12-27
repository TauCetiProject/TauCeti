/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Torus.LoopSpace
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic

/-!
# Checks of the cotangent criterion on tori

The cotangent criterion of Barraud–Damian–Humilière–Oancea (Proposition 5.9) asks for a class in
the kernel of the map `i_{Q*}` induced by the constant loops `i_Q : Q → 𝓛₀Q`. For the torus
`Tʳ = Fin r → Circle`, `i_Q` is a homotopy equivalence, so the criterion has nothing to detect
there. This file checks the three steps of that argument.

* `𝓛₀Tʳ ≅ Tʳ × Ω₀Tʳ`: a contractible free loop in the topological group `Tʳ` is its value at `1`
  times a contractible loop at `1` (`TauCeti.contractibleLoopsGroupHomeomorph`).
* `Ω₀Tʳ` is contractible: through the covering `ℝʳ → Tʳ` it is the loop space of `ℝʳ`
  (`Circle.contractibleSpace_pathComponent_refl_pi`).
* So evaluation at `1` is a homotopy equivalence `𝓛₀Tʳ ≃ₕ Tʳ` whose homotopy inverse is the
  inclusion `i_Q` of the constant loops (`TauCeti.contractibleLoopsGroupHomotopyEquiv`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9.
-/

open TauCeti

variable (r : ℕ)

/-- `𝓛₀Tʳ ≅ Tʳ × Ω₀Tʳ`. -/
example :
    Nonempty ((Fin r → Circle) × pathComponent (Path.refl (1 : Fin r → Circle)) ≃ₜ
      contractibleLoops (Fin r → Circle)) :=
  ⟨contractibleLoopsGroupHomeomorph (Fin r → Circle)⟩

/-- `Ω₀Tʳ` is contractible. -/
example : ContractibleSpace (pathComponent (Path.refl (1 : Fin r → Circle))) :=
  inferInstance

/-- The constant loops `i_Q : Tʳ → 𝓛₀Tʳ` are a homotopy equivalence, with homotopy inverse the
evaluation at `1`. -/
example :
    ∃ e : ContinuousMap.HomotopyEquiv (Fin r → Circle) (contractibleLoops (Fin r → Circle)),
      ⇑e = constContractibleLoop ∧ ⇑e.symm = basepointContractibleLoop :=
  ⟨(contractibleLoopsGroupHomotopyEquiv (Fin r → Circle)).symm,
    funext contractibleLoopsGroupHomotopyEquiv_symm_apply, funext fun f ↦ by simp⟩

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.AdmissibleLattice
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Torus
import TauCeti.LinearAlgebra.PerfectPairing.Span

/-!
# The weight torus of an admissible lattice

Let `P` be a finite integral root pairing on `X` and `Y` with a table `c` of Chevalley constants and
a base `b`. For a finite set `s` of characters let `M` be the integral orbit
`RootPairing.Base.highestWeightLattice` of the highest weight vectors in `⨁ V(λ)`, for `λ ∈ s`,
under the Kostant form of all root vectors and the full cocharacter lattice. If `M` has a finite
`ℤ`-basis, for example if all `λ ∈ s` are dominant, the root subgroups and a split torus acting
diagonally on this basis generate a toral closure in `GLₙ` over `ℤ`. This file shows that the split
torus with character lattice `X` is a closed subgroup scheme of the toral closure when the
characters through which it acts generate `X`.

## Main results

* `RootPairing.Base.isClosedImmersion_kostantWeightTorusToToral_highestWeightLattice`: if the
  weights generate `X`, the weight torus is closed in the toral closure.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.12.
-/

public section

namespace RootPairing.Base

open Module Set TauCeti.UniversalEnvelopingAlgebra AlgebraicGeometry
open RootPairing.ChevalleyLieAlgebra
open scoped TensorProduct

variable {ι X Y J : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base) (c : P.ChevalleyConstants) (bY : Basis J ℤ Y)
  {s : Finset X}

/-- **The weight torus is closed in the toral closure.** Let `B` be a finite `ℤ`-basis of the
integral orbit of the highest weight vectors of a finite set of characters, and let `μ i : X` be
characters that generate `X`. The split torus that acts on the `i`-th vector of `B` through `μ i`
maps to the toral closure of the root subgroups in `GLₙ` over `ℤ` by a closed immersion. For a
suitable set of dominant characters, a basis `B` of weight vectors whose weights `μ i` generate `X`
exists by `RootPairing.Base.exists_highestWeightLattice_span_weights_eq_top`. -/
theorem isClosedImmersion_kostantWeightTorusToToral_highestWeightLattice {n : ℕ}
    (B : Basis (Fin n) ℤ (b.highestWeightLattice c bY s).toAddSubgroup) {μ : Fin n → X}
    (hμ : Submodule.span ℤ (range μ) = ⊤) :
    have := b.finiteDimensional_highestWeightSum_of_fg c bY <|
      (Submodule.fg_iff_addSubgroup_fg _).2 <| (AddGroup.fg_iff_addSubgroup_fg _).1 <|
        Module.Finite.iff_addGroup_fg.1 (.of_basis B)
    have := Module.Finite.finite_basis bY
    IsClosedImmersion (kostantWeightTorusToToral
      (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))
      (representation ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) (b.HighestWeightSum c s))
      (b.highestWeightLattice c bY s).toAddSubgroup
      (fun _ hu _ hx ↦ b.representation_mem_highestWeightLattice c bY s hu hx)
      (isNilpotent_apply_root c _) B
      (fun i j ↦ P.toLinearMap (μ i) (bY j))).hom.hom.left := by
  have := Module.Finite.finite_basis bY
  exact isClosedImmersion_kostantWeightTorusToToral _ _ _ _ _ _ _ _
    ((LinearMap.span_range_apply_basis_eq_top_iff
      (LinearMap.IsPerfPair.bijective_left P.toLinearMap) bY).2 hμ)

end RootPairing.Base

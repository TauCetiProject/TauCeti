/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Symplectic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
public import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# Maximal compact subgroups of the real and complex symplectic groups

Over `𝕜 = ℝ` or `ℂ`, the unitary elements of the symplectic group `TauCeti.GLSymplectic n 𝕜` form a
maximal compact subgroup. Over `ℝ` this subgroup is the orthogonal symplectic group, which the
realification isomorphism identifies with the complex unitary group `U(n)`
(`TauCeti.GLSymplectic.inf_unitarySubgroup`). Over `ℂ` it is the compact symplectic group
`Sp(n) = Sp(2n, ℂ) ∩ U(2n)`.

The intersection is compact because it is a closed subgroup of the compact unitary group. The
symplectic group is closed and contains the unitary polar factor of each of its elements
(`SymplecticGroup.polarUnitary_mem`), so both statements are instances of the maximality theorems
for closed polar-stable subgroups,
`Matrix.GeneralLinearGroup.eq_inf_unitarySubgroup_of_isCompact_of_le_of_polarUnitary_mem` and
`Matrix.GeneralLinearGroup.maximal_isCompact_unitarySubgroup_subgroupOf`.

`TauCeti.GLSymplectic.eq_inf_unitarySubgroup_of_isCompact_of_le` states maximality inside
the ambient general linear group. `TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`
states it in the subgroup lattice of the symplectic group itself. Both include dimension zero.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition,
  Oxford University Press, 2017, Section 2.2.
* Brian C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition,
  Springer, 2015, Sections 1.2 and 2.5.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup
open scoped MatrixOrder ComplexOrder

namespace TauCeti.GLSymplectic

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The unitary symplectic matrices form a compact subset of the general linear group, being a
closed subset of the compact unitary group. -/
theorem isCompact_inf_unitarySubgroup :
    IsCompact (↑(GLSymplectic n 𝕜 ⊓ unitarySubgroup (GL (n ⊕ n) 𝕜)) :
      Set (GL (n ⊕ n) 𝕜)) := by
  rw [Subgroup.coe_inf]
  exact isCompact_unitarySubgroup.inter_left (isClosed_GLSymplectic n 𝕜)

/-- The unitary polar factor of a symplectic matrix is symplectic. -/
private theorem toUnits_polarUnitary_mem {A : GL (n ⊕ n) 𝕜} (hA : A ∈ GLSymplectic n 𝕜) :
    Unitary.toUnits (Units.polarUnitary A) ∈ GLSymplectic n 𝕜 :=
  mem_iff_mem_symplecticGroup.2
    (SymplecticGroup.polarUnitary_mem (mem_iff_mem_symplecticGroup.1 hA))

/-- **Maximal compactness in the symplectic group.** A compact subgroup of the ambient general
linear group lying in the symplectic group and containing its unitary elements is exactly their
intersection. -/
theorem eq_inf_unitarySubgroup_of_isCompact_of_le {K : Subgroup (GL (n ⊕ n) 𝕜)}
    (hK : IsCompact (K : Set (GL (n ⊕ n) 𝕜))) (hKS : K ≤ GLSymplectic n 𝕜)
    (hUK : GLSymplectic n 𝕜 ⊓ unitarySubgroup (GL (n ⊕ n) 𝕜) ≤ K) :
    K = GLSymplectic n 𝕜 ⊓ unitarySubgroup (GL (n ⊕ n) 𝕜) :=
  eq_inf_unitarySubgroup_of_isCompact_of_le_of_polarUnitary_mem
    (fun _ ↦ toUnits_polarUnitary_mem) hK hKS hUK

/-- A compact subgroup of the symplectic group containing every unitary symplectic matrix consists
entirely of unitary symplectic matrices. -/
theorem mem_inf_unitarySubgroup_of_isCompact_of_le {K : Subgroup (GL (n ⊕ n) 𝕜)}
    (hK : IsCompact (K : Set (GL (n ⊕ n) 𝕜))) (hKS : K ≤ GLSymplectic n 𝕜)
    (hUK : GLSymplectic n 𝕜 ⊓ unitarySubgroup (GL (n ⊕ n) 𝕜) ≤ K)
    {A : GL (n ⊕ n) 𝕜} (hA : A ∈ K) :
    A ∈ GLSymplectic n 𝕜 ⊓ unitarySubgroup (GL (n ⊕ n) 𝕜) :=
  eq_inf_unitarySubgroup_of_isCompact_of_le hK hKS hUK ▸ hA

/-- **The unitary symplectic matrices form a maximal compact subgroup of `Sp(2n, 𝕜)`.** Over `ℝ`
this is the realified unitary group `U(n)` in `Sp(2n, ℝ)`, and over `ℂ` the compact symplectic group
`Sp(n)` in `Sp(2n, ℂ)`. Here it is viewed as the subgroup of unitary elements of the symplectic
group, with the inherited topology. -/
theorem maximal_isCompact_unitarySubgroup :
    Maximal (fun K : Subgroup (GLSymplectic n 𝕜) ↦ IsCompact (K : Set (GLSymplectic n 𝕜)))
      ((unitarySubgroup (GL (n ⊕ n) 𝕜)).subgroupOf (GLSymplectic n 𝕜)) :=
  maximal_isCompact_unitarySubgroup_subgroupOf (fun _ ↦ toUnits_polarUnitary_mem)
    (isClosed_GLSymplectic n 𝕜)

end TauCeti.GLSymplectic

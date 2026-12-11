/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic

/-!
# Orientability of complex projective space

Complex projective space `CPⁿ`, a compact connected manifold of real dimension `2 n` modelled on
`Fin n → ℂ`, has a homological orientation
(`TauCeti.ComplexProjectiveSpace.nonempty_homologicalOrientation`). This is read off its integral
top homology: a compact connected manifold of dimension `m` is orientable exactly when `H_m(M; ℤ)`
is nonzero (`TauCeti.nontrivial_singularHomology_iff_nonempty_homologicalOrientation`), and the
cellular computation gives `H₂ₙ(CPⁿ; ℤ) ≅ ℤ` (`TauCeti.ComplexProjectiveSpace.singularHomologyIso`).
Compare `TauCeti.RealProjectiveSpace.nonempty_homologicalOrientation_projectivization_iff` for
real projective space, which is orientable only in dimension zero and in odd dimensions.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.26.
-/

public section

namespace TauCeti.ComplexProjectiveSpace

/-- **Orientability of complex projective space.** `CPⁿ`, a compact connected manifold of real
dimension `2 n`, has a homological orientation, since its top integral homology
`H₂ₙ(CPⁿ; ℤ) ≅ ℤ` is nonzero. -/
theorem nonempty_homologicalOrientation (n : ℕ) :
    Nonempty (HomologicalOrientation (ComplexProjectiveSpace n) (Fin n → ℂ) (2 * n)) := by
  rw [← nontrivial_singularHomology_iff_nonempty_homologicalOrientation
    (by rw [finrank_real_of_complex, Module.finrank_fin_fun])]
  exact (singularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := n) le_rfl).toLinearEquiv
    |>.nontrivial_congr.2 inferInstance

end TauCeti.ComplexProjectiveSpace

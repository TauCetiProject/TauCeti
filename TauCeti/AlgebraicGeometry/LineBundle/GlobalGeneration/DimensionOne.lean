/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct

/-!
# Vanishing of `H¹` of globally generated twists in dimension at most one

Let `X` be a scheme with affine diagonal whose underlying space is Noetherian of dimension at most
one, for instance a proper scheme of dimension at most one over a field. If `M` is a quasi-coherent
sheaf with `H¹(X, M) = 0` and `L` is a globally generated invertible sheaf, then
`H¹(X, M ⊗ L) = 0`. This is the case of an invertible sheaf in
`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_one_tensorObj_of_generatingSections`.

In particular, if `H¹(X, L) = 0`, then `H¹(X, Lⁿ) = 0` for every `n ≥ 1`. No ground field is needed,
so there is no general section to choose and finite fields play no special role; `X` may be
reducible and nonreduced.

The power `n = 0` is excluded: on an elliptic curve an invertible sheaf of degree two is globally
generated with vanishing `H¹`, and `H¹(X, 𝒪_X) ≠ 0`. The dimension cannot be two: on a K3 surface
with an elliptic fibration `p : X ⟶ ℙ¹` the invertible sheaf `L = p^* 𝒪(1)` is globally generated
with `H¹(X, L) = 0`, and `H¹(X, Lⁿ)` has dimension `n - 1` for `n ≥ 1`, because
`R¹ p_* 𝒪_X = 𝒪(-2)`.

## Main results

* `IsGloballyGenerated.subsingleton_cohomology_one_tensorObj` and
  `IsGloballyGenerated.subsingleton_cohomology_one_tensorPow`, in the namespace
  `TauCeti.AlgebraicGeometry.InvertibleSheaf`: twists by, and powers of, a globally generated
  invertible sheaf.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Springer, 2004, Section 1.8, for
  twists by globally generated ample sheaves in every dimension (Castelnuovo–Mumford regularity).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.2.7,
  for the vanishing of `H²` that makes `H¹` right exact.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} [IsAffineHom (pullback.diagonal (terminal.from X))] [NoetherianSpace X]
  {L : InvertibleSheaf X}

/-- **`H¹` of a twist by a globally generated invertible sheaf.** Let `X` be a scheme with affine
diagonal whose underlying space is Noetherian of dimension at most one, `L` a globally generated
invertible sheaf on `X` and `M` a quasi-coherent sheaf with `H¹(X, M) = 0`. Then
`H¹(X, M ⊗ L) = 0`. -/
theorem IsGloballyGenerated.subsingleton_cohomology_one_tensorObj (hL : L.IsGloballyGenerated)
    (hX : topologicalKrullDim X ≤ 1) (M : X.Modules) [M.IsQuasicoherent]
    [Subsingleton (Cohomology M 1)] : Subsingleton (Cohomology (M ⊗ L.obj) 1) := by
  obtain ⟨σ⟩ := hL.nonempty_generatingSections
  have : L.obj.IsQuasicoherent := L.isQuasicoherent_obj
  exact subsingleton_cohomology_one_tensorObj_of_generatingSections hX M L.obj σ

/-- **`H¹` of the powers of a globally generated invertible sheaf.** Let `X` be a scheme with affine
diagonal whose underlying space is Noetherian of dimension at most one, for instance a proper scheme
of dimension at most one over a field, and let `L` be a globally generated invertible sheaf on `X`
with `H¹(X, L) = 0`. Then `H¹(X, Lⁿ) = 0` for every `n ≥ 1`. -/
theorem IsGloballyGenerated.subsingleton_cohomology_one_tensorPow (hL : L.IsGloballyGenerated)
    (hX : topologicalKrullDim X ≤ 1) [Subsingleton (Cohomology L.obj 1)] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (Cohomology (TauCeti.tensorPow L n).obj 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : L.obj.IsQuasicoherent := L.isQuasicoherent_obj
  have := (hL.tensorPow n).subsingleton_cohomology_one_tensorObj hX L.obj
  rw [tensorPow_obj] at this ⊢
  exact this

end TauCeti.AlgebraicGeometry.InvertibleSheaf

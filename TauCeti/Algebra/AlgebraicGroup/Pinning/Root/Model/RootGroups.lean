/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.HasRootDatum
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The based root datum realized by a system of root groups

Let `T` be a split maximal torus of a connected affine group of finite type over a field. Let `P`
be a root datum on the character lattice of `T`, and let `x_i : 𝔾ₐ → G` be a system of root
groups for `T` and `P` (`TauCeti.SplitMaximalTorus.RootGroups`). Let `b` be a base of `P`, and let
`B` be a closed subgroup whose Lie algebra contains the root vector `X_i` exactly when `α_i` is
positive for `b`. Then `T` and `B` realize the based root datum `(P, b)` in the sense of
`TauCeti.SplitMaximalTorus.RootModel`: the roots of `P` are the nontrivial adjoint weights, the
members of `b` are the simple roots relative to `B`, and the Weyl group of `T` is that of `P`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.rootModel`: the realization of `(P, b)`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4 and §8.1.
-/

public section

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

variable {B : HopfIdeal k H} {b : P.Base}
  (hB : ∀ i, D.rootVector i ∈ B.lieSubalgebra ↔ b.IsPos i)

/-- **A system of root groups realizes its based root datum.** If the roots `α_i` with
`X_i ∈ Lie B` are the positive roots of the base `b`, then `T` and `B` realize `(P, b)`, with the
identity as the identification of the character lattices. -/
noncomputable def rootModel : T.RootModel B b := by
  have := D.hasRootDatum.finite_index
  have := b.isReduced
  exact {
    characterEquiv := .refl ℤ _
    range_root_eq := D.nontrivialAdjointWeights_eq_range_root.symm
    isSimpleRoot_root_iff := D.isSimpleRoot_root_iff hB
    weylGroupEquiv :=
      (BialgHom.weylGroupMulEquiv (M := ULift.{u} (Fin r) →₀ ℤ)
         D.weylGroup_eq_map_weylGroup).symm
    weylGroupEquiv_apply :=
      BialgHom.weylGroupMulEquiv_symm_smul (M := ULift.{u} (Fin r) →₀ ℤ)
         D.weylGroup_eq_map_weylGroup }

/-- The realization of `(P, b)` identifies the character lattices by the identity. -/
@[simp]
theorem rootModel_characterEquiv : (D.rootModel hB).characterEquiv = .refl ℤ _ :=
  (rfl)

/-- The Weyl group equivalence of the realization of `(P, b)` is the inverse of the
equivalence given by the root groups. -/
@[simp]
theorem rootModel_weylGroupEquiv :
    (D.rootModel hB).weylGroupEquiv =
      (have := (D.rootModel hB).isReduced
       (BialgHom.weylGroupMulEquiv (M := ULift.{u} (Fin r) →₀ ℤ)
         D.weylGroup_eq_map_weylGroup).symm) :=
  (rfl)

end TauCeti.SplitMaximalTorus.RootGroups

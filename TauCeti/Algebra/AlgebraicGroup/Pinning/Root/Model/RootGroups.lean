/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# The based root datum realized by a system of root groups

Let `T` be a split maximal torus of a smooth affine group `G` over a ring `R` with connected
spectrum, and suppose that `G_E` is connected for one field `E` over `R`. Let `P` be a root datum on
the character lattice of `T`, and let `x_i : 𝔾ₐ → G` be a system of root groups for `T` and `P`
(`TauCeti.SplitMaximalTorus.RootGroups`). Let `b` be a base of `P`, and let `B` be a closed subgroup
such that the simple roots of `T` relative to `B` are the members of `b`. By
`TauCeti.SplitMaximalTorus.RootGroups.isSimpleRoot_root_iff` this holds if the Lie algebra of `B`
contains the root vector `X_i` exactly when `α_i` is positive for `b`. Then `T` and `B` realize the
based root datum `(P, b)` in the sense of `TauCeti.SplitMaximalTorus.RootModel`: the roots of `P`
are the nontrivial adjoint weights, the members of `b` are the simple roots relative to `B`, and the
Weyl group of `T` is that of `P`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.rootModel`: the realization of `(P, b)`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4 and §8.1.
-/

public section

open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R}
  [Algebra.Smooth R H] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {T : SplitMaximalTorus R H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  (hconn : ∃ (E : Type u) (_ : Field E) (_ : Algebra R E),
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

/-- The Weyl group of the root datum `P` is the Weyl group of the torus `T`: an element goes to its
action on the character lattice, written multiplicatively. -/
private noncomputable def weylGroupMulEquiv [P.IsReduced] :
    P.weylGroup ≃* BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  (P.weylGroup.equivMapOfInjective _ (MulDistribMulAction.toMulAut_multiplicative_injective
    (A := ULift.{u} (Fin r) →₀ ℤ))).trans
    (MulEquiv.subgroupCongr <| by
      obtain ⟨E, _, _, _⟩ := hconn
      exact D.weylGroup_eq_map_weylGroup E).symm

variable {B : HopfIdeal R H} {b : P.Base}
  (hb : ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support)

/-- **A system of root groups realizes its based root datum.** If the simple roots of `T` relative
to `B` are the members of the base `b`, then `T` and `B` realize `(P, b)`, with the identity as the
identification of the character lattices. The hypothesis `hconn` says that the fibre of `G` over
some field is connected. -/
noncomputable def rootModel : T.RootModel B b :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hroots := D.nontrivialAdjointWeights_eq_range_root
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  have := b.isReduced
  { characterEquiv := .refl ℤ _
    range_root_eq := hroots.symm
    isSimpleRoot_root_iff := hb
    weylGroupEquiv := (D.weylGroupMulEquiv hconn).symm
    weylGroupEquiv_apply w x := by
      obtain ⟨w, rfl⟩ := (D.weylGroupMulEquiv hconn).surjective w
      rw [MulEquiv.symm_apply_apply]
      -- The equivalence sends `w` to its action on `Multiplicative` of the character lattice, which
      -- is by definition the action of `w` on the lattice.
      rfl }

/-- The realization of `(P, b)` identifies the character lattices by the identity. -/
@[simp]
theorem rootModel_characterEquiv : (D.rootModel hconn hb).characterEquiv = .refl ℤ _ :=
  (rfl)

end TauCeti.SplitMaximalTorus.RootGroups

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits

/-!
# Diagonal orbits marked by the cosets of a subgroup

For a subgroup `K` of a group `G` acting on `X`, the `G`-set `G ⧸ K` is transitive with stabilizer
`K` at the coset `K`. So the orbits of `K` on `X` are the diagonal orbits of `G` on `X × G ⧸ K`
(`TauCeti.MulAction.orbitRelQuotientEquivProdQuotient`): the `K`-orbit of `x` corresponds to the
diagonal orbit of `(x, K)`, and the diagonal orbit of `(x, g K)` to the `K`-orbit of `g⁻¹ • x`.
This is `TauCeti.MulAction.orbitRelQuotientStabilizerEquiv` at the coset `K`, whose stabilizer is
`K` (`MulAction.stabilizer_quotient`).

When `X → X ⧸ G` is a principal bundle, the diagonal orbit space of `X × G ⧸ K` is the bundle
associated to the homogeneous space `G ⧸ K`, and this bijection identifies it with `X ⧸ K`.
-/

public section

namespace TauCeti.MulAction

variable {G : Type*} (X : Type*) [Group G] [MulAction G X]

/-- **The orbits of a subgroup are the diagonal orbits marked by its cosets.** For a subgroup `K`
of `G`, the `K`-orbit of `x` corresponds to the diagonal `G`-orbit of `(x, K)` in `X × G ⧸ K`, and
the diagonal orbit of `(x, g K)` to the `K`-orbit of `g⁻¹ • x`. This is
`TauCeti.MulAction.orbitRelQuotientStabilizerEquiv` at the coset `K`, whose stabilizer is `K`
(`MulAction.stabilizer_quotient`). -/
noncomputable def orbitRelQuotientEquivProdQuotient (K : Subgroup G) :
    MulAction.orbitRel.Quotient K X ≃ MulAction.orbitRel.Quotient G (X × G ⧸ K) :=
  (MulAction.orbitRelQuotientCongr (MulEquiv.subgroupCongr (MulAction.stabilizer_quotient K).symm)
    (Equiv.refl X) fun _ _ ↦ rfl).trans (orbitRelQuotientStabilizerEquiv ((1 : G) : G ⧸ K))

variable {X}

/-- `TauCeti.MulAction.orbitRelQuotientEquivProdQuotient` sends the `K`-orbit of `x` to the
diagonal orbit of `(x, K)`. -/
@[simp]
theorem orbitRelQuotientEquivProdQuotient_mk (K : Subgroup G) (x : X) :
    orbitRelQuotientEquivProdQuotient X K (Quotient.mk'' x) =
      Quotient.mk'' (x, ((1 : G) : G ⧸ K)) := by
  rw [orbitRelQuotientEquivProdQuotient, Equiv.trans_apply]
  exact (congrArg (orbitRelQuotientStabilizerEquiv ((1 : G) : G ⧸ K))
    (MulAction.orbitRelQuotientCongr_mk _ _ _ x)).trans (orbitRelQuotientStabilizerEquiv_mk _ x)

/-- The inverse of `TauCeti.MulAction.orbitRelQuotientEquivProdQuotient` sends the diagonal orbit
of `(x, g K)` to the `K`-orbit of `g⁻¹ • x`. -/
@[simp]
theorem orbitRelQuotientEquivProdQuotient_symm_mk (K : Subgroup G) (x : X) (g : G) :
    (orbitRelQuotientEquivProdQuotient X K).symm (Quotient.mk'' (x, (g : G ⧸ K))) =
      Quotient.mk'' (g⁻¹ • x) := by
  rw [Equiv.symm_apply_eq, orbitRelQuotientEquivProdQuotient_mk]
  exact Quotient.sound' ⟨g, by simp⟩

end TauCeti.MulAction

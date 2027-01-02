/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterKernel
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.NoCharacters
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Points and characters of the unipotent radical

Let `G` be an affine group of finite type over a field `k`. Its unipotent radical `R_u(G)` is a
smooth unipotent closed subgroup, so its rational points are unipotent and it has no nontrivial
characters. This file records both facts as statements about `G`:

* every rational point of `R_u(G)` is a unipotent point of `G`;
* the characters of `G` are trivial on `R_u(G)`, scheme-theoretically: the common kernel of the
  characters of `G` contains `R_u(G)`.

For a reduced connected solvable `G` over an algebraically closed field both inclusions are
equalities; see
`TauCeti.FiniteTypeCommHopfAlgCat.mem_quotientPointsSubgroup_unipotentRadical_iff` and
`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_characterKernelIdeal`.

The second fact is a case of a statement about every homomorphism from a smooth unipotent group to
an affine group: its image lies in the common kernel of the characters.

## Main declarations

* `smoothUnipotentCommHopfAlgProperty.characterKernelIdeal_toIdeal_le_ker`: the image of a
  homomorphism from a smooth unipotent group lies in the common kernel of the characters of its
  target.
* `FiniteTypeCommHopfAlgCat.isUnipotentPoint_of_mem_quotientPointsSubgroup_unipotentRadical`:
  rational points of `R_u(G)` are unipotent.
* `FiniteTypeCommHopfAlgCat.characterKernelIdeal_le_unipotentRadicalDefiningIdeal`: the
  characters of `G` are trivial on `R_u(G)`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u

/-- **The image of a homomorphism from a smooth unipotent group lies in the common kernel of the
characters of its target**, scheme-theoretically: its coordinate map `f` kills the character kernel
ideal, because a smooth unipotent group has no nontrivial characters. -/
theorem smoothUnipotentCommHopfAlgProperty.characterKernelIdeal_toIdeal_le_ker
    {k : Type u} [Field k] {K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hK : smoothUnipotentCommHopfAlgProperty k K) {H : CommHopfAlgCat.{u} k} (f : H ⟶ K.obj) :
    (_root_.CommHopfAlgCat.characterKernelIdeal H).toIdeal ≤
      RingHom.ker f.hom.toAlgHom.toRingHom := by
  have hK' := (smoothUnipotentCommHopfAlgProperty_iff k K).mp hK
  let _ : Algebra.Smooth k K := hK'.1
  let _ : IsReduced K := isReduced_of_smooth k K
  refine (_root_.CommHopfAlgCat.characterKernelIdeal_toIdeal_le_ker_iff H f.hom.toAlgHom).mpr
    fun x ↦ ?_
  rw [BialgHom.coe_toAlgHom, ← BialgHom.val_mapGroupLike,
    groupLike_eq_one_of_forall_isUnipotentPoint hK'.2 (f.hom.mapGroupLike x), GroupLike.val_one]

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k]
variable (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- Every rational point of the unipotent radical `R_u(G)` is unipotent. -/
theorem isUnipotentPoint_of_mem_quotientPointsSubgroup_unipotentRadical
    {g : WithConv (G →ₐ[k] k)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
      (CommAlgCat.of k k)) :
    HopfAlgebra.IsUnipotentPoint g := by
  obtain ⟨q, rfl⟩ := hg
  exact ((isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G).smoothUnipotent
    |>.isUnipotentPoint q).mapDomain
    (CommHopfAlgCat.mkQuotient G.obj (unipotentRadicalDefiningIdeal G)).hom

/-- The characters of `G` are trivial on its unipotent radical, scheme-theoretically. -/
theorem characterKernelIdeal_le_unipotentRadicalDefiningIdeal :
    _root_.CommHopfAlgCat.characterKernelIdeal G.obj ≤ unipotentRadicalDefiningIdeal G := by
  rw [← HopfIdeal.toIdeal_le_toIdeal,
    ← CommHopfAlgCat.mkQuotient_ker G.obj (unipotentRadicalDefiningIdeal G)]
  exact (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G).smoothUnipotent
    |>.characterKernelIdeal_toIdeal_le_ker (CommHopfAlgCat.mkQuotient G.obj _)

end FiniteTypeCommHopfAlgCat

end TauCeti

/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Maximal
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Character
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.NumberTheory.LocalField.Henselian

/-!
# Iwasawa cells and cocharacters fixed by Frobenius

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `𝒢` a smooth affine model over `𝒪[E]`, with connected fibres, of an affine group `G`
over `E`. Let `λ` be a cocharacter of `𝒢` such that `P(λ)` is a parabolic subgroup of `𝒢` and
`Z(λ)` is a torus over `𝒪[E]`. This is the situation of a reductive group scheme `𝒢`, where `G` is
an unramified group, `𝒢(𝒪[E])` a hyperspecial subgroup, `P(λ)` a Borel subgroup and `T = Z(λ)` a
maximal torus, not necessarily split.

The Iwasawa cells `U(λ)(E) t 𝒢(𝒪[E])` are indexed by `T(E) ⧸ (T(E) ∩ 𝒢(𝒪[E]))`, and
`T(E) ∩ 𝒢(𝒪[E])` is the group of compact elements of `T(E)`, that is, the kernel of the valuation
from `T(E)` to the cocharacters of `T` over `Breve E`. So the cells correspond to the cocharacters
fixed by Frobenius. The cell of `ν` is `U(λ)(E) ν(π) 𝒢(𝒪[E])`, for every uniformizer `π` of `E`.

The Satake transform of a function on `G(E)` is a function on `T(E) ⧸ (T(E) ∩ 𝒢(𝒪[E]))` with finite
support. By this bijection it is an element of the group algebra of the group of cocharacters fixed
by Frobenius.

## Main definitions

* `TauCeti.IntegralModel.SmoothModel.iwasawaCellEquivFixedCocharacters`: the bijection from the
  Iwasawa cells to the cocharacters of `T` fixed by Frobenius.

## Main results

* `TauCeti.IntegralModel.SmoothModel.iwasawaCellEquivFixedCocharacters_mk_mapDomain`: the cell of
  `t ∈ T(E)` corresponds to the valuation of `t`.
* `TauCeti.IntegralModel.SmoothModel.iwasawaCellEquivFixedCocharacters_symm_apply`: the cell of `ν`
  is that of `ν(π)`.

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.5 and §4.1–4.2.
* J. Tits, *Reductive groups over local fields*, in the same volume, §3.3.
-/

public section

open TauCeti.Cocharacter TauCeti.HopfAlgebra TauCeti.MultiplicativeType
  TauCeti.MaxUnramifiedCompletion ValuativeRel
open scoped TauCeti.PointTopology Pointwise

namespace TauCeti.IntegralModel.SmoothModel

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : FiniteTypeCommHopfAlgCat.{u, u} E}
  {𝒢 : SmoothModel 𝒪[E] E H} {l : 𝒢.coord →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]}
  [_root_.Coalgebra.IsCocomm 𝒪[E] (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal)]
  (h𝒢 : 𝒢.HasConnectedFibers)
  (hl : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] 𝒢.coord) (parabolicDefiningHopfIdeal l))
  (hZ : reductiveCommHopfAlgPropertyOver 𝒪[E]
    (.of 𝒪[E] (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal)))
  (hsplit : SplitsOver E (Breve E)
    (H ⧸ (leviDefiningHopfIdeal (𝒢.genericFiberCocharacter l)).toIdeal))

/-- **Iwasawa cells are indexed by the cocharacters fixed by Frobenius.** Let `𝒢` be a smooth model
over `𝒪[E]` of `G` with connected fibres, for instance a reductive model, and `λ` a cocharacter of
`𝒢` such that `P(λ)` is a parabolic subgroup of `𝒢` and `Z(λ)` is a torus over `𝒪[E]`. The double
cosets of `U(λ)(E)` and `𝒢(𝒪[E])` in `G(E)` correspond to the cocharacters of `Z(λ)` over `Breve E`
fixed by Frobenius. -/
noncomputable def iwasawaCellEquivFixedCocharacters :
    DoubleCoset.Quotient
        (unipotent E (𝒢.genericFiberCocharacter l) : Set (WithConv (H →ₐ[E] E)))
        𝒢.integralPoints ≃
      fixedCocharacters (H ⧸ (leviDefiningHopfIdeal (𝒢.genericFiberCocharacter l)).toIdeal)
        (frobenius E) :=
  have hrange := BialgHom.range_mapDomain_mkBialgHom_leviDefiningHopfIdeal (A := E)
    (𝒢.genericFiberCocharacter l)
  (Subgroup.quotientComapEquivDoubleCoset
    (fun t ↦ BialgHom.range_subtype_levi_le_normalizer_unipotent _ ⟨⟨_, hrange.le ⟨t, rfl⟩⟩, rfl⟩)
    (fun t _ hu ↦ mem_integralPoints_of_mul_mem (hrange.le ⟨t, rfl⟩) hu)
    (by
      rw [← MonoidHom.coe_range, hrange]
      exact levi_mul_unipotent_mul_integralPoints_eq_univ h𝒢 hl)).symm.trans <|
    (Subgroup.quotientEquivOfEq
      (comap_mapDomain_integralPoints_eq_generatedByCompactSubgroups hZ)).trans
        (torusQuotientGeneratedByCompactSubgroupsEquiv hsplit).toEquiv

/-- The cocharacter of the cell `U(λ)(E) t 𝒢(𝒪[E])`, for `t ∈ Z(λ)(E)`, is the valuation of `t`. -/
-- Not `@[simp]`: `simp` unfolds `BialgHom.mapDomain` in the left-hand side.
theorem iwasawaCellEquivFixedCocharacters_mk_mapDomain
    (t : WithConv (H ⧸ (leviDefiningHopfIdeal (𝒢.genericFiberCocharacter l)).toIdeal →ₐ[E] E)) :
    iwasawaCellEquivFixedCocharacters h𝒢 hl hZ hsplit (DoubleCoset.mk _ _
      (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _) t)) =
        torusValuation hsplit t := by
  rw [iwasawaCellEquivFixedCocharacters, Equiv.trans_apply,
    (Equiv.symm_apply_eq _).mpr (Subgroup.quotientComapEquivDoubleCoset_mk _ _ _ t).symm,
    Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    torusQuotientGeneratedByCompactSubgroupsEquiv_mk]

/-- For every uniformizer `π` of `E`, the cell of the cocharacter `ν` is
`U(λ)(E) ν(π) 𝒢(𝒪[E])`. -/
theorem iwasawaCellEquivFixedCocharacters_symm_apply {π : Eˣ} (hπ : IsUniformizer E π)
    (ν : fixedCocharacters
      (H ⧸ (leviDefiningHopfIdeal (𝒢.genericFiberCocharacter l)).toIdeal) (frobenius E)) :
    (iwasawaCellEquivFixedCocharacters h𝒢 hl hZ hsplit).symm ν = DoubleCoset.mk _ _
      (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _)
        (pointOfFixedCocharacter hsplit (fixedPoints_frobenius E) π ν)) := by
  rw [Equiv.symm_apply_eq, iwasawaCellEquivFixedCocharacters_mk_mapDomain,
    torusValuation_pointOfFixedCocharacter hsplit hπ]

end TauCeti.IntegralModel.SmoothModel

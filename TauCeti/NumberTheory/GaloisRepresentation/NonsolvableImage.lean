/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.GroupTheory.Solvable
import TauCeti.RepresentationTheory.SolvableImage
import TauCeti.RepresentationTheory.SolvableImage.Absolute

/-!
# Galois representations with nonsolvable image under solvable base change

Let `ρ` be a representation of a Galois group `Gal(L/F)` whose image is not solvable, and let
`K` be an intermediate field, normal over `F`, with `Gal(K/F)` solvable. Restricting `ρ` to the
subgroup `Gal(L/K)` of `Gal(L/F)` fixing `K` keeps its image nonsolvable: `Gal(L/K)` is the kernel
of the restriction map to `Gal(K/F)`, so the quotient by it embeds in a solvable group. When `ρ`
is two-dimensional, the restriction is therefore absolutely irreducible, over any coefficient
field (`Representation.isAbsolutelyIrreducible_of_not_isSolvable_range_asGroupHom`). Cyclotomic
extensions are abelian, and extensions of degree at most two are normal with cyclic Galois group,
so this applies in particular to `K = F(ζ_n)` and to `K = F(√d)` for `d ∈ F`.

Take for `ρ` a residual representation of `G_ℚ`, so that `L` is an algebraic closure of `ℚ`, on a
two-dimensional vector space over a finite field or an algebraic closure of `𝔽_p`, with nonsolvable
image. Then the residual representation is absolutely irreducible, and stays absolutely
irreducible, with nonsolvable image, on `G_K` for every solvable Galois extension `K/ℚ`, for
instance on `G_{ℚ(ζ_{p^n})}`. For an odd prime `p` it is absolutely irreducible on `G_{ℚ(√p*)}`,
where `p* = (-1)^((p-1)/2) p` (`TauCeti.Multiquadratic.oddPrimeDiscriminant`): take for `x` a
square root of `p*` in `L`. Modularity lifting theorems for two-dimensional Galois
representations that assume nonsolvable residual image use it in this form: it survives the
solvable base changes of their proofs. Where a formulation instead assumes absolute irreducibility
over `ℚ(√p*)` or over `ℚ(ζ_p)`, these results supply that condition.

No continuity is involved: the statements hold for the abstract group `Gal(L/F)`, so they apply
to continuous representations of profinite Galois groups as well.

## Main results

* `Representation.not_isSolvable_range_asGroupHom_comp_fixingSubgroup`: restriction to
  `Gal(L/K)` with `K/F` normal and `Gal(K/F)` solvable keeps the image nonsolvable.
* `Representation.isAbsolutelyIrreducible_comp_fixingSubgroup_of_not_isSolvable_range_asGroupHom`:
  a two-dimensional representation with nonsolvable image stays absolutely irreducible on such a
  `Gal(L/K)`.
* `Representation.isAbsolutelyIrreducible_comp_fixingSubgroup_of_isCyclotomicExtension`: the same
  for a cyclotomic intermediate field `K`.
* `Representation.isAbsolutelyIrreducible_comp_fixingSubgroup_of_finrank_le_two`: the same for an
  intermediate field `K` of degree at most two over `F`.
* `Representation.isAbsolutelyIrreducible_comp_fixingSubgroup_adjoin_simple_of_sq_eq_algebraMap`:
  the same for `F(x)` with `x² ∈ F`, such as `ℚ(√p*)`.

## References

* L. V. Dieulefait, A. M. Pacetti, *A simplified proof of Serre's conjecture*,
  arXiv:2108.07577v2, Theorem 1.5 and its proof, p. 4.
-/

public section

open Module IntermediateField

namespace Representation

variable {k F L V : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup V]

/-- Restricting a representation of `Gal(L/F)` with nonsolvable image to the subgroup fixing an
intermediate field `K`, normal over `F` with solvable Galois group, keeps the image
nonsolvable. -/
theorem not_isSolvable_range_asGroupHom_comp_fixingSubgroup [CommSemiring k] [Module k V]
    {ρ : Representation k (L ≃ₐ[F] L) V} (K : IntermediateField F L) [Normal F K]
    [Group.IsSolvable (K ≃ₐ[F] K)] (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    ¬ Group.IsSolvable (asGroupHom (ρ.comp K.fixingSubgroup.subtype)).range := by
  have hker := K.restrictNormalHom_ker
  have : K.fixingSubgroup.Normal := hker ▸ (AlgEquiv.restrictNormalHom K).normal_ker
  have : Group.IsSolvable ((L ≃ₐ[F] L) ⧸ K.fixingSubgroup) := by
    have : Group.IsSolvable ((L ≃ₐ[F] L) ⧸ (AlgEquiv.restrictNormalHom K).ker) :=
      Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective _)
    exact (QuotientGroup.quotientMulEquivOfEq hker).isSolvable_congr.mp this
  exact not_isSolvable_range_asGroupHom_comp_subtype K.fixingSubgroup h

/-- A two-dimensional representation of `Gal(L/F)` with nonsolvable image stays absolutely
irreducible on the subgroup fixing an intermediate field `K`, normal over `F` with solvable Galois
group. -/
theorem isAbsolutelyIrreducible_comp_fixingSubgroup_of_not_isSolvable_range_asGroupHom [Field k]
    [Module k V] {ρ : Representation k (L ≃ₐ[F] L) V} (hV : finrank k V = 2)
    (K : IntermediateField F L) [Normal F K] [Group.IsSolvable (K ≃ₐ[F] K)]
    (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    IsAbsolutelyIrreducible (ρ.comp K.fixingSubgroup.subtype) :=
  isAbsolutelyIrreducible_of_not_isSolvable_range_asGroupHom hV
    (not_isSolvable_range_asGroupHom_comp_fixingSubgroup K h)

/-- A two-dimensional representation of `Gal(L/F)` with nonsolvable image stays absolutely
irreducible on the subgroup fixing a cyclotomic intermediate field `K`, such as `F(ζ_n)`. -/
theorem isAbsolutelyIrreducible_comp_fixingSubgroup_of_isCyclotomicExtension [Field k]
    [Module k V] {ρ : Representation k (L ≃ₐ[F] L) V} (hV : finrank k V = 2) (S : Set ℕ)
    (K : IntermediateField F L) [IsCyclotomicExtension S F K]
    (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    IsAbsolutelyIrreducible (ρ.comp K.fixingSubgroup.subtype) :=
  have := (IsCyclotomicExtension.isGalois S F K).to_normal
  have := IsCyclotomicExtension.isMulCommutative S F K
  isAbsolutelyIrreducible_comp_fixingSubgroup_of_not_isSolvable_range_asGroupHom hV K h

/-- A two-dimensional representation of `Gal(L/F)` with nonsolvable image stays absolutely
irreducible on the subgroup fixing a finite intermediate field `K` of degree at most two over
`F`. -/
theorem isAbsolutelyIrreducible_comp_fixingSubgroup_of_finrank_le_two [Field k] [Module k V]
    {ρ : Representation k (L ≃ₐ[F] L) V} (hV : finrank k V = 2) (K : IntermediateField F L)
    [FiniteDimensional F K] (hK : finrank F K ≤ 2) (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    IsAbsolutelyIrreducible (ρ.comp K.fixingSubgroup.subtype) := by
  obtain hK | hK := hK.lt_or_eq
  · -- A field of degree one over `F` is `F`, which is fixed by the whole group.
    have h1 : finrank F K = 1 := by have : 0 < finrank F K := finrank_pos; omega
    rw [finrank_eq_one_iff.mp h1, fixingSubgroup_bot]
    have := QuotientGroup.subsingleton_quotient_top (G := Gal(L/F))
    exact isAbsolutelyIrreducible_comp_subtype_of_not_isSolvable_range_asGroupHom hV ⊤ h
  · -- A quadratic extension is normal with cyclic Galois group.
    have : Algebra.IsQuadraticExtension F K := ⟨hK⟩
    exact isAbsolutelyIrreducible_comp_fixingSubgroup_of_not_isSolvable_range_asGroupHom hV K h

/-- A two-dimensional representation of `Gal(L/F)` with nonsolvable image stays absolutely
irreducible on the subgroup fixing `F(x)`, for any square root `x` in `L` of an element of `F`.
For `F = ℚ` and `x² = p*`, where `p* = (-1)^((p-1)/2) p` for an odd prime `p`, this is absolute
irreducibility over `ℚ(√p*)`, a condition in modularity lifting theorems at `p` that are
formulated with it. -/
theorem isAbsolutelyIrreducible_comp_fixingSubgroup_adjoin_simple_of_sq_eq_algebraMap [Field k]
    [Module k V] {ρ : Representation k (L ≃ₐ[F] L) V} (hV : finrank k V = 2) {d : F} {x : L}
    (hx : x ^ 2 = algebraMap F L d) (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    IsAbsolutelyIrreducible (ρ.comp F⟮x⟯.fixingSubgroup.subtype) := by
  by_cases hxb : x ∈ (⊥ : IntermediateField F L)
  · rw [adjoin_simple_eq_bot_iff.mpr hxb]
    exact isAbsolutelyIrreducible_comp_fixingSubgroup_of_finrank_le_two hV ⊥ (by simp) h
  · have h2 := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_notMem_bot hx hxb
    have : FiniteDimensional F F⟮x⟯ := Module.finite_of_finrank_eq_succ h2
    exact isAbsolutelyIrreducible_comp_fixingSubgroup_of_finrank_le_two hV _ h2.le h

end Representation

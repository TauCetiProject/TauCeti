/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion

/-!
# Rational translates of the dynamic big cell cover the points over a local ring

Let `λ` be a cocharacter of a smooth affine group `G` over a field `k`. Its big cell is the image
of the open immersion `U_G(λ) × P_G(-λ) → G`. If the rational points `G(k)` are Zariski dense in
`G`, the translates `g U_G(λ) P_G(-λ)` with `g ∈ G(k)` cover `G`, and even its points over every
local `k`-algebra `A`:

`G(A) = G(k) U_G(λ)(A) P_G(-λ)(A)`

(`BialgHom.exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot`). It is enough to use the elements
`g` of a fixed Zariski dense subgroup of `G(k)`.

The proof moves the closed point of `Spec A` into the cell by a rational translation. As `A` is
local, the whole translated point then factors through the cell.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter

universe u v

namespace BialgHom

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- **Rational translates of the big cell cover the points over a local ring.** Let `λ` be a
cocharacter of a smooth affine group `G` over a field `k`, and `S` a Zariski dense subgroup of
`G(k)`. Over a local `k`-algebra `A`, every point of `G` is a product `g u q` with `g ∈ S`,
`u ∈ U_G(λ)(A)` and `q ∈ P_G(-λ)(A)`. -/
theorem exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot (l : H →ₐc[k] LaurentPolynomial k)
    {S : Subgroup (WithConv (H →ₐ[k] k))} (hS : HopfIdeal.vanishingIdeal S = ⊥)
    {A : Type v} [CommRing A] [IsLocalRing A] [Algebra k A] (x : WithConv (H →ₐ[k] A)) :
    ∃ g ∈ S, ∃ u ∈ unipotent A l, ∃ q ∈ parabolic A l.oppositeCocharacter,
      AlgHom.mapValue (Algebra.ofId k A) g * u * q = x := by
  let C := (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
  -- The cell contains a nonempty principal open subset `f ≠ 0` of `G`.
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  have : Nontrivial C := Bialgebra.nontrivial k
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  obtain ⟨f, hf, ψ, hψ⟩ :=
    l.bigCellCoordinateMap.toRingHom.exists_comp_eq_algebraMap_away_of_isOpenImmersion m
  -- A rational translate of `x` maps the closed point of `Spec A` into this open subset.
  obtain ⟨g, hg, hgf⟩ : ∃ g ∈ S, (AlgHom.mapValue (Algebra.ofId k A) g * x).ofConv f ∉
      IsLocalRing.maximalIdeal A := by
    by_contra! h
    refine hf ?_
    rw [HopfIdeal.eq_zero_of_forall_mapValue_mul_apply_eq_zero hS
      (AlgHom.mapValue (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)) x) (f := f)
      fun g hg ↦ ?_]
    · exact zero_mem _
    · rw [← AlgHom.mapValue_mapValue_ofId (IsScalarTower.toAlgHom k A _), ← map_mul]
      simpa using h g hg
  -- Hence the translate is a point `d` of the cell.
  let y := AlgHom.mapValue (Algebra.ofId k A) g * x
  let c : Localization.Away f →+* A := IsLocalization.Away.lift f (g := y.ofConv.toRingHom)
    (by simpa [y] using hgf)
  have hc : (c.comp ψ).comp l.bigCellCoordinateMap.toRingHom = y.ofConv.toRingHom := by
    rw [RingHom.comp_assoc, hψ, IsLocalization.Away.lift_comp]
  let d : C →ₐ[k] A := { c.comp ψ with
    commutes' r := by
      have h := DFunLike.congr_fun hc (algebraMap k H r)
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at h
      exact h.trans (y.ofConv.commutes r) }
  have hd : y = toConv (d.comp l.bigCellCoordinateMap) :=
    WithConv.ext (AlgHom.ext fun h ↦ (DFunLike.congr_fun hc h).symm)
  obtain ⟨u, hu, q, hq, huq⟩ := Set.mem_mul.mp (l.toConv_comp_bigCellCoordinateMap_mem d)
  refine ⟨g⁻¹, inv_mem hg, u, hu, q, hq, ?_⟩
  rw [mul_assoc, huq, ← hd, map_inv, inv_mul_cancel_left]

end BialgHom

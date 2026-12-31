/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion

/-!
# Field-valued points of the dynamic big cell

Let `λ` be a cocharacter of a smooth affine group `G` over a commutative ring `R`. The product map
`U(λ) × P(-λ) → G` is an open immersion, and its image is the big cell. For points with values in a
field `F` this has the following consequences.

* `BialgHom.exists_unipotent_mul_parabolic_eq_of_injective`: a point of `G(F)`
  that is injective on functions, that is, a generic point of `G`, lies in the big cell.
* `BialgHom.exists_unipotent_mul_parabolic_eq_mul_mapValue`: so do all its translates by points of
  `G` over a subring of `F`.
* `BialgHom.exists_unipotent_mul_parabolic_eq_of_mapValue`: a point of `G(F)` that is a product
  `u q` with `u ∈ U(λ)` and `q ∈ P(-λ)` over some domain extending `F` is such a product over `F`,
  with the same factors.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra

universe u v

namespace BialgHom

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H]
  {F : Type v} [Field F] [Algebra R F]

/-- Every point `u q` of the big cell with values in a domain has a principal open neighbourhood `f`
in `G` whose field-valued points lie in the big cell. -/
private theorem exists_forall_exists_mul_eq (l : H →ₐc[R] LaurentPolynomial R)
    {B : Type*} [CommRing B] [IsDomain B] [Algebra R B]
    {u q : WithConv (H →ₐ[R] B)} (hu : u ∈ unipotent B l)
    (hq : q ∈ parabolic B l.oppositeCocharacter) :
    ∃ f : H, (u * q).ofConv f ≠ 0 ∧ ∀ x : WithConv (H →ₐ[R] F), x.ofConv f ≠ 0 →
      ∃ u ∈ unipotent F l, ∃ q ∈ parabolic F l.oppositeCocharacter, u * q = x := by
  let C := (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
  obtain ⟨d, hd⟩ := (l.exists_comp_bigCellCoordinateMap_eq_iff (g := (u * q).ofConv)).mpr
    ⟨u, hu, q, hq, rfl⟩
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  have := RingHom.ker_isPrime d.toRingHom
  obtain ⟨f, hf, ψ, hψ⟩ :=
    l.bigCellCoordinateMap.toRingHom.exists_comp_eq_algebraMap_away_of_isOpenImmersion
      (RingHom.ker d.toRingHom)
  refine ⟨f, by rwa [← hd], fun x hx ↦ ?_⟩
  let c : Localization.Away f →+* F := IsLocalization.Away.lift f (g := x.ofConv.toRingHom)
    (by simpa using hx)
  have hc : (c.comp ψ).comp l.bigCellCoordinateMap.toRingHom = x.ofConv.toRingHom := by
    rw [RingHom.comp_assoc, hψ, IsLocalization.Away.lift_comp]
  let e : C →ₐ[R] F := { c.comp ψ with
    commutes' r := by
      have h := DFunLike.congr_fun hc (algebraMap R H r)
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at h
      exact h.trans (x.ofConv.commutes r) }
  exact l.exists_comp_bigCellCoordinateMap_eq_iff.mp
    ⟨e, AlgHom.ext fun h ↦ DFunLike.congr_fun hc h⟩

/-- **Generic points lie in the big cell.** A point with values in a field that is injective on
functions is a product of a point of `U(λ)` and a point of `P(-λ)`. -/
theorem exists_unipotent_mul_parabolic_eq_of_injective (l : H →ₐc[R] LaurentPolynomial R)
    {x : WithConv (H →ₐ[R] F)} (hx : Function.Injective x.ofConv) :
    ∃ u ∈ unipotent F l, ∃ q ∈ parabolic F l.oppositeCocharacter, u * q = x := by
  have hR : Function.Injective (algebraMap R H) :=
    Function.LeftInverse.injective (g := Coalgebra.counit (R := R)) fun r ↦ by simp
  have : IsDomain R := (hx.comp hR).isDomain (x.ofConv.toRingHom.comp (algebraMap R H))
  obtain ⟨f, hf, h⟩ := l.exists_forall_exists_mul_eq (F := F) (B := R) (one_mem _) (one_mem _)
  exact h x fun h0 ↦ hf (by rw [(map_eq_zero_iff _ hx).mp h0, map_zero])

/-- **Translates of generic points lie in the big cell.** Let `x` be a point of `G` with values in
an `S`-algebra `F` which is a field, and suppose that `x` is injective on the functions on `G_S`.
For every `g ∈ G(S)` the point `x g` is a product of a point of `U(λ)` and a point of `P(-λ)`. -/
theorem exists_unipotent_mul_parabolic_eq_mul_mapValue {S : Type u} [CommRing S]
    [Algebra R S] [Algebra S F] [IsScalarTower R S F]
    (l : H →ₐc[R] LaurentPolynomial R) {x : WithConv (H →ₐ[R] F)}
    (hx : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := S) x).ofConv)
    (g : WithConv (H →ₐ[R] S)) :
    ∃ u ∈ unipotent F l, ∃ q ∈ parabolic F l.oppositeCocharacter,
      u * q = x * AlgHom.mapValue (IsScalarTower.toAlgHom R S F) g := by
  let y := x * AlgHom.mapValue (IsScalarTower.toAlgHom R S F) g
  have hy : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := S) y).ofConv := by
    rw [← baseChangePointsMulEquiv_comp_rightTranslationAlgHom]
    refine hx.comp (Function.HasLeftInverse.injective ⟨rightTranslationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := S) g)⁻¹, fun a ↦ ?_⟩)
    have := DFunLike.congr_fun (map_mul rightTranslationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := S) g)⁻¹ (AlgHom.baseChangePointsMulEquiv g)) a
    rw [inv_mul_cancel, map_one, AlgHom.one_apply, AlgHom.mul_apply] at this
    exact this.symm
  obtain ⟨u, hu, q, hq, h⟩ :=
    (l.baseChangeCocharacter S).exists_unipotent_mul_parabolic_eq_of_injective hy
  obtain ⟨u, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective u
  obtain ⟨q, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective q
  rw [BialgHom.oppositeCocharacter_baseChangeCocharacter] at hq
  exact ⟨u, (baseChangePointsMulEquiv_mem_unipotent_iff l u).mp hu, q,
    (baseChangePointsMulEquiv_mem_parabolic_iff _ q).mp hq,
    (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).injective (by rw [map_mul, h])⟩

/-- **Membership in the big cell descends along extensions of fields.** If the image of
`x ∈ G(F)` over a domain `B` extending `F` is `u q` with `u ∈ U(λ)(B)` and `q ∈ P(-λ)(B)`, then `u`
and `q` come from points over `F` with product `x`. -/
theorem exists_unipotent_mul_parabolic_eq_of_mapValue (l : H →ₐc[R] LaurentPolynomial R)
    {B : Type*} [CommRing B] [IsDomain B] [Algebra R B] (φ : F →ₐ[R] B) {x : WithConv (H →ₐ[R] F)}
    {u q : WithConv (H →ₐ[R] B)} (hu : u ∈ unipotent B l)
    (hq : q ∈ parabolic B l.oppositeCocharacter) (hx : u * q = AlgHom.mapValue φ x) :
    ∃ u' ∈ unipotent F l, ∃ q' ∈ parabolic F l.oppositeCocharacter, u' * q' = x ∧
      AlgHom.mapValue φ u' = u ∧ AlgHom.mapValue φ q' = q := by
  obtain ⟨f, hf, h⟩ := l.exists_forall_exists_mul_eq (F := F) hu hq
  obtain ⟨u', hu', q', hq', h'⟩ := h x fun h0 ↦ hf (by rw [hx]; simp [h0])
  refine ⟨u', hu', q', hq', h', ?_⟩
  have := Subgroup.mul_injective_of_disjoint (disjoint_unipotent_parabolic_oppositeCocharacter l)
    (a₁ := (⟨_, unipotent_le_comap φ hu'⟩, ⟨_, parabolic_le_comap φ hq'⟩))
    (a₂ := (⟨u, hu⟩, ⟨q, hq⟩)) (by simp only [← map_mul, h', hx])
  simpa [Prod.ext_iff, Subtype.ext_iff] using this

end BialgHom

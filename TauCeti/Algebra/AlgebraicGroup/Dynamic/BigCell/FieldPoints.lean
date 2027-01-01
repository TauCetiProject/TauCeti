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

/-!
# Field-valued points of the dynamic big cell

Let `λ` be a cocharacter of a smooth affine group `G` over a commutative ring `R`. The product map
`U(λ) × P(-λ) → G` is an open immersion, and its image is the big cell. For points with values in a
field `F` this has the following consequences.

* `BialgHom.exists_forall_ne_zero_exists_unipotent_mul_parabolic_eq`: for each field-valued point
  `u q` of the big cell, there is a function `f` on `G` with `f (u q) ≠ 0` such that, for every
  field `F`, all points of `G(F)` with `f ≠ 0` are in the big cell. The point `u q` can also have
  values in a nontrivial ring.
* `BialgHom.exists_unipotent_mul_parabolic_eq_of_injective`: a point of `G(F)`
  that is injective on functions, that is, a generic point of `G`, lies in the big cell.
* `BialgHom.exists_unipotent_mul_parabolic_eq_mul_mapValue`: if `F` is an algebra over an
  `R`-algebra `S` and `x ∈ G(F)` is generic for the base change `G_S`, that is, injective on the
  functions on `G_S`, then all translates of `x` by points of `G(S)` lie in the big cell.
* `BialgHom.exists_unipotent_mul_parabolic_eq_of_mapValue`: a point of `G(F)` that is a product
  `u q` with `u ∈ U(λ)` and `q ∈ P(-λ)` over some nontrivial `F`-algebra is such a product over `F`,
  with the same factors.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra

universe u

namespace BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H]
  {F : Type*} [Field F] [Algebra R F]

/-- For every point `u q` of the big cell with values in a nontrivial ring `B`, there is a function
`f` on `G` whose value at `u q` is not zero, such that every point of `G` with values in any field
at which `f` is not zero lies in the big cell. If `B` is a field, this says that the principal open
subset of `f` is a neighbourhood of `u q`. For a general `B` it does not, because the value of `f`
at `u q` does not need to be a unit. -/
theorem exists_forall_ne_zero_exists_unipotent_mul_parabolic_eq (l : H →ₐc[R] LaurentPolynomial R)
    {B : Type*} [CommRing B] [Nontrivial B] [Algebra R B]
    {u q : WithConv (H →ₐ[R] B)} (hu : u ∈ unipotent B l)
    (hq : q ∈ parabolic B l.oppositeCocharacter) :
    ∃ f : H, (u * q).ofConv f ≠ 0 ∧ ∀ {F : Type u} [Field F] [Algebra R F]
      (x : WithConv (H →ₐ[R] F)), x.ofConv f ≠ 0 →
        ∃ u ∈ unipotent F l, ∃ q ∈ parabolic F l.oppositeCocharacter, u * q = x := by
  obtain ⟨d, hd⟩ := (l.exists_comp_bigCellCoordinateMap_eq_iff (g := (u * q).ofConv)).mpr
    ⟨u, hu, q, hq, toConv_ofConv _⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  obtain ⟨f, hf, hcell⟩ :=
    l.exists_forall_isUnit_exists_unipotent_mul_parabolic_eq (m.comap d.toRingHom)
  refine ⟨f, fun h0 ↦ hf ?_, fun {F} _ _ x hx ↦ hcell x hx.isUnit⟩
  have h1 : d (l.bigCellCoordinateMap f) = 0 := by simpa [← hd] using h0
  exact Ideal.mem_comap.mpr (h1 ▸ m.zero_mem)

/-- **Generic points lie in the big cell.** A point with values in a field that is injective on
functions is a product of a point of `U(λ)` and a point of `P(-λ)`. -/
theorem exists_unipotent_mul_parabolic_eq_of_injective (l : H →ₐc[R] LaurentPolynomial R)
    {x : WithConv (H →ₐ[R] F)} (hx : Function.Injective x.ofConv) :
    ∃ u ∈ unipotent F l, ∃ q ∈ parabolic F l.oppositeCocharacter, u * q = x := by
  have : Nontrivial H := x.ofConv.toRingHom.domain_nontrivial
  have : Nontrivial R := (algebraMap R H).domain_nontrivial
  obtain ⟨f, hf, h⟩ := l.exists_forall_ne_zero_exists_unipotent_mul_parabolic_eq (B := R)
    (one_mem _) (one_mem _)
  exact h x fun h0 ↦ hf (by rw [(map_eq_zero_iff _ hx).mp h0, map_zero])

/-- **Translates of generic points lie in the big cell.** Let `x` be a point of `G` with values in
an `S`-algebra `F` which is a field, and suppose that `x` is injective on the functions on `G_S`.
For every `g ∈ G(S)` the point `x g` is a product of a point of `U(λ)` and a point of `P(-λ)`. -/
theorem exists_unipotent_mul_parabolic_eq_mul_mapValue {S : Type*} [CommRing S]
    [Algebra R S] [Algebra S F] [IsScalarTower R S F]
    (l : H →ₐc[R] LaurentPolynomial R) {x : WithConv (H →ₐ[R] F)}
    (hx : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := S) x).ofConv)
    (g : WithConv (H →ₐ[R] S)) :
    ∃ u ∈ unipotent F l, ∃ q ∈ parabolic F l.oppositeCocharacter,
      u * q = x * AlgHom.mapValue (IsScalarTower.toAlgHom R S F) g := by
  let y := x * AlgHom.mapValue (IsScalarTower.toAlgHom R S F) g
  have hy : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := S) y).ofConv := by
    rw [← baseChangePointsMulEquiv_comp_rightTranslationAlgHom]
    exact hx.comp (rightTranslationAlgHom_injective _)
  obtain ⟨u, hu, q, hq, h⟩ :=
    (l.baseChangeCocharacter S).exists_unipotent_mul_parabolic_eq_of_injective hy
  obtain ⟨u, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective u
  obtain ⟨q, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective q
  rw [BialgHom.oppositeCocharacter_baseChangeCocharacter] at hq
  exact ⟨u, (baseChangePointsMulEquiv_mem_unipotent_iff l u).mp hu, q,
    (baseChangePointsMulEquiv_mem_parabolic_iff _ q).mp hq,
    (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).injective (by rw [map_mul, h])⟩

/-- **Membership in the big cell descends along extensions of fields.** If the image of
`x ∈ G(F)` over a nontrivial `F`-algebra `B` is `u q` with `u ∈ U(λ)(B)` and `q ∈ P(-λ)(B)`, then
`u` and `q` come from points over `F` with product `x`. -/
theorem exists_unipotent_mul_parabolic_eq_of_mapValue (l : H →ₐc[R] LaurentPolynomial R)
    {B : Type*} [CommRing B] [Nontrivial B] [Algebra R B] (φ : F →ₐ[R] B) {x : WithConv (H →ₐ[R] F)}
    {u q : WithConv (H →ₐ[R] B)} (hu : u ∈ unipotent B l)
    (hq : q ∈ parabolic B l.oppositeCocharacter) (hx : u * q = AlgHom.mapValue φ x) :
    ∃ u' ∈ unipotent F l, ∃ q' ∈ parabolic F l.oppositeCocharacter, u' * q' = x ∧
      AlgHom.mapValue φ u' = u ∧ AlgHom.mapValue φ q' = q := by
  obtain ⟨f, hf, h⟩ := l.exists_forall_ne_zero_exists_unipotent_mul_parabolic_eq hu hq
  obtain ⟨u', hu', q', hq', h'⟩ := h x fun h0 ↦ hf (by rw [hx]; simp [h0])
  refine ⟨u', hu', q', hq', h', ?_⟩
  have := Subgroup.mul_injective_of_disjoint (disjoint_unipotent_parabolic_oppositeCocharacter l)
    (a₁ := (⟨_, unipotent_le_comap φ hu'⟩, ⟨_, parabolic_le_comap φ hq'⟩))
    (a₂ := (⟨u, hu⟩, ⟨q, hq⟩)) (by simp only [← map_mul, h', hx])
  simpa [Prod.ext_iff, Subtype.ext_iff] using this

end BialgHom

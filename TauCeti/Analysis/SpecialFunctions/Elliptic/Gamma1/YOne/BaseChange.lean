/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Limits.Affine.Product
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints

/-!
# The complex curve `Y₁(N)_ℂ` and its points `u₁(z)`

Let `Y₁(N)_ℂ` be the base change to `ℂ` of the scheme `Y₁(N)`. It is closed in
`Spec ℂ × Spec ℤ[A, B][Δ⁻¹]`, so it is affine. For `N ≥ 4` the uniformisation
`TauCeti.gamma1QuotientEquivYOnePoints` gives for every `z ∈ ℍ` the complex point
`u₁(z) = (E_z, 1 / N)` of `Y₁(N)_ℂ`, where `E_z = ℂ / (ℤ z + ℤ)`, and every point over `ℂ` is of
this form. As `Y₁(N)_ℂ` is smooth, its points over `ℂ` are dense, so a regular function is
determined by its values at the points `u₁(z)`.

## Main definitions

* `TauCeti.complexYOne`: the scheme `Y₁(N)_ℂ` over `ℂ`.
* `TauCeti.complexYOnePoint`: its complex point `u₁(z) = (E_z, 1 / N)`, for `z ∈ ℍ`.

## Main results

* `TauCeti.exists_complexYOnePoint_eq`: every point of `Y₁(N)_ℂ` over `ℂ` is `u₁(z)` for some `z`.
* `TauCeti.eq_of_sectionValue_complexYOnePoint_eq`: a regular function on an open subset of
  `Y₁(N)_ℂ` is determined by its values at the points `u₁(z)`.
* `TauCeti.isAffine_complexYOne`: the scheme `Y₁(N)_ℂ` is affine.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.3 (Tate normal form) and Chapter 4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry CongruenceSubgroup UpperHalfPlane
open TauCeti.AlgebraicGeometry.UniversalTate

namespace TauCeti

/-- The complex modular curve `Y₁(N)_ℂ`, the base change to `ℂ` of the scheme `Y₁(N)`. -/
noncomputable abbrev complexYOne (N : ℕ) : Scheme.{0} :=
  Spec (.of ℂ) ⨯ yOne.{0} N

/-- `Y₁(N)_ℂ` is a scheme over `ℂ` by the first projection. -/
noncomputable instance (N : ℕ) : (complexYOne N).Over (Spec (.of ℂ)) :=
  ⟨prod.fst⟩

/-- The structure morphism of `Y₁(N)_ℂ` is the first projection. -/
@[simp]
theorem complexYOne_over (N : ℕ) : complexYOne N ↘ Spec (.of ℂ) = prod.fst :=
  (rfl)

variable {N : ℕ}

/-- The complex point `u₁(z) = (E_z, 1 / N)` of `Y₁(N)_ℂ`, for `z ∈ ℍ`. -/
noncomputable def complexYOnePoint (hN : 4 ≤ N) (z : ℍ) : Spec (.of ℂ) ⟶ complexYOne N :=
  prod.lift (𝟙 _) (gamma1QuotientEquivYOnePoints N hN ⟦z⟧)

/-- `u₁(z)` is a point of `Y₁(N)_ℂ` over `ℂ`. -/
@[reassoc (attr := simp)]
theorem complexYOnePoint_fst (hN : 4 ≤ N) (z : ℍ) : complexYOnePoint hN z ≫ prod.fst = 𝟙 _ :=
  prod.lift_fst _ _

/-- `u₁(z)` lies over the complex point of `Y₁(N)` attached to the orbit of `z`. -/
@[reassoc (attr := simp)]
theorem complexYOnePoint_snd (hN : 4 ≤ N) (z : ℍ) :
    complexYOnePoint hN z ≫ prod.snd = gamma1QuotientEquivYOnePoints N hN ⟦z⟧ :=
  prod.lift_snd _ _

/-- Every point of `Y₁(N)_ℂ` over `ℂ`, that is, every complex point whose first projection is the
identity of `Spec ℂ`, is `u₁(z)` for some `z ∈ ℍ`. -/
theorem exists_complexYOnePoint_eq (hN : 4 ≤ N) {x : Spec (.of ℂ) ⟶ complexYOne N}
    (hx : x ≫ prod.fst = 𝟙 _) : ∃ z, complexYOnePoint hN z = x := by
  obtain ⟨q, hq⟩ := (gamma1QuotientEquivYOnePoints N hN).surjective (x ≫ prod.snd)
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  exact ⟨z, by ext1 <;> simp [hx, hq]⟩

/-- A regular function on an open subset of `Y₁(N)_ℂ` is determined by its values at the points
`u₁(z)`. -/
theorem eq_of_sectionValue_complexYOnePoint_eq (hN : 4 ≤ N) {U : (complexYOne N).Opens}
    {s t : Γ(complexYOne N, U)}
    (h : ∀ z, (complexYOnePoint hN z).sectionValue s = (complexYOnePoint hN z).sectionValue t) :
    s = t := by
  have : Smooth (complexYOne N ↘ Spec (.of ℂ)) :=
    (smoothOfRelativeDimension_one_prod_fst_yOne fun b ↦
      (Spec.natCast_residueField_ne_zero_iff b).2 (Nat.cast_ne_zero.2 (by omega))).smooth
  refine (complexYOne N ↘ Spec (.of ℂ)).eq_of_sectionValue_points_eq (K := ℂ) fun x ↦ ?_
  have hx : x.val ≫ complexYOne N ↘ Spec (.of ℂ) = 𝟙 _ := by
    rw [x.property, Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨z, hz⟩ := exists_complexYOnePoint_eq hN hx
  rw [← hz, h]

/-- `Y₁(N)_ℂ` is closed in `Spec ℂ × Spec ℤ[A, B][Δ⁻¹]`. -/
instance isClosedImmersion_prodMap_yOneι_complex (N : ℕ) :
    IsClosedImmersion (prod.map (𝟙 (Spec (.of ℂ))) (yOneι.{0} N)) :=
  isClosedImmersion_prodMap_yOneι fun hN b ↦
    (Spec.natCast_residueField_ne_zero_iff b).2 (Nat.cast_ne_zero.2 (by omega))

/-- The scheme `Y₁(N)_ℂ` is affine. -/
instance isAffine_complexYOne (N : ℕ) : IsAffine (complexYOne N) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine
    (prod.map (𝟙 (Spec (.of ℂ))) (yOneι.{0} N))).1

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Veronese

/-!
# Weighted blow-ups of affine schemes are blow-ups

Let `A` be a commutative ring and `I : ℕ → Ideal A` a family of ideals with `I₀ = A` and
`I_m I_n ⊆ I_{m+n}` (`SetLike.GradedMonoid I`). The scheme `Proj (⨁ₙ Iₙ tⁿ)`, for the graded
subalgebra `TauCeti.coeffSubalgebra I = ⨁ₙ Iₙ tⁿ` of `A[t]`, is the classical weighted blow-up of
`Spec A` along `I`. This file shows that it is an ordinary blow-up, of `Spec A` along a single
ideal `I_d`.

If `I_{dk} = (I_d)ᵏ` for every `k`, with `d ≠ 0`, the `d`-th Veronese subalgebra of `⨁ₙ Iₙ tⁿ` is
the Rees algebra `A[I_d t]` (`TauCeti.coeffSubalgebra.reesAlgebraEquivVeronese`), and passing to a
Veronese subalgebra does not change `Proj` (`AlgebraicGeometry.Proj.isoOfVeroneseEquiv`), so

`Proj (⨁ₙ Iₙ tⁿ) ≅ Proj A[I_d t]` over `Spec A`.

When `⨁ₙ Iₙ tⁿ` is a finitely generated `A`-algebra, the hypothesis holds for every positive
multiple `d` of some `e ≥ 1` (`TauCeti.coeffSubalgebra.exists_mul_eq_pow`).

## Main definitions

* `AlgebraicGeometry.Proj.coeffSubalgebraIsoReesAlgebra I d h`: if `I_{dk} = (I_d)ᵏ` for every `k`,
  the isomorphism `Proj (⨁ₙ Iₙ tⁿ) ≅ Proj A[I_d t]`.

## Main results

* `AlgebraicGeometry.Proj.coeffSubalgebraIsoReesAlgebra_hom_toSpecCoeff`: this isomorphism lies
  over `Spec A`.
* `TauCeti.AlgebraicGeometry.exists_proj_coeffSubalgebra_iso_proj_reesAlgebra`: **the classical
  weighted blow-up is a blow-up.** If `⨁ₙ Iₙ tⁿ` is a finitely generated `A`-algebra, there is
  `e ≥ 1` such that for every positive multiple `d` of `e`, `Proj (⨁ₙ Iₙ tⁿ)` is isomorphic over
  `Spec A` to the blow-up `Proj A[I_d t]` of `Spec A` along `I_d`.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Functorial embedded resolution via weighted blowings
  up*, §3.4.
* D. Abramovich, M. H. Quek, *Logarithmic resolution via multi-weighted blow-ups*, Remark 3.11.
* A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), §2.4.7.
-/
public section

noncomputable section

open CategoryTheory TauCeti TauCeti.GradedAlgebra

namespace AlgebraicGeometry.Proj

universe u

variable {R : Type u} [CommRing R] (I : ℕ → Ideal R) [SetLike.GradedMonoid I] (d : ℕ) [NeZero d]

/-- **A weighted blow-up generated in degree `d` is the blow-up of `I_d`.** For a graded family `I`
of ideals of `R` and `d ≠ 0` with `I_{dk} = (I_d)ᵏ` for every `k`, `Proj (⨁ₙ Iₙ tⁿ)` is
isomorphic to the blow-up `Proj R[I_d t]` of `Spec R` along `I_d`, over `Spec R`
(`coeffSubalgebraIsoReesAlgebra_hom_toSpecCoeff`). It is induced by the isomorphism of `R[I_d t]`
with the `d`-th Veronese subalgebra of `⨁ₙ Iₙ tⁿ`
(`TauCeti.coeffSubalgebra.reesAlgebraEquivVeronese`). -/
def coeffSubalgebraIsoReesAlgebra (h : ∀ k, I (d * k) = I d ^ k) :
    Proj (coeffSubalgebra.grade I) ≅ Proj (reesAlgebra.grade (I d)) :=
  (isoOfVeroneseEquiv (coeffSubalgebra.grade I) d (coeffSubalgebra.reesAlgebraEquivVeronese I d h)
    fun _ _ ↦ coeffSubalgebra.reesAlgebraEquivVeronese_mem_veroneseGrading_iff I d h).symm

/-- The isomorphism `Proj (⨁ₙ Iₙ tⁿ) ≅ Proj R[I_d t]` is the inverse of the isomorphism
`Proj R[I_d t] ≅ Proj (⨁ₙ Iₙ tⁿ)` induced by `TauCeti.coeffSubalgebra.reesAlgebraEquivVeronese`. -/
theorem coeffSubalgebraIsoReesAlgebra_def (h : ∀ k, I (d * k) = I d ^ k) :
    coeffSubalgebraIsoReesAlgebra I d h =
      (isoOfVeroneseEquiv (coeffSubalgebra.grade I) d
        (coeffSubalgebra.reesAlgebraEquivVeronese I d h)
        fun _ _ ↦ coeffSubalgebra.reesAlgebraEquivVeronese_mem_veroneseGrading_iff I d h).symm :=
  (rfl)

/-- The isomorphism `Proj (⨁ₙ Iₙ tⁿ) ≅ Proj R[I_d t]` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem coeffSubalgebraIsoReesAlgebra_hom_toSpecCoeff (h : ∀ k, I (d * k) = I d ^ k) :
    (coeffSubalgebraIsoReesAlgebra I d h).hom ≫ toSpecCoeff (reesAlgebra.grade (I d)) =
      toSpecCoeff (coeffSubalgebra.grade I) :=
  isoOfVeroneseEquiv_inv_toSpecCoeff _ _ _ _

/-- The inverse isomorphism `Proj R[I_d t] ≅ Proj (⨁ₙ Iₙ tⁿ)` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem coeffSubalgebraIsoReesAlgebra_inv_toSpecCoeff (h : ∀ k, I (d * k) = I d ^ k) :
    (coeffSubalgebraIsoReesAlgebra I d h).inv ≫ toSpecCoeff (coeffSubalgebra.grade I) =
      toSpecCoeff (reesAlgebra.grade (I d)) :=
  isoOfVeroneseEquiv_hom_toSpecCoeff _ _ _ _

end AlgebraicGeometry.Proj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- **The classical weighted blow-up is a blow-up**, affine form (Abramovich–Quek, *Logarithmic
resolution via multi-weighted blow-ups*, Remark 3.11; Abramovich–Temkin–Włodarczyk, *Functorial
embedded resolution via weighted blowings up*, §3.4). Let `A` be a commutative ring and `I_n`,
`n ∈ ℕ`, ideals with `I₀ = A` and `I_m I_n ⊆ I_{m+n}` whose algebra `⨁ₙ Iₙ tⁿ ⊆ A[t]` is finitely
generated over `A`. Then there is `e ≥ 1` such that for every positive multiple `d` of `e`,
`Proj (⨁ₙ Iₙ tⁿ)` is isomorphic over `Spec A` to the blow-up `Proj A[I_d t]` of `Spec A` along
`I_d`. -/
theorem exists_proj_coeffSubalgebra_iso_proj_reesAlgebra {A : Type u} [CommRing A]
    (I : ℕ → Ideal A) [SetLike.GradedMonoid I] (hI : (coeffSubalgebra I).FG) :
    ∃ e, 0 < e ∧ ∀ ⦃d : ℕ⦄, 0 < d → e ∣ d →
      ∃ φ : Proj (coeffSubalgebra.grade I) ≅ Proj (reesAlgebra.grade (I d)),
        φ.hom ≫ Proj.toSpecCoeff _ = Proj.toSpecCoeff _ := by
  have : Algebra.FiniteType A (coeffSubalgebra I) := (Subalgebra.fg_iff_finiteType _).mp hI
  obtain ⟨e, he, hpow⟩ := coeffSubalgebra.exists_mul_eq_pow I
  refine ⟨e, he, fun d hd hed ↦ ?_⟩
  have : NeZero d := ⟨hd.ne'⟩
  -- The Veronese condition `I_{dk} = (I_d)ᵏ`, where `k = 0` holds because `1 ∈ I₀`.
  have h (k : ℕ) : I (d * k) = I d ^ k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [mul_zero, pow_zero, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      exact SetLike.GradedOne.one_mem
    · rw [mul_comm]
      exact hpow hed hk
  exact ⟨Proj.coeffSubalgebraIsoReesAlgebra I d h,
    Proj.coeffSubalgebraIsoReesAlgebra_hom_toSpecCoeff I d h⟩

end TauCeti.AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.RationalPoint
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.SeparablePoint
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Splitting
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Torsion
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Full `ℓ`-torsion of the Picard group after a finite separable extension

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `K`, and let
`ℓ` be a prime different from the characteristic of `K`. Then there is a finite separable
extension `L / K` such that `X_L` has an `L`-rational point and the `ℓ`-torsion of the Picard
group of `X_L` is `(ℤ/ℓℤ) ^ (2g)`. When `g ≥ 2`, the extension can be chosen of degree at most
`(2g - 2) · (ℓ ^ (2g))!` over `K`: the extension and the bound of the proof of the semistable
reduction theorem in the Stacks Project. No algebraically closed field is assumed.

The degree-zero Picard component `Pic⁰_{X/K}` is represented by the commutative group scheme
`picardComponent (X ↘ Spec K) 0` (`TauCeti.AlgebraicGeometry.hasPicardComponent_of_field`). Since
`ℓ` is nonzero in `K`, its `ℓ`-torsion `Pic⁰_{X/K}[ℓ]` is finite and étale over `K`
(`isFinite_torsion_picardComponent_zero` and `etale_torsion_picardComponent_zero` in
`TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Torsion`), of rank `ℓ ^ (2g)`
(`finrank_torsion_picardComponent_zero_eq_natAbs_pow`): the rank is the degree of multiplication
by `ℓ` on the Jacobian, an abelian variety of dimension `g`, and that degree is `ℓ ^ (2g)` in every
characteristic (`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`).

The extension is built in two steps. First `X` acquires a rational point over a finite separable
extension `K₁ / K`, of degree at most `2g - 2` when `g ≥ 2`
(`AlgebraicGeometry.Scheme.exists_finrank_le_and_section_of_two_le_genus`). Then the finite étale
group scheme `Pic⁰_{X/K}[ℓ]` splits over a finite Galois extension `L / K₁` of degree dividing
`(ℓ ^ (2g))!` (`TauCeti.GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom`),
so that the `ℓ`-torsion of the group of `L`-points of `Pic⁰_{X/K}` is `(ℤ/ℓℤ) ^ (2g)`. The rational
point of `X_{K₁}` gives one of `X_L`, and with it the `ℓ`-torsion `L`-points of `Pic⁰_{X/K}` are the
`ℓ`-torsion line bundles on `X_L`
(`TauCeti.AlgebraicGeometry.picardComponentZeroTorsionMulEquivOfSection`). Without a rational
point, an `L`-point of `Pic⁰_{X/K}` need not be the class of a line bundle on `X_L`, which is why
the rational point is part of the construction.

## Main results

In the namespace `AlgebraicGeometry.Scheme`:

* `exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`:
  if `X` has a rational point over an extension `K₁ / K`, then over a finite Galois extension
  `L / K₁` of degree dividing `(ℓ ^ (2g))!` the curve `X_L` has a rational point and
  `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ (2g)`.
* `exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`:
  there is a finite separable extension `L / K` such that `X_L` has a rational point and
  `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ (2g)`.
* `exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus`:
  in genus `g ≥ 2`, such an extension exists of degree at most `(2g - 2) · (ℓ ^ (2g))!`.

## References

* The Stacks Project, Algebraic Curves, Lemma 53.17.2, and
  [Section 55.18](https://stacks.math.columbia.edu/tag/0CDL), Theorem
  [0CDM](https://stacks.math.columbia.edu/tag/0CDM), with the degree bound
  [55.18.0.1 (0CEJ)](https://stacks.math.columbia.edu/tag/0CEJ).
* D. Mumford, *Abelian Varieties*, §4, Application 2.
* J. S. Milne, *Abelian Varieties* (2022), §8, Theorem 8.2.
-/

public section

open CategoryTheory Limits MonObj TauCeti TauCeti.AlgebraicGeometry
open Module (finrank)

namespace AlgebraicGeometry.Scheme

universe u

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]
  {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
include hℓ hℓK

/-- **Full `ℓ`-torsion of the Picard group over a Galois extension of a given extension.** Let `X`
be a smooth proper geometrically connected curve of genus `g` over `K`, let `ℓ` be a prime nonzero
in `K`, and let `K₁ / K` be an extension over which `X` has a rational point `σ₁`. Then there is a
finite Galois extension `L / K₁` of degree dividing `(ℓ ^ (2g))!` such that `X_L` has an
`L`-rational point and the `ℓ`-torsion of the Picard group of `X_L` is isomorphic to
`(ℤ/ℓℤ) ^ (2g)`. -/
theorem exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom
    (K₁ : Type u) [Field K₁] [Algebra K K₁]
    (σ₁ : Spec (.of K₁) ⟶ pullback (Spec.algebraMap K K₁) (X ↘ Spec (.of K)))
    (hσ₁ : σ₁ ≫ pullback.fst _ _ = 𝟙 _) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K₁ L) (_ : Algebra K L) (_ : IsScalarTower K K₁ L)
      (_ : Module.Finite K₁ L) (_ : IsGalois K₁ L),
      finrank K₁ L ∣ (ℓ ^ (2 * X.genus K)).factorial ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin (2 * X.genus K) → ZMod ℓ)) := by
  -- `Pic⁰_{X/K}[ℓ]` is finite étale of rank `ℓ ^ (2g)` over `K`.
  have hℓK' : ((ℓ : ℤ) : K) ≠ 0 := by exact_mod_cast hℓK
  have := X.isFinite_torsion_picardComponent_zero hℓK'
  have := X.etale_torsion_picardComponent_zero hℓK'
  have hr := (X.finrank_torsion_picardComponent_zero_eq_natAbs_pow
    (Int.natCast_ne_zero.2 hℓ.ne_zero) (IsLocalRing.closedPoint K)).trans
      (by rw [Int.natAbs_natCast])
  obtain ⟨L, _, _, _, _, _, _, hdeg, ⟨e⟩⟩ :=
    GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom
      (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) hℓ _ hr K₁
  -- The rational point of `X_{K₁}` gives a rational point of `X_L`.
  let σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)) :=
    pullback.lift (𝟙 _) (Spec.algebraMap K₁ L ≫ σ₁ ≫ pullback.snd _ _) (by
      rw [Category.id_comp, Category.assoc, Category.assoc, ← pullback.condition,
        reassoc_of% hσ₁, Spec.algebraMap_comp_algebraMap])
  have hσ : σ ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  -- With this point, the `ℓ`-torsion `L`-points of `Pic⁰_{X/K}` are the `ℓ`-torsion line bundles
  -- on `X_L`.
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdeg, ⟨σ, hσ⟩,
    ⟨(picardComponentZeroTorsionMulEquivOfSection _ _ σ hσ
      (Int.natCast_ne_zero.2 hℓ.ne_zero)).symm.trans e⟩⟩

/-- **Full `ℓ`-torsion of the Picard group after a finite separable extension.** Let `X` be a
smooth proper geometrically connected curve of genus `g` over `K`, and let `ℓ` be a prime different
from the characteristic of `K`. Then there is a finite separable extension `L / K` such that `X_L`
has an `L`-rational point and the `ℓ`-torsion of the Picard group of `X_L` is isomorphic to
`(ℤ/ℓℤ) ^ (2g)`. -/
theorem exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin (2 * X.genus K) → ZMod ℓ)) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  obtain ⟨K₁, _, _, _, _, σ₁, hσ₁⟩ :=
    X.exists_finiteDimensional_and_isSeparable_and_section (k := K)
  obtain ⟨L, _, _, _, _, _, _, -, hσ, he⟩ :=
    exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom X hℓ hℓK K₁
      (σ₁ ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, hσ₁])
  exact ⟨L, inferInstance, inferInstance, .trans K₁ L, .trans K K₁ L, hσ, he⟩

/-- **Full `ℓ`-torsion of the Picard group over an extension of bounded degree.** Let `X` be a
smooth proper geometrically connected curve of genus `g ≥ 2` over `K`, and let `ℓ` be a prime
different from the characteristic of `K`. Then there is a finite separable extension `L / K` of
degree at most `(2g - 2) · (ℓ ^ (2g))!` such that `X_L` has an `L`-rational point and the
`ℓ`-torsion of the Picard group of `X_L` is isomorphic to `(ℤ/ℓℤ) ^ (2g)`. -/
theorem exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus
    (hg : 2 ≤ X.genus K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧
      finrank K L ≤ (2 * X.genus K - 2) * (ℓ ^ (2 * X.genus K)).factorial ∧
      Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin (2 * X.genus K) → ZMod ℓ)) := by
  obtain ⟨K₁, _, _, _, hK₁, _, σ₁, hσ₁⟩ :=
    X.exists_finrank_le_and_section_of_two_le_genus (by rwa [genus_def] at hg)
  obtain ⟨L, _, _, _, _, _, _, hdeg, hσ, he⟩ :=
    exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom X hℓ hℓK K₁
      (σ₁ ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, hσ₁])
  -- The degrees multiply in the tower `K ⊆ K₁ ⊆ L`.
  refine ⟨L, inferInstance, inferInstance, .trans K₁ L, ?_, .trans K K₁ L, hσ, he⟩
  rw [← Module.finrank_mul_finrank K K₁ L]
  exact Nat.mul_le_mul (by rwa [genus_def]) (Nat.le_of_dvd (Nat.factorial_pos _) hdeg)

end AlgebraicGeometry.Scheme

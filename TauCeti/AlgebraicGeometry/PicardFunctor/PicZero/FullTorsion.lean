/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.RationalPoint
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.SeparablePoint
import TauCeti.AlgebraicGeometry.Curves.Picard.Smooth
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Finite
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Splitting
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Curve
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Full `ℓ`-torsion of the Picard group after a finite separable extension

Let `X` be a smooth proper geometrically connected curve over a field `K` whose degree-zero
Picard component `Pic⁰_{X/K}` is represented by the commutative group scheme
`picardComponent (X ↘ Spec K) 0`, and let `ℓ` be a prime such that the `ℓ`-torsion `Pic⁰_{X/K}[ℓ]`
is finite étale of rank `ℓ ^ r` over `K`. Then there is a finite separable extension `L / K` such
that `X_L` has an `L`-rational point and the `ℓ`-torsion of the Picard group of `X_L` is
`(ℤ/ℓℤ) ^ r`. When `X` has genus `g ≥ 2`, the extension can be chosen of degree at most
`(2g - 2) · (ℓ ^ r)!` over `K`.

For the Jacobian of a curve of genus `g ≥ 2` and a prime `ℓ` different from the characteristic
of `K`, the `ℓ`-torsion is finite étale of rank `ℓ ^ (2g)` (Mumford, *Abelian Varieties*, §4, and
Milne, *Abelian Varieties*, Theorem 8.2), which gives `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ (2g)` over an
extension of degree at most `(2g - 2) · (ℓ ^ (2g))!`: the extension and the bound of the proof of
the semistable reduction theorem in the Stacks Project. The main theorems take the finiteness, the
étaleness and the rank of `Pic⁰_{X/K}[ℓ]` as hypotheses on the representing group scheme. The
first two hold whenever `ℓ` is different from the characteristic of `K` and `Pic⁰_{X/K}` is
represented by a scheme locally of finite type over `K`: such a representative is proper and
smooth, so its `ℓ`-torsion is finite and étale (`isFinite_torsion_picardComponent_zero` and
`etale_torsion_picardComponent_zero`). Only the rank `ℓ ^ (2g)` remains an input.

The extension is built in two steps. First `X` acquires a rational point over a finite separable
extension `K₁ / K`, of degree at most `2g - 2` when `g ≥ 2`
(`AlgebraicGeometry.Scheme.exists_finrank_le_and_section_of_two_le_genus`). Then the finite étale
group scheme `Pic⁰_{X/K}[ℓ]` splits over a finite Galois extension `L / K₁` of degree dividing
`(ℓ ^ r)!` (`TauCeti.GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom`),
so that the `ℓ`-torsion of the group of `L`-points of `Pic⁰_{X/K}` is `(ℤ/ℓℤ) ^ r`. The rational
point of `X_{K₁}` gives one of `X_L`, and with it the `ℓ`-torsion `L`-points of `Pic⁰_{X/K}` are the
`ℓ`-torsion line bundles on `X_L`
(`TauCeti.AlgebraicGeometry.picardComponentZeroTorsionMulEquivOfSection`). Without a rational
point, an `L`-point of `Pic⁰_{X/K}` need not be the class of a line bundle on `X_L`, which is why
the rational point is part of the construction.

## Main results

In the namespace `AlgebraicGeometry.Scheme`:

* `isFinite_torsion_picardComponent_zero`, `etale_torsion_picardComponent_zero`: for `n` nonzero
  in `K`, the `n`-torsion of a locally finite type representative of `Pic⁰_{X/K}` is finite and
  étale over `K`.
* `exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`:
  if `X` has a rational point over an extension `K₁ / K`, then over a finite Galois extension
  `L / K₁` of degree dividing `(ℓ ^ r)!` the curve `X_L` has a rational point and
  `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`.
* `exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`:
  there is a finite separable extension `L / K` such that `X_L` has a rational point and
  `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`.
* `exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus`:
  in genus `g ≥ 2`, such an extension exists of degree at most `(2g - 2) · (ℓ ^ r)!`.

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

section FiniteEtale

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))] [HasPicardComponent (X ↘ Spec (.of K)) 0]
  [LocallyOfFiniteType (picardComponent (X ↘ Spec (.of K)) 0).hom] {n : ℤ}

/-- **The `n`-torsion of `Pic⁰` is finite.** Let `X` be a smooth proper geometrically connected
curve over `K` whose `Pic⁰_{X/K}` is represented by a scheme `picardComponent (X ↘ Spec K) 0`
locally of finite type over `K`. Then for `n` nonzero in `K` the `n`-torsion `Pic⁰_{X/K}[n]` is
finite over `K`. -/
theorem isFinite_torsion_picardComponent_zero (hn : (n : K) ≠ 0) :
    IsFinite (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom := by
  have := isProper_picZero_of_field K (picardComponentZeroRepresentableBy (X ↘ Spec (.of K)))
  exact GroupScheme.isFinite_torsion_hom_of_isUnit _
    ((CommRingCat.isUnit_intCast_ΓSpec_iff (.of K) n).2 (isUnit_iff_ne_zero.mpr hn))

/-- **The `n`-torsion of `Pic⁰` is étale.** Let `X` be a smooth proper geometrically connected
curve over `K` whose `Pic⁰_{X/K}` is represented by a scheme `picardComponent (X ↘ Spec K) 0`
locally of finite type over `K`. Then for `n` nonzero in `K` the `n`-torsion `Pic⁰_{X/K}[n]` is
étale over `K`. No rational point of `X` is assumed. -/
theorem etale_torsion_picardComponent_zero (hn : (n : K) ≠ 0) :
    Etale (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom := by
  have := smooth_picardComponent_zero_of_geometricallyConnected (X ↘ Spec (.of K))
  exact GroupScheme.etale_torsion_hom_of_intCast_ne_zero _ hn

end FiniteEtale

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))] [HasPicardComponent (X ↘ Spec (.of K)) 0]
  {ℓ : ℕ} (hℓ : ℓ.Prime)
  [IsFinite (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) ℓ).X.hom]
  [Etale (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) ℓ).X.hom]
  {r : ℕ} (s : Spec (.of K))
  (hr : (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) ℓ).X.hom.finrank
    s = ℓ ^ r)
include hℓ hr

/-- **Full `ℓ`-torsion of the Picard group over a Galois extension of a given extension.** Let `X`
be a smooth proper geometrically connected curve over `K` whose `Pic⁰_{X/K}` is represented by
`picardComponent (X ↘ Spec K) 0`, with `ℓ`-torsion finite étale of rank `ℓ ^ r` for a prime `ℓ`,
and let `K₁ / K` be an extension over which `X` has a rational point `σ₁`. Then there is a finite
Galois extension `L / K₁` of degree dividing `(ℓ ^ r)!` such that `X_L` has an `L`-rational point
and the `ℓ`-torsion of the Picard group of `X_L` is isomorphic to `(ℤ/ℓℤ) ^ r`. -/
theorem exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom
    (K₁ : Type u) [Field K₁] [Algebra K K₁]
    (σ₁ : Spec (.of K₁) ⟶ pullback (Spec.algebraMap K K₁) (X ↘ Spec (.of K)))
    (hσ₁ : σ₁ ≫ pullback.fst _ _ = 𝟙 _) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K₁ L) (_ : Algebra K L) (_ : IsScalarTower K K₁ L)
      (_ : Module.Finite K₁ L) (_ : IsGalois K₁ L),
      finrank K₁ L ∣ (ℓ ^ r).factorial ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  obtain ⟨L, _, _, _, _, _, _, hdeg, ⟨e⟩⟩ :=
    GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom
      (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) hℓ s hr K₁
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
smooth proper geometrically connected curve over `K` whose `Pic⁰_{X/K}` is represented by
`picardComponent (X ↘ Spec K) 0`, with `ℓ`-torsion finite étale of rank `ℓ ^ r` for a prime `ℓ`.
Then there is a finite separable extension `L / K` such that `X_L` has an `L`-rational point and
the `ℓ`-torsion of the Picard group of `X_L` is isomorphic to `(ℤ/ℓℤ) ^ r`. -/
theorem exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  obtain ⟨K₁, _, _, _, _, σ₁, hσ₁⟩ :=
    X.exists_finiteDimensional_and_isSeparable_and_section (k := K)
  obtain ⟨L, _, _, _, _, _, _, -, hσ, he⟩ :=
    exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom X hℓ s hr K₁
      (σ₁ ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, hσ₁])
  exact ⟨L, inferInstance, inferInstance, .trans K₁ L, .trans K K₁ L, hσ, he⟩

/-- **Full `ℓ`-torsion of the Picard group over an extension of bounded degree.** Let `X` be a
smooth proper geometrically connected curve over `K` of genus `g = dim_K H¹(X, 𝒪_X) ≥ 2` whose
`Pic⁰_{X/K}` is represented by `picardComponent (X ↘ Spec K) 0`, with `ℓ`-torsion finite étale of
rank `ℓ ^ r` for a prime `ℓ`. Then there is a finite separable extension `L / K` of degree at most
`(2g - 2) · (ℓ ^ r)!` such that `X_L` has an `L`-rational point and the `ℓ`-torsion of the Picard
group of `X_L` is isomorphic to `(ℤ/ℓℤ) ^ r`. -/
theorem exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus
    (hg : 2 ≤ finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧
      finrank K L ≤ (2 * finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) -
        2) * (ℓ ^ r).factorial ∧
      Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  obtain ⟨K₁, _, _, _, hK₁, _, σ₁, hσ₁⟩ := X.exists_finrank_le_and_section_of_two_le_genus hg
  obtain ⟨L, _, _, _, _, _, _, hdeg, hσ, he⟩ :=
    exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom X hℓ s hr K₁
      (σ₁ ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, hσ₁])
  -- The degrees multiply in the tower `K ⊆ K₁ ⊆ L`.
  refine ⟨L, inferInstance, inferInstance, .trans K₁ L, ?_, .trans K K₁ L, hσ, he⟩
  rw [← Module.finrank_mul_finrank K K₁ L]
  exact Nat.mul_le_mul hK₁ (Nat.le_of_dvd (Nat.factorial_pos _) hdeg)

end AlgebraicGeometry.Scheme

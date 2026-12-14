/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.SeparablePoint
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Splitting
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.RationalPoint
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Full `ℓ`-torsion of the Picard group after a finite separable extension

Let `X` be a smooth proper geometrically connected curve over a field `k` whose degree-zero Picard
component `Pic⁰_{X/k}` is represented by a group scheme `J = picardComponent (X ↘ Spec k) 0`, and
let `ℓ` be a prime such that the `ℓ`-torsion `J[ℓ]` is finite étale of rank `ℓ ^ r` over `k`. Then
there is a finite separable extension `L / k` such that `X_L = Spec L ×_k X` has an `L`-rational
point and `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`. When `X` has genus `g ≥ 2`, the degree of `L / k` is at most
`(2g - 2) · (ℓ ^ r)!`. For the Jacobian of `X` and `ℓ` invertible in `k`, the rank is `ℓ ^ (2g)`,
and this is the splitting extension of the semistable reduction theorem with its degree bound
`(2g - 2) · (ℓ ^ (2g))!` (Stacks, Tag 0CDN).

The extension is built in two steps. First `X` acquires a rational point over a finite separable
extension `K₁ / k`, of degree at most `2g - 2` when `g ≥ 2`
(`AlgebraicGeometry.Scheme.exists_finrank_le_and_section_of_two_le_genus`). Then the finite étale
group scheme `J[ℓ]` splits over a finite Galois extension `L / K₁` of degree dividing `(ℓ ^ r)!`
(`TauCeti.GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom`): the
`ℓ`-torsion of the group of `L`-points of `J` is `(ℤ/ℓℤ) ^ r`. Since `X_L` has a rational point,
these torsion points are the `ℓ`-torsion line bundles on `X_L`
(`TauCeti.AlgebraicGeometry.picardComponentZeroTorsionMulEquivOfSection`). The rational point is
needed for this last comparison, not only for the degree bound.

## Main results

All in the namespace `AlgebraicGeometry.Scheme`:

* `exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`: given an extension
  `K₁ / k` over which `X` has a rational point, there is a finite Galois extension `L / K₁` of
  degree dividing `(ℓ ^ r)!` with `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`;
* `exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`: there is a finite
  separable extension `L / k` over which `X` has a rational point and `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`;
* `exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`: in genus `g ≥ 2`, such
  an extension of degree at most `(2g - 2) · (ℓ ^ r)!`.

## References

* The Stacks Project, [Tag 0CDN](https://stacks.math.columbia.edu/tag/0CDN), Theorem 55.18.1 and
  its degree bound 55.18.0.1.
* D. Mumford, *Abelian Varieties*, §4, for the `ℓ`-torsion of an abelian variety.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Module (finrank)

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] [HasPicardComponent (X ↘ Spec (.of k)) 0]
  {ℓ : ℕ} (hℓ : ℓ.Prime)
  [IsFinite (GroupScheme.torsion (.mk (picardComponent (X ↘ Spec (.of k)) 0)) ℓ).X.hom]
  [Etale (GroupScheme.torsion (.mk (picardComponent (X ↘ Spec (.of k)) 0)) ℓ).X.hom]
  {r : ℕ} (s : Spec (.of k))
  (hr : (GroupScheme.torsion (.mk (picardComponent (X ↘ Spec (.of k)) 0)) ℓ).X.hom.finrank s =
    ℓ ^ r)

include hℓ hr in
/-- **Full `ℓ`-torsion of the Picard group over a Galois extension of a pointed extension.** Let
`X` be a smooth proper geometrically connected curve over `k` whose `Pic⁰_{X/k}` is represented by
`J = picardComponent (X ↘ Spec k) 0`, and `ℓ` a prime such that `J[ℓ]` is finite étale of rank
`ℓ ^ r` over `k`. If `X` has a rational point over an extension `K₁ / k`, then there is a finite
Galois extension `L / K₁` of degree dividing `(ℓ ^ r)!` such that `X_L` has an `L`-rational point
and `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`. -/
theorem exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom
    (K₁ : Type u) [Field K₁] [Algebra k K₁]
    (t : Spec (.of K₁) ⟶ pullback (Spec.algebraMap k K₁) (X ↘ Spec (.of k)))
    (ht : t ≫ pullback.fst _ _ = 𝟙 _) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K₁ L) (_ : Algebra k L) (_ : IsScalarTower k K₁ L)
      (_ : Module.Finite K₁ L) (_ : IsGalois K₁ L),
      finrank K₁ L ∣ (ℓ ^ r).factorial ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) (X ↘ Spec (.of k)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap k L) (X ↘ Spec (.of k))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  -- Split the finite étale `ℓ`-torsion of `Pic⁰_{X/k}` over a Galois extension `L / K₁`.
  obtain ⟨L, _, _, _, _, _, _, hdeg, ⟨e⟩⟩ :=
    GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom
      (.mk (picardComponent (X ↘ Spec (.of k)) 0)) hℓ s hr K₁
  -- The rational point of `X` over `K₁` gives one over `L`.
  let σ : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) (X ↘ Spec (.of k)) :=
    pullback.lift (𝟙 _) (Spec.algebraMap K₁ L ≫ t ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% ht,
        Category.id_comp, Spec.algebraMap_comp_algebraMap k K₁ L])
  have hσ : σ ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  -- With a rational point on `X_L`, the `ℓ`-torsion `L`-points of `Pic⁰_{X/k}` are the
  -- `ℓ`-torsion line bundles on `X_L`.
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdeg, ⟨σ, hσ⟩, ⟨(picardComponentZeroTorsionMulEquivOfSection _ _ σ hσ
      (Int.natCast_ne_zero.mpr hℓ.ne_zero)).symm.trans e⟩⟩

include hℓ hr in
/-- **Full `ℓ`-torsion of the Picard group after a finite separable extension.** Let `X` be a
smooth proper geometrically connected curve over `k` whose `Pic⁰_{X/k}` is represented by
`J = picardComponent (X ↘ Spec k) 0`, and `ℓ` a prime such that `J[ℓ]` is finite étale of rank
`ℓ ^ r` over `k`. There is a finite separable extension `L / k` such that `X_L` has an
`L`-rational point and `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`. -/
theorem exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), FiniteDimensional k L ∧
      Algebra.IsSeparable k L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) (X ↘ Spec (.of k)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap k L) (X ↘ Spec (.of k))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  obtain ⟨K₁, _, _, _, _, t, ht⟩ := X.exists_finiteDimensional_and_isSeparable_and_section (k := k)
  obtain ⟨L, _, _, _, _, _, _, -, hσ, he⟩ :=
    X.exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom hℓ s hr K₁
      (t ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, ht])
  exact ⟨L, inferInstance, inferInstance, .trans k K₁ L, .trans k K₁ L, hσ, he⟩

include hℓ hr in
/-- **Full `ℓ`-torsion of the Picard group over an extension of degree at most
`(2g - 2) · (ℓ ^ r)!`.** Let `X` be a smooth proper geometrically connected curve of genus
`g = dim_k H¹(X, 𝒪_X) ≥ 2` over `k` whose `Pic⁰_{X/k}` is represented by
`J = picardComponent (X ↘ Spec k) 0`, and `ℓ` a prime such that `J[ℓ]` is finite étale of rank
`ℓ ^ r` over `k`. There is a finite separable extension `L / k` of degree at most
`(2g - 2) · (ℓ ^ r)!` such that `X_L` has an `L`-rational point and `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ r`. -/
theorem exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom
    (hg : 2 ≤ finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), FiniteDimensional k L ∧
      Algebra.IsSeparable k L ∧
      finrank k L ≤
        (2 * finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) - 2) *
          (ℓ ^ r).factorial ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) (X ↘ Spec (.of k)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap k L) (X ↘ Spec (.of k))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  obtain ⟨K₁, _, _, _, hK₁, _, t, ht⟩ := X.exists_finrank_le_and_section_of_two_le_genus hg
  obtain ⟨L, _, _, _, _, _, _, hL, hσ, he⟩ :=
    X.exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom hℓ s hr K₁
      (t ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, ht])
  refine ⟨L, inferInstance, inferInstance, .trans k K₁ L, .trans k K₁ L, ?_, hσ, he⟩
  -- The degrees multiply in the tower `k ⊆ K₁ ⊆ L`.
  rw [← Module.finrank_mul_finrank k K₁ L]
  exact Nat.mul_le_mul hK₁ (Nat.le_of_dvd (Nat.factorial_pos _) hL)

end AlgebraicGeometry.Scheme

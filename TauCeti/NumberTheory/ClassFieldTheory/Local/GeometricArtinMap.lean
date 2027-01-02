/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap

/-!
# The geometric normalization of the absolute local Artin map

The absolute local Artin map `artinMap K : Kˣ →* G_K^ab` of a nonarchimedean local field `K` is
normalized by arithmetic Frobenius: a uniformizer maps to the class of an arithmetic Frobenius
lift (`isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer`). Part of the literature, following
Deligne, uses the opposite normalization, in which a uniformizer maps to a *geometric* Frobenius,
the inverse of an arithmetic one. This file defines that map,

```text
geometricArtinMap K : Kˣ →* G_K^ab,    geometricArtinMap K x = (artinMap K x)⁻¹,
```

as the arithmetic map followed by inversion in the commutative group `G_K^ab`, so that both
normalizations are the same reciprocity map and no second one is constructed. Its properties are
those of `artinMap K` read through inversion.

* It is continuous (`continuous_geometricArtinMap`), has the same image as `artinMap K`
  (`range_geometricArtinMap`), hence dense image (`denseRange_geometricArtinMap`), and the same
  kernel (`ker_geometricArtinMap`). So a continuous character of `G_K^ab` with Hausdorff values is
  determined by its values on geometric Artin symbols
  (`continuousMonoidHom_ext_geometricArtinMap`).
* Its unramified coordinate is the inverse, in the multiplicatively written `ℤ̂`, of the
  normalized valuation (`unramifiedCoordinate_geometricArtinMap`). So every lift of the geometric
  Artin symbol of a uniformizer is the inverse of an arithmetic Frobenius lift
  (`isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer`), and none is an
  arithmetic Frobenius lift (`not_isArithFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer`), so
  the two normalizations differ (`geometricArtinMap_ne_artinMap`). Every lift of the
  geometric Artin symbol of a unit lies in inertia
  (`mem_inertiaSubgroup_of_mk_eq_geometricArtinMap`). Conversely, if `σ⁻¹` acts on the maximal
  unramified extension as the `n`-th power of Frobenius, the class of `σ` is the geometric Artin
  symbol of an element of normalized additive valuation `n`
  (`exists_normalizedValuation_eq_and_geometricArtinMap_eq`).
* Its finite restrictions are the inverses of the finite local Artin maps
  (`geometricArtinMap_restrict`), so a geometric Artin symbol that fixes a finite Galois extension
  comes from a norm (`mem_normGroup_of_mk_eq_geometricArtinMap_of_fixes`). It is functorial for
  the norm of a finite extension (`geometricArtinMap_norm`), and it is natural in the local field
  (`geometricArtinMap_congr`).

## Main definitions

* `TauCeti.ClassFieldTheory.geometricArtinMap K`: the absolute local Artin map normalized by
  geometric Frobenius.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1, for the two normalizations of the
  reciprocity map.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The **geometric local Artin map** `Kˣ →* G_K^ab` of a nonarchimedean local field `K`: the
absolute local Artin map `artinMap K` followed by inversion in `G_K^ab`. It sends a uniformizer to
the class of a geometric Frobenius, the inverse of an arithmetic Frobenius lift
(`isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer`). -/
def geometricArtinMap : Kˣ →* Field.absoluteGaloisGroupAbelianization K :=
  (artinMap K)⁻¹

@[simp]
theorem geometricArtinMap_apply (x : Kˣ) : geometricArtinMap K x = (artinMap K x)⁻¹ := by
  rw [geometricArtinMap, inv_apply]

/-- The geometric local Artin map is continuous. -/
theorem continuous_geometricArtinMap : Continuous (geometricArtinMap K) :=
  (continuous_artinMap K).inv

/-- **The geometric and arithmetic local Artin maps have the same image.** -/
theorem range_geometricArtinMap : (geometricArtinMap K).range = (artinMap K).range :=
  MonoidHom.range_inv _

/-- The geometric local Artin map has dense image. -/
theorem denseRange_geometricArtinMap : DenseRange (geometricArtinMap K) := by
  rw [DenseRange, ← MonoidHom.coe_range, range_geometricArtinMap, MonoidHom.coe_range]
  exact denseRange_artinMap K

variable {K} in
/-- **A continuous character of `G_K^ab` is determined on geometric Artin symbols.** Two continuous
homomorphisms from `G_K^ab` to a Hausdorff topological monoid that agree on the image of the
geometric local Artin map are equal, since that image is dense. -/
theorem continuousMonoidHom_ext_geometricArtinMap {A : Type*} [Monoid A] [TopologicalSpace A]
    [T2Space A] {ψ₁ ψ₂ : Field.absoluteGaloisGroupAbelianization K →ₜ* A}
    (h : ∀ x : Kˣ, ψ₁ (geometricArtinMap K x) = ψ₂ (geometricArtinMap K x)) : ψ₁ = ψ₂ :=
  ContinuousMonoidHom.ext <| congrFun <|
    (denseRange_geometricArtinMap K).equalizer ψ₁.continuous ψ₂.continuous (funext h)

/-- **The geometric and arithmetic local Artin maps have the same kernel**, the intersection of the
norm subgroups (`ker_artinMap_eq_iInf`). -/
theorem ker_geometricArtinMap : (geometricArtinMap K).ker = (artinMap K).ker :=
  MonoidHom.ker_inv _

/-! ### The geometric Frobenius normalization -/

/-- **The unramified coordinate of the geometric local Artin map is inverse normalized
valuation**: the coordinate of the geometric Artin symbol of `x` is the inverse of the image of
`v_K(x)` in the multiplicatively written profinite integers. -/
theorem unramifiedCoordinate_geometricArtinMap (x : Kˣ) :
    unramifiedCoordinate K (geometricArtinMap K x) = (zHat.ofInt (normalizedValuation K x))⁻¹ := by
  simp

/-- Every lift of the geometric Artin symbol of a valuation-zero unit lies in inertia. -/
theorem mem_inertiaSubgroup_of_mk_eq_geometricArtinMap (u : Kˣ)
    (hu : ValuativeRel.valuation K (u : K) = 1) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = geometricArtinMap K u) :
    σ ∈ inertiaSubgroup K :=
  inv_mem_iff.1 <| mem_inertiaSubgroup_of_mk_eq_artinMap K u hu σ⁻¹ <| by
    rw [QuotientGroup.mk_inv, hσ, geometricArtinMap_apply, inv_inv]

/-- **Geometric Frobenius normalization.** Every lift of the geometric Artin symbol of a
uniformizer is a geometric Frobenius: its inverse is an arithmetic Frobenius lift. -/
theorem isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer {π : Kˣ}
    (hπ : IsUniformizer K π) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = geometricArtinMap K π) :
    IsArithFrobeniusLift K σ⁻¹ :=
  isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hπ σ⁻¹ <| by
    rw [QuotientGroup.mk_inv, hσ, geometricArtinMap_apply, inv_inv]

/-- **Geometric Artin symbols of uniformizers are not arithmetic Frobenius lifts.** No lift of the
geometric Artin symbol of a uniformizer is an arithmetic Frobenius lift: its unramified coordinate
is `zHat.gen⁻¹`, whereas that of an arithmetic Frobenius lift is `zHat.gen`. -/
theorem not_isArithFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer {π : Kˣ}
    (hπ : IsUniformizer K π) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = geometricArtinMap K π) :
    ¬ IsArithFrobeniusLift K σ := by
  rw [← unramifiedCoordinate_mk_eq_gen_iff, hσ, unramifiedCoordinate_geometricArtinMap,
    (isUniformizer_def π).1 hπ, zHat.ofInt_ofAdd_one]
  exact zHat.inv_gen_ne_gen

/-- **The geometric and arithmetic local Artin maps differ.** They disagree at every uniformizer,
whose arithmetic Artin symbol is the class of an arithmetic Frobenius lift
(`isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer`) and whose geometric Artin symbol is not
(`not_isArithFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer`). -/
theorem geometricArtinMap_ne_artinMap : geometricArtinMap K ≠ artinMap K := fun h ↦ by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K π)
  exact not_isArithFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer K hπ σ (by rw [hσ, h])
    (isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hπ σ hσ)

/-- **Geometric Frobenius powers are geometric Artin symbols.** If `σ⁻¹ ∈ G_K` acts on the maximal
unramified extension of `K` as the `n`-th power of its arithmetic Frobenius, the class of `σ` is
the geometric Artin symbol of some `x ∈ Kˣ` of normalized additive valuation `n`. -/
theorem exists_normalizedValuation_eq_and_geometricArtinMap_eq {σ : Field.absoluteGaloisGroup K}
    {n : ℤ} (hσ : restrictMaximalUnramifiedHom K σ⁻¹ =
      maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ n) :
    ∃ x : Kˣ, normalizedValuation K x = Multiplicative.ofAdd n ∧
      geometricArtinMap K x = (σ : Field.absoluteGaloisGroupAbelianization K) := by
  have hc := (unramifiedCoordinate_mk_eq_gen_zpow_iff σ⁻¹ n).mpr hσ
  obtain ⟨x, hx⟩ : ((σ⁻¹ : Field.absoluteGaloisGroup K) :
      Field.absoluteGaloisGroupAbelianization K) ∈ (artinMap K).range := by
    rw [range_artinMap, mem_integralUnramifiedSubgroup_iff, hc, ← zHat.ofInt_ofAdd]
    exact ⟨_, rfl⟩
  refine ⟨x, zHat.ofInt_injective ?_, ?_⟩
  · rw [← unramifiedCoordinate_artinMap, hx, hc, zHat.ofInt_ofAdd]
  · rw [geometricArtinMap_apply, hx, QuotientGroup.mk_inv, inv_inv]

/-! ### Finite restrictions, norm functoriality and naturality -/

/-- **The finite restrictions of the geometric local Artin map are the inverses of the finite local
Artin maps.** If `σ ∈ Gal(AlgebraicClosure K/K)` represents the geometric Artin symbol of `x ∈ Kˣ`,
then for every finite Galois extension `L/K` embedded in the separable closure by `ι`, the Artin
symbol of `x` in `Gal(L/K)^ab` is the inverse of the class of the restriction of `σ` to `L`. -/
theorem geometricArtinMap_restrict (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = geometricArtinMap K x) :
    localArtinMap K L ι (Additive.ofMul x) =
      -Additive.ofMul
        (Group.Abelianization.of (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ))) := by
  rw [artinMap_restrict K L ι x σ⁻¹ (by rw [QuotientGroup.mk_inv, hσ, geometricArtinMap_apply,
    inv_inv]), map_inv, map_inv, map_inv, ofMul_inv]

/-- **A geometric Artin symbol that fixes a finite Galois extension comes from a norm.** If
`σ ∈ Gal(AlgebraicClosure K/K)` represents the geometric Artin symbol of `x ∈ Kˣ` and fixes
pointwise a finite Galois extension `M` of `K` inside the algebraic closure, then `x` is a norm
from `M`. This is the geometric form of `mem_normGroup_of_mk_eq_artinMap_of_fixes`. -/
theorem mem_normGroup_of_mk_eq_geometricArtinMap_of_fixes {x : Kˣ}
    (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = geometricArtinMap K x)
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [IsGalois K M]
    (hσM : ∀ z : M, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ (z : AlgebraicClosure K) = z) :
    x ∈ normGroup K M :=
  mem_normGroup_of_mk_eq_artinMap_of_fixes K σ⁻¹
    (by rw [QuotientGroup.mk_inv, hσ, geometricArtinMap_apply, inv_inv]) M fun z ↦ by
      -- An automorphism fixing a point has inverse fixing it too, as `τ⁻¹ = τ.symm`.
      have key (τ : Gal(AlgebraicClosure K/K)) {y : AlgebraicClosure K} (h : τ y = y) :
          τ⁻¹ y = y := by
        rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, h]
      exact key σ (hσM z)

section Norm

variable {K} (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (iota : L →ₐ[K] SeparableClosure K) [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- **Norm functoriality of the geometric local Artin map.** Let `L/K` be a finite extension of
nonarchimedean local fields, embedded in `Kˢ` by `iota`. If `τ ∈ Gal(AlgebraicClosure L/L)`
represents the geometric Artin symbol of `x ∈ Lˣ`, then its image under
`absoluteGaloisGroupExtend K L iota : G_L → G_K` represents the geometric Artin symbol of
`N_{L/K} x`. -/
theorem geometricArtinMap_norm (x : Lˣ) (τ : Field.absoluteGaloisGroup L)
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization L) = geometricArtinMap L x) :
    (absoluteGaloisGroupExtend K L iota τ : Field.absoluteGaloisGroupAbelianization K) =
      geometricArtinMap K (Algebra.normUnits K x) := by
  rw [geometricArtinMap_apply, ← artinMap_norm L iota x τ⁻¹ (by
    rw [QuotientGroup.mk_inv, hτ, geometricArtinMap_apply, inv_inv]), map_inv,
    QuotientGroup.mk_inv, inv_inv]

end Norm

section Congr

variable {K} {K' : Type} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']

/-- **The geometric local Artin map is natural in the local field.** Let `e : K ≃+* K'` be a
ring isomorphism of nonarchimedean local fields and `e'` an extension of `e` to the algebraic
closures. If `σ ∈ G_K` represents the geometric Artin symbol of `x ∈ Kˣ`, then its conjugate
`σ' = e' ∘ σ ∘ e'⁻¹ ∈ G_{K'}` represents the geometric Artin symbol of `e x`. -/
theorem geometricArtinMap_congr (e : K ≃+* K')
    (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c))
    (x : Kˣ) (σ : Field.absoluteGaloisGroup K) (σ' : Field.absoluteGaloisGroup K')
    (hσσ' : ∀ y : AlgebraicClosure K, e' (σ.toRingEquiv y) = σ'.toRingEquiv (e' y))
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = geometricArtinMap K x) :
    (σ' : Field.absoluteGaloisGroupAbelianization K') =
      geometricArtinMap K' (Units.map e.toMonoidHom x) := by
  -- The inverses `σ⁻¹` and `σ'⁻¹` correspond under `e'` and represent the arithmetic symbols.
  have hinv : ∀ y : AlgebraicClosure K, e' (σ⁻¹.toRingEquiv y) = σ'⁻¹.toRingEquiv (e' y) :=
    fun y ↦ by
      apply σ'.toRingEquiv.injective
      -- In `Gal(AlgebraicClosure K/K)`, the inverse `σ⁻¹` is `σ.symm` by definition.
      have h₁ : σ.toRingEquiv (σ⁻¹.toRingEquiv y) = y := σ.apply_symm_apply y
      have h₂ : σ'.toRingEquiv (σ'⁻¹.toRingEquiv (e' y)) = e' y := σ'.apply_symm_apply (e' y)
      rw [← hσσ', h₁, h₂]
  rw [geometricArtinMap_apply, ← artinMap_congr e e' he' x σ⁻¹ σ'⁻¹ hinv (by
    rw [QuotientGroup.mk_inv, hσ, geometricArtinMap_apply, inv_inv]), QuotientGroup.mk_inv,
    inv_inv]

end Congr

end TauCeti.ClassFieldTheory

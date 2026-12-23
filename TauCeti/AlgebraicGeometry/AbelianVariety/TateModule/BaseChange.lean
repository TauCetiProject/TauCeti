/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Galois
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Torsion
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.FiniteEtale.GeometricLift
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Tate modules under extension of the base field

Let `A` be an abelian variety over a field `K`, let `L` be a field extension of `K`, and let
`σ : Kˢᵉᵖ →ₐ[K] Lˢᵉᵖ` be an embedding of separable closures over `K`. A point of `A` with values
in `Kˢᵉᵖ` gives, by precomposition with `Spec σ`, a point of `A` with values in `Lˢᵉᵖ`, that is a
point of the base change `A_L` with values in `Lˢᵉᵖ`. This file studies the resulting map
`A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` and the map it induces on Tate modules.

* `AbelianVariety.geometricPointsBaseChange`: the additive map `A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` on
  geometric points. It is injective (`geometricPointsBaseChange_injective`), because `Spec σ` is
  an epimorphism of schemes.
* `AbelianVariety.bijective_levelMap_geometricPointsBaseChange`: for an integer `ℓ` invertible
  in `K`, the map is a bijection on `ℓ ^ n`-torsion. The scheme-theoretic torsion
  `A[ℓ ^ n]` is finite étale over `K`, and the points of a finite étale `K`-scheme are the same
  over every separably closed extension (`TauCeti.FiniteEtaleScheme.bijective_homMk_comp`).
  `AbelianVariety.tateModuleLevelBaseChangeEquiv` bundles the bijection.
* `AbelianVariety.tateModuleBaseChange`: the `ℤ_ℓ`-linear map `T_ℓ A → T_ℓ A_L`. It is injective
  (`tateModuleBaseChange_injective`) and, for `ℓ` invertible in `K`, a `ℤ_ℓ`-linear equivalence
  `AbelianVariety.tateModuleBaseChangeEquiv`.
* `AbelianVariety.tateMap_baseChange_tateModuleBaseChange`: the map is natural in homomorphisms
  of abelian varieties, with respect to `AbelianVariety.Hom.baseChange`.
* `AbelianVariety.tateModuleBaseChange_tateModuleGaloisRepresentation`: the map is
  Galois-equivariant along the restriction map `TauCeti.absoluteGaloisGroupMap σ` from
  `Gal(Lˢᵉᵖ / L)` to `Gal(Kˢᵉᵖ / K)`.

This is the comparison `T_ℓ A ≅ T_ℓ A_L` for a field extension `L / K` and a prime `ℓ` different
from the characteristic: the Tate module only depends on the abelian variety over a separable
closure.

## References

* J. S. Milne, *Abelian Varieties* (2022), Remark 8.4: over a field `k` that is not separably
  closed, the Tate module is defined as `T_ℓ A = T_ℓ A_{kˢᵉᵖ}`, with its continuous Galois action.
* The Stacks Project, Tag 03QR (schemes étale over a point).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Over

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-! ### The morphism of geometric points of `Spec K` -/

/-- A `K`-embedding `σ : Kˢᵉᵖ → Lˢᵉᵖ` of separable closures makes the square of spectra over
`Spec K` commute: `Spec Lˢᵉᵖ → Spec Kˢᵉᵖ → Spec K` equals `Spec Lˢᵉᵖ → Spec L → Spec K`. -/
theorem spec_map_sepClosure_comp (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Spec.map (CommRingCat.ofHom (σ : SeparableClosure K →+* SeparableClosure L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K))) =
      Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  simp [← IsScalarTower.algebraMap_apply]

/-- The morphism `Spec σ` from the geometric point `Spec Lˢᵉᵖ → Spec L → Spec K` to the geometric
point `Spec Kˢᵉᵖ → Spec K`, as a morphism of schemes over `Spec K`. -/
noncomputable def sepClosureOverHom (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L))))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) :=
  Over.homMk
    (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))))
    (Spec.map (CommRingCat.ofHom (σ : SeparableClosure K →+* SeparableClosure L)))
    (spec_map_sepClosure_comp σ)

/-- The underlying scheme morphism of `sepClosureOverHom σ` is `Spec σ`. -/
@[simp]
theorem sepClosureOverHom_left (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (sepClosureOverHom σ).left =
      Spec.map (CommRingCat.ofHom (σ : SeparableClosure K →+* SeparableClosure L)) :=
  (rfl)

/-! ### Geometric points -/

/-- The map `A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` on geometric points induced by a `K`-embedding
`σ : Kˢᵉᵖ → Lˢᵉᵖ`. A point `x : Spec Kˢᵉᵖ → A` goes to the `Lˢᵉᵖ`-point of the base change
`A_L` corresponding to `Spec σ ≫ x` under `AbelianVariety.baseChangePointMulEquiv`. -/
noncomputable def geometricPointsBaseChange (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    A.geometricPoints →+ (A.baseChange L).geometricPoints where
  toFun x := .ofMul ((A.baseChangePointMulEquiv L _).symm (sepClosureOverHom σ ≫ x.toMul))
  map_zero' := by
    rw [toMul_zero, MonObj.comp_one, map_one, ofMul_one]
  map_add' x y := by
    rw [toMul_add, MonObj.comp_mul, map_mul, ofMul_mul]

/-- Under the point comparison of the base change, the image of a geometric point `x` is
`Spec σ ≫ x`. -/
@[simp]
theorem baseChangePointMulEquiv_geometricPointsBaseChange (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : A.geometricPoints) :
    A.baseChangePointMulEquiv L _ (A.geometricPointsBaseChange σ x).toMul =
      sepClosureOverHom σ ≫ x.toMul :=
  MulEquiv.apply_symm_apply _ _

/-- The map on geometric points induced by an embedding of separable closures is injective:
`Spec σ` is an epimorphism of schemes. -/
theorem geometricPointsBaseChange_injective (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (A.geometricPointsBaseChange σ) := by
  intro x y hxy
  have h := congrArg (fun z ↦ (A.baseChangePointMulEquiv L _ z.toMul).left) hxy
  simp only [baseChangePointMulEquiv_geometricPointsBaseChange, Over.comp_left,
    sepClosureOverHom_left, cancel_epi] at h
  exact Additive.toMul.injective (Over.OverMorphism.ext h)

/-- **Torsion points do not change under extension of the separably closed field.** For an
integer `ℓ` invertible in `K`, the map `A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` induced by a `K`-embedding
of separable closures is a bijection on `ℓ ^ n`-torsion. -/
theorem bijective_levelMap_geometricPointsBaseChange (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Function.Bijective
      (TateModule.levelMap (p := ℓ) (A.geometricPointsBaseChange σ) n) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (A.geometricPointsBaseChange_injective σ
    (by simpa only [TateModule.levelMap_apply] using congrArg Subtype.val hxy)), fun y ↦ ?_⟩
  let G := CommGrp.mk A.toOver
  have hn : (((ℓ : ℤ) ^ n : ℤ) : K) ≠ 0 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using pow_ne_zero n hℓ
  -- The scheme-theoretic `ℓ ^ n`-torsion is finite étale over `K`.
  let X : FiniteEtaleScheme (Spec (.of K)) :=
    ⟨(GroupScheme.torsion G ((ℓ : ℤ) ^ n)).X, (finiteEtaleSchemeProperty_iff _).mpr
      ⟨A.isFinite_torsion_hom_of_intCast_ne_zero hn,
        GroupScheme.etale_torsion_hom_of_intCast_ne_zero G hn⟩⟩
  -- The point of `A` attached to `y` is `ℓ ^ n`-torsion, so it is a point of `A[ℓ ^ n]`.
  let p := A.baseChangePointMulEquiv L _ (y : (A.baseChange L).geometricPoints).toMul
  have hp : p ^ ((ℓ : ℤ) ^ n) = 1 := by
    have hy : ℓ ^ n • (y : (A.baseChange L).geometricPoints) = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp y.property
    rw [← map_zpow, ← Int.natCast_pow, zpow_natCast, ← toMul_nsmul, hy, toMul_zero, map_one]
  -- It comes from a point of `A[ℓ ^ n]` with values in `Kˢᵉᵖ`.
  obtain ⟨q, hq⟩ := (FiniteEtaleScheme.bijective_homMk_comp _ _
    (spec_map_sepClosure_comp σ) X).2 (GroupScheme.torsionLift p hp)
  have hq' : sepClosureOverHom σ ≫ q = GroupScheme.torsionLift p hp := hq
  refine ⟨A.tateModuleLevelEquiv ℓ n (.ofMul q), Subtype.ext ?_⟩
  apply Additive.toMul.injective
  apply (A.baseChangePointMulEquiv L _).injective
  rw [TateModule.levelMap_apply, baseChangePointMulEquiv_geometricPointsBaseChange,
    coe_tateModuleLevelEquiv_apply, toMul_ofMul, ← Category.assoc, hq',
    GroupScheme.torsionLift_ι]

/-- For an integer `ℓ` invertible in `K`, the `ℓ ^ n`-torsion points of `A` over `Kˢᵉᵖ`
and of the base change `A_L` over `Lˢᵉᵖ` are identified by a `K`-embedding of separable
closures. -/
noncomputable def tateModuleLevelBaseChangeEquiv (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    TateModuleLevel ℓ A.geometricPoints n ≃+ TateModuleLevel ℓ (A.baseChange L).geometricPoints n :=
  AddEquiv.ofBijective _ (A.bijective_levelMap_geometricPointsBaseChange σ hℓ n)

/-- The torsion-point identification `tateModuleLevelBaseChangeEquiv` is the map on geometric
points. -/
@[simp]
theorem coe_tateModuleLevelBaseChangeEquiv_apply (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (n : ℕ)
    (x : TateModuleLevel ℓ A.geometricPoints n) :
    (A.tateModuleLevelBaseChangeEquiv σ hℓ n x : (A.baseChange L).geometricPoints) =
      A.geometricPointsBaseChange σ x := by
  rw [tateModuleLevelBaseChangeEquiv, AddEquiv.ofBijective_apply, TateModule.levelMap_apply]

/-- The map on geometric points is natural in homomorphisms of abelian varieties: the image of
`x ≫ f` is the image of `x` followed by the base change of `f`. -/
theorem geometricPointsBaseChange_ofMul_comp {A B : AbelianVariety K} (f : A ⟶ B)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : A.geometricPoints) :
    (B.geometricPointsBaseChange σ (.ofMul (x.toMul ≫ Hom.toOverHom f))).toMul =
      (A.geometricPointsBaseChange σ x).toMul ≫ Hom.toOverHom (Hom.baseChange f L) := by
  apply (B.baseChangePointMulEquiv L _).injective
  rw [baseChangePointMulEquiv_geometricPointsBaseChange, baseChangePointMulEquiv_postcomp,
    baseChangePointMulEquiv_geometricPointsBaseChange, toMul_ofMul, Category.assoc]

/-- The Galois action on the `Ω`-valued points of a `k`-scheme, written as precomposition with
an explicit morphism over `Spec k` whose underlying scheme morphism is `Spec ρ`. -/
private theorem smul_eq_homMk_comp {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {Y : Over (Spec (.of k))} (ρ : Ω ≃ₐ[k] Ω)
    (z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ⟶ Y) :
    ρ • z = Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      (Spec.map (CommRingCat.ofHom (ρ : Ω →+* Ω))) (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext a
        exact ρ.commutes a) ≫ z :=
  Over.OverMorphism.ext (by rw [Over.pointGaloisAction_smul_left, Over.comp_left]; rfl)

/-- The map on geometric points is Galois-equivariant: for `τ ∈ Gal(Lˢᵉᵖ / L)`, the image of
`x` acted on by the restriction `absoluteGaloisGroupMap σ τ ∈ Gal(Kˢᵉᵖ / K)` is `τ` applied to
the image of `x`. -/
theorem geometricPointsBaseChange_ofMul_smul (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (τ : AbsoluteGaloisGroup L)
    (x : A.geometricPoints) :
    (A.geometricPointsBaseChange σ (.ofMul (absoluteGaloisGroupMap σ τ • x.toMul))).toMul =
      τ • (A.geometricPointsBaseChange σ x).toMul := by
  apply (A.baseChangePointMulEquiv L _).injective
  rw [baseChangePointMulEquiv_geometricPointsBaseChange, toMul_ofMul,
    smul_eq_homMk_comp (absoluteGaloisGroupMap σ τ),
    smul_eq_homMk_comp τ, baseChangePointMulEquiv_naturality_left,
    baseChangePointMulEquiv_geometricPointsBaseChange, ← Category.assoc, ← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  -- On underlying schemes, both sides are spectra of the composite ring maps.
  change Spec.map (CommRingCat.ofHom (σ : SeparableClosure K →+* SeparableClosure L)) ≫
      Spec.map (CommRingCat.ofHom
        (absoluteGaloisGroupMap σ τ : SeparableClosure K →+* SeparableClosure K)) =
    Spec.map (CommRingCat.ofHom (τ : SeparableClosure L →+* SeparableClosure L)) ≫
      Spec.map (CommRingCat.ofHom (σ : SeparableClosure K →+* SeparableClosure L))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact congrArg Subtype.val (absoluteGaloisGroupMap_commutes σ τ a)

/-! ### Tate modules -/

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℤ_ℓ`-linear map `T_ℓ A → T_ℓ A_L` induced on Tate modules by a `K`-embedding
`σ : Kˢᵉᵖ → Lˢᵉᵖ` of separable closures. -/
noncomputable def tateModuleBaseChange (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    A.tateModule ℓ →ₗ[ℤ_[ℓ]] (A.baseChange L).tateModule ℓ :=
  TateModule.mapLinearMap (A.geometricPointsBaseChange σ)

/-- On the `n`-th torsion level, the base-change map of Tate modules is the map on geometric
points. -/
@[simp]
theorem coe_proj_tateModuleBaseChange (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : A.tateModule ℓ) (n : ℕ) :
    (TateModule.proj n (A.tateModuleBaseChange ℓ σ x) : (A.baseChange L).geometricPoints) =
      A.geometricPointsBaseChange σ (TateModule.proj n x) := by
  rw [tateModuleBaseChange, TateModule.mapLinearMap_apply, TateModule.proj_map,
    TateModule.levelMap_apply]

/-- The base-change map of Tate modules is injective. -/
theorem tateModuleBaseChange_injective (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (A.tateModuleBaseChange ℓ σ) :=
  TateModule.mapLinearMap_injective (A.geometricPointsBaseChange_injective σ)

variable {ℓ} in
/-- **The Tate module does not change under extension of the base field.** For a prime `ℓ`
invertible in `K`, the base-change map `T_ℓ A → T_ℓ A_L` is bijective. -/
theorem tateModuleBaseChange_bijective (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (hℓ : (ℓ : K) ≠ 0) : Function.Bijective (A.tateModuleBaseChange ℓ σ) := by
  refine ⟨A.tateModuleBaseChange_injective ℓ σ, fun y ↦ ?_⟩
  have hlevel n := A.bijective_levelMap_geometricPointsBaseChange σ hℓ n
  obtain ⟨x, hx⟩ := (TateModule.mem_range_map_iff _ (fun n ↦ (hlevel n).1) y).2
    fun n ↦ (hlevel n).2 (TateModule.proj n y)
  exact ⟨x, by rw [tateModuleBaseChange, TateModule.mapLinearMap_apply, hx]⟩

variable {ℓ} in
/-- For a prime `ℓ` invertible in `K`, a `K`-embedding of separable closures identifies the
`ℓ`-adic Tate module of `A` with that of its base change `A_L`, `ℤ_ℓ`-linearly. -/
noncomputable def tateModuleBaseChangeEquiv (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (hℓ : (ℓ : K) ≠ 0) : A.tateModule ℓ ≃ₗ[ℤ_[ℓ]] (A.baseChange L).tateModule ℓ :=
  LinearEquiv.ofBijective (A.tateModuleBaseChange ℓ σ) (A.tateModuleBaseChange_bijective σ hℓ)

variable {ℓ} in
/-- The equivalence `tateModuleBaseChangeEquiv` is the base-change map of Tate modules. -/
@[simp]
theorem tateModuleBaseChangeEquiv_apply (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (hℓ : (ℓ : K) ≠ 0) (x : A.tateModule ℓ) :
    A.tateModuleBaseChangeEquiv σ hℓ x = A.tateModuleBaseChange ℓ σ x := by
  rw [tateModuleBaseChangeEquiv, LinearEquiv.ofBijective_apply]

/-- The base-change map of Tate modules is natural in homomorphisms of abelian varieties:
`T_ℓ(f_L) ∘ bc = bc ∘ T_ℓ f`. -/
theorem tateMap_baseChange_tateModuleBaseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : A.tateModule ℓ) :
    tateMap ℓ (Hom.baseChange f L) (A.tateModuleBaseChange ℓ σ x) =
      B.tateModuleBaseChange ℓ σ (tateMap ℓ f x) := by
  refine TateModule.ext fun n ↦ Subtype.ext (Additive.toMul.injective ?_)
  rw [coe_proj_tateMap, coe_proj_tateModuleBaseChange, coe_proj_tateModuleBaseChange,
    ← geometricPointsBaseChange_ofMul_comp, ← coe_proj_tateMap, ofMul_toMul]

/-- The base-change map of Tate modules is Galois-equivariant: for `τ ∈ Gal(Lˢᵉᵖ / L)`, it
intertwines the action of the restriction `absoluteGaloisGroupMap σ τ ∈ Gal(Kˢᵉᵖ / K)` on
`T_ℓ A` with that of `τ` on `T_ℓ A_L`. -/
theorem tateModuleBaseChange_tateModuleGaloisRepresentation (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (τ : AbsoluteGaloisGroup L)
    (x : A.tateModule ℓ) :
    A.tateModuleBaseChange ℓ σ
        (A.tateModuleGaloisRepresentation ℓ (absoluteGaloisGroupMap σ τ) x) =
      (A.baseChange L).tateModuleGaloisRepresentation ℓ τ (A.tateModuleBaseChange ℓ σ x) := by
  refine TateModule.ext fun n ↦ Subtype.ext (Additive.toMul.injective ?_)
  rw [coe_proj_tateModuleBaseChange, coe_proj_tateModuleGaloisRepresentation,
    coe_proj_tateModuleBaseChange, ← A.geometricPointsBaseChange_ofMul_smul σ τ,
    ← coe_proj_tateModuleGaloisRepresentation, ofMul_toMul]

end TauCeti.AlgebraicGeometry.AbelianVariety

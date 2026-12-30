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
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Tate modules under extension of the base field

Let `A` be an abelian variety over a field `K`, let `L` be a field extension of `K`, and let
`σ : Kˢᵉᵖ →ₐ[K] Lˢᵉᵖ` be an embedding of separable closures over `K`. A point of `A` with values
in `Kˢᵉᵖ` gives, by extension of scalars along `σ` (`AbelianVariety.Points.map`), a point of `A`
with values in `Lˢᵉᵖ`, that is a point of the base change `A_L` with values in `Lˢᵉᵖ`
(`AbelianVariety.Points.baseChangeEquiv`). This file studies the resulting map
`A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` and the map it induces on Tate modules.

* `AbelianVariety.geometricPointsBaseChange`: the additive map `A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` on
  geometric points. It is injective (`geometricPointsBaseChange_injective`), because `Spec σ` is
  an epimorphism of schemes. It is natural in homomorphisms of abelian varieties
  (`geometricPointsBaseChange_mapHom`) and Galois-equivariant
  (`geometricPointsBaseChange_map_absoluteGaloisGroupMap`).
* `AbelianVariety.levelMap_geometricPointsBaseChange_bijective`: for an integer `ℓ` invertible
  in `K`, the map is a bijection on `ℓ ^ n`-torsion. The scheme-theoretic torsion
  `A[ℓ ^ n]` is étale over `K`, and the points of an étale `K`-scheme are the same over every
  extension of a separably closed field
  (`AlgebraicGeometry.bijective_homMk_comp_of_formallyUnramified`).
  `AbelianVariety.tateModuleLevelBaseChangeEquiv` bundles the bijection.
* `AbelianVariety.tateModuleBaseChange`: the `ℤ_ℓ`-linear map `T_ℓ A → T_ℓ A_L`. It is injective
  (`tateModuleBaseChange_injective`) and, for `ℓ` invertible in `K`, a `ℤ_ℓ`-linear equivalence
  `AbelianVariety.tateModuleBaseChangeEquiv`.
* `AbelianVariety.tateMap_homBaseChange_tateModuleBaseChange`: the map is natural in homomorphisms
  of abelian varieties, with respect to `AbelianVariety.Hom.baseChange`. For `ℓ` invertible in `K`,
  the Tate map of `f_L` is therefore conjugate to that of `f`
  (`AbelianVariety.tateMap_homBaseChange_eq_comp`).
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

/-! ### Geometric points -/

/-- The map `A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` on geometric points induced by a `K`-embedding
`σ : Kˢᵉᵖ → Lˢᵉᵖ`: extension of scalars `AbelianVariety.Points.map σ` to `A(Lˢᵉᵖ)`, followed by
the identification `AbelianVariety.Points.baseChangeEquiv` of `A(Lˢᵉᵖ)` with `A_L(Lˢᵉᵖ)`. -/
noncomputable def geometricPointsBaseChange (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    A.Points (SeparableClosure K) →+ (A.baseChange L).Points (SeparableClosure L) :=
  (Points.baseChangeEquiv A L (SeparableClosure L)).symm.toAddMonoidHom.comp (Points.map σ)

/-- Under the identification of `A_L(Lˢᵉᵖ)` with `A(Lˢᵉᵖ)`, the image of a geometric point `x` is
its extension of scalars along `σ`. -/
@[simp]
theorem baseChangeEquiv_geometricPointsBaseChange (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : A.Points (SeparableClosure K)) :
    Points.baseChangeEquiv A L _ (A.geometricPointsBaseChange σ x) = Points.map σ x :=
  AddEquiv.apply_symm_apply _ _

/-- The map on geometric points induced by an embedding of separable closures is injective:
`Spec σ` is an epimorphism of schemes. -/
theorem geometricPointsBaseChange_injective (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (A.geometricPointsBaseChange σ) :=
  (Points.baseChangeEquiv A L _).symm.injective.comp (Points.map_injective σ)

/-- **Torsion points do not change under extension of the separably closed field.** For an
integer `ℓ` invertible in `K`, the map `A(Kˢᵉᵖ) → A_L(Lˢᵉᵖ)` induced by a `K`-embedding
of separable closures is a bijection on `ℓ ^ n`-torsion. -/
theorem levelMap_geometricPointsBaseChange_bijective (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Function.Bijective
      (TateModule.levelMap (p := ℓ) (A.geometricPointsBaseChange σ) n) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (A.geometricPointsBaseChange_injective σ
    (by simpa only [TateModule.levelMap_apply] using congrArg Subtype.val hxy)), fun y ↦ ?_⟩
  have hn : (((ℓ : ℤ) ^ n : ℤ) : K) ≠ 0 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using pow_ne_zero n hℓ
  -- The scheme-theoretic `ℓ ^ n`-torsion is étale over `K`.
  have := GroupScheme.etale_torsion_hom_of_intCast_ne_zero (CommGrp.mk A.toOver) hn
  -- The point of `A` attached to `y` is `ℓ ^ n`-torsion, so it is a point of `A[ℓ ^ n]`.
  let p := (Points.baseChangeEquiv A L _
    (y : (A.baseChange L).Points (SeparableClosure L))).toMul
  have hp : p ^ ((ℓ : ℤ) ^ n) = 1 := by
    have hy : ℓ ^ n • (y : (A.baseChange L).Points (SeparableClosure L)) = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp y.property
    rw [← Int.natCast_pow, zpow_natCast, ← toMul_nsmul, ← map_nsmul, hy, map_zero, toMul_zero]
  -- It comes from a point of `A[ℓ ^ n]` with values in `Kˢᵉᵖ`.
  obtain ⟨q, hq⟩ := (bijective_homMk_comp_of_formallyUnramified
    (GroupScheme.torsion (CommGrp.mk A.toOver) ((ℓ : ℤ) ^ n)).X (specOverMap σ).left _
    (Over.w (specOverMap σ))).2 (GroupScheme.torsionLift p hp)
  simp only [Over.homMk_eta] at hq
  refine ⟨A.tateModuleLevelEquiv ℓ n (.ofMul q), Subtype.ext ?_⟩
  apply (Points.baseChangeEquiv A L _).injective
  apply Additive.toMul.injective
  rw [TateModule.levelMap_apply, baseChangeEquiv_geometricPointsBaseChange, Points.toMul_map,
    coe_tateModuleLevelEquiv_apply, toMul_ofMul, ← Category.assoc, hq, GroupScheme.torsionLift_ι]

/-- For an integer `ℓ` invertible in `K`, the `ℓ ^ n`-torsion points of `A` over `Kˢᵉᵖ`
and of the base change `A_L` over `Lˢᵉᵖ` are identified by a `K`-embedding of separable
closures. -/
noncomputable def tateModuleLevelBaseChangeEquiv (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    TateModuleLevel ℓ (A.Points (SeparableClosure K)) n ≃+
      TateModuleLevel ℓ ((A.baseChange L).Points (SeparableClosure L)) n :=
  AddEquiv.ofBijective _ (A.levelMap_geometricPointsBaseChange_bijective σ hℓ n)

/-- The torsion-point identification `tateModuleLevelBaseChangeEquiv` is the map on geometric
points. -/
@[simp]
theorem coe_tateModuleLevelBaseChangeEquiv_apply (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (n : ℕ)
    (x : TateModuleLevel ℓ (A.Points (SeparableClosure K)) n) :
    (A.tateModuleLevelBaseChangeEquiv σ hℓ n x : (A.baseChange L).Points (SeparableClosure L)) =
      A.geometricPointsBaseChange σ x := by
  rw [tateModuleLevelBaseChangeEquiv, AddEquiv.ofBijective_apply, TateModule.levelMap_apply]

/-- The map on geometric points is natural in homomorphisms of abelian varieties: the image of
`f(x)` is the image of `x` under the base change of `f`. -/
theorem geometricPointsBaseChange_mapHom {A B : AbelianVariety K} (f : A ⟶ B)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : A.Points (SeparableClosure K)) :
    B.geometricPointsBaseChange σ (Points.mapHom _ f x) =
      Points.mapHom _ (Hom.baseChange f L) (A.geometricPointsBaseChange σ x) := by
  apply (Points.baseChangeEquiv B L _).injective
  rw [Points.baseChangeEquiv_mapHom, baseChangeEquiv_geometricPointsBaseChange,
    baseChangeEquiv_geometricPointsBaseChange, Points.map_mapHom]

/-- The map on geometric points is Galois-equivariant: for `τ ∈ Gal(Lˢᵉᵖ / L)`, the image of
`x` acted on by the restriction `absoluteGaloisGroupMap σ τ ∈ Gal(Kˢᵉᵖ / K)` is `τ` applied to
the image of `x`. -/
theorem geometricPointsBaseChange_map_absoluteGaloisGroupMap (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (τ : AbsoluteGaloisGroup L)
    (x : A.Points (SeparableClosure K)) :
    A.geometricPointsBaseChange σ (Points.map (absoluteGaloisGroupMap σ τ).toAlgHom x) =
      Points.map τ.toAlgHom (A.geometricPointsBaseChange σ x) := by
  apply (Points.baseChangeEquiv A L _).injective
  rw [Points.baseChangeEquiv_map, baseChangeEquiv_geometricPointsBaseChange,
    baseChangeEquiv_geometricPointsBaseChange, Points.map_map, Points.map_map]
  exact Points.map_congr (fun a ↦ absoluteGaloisGroupMap_commutes σ τ a) x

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
    (TateModule.proj n (A.tateModuleBaseChange ℓ σ x) :
        (A.baseChange L).Points (SeparableClosure L)) =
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
  have hlevel n := A.levelMap_geometricPointsBaseChange_bijective σ hℓ n
  have (n : ℕ) : Finite (TateModule.levelMap (p := ℓ) (A.geometricPointsBaseChange σ) n).ker := by
    rw [(AddMonoidHom.ker_eq_bot_iff _).2 (hlevel n).1]
    infer_instance
  obtain ⟨x, hx⟩ := (TateModule.mem_range_map_iff _ y).2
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
theorem tateMap_homBaseChange_tateModuleBaseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : A.tateModule ℓ) :
    tateMap ℓ (Hom.baseChange f L) (A.tateModuleBaseChange ℓ σ x) =
      B.tateModuleBaseChange ℓ σ (tateMap ℓ f x) := by
  have h (n : ℕ) : (TateModule.proj n (tateMap ℓ f x) : B.Points (SeparableClosure K)) =
      Points.mapHom _ f (TateModule.proj n x) :=
    Additive.toMul.injective (by rw [coe_proj_tateMap, Points.toMul_mapHom])
  refine TateModule.ext fun n ↦ Subtype.ext (Additive.toMul.injective ?_)
  rw [coe_proj_tateMap, coe_proj_tateModuleBaseChange, coe_proj_tateModuleBaseChange, h,
    geometricPointsBaseChange_mapHom, Points.toMul_mapHom]

variable {ℓ} in
/-- For a prime `ℓ` invertible in `K`, the Tate map of the base change `f_L` is conjugate to that of
`f` by the equivalences `tateModuleBaseChangeEquiv`. In particular each of the two is injective, or
surjective, if the other is. -/
theorem tateMap_homBaseChange_eq_comp {A B : AbelianVariety K} (f : A ⟶ B)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (hℓ : (ℓ : K) ≠ 0) :
    tateMap ℓ (Hom.baseChange f L) =
      (B.tateModuleBaseChangeEquiv σ hℓ).toLinearMap ∘ₗ tateMap ℓ f ∘ₗ
        (A.tateModuleBaseChangeEquiv σ hℓ).symm.toLinearMap := by
  rw [← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm]
  exact LinearMap.ext fun x ↦ by simpa using tateMap_homBaseChange_tateModuleBaseChange ℓ f σ x

/-- The base-change map of Tate modules is Galois-equivariant: for `τ ∈ Gal(Lˢᵉᵖ / L)`, it
intertwines the action of the restriction `absoluteGaloisGroupMap σ τ ∈ Gal(Kˢᵉᵖ / K)` on
`T_ℓ A` with that of `τ` on `T_ℓ A_L`. -/
theorem tateModuleBaseChange_tateModuleGaloisRepresentation (A : AbelianVariety K)
    (σ : SeparableClosure K →ₐ[K] SeparableClosure L) (τ : AbsoluteGaloisGroup L)
    (x : A.tateModule ℓ) :
    A.tateModuleBaseChange ℓ σ
        (A.tateModuleGaloisRepresentation ℓ (absoluteGaloisGroupMap σ τ) x) =
      (A.baseChange L).tateModuleGaloisRepresentation ℓ τ (A.tateModuleBaseChange ℓ σ x) := by
  have h (n : ℕ) : (TateModule.proj n (A.tateModuleGaloisRepresentation ℓ
      (absoluteGaloisGroupMap σ τ) x) : A.Points (SeparableClosure K)) =
        Points.map (absoluteGaloisGroupMap σ τ).toAlgHom (TateModule.proj n x) :=
    Additive.toMul.injective (by
      rw [coe_proj_tateModuleGaloisRepresentation, Points.toMul_map_algEquiv])
  refine TateModule.ext fun n ↦ Subtype.ext (Additive.toMul.injective ?_)
  rw [coe_proj_tateModuleBaseChange, coe_proj_tateModuleGaloisRepresentation,
    coe_proj_tateModuleBaseChange, h, geometricPointsBaseChange_map_absoluteGaloisGroupMap,
    Points.toMul_map_algEquiv]

end TauCeti.AlgebraicGeometry.AbelianVariety

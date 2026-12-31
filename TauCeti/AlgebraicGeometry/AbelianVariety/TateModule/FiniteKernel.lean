/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Isogeny
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Finite

/-!
# Finite homomorphisms of abelian varieties and their Tate maps

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `ℓ` a prime nonzero in
`K`. The Tate map `T_ℓ f : T_ℓ A → T_ℓ B` is injective exactly when `f` is finite, that is, when its
kernel is finite: if the kernel were infinite, it would contain a nonzero abelian variety over the
algebraic closure of `K`, whose nonzero Tate module would be killed by `T_ℓ f`. Conversely, since
`T_ℓ A` is torsion-free, `T_ℓ f` is injective as soon as `f` has finite kernel on points with values
in a separably closed field, for every prime `ℓ`. It follows that such an `f` is finite.

If moreover `dim B ≤ dim A`, for instance if `f` is an endomorphism, then `T_ℓ f` is injective
exactly when `f` is an isogeny. A criterion without the assumption on dimensions is
`AbelianVariety.isIsogeny_iff_tateMap_injective_and_nsmul_mem_range` in
`TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Cokernel`.

## Main results

* `AbelianVariety.tateMap_injective_of_finite_ker_mapHom`: if the kernel of `A(Ω) → B(Ω)` is finite,
  for a separably closed extension `Ω` of `K`, then `T_ℓ f` is injective for every prime `ℓ`.
* `AbelianVariety.isFinite_toSchemeHom_iff_tateMap_injective`: `f` is finite exactly when `T_ℓ f` is
  injective.
* `AbelianVariety.isFinite_toSchemeHom_iff_finite_ker_mapHom`: `f` is finite exactly when the kernel
  of `A(Ω) → B(Ω)` is finite, for a separably closed extension `Ω` of `K`.
* `AbelianVariety.isFinite_toSchemeHom_of_finite_ker`: over a separably closed field, `f` is finite
  if its kernel has finitely many rational points.
* `AbelianVariety.isIsogeny_iff_tateMap_injective`: if `dim B ≤ dim A`, then `f` is an isogeny
  exactly when `T_ℓ f` is injective.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §§8 and 10.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]

/-- **A homomorphism whose kernel has finitely many points with values in a separably closed
extension of the ground field has injective Tate map**, for every prime `ℓ`, including the
characteristic. -/
theorem tateMap_injective_of_finite_ker_mapHom (ℓ : ℕ) [Fact ℓ.Prime] (f : A ⟶ B) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Finite (Points.mapHom Ω f).ker] :
    Function.Injective (tateMap ℓ f) := by
  -- the points with values in the separable closure of `K` are among those with values in `Ω`
  let σ : SeparableClosure K →ₐ[K] Ω := IsSepClosed.lift
  have : Finite (Points.mapHom (SeparableClosure K) f).ker :=
    .of_injective _ (Points.kerMap_injective σ σ.toRingHom.injective f)
  simpa only [Function.Injective, tateMap_apply, TateModule.mapLinearMap_apply] using
    TateModule.mapLinearMap_injective_of_finite_ker (p := ℓ)
      (Points.mapHom (SeparableClosure K) f)

/-- Over an algebraically closed field, a homomorphism whose kernel has finitely many rational
points is finite. This is the case of an algebraically closed field of
`isFinite_toSchemeHom_of_finite_ker`, whose proof uses it. -/
private theorem isFinite_toSchemeHom_of_finite_ker_of_isAlgClosed [IsAlgClosed K] (f : A ⟶ B)
    (h : Finite (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker) :
    IsFinite (Hom.toSchemeHom f) := by
  have hproper := isProper_toSchemeHom f
  rw [toSchemeHom_eq_hom_hom_hom_hom_left] at hproper ⊢
  simp only [toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom] at h
  have := Grp.locallyQuasiFinite_of_finite_ker f.hom.hom h
  exact .of_isProper_of_locallyQuasiFinite _

/-- A homomorphism with injective Tate map is finite. This is one direction of
`isFinite_toSchemeHom_iff_tateMap_injective`. -/
private theorem isFinite_toSchemeHom_of_tateMap_injective (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0)
    (h : Function.Injective (tateMap ℓ f)) : IsFinite (Hom.toSchemeHom f) := by
  -- replace `f` by its base change to an algebraic closure `Ω` of `K`
  let Ω := AlgebraicClosure K
  have hℓΩ : (ℓ : Ω) ≠ 0 := by simpa using (algebraMap K Ω).injective.ne hℓ
  replace h : Function.Injective (tateMap ℓ (Hom.baseChange f Ω)) := by
    rw [tateMap_homBaseChange_eq_comp f IsSepClosed.lift hℓ]
    simpa using h
  rw [← isFinite_toSchemeHom_baseChange_iff f Ω]
  generalize Hom.baseChange f Ω = f at h ⊢
  generalize A.baseChange Ω = A, B.baseChange Ω = B at f h ⊢
  let H := (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of Ω))))).ker
  let i := A.pointSubgroupClosureIdentityComponentι H
  have hif : i ≫ f = 1 := pointSubgroupClosureIdentityComponentι_comp_eq_one fun x hx ↦ by
    rwa [MonoidHom.mem_ker, IsMonHom.monoidHom_apply] at hx
  have hi : i = 1 := injective_tateMap _ _ hℓΩ <| LinearMap.ext fun t ↦ h <| by
    simpa using congr(tateMap ℓ $hif t)
  refine isFinite_toSchemeHom_of_finite_ker_of_isAlgClosed f
    (A.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero H ?_)
  have hfin : IsFinite (Hom.toSchemeHom i) := inferInstance
  rw [hi, Hom.toSchemeHom_one] at hfin
  exact (isFinite_toOver_hom_iff _).mp (.of_comp _ A.zeroSection)

/-- **A homomorphism is finite exactly when its Tate map is injective**, for a prime `ℓ` nonzero in
the ground field. The Tate map of a finite homomorphism is injective for every prime `ℓ`, by
`tateMap_injective_of_finite_ker_mapHom`. -/
theorem isFinite_toSchemeHom_iff_tateMap_injective (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    IsFinite (Hom.toSchemeHom f) ↔ Function.Injective (tateMap ℓ f) := by
  refine ⟨fun _ ↦ ?_, isFinite_toSchemeHom_of_tateMap_injective f hℓ⟩
  have := Points.finite_ker_mapHom f (SeparableClosure K)
  exact tateMap_injective_of_finite_ker_mapHom ℓ f (SeparableClosure K)

/-- **A homomorphism of abelian varieties is finite exactly when its kernel has finitely many points
with values in a separably closed extension** `Ω` of the ground field. -/
theorem isFinite_toSchemeHom_iff_finite_ker_mapHom (f : A ⟶ B) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] :
    IsFinite (Hom.toSchemeHom f) ↔ Finite (Points.mapHom Ω f).ker := by
  refine ⟨fun _ ↦ Points.finite_ker_mapHom f Ω, fun _ ↦ ?_⟩
  obtain ⟨ℓ, hℓp, hℓ⟩ := exists_prime_natCast_ne_zero K
  have : Fact ℓ.Prime := ⟨hℓp⟩
  exact (isFinite_toSchemeHom_iff_tateMap_injective f hℓ).mpr
    (tateMap_injective_of_finite_ker_mapHom ℓ f Ω)

/-- **Over a separably closed field, a homomorphism of abelian varieties whose kernel has finitely
many rational points is finite.** Here rational points are morphisms from the unit of the category
of schemes over `K`; for points with values in an extension of `K` see
`isFinite_toSchemeHom_iff_finite_ker_mapHom`. -/
theorem isFinite_toSchemeHom_of_finite_ker [IsSepClosed K] (f : A ⟶ B)
    (h : Finite (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker) :
    IsFinite (Hom.toSchemeHom f) := by
  -- the unit is `Spec K` over itself, viewed as the spectrum of a `K`-algebra
  let e : 𝟙_ (Over (Spec (.of K))) ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K K))) :=
    Over.isoMk (Iso.refl _) (by simp)
  refine (isFinite_toSchemeHom_iff_finite_ker_mapHom f K).mpr <| .of_injective
    (β := (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker)
    (fun P ↦ ⟨e.hom ≫ P.val.toMul, ?_⟩) fun P Q h ↦ Subtype.ext <| Additive.toMul.injective <|
      (cancel_epi e.hom).mp (congrArg Subtype.val h)
  rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply, Category.assoc, ← Points.toMul_mapHom,
    AddMonoidHom.mem_ker.mp P.property, toMul_zero, MonObj.comp_one]

/-- **A homomorphism to an abelian variety of at most the same dimension is an isogeny exactly when
its Tate map is injective**, for a prime `ℓ` nonzero in the ground field. This applies in particular
to endomorphisms. -/
theorem isIsogeny_iff_tateMap_injective (f : A ⟶ B) (hdim : B.dim ≤ A.dim) (hℓ : (ℓ : K) ≠ 0) :
    IsIsogeny f ↔ Function.Injective (tateMap ℓ f) := by
  refine ⟨fun hf ↦ hf.tateMap_injective ℓ, fun h ↦ ?_⟩
  have := (isFinite_toSchemeHom_iff_tateMap_injective f hℓ).mpr h
  exact isIsogeny_of_isFinite f hdim

end TauCeti.AlgebraicGeometry.AbelianVariety

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.KernelPoints
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Isogeny
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Rank

/-!
# Finite homomorphisms of abelian varieties and their Tate maps

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `ℓ` a prime nonzero in
`K`. The Tate map `T_ℓ f : T_ℓ A → T_ℓ B` is injective exactly when `f` is finite, that is, when its
kernel is finite: if the kernel were infinite, it would contain a nonzero abelian variety over the
algebraic closure of `K`, whose nonzero Tate module would be killed by `T_ℓ f`. Conversely, since
the Tate module of a finite group is zero, `T_ℓ f` is injective as soon as `f` has finite kernel on
points with values in a separably closed field, for every prime `ℓ`. It follows that such an `f` is
finite (`AbelianVariety.isFinite_toSchemeHom_iff_finite_ker_mapHom`, in
`TauCeti.AlgebraicGeometry.AbelianVariety.Points.GeometricKernel`).

If moreover `dim B ≤ dim A`, for instance if `f` is an endomorphism, then `T_ℓ f` is injective
exactly when `f` is an isogeny. In general, `f` is an isogeny exactly when `T_ℓ f` is injective with
torsion cokernel, for instance if it is bijective: then `T_ℓ A` and `T_ℓ B` have the same rank, so
`A` and `B` have the same dimension.

## Main results

* `AbelianVariety.tateMap_injective_of_finite_ker_mapHom`: if the kernel of `A(Ω) → B(Ω)` is finite,
  for a separably closed extension `Ω` of `K`, then `T_ℓ f` is injective for every prime `ℓ`.
* `AbelianVariety.isFinite_toSchemeHom_iff_tateMap_injective`: `f` is finite exactly when `T_ℓ f` is
  injective.
* `AbelianVariety.isIsogeny_iff_tateMap_injective`: if `dim B ≤ dim A`, then `f` is an isogeny
  exactly when `T_ℓ f` is injective.
* `AbelianVariety.isIsogeny_iff_tateMap_injective_and_nsmul_mem_range`: `f` is an isogeny exactly
  when `T_ℓ f` is injective with torsion cokernel.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §§7 and 10.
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
  simpa only [Function.Injective, tateMap_apply] using
    TateModule.map_injective_of_finite_ker (p := ℓ) (Points.mapHom (SeparableClosure K) f)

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
  -- if `f` is not finite, it vanishes on a nonzero abelian subvariety `j : C ⟶ A`
  by_contra hf
  obtain ⟨C, j, _, hC, hjf⟩ := exists_isClosedImmersion_comp_eq_one_of_not_isFinite f hf
  -- then `T_ℓ j = 0`, so `j` is trivial, and `C` is finite over the field
  have hj : j = 1 := injective_tateMap _ _ hℓΩ <| LinearMap.ext fun t ↦ h <| by
    simpa using congr(tateMap ℓ $hjf t)
  have hfin : IsFinite (Hom.toSchemeHom j) := inferInstance
  rw [hj, Hom.toSchemeHom_one] at hfin
  exact hC ((isFinite_toOver_hom_iff _).mp (.of_comp _ A.zeroSection))

/-- **A homomorphism is finite exactly when its Tate map is injective**, for a prime `ℓ` nonzero in
the ground field. The Tate map of a finite homomorphism is injective for every prime `ℓ`, by
`tateMap_injective_of_finite_ker_mapHom`. -/
theorem isFinite_toSchemeHom_iff_tateMap_injective (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    IsFinite (Hom.toSchemeHom f) ↔ Function.Injective (tateMap ℓ f) := by
  refine ⟨fun _ ↦ ?_, isFinite_toSchemeHom_of_tateMap_injective f hℓ⟩
  have := Points.finite_ker_mapHom f (SeparableClosure K)
  exact tateMap_injective_of_finite_ker_mapHom ℓ f (SeparableClosure K)

/-- **A homomorphism to an abelian variety of at most the same dimension is an isogeny exactly when
its Tate map is injective**, for a prime `ℓ` nonzero in the ground field. This applies in particular
to endomorphisms. -/
theorem isIsogeny_iff_tateMap_injective (f : A ⟶ B) (hdim : B.dim ≤ A.dim) (hℓ : (ℓ : K) ≠ 0) :
    IsIsogeny f ↔ Function.Injective (tateMap ℓ f) := by
  refine ⟨fun hf ↦ hf.tateMap_injective ℓ, fun h ↦ ?_⟩
  have := (isFinite_toSchemeHom_iff_tateMap_injective f hℓ).mpr h
  exact isIsogeny_of_isFinite f hdim

/-- **A homomorphism is an isogeny exactly when its Tate map is injective with torsion cokernel**,
for a prime `ℓ` nonzero in the ground field. In particular it is an isogeny if its Tate map is
bijective. -/
theorem isIsogeny_iff_tateMap_injective_and_nsmul_mem_range (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    IsIsogeny f ↔ Function.Injective (tateMap ℓ f) ∧
      ∀ y, ∃ m : ℕ, m ≠ 0 ∧ m • y ∈ LinearMap.range (tateMap ℓ f) := by
  refine ⟨fun hf ↦ ⟨hf.tateMap_injective ℓ, fun y ↦
    ⟨deg f, (deg_pos hf).ne', hf.nsmul_mem_range_tateMap ℓ y⟩⟩, fun ⟨h, hc⟩ ↦ ?_⟩
  refine (isIsogeny_iff_tateMap_injective f ?_ hℓ).mpr h
  have := B.finite_tateModule hℓ
  have ht : Module.IsTorsion ℤ_[ℓ] (B.tateModule ℓ ⧸ LinearMap.range (tateMap ℓ f)) := fun y ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨m, hm, hy⟩ := hc y
    refine ⟨⟨m, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hm)⟩, ?_⟩
    rw [Submonoid.mk_smul, Nat.cast_smul_eq_nsmul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact hy
  -- so `T_ℓ A` and `T_ℓ B` have the same rank, which is twice the dimension
  have hr := (LinearMap.range (tateMap ℓ f)).finrank_quotient_add_finrank
  rw [_root_.Module.finrank_eq_zero_iff_isTorsion.mpr ht, LinearMap.finrank_range_of_inj h,
    A.finrank_tateModule A.finrank_tangentSpace_eq_dim.symm hℓ,
    B.finrank_tateModule B.finrank_tangentSpace_eq_dim.symm hℓ] at hr
  rw [← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim]
  exact_mod_cast (by omega : _ ≤ _)

end TauCeti.AlgebraicGeometry.AbelianVariety

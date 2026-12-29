/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.MacLaneCubical.Augmentation

/-!
# Mac Lane's cubical construction for modules

For a module `M` over a ring `R`, the cubical construction (`CategoryTheory.Functor.macLaneComplex`)
of the functor `M ↦ R[M]` sending a module to the free module on its underlying set is a complex
`⋯ ⟶ R[M⁴] ⟶ R[M²] ⟶ R[M]`. It is augmented to `M` by `[x] ↦ x`, the counit of the free-forgetful
adjunction.

If `ℤ ⟶ R` is surjective, for instance `R = ℤ`, then the complex computes `M` in degree `0`
(`ModuleCat.quasiIsoAt_macLaneAugmentation_app`): the sequence `R[M²] ⟶ R[M] ⟶ M ⟶ 0` is exact.
This holds because a linear map `φ` out of `R[M]` for which `x ↦ φ [x]` is additive factors through
`M` (`ModuleCat.exists_counit_comp_eq`). In general the cokernel of `R[M²] ⟶ R[M]` is `R ⊗[ℤ] M`, so
some hypothesis on `R` is needed.

For the first two terms in the language of free abelian groups see
`FreeAddCommGroup.range_addBoundary`.

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture IV, Theorem 4.5.
-/

public section

open CategoryTheory Limits TauCeti

universe u

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- The counit `R[M] ⟶ M` of the free-forgetful adjunction sends the generator `[x]` to `x`. -/
theorem adj_counit_app_freeMk {M : ModuleCat.{u} R} (x : M) :
    (adj R).counit.app M (freeMk x) = x := by
  rw [← (adj R).homEquiv_symm_id]
  simp [adj_homEquiv, freeHomEquiv]

/-- If `ℤ ⟶ R` is surjective, then a linear map `φ : R[M] ⟶ N` for which `x ↦ φ [x]` is additive
factors through the counit `R[M] ⟶ M`. -/
theorem exists_counit_comp_eq (hR : Function.Surjective (Int.cast : ℤ → R)) {M N : ModuleCat.{u} R}
    (φ : (forget (ModuleCat.{u} R) ⋙ free R).obj M ⟶ N)
    (hφ : ∀ x y : M, φ (freeMk (x + y)) = φ (freeMk x) + φ (freeMk y)) :
    ∃ ψ : M ⟶ N, (adj R).counit.app M ≫ ψ = φ := by
  let f : M →+ N := AddMonoidHom.mk' (fun x ↦ φ (freeMk x)) hφ
  refine ⟨ofHom { f with map_smul' := fun r x ↦ ?_ }, free_hom_ext fun x ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := hR r
    exact (congrArg f (Int.cast_smul_eq_zsmul R n x)).trans
      ((map_zsmul f n x).trans (Int.cast_smul_eq_zsmul R n (f x)).symm)
  · rw [comp_apply, adj_counit_app_freeMk]
    rfl

/-- If `ℤ ⟶ R` is surjective, then the complex `⋯ ⟶ R[M⁴] ⟶ R[M²] ⟶ R[M]` computes `M` in degree
`0`, through the augmentation `[x] ↦ x`. -/
theorem quasiIsoAt_macLaneAugmentation_app (hR : Function.Surjective (Int.cast : ℤ → R))
    (M : ModuleCat.{u} R) : QuasiIsoAt ((Functor.macLaneAugmentation (adj R).counit).app M) 0 := by
  have key ⦃X : ModuleCat.{u} R⦄ (φ : (forget (ModuleCat.{u} R) ⋙ free R).obj M ⟶ X)
      (hφ : (Functor.additivityShortComplex (adj R).counit M).f ≫ φ = 0) :
      ∃ ψ, (adj R).counit.app M ≫ ψ = φ := exists_counit_comp_eq hR φ fun x y ↦ ?_
  · rw [Functor.quasiIsoAt_macLaneAugmentation_app_iff,
      ShortComplex.exact_and_epi_g_iff_g_is_cokernel]
    exact ⟨CokernelCofork.IsColimit.ofπ _ _ (fun k hk ↦ (key k hk).choose)
      (fun k hk ↦ (key k hk).choose_spec) fun k hk m hm ↦ by
        rw [← cancel_epi ((adj R).counit.app M), (key k hk).choose_spec, hm]⟩
  let g (v : Fin 1 → Bool) : of R R ⟶ M :=
    ofHom (LinearMap.toSpanSingleton R M (bif v 0 then y else x))
  have hs (v : Fin 1 → Bool) : Pi.π (fun _ : Fin 1 → Bool ↦ M) v (Pi.lift g (1 : R)) =
      bif v 0 then y else x := by
    rw [← comp_apply, limit.lift_π]
    simp [g]
  have h := ConcreteCategory.congr_hom hφ (freeMk (Pi.lift g (1 : R)))
  simpa [Functor.deviation_def, hs, sub_sub, sub_eq_zero] using h

/-- On `M = ℤ/2`, the endomorphism of `ℤ[M]` induced by multiplication by `2` on `M` is not
multiplication by `2`. So the homotopy `CategoryTheory.Functor.macLaneComplexMapZSMul` between the
two endomorphisms of the cubical construction is not an equality. -/
theorem free_map_two_zsmul_zmod_two_ne :
    (forget (ModuleCat.{0} ℤ) ⋙ free ℤ).map ((2 : ℤ) • 𝟙 (of ℤ (ZMod 2))) ≠
      (2 : ℤ) • 𝟙 ((forget (ModuleCat.{0} ℤ) ⋙ free ℤ).obj (of ℤ (ZMod 2))) := by
  intro h
  have h₁ : freeMk (R := ℤ) (0 : ZMod 2) = (2 : ℤ) • freeMk (1 : ZMod 2) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom h (freeMk (1 : ZMod 2)))
    exact ((free_map_apply _ _).trans (congrArg freeMk (by decide))).symm
  have h₂ : Finsupp.single (0 : ZMod 2) (1 : ℤ) 1 =
      (2 : ℤ) • Finsupp.single (1 : ZMod 2) (1 : ℤ) 1 :=
    DFunLike.congr_fun (F := ZMod 2 →₀ ℤ) h₁ 1
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at h₂
  norm_num at h₂

end ModuleCat

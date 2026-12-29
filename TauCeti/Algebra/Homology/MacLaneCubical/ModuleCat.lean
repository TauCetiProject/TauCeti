/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.MacLaneCubical.Augmentation

import TauCeti.Algebra.Category.ModuleCat.Adjunctions

/-!
# Mac Lane's cubical construction for modules

For a module `M` over a ring `R`, the cubical construction (`CategoryTheory.Functor.macLaneComplex`)
of the functor `M ↦ R[M]` sending a module to the free module on its underlying set is a complex
`⋯ ⟶ R[M⁴] ⟶ R[M²] ⟶ R[M]`. It is augmented to `M` by `[x] ↦ x`, the counit of the free-forgetful
adjunction.

If `ℤ ⟶ R` is an epimorphism of rings (`Algebra.IsEpi ℤ R`), for instance `R = ℤ`, `ℤ/n` or `ℚ`,
then the complex computes `M` in degree `0` (`ModuleCat.quasiIsoAt_macLaneAugmentation_app_zero`):
the sequence `R[M²] ⟶ R[M] ⟶ M ⟶ 0` is exact.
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

/-- A linear map `φ : R[M] ⟶ X` that vanishes on the deviation of `M ↦ R[M]` at the two projections
of `M²` is additive on generators: `φ [x + y] = φ [x] + φ [y]`. -/
private theorem map_freeMk_add {M X : ModuleCat.{u} R}
    (φ : (forget (ModuleCat.{u} R) ⋙ free R).obj M ⟶ X)
    (hφ : (forget (ModuleCat.{u} R) ⋙ free R).deviation
      (Pi.π (fun _ : Fin 1 → Bool ↦ M) fun _ ↦ false) (Pi.π _ fun _ ↦ true) ≫ φ = 0) (x y : M) :
    φ (freeMk (x + y)) = φ (freeMk x) + φ (freeMk y) := by
  -- The point `(x, y)` of `M²`, as the image of `1` under a map `R ⟶ M²`.
  let g (v : Fin 1 → Bool) : of R R ⟶ M :=
    ofHom (LinearMap.toSpanSingleton R M (bif v 0 then y else x))
  have hs (v : Fin 1 → Bool) : Pi.π (fun _ : Fin 1 → Bool ↦ M) v (Pi.lift g (1 : R)) =
      bif v 0 then y else x := by
    rw [← ModuleCat.comp_apply, limit.lift_π]
    simp [g]
  have hd : (forget (ModuleCat.{u} R) ⋙ free R).deviation
      (Pi.π (fun _ : Fin 1 → Bool ↦ M) fun _ ↦ false) (Pi.π _ fun _ ↦ true)
      (freeMk (Pi.lift g (1 : R))) = freeMk (x + y) - freeMk x - freeMk y := by
    simp [Functor.deviation_def, hs]
  have h : φ ((forget (ModuleCat.{u} R) ⋙ free R).deviation
      (Pi.π (fun _ : Fin 1 → Bool ↦ M) fun _ ↦ false) (Pi.π _ fun _ ↦ true)
      (freeMk (Pi.lift g (1 : R)))) = 0 := by
    rw [← ModuleCat.comp_apply, hφ]
    simp
  rwa [hd, map_sub, map_sub, sub_sub, sub_eq_zero] at h

/-- If `ℤ ⟶ R` is an epimorphism of rings, then the complex `⋯ ⟶ R[M⁴] ⟶ R[M²] ⟶ R[M]` computes `M`
in degree `0`, through the augmentation `[x] ↦ x`. If `ℤ ⟶ R` is surjective, the hypothesis holds by
`Algebra.isEpi_of_surjective_algebraMap`. -/
theorem quasiIsoAt_macLaneAugmentation_app_zero [Algebra.IsEpi ℤ R]
    (M : ModuleCat.{u} R) : QuasiIsoAt ((adj R).counit.macLaneAugmentation.app M) 0 := by
  have key ⦃X : ModuleCat.{u} R⦄ (φ : (forget (ModuleCat.{u} R) ⋙ free R).obj M ⟶ X)
      (hφ : ((adj R).counit.additivityShortComplex M).f ≫ φ = 0) :
      ∃ ψ, (adj R).counit.app M ≫ ψ = φ := by
    rw [NatTrans.additivityShortComplex_f] at hφ
    exact exists_counit_comp_eq φ (map_freeMk_add φ hφ)
  rw [NatTrans.quasiIsoAt_macLaneAugmentation_app_zero_iff]
  -- The terms of `additivityShortComplex` are `R[M²]`, `R[M]` and `M`, and its second map is the
  -- counit, by definition; the cokernel cofork below is built for the counit.
  refine (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).2
    ⟨CokernelCofork.IsColimit.ofπ _ _ (fun k hk ↦ (key k hk).choose)
      (fun k hk ↦ (key k hk).choose_spec) fun k hk m hm ↦
        (cancel_epi ((adj R).counit.app M)).1 (hm.trans (key k hk).choose_spec.symm)⟩

/-- On `M = ℤ/2`, the endomorphism of `ℤ[M]` induced by multiplication by `2` on `M` is not
multiplication by `2`. So the homotopy `CategoryTheory.Functor.macLaneComplexMapZSMul` between the
two endomorphisms of the cubical construction is not an equality. -/
theorem free_map_two_zsmul_zmod_two_ne :
    (forget (ModuleCat.{0} ℤ) ⋙ free ℤ).map ((2 : ℤ) • 𝟙 (of ℤ (ZMod 2))) ≠
      (2 : ℤ) • 𝟙 ((forget (ModuleCat.{0} ℤ) ⋙ free ℤ).obj (of ℤ (ZMod 2))) := by
  intro h
  have h₁ : freeMk (R := ℤ) (0 : ZMod 2) = (2 : ℤ) • freeMk (1 : ZMod 2) := by
    calc freeMk (0 : ZMod 2)
        = (forget (ModuleCat.{0} ℤ) ⋙ free ℤ).map ((2 : ℤ) • 𝟙 (of ℤ (ZMod 2)))
            (freeMk (1 : ZMod 2)) := by simp [show (2 : ZMod 2) = 0 by decide]
      _ = _ := ConcreteCategory.congr_hom h _
      _ = (2 : ℤ) • freeMk (1 : ZMod 2) := by
        -- Plain `simp` stops at a goal whose sides differ only in the implicit carrier type.
        simp only [hom_smul, hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  -- The linear map `ℤ[ℤ/2] ⟶ ℤ` with `[0] ↦ 1` and `[1] ↦ 0` turns this into `1 = 2 * 0`.
  let φ : ZMod 2 ⟶ (forget (ModuleCat.{0} ℤ)).obj (of ℤ ℤ) := ↾fun x ↦ if x = 0 then (1 : ℤ) else 0
  have h₂ := congrArg (freeDesc (M := of ℤ ℤ) φ) h₁
  rw [map_zsmul, freeDesc_apply, freeDesc_apply] at h₂
  simp [φ, show (1 : ZMod 2) ≠ 0 by decide] at h₂

end ModuleCat

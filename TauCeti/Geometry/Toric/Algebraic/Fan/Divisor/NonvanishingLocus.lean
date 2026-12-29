/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.GlobalSections
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.LineBundle
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Nonvanishing loci of sections of toric line bundles

Let `Φ` be a nonempty finite fan, `R` a commutative ring and `D = ∑ a_ρ D_ρ` an invariant divisor
whose sheaf `O(D)` on `X_{Φ,R}` is invertible, for instance any integer divisor on a regular fan
(`TauCeti.Toric.Fan.isInvertible_divisorSheaf_of_isRegular`). A global section of `O(D)` is a
Laurent polynomial `g ∈ S_R(D)` (`TauCeti.Toric.Fan.divisorSheafGlobalSectionsLinearEquiv`). If
`m` is a local Cartier character on a cone `σ`, so `m v_ρ = -a ρ` for the rays `ρ` of `σ`, then
`χ^m` trivializes `O(D)` on the chart `U_σ = Spec R[P_σ]`, and `g` becomes the chart function
`χ^{-m} g ∈ R[P_σ]`. This file shows that the nonvanishing locus of `g` meets `U_σ` in the basic
open set of that function.

For the section `χ^u` of a character `u ∈ W_Φ(D)` the chart function is the monomial `χ^{u - m}`.
In particular `χ^m` generates `O(D)` on all of `U_σ` when `m ∈ W_Φ(D)`, so the character sections
generate `O(D)` as soon as every cone has a local Cartier character in `W_Φ(D)`, as the vertices
of a lattice polytope are for the divisor of the polytope on its normal fan.

## Main declarations

* `TauCeti.Toric.Fan.divisorSheafCharacterSection`: the global section `χ^u` of `O(D)`.
* `TauCeti.Toric.Fan.preimage_affineChartι_nonvanishingLocus`: on the chart of `σ`, the
  nonvanishing locus of the section `g` is the basic open set of `χ^{-m} g`.
* `TauCeti.Toric.Fan.preimage_affineChartι_nonvanishingLocus_divisorSheafCharacterSection`: on the
  chart of `σ`, the nonvanishing locus of `χ^u` is the basic open set of `χ^{u - m}`.
* `TauCeti.Toric.Fan.opensRange_affineChartι_le_nonvanishingLocus_divisorSheafCharacterSection`:
  `χ^m` generates `O(D)` on the chart of `σ` when `m ∈ W_Φ(D)`.
* `TauCeti.Toric.Fan.iSup_nonvanishingLocus_divisorSheafCharacterSection_eq_top`: the character
  sections generate `O(D)` when every cone has a local Cartier character in `W_Φ(D)`.

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.3.3 and Theorem 6.1.7.
* W. Fulton, *Introduction to Toric Varieties*, §3.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) [Nonempty Φ.cones]

/-- Restricting a global section of `O(D)` to the chart of `σ` and reading it through the chart
isomorphism of `O(D)` gives the section of its Laurent polynomial, regarded in `S_σ(D)`. -/
private theorem restrictDivisorSheafIso_hom_app_top_restrict (σ : Φ.cones) (a : Φ.Ray → ℤ)
    (g : Φ.divisorSections R a) :
    (Φ.restrictDivisorSheafIso R a σ).hom.app ⊤
        (((Φ.divisorSheaf R a).restrictAppIso (Φ.affineChartι R σ) ⊤).inv
          ((Φ.divisorSheaf R a).presheaf.map (homOfLE le_top).op
            ((Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g))) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a) ⊤ (divisorSectionsRestrict σ a g) := by
  rw [restrictDivisorSheafIso_hom_app_apply]
  have hnat := ((Φ.divisorSheafGlueData R a).π σ).naturality_apply
    (homOfLE (le_top : Φ.affineChartι R σ ''ᵁ ⊤ ≤ ⊤))
    ((Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g)
  have hπ := Φ.π_app_divisorSheafGlobalSectionsLinearEquiv_symm R a g σ
  -- Both restrictions of the section of a Laurent polynomial are sections of the same polynomial.
  refine (congrArg _ (hnat.trans (congrArg _ hπ))).trans ?_
  exact (congrArg _ (ConcreteCategory.congr_hom (tilde.toOpen_res _ _ _ (homOfLE ?_)) _)).trans
    (ConcreteCategory.congr_hom (tilde.toOpen_res _ _ _ _) _)

/-- **The nonvanishing locus of a section of `O(D)` on a chart.** Let `m` be a local Cartier
character on `σ`, so `m v_ρ = -a ρ` for the rays `ρ` of `σ`. On the affine chart `Spec R[P_σ]`
of `σ`, the global section of `O(D)` given by `g ∈ S_R(D)` generates `O(D)` exactly on the basic
open set of the chart function `χ^{-m} g ∈ R[P_σ]`, the coordinate of `g` in the frame `χ^m`. -/
theorem preimage_affineChartι_nonvanishingLocus {a : Φ.Ray → ℤ}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Φ.finiteFanScheme R)
      (Φ.divisorSheaf R a)]
    (g : Φ.divisorSections R a) {σ : Φ.cones} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    Φ.affineChartι R σ ⁻¹ᵁ (Φ.divisorSheaf R a).nonvanishingLocus
        ((Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g) =
      PrimeSpectrum.basicOpen
        ((coneDivisorSectionsCartierEquiv hm).symm (divisorSectionsRestrict σ a g)) := by
  set ι := Φ.affineChartι R σ
  set F := Φ.divisorSheaf R a
  set s := (Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g
  set φ := Φ.divisorSheafChartTrivialization R hm
  set A := CommRingCat.of (affineChartRing R Φ.lattice σ.val)
  set r := (coneDivisorSectionsCartierEquiv hm).symm (divisorSectionsRestrict σ a g)
  -- On the chart, `s` is the frame `χ^m` multiplied by the chart function `r`.
  have ht : (F.restrictAppIso ι ⊤).inv (F.presheaf.map (homOfLE le_top).op s) =
      φ.hom.app ⊤ ((Scheme.ΓSpecIso A).inv r) := by
    have : IsIso ((Φ.restrictDivisorSheafIso R a σ).hom.app ⊤) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance ⊤
    refine (ConcreteCategory.bijective_of_isIso
      ((Φ.restrictDivisorSheafIso R a σ).hom.app ⊤)).injective ?_
    have hc := ConcreteCategory.congr_hom (congrArg (fun f ↦ Scheme.Modules.Hom.app f ⊤)
      (Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R hm))
      ((Scheme.ΓSpecIso A).inv r)
    refine (Φ.restrictDivisorSheafIso_hom_app_top_restrict R σ a g).trans
      (Eq.trans ?_ hc.symm)
    have h1 := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (M := ModuleCat.of A A)
      (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso.hom ⊤ r
    -- The global section of `A~` given by `r` is the global function `r` on `Spec A`: `A` acts
    -- on the sections of `A~` through `Scheme.ΓSpecIso` (`Scheme.Modules.smul_Spec_def`).
    have h2 : tilde.toOpen (ModuleCat.of A A) ⊤ r = (Scheme.ΓSpecIso A).inv r := by
      have h := (tilde.toOpen (ModuleCat.of A A) ⊤).hom.map_smul r 1
      rw [smul_eq_mul, mul_one, TauCeti.AlgebraicGeometry.tilde_toOpen_one] at h
      exact h.trans (mul_one ((Scheme.ΓSpecIso A).inv r))
    rw [h2] at h1
    simp only [r, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at h1
    -- `tildeSelf` is the identity of the structure sheaf of `Spec A`.
    exact h1.symm
  calc ι ⁻¹ᵁ F.nonvanishingLocus s = ι ⁻¹ᵁ (ι ''ᵁ ⊤ ⊓ F.nonvanishingLocus s) := by
        rw [Scheme.Hom.preimage_inf, ι.preimage_image_eq, top_inf_eq]
    _ = (F.restrict ι).nonvanishingLocus
          ((F.restrictAppIso ι ⊤).inv (F.presheaf.map (homOfLE le_top).op s)) := by
        rw [Scheme.Hom.nonvanishingLocus_restrictAppIso_inv, Scheme.Modules.nonvanishingLocus_map]
    _ = _ := by
        rw [ht]
        exact (Scheme.Modules.nonvanishingLocus_hom_app φ _).trans
          ((Scheme.Modules.nonvanishingLocus_unit _).trans (basicOpen_eq_of_affine (R := A) r))

/-- The global section `χ^u` of `O(D)` given by a character `u ∈ W_Φ(D)`. -/
def divisorSheafCharacterSection {a : Φ.Ray → ℤ} {u : N →+ ℤ} (hu : u ∈ Φ.divisorWeights a) :
    Γ(Φ.divisorSheaf R a, ⊤) :=
  (Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm
    ⟨single u 1, single_mem_supported (R := R) 1 hu⟩

/-- The Laurent polynomial of the character section `χ^u` is the monomial `χ^u`. -/
@[simp]
theorem divisorSheafGlobalSectionsLinearEquiv_divisorSheafCharacterSection {a : Φ.Ray → ℤ}
    {u : N →+ ℤ} (hu : u ∈ Φ.divisorWeights a) :
    Φ.divisorSheafGlobalSectionsLinearEquiv R a (Φ.divisorSheafCharacterSection R hu) =
      ⟨single u 1, single_mem_supported (R := R) 1 hu⟩ :=
  LinearEquiv.apply_symm_apply _ _

variable {Φ}
variable {a : Φ.Ray → ℤ}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Φ.finiteFanScheme R)
    (Φ.divisorSheaf R a)]

/-- **The nonvanishing locus of a character section on a chart.** If `m` is a local Cartier
character on `σ`, then on the affine chart `Spec R[P_σ]` of `σ` the character section `χ^u` of
`O(D)`, for `u ∈ W_Φ(D)`, generates `O(D)` exactly on the basic open set of the monomial
`χ^{u - m}`. -/
theorem preimage_affineChartι_nonvanishingLocus_divisorSheafCharacterSection {u : N →+ ℤ}
    (hu : u ∈ Φ.divisorWeights a) {σ : Φ.cones} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    Φ.affineChartι R σ ⁻¹ᵁ
        (Φ.divisorSheaf R a).nonvanishingLocus (Φ.divisorSheafCharacterSection R hu) =
      PrimeSpectrum.basicOpen (single ⟨u - m, (mem_coneDivisorWeights_iff_sub_mem_dualSemigroup
        hm).1 (Φ.divisorWeights_subset_coneDivisorWeights σ a hu)⟩ (1 : R)) := by
  have hu' := Φ.divisorWeights_subset_coneDivisorWeights σ a hu
  have hres : divisorSectionsRestrict σ a ⟨single u (1 : R), single_mem_supported (R := R) 1 hu⟩ =
      ⟨single u 1, single_mem_supported (R := R) 1 hu'⟩ :=
    Subtype.ext (coe_divisorSectionsRestrict σ _)
  rw [divisorSheafCharacterSection, preimage_affineChartι_nonvanishingLocus R Φ _ hm, hres,
    coneDivisorSectionsCartierEquiv_symm_single hm hu' 1]

/-- **A local Cartier character in `W_Φ(D)` generates `O(D)` on its chart.** If `m ∈ W_Φ(D)`
satisfies the Cartier equations `m v_ρ = -a ρ` on the rays of `σ`, the character section `χ^m`
generates `O(D)` on the whole affine chart of `σ`. -/
theorem opensRange_affineChartι_le_nonvanishingLocus_divisorSheafCharacterSection {σ : Φ.cones}
    {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hmD : m ∈ Φ.divisorWeights a) :
    (Φ.affineChartι R σ).opensRange ≤
      (Φ.divisorSheaf R a).nonvanishingLocus (Φ.divisorSheafCharacterSection R hmD) := by
  have h := preimage_affineChartι_nonvanishingLocus_divisorSheafCharacterSection R hmD hm
  have hone : (single ⟨m - m, (mem_coneDivisorWeights_iff_sub_mem_dualSemigroup hm).1
      (Φ.divisorWeights_subset_coneDivisorWeights σ a hmD)⟩ (1 : R) :
        affineChartRing R Φ.lattice σ.val) = 1 :=
    (congrArg (single · (1 : R)) (Subtype.ext (sub_self m))).trans one_def.symm
  rw [hone, PrimeSpectrum.basicOpen_one] at h
  rintro _ ⟨y, rfl⟩
  exact (Scheme.Hom.mem_preimage _).mp (h.ge (Set.mem_univ y))

/-- **Character sections generate `O(D)`.** If every cone of `Φ` has a local Cartier character
lying in `W_Φ(D)`, the nonvanishing loci of the character sections `χ^u`, `u ∈ W_Φ(D)`, cover the
toric scheme: the sections `χ^u` generate `O(D)`. -/
theorem iSup_nonvanishingLocus_divisorSheafCharacterSection_eq_top
    (h : ∀ σ : Φ.cones, ∃ m ∈ Φ.divisorWeights a,
      ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    ⨆ u : Φ.divisorWeights a, (Φ.divisorSheaf R a).nonvanishingLocus
        (Φ.divisorSheafCharacterSection R u.property) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  obtain ⟨m, hmD, hm⟩ := h σ
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨m, hmD⟩, opensRange_affineChartι_le_nonvanishingLocus_divisorSheafCharacterSection R hm hmD
      ⟨y, rfl⟩⟩

end TauCeti.Toric.Fan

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
import TauCeti.CategoryTheory.Thin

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

For the section `χ^u` of a character `u ∈ W_Φ(D)`
(`TauCeti.Toric.Fan.divisorSheafCharacterSection`) the chart function is the monomial `χ^{u - m}`.
In particular `χ^m` generates `O(D)` on all of `U_σ` when `m ∈ W_Φ(D)`, so the character sections
generate `O(D)` as soon as every cone has a local Cartier character in `W_Φ(D)`, as the vertices
of a lattice polytope are for the divisor of the polytope on its normal fan.

## Main declarations

* `TauCeti.Toric.Fan.restrictAppIso_inv_map_divisorSheafGlobalSectionsLinearEquiv_symm`: on the
  chart of `σ`, the section `g` is the frame `χ^m` multiplied by `χ^{-m} g`.
* `TauCeti.Toric.Fan.preimage_affineChartι_nonvanishingLocus`: on the chart of `σ`, the
  nonvanishing locus of the section `g` is the basic open set of `χ^{-m} g`.
* `TauCeti.Toric.Fan.coneDivisorSectionsCartierEquiv_symm_divisorSectionsRestrict_single`: in the
  frame `χ^m`, the character section `χ^u` has the chart coordinate `χ^{u - m}`.
* `TauCeti.Toric.Fan.preimage_affineChartι_nonvanishingLocus_divisorSheafCharacterSection`: on the
  chart of `σ`, the nonvanishing locus of `χ^u` is the basic open set of `χ^{u - m}`.
* `TauCeti.Toric.Fan.opensRange_affineChartι_le_nonvanishingLocus_divisorSheafCharacterSection`:
  `χ^m` generates `O(D)` on the chart of `σ` when `m ∈ W_Φ(D)`.
* `TauCeti.Toric.Fan.nonvanishingLocus_divisorSheafCharacterSection_eq_opensRange`: `χ^u` generates
  `O(D)` exactly on the chart of `σ` when every cone has a local Cartier character and the rays of
  `σ` are the rays on which `u` satisfies the Cartier equation.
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

/-- **The coordinate of a section of `O(D)` in a Cartier frame.** Let `m` be a local Cartier
character on `σ`, so `m v_ρ = -a ρ` for the rays `ρ` of `σ`. On the affine chart `Spec R[P_σ]` of
`σ`, the global section of `O(D)` given by `g ∈ S_R(D)` is the frame `χ^m` multiplied by the chart
function `χ^{-m} g ∈ R[P_σ]`. -/
theorem restrictAppIso_inv_map_divisorSheafGlobalSectionsLinearEquiv_symm {a : Φ.Ray → ℤ}
    (g : Φ.divisorSections R a) {σ : Φ.cones} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    ((Φ.divisorSheaf R a).restrictAppIso (Φ.affineChartι R σ) ⊤).inv
        ((Φ.divisorSheaf R a).presheaf.map (homOfLE le_top).op
          ((Φ.divisorSheafGlobalSectionsLinearEquiv R a).symm g)) =
      (Φ.divisorSheafChartTrivialization R hm).hom.app ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of (affineChartRing R Φ.lattice σ.val))).inv
          ((coneDivisorSectionsCartierEquiv hm).symm (divisorSectionsRestrict σ a g))) := by
  set A := CommRingCat.of (affineChartRing R Φ.lattice σ.val)
  set r := (coneDivisorSectionsCartierEquiv hm).symm (divisorSectionsRestrict σ a g)
  -- The source of the trivialization is `𝟙_ (Spec A).Modules`, which unfolds to the structure sheaf
  -- `SheafOfModules.unit _`, whose sections are the regular functions; so its component on `⊤`
  -- applies to the function `r` on `Spec A`.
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
  rw [TauCeti.AlgebraicGeometry.tilde_toOpen_self, Functor.map_apply_eq_self] at h1
  simp only [r, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at h1
  -- `tildeSelf` is the identity of the structure sheaf of `Spec A`.
  exact h1.symm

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
  calc ι ⁻¹ᵁ F.nonvanishingLocus s = ι ⁻¹ᵁ (ι ''ᵁ ⊤ ⊓ F.nonvanishingLocus s) := by
        rw [Scheme.Hom.preimage_inf, ι.preimage_image_eq, top_inf_eq]
    _ = (F.restrict ι).nonvanishingLocus
          ((F.restrictAppIso ι ⊤).inv (F.presheaf.map (homOfLE le_top).op s)) := by
        rw [Scheme.Hom.nonvanishingLocus_restrictAppIso_inv, Scheme.Modules.nonvanishingLocus_map]
    _ = _ := by
        rw [Φ.restrictAppIso_inv_map_divisorSheafGlobalSectionsLinearEquiv_symm R g hm]
        -- The source of `φ` is `𝟙_ (Spec A).Modules`, which unfolds to the structure sheaf
        -- `SheafOfModules.unit _`. `nonvanishingLocus_unit` is stated for the latter, so the two
        -- lemmas are chained as terms.
        exact (Scheme.Modules.nonvanishingLocus_hom_app φ _).trans
          ((Scheme.Modules.nonvanishingLocus_unit _).trans (basicOpen_eq_of_affine (R := A) r))

variable {Φ}
variable {a : Φ.Ray → ℤ}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Φ.finiteFanScheme R)
    (Φ.divisorSheaf R a)]

/-- The monomial `χ^{m - m}` of the chart ring `R[P_σ]` is `1`. -/
theorem _root_.TauCeti.Toric.single_sub_self_eq_one (R : Type*) [CommSemiring R]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V} (m : N →+ ℤ) (h : m - m ∈ dualSemigroup hi σ) :
    (single ⟨m - m, h⟩ (1 : R) : affineChartRing R hi σ) = 1 :=
  (congrArg (single · (1 : R)) (Subtype.ext (sub_self m))).trans one_def.symm

omit [Nonempty Φ.cones] in
/-- **The coordinate of a character section in a Cartier frame.** If `m` is a local Cartier
character on `σ`, the monomial section `c χ^u` of `O(D)`, for `u ∈ W_Φ(D)`, has the chart coordinate
`c χ^{u - m}` in the frame `χ^m`. -/
theorem coneDivisorSectionsCartierEquiv_symm_divisorSectionsRestrict_single (R : Type*)
    [CommSemiring R] {u : N →+ ℤ} (hu : u ∈ Φ.divisorWeights a) {σ : Φ.cones} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (c : R) :
    (coneDivisorSectionsCartierEquiv hm).symm
        (divisorSectionsRestrict σ a ⟨single u c, single_mem_supported (R := R) c hu⟩) =
      single ⟨u - m, (mem_coneDivisorWeights_iff_sub_mem_dualSemigroup hm).1
        (Φ.divisorWeights_subset_coneDivisorWeights σ a hu)⟩ c := by
  have hu' := Φ.divisorWeights_subset_coneDivisorWeights σ a hu
  rw [show divisorSectionsRestrict σ a ⟨single u c, single_mem_supported (R := R) c hu⟩ =
      ⟨single u c, single_mem_supported (R := R) c hu'⟩ from
    Subtype.ext (coe_divisorSectionsRestrict σ _),
    coneDivisorSectionsCartierEquiv_symm_single hm hu' c]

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
  rw [(LinearEquiv.eq_symm_apply _).2
      (Φ.divisorSheafGlobalSectionsLinearEquiv_divisorSheafCharacterSection R hu),
    preimage_affineChartι_nonvanishingLocus R Φ _ hm,
    coneDivisorSectionsCartierEquiv_symm_divisorSectionsRestrict_single R hu hm 1]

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
  rw [single_sub_self_eq_one, PrimeSpectrum.basicOpen_one] at h
  rintro _ ⟨y, rfl⟩
  exact (Scheme.Hom.mem_preimage _).mp (h.ge (Set.mem_univ y))

/-- **The locus where a character generates `O(D)`.** Suppose that every cone has a local Cartier
character, and let `u ∈ W_Φ(D)`. If the rays of the cone `σ` are exactly the rays `ρ` with
`u v_ρ = -a ρ`, then the character section `χ^u` generates `O(D)` exactly on the affine chart of
`σ`. -/
theorem nonvanishingLocus_divisorSheafCharacterSection_eq_opensRange
    (hD : ∀ τ : Φ.cones, ∃ m : N →+ ℤ,
      ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → m ρ.primitiveGenerator = -a ρ)
    {u : N →+ ℤ} (hu : u ∈ Φ.divisorWeights a) {σ : Φ.cones}
    (hσ : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ ↔ u ρ.primitiveGenerator = -a ρ) :
    (Φ.divisorSheaf R a).nonvanishingLocus (Φ.divisorSheafCharacterSection R hu) =
      (Φ.affineChartι R σ).opensRange := by
  refine le_antisymm (fun x hx ↦ ?_)
    (opensRange_affineChartι_le_nonvanishingLocus_divisorSheafCharacterSection R
      (fun ρ ↦ (hσ ρ).1) hu)
  obtain ⟨τ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  obtain ⟨m, hm⟩ := hD τ
  -- On the chart of `τ`, the locus is the chart of the face of `τ` exposed by `u - m`.
  have hy : y ∈ Φ.affineChartι R τ ⁻¹ᵁ
      (Φ.divisorSheaf R a).nonvanishingLocus (Φ.divisorSheafCharacterSection R hu) :=
    (Scheme.Hom.mem_preimage _).mpr hx
  rw [preimage_affineChartι_nonvanishingLocus_divisorSheafCharacterSection R hu hm] at hy
  set p : dualSemigroup Φ.lattice τ.val := ⟨u - m, _⟩
  have hface := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice p.val).1 p.property)
  let δ : Φ.cones := ⟨_, Φ.mem_of_isFaceOf τ.property hface⟩
  obtain ⟨z, rfl⟩ := (range_faceAffineChartMap R Φ.lattice (Φ.isToricCone τ.property).fg hface p
    rfl).ge hy
  -- The rays of that face satisfy the Cartier equation for `u`, so the face lies in `σ`.
  have hδσ : δ ≤ σ := (Φ.le_iff_forall_ray_le).2 fun ρ hρ ↦ (hσ ρ).2 <| by
    have h : Φ.lattice.realCharacter p.val (i ρ.primitiveGenerator) = 0 :=
      LinearMap.mem_ker.1 (hρ ρ.primitiveGenerator_mem).2
    rw [IsIntegralLattice.realCharacter_apply, Int.cast_eq_zero] at h
    exact (sub_eq_zero.1 h).trans (hm ρ (hρ.trans hface.le))
  refine ⟨faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property δ.property hδσ) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    faceAffineChartMap_comp_affineChartι R (τ := δ) (σ := σ),
    faceAffineChartMap_comp_affineChartι R (τ := δ) (σ := τ)]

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

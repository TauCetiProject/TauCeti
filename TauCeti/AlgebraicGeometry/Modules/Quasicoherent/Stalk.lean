/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Stalks of quasi-coherent modules

For a point `x` of an affine open `U` of a scheme `X`, the stalk `M_x` of a quasi-coherent
`𝒪_X`-module `M` is the localization of the sections `Γ(M, U)` at the prime ideal of `Γ(X, U)`
corresponding to `x`, through the germ map (Hartshorne, Proposition II.5.1(b)). Equivalently, the
germ map exhibits `M_x` as the base change `𝒪_{X,x} ⊗_{Γ(X, U)} Γ(M, U)`, since the local ring
`𝒪_{X,x}` is itself that localization of `Γ(X, U)` (Mathlib's
`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`).

This is the affine computation of the stalks of a quasi-coherent module, and so of its fibres
`M_x ⊗ κ(x)` at points.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isLocalizedModule_germₗ`: for quasi-coherent `M` and affine
  `U`, the germ map `Γ(M, U) → M_x` (`AlgebraicGeometry.Scheme.Modules.germₗ`) is the
  localization at the prime ideal of `x`;
* `AlgebraicGeometry.Scheme.Modules.isBaseChange_germₗ`: equivalently, it is the base change along
  `Γ(X, U) ⟶ 𝒪_{X,x}`.
* `AlgebraicGeometry.Scheme.Modules.finite_stalk`: every stalk of a quasi-coherent finite-type
  `𝒪_X`-module is finite over `𝒪_{X,x}`.
* `AlgebraicGeometry.Scheme.Modules.isLocalization_stalk_and_isLocalizedModule_germₗ_fromSpec`:
  for an affine open `U` and a prime `p` of `Γ(X, U)`, identifies the stalk `𝒪_{X,y}` and germ map
  `Γ(M, U) → M_y` at `y = hU.fromSpec p` with localizations at `p`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.1(b) and Lemma II.5.3.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

section Affine

variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (x : U)

/-- **Stalks of quasi-coherent modules are localizations.** For a quasi-coherent `𝒪_X`-module `M`
and a point `x` of an affine open `U`, the germ map `Γ(M, U) → M_x` is the localization at the
prime ideal of `Γ(X, U)` corresponding to `x`. -/
theorem isLocalizedModule_germₗ [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    IsLocalizedModule (hU.primeIdealOf x).asIdeal.primeCompl (M.germₗ x) where
  map_units s := by
    have := hU.isLocalization_stalk x
    -- `M_x` is an `𝒪_{X,x}`-module, and `𝒪_{X,x}` is the localization of `Γ(X, U)` at `x`.
    exact (isLocalizedModule_id (hU.primeIdealOf x).asIdeal.primeCompl (M.presheaf.stalk x)
      (X.presheaf.stalk x)).map_units s
  surj y := by
    obtain ⟨V, hxV, m, rfl⟩ := M.presheaf.exists_germ_eq y
    obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ x.property
    -- The powers of `f` avoid the prime ideal of `x`, since `x ∈ D(f)`.
    have hf : Submonoid.powers f ≤ (hU.primeIdealOf x).asIdeal.primeCompl := Submonoid.powers_le.2
      (Ideal.mem_primeCompl_iff.2 ((hU.mem_basicOpen_iff_notMem_primeIdealOf x f).1 hxf))
    have := M.isLocalizedModule_basicOpenRestrict hU f
    obtain ⟨⟨a, c⟩, hac⟩ := IsLocalizedModule.surj (Submonoid.powers f) (M.basicOpenRestrict f)
      (M.presheaf.map (homOfLE hfV).op m)
    refine ⟨⟨a, ⟨c, hf c.property⟩⟩, ?_⟩
    -- Take germs at `x` of the equation `c • m|_{D(f)} = a|_{D(f)}` over `D(f)`.
    have h := congrArg (M.presheaf.germ (X.basicOpen f) x hxf) hac
    rw [basicOpenRestrict_apply, M.presheaf.germ_res_apply, Submonoid.smul_def,
      basicOpen_smul_def, M.germ_smul, M.presheaf.germ_res_apply,
      X.presheaf.germ_res_apply] at h
    rw [germₗ_apply, Submonoid.smul_def, section_smul_stalk_def]
    exact h
  exists_of_eq {a b} h := by
    rw [germₗ_apply, germₗ_apply] at h
    obtain ⟨W, hxW, iU, iU', hab⟩ := M.presheaf.germ_eq x x.property x.property a b h
    obtain ⟨f, hfW, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ x.property
    -- The powers of `f` avoid the prime ideal of `x`, since `x ∈ D(f)`.
    have hf : Submonoid.powers f ≤ (hU.primeIdealOf x).asIdeal.primeCompl := Submonoid.powers_le.2
      (Ideal.mem_primeCompl_iff.2 ((hU.mem_basicOpen_iff_notMem_primeIdealOf x f).1 hxf))
    have := M.isLocalizedModule_basicOpenRestrict hU f
    -- Restriction to `D(f)` factors through the neighbourhood `W` where `a` and `b` agree.
    have hres (i : W ⟶ U) (m : Γ(M, U)) :
        M.basicOpenRestrict f m = M.presheaf.map (homOfLE hfW).op (M.presheaf.map i.op m) := by
      rw [basicOpenRestrict_apply, ← M.presheaf.map_comp_apply, ← op_comp,
        Subsingleton.elim (homOfLE hfW ≫ i) (homOfLE (X.basicOpen_le f))]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f)
      (f := M.basicOpenRestrict f) (x₁ := a) (x₂ := b) (by rw [hres iU, hres iU', hab])
    exact ⟨⟨c, hf c.property⟩, hc⟩

/-- **Stalks of quasi-coherent modules by base change.** For a quasi-coherent `𝒪_X`-module `M`
and a point `x` of an affine open `U`, the germ map `Γ(M, U) → M_x` exhibits `M_x` as the base
change `𝒪_{X,x} ⊗_{Γ(X, U)} Γ(M, U)`. -/
theorem isBaseChange_germₗ [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    IsBaseChange (X.presheaf.stalk x) (M.germₗ x) :=
  have := hU.isLocalization_stalk x
  have := M.isLocalizedModule_germₗ x hU
  IsLocalizedModule.isBaseChange (hU.primeIdealOf x).asIdeal.primeCompl _ _

end Affine

/-- Every stalk of a quasi-coherent finite-type `𝒪_X`-module is finite over `𝒪_{X,x}`. -/
theorem finite_stalk {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (x : X) : Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have := M.finite_sections_of_isAffineOpen U hU; let x' : U := ⟨x, hxU⟩
  let := X.presheaf.algebra_section_stalk x'; let := M.moduleSectionStalk x'
  let := M.isScalarTower_sectionStalk x'; have := hU.isLocalization_stalk x'
  have := M.isLocalizedModule_germₗ x' hU
  exact Module.Finite.of_isLocalizedModule (hU.primeIdealOf x').asIdeal.primeCompl (M.germₗ x')

/-- For an affine open `U` and a prime `p` of `Γ(X, U)`, at the image point
`y = hU.fromSpec p ∈ U` the stalk `𝒪_{X,y}` is the localization at `p` and the germ map
`Γ(M, U) → M_y` of a quasi-coherent `𝒪_X`-module `M` is the localization of `Γ(M, U)` at `p`. -/
theorem isLocalization_stalk_and_isLocalizedModule_germₗ_fromSpec {X : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) (M : X.Modules) [M.IsQuasicoherent]
    (p : PrimeSpectrum Γ(X, U)) :
    let y : U := ⟨hU.fromSpec p, hU.range_fromSpec.le ⟨p, rfl⟩⟩
    letI := X.presheaf.algebra_section_stalk y
    letI := M.moduleSectionStalk y
    letI := M.isScalarTower_sectionStalk y
    IsLocalization.AtPrime (X.presheaf.stalk y.val) p.asIdeal ∧
      IsLocalizedModule p.asIdeal.primeCompl (M.germₗ y) := by
  intro y
  have hp : hU.primeIdealOf y = p :=
    PrimeSpectrum.ext (congrArg PrimeSpectrum.asIdeal
      (hU.isOpenImmersion_fromSpec.base_open.injective (hU.fromSpec_primeIdealOf y)))
  exact hp ▸ ⟨hU.isLocalization_stalk y, M.isLocalizedModule_germₗ y hU⟩

end AlgebraicGeometry.Scheme.Modules

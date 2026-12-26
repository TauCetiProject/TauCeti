/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Exact
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# The Koszul complex of a surjection from a vector bundle to the structure sheaf

Let `M` be a vector bundle on a scheme `X` and `φ : M ⟶ 𝒪_X` an epimorphism. The Koszul complex

`⋯ ⟶ ⋀² M ⟶ M ⟶ 𝒪_X ⟶ 0`

is exact (`SheafOfModules.acyclic_koszulComplex_iff`), so it breaks up into short exact sequences
`0 ⟶ Zₙ₊₁ ⟶ ⋀ⁿ⁺¹ M ⟶ Zₙ ⟶ 0` of its cycles, with `Z₀ ≅ 𝒪_X`. Every `Zₙ` is again a vector bundle,
as the kernel of a surjection of vector bundles. Consequently these sequences stay exact after
tensoring with an arbitrary `𝒪_X`-module `G`. This is the form in which the Koszul complex is used
to shift cohomological degrees of `G`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.koszulComplex`: the Koszul complex, as a complex in
  `X.Modules`;
* `AlgebraicGeometry.Scheme.Modules.shortExact_cycles_koszulComplex`: the short exact sequences of
  cycles;
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_cycles_koszulComplex`: the cycles are
  vector bundles;
* `AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft_cycles_koszulComplex`: the sequences
  stay short exact after tensoring with any module.

## References

* [The Stacks Project, Tag 0626](https://stacks.math.columbia.edu/tag/0626), for the exactness of
  the Koszul complex of a surjection.
-/

public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {M : X.Modules} (φ : M ⟶ 𝟙_ X.Modules)

/-- The Koszul complex `⋯ ⟶ ⋀² M ⟶ M ⟶ 𝒪_X` of a morphism `φ : M ⟶ 𝒪_X`, as a complex in
`X.Modules`. -/
abbrev koszulComplex : ChainComplex X.Modules ℕ :=
  SheafOfModules.koszulComplex (R := X.sheaf) φ

/-- The degree-zero cycles of the Koszul complex are the structure sheaf. -/
def cyclesKoszulComplexZeroIso : (koszulComplex φ).cycles 0 ≅ 𝟙_ X.Modules :=
  (koszulComplex φ).iCyclesIso 0 0 (by simp) (by simp) ≪≫
    (SheafOfModules.exteriorPowerZeroIso X.sheaf).app M

variable [Epi φ]

/-- For an epimorphism `φ : M ⟶ 𝒪_X`, the Koszul complex breaks up into the short exact sequences
`0 ⟶ Zₙ₊₁ ⟶ ⋀ⁿ⁺¹ M ⟶ Zₙ ⟶ 0` of its cycles. -/
theorem shortExact_cycles_koszulComplex (n : ℕ) :
    (ShortComplex.mk ((koszulComplex φ).iCycles (n + 1)) ((koszulComplex φ).toCycles (n + 1) n)
      ((koszulComplex φ).iCycles_toCycles (n + 1) n)).ShortExact :=
  (koszulComplex φ).shortExact_mk_iCycles_toCycles (n + 1) n (by simp)
    ((SheafOfModules.acyclic_koszulComplex_iff (R := X.sheaf) φ).2 ‹_› n)

/-- The cycles of the Koszul complex of a surjection from a vector bundle to the structure sheaf are
vector bundles. -/
theorem isFiniteLocallyFree_cycles_koszulComplex (hM : isFiniteLocallyFree X M) (n : ℕ) :
    isFiniteLocallyFree X ((koszulComplex φ).cycles n) := by
  -- The terms of the complex are the exterior powers of `M` by definition.
  have hX (n : ℕ) : isFiniteLocallyFree X ((koszulComplex φ).X n) :=
    SheafOfModules.isFiniteLocallyFree_exteriorPower (R := X.sheaf) M n hM
  induction n with
  | zero =>
    exact (isFiniteLocallyFree X).prop_of_iso
      ((koszulComplex φ).iCyclesIso 0 0 (by simp) (by simp)).symm (hX 0)
  | succ n ih => exact (shortExact_cycles_koszulComplex φ n).isFiniteLocallyFree_X₁ (hX _) ih

/-- The short exact sequences of cycles of the Koszul complex of a surjection from a vector bundle
to the structure sheaf stay short exact after tensoring with any module `G`. -/
theorem shortExact_map_tensorLeft_cycles_koszulComplex (hM : isFiniteLocallyFree X M)
    (G : X.Modules) (n : ℕ) :
    ((ShortComplex.mk ((koszulComplex φ).iCycles (n + 1)) ((koszulComplex φ).toCycles (n + 1) n)
      ((koszulComplex φ).iCycles_toCycles (n + 1) n)).map (tensorLeft G)).ShortExact :=
  shortExact_map_tensorLeft_of_isFiniteLocallyFree_X₃ G (shortExact_cycles_koszulComplex φ n)
    (isFiniteLocallyFree_cycles_koszulComplex φ hM n)

end AlgebraicGeometry.Scheme.Modules

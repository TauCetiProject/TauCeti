/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Adjunction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.PlaneCurve
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# The dualizing sheaf of a hypersurface in projective space

Let `ℙ = Proj (Sym M)` be the projective space of a free module `M` of rank `n + 1` over a ring
`R`, and let `X ⊆ ℙ` be an effective Cartier divisor of degree `d`, that is, whose ideal sheaf has
the class of `𝒪(-d)`. The relative dualizing sheaf of `X` computed in this embedding is the
adjunction line `ω = det Ω_{ℙ/R}|_X ⊗ (I/I²)^∨`
(`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundle`). Since `det Ω_{ℙ/R}` is
`𝒪(-n-1)` and `(I/I²)^∨` is `𝒪(d)|_X`, it is `𝒪(d-n-1)|_X`. No smoothness of `X` is assumed.

For a plane curve of degree `d` over a field, which may be singular, reducible or nonreduced, this
gives `ω = 𝒪(d-3)|_X`, of degree `d(d-3)`, which equals `2pₐ - 2` when `d > 0`. A hypersurface of
degree `n + 1` in `ℙⁿ`, for instance a plane cubic, has trivial `ω`.

## Main declarations

* `Module.Basis.lineBundleClassMk_adjunctionLineBundle_subscheme_proj`: `ω = 𝒪(d-n-1)|_X` for a
  hypersurface of degree `d` in `ℙⁿ`.
* `Module.Basis.lineBundleClassMk_adjunctionLineBundle_zeroIdealSheaf_twistingSheaf`: the same for
  the zero scheme of a nonzero section of `𝒪(d)`.
* `Module.Basis.nonempty_adjunctionLineBundle_iso_unit_of_degree_eq`: `ω ≅ 𝒪` for a hypersurface of
  degree `n + 1` in `ℙⁿ`.

In the namespace `TauCeti.SymmetricAlgebra`:

* `eulerDegree_adjunctionLineBundle_projectivePlane`: `deg ω = d(d-3)` for a plane curve of
  degree `d`.
* `eulerDegree_adjunctionLineBundle_eq_two_mul_genus_sub_two_projectivePlane`: `deg ω = 2pₐ - 2`
  for a plane curve of degree `d > 0`.
* `nonempty_adjunctionLineBundle_iso_unit_of_cubic`: `ω ≅ 𝒪` for a plane cubic.

## References

* [The Stacks Project, Lemma 48.29.2](https://stacks.math.columbia.edu/tag/0E9Z).
* R. Hartshorne, *Algebraic Geometry*, Example II.8.20.1 (the canonical sheaf of `ℙⁿ` is
  `𝒪(-n-1)`).
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open Module (finrank)

universe u

namespace Module.Basis

open TauCeti.SymmetricAlgebra

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

local notation "𝒮" => homogeneousSubmodule R M

/-- **The dualizing sheaf of a hypersurface.** Let `X = V(I)` be an effective Cartier divisor on
the projective space `Proj (Sym M)` of a free module `M` of rank `n + 1` over `R`, whose ideal
sheaf has the class of `𝒪(-d)`. Then the adjunction line of `X` has the class of the restriction of
`𝒪(d - (n + 1))`. No smoothness or flatness of `X` over `R` is assumed. -/
theorem lineBundleClassMk_adjunctionLineBundle_subscheme_proj {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) R M) {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier)
    {d : ℤ} (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) :
    LineBundleClass.mk (hI.isRegularImmersion_subschemeι.adjunctionLineBundle R) =
      LineBundleClass.pullback I.subschemeι
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 (d - (n + 1)), inferInstance⟩) := by
  rw [hI.mk_adjunctionLineBundle R, b.lineBundleClassMk_det_relativeDifferentials_proj, hd,
    lineBundleClass_twistingSheaf_eq_zpow R M (-((n : ℤ) + 1)),
    lineBundleClass_twistingSheaf_eq_zpow R M (d - (n + 1)), ← zpow_neg, ← zpow_add]
  congr 2
  ring

/-- **The dualizing sheaf of the zero scheme of a form.** Over a domain `R`, the adjunction line of
the zero scheme `X` of a nonzero global section of `𝒪(d)` on the projective space `Proj (Sym M)` of
a free module `M` of rank `n + 1` has the class of the restriction of `𝒪(d - (n + 1))` to `X`. -/
theorem lineBundleClassMk_adjunctionLineBundle_zeroIdealSheaf_twistingSheaf [IsDomain R] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) R M) [Nontrivial M] {d : ℤ} {s : Γ(Proj.twistingSheaf 𝒮 d, ⊤)}
    (hs : s ≠ 0) :
    LineBundleClass.mk
        ((InvertibleSheaf.isEffectiveCartier_zeroIdealSheaf ⟨Proj.twistingSheaf 𝒮 d, inferInstance⟩
          hs).isRegularImmersion_subschemeι.adjunctionLineBundle R) =
      LineBundleClass.pullback
        (InvertibleSheaf.zeroIdealSheaf ⟨Proj.twistingSheaf 𝒮 d, inferInstance⟩ s).subschemeι
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 (d - (n + 1)), inferInstance⟩) :=
  b.lineBundleClassMk_adjunctionLineBundle_subscheme_proj _ <| by
    rw [InvertibleSheaf.mk_toInvertibleSheaf_zeroIdealSheaf _ hs,
      lineBundleClass_twistingSheaf_eq_zpow R M d, zpow_neg]

/-- **The dualizing sheaf of a hypersurface of degree `n + 1` in `ℙⁿ` is trivial.** Let `X = V(I)`
be an effective Cartier divisor on the projective space `Proj (Sym M)` of a free module `M` of rank
`n + 1` over `R`, whose ideal sheaf has the class of `𝒪(-(n + 1))`. Then the adjunction line of `X`
is isomorphic to `𝒪_X`. No smoothness or flatness of `X` over `R` is assumed. -/
theorem nonempty_adjunctionLineBundle_iso_unit_of_degree_eq {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) R M) {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier)
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-((n : ℤ) + 1))) :
    Nonempty ((hI.isRegularImmersion_subschemeι.adjunctionLineBundle R).obj ≅
      𝟙_ I.subscheme.Modules) := by
  rw [← LineBundleClass.mk_eq_one_iff,
    b.lineBundleClassMk_adjunctionLineBundle_subscheme_proj hI hd,
    lineBundleClass_twistingSheaf_eq_zpow R M, sub_self, zpow_zero, LineBundleClass.pullback_one]

end Module.Basis

namespace TauCeti.SymmetricAlgebra

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

local notation "𝒮" => homogeneousSubmodule k V

/-- **The degree of the dualizing sheaf of a plane curve.** The adjunction line of a plane curve of
degree `d` over a field has degree `d(d - 3)`. The curve may be singular, reducible or
nonreduced. -/
theorem eulerDegree_adjunctionLineBundle_projectivePlane (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) :
    (hI.isRegularImmersion_subschemeι.adjunctionLineBundle k).eulerDegree k = d * (d - 3) := by
  rw [← LineBundleClass.eulerDegree_mk,
    (Module.finBasisOfFinrankEq k V hV).lineBundleClassMk_adjunctionLineBundle_subscheme_proj hI hd,
    lineBundleClass_twistingSheaf_eq_zpow k V,
    eulerDegree_pullback_zpow_twistingSheaf_one_projectivePlane hV hI hd]
  push_cast
  ring

/-- The adjunction line of a plane curve of degree `d > 0` over a field has degree `2pₐ - 2`, for
the arithmetic genus `pₐ` of the curve. The curve may be singular, reducible or nonreduced. -/
theorem eulerDegree_adjunctionLineBundle_eq_two_mul_genus_sub_two_projectivePlane
    (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d))
    (hd₀ : 0 < d) :
    (hI.isRegularImmersion_subschemeι.adjunctionLineBundle k).eulerDegree k =
      2 * (I.subscheme.genus k : ℤ) - 2 := by
  rw [eulerDegree_adjunctionLineBundle_projectivePlane hV hI hd,
    two_mul_genus_subscheme_projectivePlane hV hI hd hd₀]
  ring

/-- **The dualizing sheaf of a plane cubic is trivial.** The cubic may be singular, for instance
nodal or cuspidal, reducible or nonreduced. -/
theorem nonempty_adjunctionLineBundle_iso_unit_of_cubic (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier)
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-3 : ℤ)) :
    Nonempty ((hI.isRegularImmersion_subschemeι.adjunctionLineBundle k).obj ≅
      𝟙_ I.subscheme.Modules) :=
  (Module.finBasisOfFinrankEq k V hV).nonempty_adjunctionLineBundle_iso_unit_of_degree_eq hI
    (by simpa using hd)

end TauCeti.SymmetricAlgebra

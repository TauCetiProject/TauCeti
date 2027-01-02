/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.EulerCharacteristic

/-!
# Euler characteristics and homomorphisms of abelian varieties

For a homomorphism `f : A ⟶ B` of abelian varieties over a field with `dim B ≤ dim A`,
`χ(A, f^* M) = deg f · χ(B, M)` for every coherent `𝒪_B`-module `M`, where `deg f = 0` if `f` is not
an isogeny.

For an isogeny this is the formula for isogenies of group schemes. If `f` is not an isogeny, then it
is not finite, and by Poincaré reducibility there is an isogeny `e` of `A` of degree different from
one with `f ∘ e = f`. Hence `χ(A, f^* M) = χ(A, e^* f^* M) = deg e · χ(A, f^* M)`, so that
`χ(A, f^* M) = 0`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.twistedEulerChar_pullback_toSchemeHom`:
  `χ(A, f^* M) = deg f · χ(B, M)`, with the case `M = 𝒪_B`
  `TauCeti.AlgebraicGeometry.AbelianVariety.twistedEulerChar_trivial_pullback_toSchemeHom`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.twistedEulerChar_pullback_toSchemeHom_of_not_isFinite`:
  `χ(A, f^* M) = 0` if `f` is not finite, without the hypothesis on the dimensions.
* `TauCeti.AlgebraicGeometry.AbelianVariety.lengthEulerChar_trivial_eq_zero`: `χ(A, 𝒪_A) = 0` if
  `dim A > 0`.

## References

* D. Mumford, *Abelian Varieties*, §12, Theorem 2 for isogenies, and §19, Theorem 1 for Poincaré
  reducibility.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass Scheme.Modules

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- The case of an isogeny of `twistedEulerChar_pullback_toSchemeHom`. -/
private theorem IsIsogeny.twistedEulerChar_pullback {f : A ⟶ B} (hf : IsIsogeny f)
    (M : B.toScheme.Modules) [M.IsFinitePresentation] (c : LineBundleClass B.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    twistedEulerChar K ((Scheme.Modules.pullback (Hom.toSchemeHom f)).obj M)
        (LineBundleClass.pullback (Hom.toSchemeHom f) c) =
      deg f * twistedEulerChar K M c :=
  -- The schemes of `A` and `B`, their structure morphisms and `Hom.toSchemeHom f` are by definition
  -- those of the underlying group schemes and of `(CommGrp.forget₂Grp _).map f.hom`. The instances
  -- on `B` are passed by hand because instance search does not see through the forgetful functor.
  @GroupScheme.IsogenyOfDegree.twistedEulerChar_pullback _ _ _ _ _ _ hf.isogenyOfDegree_deg
    B.isProper M ‹_› c

/-- For a homomorphism `f : A ⟶ B` of abelian varieties that is not finite,
`χ(A, f^* (M ⊗ c)) = 0` for every coherent `𝒪_B`-module `M` and every line-bundle class `c` on `B`,
whatever the dimensions of `A` and `B`. -/
theorem twistedEulerChar_pullback_toSchemeHom_of_not_isFinite (f : A ⟶ B)
    (hf : ¬ IsFinite (Hom.toSchemeHom f)) (M : B.toScheme.Modules) [M.IsFinitePresentation]
    (c : LineBundleClass B.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    twistedEulerChar K ((Scheme.Modules.pullback (Hom.toSchemeHom f)).obj M)
        (LineBundleClass.pullback (Hom.toSchemeHom f) c) = 0 := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  dsimp only
  -- Compare the Euler characteristics of `f^* M` and of `e^* f^* M ≅ f^* M` for an isogeny `e` of
  -- degree different from one with `f ∘ e = f`.
  obtain ⟨e, he, hdeg, hef⟩ := exists_isIsogeny_deg_ne_one_comp_eq_self f hf
  replace hef : Hom.toSchemeHom e ≫ Hom.toSchemeHom f = Hom.toSchemeHom f := by
    rw [← Hom.toSchemeHom_comp, hef]
  have h := he.twistedEulerChar_pullback ((Scheme.Modules.pullback (Hom.toSchemeHom f)).obj M)
    (LineBundleClass.pullback (Hom.toSchemeHom f) c)
  dsimp only at h
  -- `pullbackComp` is stated for the composite functor, which is evaluated by definition.
  let i : (Scheme.Modules.pullback (Hom.toSchemeHom e)).obj
      ((Scheme.Modules.pullback (Hom.toSchemeHom f)).obj M) ≅
        (Scheme.Modules.pullback (Hom.toSchemeHom e ≫ Hom.toSchemeHom f)).obj M :=
    (Scheme.Modules.pullbackComp _ _).app M
  rw [LineBundleClass.pullback_comp, twistedEulerChar_congr i, hef] at h
  by_contra h₀
  exact hdeg (by exact_mod_cast (mul_eq_right₀ h₀).mp h.symm)

/-- **Euler characteristics and homomorphisms.** For a homomorphism `f : A ⟶ B` of abelian varieties
with `dim B ≤ dim A`, `χ(A, f^* (M ⊗ c)) = deg f · χ(B, M ⊗ c)` for every coherent `𝒪_B`-module `M`
and every line-bundle class `c` on `B`. If `f` is not an isogeny, both sides vanish. The hypothesis
on the dimensions is needed: for `f : 0 ⟶ B` with `B` of positive dimension and `M = 𝒪_B`, the left
side is one and `deg f = 0`. -/
theorem twistedEulerChar_pullback_toSchemeHom (f : A ⟶ B) (hdim : B.dim ≤ A.dim)
    (M : B.toScheme.Modules) [M.IsFinitePresentation] (c : LineBundleClass B.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    twistedEulerChar K ((Scheme.Modules.pullback (Hom.toSchemeHom f)).obj M)
        (LineBundleClass.pullback (Hom.toSchemeHom f) c) =
      deg f * twistedEulerChar K M c := by
  dsimp only
  by_cases hf : IsIsogeny f
  · exact hf.twistedEulerChar_pullback M c
  rw [(deg_eq_zero_iff f).mpr hf, Nat.cast_zero, zero_mul]
  exact twistedEulerChar_pullback_toSchemeHom_of_not_isFinite f
    (fun _ ↦ hf (isIsogeny_of_isFinite f hdim)) M c

/-- The case `M = 𝒪_B` of `twistedEulerChar_pullback_toSchemeHom`: for a homomorphism `f : A ⟶ B` of
abelian varieties with `dim B ≤ dim A`, `χ(A, f^* c) = deg f · χ(B, c)` for every line-bundle class
`c` on `B`. -/
theorem twistedEulerChar_trivial_pullback_toSchemeHom (f : A ⟶ B) (hdim : B.dim ≤ A.dim)
    (c : LineBundleClass B.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj
        (LineBundleClass.pullback (Hom.toSchemeHom f) c) =
      deg f * twistedEulerChar K (InvertibleSheaf.trivial B.toScheme).obj c := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  dsimp only
  rw [← twistedEulerChar_congr (InvertibleSheaf.pullbackTrivialObjIso (Hom.toSchemeHom f)),
    twistedEulerChar_pullback_toSchemeHom f hdim]

/-- The structure sheaf of a positive-dimensional abelian variety has Euler characteristic zero. -/
theorem lengthEulerChar_trivial_eq_zero (A : AbelianVariety K) (hA : A.dim ≠ 0) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    lengthEulerChar K (InvertibleSheaf.trivial A.toScheme).obj = 0 := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  dsimp only
  have h := twistedEulerChar_trivial_pullback_toSchemeHom (1 : A ⟶ A) le_rfl 1
  dsimp only at h
  rwa [(deg_eq_zero_iff _).mpr (not_isIsogeny_one hA), Nat.cast_zero, zero_mul,
    LineBundleClass.pullback_one, twistedEulerChar_one] at h

end TauCeti.AlgebraicGeometry.AbelianVariety

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections

/-!
# Flatness of the sections over the nonvanishing locus of a section of a line bundle

Let `L` be an invertible sheaf on a scheme `X`, let `s` be a section of `L` over a quasi-compact
quasi-separated open `U`, with nonvanishing locus `X_s`, and let `F` be a quasi-coherent
`𝒪_X`-module. The module `Γ(X_s, F)` is the colimit of the modules `Γ(U, F ⊗ Lⁿ)` along
`t ↦ t ⊗ s` (Hartshorne, Lemma II.5.14), and a filtered colimit of flat modules is flat. So, for a
ring `A` with a homomorphism `A → Γ(U, 𝒪_X)`: if `Γ(U, F ⊗ Lⁿ)` is flat over `A` for infinitely
many `n`, then `Γ(X_s, F)` is flat over `A`.

This is the step from (ii) to (i) in the proof of Hartshorne, Theorem III.9.9: for a projective
scheme `X` over `A` and `L = 𝒪(1)`, a coherent sheaf `F` is flat over `A` as soon as the modules
`Γ(X, F(n))` are flat for all large `n`, since the standard opens `X_s` are affine and cover `X`.
The statement here is for one section of an arbitrary invertible sheaf, `X_s` need not be affine,
and flatness is asked for infinitely many `n` only.

The colimit is not constructed. The proof is by the equational criterion for flatness: a relation
`∑ aᵢ xᵢ = 0` among sections `xᵢ` of `F` over `X_s`, with coefficients in `A`, lifts for every
large `n` to a relation `∑ aᵢ yᵢ = 0` among sections `yᵢ` of `F ⊗ Lⁿ` over `U` restricting to
`xᵢ ⊗ sⁿ` (`AlgebraicGeometry.Scheme.Modules.eventually_exists_sum_smul_eq_zero`, in
`TauCeti/AlgebraicGeometry/LineBundle/Twisted/Sections.lean`). For an `n` with `Γ(U, F ⊗ Lⁿ)`
flat the lifted relation is trivial, and since `t ↦ t ⊗ sⁿ` is bijective over `X_s`, so is the
given one.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flat_sections_nonvanishingLocus`: `Γ(X_s, F)` is flat over `A`
  if `Γ(U, F ⊗ Lⁿ)` is for infinitely many `n`.
* `AlgebraicGeometry.Scheme.Modules.flat_comp_map_nonvanishingLocus`: the case `F = 𝒪_X`: the
  ring homomorphism `A → Γ(X_s, 𝒪_X)` is flat if `Γ(U, Lⁿ)` is flat over `A` for infinitely
  many `n`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Lemma II.5.14 and the proof of
  Theorem III.9.9.
* [The Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW).
* [The Stacks Project, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace TauCeti

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) {L : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- **Sections over the nonvanishing locus are flat over the base when the sections of the twists
are.** Let `F` be quasi-coherent and `L` invertible on a scheme `X`, let `s` be a section of `L`
over a quasi-compact quasi-separated open `U`, with nonvanishing locus `X_s`, and let
`φ : A → Γ(U, 𝒪_X)` be a ring homomorphism. If the `A`-module `Γ(U, F ⊗ Lⁿ)` is flat for
infinitely many `n`, then the `A`-module `Γ(X_s, F)` is flat. Here `A` acts on sections over `U`
through `φ` and on sections over `X_s` through `φ` followed by restriction. -/
theorem flat_sections_nonvanishingLocus [F.IsQuasicoherent] {A : Type*} [CommRing A]
    {U : X.Opens} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))
    (s : Γ(L, U)) (φ : A →+* Γ(X, U))
    (hflat : ∃ᶠ n in Filter.atTop,
      letI := Module.compHom Γ(F ⊗ tensorPow L n, U) φ
      Module.Flat A Γ(F ⊗ tensorPow L n, U)) :
    letI := Module.compHom Γ(F, L.nonvanishingLocus s)
      ((X.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op).hom.comp φ)
    Module.Flat A Γ(F, L.nonvanishingLocus s) := by
  let := Module.compHom Γ(F, L.nonvanishingLocus s)
    ((X.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op).hom.comp φ)
  refine Module.Flat.of_forall_isTrivialRelation fun {l a x} h ↦ ?_
  -- A relation among sections over the nonvanishing locus lifts to sections of every large twist
  -- over `U`, so of one with flat sections. By definition of `Module.compHom`, `a i` acts on a
  -- section over the nonvanishing locus as the restriction of `φ (a i)`, and on a section over
  -- `U` as `φ (a i)`.
  obtain ⟨n, ⟨y, hy, hyx⟩, hn⟩ := ((eventually_exists_sum_smul_eq_zero F hU hU' s
    (fun i ↦ φ (a i)) x h).and_frequently hflat).exists
  let := Module.compHom Γ(F ⊗ tensorPow L n, U) φ
  have := hn
  -- There it is trivial, by flatness.
  obtain ⟨k, b, z, hz, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) hy
  -- Over the nonvanishing locus, every section of `F ⊗ Lⁿ` is `w ⊗ sⁿ` for a unique `w`.
  have he : L.nonvanishingLocus s ≤ L.nonvanishingLocus
      (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  have hbij := bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus F _ he n
  choose w hw using fun j ↦ hbij.2
    ((F ⊗ tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op (z j))
  refine ⟨k, b, w, fun i ↦ hbij.1 ?_, hb⟩
  rw [← hyx i, hz i, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- Restriction and `t ↦ t ⊗ sⁿ` are linear over functions, and `b i j` acts through `φ`.
  exact (Scheme.Modules.map_smul _ _ (φ (b i j)) (z j)).trans
    ((congrArg _ (hw j).symm).trans (LinearMap.map_smul _ _ _).symm)

/-- **The functions on the nonvanishing locus are flat over the base when the sections of the
powers are.** Let `L` be an invertible sheaf on a scheme `X`, let `s` be a section of `L` over a
quasi-compact quasi-separated open `U`, with nonvanishing locus `X_s`, and let
`φ : A → Γ(U, 𝒪_X)` be a ring homomorphism. If the `A`-module `Γ(U, Lⁿ)` is flat for infinitely
many `n`, then the ring homomorphism `A → Γ(X_s, 𝒪_X)`, `φ` followed by restriction, is flat. -/
theorem flat_comp_map_nonvanishingLocus {A : Type*} [CommRing A] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (s : Γ(L, U))
    (φ : A →+* Γ(X, U))
    (hflat : ∃ᶠ n in Filter.atTop,
      letI := Module.compHom Γ(tensorPow L n, U) φ
      Module.Flat A Γ(tensorPow L n, U)) :
    ((X.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op).hom.comp φ).Flat := by
  -- A ring homomorphism is flat when it makes its target a flat module, and the sections of the
  -- unit `𝟙_ X.Modules` are the functions, on which functions act by multiplication.
  refine flat_sections_nonvanishingLocus (𝟙_ X.Modules) hU hU' s φ (hflat.mono fun n hn ↦ ?_)
  -- The left unitor identifies the sections of `𝒪_X ⊗ Lⁿ` with those of `Lⁿ`, linearly over
  -- functions, hence over `A`: by definition of `Module.compHom`, `a` acts on both as `φ a`.
  let := Module.compHom Γ(tensorPow L n, U) φ
  let := Module.compHom Γ(𝟙_ X.Modules ⊗ tensorPow L n, U) φ
  let e := sectionsLinearEquiv (λ_ (tensorPow L n)) U
  exact Module.Flat.of_linearEquiv
    (e.toAddEquiv.toLinearEquiv (R := A) fun a x ↦ e.map_smul (φ a) x)

end

end AlgebraicGeometry.Scheme.Modules

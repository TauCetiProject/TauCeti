/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
import TauCeti.AlgebraicGeometry.Fibers.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic

/-!
# Flat extension of quotients from the generic fibre

Let `R` be a Dedekind domain, let `f : X ⟶ Spec R` be a morphism with `X` locally Noetherian, and
let `G` be a finitely presented `𝒪_X`-module. Every quasi-coherent quotient `Q` of the restriction
of `G` to the generic fibre of `f` extends to a finitely presented quotient `G₀` of `G` which is
flat over `R` (`AlgebraicGeometry.Scheme.Modules.exists_epi_isFlatOver_pullback_fiberι_iso`).

Let `j : X_η ⟶ X` be the embedding of the generic fibre. Then `G₀` is the image of `G ⟶ j_* Q`. It
restricts to `Q` because `j` is a flat quasi-compact monomorphism; it need not be an open immersion.
It is flat because it is a submodule of `j_* Q`: nonzero elements of `R` act invertibly on `j_* Q`,
so `G₀` is torsion-free over `R`. Both steps hold for every flat quasi-compact monomorphism `j` into
`X` with image in the generic fibre, and are stated in that generality.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFlatOver_of_mono_pushforward`: over a Dedekind domain,
  submodules of a module pushed forward from the generic fibre are flat.
* `AlgebraicGeometry.Scheme.Modules.exists_epi_isFlatOver_pullback_iso`: extension of quotients
  along a flat quasi-compact monomorphism with image over the generic point of a Dedekind domain.
* `AlgebraicGeometry.Scheme.Modules.exists_epi_isFlatOver_pullback_fiberι_iso`: extension of
  quotients from the generic fibre.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.8, for closed subschemes.
* S. G. Langton, *Valuative criteria for families of vector bundles on algebraic varieties*, Ann. of
  Math. 101 (1975), 88–110.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}} {R : Type u} [CommRing R]

/-- Nonzero elements of `R` act injectively on the sections of a submodule of `j_* Q`, if `j` maps
to the fibre over the generic point. -/
private lemma Modules.eq_zero_of_appLE_smul_eq_zero [IsDomain R] {f : X ⟶ Spec (.of R)} {j : U ⟶ X}
    (hj : ∀ u, f (j u) = genericPoint (Spec (.of R))) {Q : U.Modules} {N : X.Modules}
    (i : N ⟶ (pushforward j).obj Q) [Mono i] {r : R} (hr : r ≠ 0) {V : X.Opens} {m : Γ(N, V)}
    (h : f.appLE ⊤ V le_top ((ΓSpecIso (.of R)).inv r) • m = 0) : m = 0 := by
  refine i.app_injective_of_mono V ?_
  have hu : IsUnit (j.app V (f.appLE ⊤ V le_top ((ΓSpecIso (.of R)).inv r))) := by
    have h : f.appLE ⊤ V le_top ≫ j.app V = (j ≫ f).appLE ⊤ (j ⁻¹ᵁ V) le_top :=
      (congrArg _ j.app_eq_appLE).trans (Hom.appLE_comp_appLE _ _ _ _ _ _ _)
    have := (j ≫ f).isUnit_appLE_of_forall_eq_genericPoint (V := j ⁻¹ᵁ V)
      (fun u _ ↦ by rw [Hom.comp_apply, hj]) hr
    rwa [← h, CommRingCat.comp_apply] at this
  have h' := congrArg (i.app V) h
  rw [Hom.app_smul, map_zero, TauCeti.AlgebraicGeometry.pushforward_obj_smul] at h'
  rw [map_zero]
  exact (hu.smul_eq_zero (M := Γ(Q, j ⁻¹ᵁ V))).1 h'

/-- **Flatness of submodules of a pushforward from the generic fibre.** Let `R` be a Dedekind domain
and `f : X ⟶ Spec R` a morphism. If `j : U ⟶ X` maps `U` into the fibre over the generic point, then
every submodule of `j_* Q` is flat over `R`, for every `𝒪_U`-module `Q`. -/
theorem Modules.isFlatOver_of_mono_pushforward [IsDedekindDomain R] {f : X ⟶ Spec (.of R)}
    {j : U ⟶ X} (hj : ∀ u, f (j u) = genericPoint (Spec (.of R))) {Q : U.Modules} {N : X.Modules}
    (i : N ⟶ (pushforward j).obj Q) [Mono i] : N.IsFlatOver f := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  refine (isFlatOver_over_iff R N).2 fun x ↦ ?_
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  refine .of_smul_eq_zero fun r a h ↦ or_iff_not_imp_left.2 fun hr ↦ ?_
  obtain ⟨W, hxW, m, rfl⟩ := N.presheaf.exists_germ_eq a
  let y : W := ⟨x, hxW⟩
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let := N.moduleSectionStalk y
  have := N.isScalarTower_base_section_moduleStalk R y
  -- `r` acts on sections and on their germs through the function `f^* r`.
  have hρ : algebraMap R Γ(X, W) r = f.appLE ⊤ W le_top ((ΓSpecIso (.of R)).inv r) := by
    rw [RingHom.algebraMap_toAlgebra, baseRingToStructurePresheaf_app_eq_appLE,
      CommRingCat.hom_comp, RingHom.comp_apply]
    rfl -- the structure morphism of `X` is `f`, by the choice of the instance above
  have h₀ : N.germₗ y (algebraMap R Γ(X, W) r • m) = N.germₗ y 0 := by
    refine ((N.germₗ y).map_smul _ _).trans ?_
    rw [algebraMap_smul, map_zero, germₗ_apply]
    exact h
  rw [hρ, germₗ_apply, germₗ_apply] at h₀
  obtain ⟨V, hxV, k, k', e⟩ := TopCat.Presheaf.germ_eq _ x _ _ _ _ h₀
  have hres : X.presheaf.map k.op (f.appLE ⊤ W le_top ((ΓSpecIso (.of R)).inv r)) =
      f.appLE ⊤ V le_top ((ΓSpecIso (.of R)).inv r) := congr($(f.appLE_map _ k.op) _)
  rw [map_zero, Modules.map_smul, hres] at e
  rw [← N.presheaf.germ_res_apply k x hxV, eq_zero_of_appLE_smul_eq_zero hj i hr e, map_zero]

/-- **Flat extension of quotients.** Let `R` be a Dedekind domain, `f : X ⟶ Spec R` a morphism with
`X` locally Noetherian, and `j : U ⟶ X` a flat quasi-compact monomorphism, for instance an open
immersion, with image in the fibre over the generic point. For a finitely presented `𝒪_X`-module
`G`, every quasi-coherent quotient `q : j^* G ⟶ Q` is the pullback of a finitely presented quotient
`p : G ⟶ G₀` which is flat over `R`: there is an isomorphism `j^* G₀ ≅ Q` carrying `j^* p` to `q`.
-/
theorem Modules.exists_epi_isFlatOver_pullback_iso [IsDedekindDomain R] [IsLocallyNoetherian X]
    {f : X ⟶ Spec (.of R)} {j : U ⟶ X} [Mono j] [Flat j] [QuasiCompact j]
    (hj : ∀ u, f (j u) = genericPoint (Spec (.of R))) {G : X.Modules} [G.IsFinitePresentation]
    {Q : U.Modules} [Q.IsQuasicoherent] (q : (pullback j).obj G ⟶ Q) [Epi q] :
    ∃ (G₀ : X.Modules) (_ : G₀.IsFinitePresentation) (p : G ⟶ G₀) (_ : Epi p)
      (e : (pullback j).obj G₀ ≅ Q), G₀.IsFlatOver f ∧ (pullback j).map p ≫ e.hom = q := by
  obtain ⟨G₀, _, p, _, i, _, e, he⟩ := exists_epi_pullback_iso_mono_pushforward j q
  exact ⟨G₀, isFinitePresentation_of_epi p, p, inferInstance, e,
    isFlatOver_of_mono_pushforward hj i, he⟩

/-- **Flat extension of quotients of the generic fibre.** Let `R` be a Dedekind domain and
`f : X ⟶ Spec R` a morphism with `X` locally Noetherian. For a finitely presented `𝒪_X`-module `G`,
every quasi-coherent quotient `q : G_η ⟶ Q` of the restriction of `G` to the generic fibre is the
restriction of a finitely presented quotient `p : G ⟶ G₀` which is flat over `R`: there is an
isomorphism `(G₀)_η ≅ Q` carrying the restriction of `p` to `q`. -/
theorem Modules.exists_epi_isFlatOver_pullback_fiberι_iso [IsDedekindDomain R]
    [IsLocallyNoetherian X] (f : X ⟶ Spec (.of R))
    {G : X.Modules} [G.IsFinitePresentation]
    {Q : (f.fiber (genericPoint (Spec (.of R)))).Modules} [Q.IsQuasicoherent]
    (q : (pullback (f.fiberι (genericPoint (Spec (.of R))))).obj G ⟶ Q) [Epi q] :
    ∃ (G₀ : X.Modules) (_ : G₀.IsFinitePresentation) (p : G ⟶ G₀) (_ : Epi p)
      (e : (pullback (f.fiberι (genericPoint (Spec (.of R))))).obj G₀ ≅ Q),
      G₀.IsFlatOver f ∧
        (pullback (f.fiberι (genericPoint (Spec (.of R))))).map p ≫ e.hom = q :=
  -- `f.fiberι _` is quasi-compact because it is affine, by the instance
  -- `Scheme.Hom.isAffineHom_fiberι` in `Fibers/ResidueField.lean`.
  exists_epi_isFlatOver_pullback_iso (f.apply_fiberι _) q

end AlgebraicGeometry.Scheme

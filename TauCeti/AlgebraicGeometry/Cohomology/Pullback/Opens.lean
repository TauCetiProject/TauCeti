/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Resolution
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Cohomology.InjectiveResolution

/-!
# Cohomology of an open as cohomology of the open subscheme

Pullback along an open immersion `j : Y ⟶ X` induces a bijection on cohomology over any
open `U` contained in `j.opensRange`, with arbitrary module coefficients
(`Scheme.Hom.cohomologyOnPullback_bijective_of_le_opensRange`). For the terms of an
injective resolution, the section bijections
(`Scheme.Hom.bijective_pullbackSections_of_le_opensRange`) commute with the differentials.
In particular an isomorphism induces a bijection on whole-scheme cohomology
(`Scheme.Hom.cohomologyPullback_bijective_of_isIso`), so it preserves and reflects vanishing
(`Scheme.Hom.subsingleton_cohomology_pullback_iff_of_isIso`).
Taking `j = W.ι` for an open `W` of `X` identifies the cohomology of `M` over `W` with
the cohomology of the open subscheme with coefficients in `M|_W`
(`Scheme.Opens.cohomologyOnPullbackι_bijective`).

The target is a module over the global functions of the open subscheme `W`, which are the
functions on the open `W` of `X` (`AlgebraicGeometry.Scheme.Opens.topIso`). The library's
`Module` instance on the source `cohomologyOn M n W` is over the global functions `Γ(X, ⊤)`
only (`AlgebraicGeometry.Scheme.Modules.cohomologyOnModule`), so this map is how functions on `W`
are made to act on `Hⁿ(W, M)` here. On classes of sections of an injective resolution `P` of `M`,
the action is multiplication of sections
(`AlgebraicGeometry.Scheme.Opens.cohomologyOnPullbackι_resolutionClass_smul`), because pullback
along `W.ι` sends the class of a section of `P` to the class of its pullback
(`AlgebraicGeometry.Scheme.Opens.cohomologyOnPullbackι_resolutionClass`), and global functions act
on classes of sections by multiplication
(`AlgebraicGeometry.Scheme.Modules.cohomologyOnMap_globalSectionsSmul_resolutionClass`, in
`TauCeti.AlgebraicGeometry.Cohomology.InjectiveResolution`).

Module pullback along an open immersion is restriction, so it is exact
(`AlgebraicGeometry.Scheme.Hom.preservesLimits_pullback_of_isOpenImmersion`) and preserves
injective modules (`AlgebraicGeometry.Scheme.Modules.injective_pullback_obj_of_isOpenImmersion`).
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Opens

variable {X : Scheme.{u}} (W : X.Opens)

/-- Pullback `Hⁿ(W, M) ⟶ Hⁿ(W, M|_W)` from the cohomology of `M` over an open `W` of `X` to the
cohomology of the open subscheme `W` with coefficients in the pullback of `M` along the inclusion
`W.ι`: pullback on cohomology (`AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback`), followed by
restriction from `W.ι⁻¹ W` to all of `W`. -/
def cohomologyOnPullbackι (M : X.Modules) (n : ℕ) :
    cohomologyOn M n W ⟶ cohomologyOn ((Scheme.Modules.pullback W.ι).obj M) n ⊤ :=
  W.ι.cohomologyOnPullback M n W ≫ cohomologyOnRes _ n W.ι_preimage_self.ge

/-- Unfolding `cohomologyOnPullbackι`: pullback on cohomology along `W.ι`, then restriction from
`W.ι⁻¹ W` to all of `W`. -/
lemma cohomologyOnPullbackι_def (M : X.Modules) (n : ℕ) :
    W.cohomologyOnPullbackι M n =
      W.ι.cohomologyOnPullback M n W ≫ cohomologyOnRes _ n W.ι_preimage_self.ge :=
  (rfl)

/-- `cohomologyOnPullbackι_def` evaluated at a class `x`. -/
lemma cohomologyOnPullbackι_apply (M : X.Modules) (n : ℕ) (x : cohomologyOn M n W) :
    W.cohomologyOnPullbackι M n x =
      cohomologyOnRes _ n W.ι_preimage_self.ge (W.ι.cohomologyOnPullback M n W x) :=
  (rfl)

/-- **Global functions act through the open subscheme.** Pullback along the inclusion of an open
`W` is semilinear along `W.ι.appTop`: a global function `r` of `X` acting on `Hⁿ(W, M)` becomes
its restriction, a global function of the open subscheme `W`, acting on `Hⁿ(W, M|_W)`. -/
lemma cohomologyOnPullbackι_smul (M : X.Modules) (n : ℕ) (r : Γ(X, ⊤))
    (x : cohomologyOn M n W) :
    W.cohomologyOnPullbackι M n (r • x) = W.ι.appTop r • W.cohomologyOnPullbackι M n x := by
  rw [cohomologyOnPullbackι_apply, cohomologyOnPullbackι_apply,
    Scheme.Hom.cohomologyOnPullback_smul, ← Scheme.Modules.coe_cohomologyOnResLinear]
  exact (Scheme.Modules.cohomologyOnResLinear _ n W.ι_preimage_self.ge).map_smul _ _

/-- Pullback along the inclusion of an open `W` sends the class of a section `s` of the term `Pⁿ`
of an injective resolution to the class of the pullback of `s`, restricted to all of `W`. -/
lemma cohomologyOnPullbackι_resolutionClass {M : X.Modules} (P : InjectiveResolution M) {n : ℕ}
    (s : Γ(P.cocomplex.X n, W)) (hs : (P.cocomplex.d n (n + 1)).app W s = 0) :
    W.cohomologyOnPullbackι M n
        (CategoryTheory.Sheaf.H'.resolutionClass
          (K := ((toSheaf X).mapHomologicalComplex _).obj P.cocomplex) ((toSheaf X).map (P.ι.f 0))
          (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
          (CochainComplex.map_augmentation_exact _ P.exact₀)
          (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) W s hs) =
      CategoryTheory.Sheaf.H'.resolutionClass
        (K := ((Scheme.Modules.pullback W.ι ⋙ toSheaf W).mapHomologicalComplex _).obj P.cocomplex)
        ((Scheme.Modules.pullback W.ι ⋙ toSheaf W).map (P.ι.f 0))
        (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
        (CochainComplex.map_augmentation_exact _ P.exact₀)
        (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) ⊤
        (((Scheme.Modules.pullback W.ι).obj (P.cocomplex.X n)).presheaf.map
          (homOfLE W.ι_preimage_self.ge).op (W.ι.pullbackSections (P.cocomplex.X n) W s)) (by
          refine (ConcreteCategory.congr_hom (((Scheme.Modules.pullback W.ι).map
            (P.cocomplex.d n (n + 1))).mapPresheaf.naturality
              (homOfLE W.ι_preimage_self.ge).op) _).trans ?_
          -- The naturality square is stated for the underlying presheaf map `mapPresheaf`; its
          -- components are definitionally the `Hom.app` of the module map.
          change ((Scheme.Modules.pullback W.ι).obj (P.cocomplex.X (n + 1))).presheaf.map _
            (((Scheme.Modules.pullback W.ι).map (P.cocomplex.d n (n + 1))).app _
              (W.ι.pullbackSections (P.cocomplex.X n) W s)) = 0
          rw [W.ι.pullbackSections_naturality (M := P.cocomplex.X n) (U := W), hs, map_zero,
            map_zero]) := by
  refine (cohomologyOnPullbackι_apply W M n _).trans ?_
  refine (congrArg (cohomologyOnRes _ n _)
    (Scheme.Hom.cohomologyOnPullback_resolutionClass W.ι P W s hs)).trans ?_
  exact CategoryTheory.Sheaf.H'.cohomologyPresheaf_map_resolutionClass
    (K := ((Scheme.Modules.pullback W.ι ⋙ toSheaf W).mapHomologicalComplex _).obj P.cocomplex)
    ((Scheme.Modules.pullback W.ι ⋙ toSheaf W).map (P.ι.f 0))
    (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact _ P.exact₀)
    (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) _ (homOfLE W.ι_preimage_self.ge) _
    _

/-- **Functions on `W` act through the open subscheme.** Pullback along the inclusion of an open
`W` sends the class in `Hⁿ(W, M)` of `a • s`, for a function `a` on `W` and a section `s` of a
term of an injective resolution of `M`, to `a • y`, where `y` is the image of the class of `s` and
`a` acts on `Hⁿ(W, M|_W)` as a global function of the open subscheme `W`. -/
lemma cohomologyOnPullbackι_resolutionClass_smul {M : X.Modules} (P : InjectiveResolution M)
    {n : ℕ} (a : Γ(X, W)) (s : Γ(P.cocomplex.X n, W)) (hs : (P.cocomplex.d n (n + 1)).app W s = 0) :
    W.cohomologyOnPullbackι M n
        (CategoryTheory.Sheaf.H'.resolutionClass
          (K := ((toSheaf X).mapHomologicalComplex _).obj P.cocomplex) ((toSheaf X).map (P.ι.f 0))
          (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
          (CochainComplex.map_augmentation_exact _ P.exact₀)
          (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) W (a • s)
          (by
            -- The differential of the complex of abelian sheaves is, by definition, `Hom.app`
            -- of the module differential, which is linear over functions on `W`.
            change (P.cocomplex.d n (n + 1)).app W (a • s) = 0
            rw [Scheme.Modules.Hom.app_smul, hs, smul_zero])) =
      W.topIso.inv a • W.cohomologyOnPullbackι M n
        (CategoryTheory.Sheaf.H'.resolutionClass
          (K := ((toSheaf X).mapHomologicalComplex _).obj P.cocomplex) ((toSheaf X).map (P.ι.f 0))
          (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
          (CochainComplex.map_augmentation_exact _ P.exact₀)
          (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) W s hs) := by
  have hsc : W.toScheme.presheaf.map (homOfLE W.ι_preimage_self.ge).op ((W.ι.app W).hom a) =
      W.toScheme.presheaf.map (⊤ : W.toScheme.Opens).leTop.op (W.topIso.inv a) := by
    simp only [Scheme.Opens.toScheme_presheaf_map, Scheme.Opens.ι_app, Scheme.Opens.topIso_inv]
    -- Both sides are restrictions of `a` along composites of inclusions of opens of `X`. The
    -- first map is applied through `CommRingCat.Hom.hom` and the others through
    -- `ConcreteCategory.hom`, which agree only up to unfolding, so `erw` is needed to combine the
    -- maps; the resulting inclusions of opens are then equal since `X.Opens` is a preorder.
    erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  refine (cohomologyOnPullbackι_resolutionClass W P (a • s) _).trans ?_
  rw [Scheme.Modules.cohomologyOn_smul_def]
  refine Eq.trans ?_ (congrArg _ (cohomologyOnPullbackι_resolutionClass W P s hs)).symm
  refine Eq.trans ?_ (Scheme.Modules.cohomologyOnMap_globalSectionsSmul_resolutionClass
    (Scheme.Modules.pullback W.ι) P ⊤ (W.topIso.inv a) _ _).symm
  congr 1
  rw [(W.ι.pullbackSections (P.cocomplex.X n) W).map_smulₛₗ, Scheme.Modules.map_smul]
  exact congrArg (· • _) hsc

/-- Pullback along an open immersion is bijective on the cohomology of any open in
its image, with arbitrary module coefficients. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_bijective_of_le_opensRange
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (n : ℕ)
    {U : X.Opens} (hU : U ≤ j.opensRange) :
    Function.Bijective (j.cohomologyOnPullback M n U) := by
  let P := injectiveResolution M
  let V := j ⁻¹ᵁ U
  have hP := fun a b ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque
    (P.cocomplex.X a) b U
  let Q := ((Scheme.Modules.pullback j ⋙ toSheaf Y).mapHomologicalComplex _).obj P.cocomplex
  have hQ : ∀ a b, Subsingleton ((Q.X a).H' (b + 1) V) := fun a b ↦
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque
      ((Scheme.Modules.pullback j).obj (P.cocomplex.X a)) b V
  have hsec (i : ℕ) := j.bijective_pullbackSections_of_le_opensRange (P.cocomplex.X i) U hU
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨s, hs, rfl⟩ := CategoryTheory.Sheaf.H'.resolutionClass_surjective
      (K := ((toSheaf X).mapHomologicalComplex _).obj P.cocomplex) ((toSheaf X).map (P.ι.f 0))
      (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
      (CochainComplex.map_augmentation_exact _ P.exact₀)
      (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) U hP x
    rw [j.cohomologyOnPullback_resolutionClass P U s hs] at hx
    cases n with
    | zero =>
      have h0 := (CategoryTheory.Sheaf.H'.resolutionClass_zero_eq_zero_iff _ _ _ _ _ _ _).1 hx
      exact (CategoryTheory.Sheaf.H'.resolutionClass_zero_eq_zero_iff _ _ _ _ _ _ _).2
        ((hsec 0).1 (h0.trans (map_zero _).symm))
    | succ m =>
      obtain ⟨t', ht'⟩ := (CategoryTheory.Sheaf.H'.resolutionClass_succ_eq_zero_iff _ _ _ _ V hQ
        _ _).1 hx
      obtain ⟨t, rfl⟩ := (hsec m).2 t'
      exact (CategoryTheory.Sheaf.H'.resolutionClass_succ_eq_zero_iff _ _ _ _ U hP _ _).2
        ⟨t, (hsec (m + 1)).1
          ((j.pullbackSections_naturality (P.cocomplex.X m) U _ t).symm.trans ht')⟩
  · intro y
    obtain ⟨t', ht', rfl⟩ := CategoryTheory.Sheaf.H'.resolutionClass_surjective
      (K := ((Scheme.Modules.pullback j ⋙ toSheaf Y).mapHomologicalComplex _).obj P.cocomplex)
      ((Scheme.Modules.pullback j ⋙ toSheaf Y).map (P.ι.f 0))
      (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
      (CochainComplex.map_augmentation_exact _ P.exact₀)
      (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) V hQ y
    obtain ⟨s, rfl⟩ := (hsec n).2 t'
    have hs : (P.cocomplex.d n (n + 1)).app U s = 0 := (hsec (n + 1)).1
      ((j.pullbackSections_naturality (P.cocomplex.X n) U _ s).symm.trans
        (ht'.trans (map_zero _).symm))
    exact ⟨_, j.cohomologyOnPullback_resolutionClass P U s hs⟩

/-- Pullback along an isomorphism is bijective on whole-scheme cohomology with arbitrary
module coefficients. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.cohomologyPullback_bijective_of_isIso
    {Y : Scheme.{u}} (e : Y ⟶ X) [IsIso e] (M : X.Modules) (n : ℕ) :
    Function.Bijective (e.cohomologyPullback M n) := by
  have ht := e.cohomologyOnPullback_bijective_of_le_opensRange M n
    (U := ⊤) (by rw [Scheme.Hom.opensRange_of_isIso])
  have heq : (cohomologyOnTopIso ((Scheme.Modules.pullback e).obj M) n).hom ∘
      e.cohomologyOnPullback M n ⊤ = e.cohomologyPullback M n ∘ (cohomologyOnTopIso M n).hom :=
    funext (e.cohomologyOnTopIso_hom_cohomologyOnPullback M n)
  apply (Function.Bijective.of_comp_iff (e.cohomologyPullback M n)
    (ConcreteCategory.bijective_of_isIso (cohomologyOnTopIso M n).hom)).mp
  rw [← heq]
  exact (ConcreteCategory.bijective_of_isIso _).comp ht

/-- The cohomology of the pullback of a module along an isomorphism vanishes in a given degree
exactly when that of the module does. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_pullback_iff_of_isIso
    {Y : Scheme.{u}} (e : Y ⟶ X) [IsIso e] (M : X.Modules) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback e).obj M) n) ↔
      Subsingleton (Cohomology M n) :=
  (Equiv.ofBijective _ (e.cohomologyPullback_bijective_of_isIso M n)).subsingleton_congr.symm

/-- Pullback along the inclusion of an open `W` is bijective on the cohomology of `W`: the
cohomology of `M` over `W` is the cohomology of the open subscheme `W` with coefficients in
`M|_W`. -/
theorem cohomologyOnPullbackι_bijective (M : X.Modules) (n : ℕ) :
    Function.Bijective (W.cohomologyOnPullbackι M n) := by
  have hW : W ≤ W.ι.opensRange := by rw [Scheme.Opens.opensRange_ι]
  have he : IsIso (homOfLE W.ι_preimage_self.ge) :=
    homOfLE_isIso_of_eq _ W.ι_preimage_self.symm
  have hb := W.ι.cohomologyOnPullback_bijective_of_le_opensRange M n hW
  rw [cohomologyOnPullbackι_def, CategoryTheory.hom_comp]
  exact (ConcreteCategory.bijective_of_isIso (cohomologyOnRes _ n W.ι_preimage_self.ge)).comp hb

/-- Pullback along the inclusion of an open `W` is injective on the cohomology of `W`. -/
theorem cohomologyOnPullbackι_injective (M : X.Modules) (n : ℕ) :
    Function.Injective (W.cohomologyOnPullbackι M n) :=
  (W.cohomologyOnPullbackι_bijective M n).1

/-- Pullback along the inclusion of an open `W` is surjective on the cohomology of `W`: every class
of the open subscheme `W` with coefficients in `M|_W` is the image of a class of `M` over `W`. -/
theorem cohomologyOnPullbackι_surjective (M : X.Modules) (n : ℕ) :
    Function.Surjective (W.cohomologyOnPullbackι M n) :=
  (W.cohomologyOnPullbackι_bijective M n).2

/-- Pullback along the inclusion of an open `W` is an isomorphism on the cohomology of `W`. -/
instance isIso_cohomologyOnPullbackι (M : X.Modules) (n : ℕ) :
    IsIso (W.cohomologyOnPullbackι M n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (W.cohomologyOnPullbackι_bijective M n)

end AlgebraicGeometry.Scheme.Opens

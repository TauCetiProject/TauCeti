/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Regularity.Basic
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Bundle
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Regularity.Generation
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Quillen's resolution of a regular sheaf on a projective bundle

Let `E` be a vector bundle on a scheme `S`, `π : P(E) ⟶ S` its projective bundle and `F` a
quasi-coherent module on `P(E)`. Put `Z₋₁ F = F` and, for `n ≥ 0`,

`Tₙ F = π_*((Zₙ₋₁ F) ⊗ 𝒪(n))`, `Zₙ F = ker (π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F)`,

where the map is the evaluation. If `F` is `0`-regular in the sense of Mumford, then `Zₙ₋₁ F` is
`n`-regular, the evaluation maps are epimorphisms, and the resulting sequences splice to a
resolution

`⋯ ⟶ π^*(T₂ F) ⊗ 𝒪(-2) ⟶ π^*(T₁ F) ⊗ 𝒪(-1) ⟶ π^*(T₀ F) ⊗ 𝒪(0) ⟶ F ⟶ 0`,

natural in `F`, whose terms in degrees `n ≥ r` vanish if `E` has rank at most `r`. The functors `Tₙ`
preserve short exact sequences whose first term is quasi-coherent and `0`-regular. The scheme `S` is
arbitrary, and the rank of `E` may vary and may be zero.

Here the module `Zₙ₋₁ F` is `quillenSyzygy E n`, so that indices are natural numbers.

The evaluation is the counit of the adjunction between `π^*(-) ⊗ 𝒪(-n)` and `π_*(- ⊗ 𝒪(n))`. The
unit of this adjunction is an epimorphism on quasi-coherent modules, by the projection formula, so
`π_*(- ⊗ 𝒪(n))` maps the counit to an isomorphism. This gives the regularity of `Zₙ F` and the
vanishing of `R^q π_*(Zₙ F ⊗ 𝒪(n - q))` for `q ≤ n`. If `E` has rank at most `n + 1`, the sheaves
`R^q π_*` vanish for `q > n`, hence `Zₙ F ⊗ 𝒪(n)` is `0`-regular with zero direct image, and `Zₙ F`
is zero.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`:

* `quillenSyzygy E n`, `quillenCoefficient E n`, `quillenTerm E n`: the functors `Zₙ₋₁`, `Tₙ` and
  `F ↦ π^*(Tₙ F) ⊗ 𝒪(-n)`;
* `quillenShortComplex E F n`: the sequence `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`;
* `quillenComplex E`, `quillenAugmentation E`: the complex with terms `π^*(Tₙ F) ⊗ 𝒪(-n)` and its
  augmentation to `F`, natural in `F`;
* `quillenCoefficientZeroIso E`: the isomorphism `T₀ ≅ π_*`.

## Main results

* `isMumfordRegular_quillenSyzygy`: `Zₙ₋₁ F` is `n`-regular for `0`-regular `F`;
* `shortExact_quillenShortComplex`: `0 ⟶ Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F ⟶ 0` is exact;
* `isZero_quillenSyzygy`, `isZero_quillenCoefficient`, `isZero_quillenTerm`: if `E` has rank at most
  `n`, then `Zₙ₋₁ F`, `Tₙ F` and the `n`-th term of the resolution vanish;
* `quasiIso_quillenAugmentation`: the complex is a resolution of `F`;
* `shortExact_map_quillenSyzygy`, `shortExact_map_quillenCoefficient`, `shortExact_map_quillenTerm`:
  the functors `Zₙ₋₁`, `Tₙ` and `F ↦ π^*(Tₙ F) ⊗ 𝒪(-n)` preserve short exact sequences whose first
  term is quasi-coherent and `0`-regular;
* `isZero_quillenCoefficient_pullback`, `quillenCoefficientZeroPullbackIso`: for a quasi-coherent
  module `N` on `S`, `Tₙ(π^* N) = 0` for `n ≠ 0`, and `T₀(π^* N) ≅ N`, naturally in `N`, if the
  rank of `E` is nowhere zero.

## References

* D. Quillen, *Higher algebraic K-theory: I*, §8.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  4.8.
* C. A. Weibel, *The K-book*, II.8.7.8.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}}

/-! ### The functors and the evaluation maps -/

section Definition

variable (E : S.Modules) [E.IsQuasicoherent]

/-- **The syzygies of Quillen's resolution.** The functor `quillenSyzygy E n` is Quillen's `Zₙ₋₁`:
the identity for `n = 0`, and `Zₙ F` is the kernel of the evaluation
`π^* π_*(Zₙ₋₁ F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. The body is exposed because
`quillenSyzygyToTerm_app` and `quillenAugmentation_app_f_zero` equate morphisms whose types agree
only after unfolding it. -/
@[expose]
def quillenSyzygy : ℕ → (projectiveBundle S E).Modules ⥤ (projectiveBundle S E).Modules
  | 0 => 𝟭 _
  | n + 1 => quillenSyzygy n ⋙ kernel (pullbackTwistAdjunction S E n).counit

theorem quillenSyzygy_zero : quillenSyzygy E 0 = 𝟭 _ := (rfl)

@[simp]
theorem quillenSyzygy_zero_obj (F : (projectiveBundle S E).Modules) :
    (quillenSyzygy E 0).obj F = F := rfl

@[simp]
theorem quillenSyzygy_zero_map {F G : (projectiveBundle S E).Modules} (φ : F ⟶ G) :
    (quillenSyzygy E 0).map φ = φ := rfl

theorem quillenSyzygy_succ (n : ℕ) :
    quillenSyzygy E (n + 1) =
      quillenSyzygy E n ⋙ kernel (pullbackTwistAdjunction S E n).counit := (rfl)

/-- **The coefficients of Quillen's resolution**: the functor `Tₙ F = π_*(Zₙ₋₁ F ⊗ 𝒪(n))` from
modules on `P(E)` to modules on `S`. The body is exposed because the two sides of
`quillenTermToSyzygy_app` and `quillenCoefficientZeroIso_hom_app` have the same type only after
unfolding it. -/
@[expose]
def quillenCoefficient (n : ℕ) : (projectiveBundle S E).Modules ⥤ S.Modules :=
  quillenSyzygy E n ⋙ tensorRight (twistingSheaf S E n).obj ⋙
    Scheme.Modules.pushforward (projection S E)

theorem quillenCoefficient_def (n : ℕ) :
    quillenCoefficient E n = quillenSyzygy E n ⋙ tensorRight (twistingSheaf S E n).obj ⋙
      Scheme.Modules.pushforward (projection S E) := (rfl)

theorem quillenCoefficient_obj (n : ℕ) (F : (projectiveBundle S E).Modules) :
    (quillenCoefficient E n).obj F = (Scheme.Modules.pushforward (projection S E)).obj
      ((quillenSyzygy E n).obj F ⊗ (twistingSheaf S E n).obj) := (rfl)

theorem quillenCoefficient_map (n : ℕ) {F G : (projectiveBundle S E).Modules} (φ : F ⟶ G) :
    (quillenCoefficient E n).map φ = (Scheme.Modules.pushforward (projection S E)).map
      ((quillenSyzygy E n).map φ ▷ (twistingSheaf S E n).obj) := (rfl)

/-- **The terms of Quillen's resolution**: the functor `F ↦ π^*(Tₙ F) ⊗ 𝒪(-n)`. The body is
exposed because the two sides of `quillenTermToSyzygy_app` have the same type only after unfolding
it. -/
@[expose]
def quillenTerm (n : ℕ) : (projectiveBundle S E).Modules ⥤ (projectiveBundle S E).Modules :=
  quillenCoefficient E n ⋙ Scheme.Modules.pullback (projection S E) ⋙
    tensorRight (twistingSheaf S E (-n)).obj

theorem quillenTerm_def (n : ℕ) :
    quillenTerm E n = quillenCoefficient E n ⋙ Scheme.Modules.pullback (projection S E) ⋙
      tensorRight (twistingSheaf S E (-n)).obj := (rfl)

theorem quillenTerm_obj (n : ℕ) (F : (projectiveBundle S E).Modules) :
    (quillenTerm E n).obj F = (Scheme.Modules.pullback (projection S E)).obj
      ((quillenCoefficient E n).obj F) ⊗ (twistingSheaf S E (-n)).obj := (rfl)

theorem quillenTerm_map (n : ℕ) {F G : (projectiveBundle S E).Modules} (φ : F ⟶ G) :
    (quillenTerm E n).map φ = (Scheme.Modules.pullback (projection S E)).map
      ((quillenCoefficient E n).map φ) ▷ (twistingSheaf S E (-n)).obj := (rfl)

/-- The evaluation `π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. -/
def quillenTermToSyzygy (n : ℕ) : quillenTerm E n ⟶ quillenSyzygy E n :=
  Functor.whiskerLeft (quillenSyzygy E n) (pullbackTwistAdjunction S E n).counit

/-- The inclusion `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n)`. -/
def quillenSyzygyToTerm (n : ℕ) : quillenSyzygy E (n + 1) ⟶ quillenTerm E n :=
  Functor.whiskerLeft (quillenSyzygy E n) (kernel.ι (pullbackTwistAdjunction S E n).counit)

variable (F : (projectiveBundle S E).Modules)

/-- The evaluation `π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F` is the counit of `pullbackTwistAdjunction`. -/
theorem quillenTermToSyzygy_app (n : ℕ) :
    (quillenTermToSyzygy E n).app F =
      (pullbackTwistAdjunction S E n).counit.app ((quillenSyzygy E n).obj F) := (rfl)

/-- The inclusion `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n)` is a component of the kernel of the counit of
`pullbackTwistAdjunction`, taken in the category of functors. -/
theorem quillenSyzygyToTerm_app (n : ℕ) :
    (quillenSyzygyToTerm E n).app F =
      (kernel.ι (pullbackTwistAdjunction S E n).counit).app ((quillenSyzygy E n).obj F) := (rfl)

@[reassoc (attr := simp)]
theorem quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app (n : ℕ) :
    (quillenSyzygyToTerm E n).app F ≫ (quillenTermToSyzygy E n).app F = 0 := by
  -- Both transformations are whiskered with `quillenSyzygy E n`, by definition.
  exact NatTrans.congr_app (kernel.condition (pullbackTwistAdjunction S E n).counit) _

/-- `Zₙ F` is the kernel of the evaluation `π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. -/
def isLimitQuillenSyzygy (n : ℕ) : IsLimit (KernelFork.ofι _
    (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E F n)) :=
  -- Both transformations are whiskered with `quillenSyzygy E n`, by definition. So this is the
  -- evaluation of a kernel in the category of functors, which preserves limits.
  isLimitForkMapOfIsLimit' ((evaluation _ _).obj ((quillenSyzygy E n).obj F))
    (kernel.condition _) (kernelIsKernel (pullbackTwistAdjunction S E n).counit)

instance mono_quillenSyzygyToTerm_app (n : ℕ) : Mono ((quillenSyzygyToTerm E n).app F) :=
  mono_of_isLimit_fork (isLimitQuillenSyzygy E F n)

/-- The sequence `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. -/
abbrev quillenShortComplex (n : ℕ) : ShortComplex (projectiveBundle S E).Modules :=
  .mk _ _ (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E F n)

/-- The sequence `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F` is exact, for every module `F`. Its first map
is a monomorphism (`mono_quillenSyzygyToTerm_app`). -/
theorem exact_quillenShortComplex (n : ℕ) : (quillenShortComplex E F n).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitQuillenSyzygy E F n)

/-- **Quillen's complex**, with terms `π^*(Tₙ F) ⊗ 𝒪(-n)` and differentials the composites
`π^*(Tₙ₊₁ F) ⊗ 𝒪(-n-1) ⟶ Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n)`, as a functor of `F`. The body is
exposed because the statements of `quillenComplex_obj_d` and `quillenComplex_map_f` identify the
terms of the complex with the functors `quillenTerm`. -/
@[expose]
def quillenComplex :
    (projectiveBundle S E).Modules ⥤ ChainComplex (projectiveBundle S E).Modules ℕ where
  obj F := ChainComplex.of (fun n ↦ (quillenTerm E n).obj F)
    (fun n ↦ (quillenTermToSyzygy E (n + 1)).app F ≫ (quillenSyzygyToTerm E n).app F) fun n ↦ by
      rw [Category.assoc, quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app_assoc, zero_comp,
        comp_zero]
  map φ := ChainComplex.ofHom (fun n ↦ (quillenTerm E n).map φ) fun n ↦ by simp
  map_id F := HomologicalComplex.hom_ext _ _ fun n ↦ (quillenTerm E n).map_id F
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun n ↦ (quillenTerm E n).map_comp φ ψ

@[simp]
theorem quillenComplex_obj_X (n : ℕ) :
    ((quillenComplex E).obj F).X n = (quillenTerm E n).obj F := (rfl)

@[simp]
theorem quillenComplex_obj_d (n : ℕ) :
    ((quillenComplex E).obj F).d (n + 1) n =
      (quillenTermToSyzygy E (n + 1)).app F ≫ (quillenSyzygyToTerm E n).app F :=
  ChainComplex.of_d (fun n ↦ (quillenTerm E n).obj F)
    (fun n ↦ (quillenTermToSyzygy E (n + 1)).app F ≫ (quillenSyzygyToTerm E n).app F) n

@[simp]
theorem quillenComplex_map_f {F G : (projectiveBundle S E).Modules} (φ : F ⟶ G) (n : ℕ) :
    ((quillenComplex E).map φ).f n = (quillenTerm E n).map φ := (rfl)

theorem quillenComplex_d_comp_quillenTermToSyzygy_app :
    ((quillenComplex E).obj F).d 1 0 ≫ (quillenTermToSyzygy E 0).app F = 0 :=
  ChainComplex.d_one_zero_comp_of_shortExact (K := (quillenComplex E).obj F)
    (A := fun n ↦ (quillenSyzygy E n).obj F) (fun n ↦ (quillenSyzygyToTerm E n).app F)
    (fun n ↦ (quillenTermToSyzygy E n).app F)
    (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E F) (quillenComplex_obj_d E F)

/-- The augmentation of Quillen's complex, given in degree zero by the evaluation
`π^*(T₀ F) ⊗ 𝒪(0) ⟶ F`. -/
def quillenAugmentation : quillenComplex E ⟶ ChainComplex.single₀ _ where
  app F := (ChainComplex.toSingle₀Equiv ((quillenComplex E).obj F) F).symm
    ⟨(quillenTermToSyzygy E 0).app F, quillenComplex_d_comp_quillenTermToSyzygy_app E F⟩
  naturality F G φ := by
    have h (H) : ((ChainComplex.toSingle₀Equiv ((quillenComplex E).obj H) H).symm
        ⟨(quillenTermToSyzygy E 0).app H,
          quillenComplex_d_comp_quillenTermToSyzygy_app E H⟩).f 0 =
        (quillenTermToSyzygy E 0).app H := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
    -- In degree zero this is the naturality of the evaluation. The equations are composed as terms,
    -- since `rw` does not see that `quillenSyzygy E 0` is the identity functor by definition.
    exact HomologicalComplex.to_single_hom_ext
      ((congrArg (((quillenComplex E).map φ).f 0 ≫ ·) (h G)).trans
        (((quillenTermToSyzygy E 0).naturality φ).trans
          (congrArg₂ (· ≫ ·) (h F) (ChainComplex.single₀_map_f_zero φ)).symm))

@[simp]
theorem quillenAugmentation_app_f_zero :
    ((quillenAugmentation E).app F).f 0 = (quillenTermToSyzygy E 0).app F :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The isomorphism `T₀ ≅ π_*`. -/
def quillenCoefficientZeroIso :
    quillenCoefficient E 0 ≅ Scheme.Modules.pushforward (projection S E) :=
  -- `quillenSyzygy E 0` is the identity functor and `((0 : ℕ) : ℤ)` is `0`, both by definition.
  Functor.isoWhiskerRight (tensorRightTwistingSheafZeroIso S E)
    (Scheme.Modules.pushforward (projection S E))

@[simp]
theorem quillenCoefficientZeroIso_hom_app :
    (quillenCoefficientZeroIso E).hom.app F = (Scheme.Modules.pushforward (projection S E)).map
      ((tensorRightTwistingSheafZeroIso S E).hom.app F) := (rfl)

@[simp]
theorem quillenCoefficientZeroIso_inv_app :
    (quillenCoefficientZeroIso E).inv.app F = (Scheme.Modules.pushforward (projection S E)).map
      ((tensorRightTwistingSheafZeroIso S E).inv.app F) := (rfl)

/-! ### Additivity -/

instance additive_quillenCoefficient_of_quillenSyzygy (n : ℕ) [(quillenSyzygy E n).Additive] :
    (quillenCoefficient E n).Additive := by
  rw [quillenCoefficient_def]
  infer_instance

instance additive_quillenTerm_of_quillenSyzygy (n : ℕ) [(quillenSyzygy E n).Additive] :
    (quillenTerm E n).Additive := by
  rw [quillenTerm_def]
  infer_instance

instance additive_quillenSyzygy (n : ℕ) : (quillenSyzygy E n).Additive := by
  induction n with
  | zero => rw [quillenSyzygy_zero]; infer_instance
  | succ n ih =>
    refine ⟨fun {F G f g} ↦ ?_⟩
    rw [← cancel_mono ((quillenSyzygyToTerm E n).app G)]
    simp only [Preadditive.add_comp, NatTrans.naturality, Functor.map_add, Preadditive.comp_add]

/-! ### Vanishing -/

variable {F} in
private theorem isZero_quillenCoefficient_of_quillenSyzygy {n : ℕ}
    (h : IsZero ((quillenSyzygy E n).obj F)) : IsZero ((quillenCoefficient E n).obj F) := by
  rw [quillenCoefficient_def, Functor.comp_obj]
  exact (tensorRight (twistingSheaf S E n).obj ⋙
    Scheme.Modules.pushforward (projection S E)).map_isZero h

variable {F} in
private theorem isZero_quillenTerm_of_quillenCoefficient {n : ℕ}
    (h : IsZero ((quillenCoefficient E n).obj F)) : IsZero ((quillenTerm E n).obj F) := by
  rw [quillenTerm_def, Functor.comp_obj]
  exact (Scheme.Modules.pullback (projection S E) ⋙
    tensorRight (twistingSheaf S E (-n)).obj).map_isZero h

/-! ### Quasi-coherence -/

variable [E.IsFiniteType]

instance isQuasicoherent_quillenCoefficient_of_quillenSyzygy (n : ℕ)
    [((quillenSyzygy E n).obj F).IsQuasicoherent] :
    ((quillenCoefficient E n).obj F).IsQuasicoherent := by
  have := (twistingSheaf S E n).isQuasicoherent_obj
  rw [quillenCoefficient_obj]
  infer_instance

instance isQuasicoherent_quillenTerm_of_quillenCoefficient (n : ℕ)
    [((quillenCoefficient E n).obj F).IsQuasicoherent] :
    ((quillenTerm E n).obj F).IsQuasicoherent := by
  have := (twistingSheaf S E (-n)).isQuasicoherent_obj
  rw [quillenTerm_obj]
  infer_instance

/-- If `E` is of finite type and `F` is quasi-coherent, then `Zₙ₋₁ F` is quasi-coherent. -/
instance isQuasicoherent_quillenSyzygy (n : ℕ) [F.IsQuasicoherent] :
    ((quillenSyzygy E n).obj F).IsQuasicoherent := by
  induction n with
  | zero => rwa [quillenSyzygy_zero_obj]
  | succ n ih =>
    -- The point of the kernel fork `k` is `(quillenSyzygy E (n + 1)).obj F` by definition.
    exact (Scheme.Modules.isQuasicoherent _).prop_of_isLimit_kernelFork
      (f := (quillenTermToSyzygy E n).app F)
      (k := KernelFork.ofι _ (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E F n))
      (isLimitQuillenSyzygy E F n) (isQuasicoherent_quillenTerm_of_quillenCoefficient E F n) ih

end Definition

/-! ### The resolution of a regular sheaf -/

section Regular

variable {E : FiniteLocallyFreeSheaf S} {F : (projectiveBundle S E.obj).Modules}
  [F.IsQuasicoherent]

/-- For `F` quasi-coherent, regular or not, the `n`-th term `π^*(Tₙ F) ⊗ 𝒪(-n)` is `m`-regular for
`n ≤ m`. -/
theorem isMumfordRegular_quillenTerm (n : ℕ) {m : ℤ} (hm : n ≤ m) :
    isMumfordRegular E.obj m ((quillenTerm E.obj n).obj F) := by
  rw [quillenTerm_obj]
  exact isMumfordRegular_pullback_tensor_twistingSheaf E ((quillenCoefficient E.obj n).obj F)
    (by omega)

/-- The functor `π_*(- ⊗ 𝒪(n))` maps the evaluation `π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F` to an
isomorphism. -/
private theorem isIso_map_quillenTermToSyzygy_app (n : ℕ) :
    IsIso ((tensorRight (twistingSheaf S E.obj n).obj ⋙
      Scheme.Modules.pushforward (projection S E.obj)).map
        ((quillenTermToSyzygy E.obj n).app F)) := by
  rw [quillenTermToSyzygy_app]
  exact isIso_map_pullbackTwistAdjunction_counit_app E n ((quillenSyzygy E.obj n).obj F)

private theorem shortExact_quillenShortComplex_of_isMumfordRegular (n : ℕ)
    (h : isMumfordRegular E.obj n ((quillenSyzygy E.obj n).obj F)) :
    (quillenShortComplex E.obj F n).ShortExact where
  exact := exact_quillenShortComplex E.obj F n
  mono_f := mono_quillenSyzygyToTerm_app E.obj F n
  epi_g := by
    dsimp only [quillenShortComplex]
    rw [quillenTermToSyzygy_app]
    exact epi_pullbackTwistAdjunction_counit_app_of_isMumfordRegular h

/-- The case `m - 1 = n` of `isMumfordRegular_X₁_of_shortExact`. -/
private theorem isMumfordRegular_add_one_X₁_of_shortExact
    {T : ShortComplex (projectiveBundle S E.obj).Modules} (hT : T.ShortExact) {n : ℤ}
    (h₂ : isMumfordRegular E.obj (n + 1) T.X₂) (h₃ : isMumfordRegular E.obj n T.X₃)
    (hg : Epi ((Scheme.Modules.pushforward (projection S E.obj)).map
      (T.g ▷ (twistingSheaf S E.obj n).obj))) : isMumfordRegular E.obj (n + 1) T.X₁ :=
  isMumfordRegular_X₁_of_shortExact hT h₂ (by rwa [add_sub_cancel_right])
    (by rwa [add_sub_cancel_right])

/-- **Regularity of the syzygies.** If `F` is quasi-coherent and `0`-regular, then `Zₙ₋₁ F` is
`n`-regular. -/
theorem isMumfordRegular_quillenSyzygy (hF : isMumfordRegular E.obj 0 F) (n : ℕ) :
    isMumfordRegular E.obj n ((quillenSyzygy E.obj n).obj F) := by
  induction n with
  | zero => rwa [Nat.cast_zero, quillenSyzygy_zero_obj]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact isMumfordRegular_add_one_X₁_of_shortExact (T := quillenShortComplex E.obj F n)
      (shortExact_quillenShortComplex_of_isMumfordRegular n ih)
      (isMumfordRegular_quillenTerm n (by omega)) ih
      (isIso_map_quillenTermToSyzygy_app n).epi_of_iso

/-- **The short exact sequences of Quillen's resolution.** If `F` is quasi-coherent and `0`-regular,
then `0 ⟶ Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F ⟶ 0` is exact. -/
theorem shortExact_quillenShortComplex (hF : isMumfordRegular E.obj 0 F) (n : ℕ) :
    (quillenShortComplex E.obj F n).ShortExact :=
  shortExact_quillenShortComplex_of_isMumfordRegular n (isMumfordRegular_quillenSyzygy hF n)

/-- **Quillen's resolution.** If `F` is quasi-coherent and `0`-regular, then the augmentation
exhibits the complex `⋯ ⟶ π^*(T₁ F) ⊗ 𝒪(-1) ⟶ π^*(T₀ F) ⊗ 𝒪(0)` as a resolution of `F`. -/
theorem quasiIso_quillenAugmentation (hF : isMumfordRegular E.obj 0 F) :
    QuasiIso ((quillenAugmentation E.obj).app F) :=
  -- `quillenSyzygy E.obj 0` is the identity functor by definition, so `A 0` is `F`.
  ChainComplex.quasiIso_toSingle₀Equiv_symm_of_shortExact (K := (quillenComplex E.obj).obj F)
    (A := fun n ↦ (quillenSyzygy E.obj n).obj F) (fun n ↦ (quillenSyzygyToTerm E.obj n).app F)
    (fun n ↦ (quillenTermToSyzygy E.obj n).app F)
    (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E.obj F)
    (shortExact_quillenShortComplex hF) (quillenComplex_obj_d E.obj F)

/-! ### Vanishing beyond the rank -/

/-- **Vanishing for the syzygies.** If `F` is quasi-coherent and `0`-regular, then
`R^q π_*(Zₙ F ⊗ 𝒪(k)) = 0` for `k + q = n` with `q ≤ n`, including `q = 0`. -/
theorem isZero_higherDirectImage_quillenSyzygy_tensor_twistingSheaf
    (hF : isMumfordRegular E.obj 0 F) {n q : ℕ} {k : ℤ} (hk : k + q = n) (hq : q ≤ n) :
    IsZero (((projection S E.obj).higherDirectImage q).obj
      ((quillenSyzygy E.obj (n + 1)).obj F ⊗ (twistingSheaf S E.obj k).obj)) := by
  let P := Scheme.Modules.pushforward (projection S E.obj)
  induction q generalizing n k with
  | zero =>
    obtain rfl : k = n := by simpa using hk
    refine (((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mpr ?_
    -- `π_*(- ⊗ 𝒪(n))` is left exact and maps the evaluation on `Zₙ₋₁ F` to an isomorphism. The
    -- point of the image under `R` of the kernel fork of `Zₙ F` is `R.obj (Zₙ F)` by definition.
    let R := tensorRight (twistingSheaf S E.obj n).obj ⋙ P
    have : IsIso (R.map ((quillenTermToSyzygy E.obj n).app F)) :=
      isIso_map_quillenTermToSyzygy_app n
    exact KernelFork.IsLimit.isZero_of_mono
      (KernelFork.mapIsLimit _ (isLimitQuillenSyzygy E.obj F n) R)
  | succ q ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hT := (shortExact_quillenShortComplex hF (n + 1)).map_of_exact
      (tensorRight (twistingSheaf S E.obj k).obj)
    exact (P.rightDerived_exact₁ hT q (q + 1) rfl).isZero_X₂
      ((ih (n := n) (k := k) (by push_cast at hk; omega) (by omega)).eq_of_src _ _)
      ((isZero_higherDirectImage_tensor_twistingSheaf_of_isMumfordRegular_of_add_eq
        (isMumfordRegular_quillenTerm (F := F) (n + 1) (m := (n + 1 : ℕ)) le_rfl)
          q.succ_ne_zero hk).eq_of_tgt _ _)

/-- **Quillen's resolution is finite.** If `F` is quasi-coherent and `0`-regular and `E` has rank at
most `n`, then `Zₙ₋₁ F = 0`. -/
theorem isZero_quillenSyzygy (hF : isMumfordRegular E.obj 0 F) {n : ℕ}
    (hn : ∀ x, E.rank x ≤ n) : IsZero ((quillenSyzygy E.obj n).obj F) := by
  cases n with
  | zero =>
    have := (twistingSheaf S E.obj 0).isQuasicoherent_obj
    rw [quillenSyzygy_zero_obj]
    exact isZero_of_isMumfordRegular_of_isZero_pushforward (m := 0) hF
      ((((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mp
        (isZero_higherDirectImage_projection_of_rank_le E _ hn))
  | succ n =>
    refine isZero_of_isMumfordRegular_of_isZero_pushforward (m := n)
      (isMumfordRegular_iff.2 fun q _ ↦ ?_)
      ((((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mp
        (isZero_higherDirectImage_quillenSyzygy_tensor_twistingSheaf hF (by simp) (Nat.zero_le _)))
    have := (twistingSheaf S E.obj (n - q)).isQuasicoherent_obj
    rcases le_or_gt q n with h | h
    · exact isZero_higherDirectImage_quillenSyzygy_tensor_twistingSheaf hF (by ring) h
    · exact isZero_higherDirectImage_projection_of_rank_le E _ fun x ↦ (hn x).trans h

/-- If `F` is quasi-coherent and `0`-regular and `E` has rank at most `n`, then `Tₙ F = 0`. -/
theorem isZero_quillenCoefficient (hF : isMumfordRegular E.obj 0 F) {n : ℕ}
    (hn : ∀ x, E.rank x ≤ n) : IsZero ((quillenCoefficient E.obj n).obj F) :=
  isZero_quillenCoefficient_of_quillenSyzygy E.obj (isZero_quillenSyzygy hF hn)

/-- If `F` is quasi-coherent and `0`-regular and `E` has rank at most `n`, then the `n`-th term
`π^*(Tₙ F) ⊗ 𝒪(-n)` of Quillen's resolution is zero. -/
theorem isZero_quillenTerm (hF : isMumfordRegular E.obj 0 F) {n : ℕ} (hn : ∀ x, E.rank x ≤ n) :
    IsZero ((quillenTerm E.obj n).obj F) :=
  isZero_quillenTerm_of_quillenCoefficient E.obj (isZero_quillenCoefficient hF hn)

end Regular

/-! ### Exactness of the functors -/

section Exact

variable {E : FiniteLocallyFreeSheaf S} {T : ShortComplex (projectiveBundle S E.obj).Modules}

private theorem shortExact_map_quillenCoefficient_of_quillenSyzygy (n : ℕ)
    (h : (T.map (quillenSyzygy E.obj n)).ShortExact)
    (h₁ : isMumfordRegular E.obj n ((quillenSyzygy E.obj n).obj T.X₁)) :
    (T.map (quillenCoefficient E.obj n)).ShortExact :=
  -- By definition `quillenCoefficient E.obj n` is the composite of `quillenSyzygy E.obj n`, the
  -- twist and `π_*`, and `T.map` of a composite is the iterated `map`.
  (Scheme.Modules.pushforward (projection S E.obj)).shortExact_map_of_isZero_rightDerived_one
    (h.map_of_exact (tensorRight (twistingSheaf S E.obj n).obj))
    (isZero_higherDirectImage_tensor_twistingSheaf_of_isMumfordRegular h₁ one_ne_zero (by simp))

private theorem shortExact_map_quillenTerm_of_quillenCoefficient (n : ℕ)
    (h : (T.map (quillenCoefficient E.obj n)).ShortExact) :
    (T.map (quillenTerm E.obj n)).ShortExact :=
  -- By definition `quillenTerm E.obj n` is the composite of `quillenCoefficient E.obj n`, `π^*` and
  -- the twist, and `T.map` of a composite is the iterated `map`.
  h.map_of_exact (Scheme.Modules.pullback (projection S E.obj) ⋙
    tensorRight (twistingSheaf S E.obj (-n)).obj)

variable [T.X₁.IsQuasicoherent]

/-- **Exactness of the syzygies.** The functor `Zₙ₋₁` maps a short exact sequence of modules, the
first of which is quasi-coherent and `0`-regular, to a short exact sequence. -/
theorem shortExact_map_quillenSyzygy (hT : T.ShortExact) (h₁ : isMumfordRegular E.obj 0 T.X₁)
    (n : ℕ) : (T.map (quillenSyzygy E.obj n)).ShortExact := by
  induction n with
  | zero =>
    -- `quillenSyzygy E.obj 0` is the identity functor by definition, and `T.map (𝟭 _)` is `T`.
    exact hT
  | succ n ih =>
    have hterm := shortExact_map_quillenTerm_of_quillenCoefficient n
      (shortExact_map_quillenCoefficient_of_quillenSyzygy n ih
        (isMumfordRegular_quillenSyzygy h₁ n))
    have := ih.mono_f
    -- By definition the components of `T.mapNatTrans α` are those of `α` at the terms of `T`.
    have w (F) := quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E.obj F n
    have : Epi (T.mapNatTrans (quillenTermToSyzygy E.obj n)).τ₁ :=
      (shortExact_quillenShortComplex h₁ n).epi_g
    exact hterm.of_isLimit_kernelFork ih.exact (T.mapNatTrans (quillenTermToSyzygy E.obj n))
      (T.mapNatTrans (quillenSyzygyToTerm E.obj n))
      (ShortComplex.hom_ext _ _ (w T.X₁) (w T.X₂) (w T.X₃))
      (ShortComplex.isLimitMapNatTrans (fun F ↦ exact_quillenShortComplex E.obj F n) T _)

/-- **Exactness of the coefficients.** The functor `Tₙ` maps a short exact sequence of modules, the
first of which is quasi-coherent and `0`-regular, to a short exact sequence. -/
theorem shortExact_map_quillenCoefficient (hT : T.ShortExact)
    (h₁ : isMumfordRegular E.obj 0 T.X₁) (n : ℕ) :
    (T.map (quillenCoefficient E.obj n)).ShortExact :=
  shortExact_map_quillenCoefficient_of_quillenSyzygy n (shortExact_map_quillenSyzygy hT h₁ n)
    (isMumfordRegular_quillenSyzygy h₁ n)

/-- **Exactness of the terms.** The functor `F ↦ π^*(Tₙ F) ⊗ 𝒪(-n)` maps a short exact sequence of
modules, the first of which is quasi-coherent and `0`-regular, to a short exact sequence. -/
theorem shortExact_map_quillenTerm (hT : T.ShortExact) (h₁ : isMumfordRegular E.obj 0 T.X₁)
    (n : ℕ) : (T.map (quillenTerm E.obj n)).ShortExact :=
  shortExact_map_quillenTerm_of_quillenCoefficient n (shortExact_map_quillenCoefficient hT h₁ n)

end Exact

/-! ### Modules pulled back from the base -/

section Pullback

variable (E : FiniteLocallyFreeSheaf S) (N : S.Modules) [N.IsQuasicoherent]

/-- For a quasi-coherent module `N` on `S`, the evaluation `π^*(T₀ (π^* N)) ⊗ 𝒪(0) ⟶ π^* N` is an
isomorphism. -/
theorem isIso_quillenTermToSyzygy_zero_app_pullback :
    IsIso ((quillenTermToSyzygy E.obj 0).app
      ((Scheme.Modules.pullback (projection S E.obj)).obj N)) := by
  let e : (Scheme.Modules.pullback (projection S E.obj)).obj N ≅
      (Scheme.Modules.pullback (projection S E.obj)).obj N ⊗ (twistingSheaf S E.obj (-0)).obj :=
    (tensorRightTwistingSheafZeroIso S E.obj).symm.app _ ≪≫
      whiskerLeftIso _ (eqToIso (by rw [neg_zero]))
  rw [quillenTermToSyzygy_app]
  -- `quillenSyzygy E.obj 0` is the identity functor and `((0 : ℕ) : ℤ)` is `0`, both by definition.
  exact (NatTrans.isIso_app_iff_of_iso _ e).2
    (isIso_pullbackTwistAdjunction_counit_app_pullback_tensor_twistingSheaf E 0 N)

/-- For a quasi-coherent module `N` on `S`, the syzygies `Zₙ₋₁(π^* N)` vanish for `n ≠ 0`. -/
theorem isZero_quillenSyzygy_pullback {n : ℕ} (hn : n ≠ 0) :
    IsZero ((quillenSyzygy E.obj n).obj
      ((Scheme.Modules.pullback (projection S E.obj)).obj N)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction n with
  | zero =>
    have := isIso_quillenTermToSyzygy_zero_app_pullback E N
    -- The point of the kernel fork `c` is `Z₀(π^* N)` by definition.
    exact KernelFork.IsLimit.isZero_of_mono
      (c := KernelFork.ofι _ (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E.obj
        ((Scheme.Modules.pullback (projection S E.obj)).obj N) 0)) (isLimitQuillenSyzygy E.obj _ 0)
  | succ n ih =>
    exact IsZero.of_mono ((quillenSyzygyToTerm E.obj (n + 1)).app _)
      (isZero_quillenTerm_of_quillenCoefficient E.obj
        (isZero_quillenCoefficient_of_quillenSyzygy E.obj (ih (by simp))))

/-- For a quasi-coherent module `N` on `S`, the coefficients `Tₙ(π^* N)` vanish for `n ≠ 0`. -/
theorem isZero_quillenCoefficient_pullback {n : ℕ} (hn : n ≠ 0) :
    IsZero ((quillenCoefficient E.obj n).obj
      ((Scheme.Modules.pullback (projection S E.obj)).obj N)) :=
  isZero_quillenCoefficient_of_quillenSyzygy E.obj (isZero_quillenSyzygy_pullback E N hn)

/-- If the rank of `E` is nowhere zero, then `T₀(π^* N) ≅ N` for a quasi-coherent module `N` on `S`:
the isomorphism `T₀ ≅ π_*` followed by the inverse of the unit `N ⟶ π_* π^* N`. -/
def quillenCoefficientZeroPullbackIso (hE : ∀ x, E.rank x ≠ 0) :
    (quillenCoefficient E.obj 0).obj ((Scheme.Modules.pullback (projection S E.obj)).obj N) ≅ N :=
  have := isIso_pullbackPushforwardAdjunction_unit_app_projection E hE N
  (quillenCoefficientZeroIso E.obj).app _ ≪≫
    (asIso ((pullbackPushforwardAdjunction (projection S E.obj)).unit.app N)).symm

@[simp]
theorem quillenCoefficientZeroPullbackIso_inv (hE : ∀ x, E.rank x ≠ 0) :
    (quillenCoefficientZeroPullbackIso E N hE).inv =
      (pullbackPushforwardAdjunction (projection S E.obj)).unit.app N ≫
        (quillenCoefficientZeroIso E.obj).inv.app _ := (rfl)

/-- The isomorphism `T₀(π^* N) ≅ N` followed by the unit `N ⟶ π_* π^* N` is the isomorphism
`T₀ ≅ π_*` at `π^* N`. -/
@[reassoc]
theorem quillenCoefficientZeroPullbackIso_hom_comp_unit_app (hE : ∀ x, E.rank x ≠ 0) :
    (quillenCoefficientZeroPullbackIso E N hE).hom ≫
        (pullbackPushforwardAdjunction (projection S E.obj)).unit.app N =
      (quillenCoefficientZeroIso E.obj).hom.app _ := by
  rw [← Iso.eq_inv_comp, quillenCoefficientZeroPullbackIso_inv, Category.assoc,
    Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Category.comp_id]

/-- The isomorphism `T₀(π^* N) ≅ N` is natural in the quasi-coherent module `N`. -/
@[reassoc]
theorem quillenCoefficientZeroPullbackIso_hom_naturality (hE : ∀ x, E.rank x ≠ 0) {N N' : S.Modules}
    [N.IsQuasicoherent] [N'.IsQuasicoherent] (φ : N ⟶ N') :
    (quillenCoefficient E.obj 0).map ((Scheme.Modules.pullback (projection S E.obj)).map φ) ≫
        (quillenCoefficientZeroPullbackIso E N' hE).hom =
      (quillenCoefficientZeroPullbackIso E N hE).hom ≫ φ := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq,
    quillenCoefficientZeroPullbackIso_inv, quillenCoefficientZeroPullbackIso_inv, Category.assoc,
    ← NatTrans.naturality, ← Adjunction.unit_naturality_assoc]

end Pullback

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

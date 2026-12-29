/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Single
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Regularity.Basic
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Bundle
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Regularity.Generation
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.ProjectiveBundle.StructureSheaf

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

* `pullbackTwistAdjunction E n`: the adjunction between `π^*(-) ⊗ 𝒪(-n)` and `π_*(- ⊗ 𝒪(n))`;
* `quillenSyzygy E n`, `quillenCoefficient E n`, `quillenTerm E n`: the functors `Zₙ₋₁`, `Tₙ` and
  `F ↦ π^*(Tₙ F) ⊗ 𝒪(-n)`;
* `quillenShortComplex E F n`: the sequence `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`;
* `quillenComplex E`, `quillenAugmentation E`: the complex with terms `π^*(Tₙ F) ⊗ 𝒪(-n)` and its
  augmentation to `F`, natural in `F`;
* `quillenCoefficientZeroIso E`: the isomorphism `T₀ ≅ π_*`.

## Main results

* `epi_pullbackPushforwardAdjunction_unit_app_projection`,
  `isIso_pullbackPushforwardAdjunction_unit_app_projection`: for a quasi-coherent module `N` on `S`,
  the unit `N ⟶ π_* π^* N` is an epimorphism, and an isomorphism if the rank of `E` is nowhere zero;
* `isIso_map_pullbackTwistAdjunction_counit_app`, `isIso_pullbackTwistAdjunction_counit_app`: the
  functor `π_*(- ⊗ 𝒪(n))` maps the evaluation on a quasi-coherent module to an isomorphism, and the
  evaluation on `π^* N ⊗ 𝒪(-n)` is an isomorphism for quasi-coherent `N`;
* `isMumfordRegular_quillenSyzygy`: `Zₙ₋₁ F` is `n`-regular for `0`-regular `F`;
* `shortExact_quillenShortComplex`: `0 ⟶ Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F ⟶ 0` is exact;
* `isZero_quillenSyzygy`, `isZero_quillenCoefficient`, `isZero_quillenTerm`: if `E` has rank at most
  `n`, then `Zₙ₋₁ F`, `Tₙ F` and the `n`-th term of the resolution vanish;
* `quasiIso_quillenAugmentation`: the complex is a resolution of `F`;
* `shortExact_map_quillenSyzygy`, `shortExact_map_quillenCoefficient`: the functors `Zₙ₋₁` and `Tₙ`
  preserve short exact sequences whose first term is quasi-coherent and `0`-regular;
* `isZero_quillenCoefficient_pullback`, `quillenCoefficientZeroPullbackIso`: for a quasi-coherent
  module `N` on `S`, `Tₙ(π^* N) = 0` for `n ≠ 0`, and `T₀(π^* N) ≅ N` if the rank of `E` is nowhere
  zero.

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

/-- The functor `N ↦ π^* N ⊗ 𝒪(-n)` is left adjoint to `F ↦ π_*(F ⊗ 𝒪(n))`. -/
def pullbackTwistAdjunction (n : ℤ) :
    Scheme.Modules.pullback (projection S E) ⋙ tensorRight (twistingSheaf S E (-n)).obj ⊣
      tensorRight (twistingSheaf S E n).obj ⋙ Scheme.Modules.pushforward (projection S E) :=
  (pullbackPushforwardAdjunction (projection S E)).comp
    (tensorTwistingSheafAdjunction S E (neg_add_cancel n))

/-- The unit `N ⟶ π_*((π^* N ⊗ 𝒪(-n)) ⊗ 𝒪(n))` is the unit `N ⟶ π_* π^* N`, up to an
isomorphism. -/
theorem pullbackTwistAdjunction_unit_app (n : ℤ) (N : S.Modules) :
    (pullbackTwistAdjunction E n).unit.app N =
      (pullbackPushforwardAdjunction (projection S E)).unit.app N ≫
        (Scheme.Modules.pushforward (projection S E)).map
          ((tensorTwistingSheafAdjunction S E (neg_add_cancel n)).unit.app
            ((Scheme.Modules.pullback (projection S E)).obj N)) :=
  Adjunction.comp_unit_app _ _ N

/-- The evaluation `π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F` is the counit for `F ⊗ 𝒪(n)`, twisted by
`𝒪(-n)`, up to an isomorphism. -/
theorem pullbackTwistAdjunction_counit_app (n : ℤ) (F : (projectiveBundle S E).Modules) :
    (pullbackTwistAdjunction E n).counit.app F =
      (pullbackPushforwardAdjunction (projection S E)).counit.app
        (F ⊗ (twistingSheaf S E n).obj) ▷ (twistingSheaf S E (-n)).obj ≫
          (tensorTwistingSheafAdjunction S E (neg_add_cancel n)).counit.app F :=
  Adjunction.comp_counit_app _ _ F

/-- The kernel of the evaluation `π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F`, as a functor of `F`. The body is
exposed because the type of `kernel.ι` in `evaluationKernelι_app` has to match that of
`evaluationKernelι`. -/
@[expose, simps]
def evaluationKernel (n : ℤ) :
    (projectiveBundle S E).Modules ⥤ (projectiveBundle S E).Modules where
  obj F := kernel ((pullbackTwistAdjunction E n).counit.app F)
  map φ := kernel.map _ _ _ φ ((pullbackTwistAdjunction E n).counit.naturality φ).symm
  map_id F := (cancel_mono (kernel.ι _)).1 (by simp)
  map_comp φ ψ := (cancel_mono (kernel.ι _)).1 (by simp)

/-- The inclusion of the kernel of the evaluation `π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F`. -/
def evaluationKernelι (n : ℤ) : evaluationKernel E n ⟶
    (tensorRight (twistingSheaf S E n).obj ⋙ Scheme.Modules.pushforward (projection S E)) ⋙
      Scheme.Modules.pullback (projection S E) ⋙ tensorRight (twistingSheaf S E (-n)).obj where
  app F := kernel.ι ((pullbackTwistAdjunction E n).counit.app F)
  naturality _ _ _ := kernel.lift_ι _ _ _

@[simp]
theorem evaluationKernelι_app (n : ℤ) (F : (projectiveBundle S E).Modules) :
    (evaluationKernelι E n).app F = kernel.ι ((pullbackTwistAdjunction E n).counit.app F) := (rfl)

/-- **The syzygies of Quillen's resolution.** The functor `quillenSyzygy E n` is Quillen's `Zₙ₋₁`:
the identity for `n = 0`, and `Zₙ F` is the kernel of the evaluation
`π^* π_*(Zₙ₋₁ F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. The body is exposed because
`quillenSyzygyToTerm_app` and `quillenAugmentation_app_f_zero` equate morphisms whose types agree
only after unfolding it. -/
@[expose]
def quillenSyzygy : ℕ → (projectiveBundle S E).Modules ⥤ (projectiveBundle S E).Modules
  | 0 => 𝟭 _
  | n + 1 => quillenSyzygy n ⋙ evaluationKernel E n

@[simp]
theorem quillenSyzygy_zero : quillenSyzygy E 0 = 𝟭 _ := (rfl)

theorem quillenSyzygy_succ (n : ℕ) :
    quillenSyzygy E (n + 1) = quillenSyzygy E n ⋙ evaluationKernel E n := (rfl)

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

/-- The evaluation `π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. -/
def quillenTermToSyzygy (n : ℕ) : quillenTerm E n ⟶ quillenSyzygy E n :=
  Functor.whiskerLeft (quillenSyzygy E n) (pullbackTwistAdjunction E n).counit

/-- The inclusion `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n)`. -/
def quillenSyzygyToTerm (n : ℕ) : quillenSyzygy E (n + 1) ⟶ quillenTerm E n :=
  Functor.whiskerLeft (quillenSyzygy E n) (evaluationKernelι E n)

variable (F : (projectiveBundle S E).Modules)

/-- The evaluation `π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F` is the counit of `pullbackTwistAdjunction`. -/
theorem quillenTermToSyzygy_app (n : ℕ) :
    (quillenTermToSyzygy E n).app F =
      (pullbackTwistAdjunction E n).counit.app ((quillenSyzygy E n).obj F) := (rfl)

/-- The inclusion `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n)` is that of the kernel of the evaluation. -/
theorem quillenSyzygyToTerm_app (n : ℕ) :
    (quillenSyzygyToTerm E n).app F =
      kernel.ι ((pullbackTwistAdjunction E n).counit.app ((quillenSyzygy E n).obj F)) := (rfl)

@[reassoc (attr := simp)]
theorem quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app (n : ℕ) :
    (quillenSyzygyToTerm E n).app F ≫ (quillenTermToSyzygy E n).app F = 0 :=
  kernel.condition ((pullbackTwistAdjunction E n).counit.app ((quillenSyzygy E n).obj F))

instance mono_quillenSyzygyToTerm_app (n : ℕ) : Mono ((quillenSyzygyToTerm E n).app F) :=
  inferInstanceAs
    (Mono (kernel.ι ((pullbackTwistAdjunction E n).counit.app ((quillenSyzygy E n).obj F))))

/-- `Zₙ F` is the kernel of the evaluation `π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. -/
def isLimitQuillenSyzygy (n : ℕ) : IsLimit (KernelFork.ofι _
    (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E F n)) :=
  kernelIsKernel ((pullbackTwistAdjunction E n).counit.app ((quillenSyzygy E n).obj F))

/-- The sequence `Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F`. -/
abbrev quillenShortComplex (n : ℕ) : ShortComplex (projectiveBundle S E).Modules :=
  .mk _ _ (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E F n)

/-- The sequence `0 ⟶ Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F` is exact, for every module `F`. -/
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
    exact HomologicalComplex.to_single_hom_ext
      ((congrArg ((quillenTerm E 0).map φ ≫ ·) (h G)).trans
        (((quillenTermToSyzygy E 0).naturality φ).trans (congrArg (· ≫ φ) (h F).symm)))

@[simp]
theorem quillenAugmentation_app_f_zero :
    ((quillenAugmentation E).app F).f 0 = (quillenTermToSyzygy E 0).app F :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The isomorphism `T₀ ≅ π_*`. -/
def quillenCoefficientZeroIso :
    quillenCoefficient E 0 ≅ Scheme.Modules.pushforward (projection S E) :=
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
  have := (Scheme.Modules.pushforward (projection S E)).additive_of_preserves_binary_products
  exact inferInstanceAs (quillenSyzygy E n ⋙ tensorRight (twistingSheaf S E n).obj ⋙
    Scheme.Modules.pushforward (projection S E)).Additive

instance additive_quillenTerm_of_quillenSyzygy (n : ℕ) [(quillenSyzygy E n).Additive] :
    (quillenTerm E n).Additive :=
  inferInstanceAs (quillenCoefficient E n ⋙ Scheme.Modules.pullback (projection S E) ⋙
    tensorRight (twistingSheaf S E (-n)).obj).Additive

instance additive_quillenSyzygy (n : ℕ) : (quillenSyzygy E n).Additive := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 _).Additive
  | succ n ih =>
    exact ⟨fun {X Y f g} ↦ (cancel_mono ((quillenSyzygyToTerm E n).app Y)).1 (by
      simp [(quillenTerm E n).map_add])⟩

/-! ### Quasi-coherence -/

variable [E.IsFiniteType]

instance isQuasicoherent_quillenCoefficient_of_quillenSyzygy (n : ℕ)
    [((quillenSyzygy E n).obj F).IsQuasicoherent] :
    ((quillenCoefficient E n).obj F).IsQuasicoherent := by
  have := (twistingSheaf S E n).isQuasicoherent_obj
  exact inferInstanceAs ((Scheme.Modules.pushforward (projection S E)).obj
    ((quillenSyzygy E n).obj F ⊗ (twistingSheaf S E n).obj)).IsQuasicoherent

instance isQuasicoherent_quillenTerm_of_quillenCoefficient (n : ℕ)
    [((quillenCoefficient E n).obj F).IsQuasicoherent] :
    ((quillenTerm E n).obj F).IsQuasicoherent := by
  have := (twistingSheaf S E (-n)).isQuasicoherent_obj
  exact inferInstanceAs ((Scheme.Modules.pullback (projection S E)).obj
    ((quillenCoefficient E n).obj F) ⊗ (twistingSheaf S E (-n)).obj).IsQuasicoherent

/-- If `F` is quasi-coherent, then so is `Zₙ₋₁ F`. -/
instance isQuasicoherent_quillenSyzygy (n : ℕ) [F.IsQuasicoherent] :
    ((quillenSyzygy E n).obj F).IsQuasicoherent := by
  induction n with
  | zero => assumption
  | succ n ih =>
    exact (Scheme.Modules.isQuasicoherent _).prop_of_isLimit_kernelFork
      (f := (quillenTermToSyzygy E n).app F)
      (k := KernelFork.ofι _ (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E F n))
      (isLimitQuillenSyzygy E F n) (isQuasicoherent_quillenTerm_of_quillenCoefficient E F n) ih

end Definition

/-! ### The unit and the evaluation on quasi-coherent modules -/

section Unit

variable (E : FiniteLocallyFreeSheaf S)

/-- The projection morphism `N ⊗ π_* 𝒪 ⟶ π_*(π^* N ⊗ 𝒪)` is an isomorphism for quasi-coherent
`N`. -/
private theorem isIso_tensorPushforwardHom_projection (N : S.Modules) [N.IsQuasicoherent] :
    IsIso ((projection S E.obj).tensorPushforwardHom N (𝟙_ _)) := by
  have : PreservesFiniteLimits (Scheme.Modules.pullback (projection S E.obj) ⋙
      tensorRight (𝟙_ (projectiveBundle S E.obj).Modules)) :=
    preservesFiniteLimits_of_natIso
      (Functor.isoWhiskerLeft (Scheme.Modules.pullback (projection S E.obj))
        (rightUnitorNatIso _)).symm
  exact (projection S E.obj).isIso_tensorPushforwardHom_of_isQuasicoherent (𝟙_ _)
    (fun q hq ↦ (isZero_higherDirectImage_twistingSheaf E hq (n := 0) fun x hx ↦ by
      rw [hx]; push_cast; omega).of_iso (((projection S E.obj).higherDirectImage q).mapIso
        ((SheafOfModules.isInvertible _).ι.mapIso (tensorUnitIsoTwistingSheafZero S E.obj)))) N

/-- **The unit on quasi-coherent modules.** For a vector bundle `E` of any rank and a quasi-coherent
module `N` on `S`, the unit `N ⟶ π_* π^* N` is an epimorphism. -/
theorem epi_pullbackPushforwardAdjunction_unit_app_projection (N : S.Modules) [N.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction (projection S E.obj)).unit.app N) :=
  have := isIso_tensorPushforwardHom_projection E N
  (projection S E.obj).epi_pullbackPushforwardAdjunction_unit_app_of_epi_tensorPushforwardHom N
    (epi_unitToPushforwardObjUnit_projection E)

/-- **The unit on quasi-coherent modules is an isomorphism** `N ≅ π_* π^* N`, if the rank of the
vector bundle `E` is nowhere zero. -/
theorem isIso_pullbackPushforwardAdjunction_unit_app_projection (hE : ∀ x, E.rank x ≠ 0)
    (N : S.Modules) [N.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction (projection S E.obj)).unit.app N) :=
  have := isIso_tensorPushforwardHom_projection E N
  (projection S E.obj).isIso_pullbackPushforwardAdjunction_unit_app_of_isIso_tensorPushforwardHom N
    (isIso_unitToPushforwardObjUnit_projection E hE)

/-- For a quasi-coherent module `N` on `S`, the unit `N ⟶ π_*((π^* N ⊗ 𝒪(-n)) ⊗ 𝒪(n))` is an
epimorphism. -/
theorem epi_pullbackTwistAdjunction_unit_app (n : ℤ) (N : S.Modules) [N.IsQuasicoherent] :
    Epi ((pullbackTwistAdjunction E.obj n).unit.app N) := by
  rw [pullbackTwistAdjunction_unit_app]
  have h := epi_pullbackPushforwardAdjunction_unit_app_projection E N
  exact epi_comp' h inferInstance

/-- For quasi-coherent `F`, the functor `π_*(- ⊗ 𝒪(n))` maps the evaluation
`π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F` to an isomorphism. -/
theorem isIso_map_pullbackTwistAdjunction_counit_app (n : ℤ)
    (F : (projectiveBundle S E.obj).Modules) [F.IsQuasicoherent] :
    IsIso ((tensorRight (twistingSheaf S E.obj n).obj ⋙
      Scheme.Modules.pushforward (projection S E.obj)).map
        ((pullbackTwistAdjunction E.obj n).counit.app F)) := by
  have := (twistingSheaf S E.obj n).isQuasicoherent_obj
  let N := (Scheme.Modules.pushforward (projection S E.obj)).obj
    (F ⊗ (twistingSheaf S E.obj n).obj)
  have := epi_pullbackTwistAdjunction_unit_app E n N
  have h := (pullbackTwistAdjunction E.obj n).right_triangle_components F
  have : IsSplitMono ((pullbackTwistAdjunction E.obj n).unit.app N) := ⟨⟨_, h⟩⟩
  have : IsIso ((pullbackTwistAdjunction E.obj n).unit.app N) := isIso_of_epi_of_isSplitMono _
  exact IsIso.of_isIso_fac_left (f := (pullbackTwistAdjunction E.obj n).unit.app N) h

/-- The evaluation `π^* π_*(L ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ L` is an isomorphism for `L = π^* N ⊗ 𝒪(-n)` with
`N` quasi-coherent. -/
theorem isIso_pullbackTwistAdjunction_counit_app (n : ℤ) (N : S.Modules)
    [N.IsQuasicoherent] :
    IsIso ((pullbackTwistAdjunction E.obj n).counit.app
      ((Scheme.Modules.pullback (projection S E.obj) ⋙
        tensorRight (twistingSheaf S E.obj (-n)).obj).obj N)) := by
  let L := Scheme.Modules.pullback (projection S E.obj) ⋙
    tensorRight (twistingSheaf S E.obj (-n)).obj
  have := epi_pullbackTwistAdjunction_unit_app E n N
  have h := (pullbackTwistAdjunction E.obj n).left_triangle_components N
  have : Epi (L.map ((pullbackTwistAdjunction E.obj n).unit.app N)) := inferInstance
  have : IsSplitMono (L.map ((pullbackTwistAdjunction E.obj n).unit.app N)) := ⟨⟨_, h⟩⟩
  have := isIso_of_epi_of_isSplitMono (L.map ((pullbackTwistAdjunction E.obj n).unit.app N))
  exact IsIso.of_isIso_fac_left (f := L.map ((pullbackTwistAdjunction E.obj n).unit.app N)) h

end Unit

/-! ### The resolution of a regular sheaf -/

section Regular

variable {E : FiniteLocallyFreeSheaf S} {F : (projectiveBundle S E.obj).Modules}
  [F.IsQuasicoherent]

/-- The evaluation `π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F` is an epimorphism for `F` quasi-coherent and
`n`-regular. -/
theorem epi_pullbackTwistAdjunction_counit_app {n : ℤ} (hF : isMumfordRegular E.obj n F) :
    Epi ((pullbackTwistAdjunction E.obj n).counit.app F) := by
  have := epi_counit_app_tensor_twistingSheaf_of_isMumfordRegular hF le_rfl
  rw [pullbackTwistAdjunction_counit_app]
  exact epi_comp' ((tensorRight (twistingSheaf S E.obj (-n)).obj).map_epi _) inferInstance

/-- A quasi-coherent `m`-regular module `F` with `π_*(F ⊗ 𝒪(m)) = 0` is zero. -/
theorem isZero_of_isMumfordRegular_of_isZero_pushforward {m : ℤ} (hF : isMumfordRegular E.obj m F)
    (h : IsZero ((Scheme.Modules.pushforward (projection S E.obj)).obj
      (F ⊗ (twistingSheaf S E.obj m).obj))) : IsZero F :=
  have := epi_pullbackTwistAdjunction_counit_app hF
  IsZero.of_epi ((pullbackTwistAdjunction E.obj m).counit.app F)
    ((Scheme.Modules.pullback (projection S E.obj) ⋙
      tensorRight (twistingSheaf S E.obj (-m)).obj).map_isZero h)

/-- The `n`-th term `π^*(Tₙ F) ⊗ 𝒪(-n)` is `m`-regular for `n ≤ m`. -/
theorem isMumfordRegular_quillenTerm (n : ℕ) {m : ℤ} (hm : n ≤ m) :
    isMumfordRegular E.obj m ((quillenTerm E.obj n).obj F) :=
  isMumfordRegular_pullback_tensor_twistingSheaf E ((quillenCoefficient E.obj n).obj F) (by omega)

private theorem shortExact_quillenShortComplex_of_isMumfordRegular (n : ℕ)
    (h : isMumfordRegular E.obj n ((quillenSyzygy E.obj n).obj F)) :
    (quillenShortComplex E.obj F n).ShortExact where
  exact := exact_quillenShortComplex E.obj F n
  mono_f := mono_quillenSyzygyToTerm_app E.obj F n
  epi_g := epi_pullbackTwistAdjunction_counit_app h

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
  | zero => rw [Nat.cast_zero]; exact hF
  | succ n ih =>
    rw [Nat.cast_succ]
    exact isMumfordRegular_add_one_X₁_of_shortExact (T := quillenShortComplex E.obj F n)
      (shortExact_quillenShortComplex_of_isMumfordRegular n ih)
      (isMumfordRegular_quillenTerm n (by omega)) ih
      (@IsIso.epi_of_iso _ _ _ _ _
        (isIso_map_pullbackTwistAdjunction_counit_app E n ((quillenSyzygy E.obj n).obj F)))

/-- **The short exact sequences of Quillen's resolution.** If `F` is quasi-coherent and `0`-regular,
then `0 ⟶ Zₙ F ⟶ π^*(Tₙ F) ⊗ 𝒪(-n) ⟶ Zₙ₋₁ F ⟶ 0` is exact. -/
theorem shortExact_quillenShortComplex (hF : isMumfordRegular E.obj 0 F) (n : ℕ) :
    (quillenShortComplex E.obj F n).ShortExact :=
  shortExact_quillenShortComplex_of_isMumfordRegular n (isMumfordRegular_quillenSyzygy hF n)

/-- **Quillen's resolution.** If `F` is quasi-coherent and `0`-regular, then the augmentation
exhibits the complex `⋯ ⟶ π^*(T₁ F) ⊗ 𝒪(-1) ⟶ π^*(T₀ F) ⊗ 𝒪(0)` as a resolution of `F`. -/
theorem quasiIso_quillenAugmentation (hF : isMumfordRegular E.obj 0 F) :
    QuasiIso ((quillenAugmentation E.obj).app F) :=
  ChainComplex.quasiIso_toSingle₀Equiv_symm_of_shortExact (K := (quillenComplex E.obj).obj F)
    (A := fun n ↦ (quillenSyzygy E.obj n).obj F) (fun n ↦ (quillenSyzygyToTerm E.obj n).app F)
    (fun n ↦ (quillenTermToSyzygy E.obj n).app F)
    (quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app E.obj F)
    (shortExact_quillenShortComplex hF) (quillenComplex_obj_d E.obj F)

/-! ### Vanishing beyond the rank -/

/-- **Vanishing for the syzygies.** If `F` is quasi-coherent and `0`-regular, then
`R^q π_*(Zₙ F ⊗ 𝒪(k)) = 0` for `k + q = n` with `q ≤ n`, including `q = 0`. -/
theorem isZero_higherDirectImage_quillenSyzygy_tensor (hF : isMumfordRegular E.obj 0 F) {n q : ℕ}
    {k : ℤ} (hk : k + q = n) (hq : q ≤ n) :
    IsZero (((projection S E.obj).higherDirectImage q).obj
      ((quillenSyzygy E.obj (n + 1)).obj F ⊗ (twistingSheaf S E.obj k).obj)) := by
  let P := Scheme.Modules.pushforward (projection S E.obj)
  have : P.Additive := P.additive_of_preserves_binary_products
  induction q generalizing n k with
  | zero =>
    obtain rfl : k = n := by simpa using hk
    refine (((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mpr ?_
    -- `π_*(- ⊗ 𝒪(n))` is left exact and maps the evaluation on `Zₙ₋₁ F` to an isomorphism.
    let R := tensorRight (twistingSheaf S E.obj n).obj ⋙ P
    have : IsIso (R.map ((quillenTermToSyzygy E.obj n).app F)) :=
      isIso_map_pullbackTwistAdjunction_counit_app E n ((quillenSyzygy E.obj n).obj F)
    exact IsZero.of_mono_eq_zero (R.map ((quillenSyzygyToTerm E.obj n).app F))
      ((cancel_mono (R.map ((quillenTermToSyzygy E.obj n).app F))).1 (by
        rw [← R.map_comp, quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app, R.map_zero,
          zero_comp]))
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
    exact isZero_of_isMumfordRegular_of_isZero_pushforward (m := 0) hF
      ((((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mp
        (isZero_higherDirectImage_projection_of_rank_le E _ hn))
  | succ n =>
    refine isZero_of_isMumfordRegular_of_isZero_pushforward (m := n)
      (isMumfordRegular_iff.2 fun q _ ↦ ?_)
      ((((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mp
        (isZero_higherDirectImage_quillenSyzygy_tensor hF (by simp) (Nat.zero_le _)))
    have := (twistingSheaf S E.obj (n - q)).isQuasicoherent_obj
    rcases le_or_gt q n with h | h
    · exact isZero_higherDirectImage_quillenSyzygy_tensor hF (by ring) h
    · exact isZero_higherDirectImage_projection_of_rank_le E _ fun x ↦ (hn x).trans h

/-- If `F` is quasi-coherent and `0`-regular and `E` has rank at most `n`, then `Tₙ F = 0`. -/
theorem isZero_quillenCoefficient (hF : isMumfordRegular E.obj 0 F) {n : ℕ}
    (hn : ∀ x, E.rank x ≤ n) : IsZero ((quillenCoefficient E.obj n).obj F) :=
  (tensorRight (twistingSheaf S E.obj n).obj ⋙
    Scheme.Modules.pushforward (projection S E.obj)).map_isZero (isZero_quillenSyzygy hF hn)

/-- If `F` is quasi-coherent and `0`-regular and `E` has rank at most `n`, then the `n`-th term
`π^*(Tₙ F) ⊗ 𝒪(-n)` of Quillen's resolution is zero. -/
theorem isZero_quillenTerm (hF : isMumfordRegular E.obj 0 F) {n : ℕ} (hn : ∀ x, E.rank x ≤ n) :
    IsZero ((quillenTerm E.obj n).obj F) :=
  (Scheme.Modules.pullback (projection S E.obj) ⋙
    tensorRight (twistingSheaf S E.obj (-n)).obj).map_isZero (isZero_quillenCoefficient hF hn)

end Regular

/-! ### Exactness of the functors -/

section Exact

variable {E : FiniteLocallyFreeSheaf S} {T : ShortComplex (projectiveBundle S E.obj).Modules}

private theorem shortExact_map_quillenCoefficient_of_quillenSyzygy (n : ℕ)
    (h : (T.map (quillenSyzygy E.obj n)).ShortExact)
    (h₁ : isMumfordRegular E.obj n ((quillenSyzygy E.obj n).obj T.X₁)) :
    (T.map (quillenCoefficient E.obj n)).ShortExact :=
  have := (Scheme.Modules.pushforward (projection S E.obj)).additive_of_preserves_binary_products
  (Scheme.Modules.pushforward (projection S E.obj)).shortExact_map_of_isZero_rightDerived_one
    (h.map_of_exact (tensorRight (twistingSheaf S E.obj n).obj))
    (isZero_higherDirectImage_tensor_twistingSheaf_of_isMumfordRegular h₁ one_ne_zero (by simp))

variable [T.X₁.IsQuasicoherent]

/-- **Exactness of the syzygies.** The functor `Zₙ₋₁` maps a short exact sequence of modules, the
first of which is quasi-coherent and `0`-regular, to a short exact sequence. -/
theorem shortExact_map_quillenSyzygy (hT : T.ShortExact) (h₁ : isMumfordRegular E.obj 0 T.X₁)
    (n : ℕ) : (T.map (quillenSyzygy E.obj n)).ShortExact := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    have hterm : (T.map (quillenTerm E.obj n)).ShortExact :=
      (shortExact_map_quillenCoefficient_of_quillenSyzygy n ih
        (isMumfordRegular_quillenSyzygy h₁ n)).map_of_exact
          (Scheme.Modules.pullback (projection S E.obj) ⋙
            tensorRight (twistingSheaf S E.obj (-n)).obj)
    have := ih.mono_f
    have : Epi (T.mapNatTrans (quillenTermToSyzygy E.obj n)).τ₁ :=
      (shortExact_quillenShortComplex h₁ n).epi_g
    exact hterm.of_isLimit_kernelFork ih.exact (T.mapNatTrans (quillenTermToSyzygy E.obj n))
      (T.mapNatTrans (quillenSyzygyToTerm E.obj n)) (isLimitQuillenSyzygy E.obj T.X₁ n)
      (isLimitQuillenSyzygy E.obj T.X₂ n) (isLimitQuillenSyzygy E.obj T.X₃ n)

/-- **Exactness of the coefficients.** The functor `Tₙ` maps a short exact sequence of modules, the
first of which is quasi-coherent and `0`-regular, to a short exact sequence. -/
theorem shortExact_map_quillenCoefficient (hT : T.ShortExact)
    (h₁ : isMumfordRegular E.obj 0 T.X₁) (n : ℕ) :
    (T.map (quillenCoefficient E.obj n)).ShortExact :=
  shortExact_map_quillenCoefficient_of_quillenSyzygy n (shortExact_map_quillenSyzygy hT h₁ n)
    (isMumfordRegular_quillenSyzygy h₁ n)

end Exact

/-! ### Modules pulled back from the base -/

section Pullback

variable (E : FiniteLocallyFreeSheaf S) (N : S.Modules) [N.IsQuasicoherent]

/-- For a quasi-coherent module `N` on `S`, the evaluation `π^*(T₀ (π^* N)) ⊗ 𝒪(0) ⟶ π^* N` is an
isomorphism. -/
theorem isIso_quillenTermToSyzygy_zero_app_pullback :
    IsIso ((quillenTermToSyzygy E.obj 0).app
      ((Scheme.Modules.pullback (projection S E.obj)).obj N)) := by
  have := isIso_pullbackTwistAdjunction_counit_app E 0 N
  have e : (Scheme.Modules.pullback (projection S E.obj) ⋙
      tensorRight (twistingSheaf S E.obj (-0)).obj).obj N ≅
        (Scheme.Modules.pullback (projection S E.obj)).obj N :=
    whiskerLeftIso _ (eqToIso (by rw [neg_zero])) ≪≫
      (tensorRightTwistingSheafZeroIso S E.obj).app _
  exact (NatTrans.isIso_app_iff_of_iso (pullbackTwistAdjunction E.obj 0).counit e).1 this

/-- For a quasi-coherent module `N` on `S`, the syzygies `Zₙ₋₁(π^* N)` vanish for `n ≠ 0`. -/
theorem isZero_quillenSyzygy_pullback {n : ℕ} (hn : n ≠ 0) :
    IsZero ((quillenSyzygy E.obj n).obj
      ((Scheme.Modules.pullback (projection S E.obj)).obj N)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction n with
  | zero =>
    have := isIso_quillenTermToSyzygy_zero_app_pullback E N
    exact IsZero.of_mono_eq_zero ((quillenSyzygyToTerm E.obj 0).app _)
      ((cancel_mono ((quillenTermToSyzygy E.obj 0).app _)).1 (by
        rw [quillenSyzygyToTerm_app_comp_quillenTermToSyzygy_app, zero_comp]))
  | succ n ih =>
    exact IsZero.of_mono ((quillenSyzygyToTerm E.obj (n + 1)).app _)
      (((tensorRight (twistingSheaf S E.obj (n + 1 : ℕ)).obj ⋙
        Scheme.Modules.pushforward (projection S E.obj)) ⋙
          Scheme.Modules.pullback (projection S E.obj) ⋙
            tensorRight (twistingSheaf S E.obj (-(n + 1 : ℕ))).obj).map_isZero (ih (by simp)))

/-- For a quasi-coherent module `N` on `S`, the coefficients `Tₙ(π^* N)` vanish for `n ≠ 0`. -/
theorem isZero_quillenCoefficient_pullback {n : ℕ} (hn : n ≠ 0) :
    IsZero ((quillenCoefficient E.obj n).obj
      ((Scheme.Modules.pullback (projection S E.obj)).obj N)) :=
  (tensorRight (twistingSheaf S E.obj n).obj ⋙
    Scheme.Modules.pushforward (projection S E.obj)).map_isZero
      (isZero_quillenSyzygy_pullback E N hn)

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

end Pullback

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

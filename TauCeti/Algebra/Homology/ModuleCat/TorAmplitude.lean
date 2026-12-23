/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Tor amplitude of complexes of modules

Let `A` be a commutative ring. A perfect object of the derived category of `A`-modules is
represented by a bounded complex of finitely generated projective modules. These are flat, so the
object has finite Tor amplitude.

A bounded complex with finitely generated cohomology need not have finite Tor amplitude. For example
`ℤ/2` as a module over `ℤ/4` does not: in the short exact sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` the
outer terms are equal, so if `ℤ/2` had finite Tor amplitude it would have Tor amplitude in `[0, 0]`.
Tensoring with `ℤ/2` would then give a short exact sequence `0 → T → ℤ/2 → T → 0`, which is
impossible because `2` is not a square.

## Main results

* `TauCeti.DerivedDeRham.IsPerfect.finiteTorAmplitude`: perfect objects have finite Tor amplitude.
* `ModuleCat.not_finiteTorAmplitude_of_shortExact`: a module `M` whose number of elements is not a
  square, in a short exact sequence `0 → M → A → M → 0`, does not have finite Tor amplitude.
* `ModuleCat.zmodTwo`, `ModuleCat.not_finiteTorAmplitude_zmodTwo`: `ℤ/2` does not have finite Tor
  amplitude over `ℤ/4`.

## References

* The Stacks Project, More on Algebra, Tag 0658.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory
open scoped MonoidalCategory

universe w u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- A perfect object of the derived category of modules over a commutative ring has finite Tor
amplitude. -/
theorem IsPerfect.finiteTorAmplitude {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : IsPerfect A K) : finiteTorAmplitude (ModuleCat.{u} A) K := by
  obtain ⟨P, a, b, _, _, _, hP, ⟨e⟩⟩ := (isPerfect_iff K).1 hK
  have (i : ℤ) : PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i)) :=
    (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).1 inferInstance
  exact (DerivedCategory.finiteTorAmplitude _).prop_of_iso e
    (torAmplitude_le_finiteTorAmplitude a b _ (torAmplitude_Q_obj_of_flat P))

end TauCeti.DerivedDeRham

namespace ModuleCat

/-- Let `M` be a finite module over a commutative ring `A` whose number of elements is not a square,
in a short exact sequence `0 → M → A → M → 0`. (`M` is finite since `Nat.card` of an infinite type
is the square `0`.) Then `M` does not have finite Tor amplitude. -/
theorem not_finiteTorAmplitude_of_shortExact {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] {M : ModuleCat.{u} A} (hM : ¬ IsSquare (Nat.card M))
    {f : M ⟶ 𝟙_ (ModuleCat.{u} A)} {g : 𝟙_ (ModuleCat.{u} A) ⟶ M} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    ¬ finiteTorAmplitude (ModuleCat.{u} A) ((singleFunctor _ 0).obj M) := by
  intro h
  have h₀ : torAmplitude (ModuleCat.{u} A) 0 0 ((singleFunctor _ 0).obj M) :=
    torAmplitude_obj₁_of_iso_of_distTriang hS.singleTriangle_distinguished (Iso.refl _) h
      (torAmplitude_singleFunctor_obj_tensorUnit _)
  -- Derived tensor product with `M` gives a short exact sequence `0 → T → M → T → 0`.
  let N := (singleFunctor (ModuleCat.{u} A) 0).obj M
  let F := (TauCeti.derivedTensor (ModuleCat.{u} A)).flip.obj N ⋙ homologyFunctor _ 0
  have hT := hS.singleTriangle_distinguished
  have hzero (m : ℤ) (hm : m ≠ 0) : IsZero (F.obj (N⟦m⟧)) :=
    torAmplitude_iff.1 ((torAmplitude_shift_iff (a := -m) (b := -m) m).2 (by simpa using h₀)) M 0
      (by lia)
  let α : F.obj N ⟶ F.obj ((singleFunctor _ 0).obj (𝟙_ (ModuleCat.{u} A))) :=
    F.map hS.singleTriangle.mor₁
  let β : F.obj ((singleFunctor _ 0).obj (𝟙_ (ModuleCat.{u} A))) ⟶ F.obj N :=
    F.map hS.singleTriangle.mor₂
  have hα : Function.Injective α := (ModuleCat.mono_iff_injective _).1
    ((F.map_distinguished_exact _ (inv_rot_of_distTriang _ hT)).mono_g
      ((hzero (-1) (by lia)).eq_of_src _ _))
  have hβ : Function.Surjective β := (ModuleCat.epi_iff_surjective _).1
    ((F.map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f
      ((hzero 1 (by lia)).eq_of_tgt _ _))
  have hαβ : LinearMap.range α.hom = LinearMap.ker β.hom :=
    (F.map_distinguished_exact _ hT).moduleCat_range_eq_ker
  let e : F.obj ((singleFunctor _ 0).obj (𝟙_ (ModuleCat.{u} A))) ≅ M :=
    (homologyFunctor _ 0).mapIso ((TauCeti.derivedTensorLeftUnitor (ModuleCat.{u} A)).app N) ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app M
  have hcard : Nat.card M = Nat.card (F.obj N) * Nat.card (F.obj N) := by
    rw [← Nat.card_congr e.toLinearEquiv.toEquiv,
      Submodule.card_eq_card_quotient_mul_card (LinearMap.ker β.hom),
      Nat.card_congr (β.hom.quotKerEquivOfSurjective hβ).toEquiv, ← hαβ,
      ← Nat.card_congr (LinearEquiv.ofInjective α.hom hα).toEquiv]
  exact hM ⟨_, hcard⟩

/-- The `ℤ/4`-module `ℤ/2`, with scalars acting through the ring homomorphism `ℤ/4 → ℤ/2`. -/
@[expose] def zmodTwo : ModuleCat.{0} (ZMod 4) :=
  @ModuleCat.of (ZMod 4) _ (ZMod 2) _
    (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toModule

instance finite_zmodTwo : Module.Finite (ZMod 4) zmodTwo :=
  have : Finite zmodTwo := inferInstanceAs (Finite (ZMod 2))
  .of_finite

/-- The `ℤ/4`-module `ℤ/2`, placed in degree `0`, does not have finite Tor amplitude: it is the
kernel and the cokernel of multiplication by `2` on `ℤ/4`. -/
theorem not_finiteTorAmplitude_zmodTwo [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))] :
    ¬ finiteTorAmplitude (ModuleCat.{0} (ZMod 4)) ((singleFunctor _ 0).obj zmodTwo) := by
  let : Module (ZMod 4) (ZMod 2) := (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toModule
  let f : ZMod 2 →ₗ[ZMod 4] ZMod 4 :=
    { toFun := ![0, 2], map_add' := by decide, map_smul' := by decide }
  let g : ZMod 4 →ₗ[ZMod 4] ZMod 2 :=
    { toFun := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
      map_add' := by decide, map_smul' := by decide }
  have hf : Function.Injective f := by decide
  have hg : Function.Surjective g := by decide
  have hfg : ∀ x, g x = 0 ↔ ∃ y, f y = x := by decide
  -- By definition, `zmodTwo` is `ZMod 2` with the module structure above.
  change ¬ finiteTorAmplitude _ ((singleFunctor _ 0).obj (ModuleCat.of (ZMod 4) (ZMod 2)))
  refine not_finiteTorAmplitude_of_shortExact (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g)
    (w := ?_) (by simpa using Nat.prime_two.prime.not_isSquare) ?_
  · ext x
    exact (hfg _).2 ⟨x, rfl⟩
  · exact ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hfg)
      ((ModuleCat.mono_iff_injective _).2 hf) ((ModuleCat.epi_iff_surjective _).2 hg)

end ModuleCat

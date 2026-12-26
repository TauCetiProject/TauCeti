/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.ModuleCat.Extend
import TauCeti.GroupTheory.Index.Exact

/-!
# Tor amplitude of complexes of modules

Let `A` be a commutative ring. A perfect object of the derived category of `A`-modules is
represented by a bounded complex of finitely generated projective modules. These are flat, so the
object has finite Tor amplitude.

A bounded complex with finitely generated cohomology need not have finite Tor amplitude. Let
`0 → M → A → M → 0` be a short exact sequence of modules. Its outer terms are equal, so if `M` had
finite Tor amplitude it would have Tor amplitude in `[0, 0]`. Tensoring with `M` would then give a
short exact sequence `0 → T → M → T → 0`, which is impossible if the number of elements of `M` is
not a square. For example `ℤ/2` as a module over `ℤ/4` does not have finite Tor amplitude; see
`TauCeti.Examples.Algebra.Homology.ModuleCat.TorAmplitude`.

## Main results

* `TauCeti.DerivedDeRham.IsPerfect.finiteTorAmplitude`: perfect objects have finite Tor amplitude.
* `CochainComplex.torAmplitude_Q_obj_extend_embeddingUpNat`: a complex of flat modules in degrees
  `0, …, n` has Tor amplitude in `[0, n]`.
* `ModuleCat.not_finiteTorAmplitude_of_shortExact`: a module `M` whose number of elements is not a
  square, in a short exact sequence `0 → M → A → M → 0`, does not have finite Tor amplitude.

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
  exact (DerivedCategory.finiteTorAmplitude _).prop_of_iso e
    (torAmplitude_le_finiteTorAmplitude a b _ (torAmplitude_Q_obj_of_flat P))

end TauCeti.DerivedDeRham

namespace CochainComplex

/-- A cochain complex of flat modules indexed by `ℕ` that is zero above degree `n`, extended by zero
to a complex indexed by `ℤ`, has Tor amplitude in `[0, n]`. -/
theorem torAmplitude_Q_obj_extend_embeddingUpNat {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] {K : CochainComplex (ModuleCat.{u} A) ℕ}
    [∀ i, Module.Flat A (K.X i)] {n : ℕ} (hK : ∀ i, n < i → IsZero (K.X i)) :
    torAmplitude (ModuleCat.{u} A) 0 n (Q.obj (K.extend ComplexShape.embeddingUpNat)) :=
  have := isStrictlyLE_extend_embeddingUpNat hK
  have := K.flat_extend_X ComplexShape.embeddingUpNat
  torAmplitude_Q_obj_of_flat _

end CochainComplex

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
    torAmplitude_iff.1 (show torAmplitude _ (-m) (-m) (N⟦m⟧) by simpa using h₀) M 0 (by lia)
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
    rw [← Nat.card_congr e.toLinearEquiv.toEquiv]
    exact AddMonoidHom.card_eq_card_mul_card_of_exact α.hom.toAddMonoidHom β.hom.toAddMonoidHom hα
      (congrArg Submodule.toAddSubgroup hαβ) hβ
  exact hM ⟨_, hcard⟩

end ModuleCat

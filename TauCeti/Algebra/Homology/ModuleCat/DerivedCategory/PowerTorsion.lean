/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Compact

import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Maps from compact objects to power torsion objects

Let `A` be a commutative ring, `f` an element of `A`, and `N` an object of the derived category
`D(A)` whose cohomology modules are `f`-power torsion: each element of each cohomology module is
killed by some power of `f`. Then every map from a compact object `E` of `D(A)` to `N` is killed
by a power of `f` (`TauCeti.IsCompactForCoproducts.exists_pow_smul_eq_zero`). In general the power
depends on the map, not only on `E` and `N`. This is the input from commutative algebra for
extending perfect objects and their morphisms from a quasi-compact open of an affine scheme.

The proof considers the coproduct of countably many copies of `N` and its shift `s`, which sends
the copy indexed by `i` to the copy indexed by `i + 1`. The map `𝟙 - f • s` is the first map of the
telescope of the sequence `N → N → ⋯` with transition maps `f`, and it is an isomorphism:
maps from a shift of the regular module `A` into the coproduct are the families of cohomology
classes of `N` with finite support, each killed by a power of `f`, so `f • s` is locally nilpotent
on them. Since the shifts of `A` detect isomorphisms, the claim follows from
`TauCeti.IsCompactForCoproducts.exists_pow_smul_eq_zero_of_isIso`. The coproduct is indexed by
`ULift ℕ` rather than `ℕ`, as for `CategoryTheory.Functor.telescopeShortComplex`, because
compactness concerns coproducts indexed by types in the universe of the morphisms.

For the regular module placed in a single degree `d`, the conclusion for all maps is equivalent to
the hypothesis on the cohomology module in degree `d`
(`TauCeti.isTorsion'_homologyFunctor_obj_iff`).

## References

* [Stacks: Lemma 36.13.7, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH), the first
  statement of whose proof this is, in the language of the derived category of a ring.
-/

public section

open CategoryTheory Limits Opposite ZeroObject DerivedCategory

universe u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- If the cohomology of `N` is `f`-power torsion, then `𝟙 - f • s` is an isomorphism, where `s`
is the shift of the countable coproduct of copies of `N`. -/
private lemma isIso_one_sub_smul_sigmaDesc {N : DerivedCategory (ModuleCat.{u} A)} (f : A)
    (hN : ∀ d : ℤ,
      Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj N) (Submonoid.powers f)) :
    IsIso (𝟙 (∐ fun _ : ULift.{u} ℕ ↦ N) -
      f • Sigma.desc fun i : ULift.{u} ℕ ↦ Sigma.ι (fun _ : ULift.{u} ℕ ↦ N) ⟨i.down + 1⟩) := by
  set X : ULift.{u} ℕ → DerivedCategory (ModuleCat.{u} A) := fun _ ↦ N
  set s : ∐ X ⟶ ∐ X := Sigma.desc fun i ↦ Sigma.ι X ⟨i.down + 1⟩
  rw [DerivedCategory.isIso_iff]
  intro d
  let G := (singleFunctor (ModuleCat.{u} A) d).obj (ModuleCat.of A A)
  -- Every map from the compact object `G` into the coproduct is killed by a power of `f`.
  have htors : ∀ a : G ⟶ ∐ X, ∃ n : ℕ, f ^ n • a = 0 :=
    (isCompactForCoproducts_singleFunctor_obj_ring A d).exists_pow_smul_eq_zero_sigma f
      fun _ ↦ exists_pow_smul_eq_zero_single f d (hN d)
  -- Hence `f • s` acts locally nilpotently on these maps, and `𝟙 - f • s` bijectively.
  let T : Module.End A (G ⟶ ∐ X) := Linear.rightComp A G s
  have hunit : IsUnit (1 + -(f • T)) :=
    Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ fun a ↦ by
      obtain ⟨n, hn⟩ := htors a
      refine ⟨n, (Module.End.neg_pow_apply_eq_zero_iff _ n a).2 ?_⟩
      rw [smul_pow, LinearMap.smul_apply, ← LinearMap.map_smul, hn, map_zero]
  rw [Module.End.isUnit_iff] at hunit
  have heq : ⇑((preadditiveCoyoneda.obj (op G)).map (𝟙 (∐ X) - f • s)) = ⇑(1 + -(f • T)) :=
    funext fun (a : G ⟶ ∐ X) ↦ by
      -- Mathlib has no simp lemma for the action of `preadditiveCoyoneda.obj (op G)` on maps; by
      -- definition it is postcomposition, and `T` is postcomposition with `s`.
      change a ≫ (𝟙 (∐ X) - f • s) = a + -(f • (a ≫ s))
      rw [Preadditive.comp_sub, Category.comp_id, Linear.comp_smul, sub_eq_add_neg]
  have hbij : Function.Bijective ((preadditiveCoyoneda.obj (op G)).map (𝟙 (∐ X) - f • s)) := by
    rw [heq]
    exact hunit
  have : IsIso ((preadditiveCoyoneda.obj (op G)).map (𝟙 (∐ X) - f • s)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  have : IsIso ((homologyFunctor (ModuleCat A) d ⋙ forget₂ (ModuleCat A) AddCommGrpCat).map
      (𝟙 (∐ X) - f • s)) :=
    (NatIso.isIso_map_iff (derivedModuleCatPreadditiveCoyonedaRingIso A d) _).1 this
  rw [Functor.comp_map] at this
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat A) AddCommGrpCat)

/-- Let `N` be an object of the derived category of a commutative ring `A` whose cohomology
modules are `f`-power torsion. Then every map from a compact object to `N` is killed by a power
of `f`. -/
theorem IsCompactForCoproducts.exists_pow_smul_eq_zero {E N : DerivedCategory (ModuleCat.{u} A)}
    (hE : IsCompactForCoproducts E) (f : A)
    (hN : ∀ d : ℤ,
      Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj N) (Submonoid.powers f))
    (φ : E ⟶ N) : ∃ n : ℕ, f ^ n • φ = 0 :=
  have := isIso_one_sub_smul_sigmaDesc f hN
  hE.exists_pow_smul_eq_zero_of_isIso f φ

end TauCeti

section Checks

open TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- For `f = 1` the hypothesis says that `N` is zero. -/
example {N : DerivedCategory (ModuleCat.{u} A)}
    (hN : ∀ d : ℤ,
      Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj N) (Submonoid.powers (1 : A))) :
    IsZero N := by
  have hH (d : ℤ) : IsZero ((homologyFunctor (ModuleCat A) d).obj N) := by
    have : Subsingleton ((homologyFunctor (ModuleCat A) d).obj N) := ⟨fun m m' ↦ by
      obtain ⟨k, hk⟩ := (Submodule.isTorsion'_powers_iff (1 : A)).1 (hN d) m
      obtain ⟨k', hk'⟩ := (Submodule.isTorsion'_powers_iff (1 : A)).1 (hN d) m'
      rw [one_pow, one_smul] at hk hk'
      rw [hk, hk']⟩
    exact ModuleCat.isZero_of_subsingleton _
  have : IsIso (0 : N ⟶ 0) := by
    rw [DerivedCategory.isIso_iff]
    exact fun d ↦ isIso_of_source_target_iso_zero _ (hH d).isoZero
      ((homologyFunctor (ModuleCat A) d).map_isZero (isZero_zero _)).isoZero
  exact (isZero_zero _).of_iso (asIso 0)

/-- For the regular module in degree `0`, the theorem recovers the hypothesis on the cohomology
classes of degree `0`. -/
example (f : A) {N : DerivedCategory (ModuleCat.{u} A)}
    (hN : ∀ d : ℤ,
      Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj N) (Submonoid.powers f)) :
    Module.IsTorsion' ((homologyFunctor (ModuleCat A) 0).obj N) (Submonoid.powers f) :=
  (isTorsion'_homologyFunctor_obj_iff f 0).2
    ((isCompactForCoproducts_singleFunctor_obj_ring A 0).exists_pow_smul_eq_zero f hN)

end Checks

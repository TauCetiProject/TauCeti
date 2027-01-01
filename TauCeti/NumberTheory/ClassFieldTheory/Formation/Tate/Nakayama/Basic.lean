/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama
public import Mathlib.RingTheory.Flat.Basic

/-!
# The Tate–Nakayama isomorphism of a class formation

Let `L` be a finite normal layer of a class formation, with Galois group `Γ`, coefficient module
`C` and fundamental class `u ∈ H²(Γ, C)`. For a representation `M` of `Γ` on a flat integral
module, cup product with `u` gives linear equivalences

`H_Tate^i(Γ, M) ≃ H_Tate^{i+2}(Γ, M ⊗ C)`

in every integer degree. More generally the Tate–Nakayama theorem only requires
`Tor₁^ℤ(M, C) = 0`, expressed here as preservation of injectivity when tensoring a short exact
sequence ending in `C` with `M`.

The class formation axioms supply the three hypotheses of
`TauCeti.TateCohomology.cup_bijective_of_forall_isPGroup_of_lTensor_injective` on every subgroup
of `Γ`. In particular, this isomorphism applies to cocharacter lattices of tori with the local
multiplicative group or global idele class group as the formation coefficients, and uses the
fundamental class of the layer without a change of sign.

## Main declarations

* `ClassFormation.cup_fundamentalClass_bijective_of_lTensor_injective`: the bijectivity of
  cup product with the fundamental class under the tensor injectivity hypothesis.
* `ClassFormation.tateNakayamaIso`: the Tate–Nakayama equivalence for flat integral coefficients.
* `ClassFormation.tateNakayamaIso_naturality`: compatibility with maps of the coefficient
  representations.
* `ClassFormation.tateNakayamaCohomologyIso`: in positive target degrees, the same isomorphism with
  values in ordinary group cohomology.
* `ClassFormation.tateNakayamaCohomologyIso_naturality`: its compatibility with maps of the
  coefficient representations.

## References

* T. Nakayama, *Cohomology of class field theory and tensor product modules I*, Ann. of Math. 65
  (1957).
* J.-P. Serre, *Local Fields*, Chapter IX, §8.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §1.7.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ClassFieldTheory.ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- **Tate–Nakayama for a class formation:** cup product with the fundamental class is bijective
in every degree for a representation `M` such that `Tor₁^ℤ(M, C) = 0`. The latter condition is
expressed by the injectivity of `f.lTensor M.V` for every short exact sequence ending in the
coefficient module `C` of the layer. -/
theorem cup_fundamentalClass_bijective_of_lTensor_injective (cf : ClassFormation F)
    (L : NormalLayer G) (M : Rep ℤ L.Gal)
    (hM : ∀ {X Y : Type} [AddCommGroup X] [Module ℤ X] [AddCommGroup Y] [Module ℤ Y]
      (f : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] (L.rep F).V), Function.Injective f → Function.Exact f g →
        Function.Surjective g → Function.Injective (f.lTensor M.V)) (r : ℤ) :
    Function.Bijective fun x : tateCohomology M r ↦
      TateCohomology.cup M (L.rep F) r 2 (r + 2) rfl x
        ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)) := by
  rw [L.tateHIsoH_def]
  apply TateCohomology.cup_bijective_of_forall_isPGroup_of_lTensor_injective
    M (L.rep F) (cf.fundamentalClass L) _ _ _ hM
  · intro p _ H _
    rw [← L.range_galHom_subgroupRestriction H]
    have := cf.h1_subgroupLayer L H
    exact (ModuleCat.isZero_of_subsingleton _).of_iso
      ((L.subgroupRestriction H).cohomologyRangeIso F 1).symm
  · intro p _ H _ x
    exact cf.fundamentalClass_res_generates L H x
  · intro p _ H _
    rw [← L.range_galHom_subgroupRestriction H]
    refine (Nat.card_congr
      ((L.subgroupRestriction H).cohomologyRangeIso F 2).toLinearEquiv.toEquiv.symm).trans ?_
    rw [L.range_galHom_subgroupRestriction H]
    exact cf.card_H2_subgroupLayer L H

/-- **Tate–Nakayama isomorphism:** for a flat integral representation of the Galois group of a
finite normal layer, cup product with the fundamental class identifies Tate cohomology in degree
`r` with Tate cohomology of the tensor product with the formation coefficients in degree `r + 2`.
In particular this applies to a free integral lattice. -/
def tateNakayamaIso (cf : ClassFormation F) (L : NormalLayer G) (M : Rep ℤ L.Gal)
    [Module.Flat ℤ M] (r : ℤ) :
    tateCohomology M r ≃ₗ[ℤ] tateCohomology (M ⊗ L.rep F) (r + 2) :=
  LinearEquiv.ofBijective
    ((LinearMap.applyₗ (R := ℤ) ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))).comp
      (TateCohomology.cup M (L.rep F) r 2 (r + 2) rfl))
    (cf.cup_fundamentalClass_bijective_of_lTensor_injective L M
      (fun f _ hf _ _ ↦ Module.Flat.lTensor_preserves_injective_linearMap f hf) r)

/-- The Tate–Nakayama isomorphism acts by cup product with the fundamental class. -/
@[simp]
theorem tateNakayamaIso_apply (cf : ClassFormation F) (L : NormalLayer G) (M : Rep ℤ L.Gal)
    [Module.Flat ℤ M] (r : ℤ) (x : tateCohomology M r) :
    cf.tateNakayamaIso L M r x = TateCohomology.cup M (L.rep F) r 2 (r + 2) rfl x
      ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)) :=
  (rfl)

/-- The Tate–Nakayama isomorphism is natural in the flat integral coefficient representation. -/
theorem tateNakayamaIso_naturality (cf : ClassFormation F) (L : NormalLayer G)
    {M N : Rep ℤ L.Gal} [Module.Flat ℤ M] [Module.Flat ℤ N] (f : M ⟶ N)
    (r : ℤ) (x : tateCohomology M r) :
    cf.tateNakayamaIso L N r ((tateCohomologyFunctor r).map f x) =
      (tateCohomologyFunctor (r + 2)).map (f ▷ L.rep F) (cf.tateNakayamaIso L M r x) := by
  simp only [tateNakayamaIso_apply, TateCohomology.cup_map_left]

/-! ### Values in ordinary cohomology -/

variable (cf : ClassFormation F) (L : NormalLayer G) (M : Rep ℤ L.Gal) [Module.Flat ℤ M]

/-- The bijectivity of the cup product with the fundamental class, with a free name for the target
degree. -/
private theorem cup_bijective (r n : ℤ) (h : r + 2 = n) :
    Function.Bijective fun x : tateCohomology M r ↦
      TateCohomology.cup M (L.rep F) r 2 n h x ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)) := by
  subst h
  exact funext (cf.tateNakayamaIso_apply L M r) ▸ (cf.tateNakayamaIso L M r).bijective

/-- **The Tate–Nakayama isomorphism with values in ordinary cohomology.** In a positive degree
`n = r + 2`, cup product with the fundamental class identifies the Tate cohomology of `M` in degree
`r` with the ordinary cohomology of `M ⊗ C` in degree `n`. -/
def tateNakayamaCohomologyIso (r : ℤ) (n : ℕ) [NeZero n] (h : r + 2 = n) :
    tateCohomology M r ≅ groupCohomology (M ⊗ L.rep F) n :=
  (LinearEquiv.ofBijective
    ((LinearMap.applyₗ (R := ℤ) ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))).comp
      (TateCohomology.cup M (L.rep F) r 2 n h))
    (cf.cup_bijective L M r n h)).toModuleIso ≪≫
    (_root_.TateCohomology.isoGroupCohomology n).app (M ⊗ L.rep F)

/-- The isomorphism `tateNakayamaCohomologyIso` is cup product with the fundamental class. -/
theorem tateNakayamaCohomologyIso_apply (r : ℤ) (n : ℕ) [NeZero n] (h : r + 2 = n)
    (x : tateCohomology M r) :
    (cf.tateNakayamaCohomologyIso L M r n h).hom x =
      (_root_.TateCohomology.isoGroupCohomology n).hom.app (M ⊗ L.rep F)
        (TateCohomology.cup M (L.rep F) r 2 n h x
          ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))) :=
  (rfl)

/-- The isomorphism `tateNakayamaCohomologyIso` is natural in the coefficients. -/
theorem tateNakayamaCohomologyIso_naturality {M N : Rep ℤ L.Gal} [Module.Flat ℤ M]
    [Module.Flat ℤ N] (f : M ⟶ N) (r : ℤ) (n : ℕ) [NeZero n] (h : r + 2 = n)
    (x : tateCohomology M r) :
    (cf.tateNakayamaCohomologyIso L N r n h).hom ((tateCohomologyFunctor r).map f x) =
      (groupCohomology.functor ℤ L.Gal n).map (f ▷ L.rep F)
        ((cf.tateNakayamaCohomologyIso L M r n h).hom x) := by
  rw [tateNakayamaCohomologyIso_apply, tateNakayamaCohomologyIso_apply,
    TateCohomology.cup_map_left]
  exact NatTrans.naturality_apply (_root_.TateCohomology.isoGroupCohomology n).hom
    (f ▷ L.rep F) _

end TauCeti.ClassFieldTheory.ClassFormation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Nakayama
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality

/-!
# The first and second cohomology of a lattice tensored with a class formation

Let `L` be a finite normal layer of a class formation, with Galois group `Γ`, coefficient module
`C` and fundamental class `u ∈ H²(Γ, C)`. Let `M` be a representation of `Γ` on a flat integral
module, for example a lattice. The Tate–Nakayama isomorphisms in degrees `-1` and `0` describe the
ordinary cohomology of `M ⊗ C` in degrees `1` and `2`:

* `H¹(Γ, M ⊗ C)` is the torsion of the coinvariants `M_Γ`. The class of `x : M` with norm zero
  corresponds to the cup product of the class of `x` in degree `-1` with `u`.
* `H²(Γ, M ⊗ C)` is the quotient of the invariants `M^Γ` by the norms.

For the cocharacter lattice `M` of a torus `T` over a local field `K` which is split by the finite
Galois extension `E/K`, the group `T(E)` is `M ⊗ Eˣ`. So this computes `H¹` and `H²` of
`Gal(E/K)` in `T(E)`. For a number field, `C` is the idele class group.

## Main definitions

* `TauCeti.ClassFieldTheory.ClassFormation.groupCohomologyOneIsoTorsion`:
  `H¹(Γ, M ⊗ C) ≅ (M_Γ)_tors`.
* `TauCeti.ClassFieldTheory.ClassFormation.groupCohomologyTwoIsoNormQuotient`:
  `H²(Γ, M ⊗ C) ≅ M^Γ / N M`.

## Main results

* `TauCeti.ClassFieldTheory.ClassFormation.groupCohomologyOneIsoTorsion_naturality` and
  `TauCeti.ClassFieldTheory.ClassFormation.groupCohomologyTwoIsoNormQuotient_naturality`: the
  isomorphisms are natural in `M`.
* `TauCeti.ClassFieldTheory.ClassFormation.finite_groupCohomology_one`: `H¹(Γ, M ⊗ C)` is finite
  for a lattice `M`.
* `TauCeti.ClassFieldTheory.ClassFormation.subsingleton_groupCohomology_two`: `H²(Γ, M ⊗ C) = 0`
  if `M` has no invariants, as for an anisotropic torus.

## References

* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §1.7.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep TauCeti.TateCohomology

namespace TauCeti.ClassFieldTheory.ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

variable (cf : ClassFormation F) (L : NormalLayer G) (M : Rep ℤ L.Gal) [Module.Flat ℤ M]

/-- The bijectivity of the cup product with the fundamental class, with a free name for the target
degree. -/
private theorem cup_bijective (r n : ℤ) (h : r + 2 = n) :
    Function.Bijective fun x : tateCohomology M r ↦
      cup M (L.rep F) r 2 n h x ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)) := by
  subst h
  exact cf.cup_fundamentalClass_bijective_of_lTensor_injective L M
    (fun f _ hf _ _ ↦ Module.Flat.lTensor_preserves_injective_linearMap f hf) r

/-- **The Tate–Nakayama isomorphism with values in ordinary cohomology.** In a positive degree
`n = r + 2`, cup product with the fundamental class identifies the Tate cohomology of `M` in degree
`r` with the ordinary cohomology of `M ⊗ C` in degree `n`. -/
def tateNakayamaCohomologyIso (r : ℤ) (n : ℕ) [NeZero n] (h : r + 2 = n) :
    tateCohomology M r ≅ groupCohomology (M ⊗ L.rep F) n :=
  (LinearEquiv.ofBijective
    ((LinearMap.applyₗ (R := ℤ) ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))).comp
      (cup M (L.rep F) r 2 n h))
    (cf.cup_bijective L M r n h)).toModuleIso ≪≫
    (_root_.TateCohomology.isoGroupCohomology n).app (M ⊗ L.rep F)

/-- The isomorphism `tateNakayamaCohomologyIso` is cup product with the fundamental class. -/
theorem tateNakayamaCohomologyIso_apply (r : ℤ) (n : ℕ) [NeZero n] (h : r + 2 = n)
    (x : tateCohomology M r) :
    (cf.tateNakayamaCohomologyIso L M r n h).hom x =
      (_root_.TateCohomology.isoGroupCohomology n).hom.app (M ⊗ L.rep F)
        (cup M (L.rep F) r 2 n h x ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))) :=
  (rfl)

/-- The isomorphism `tateNakayamaCohomologyIso` is natural in the coefficients. -/
theorem tateNakayamaCohomologyIso_naturality {M N : Rep ℤ L.Gal} [Module.Flat ℤ M]
    [Module.Flat ℤ N] (f : M ⟶ N) (r : ℤ) (n : ℕ) [NeZero n] (h : r + 2 = n)
    (x : tateCohomology M r) :
    (cf.tateNakayamaCohomologyIso L N r n h).hom ((tateCohomologyFunctor r).map f x) =
      (groupCohomology.functor ℤ L.Gal n).map (f ▷ L.rep F)
        ((cf.tateNakayamaCohomologyIso L M r n h).hom x) := by
  rw [tateNakayamaCohomologyIso_apply, tateNakayamaCohomologyIso_apply, cup_map_left]
  exact NatTrans.naturality_apply (_root_.TateCohomology.isoGroupCohomology n).hom
    (f ▷ L.rep F) _

/-! ### Degree one -/

-- The coinvariants and their torsion have two actions of `ℤ`, which agree only propositionally:
-- the one that comes from `M`, which `TateCohomology.HNegOneIsoTorsion` uses, and the one of every
-- additive group. Only the first one is available in this file.
attribute [-instance] AddCommGroup.toIntModule

/-- The order of the Galois group is a regular integer. -/
private theorem isRegular_natCard_gal : IsRegular (Nat.card L.Gal : ℤ) :=
  .of_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- **Tate–Nakayama in degree one.** For a representation `M` on a flat integral module, the first
cohomology of `M ⊗ C` is the torsion of the coinvariants of `M`. -/
def groupCohomologyOneIsoTorsion :
    groupCohomology (M ⊗ L.rep F) 1 ≅
      ModuleCat.of ℤ (Submodule.torsion ℤ M.ρ.Coinvariants) :=
  (cf.tateNakayamaCohomologyIso L M (-1) 1 rfl).symm ≪≫
    HNegOneIsoTorsion M (isRegular_natCard_gal L)

/-- The cup product of the class of an element `x` of norm zero with the fundamental class
corresponds to the class of `x` in the coinvariants. -/
@[simp]
theorem coe_groupCohomologyOneIsoTorsion_tateNakayamaCohomologyIso
    (x : LinearMap.ker M.ρ.norm) :
    ((cf.groupCohomologyOneIsoTorsion L M).hom
      ((cf.tateNakayamaCohomologyIso L M (-1) 1 rfl).hom (HNegOneπ M x)) : M.ρ.Coinvariants) =
      Representation.Coinvariants.mk M.ρ x := by
  rw [groupCohomologyOneIsoTorsion, Iso.trans_hom, ModuleCat.comp_apply, Iso.symm_hom,
    Iso.hom_inv_id_apply]
  exact coe_HNegOneIsoTorsion_hom_HNegOneπ M (isRegular_natCard_gal L) x

/-- The description of the first cohomology of `M ⊗ C` is natural in `M`. -/
theorem coe_groupCohomologyOneIsoTorsion_naturality {M N : Rep ℤ L.Gal} [Module.Flat ℤ M]
    [Module.Flat ℤ N] (f : M ⟶ N) (x : groupCohomology (M ⊗ L.rep F) 1) :
    ((cf.groupCohomologyOneIsoTorsion L N).hom
      ((groupCohomology.functor ℤ L.Gal 1).map (f ▷ L.rep F) x) : N.ρ.Coinvariants) =
      Representation.Coinvariants.map M.ρ N.ρ f.hom
        ((cf.groupCohomologyOneIsoTorsion L M).hom x) := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    (cf.tateNakayamaCohomologyIso L M (-1) 1 rfl).hom).1 inferInstance x
  induction y using HNegOne_induction_on with | h y => ?_
  have h := ConcreteCategory.congr_hom (HNegOneπ_comp_map (e := MulEquiv.refl L.Gal) f) y
  rw [map_refl] at h
  refine (congrArg (fun z ↦ ((cf.groupCohomologyOneIsoTorsion L N).hom z : N.ρ.Coinvariants))
    (cf.tateNakayamaCohomologyIso_naturality L f (-1) 1 rfl (HNegOneπ M y)).symm).trans ?_
  refine (congrArg (fun z ↦ ((cf.groupCohomologyOneIsoTorsion L N).hom
    ((cf.tateNakayamaCohomologyIso L N (-1) 1 rfl).hom z) : N.ρ.Coinvariants)) h).trans ?_
  refine (cf.coe_groupCohomologyOneIsoTorsion_tateNakayamaCohomologyIso L N _).trans ?_
  exact (congrArg (Representation.Coinvariants.mk N.ρ)
    (mapKerNorm_apply_coe (e := MulEquiv.refl L.Gal) f y)).trans
    (congrArg (Representation.Coinvariants.map M.ρ N.ρ f.hom)
      (cf.coe_groupCohomologyOneIsoTorsion_tateNakayamaCohomologyIso L M y)).symm

include cf in
/-- For a representation `M` on a finitely generated free abelian group, the first cohomology of
`M ⊗ C` is finite. -/
theorem finite_groupCohomology_one [Module.Finite ℤ M] :
    Finite (groupCohomology (M ⊗ L.rep F) 1) :=
  have : Module.Finite ℤ M.ρ.Coinvariants :=
    Module.Finite.of_surjective (Representation.Coinvariants.mk M.ρ)
      (Representation.Coinvariants.mk_surjective M.ρ)
  have : Finite (Submodule.torsion ℤ M.ρ.Coinvariants) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  .of_equiv _ (cf.groupCohomologyOneIsoTorsion L M).toLinearEquiv.symm.toEquiv

/-! ### Degree two -/

/-- **Tate–Nakayama in degree two.** For a representation `M` on a flat integral module, the second
cohomology of `M ⊗ C` is the quotient of the invariants of `M` by the norms. -/
def groupCohomologyTwoIsoNormQuotient :
    groupCohomology (M ⊗ L.rep F) 2 ≅ ModuleCat.of ℤ
      (M.ρ.invariants ⧸ (LinearMap.range M.ρ.norm).submoduleOf M.ρ.invariants) :=
  (cf.tateNakayamaCohomologyIso L M 0 2 rfl).symm ≪≫ H0IsoNormQuotient M

/-- The cup product of the class of an invariant `x` with the fundamental class corresponds to the
class of `x` modulo norms. -/
@[simp]
theorem groupCohomologyTwoIsoNormQuotient_tateNakayamaCohomologyIso (x : M.ρ.invariants) :
    (cf.groupCohomologyTwoIsoNormQuotient L M).hom
      ((cf.tateNakayamaCohomologyIso L M 0 2 rfl).hom (H0π M x)) = Submodule.Quotient.mk x := by
  rw [groupCohomologyTwoIsoNormQuotient, Iso.trans_hom, ModuleCat.comp_apply, Iso.symm_hom,
    Iso.hom_inv_id_apply]
  exact H0π_comp_H0IsoNormQuotient_hom_apply M x

include cf in
/-- If `M` has no nonzero invariants, for example if `M` is the cocharacter lattice of an
anisotropic torus, then the second cohomology of `M ⊗ C` vanishes. -/
theorem subsingleton_groupCohomology_two (hM : M.ρ.invariants = ⊥) :
    Subsingleton (groupCohomology (M ⊗ L.rep F) 2) :=
  have : Subsingleton M.ρ.invariants := (Submodule.subsingleton_iff_eq_bot).2 hM
  (cf.groupCohomologyTwoIsoNormQuotient L M).toLinearEquiv.toEquiv.subsingleton

end TauCeti.ClassFieldTheory.ClassFormation

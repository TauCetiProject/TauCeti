/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Stalks of the sheaf associated with a module

For a module `M` over a commutative ring `R` and a prime `x` of `R`, Mathlib shows that the
canonical map `M → (M~)_x` into the stalk of the associated sheaf on `Spec R` is the localisation
of `M` at `x`. This file expresses the same fact over the local ring `𝒪_{Spec R, x}`: the stalk
`(M~)_x` is the base change of `M` along `R → 𝒪_{Spec R, x}`. It also records when the stalk
vanishes.

## Main results

* `AlgebraicGeometry.tilde.toStalk_apply`: `M → (M~)_x` sends `m` to the germ of the section `m`.
* `AlgebraicGeometry.tilde.isBaseChange_toStalk`: `M → (M~)_x` is a base change along
  `R → 𝒪_{Spec R, x}`.
* `ModuleCat.flat_tilde_stalk`: the stalk of the sheaf of a flat module is flat over
  the local ring.
* `AlgebraicGeometry.tilde.subsingleton_stalk_iff`: `(M~)_x = 0` if and only if every element of `M`
  is killed by some `a ∉ x`.
* `AlgebraicGeometry.tilde.nontrivial_stalk_iff_mem_support`: `(M~)_x ≠ 0` if and only if `x` lies
  in the support of `M`.
* `AlgebraicGeometry.tilde.subsingleton_stalk_of_primaryComponent_eq_top`: if every element of `M`
  is killed by a power of an ideal `I`, then `(M~)_x = 0` for `x ∉ V(I)`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.tilde

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (x : PrimeSpectrum.Top R)

/-- The canonical map `M → (M~)_x` sends `m` to the germ at `x` of the global section of `M~` that
it defines. -/
theorem toStalk_apply (m : M) :
    tilde.toStalk M x m = (tilde M).presheaf.germ ⊤ x trivial (tilde.toOpen M ⊤ m) :=
  -- Mathlib defines `toStalk` through the germs of the structure sheaf of `M`, which are by
  -- definition those of `tilde M`
  rfl

/-- The actions of `R` and of the local ring `𝒪_{Spec R, x}` on the stalk `(M~)_x` are compatible.
The algebra and module structures are spelled out, since instance search does not find them for a
point of `PrimeSpectrum.Top R`. -/
theorem isScalarTower_stalk :
    letI : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    letI : Module ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) :=
      Scheme.Modules.stalkModule (X := Spec R) (tilde M) x
    IsScalarTower R ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) :=
  letI : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  letI : Module ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) :=
    Scheme.Modules.stalkModule (X := Spec R) (tilde M) x
  -- both actions of `r : R` are multiplication by the germ at `x` of the constant section `r`
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- The canonical map `M → (M~)_x` exhibits the stalk of `M~` at `x` as the base change of `M` along
`R → 𝒪_{Spec R, x}`. -/
theorem isBaseChange_toStalk :
    letI : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    letI : Module ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) :=
      Scheme.Modules.stalkModule (X := Spec R) (tilde M) x
    haveI := isScalarTower_stalk M x
    IsBaseChange ((Spec R).presheaf.stalk x) (tilde.toStalk M x).hom :=
  letI : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  letI : Module ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) :=
    Scheme.Modules.stalkModule (X := Spec R) (tilde M) x
  haveI := isScalarTower_stalk M x
  haveI : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  (isLocalizedModule_iff_isBaseChange x.asIdeal.primeCompl _ (tilde.toStalk M x).hom).mp
    inferInstance

/-- The stalk of the sheaf associated with a flat module is flat over the local ring. -/
theorem _root_.ModuleCat.flat_tilde_stalk [Module.Flat R M] (x : Spec R) :
    Module.Flat ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) :=
  -- Points of `Spec R` are definitionally points of `PrimeSpectrum.Top R`, so the stalk rings,
  -- stalk modules and scalar actions at `x` and `p` agree by definition.
  let p : PrimeSpectrum.Top R := x
  letI : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  -- Instance search finds the `R`-action on the stalk at the prime `p`, but fails at the
  -- scheme point `x`. Fix it here for the scalar tower and `Module.Flat.isBaseChange`.
  letI : Module R ((tilde M).presheaf.stalk p) := inferInstance
  haveI := isScalarTower_stalk M p
  Module.Flat.isBaseChange R ((Spec R).presheaf.stalk p) M _ (isBaseChange_toStalk M p)

/-- The stalk of `M~` at a prime `x` vanishes if and only if every element of `M` is killed by some
`a ∉ x`. -/
theorem subsingleton_stalk_iff :
    Subsingleton ((tilde M).presheaf.stalk x) ↔ ∀ m : M, ∃ a ∉ x.asIdeal, a • m = 0 :=
  IsLocalizedModule.subsingleton_iff x.asIdeal.primeCompl (tilde.toStalk M x).hom

/-- **The support of `M~` is the support of `M`**: the stalk of `M~` at a prime `x` is nonzero if
and only if `x` lies in the support of `M`. -/
theorem nontrivial_stalk_iff_mem_support :
    Nontrivial ((tilde M).presheaf.stalk x) ↔ x ∈ Module.support R M := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_stalk_iff, ← not_iff_comm,
    Module.notMem_support_iff']

/-- If every element of `M` is killed by a power of the ideal `I`, then the stalks of `M~` vanish
outside `V(I)`. -/
theorem subsingleton_stalk_of_primaryComponent_eq_top {I : Ideal R} (hM : I.primaryComponent M = ⊤)
    (hx : ¬ I ≤ x.asIdeal) : Subsingleton ((tilde M).presheaf.stalk x) := by
  refine (subsingleton_stalk_iff M x).mpr fun m ↦ ?_
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp (hM ▸ Submodule.mem_top : m ∈ _)
  obtain ⟨a, ha, hax⟩ := Set.not_subset.mp fun h ↦ hx (x.isPrime.le_of_pow_le h)
  exact ⟨a, hax, (Submodule.mem_torsionBySet_iff _ _).mp hn ⟨a, ha⟩⟩

end AlgebraicGeometry.tilde

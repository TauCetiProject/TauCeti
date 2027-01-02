/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.OfTorsor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Picard.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.TensorProduct

/-!
# The Picard group is the first cohomology of the units

Let `R` be a sheaf of commutative rings on a small site and `Rˣ` its sheaf of units. Sending an
invertible `R`-module `M` to its torsor of frames, the generators of `M` with the action of `Rˣ`
by scalar multiplication, is an isomorphism of groups
`Pic R ≃* H¹(Rˣ)`,
both for `H¹(Rˣ)` the group of isomorphism classes of `Rˣ`-torsors
(`CategoryTheory.Sheaf.Pic.mulEquivNonabelianH1`) and for the sheaf cohomology of the abelian
sheaf `Rˣ` (`CategoryTheory.Sheaf.Pic.mulEquivSheafH`). The inverse sends a torsor `P` to the module
`P.toSheafOfModules` glued from trivial lines along `P`.

It is a homomorphism because the products of frames of `M` and of `N` are frames of `M ⊗ N`, it is
injective because a global frame is a trivialization, and it is surjective because `P` is the
torsor of frames of `P.toSheafOfModules`.

## Convention

The class of `M` is that of its torsor of frames, on which `Rˣ` acts by scalar multiplication. If
`eᵢ` are frames of `M` over a cover, their transition functions `gᵢⱼ`, with `eⱼ = gᵢⱼ • eᵢ`, carry
`j`-coordinates to `i`-coordinates (`SheafOfModules.frameTorsor_sdiv_smul`). The cocycle
`CategoryTheory.Sheaf.Torsor.oneCocycle` of the sections `eᵢ` of this torsor is written with the
inverse convention: its value at `(i, j)` takes `eⱼ` to `eᵢ`, so it is `gᵢⱼ⁻¹`. This file compares
classes of torsors with sheaf cohomology and makes no statement about Čech cohomology.

## References

* The Stacks Project, tags 040E and 03AJ.
* J. Giraud, *Cohomologie non abélienne*, Chapitre III.
* The group isomorphism with the classes of torsors follows that for line bundles on a scheme in
  `TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor` and its comparison with cohomology in
  `TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Cohomology`. There the units act on frames by
  the inverse of scalar multiplication, so the classes of torsors are the inverses of the ones here.
  The comparison with cohomology there negates the class to compensate for this.
-/

public section

open CategoryTheory TauCeti.SheafOfModules MonoidalCategory

universe u w

noncomputable section

namespace CategoryTheory.Sheaf.Pic
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u}}
  {M N : SheafOfModules.{u} (ringCatSheaf R)}

variable (R) in
/-- The class of the torsor of frames, as a homomorphism from the Picard group. -/
private def frameTorsorClass : Pic R →* NonabelianH1 (unitsGrpSheaf R) where
  toFun := lift (fun M _ ↦ .mk (SheafOfModules.frameTorsor.{u, u, u} M))
    fun _ _ _ _ e ↦ NonabelianH1.mk_eq_mk_of_hom (SheafOfModules.frameTorsorMap.{u, u, u} e)
  map_one' := by
    rw [← mk_unit, lift_mk, NonabelianH1.mk_eq_one_iff]
    exact SheafOfModules.nonempty_sections_frameSheaf_iff.{u, u, u}.2 ⟨Iso.refl _⟩
  map_mul' x y := by
    induction x using ind with | h M
    induction y using ind with | h N
    rw [← mk_tensorProduct, lift_mk, lift_mk, lift_mk, NonabelianH1.mk_mul_mk]
    exact (NonabelianH1.mk_eq_mk_of_hom (SheafOfModules.frameTorsorMul.{u, u, u} M N)).symm

private lemma frameTorsorClass_mk [IsInvertible.{u, u, u} M] :
    frameTorsorClass R (mk M) = .mk (SheafOfModules.frameTorsor.{u, u, u} M) :=
  lift_mk _ _

private lemma frameTorsorClass_mk_toSheafOfModules (P : Torsor (unitsGrpSheaf R)) :
    frameTorsorClass R (mk P.toSheafOfModules) = .mk P :=
  (frameTorsorClass_mk).trans (NonabelianH1.mk_eq_mk_of_hom P.toFrameTorsor).symm

private lemma bijective_frameTorsorClass : Function.Bijective (frameTorsorClass R) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x h ↦ ?_, fun y ↦ ?_⟩
  · induction x using ind with | h M
    rw [frameTorsorClass_mk, NonabelianH1.mk_eq_one_iff] at h
    obtain ⟨e⟩ := SheafOfModules.nonempty_sections_frameSheaf_iff.{u, u, u}.1 h
    exact mk_eq_one_iff.2 ⟨e.symm⟩
  · obtain ⟨P, rfl⟩ := NonabelianH1.mk_surjective y
    exact ⟨_, frameTorsorClass_mk_toSheafOfModules P⟩

variable (R) in
/-- The Picard group of `R` is isomorphic to the group of isomorphism classes of torsors under the
units of `R`, by sending an invertible module to its torsor of frames. -/
def mulEquivNonabelianH1 : Pic R ≃* NonabelianH1 (unitsGrpSheaf R) :=
  MulEquiv.ofBijective (frameTorsorClass R) bijective_frameTorsorClass

/-- The class of an invertible module corresponds to the class of its torsor of frames. -/
@[simp]
theorem mulEquivNonabelianH1_mk [IsInvertible.{u, u, u} M] :
    mulEquivNonabelianH1 R (mk M) = .mk (SheafOfModules.frameTorsor.{u, u, u} M) :=
  frameTorsorClass_mk

/-- The class of a torsor `P` corresponds to the class of the module glued along `P`. -/
@[simp]
theorem mulEquivNonabelianH1_symm_mk (P : Torsor (unitsGrpSheaf R)) :
    (mulEquivNonabelianH1 R).symm (.mk P) = mk P.toSheafOfModules :=
  (MulEquiv.symm_apply_eq _).2 (frameTorsorClass_mk_toSheafOfModules P).symm

/-! ### Comparison with sheaf cohomology -/

-- These instances exist on every small site. They are arguments, as for `equivSheafH`, so that the
-- cohomology group is the one formed with the caller's instances.
variable [HasSheafify J AddCommGrpCat.{u}] [HasExt.{w} (Sheaf J AddCommGrpCat.{u})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]

variable (R) in
/-- The Picard group of `R` is isomorphic to the first sheaf cohomology group of the units of `R`,
by sending an invertible module to the class of its torsor of frames. -/
def mulEquivSheafH : Pic R ≃* Multiplicative (H ((additiveUnitsFunctor J).obj R) 1) :=
  (mulEquivNonabelianH1 R).trans
    (NonabelianH1.mulEquivSheafH.{w, u, u, u} ((additiveUnitsFunctor J).obj R))

/-- The class of an invertible module corresponds to the cohomology class of its torsor of
frames. -/
@[simp]
theorem mulEquivSheafH_mk [IsInvertible.{u, u, u} M] :
    mulEquivSheafH R (mk M) = .ofAdd (NonabelianH1.equivSheafH.{w, u, u, u}
      ((additiveUnitsFunctor J).obj R) (.mk (SheafOfModules.frameTorsor.{u, u, u} M))) := by
  rw [mulEquivSheafH, MulEquiv.trans_apply, mulEquivNonabelianH1_mk,
    NonabelianH1.mulEquivSheafH_apply.{w, u, u, u}]

/-- The cohomology class of a torsor `P` corresponds to the class of the module glued along
`P`. -/
@[simp]
theorem mulEquivSheafH_symm_ofAdd_equivSheafH (P : Torsor (unitsGrpSheaf R)) :
    (mulEquivSheafH R).symm (.ofAdd (NonabelianH1.equivSheafH.{w, u, u, u}
      ((additiveUnitsFunctor J).obj R) (.mk P))) = mk P.toSheafOfModules := by
  rw [mulEquivSheafH, MulEquiv.symm_trans_apply,
    NonabelianH1.mulEquivSheafH_symm_apply.{w, u, u, u}, toAdd_ofAdd,
    Equiv.symm_apply_apply, mulEquivNonabelianH1_symm_mk]

end CategoryTheory.Sheaf.Pic

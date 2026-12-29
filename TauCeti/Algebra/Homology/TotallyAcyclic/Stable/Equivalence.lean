/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GorensteinProjective.CompleteResolution
public import TauCeti.Algebra.Homology.TotallyAcyclic.Stable.Cycles

/-!
# The stable category of Gorenstein-projective modules as a homotopy category

The stable cycle functor from the homotopy category of totally acyclic complexes of finitely
generated projective modules to the stable category of finitely generated Gorenstein-projective
modules is an equivalence, in every degree. It is faithful because a map of totally acyclic
complexes inducing a stably zero map on cycles is null-homotopic, and full because every map of
cycles lifts to a map of complexes; both are the comparison theorem for complete resolutions in the
Frobenius category of Gorenstein-projective modules. Other degrees reduce to degree zero through
the shift of totally acyclic complexes (`TauCeti.TotallyAcyclicComplex.shiftCyclesIso`). The
inverse sends a module to a complete resolution of it.

No noetherian hypothesis is needed. The module
`TauCeti.Algebra.Homology.TotallyAcyclic.Stable.Triangulated` equips this homotopy category with
a triangulated structure and proves that degree-zero cycles give a triangle equivalence
(`TauCeti.TotallyAcyclicComplex.stableCyclesEquivalence_isTriangulated`).

## Main definitions

* `TauCeti.TotallyAcyclicComplex.stableCyclesEquivalence`: the equivalence given by the stable
  cycles in degree zero.
* `TauCeti.TotallyAcyclicComplex.stableCyclesEquivalenceInverseObjIso` identifies the inverse
  on a stable object with any specified complete resolution.

## Main results

* `TauCeti.TotallyAcyclicComplex.ker_stableCycles_le_homotopyIdeal`: a map whose stable cycle map
  in some degree vanishes is null-homotopic.
* `TauCeti.TotallyAcyclicComplex.stableCyclesFunctor` is full, faithful and an equivalence in
  every degree.
* `TauCeti.TotallyAcyclicComplex.stableCyclesEquivalence_inverse_map_comp_inverseObjIso_hom`
  computes the inverse on stable maps by lifting representatives.

## References

* Ragnar-Olaf Buchweitz, *Maximal Cohen–Macaulay Modules and Tate Cohomology*, Section 4.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace TauCeti

namespace TotallyAcyclicComplex

variable (A : Type u) [Ring A] [Small.{v} A]

/-- A map of totally acyclic complexes whose stable map on cycles in degree zero vanishes is
null-homotopic. -/
private theorem ker_stableCycles_zero_le_homotopyIdeal :
    (cyclesFunctor A 0 ⋙
      (GorensteinProjectiveModuleCat.exactStructure.{v} A).projectiveStableFunctor).kerIdeal ≤
      homotopyIdeal A := by
  intro P Q f hf
  have hE := GorensteinProjectiveModuleCat.exactStructure_isFrobenius (A := A)
  rw [Functor.mem_kerIdeal_hom, Functor.comp_map,
    ExactStructure.projectiveStableFunctor_map_eq_zero_iff,
    ← hE.projectiveInjective_eq_isProjective] at hf
  exact (mem_homotopyIdeal_iff A f).2
    ⟨CochainComplex.IsTotallyAcyclic.homotopyZero P.property Q.property f.hom hf⟩

/-- A map of totally acyclic complexes whose stable map on cycles in some degree vanishes is
null-homotopic: its shift has vanishing stable cycles in degree zero. -/
theorem ker_stableCycles_le_homotopyIdeal (n : ℤ) :
    (cyclesFunctor A n ⋙
      (GorensteinProjectiveModuleCat.exactStructure.{v} A).projectiveStableFunctor).kerIdeal ≤
      homotopyIdeal A := by
  intro P Q f hf
  let S := (GorensteinProjectiveModuleCat.exactStructure.{v} A).projectiveStableFunctor
  rw [← shift_map_mem_homotopyIdeal_iff A f n]
  apply ker_stableCycles_zero_le_homotopyIdeal
  rw [Functor.mem_kerIdeal_hom, Functor.comp_map] at hf ⊢
  rw [← cancel_mono (S.map ((shiftCyclesIso A n).hom.app Q)), ← S.map_comp,
    ← Functor.comp_map, (shiftCyclesIso A n).hom.naturality, S.map_comp, hf]
  simp

/-- Stable cycles in any degree are faithful on chain-homotopy classes. -/
instance (n : ℤ) : (stableCyclesFunctor.{v} A n).Faithful :=
  (MorphismIdeal.faithful_lift_iff _ _ _).2 (ker_stableCycles_le_homotopyIdeal A n)

/-- The cycles in degree zero of the lift of a map of cycles give back that map. -/
theorem cyclesFunctor_map_lift {P Q : TotallyAcyclicComplex.{v} A}
    (g : (cyclesFunctor A 0).obj P ⟶ (cyclesFunctor A 0).obj Q) :
    (cyclesFunctor A 0).map (ObjectProperty.homMk
      (CochainComplex.IsTotallyAcyclic.lift P.property Q.property g.hom)) = g := by
  ext : 1
  exact CochainComplex.IsTotallyAcyclic.cyclesMap_lift _ _ _

/-- Every stable map of cycles in degree `n` comes from a chain map: lift it on the shift by `n`,
where it becomes a map of cycles in degree zero, and shift back. -/
instance (n : ℤ) : (stableCyclesFunctor.{v} A n).Full where
  map_surjective {P Q} g := by
    obtain ⟨g₀, rfl⟩ :=
      (GorensteinProjectiveModuleCat.exactStructure.{v} A).projectiveStableFunctor.map_surjective g
    let e := shiftCyclesIso A n
    let sh := shiftFunctor (TotallyAcyclicComplex.{v} A) n
    let g₁ : (cyclesFunctor A 0).obj (sh.obj P.as) ⟶ (cyclesFunctor A 0).obj (sh.obj Q.as) :=
      e.hom.app P.as ≫ g₀ ≫ e.inv.app Q.as
    let ψ : sh.obj P.as ⟶ sh.obj Q.as := ObjectProperty.homMk
      (CochainComplex.IsTotallyAcyclic.lift (sh.obj P.as).property (sh.obj Q.as).property g₁.hom)
    refine ⟨(quotient A).map (sh.preimage ψ), ?_⟩
    rw [stableCyclesFunctor_map_quotient_map]
    congr 1
    rw [← cancel_epi (e.hom.app P.as), ← e.hom.naturality, Functor.comp_map, Functor.map_preimage,
      cyclesFunctor_map_lift]
    simp [g₁]

/-- Stable cycles in any degree are an equivalence; essential surjectivity is
`TauCeti.TotallyAcyclicComplex.cyclesFunctor_essSurj`. -/
instance (n : ℤ) : (stableCyclesFunctor.{v} A n).IsEquivalence where

/-- **The stable category of finitely generated Gorenstein-projective modules is equivalent to
the homotopy category of totally acyclic complexes of finitely generated projective modules**, by
cycles in degree zero. The inverse sends a module to a complete resolution of it, chosen through
`TauCeti.TotallyAcyclicComplex.cyclesFunctor_essSurj`. -/
abbrev stableCyclesEquivalence : HomotopyCategory.{v} A ≌
    (GorensteinProjectiveModuleCat.exactStructure.{v} A).ProjectiveStableCategory :=
  (stableCyclesFunctor.{v} A 0).asEquivalence

instance : (stableCyclesEquivalence.{v} A).functor.Additive := by
  rw [stableCyclesEquivalence, Functor.asEquivalence_functor]
  infer_instance

section Inverse

local notation "S" => ExactStructure.projectiveStableFunctor
  (GorensteinProjectiveModuleCat.exactStructure A)

variable {A} {P Q : TotallyAcyclicComplex.{v} A} {X Y : GorensteinProjectiveModuleCat.{v} A}

/-- Any complete resolution of `X` computes the inverse equivalence on its stable class. -/
def stableCyclesEquivalenceInverseObjIso (e : (cyclesFunctor A 0).obj P ≅ X) :
    (stableCyclesEquivalence A).inverse.obj ((S).obj X) ≅ (quotient A).obj P :=
  (stableCyclesEquivalence A).inverse.mapIso ((S).mapIso e.symm) ≪≫
    (stableCyclesEquivalence A).unitIso.symm.app ((quotient A).obj P)

/-- The comparison with a specified resolution uses the inverse equivalence on the
identification of cycles, followed by the inverse of the unit. -/
theorem stableCyclesEquivalenceInverseObjIso_hom (e : (cyclesFunctor A 0).obj P ≅ X) :
    (stableCyclesEquivalenceInverseObjIso e).hom =
      (stableCyclesEquivalence A).inverse.map ((S).map e.inv) ≫
        (stableCyclesEquivalence A).unitIso.inv.app ((quotient A).obj P) :=
  (rfl)

/-- The inverse comparison applies the unit and then transports along the chosen
identification of degree-zero cycles. -/
theorem stableCyclesEquivalenceInverseObjIso_inv (e : (cyclesFunctor A 0).obj P ≅ X) :
    (stableCyclesEquivalenceInverseObjIso e).inv =
      (stableCyclesEquivalence A).unitIso.hom.app ((quotient A).obj P) ≫
        (stableCyclesEquivalence A).inverse.map ((S).map e.hom) :=
  (rfl)

/-- In the chosen resolutions the inverse on a stable morphism is the homotopy class
of the comparison map lifting a representative on degree-zero cycles. -/
@[reassoc]
theorem stableCyclesEquivalence_inverse_map_comp_inverseObjIso_hom
    (e : (cyclesFunctor A 0).obj P ≅ X)
    (e' : (cyclesFunctor A 0).obj Q ≅ Y) (g : X ⟶ Y) :
    (stableCyclesEquivalence A).inverse.map ((S).map g) ≫
        (stableCyclesEquivalenceInverseObjIso e').hom =
      (stableCyclesEquivalenceInverseObjIso e).hom ≫ (quotient A).map (ObjectProperty.homMk
        (P.property.lift Q.property (e.hom ≫ g ≫ e'.inv).hom)) := by
  let f : P ⟶ Q := ObjectProperty.homMk
    (P.property.lift Q.property (e.hom ≫ g ≫ e'.inv).hom)
  have hf : (stableCyclesEquivalence A).functor.map ((quotient A).map f) =
      (S).map (e.hom ≫ g ≫ e'.inv) :=
    (stableCyclesFunctor_map_quotient_map A 0 f).trans
      ((S).congr_map (cyclesFunctor_map_lift A (e.hom ≫ g ≫ e'.inv)))
  have h := (stableCyclesEquivalence A).unitIso.inv.naturality ((quotient A).map f)
  rw [Functor.comp_map, hf, Functor.id_map] at h
  simp only [stableCyclesEquivalenceInverseObjIso_hom, Category.assoc]
  rw [← h]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]

end Inverse

end TotallyAcyclicComplex

end TauCeti

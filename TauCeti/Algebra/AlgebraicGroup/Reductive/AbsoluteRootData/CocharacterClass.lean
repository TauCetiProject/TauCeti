/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Conjugation

/-!
# Conjugacy classes of cocharacters of a reductive group

Let `G` be a reductive group over a field `k`, with an absolute root datum `D`: a torus `T` which is
maximal over the algebraic closure, and a based root datum with cocharacter lattice `Y = X_*(T)`.
This file identifies the conjugacy classes of cocharacters of `G` over the algebraic closure
(`TauCeti.CocharacterClass`) with the Weyl orbits in `Y`, or with the dominant elements of `Y`.

The class of the cocharacter `y` of `T` is `D.cocharacterClass y`. Every class has this form, since
the maximal tori are conjugate, and `y` and `y'` have the same class exactly when they are conjugate
under the Weyl group. The absolute Galois group acts on the classes. For the action on `Y`, one can
take the action on the cocharacters of `T` or the action on the based root datum, because the two
differ by the Weyl group. The second one preserves dominance.

Now let `D'` be an absolute root datum of a group `G'`, and let `ψ : G ≃ G'` be an isomorphism over
the algebraic closure. Then `ψ` maps the class of `y` to the class of the image of `y` under the
canonical equivalence of based root data. For `G' = G` and `ψ` the identity, this says that the
identification does not depend on the choice of the torus and the base.

## Main definitions

* `TauCeti.AbsoluteRootData.cocharacterClass`: the conjugacy class of a cocharacter of the torus.
* `TauCeti.AbsoluteRootData.cocharacterClassEquiv`: the bijection from the Weyl orbits in `Y` to the
  conjugacy classes.
* `TauCeti.AbsoluteRootData.cocharacterClassEquivDominantChamber`: the bijection from the conjugacy
  classes to the dominant elements of `Y`.
* `TauCeti.AbsoluteRootData.dominantCocharacter`: the dominant element of `Y` in a conjugacy class.
* `TauCeti.AbsoluteRootData.cocharacterClassToFundamentalGroup`: the class of a cocharacter in the
  algebraic fundamental group `π₁(G)`.

## Main results

* `TauCeti.AbsoluteRootData.cocharacterClass_surjective` and
  `TauCeti.AbsoluteRootData.cocharacterClass_eq_iff`: the conjugacy classes are the Weyl orbits.
* `TauCeti.AbsoluteRootData.smul_cocharacterClass` and
  `TauCeti.AbsoluteRootData.smul_cocharacterClass_galoisAction`: the action of the Galois group.
* `TauCeti.AbsoluteRootData.map_cocharacterClass`: the image under an isomorphism over the algebraic
  closure.
* `TauCeti.AbsoluteRootData.dominantCocharacter_eq_iff`: the characterization of the dominant
  element.
* `TauCeti.AbsoluteRootData.dominantCocharacter_smul` and
  `TauCeti.AbsoluteRootData.dominantCocharacter_map`: the dominant element is compatible with the
  Galois action on the based root datum and with isomorphisms over the algebraic closure.
* `TauCeti.AbsoluteRootData.dualGaloisRepresentation_galoisAction_comp_dominantCocharacter`: the
  same for a group mapping to the absolute Galois group.
* `TauCeti.AbsoluteRootData.cocharacterClassToFundamentalGroup_smul` and
  `TauCeti.AbsoluteRootData.cocharacterClassToFundamentalGroup_map`: the class in `π₁(G)` is
  compatible with the Galois action and with isomorphisms over the algebraic closure.

## References

* R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
  Lemma 1.1.3.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
-/

public section

open CategoryTheory MulAction RootPairing
open scoped TensorProduct

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H H' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H' ι' X' Y')
  {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}

/-! ### The conjugacy class of a cocharacter of the torus -/

/-- **The conjugacy class over the algebraic closure of a cocharacter `y` of the torus**: the class
of the composite `𝔾ₘ → T → G`. -/
noncomputable def cocharacterClass (y : Y) :
    CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) :=
  .ofHom (CommHopfAlgCat.ofHom (D.torusRestriction.cocharacter (D.cocharacterHom y)))

/-- The class of `y` is represented by the composite of the inclusion of the torus with the
cocharacter `y` of the torus. -/
theorem cocharacterClass_def (y : Y) :
    D.cocharacterClass y =
      .ofHom (CommHopfAlgCat.ofHom (D.torusRestriction.cocharacter (D.cocharacterHom y))) :=
  (rfl)

variable {D D'} in
/-- **An isomorphism over the algebraic closure maps the class of a cocharacter to the class of its
image under every equivalence of root data induced by conjugation.** -/
theorem IsConjugation.map_cocharacterClass {f : D.rootDatum.Equiv D'.rootDatum}
    (hf : D.IsConjugation D' e f) (y : Y) :
    CocharacterClass.map e.hom (D.cocharacterClass y) =
      D'.cocharacterClass (f.coweightEquiv.symm y) := by
  obtain ⟨y, rfl⟩ := f.coweightEquiv.surjective y
  obtain ⟨g, hg⟩ := (HopfIdeal.isCharacterConjugation_iff.mp
    (isConjugation_iff.mp hf)).exists_conjCocharacter_cocharacter_eq
  rw [← D.torusRestriction_def, ← D'.torusRestriction_def] at hg
  rw [LinearEquiv.symm_apply_apply, cocharacterClass_def, cocharacterClass_def,
    CocharacterClass.map_ofHom, eq_comm,
    CocharacterClass.ofHom_eq_ofHom_iff_exists_conjCocharacter_eq]
  refine ⟨g, ?_⟩
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_ofHom, hg,
    cocharacterHom_comp_characterMulEquiv, BialgHom.cocharacter_comp]

variable (e) in
/-- **An isomorphism `ψ : G ≃ G'` over the algebraic closure maps the class of a cocharacter to the
class of its image under the canonical equivalence of based root data.** For `G' = G` and `ψ` the
identity, this compares the classes given by two maximal tori. -/
theorem map_cocharacterClass (y : Y) :
    CocharacterClass.map e.hom (D.cocharacterClass y) =
      D'.cocharacterClass ((D.comparison D' e).coweightEquiv.symm y) :=
  (D.isConjugation_comparison D' e).map_cocharacterClass y

/-- The class of a cocharacter only depends on its Weyl orbit. -/
@[simp]
theorem cocharacterClass_weylGroup_smul (w : D.rootDatum.flip.weylGroup) (y : Y) :
    D.cocharacterClass (w • y) = D.cocharacterClass y := by
  obtain ⟨w, rfl⟩ := (weylGroupFlipEquiv D.rootDatum).surjective w
  have h := (isConjugation_self_iff.mpr w.property).map_cocharacterClass y
  rw [Iso.refl_hom, CocharacterClass.map_id] at h
  rw [h, weylGroupFlipEquiv_smul]

/-- **Every cocharacter over the algebraic closure is conjugate to a cocharacter of the torus.** -/
theorem cocharacterClass_surjective : Function.Surjective D.cocharacterClass := by
  refine fun C ↦ C.induction_on fun μ ↦ ?_
  obtain ⟨g, φ, hφ⟩ := BialgHom.exists_conjCocharacter_cocharacter_eq
    (H := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
    D.isMaximalTorus_kerOfSurjective_torusRestriction μ.hom
  obtain ⟨y, rfl⟩ := D.cocharacterHom_bijective.2 φ
  exact ⟨y, CocharacterClass.ofHom_eq_ofHom_iff_exists_conjCocharacter_eq.mpr ⟨g, hφ⟩⟩

/-- **Two cocharacters of the torus are conjugate over the algebraic closure exactly when they lie
in one Weyl orbit.** -/
theorem cocharacterClass_eq_iff {y y' : Y} :
    D.cocharacterClass y = D.cocharacterClass y' ↔ y ∈ orbit D.rootDatum.flip.weylGroup y' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [eq_comm, cocharacterClass_def, cocharacterClass_def,
      CocharacterClass.ofHom_eq_ofHom_iff_exists_conjCocharacter_eq] at h
    obtain ⟨w, hw, hwy⟩ := (BialgHom.exists_conjCocharacter_cocharacter_eq_iff
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
      D.isMaximalTorus_kerOfSurjective_torusRestriction).mp h
    -- The element `w` of the Weyl group of the torus comes from the Weyl group of the root datum.
    simp only [torusRestriction_def] at hw
    rw [← D.torus.absoluteWeylGroup_def D.isTorus,
      ← HopfIdeal.isCharacterConjugation_self_iff] at hw
    obtain ⟨f, rfl⟩ := exists_characterMulEquiv_weightEquiv_eq hw
    have hf := D.characterMulEquiv_mem_absoluteWeylGroup_iff.mp
      (HopfIdeal.isCharacterConjugation_self_iff.mp hw)
    rw [cocharacterHom_comp_characterMulEquiv, D.cocharacterHom_bijective.1.eq_iff] at hwy
    refine mem_orbit_iff.mpr ⟨(weylGroupFlipEquiv D.rootDatum ⟨f, hf⟩)⁻¹, ?_⟩
    rw [inv_smul_eq_iff, ← hwy, weylGroupFlipEquiv_smul, LinearEquiv.symm_apply_apply]
  · rintro ⟨w, rfl⟩
    exact D.cocharacterClass_weylGroup_smul w y'

/-- **The conjugacy classes of cocharacters over the algebraic closure are the Weyl orbits of
cocharacters of the torus.** -/
noncomputable def cocharacterClassEquiv : orbitRel.Quotient D.rootDatum.flip.weylGroup Y ≃
    CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) :=
  (Quotient.congrRight fun _ _ ↦ orbitRel_apply.trans D.cocharacterClass_eq_iff.symm).trans
    (Setoid.quotientKerEquivOfSurjective _ D.cocharacterClass_surjective)

/-- The bijection sends the Weyl orbit of `y` to the conjugacy class of `y`. -/
@[simp]
theorem cocharacterClassEquiv_mk (y : Y) :
    D.cocharacterClassEquiv (Quotient.mk'' y) = D.cocharacterClass y :=
  -- Both equivalences composed in the definition are computed on representatives, for which Mathlib
  -- has no evaluation lemmas.
  (rfl)

/-- The inverse bijection sends the conjugacy class of `y` to the Weyl orbit of `y`. -/
@[simp]
theorem cocharacterClassEquiv_symm_cocharacterClass (y : Y) :
    D.cocharacterClassEquiv.symm (D.cocharacterClass y) = Quotient.mk'' y := by
  rw [Equiv.symm_apply_eq, cocharacterClassEquiv_mk]

/-! ### The Galois action -/

/-- **The Galois action on the conjugacy classes is induced by the action on the cocharacters of the
torus.** -/
theorem smul_cocharacterClass (σ : Field.absoluteGaloisGroup k) (y : Y) :
    σ • D.cocharacterClass y =
      D.cocharacterClass (dualGaloisAction D.torusGaloisAction σ • y) := by
  rw [CocharacterClass.absoluteGaloisGroup_smul_def, cocharacterClass_def, cocharacterClass_def,
    CocharacterClass.smul_ofHom]
  refine congrArg _ (CommHopfAlgCat.hom_ext ?_)
  have hσ := D.cocharacterHom_comp_characterMulEquiv D (D.torusGaloisAction σ⁻¹) y
  rw [characterMulEquiv_torusGaloisAction, CommHopfAlgCat.toMulAut_absoluteGaloisGroup,
    map_inv] at hσ
  rw [CocharacterClass.scalarConjCocharacter_hom, CommHopfAlgCat.hom_ofHom,
    CommHopfAlgCat.hom_ofHom, torusRestriction_def,
    BialgHom.scalarConjCocharacter_cocharacter_characterRestriction, hσ]
  simp only [dualGaloisAction_apply, Equiv.autFlip_smul_coweight, map_inv, Equiv.coweightEquiv_inv,
    LinearEquiv.coe_inv]

/-- **The Galois action on the conjugacy classes is induced by the action on the based root
datum**, which preserves dominance: it differs from the action on the cocharacters of the torus by
the Weyl group. -/
theorem smul_cocharacterClass_galoisAction (σ : Field.absoluteGaloisGroup k) (y : Y) :
    σ • D.cocharacterClass y = D.cocharacterClass (dualGaloisAction D.galoisAction σ • y) := by
  obtain ⟨w, hw, h⟩ := D.exists_weylGroup_mul_eq_galoisAction σ
  rw [smul_cocharacterClass, dualGaloisAction_apply, dualGaloisAction_apply, ← h, map_mul, mul_smul]
  exact (D.cocharacterClass_weylGroup_smul ⟨_, Equiv.autFlip_mem_weylGroup hw⟩ _).symm

/-! ### The dominant cocharacter in a conjugacy class -/

/-- **The conjugacy classes of cocharacters over the algebraic closure are the dominant cocharacters
of the torus.** -/
noncomputable def cocharacterClassEquivDominantChamber :
    CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) ≃
      dominantChamber D.rootDatum.flip D.base.flip :=
  have := D.finite_index
  D.cocharacterClassEquiv.symm.trans (D.rootDatum.flip.weylOrbitEquivDominantChamber D.base.flip)

/-- **The dominant cocharacter of the torus in a conjugacy class of cocharacters** over the
algebraic closure. -/
noncomputable def dominantCocharacter
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) : Y :=
  D.cocharacterClassEquivDominantChamber C

/-- The bijection with the dominant cocharacters sends a class to its dominant element. -/
@[simp]
theorem coe_cocharacterClassEquivDominantChamber
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    (D.cocharacterClassEquivDominantChamber C : Y) = D.dominantCocharacter C :=
  (rfl)

/-- The bijection with the dominant cocharacters sends a dominant cocharacter to its class. -/
@[simp]
theorem cocharacterClassEquivDominantChamber_symm_apply
    (y : dominantChamber D.rootDatum.flip D.base.flip) :
    D.cocharacterClassEquivDominantChamber.symm y = D.cocharacterClass y := by
  have := D.finite_index
  rw [cocharacterClassEquivDominantChamber, Equiv.symm_trans_apply, Equiv.symm_symm,
    weylOrbitEquivDominantChamber_symm_apply]
  exact D.cocharacterClassEquiv_mk y

/-- The dominant element of a conjugacy class is dominant. -/
theorem dominantCocharacter_mem_dominantChamber
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.dominantCocharacter C ∈ dominantChamber D.rootDatum.flip D.base.flip :=
  (D.cocharacterClassEquivDominantChamber C).property

/-- The dominant element of a conjugacy class belongs to this class. -/
@[simp↓] -- Otherwise simp first rewrites the dominant element, as for a conjugate class.
theorem cocharacterClass_dominantCocharacter
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.cocharacterClass (D.dominantCocharacter C) = C := by
  rw [← coe_cocharacterClassEquivDominantChamber, ← cocharacterClassEquivDominantChamber_symm_apply,
    Equiv.symm_apply_apply]

/-- **Characterization of the dominant element of a conjugacy class**: it is the only dominant
cocharacter of the torus in this class. -/
theorem dominantCocharacter_eq_iff
    {C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)} {y : Y} :
    D.dominantCocharacter C = y ↔
      y ∈ dominantChamber D.rootDatum.flip D.base.flip ∧ D.cocharacterClass y = C := by
  refine ⟨?_, fun ⟨hy, h⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨D.dominantCocharacter_mem_dominantChamber C, D.cocharacterClass_dominantCocharacter C⟩
  · rw [← h, ← D.cocharacterClassEquivDominantChamber_symm_apply ⟨y, hy⟩,
      ← coe_cocharacterClassEquivDominantChamber, Equiv.apply_symm_apply]

/-- Two conjugacy classes with the same dominant element are equal. -/
theorem dominantCocharacter_injective : Function.Injective D.dominantCocharacter :=
  Function.LeftInverse.injective D.cocharacterClass_dominantCocharacter

/-- The dominant element of the class of `y` is the dominant representative of the Weyl orbit of
`y`. The instance argument is `TauCeti.AbsoluteRootData.finite_index`. -/
@[simp]
theorem dominantCocharacter_cocharacterClass [Finite ι] (y : Y) :
    D.dominantCocharacter (D.cocharacterClass y) =
      D.rootDatum.flip.dominantRepresentative D.base.flip y :=
  D.dominantCocharacter_eq_iff.mpr
    ⟨D.rootDatum.flip.dominantRepresentative_mem_dominantChamber D.base.flip y,
      D.cocharacterClass_eq_iff.mpr (D.rootDatum.flip.dominantRepresentative_mem_orbit _ y)⟩

/-- **The dominant element is compatible with the Galois action**, for the action on the based root
datum. -/
@[simp]
theorem dominantCocharacter_smul (σ : Field.absoluteGaloisGroup k)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.dominantCocharacter (σ • C) =
      dualGaloisAction D.galoisAction σ • D.dominantCocharacter C := by
  refine D.dominantCocharacter_eq_iff.mpr ⟨?_, ?_⟩
  · rw [Base.smul_mem_dominantChamber_iff_of_mem_basedAut
      (dualGaloisAction_preserves_dualBase D.galoisAction_mem_basedAut σ)]
    exact D.dominantCocharacter_mem_dominantChamber C
  · rw [← smul_cocharacterClass_galoisAction, cocharacterClass_dominantCocharacter]

/-- For a homomorphism `f` from `Γ` to the absolute Galois group, the action of `Γ` on the
cocharacter lattice through the based root datum carries the dominant element of a conjugacy class
to that of the conjugate class. -/
theorem dualGaloisRepresentation_galoisAction_comp_dominantCocharacter {Γ : Type*} [Monoid Γ]
    (f : Γ →* Field.absoluteGaloisGroup k) (γ : Γ)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.rootDatum.dualGaloisRepresentation (D.galoisAction.comp f) γ (D.dominantCocharacter C) =
      D.dominantCocharacter (f γ • C) := by
  rw [dualGaloisRepresentation_comp, MonoidHom.comp_apply, dualGaloisRepresentation_apply,
    ← dominantCocharacter_smul]

variable (e) in
/-- **The dominant element is compatible with isomorphisms over the algebraic closure.** For
`G' = G` and `ψ` the identity, the dominant elements for two choices of a torus and a base
correspond under the canonical equivalence of based root data. -/
theorem dominantCocharacter_map
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D'.dominantCocharacter (CocharacterClass.map e.hom C) =
      (D.comparison D' e).coweightEquiv.symm (D.dominantCocharacter C) := by
  refine D'.dominantCocharacter_eq_iff.mpr ⟨?_, ?_⟩
  · have h := (Equiv.weightEquiv_mem_dominantChamber_map_iff D.base.flip
      (RootPairing.Equiv.symm _ _ (D.comparison D' e).flip)).mpr
        (D.dominantCocharacter_mem_dominantChamber C)
    rwa [Equiv.weightEquiv_symm_flip, ← Base.flip_map, map_base_comparison] at h
  · rw [← map_cocharacterClass, cocharacterClass_dominantCocharacter]

/-! ### The class in the algebraic fundamental group -/

/-- **The class in the algebraic fundamental group** `π₁(G)` of a conjugacy class of cocharacters
over the algebraic closure: the class of any cocharacter of the torus which belongs to it
(`TauCeti.AbsoluteRootData.cocharacterClassToFundamentalGroup_cocharacterClass`). -/
noncomputable def cocharacterClassToFundamentalGroup
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.fundamentalGroup :=
  Submodule.Quotient.mk (D.dominantCocharacter C)

/-- The class in `π₁(G)` of a conjugacy class is that of its dominant element. -/
theorem cocharacterClassToFundamentalGroup_def
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.cocharacterClassToFundamentalGroup C = Submodule.Quotient.mk (D.dominantCocharacter C) :=
  (rfl)

/-- The conjugacy class of a cocharacter `y` of the torus has the class of `y` in `π₁(G)`. -/
@[simp]
theorem cocharacterClassToFundamentalGroup_cocharacterClass (y : Y) :
    D.cocharacterClassToFundamentalGroup (D.cocharacterClass y) = Submodule.Quotient.mk y := by
  have := D.finite_index
  rw [cocharacterClassToFundamentalGroup, dominantCocharacter_cocharacterClass]
  -- The coroot span of a root datum is the root span of its dual by definition.
  exact mk_rootSpan_dominantRepresentative (P := D.rootDatum.flip) (b := D.base.flip) y

/-- Every element of `π₁(G)` is the class of a conjugacy class of cocharacters. -/
theorem cocharacterClassToFundamentalGroup_surjective :
    Function.Surjective D.cocharacterClassToFundamentalGroup := fun c ↦ by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (D.rootDatum.corootSpan ℤ) c
  exact ⟨D.cocharacterClass y, D.cocharacterClassToFundamentalGroup_cocharacterClass y⟩

/-- **The class in `π₁(G)` commutes with the Galois actions.** -/
@[simp]
theorem cocharacterClassToFundamentalGroup_smul (σ : Field.absoluteGaloisGroup k)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.cocharacterClassToFundamentalGroup (σ • C) =
      D.fundamentalGroupRepresentation σ (D.cocharacterClassToFundamentalGroup C) := by
  obtain ⟨y, rfl⟩ := D.cocharacterClass_surjective C
  rw [smul_cocharacterClass, cocharacterClassToFundamentalGroup_cocharacterClass,
    cocharacterClassToFundamentalGroup_cocharacterClass, fundamentalGroupRepresentation_mk]

variable (e) in
/-- **The class in the algebraic fundamental group is compatible with isomorphisms over the
algebraic closure.** For `G' = G` and `ψ` the identity, this says that it does not depend on the
choice of the torus and the base. -/
theorem cocharacterClassToFundamentalGroup_map
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D'.cocharacterClassToFundamentalGroup (CocharacterClass.map e.hom C) =
      D.fundamentalGroupEquiv D' e (D.cocharacterClassToFundamentalGroup C) := by
  rw [cocharacterClassToFundamentalGroup, D.dominantCocharacter_map D' e C,
    cocharacterClassToFundamentalGroup, fundamentalGroupEquiv_mk]

end TauCeti.AbsoluteRootData

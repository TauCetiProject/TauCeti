/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Map

/-!
# Composition of tropical pairings

Tropical pairings compose when the first character map lands in the character submodule on which
the second is defined. Their graded Lie maps then compose on the character-restricted tropical
vertex Lie algebras, and their completed BCH maps compose at the composite cutoff modulus. In
particular, intermediate character submodules need not be the full character space, and degree
maps need not be injective.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Composition.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* M. Gross and B. Siebert, *From real affine geometry to complex geometry*,
  Ann. of Math. 174 (2011), arXiv:0712.2387v2.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(ii), arXiv:1503.06183v5.
-/

public section

noncomputable section

namespace TauCeti.TropicalPairing

open TropicalVertex

section Data

variable {R Γ Λ Γ' Λ' Γ'' Λ'' : Type*} [CommSemiring R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  [AddCommMonoid Γ''] [AddCommMonoid Λ'']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {f : PositiveDegrees Γ''}
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ρ'' : Γ'' →+ Λ''}
  {U : Submodule R (Λ →+ R)} {V : Submodule R (Λ' →+ R)}

/-- The identity pairing on a selected character submodule. -/
def id (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (U : Submodule R (Λ →+ R)) :
    TropicalPairing d d ρ ρ U where
  degreeMap := PositiveDegreeMap.id d
  characterMap := U.subtype
  eval_eq m n _ := by simp

/-- The identity pairing has the identity positive degree map. -/
@[simp]
theorem id_degreeMap : (id d ρ U).degreeMap = PositiveDegreeMap.id d := (rfl)

/-- The identity pairing leaves selected characters unchanged. -/
@[simp]
theorem id_characterMap (m : U) : (id d ρ U).characterMap m = m.val := (rfl)

/-- The identity pairing keeps characters in its selected submodule. -/
theorem id_characterMap_mem (m : U) : (id d ρ U).characterMap m ∈ U := m.property

variable (p : TropicalPairing d e ρ ρ' U) (q : TropicalPairing e f ρ' ρ'' V)

/-- Compose pairings on their character domains. The cutoff modulus is
`p.degreeMap.modulus ∘ q.degreeMap.modulus`. -/
-- Expose the degree map so graded composition has the index of the composed pairing.
@[expose] def comp (q : TropicalPairing e f ρ' ρ'' V) (p : TropicalPairing d e ρ ρ' U)
    (h : ∀ m, p.characterMap m ∈ V) : TropicalPairing d f ρ ρ'' U where
  degreeMap := q.degreeMap.comp p.degreeMap
  characterMap := q.characterMap.comp (p.characterMap.codRestrict V h)
  eval_eq m n hn := by
    simpa only [LinearMap.comp_apply, LinearMap.codRestrict_apply,
      PositiveDegreeMap.comp_apply] using
      (q.eval_eq ((p.characterMap.codRestrict V h) m) (p.degreeMap.map_mem hn)).trans
        (by simpa only [LinearMap.codRestrict_apply] using p.eval_eq m hn)

/-- The degree map of a composite pairing is the composite degree map. -/
@[simp]
theorem comp_degreeMap (h : ∀ m, p.characterMap m ∈ V) :
    (q.comp p h).degreeMap = q.degreeMap.comp p.degreeMap := (rfl)

/-- The character map of a composite pairing composes the underlying character maps. -/
@[simp]
theorem comp_characterMap (h : ∀ m, p.characterMap m ∈ V) (m : U) :
    (q.comp p h).characterMap m = q.characterMap ⟨p.characterMap m, h m⟩ := (rfl)

/-- A composite pairing keeps characters in any submodule containing the second character image. -/
theorem comp_characterMap_mem {W : Submodule R (Λ'' →+ R)}
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W) (m : U) :
    (q.comp p hp).characterMap m ∈ W :=
  hq ⟨p.characterMap m, hp m⟩

/-- Left identity for pairing composition. -/
@[simp]
theorem id_comp (h : ∀ m, p.characterMap m ∈ V) : (id e ρ' V).comp p h = p := by
  apply TropicalPairing.ext
  · simp only [comp_degreeMap, id_degreeMap, PositiveDegreeMap.id_comp]
  · apply LinearMap.ext
    intro m
    simp only [comp_characterMap, id_characterMap]

/-- Right identity for pairing composition. -/
@[simp]
theorem comp_id : p.comp (id d ρ U) id_characterMap_mem = p := by
  apply TropicalPairing.ext
  · simp only [comp_degreeMap, id_degreeMap, PositiveDegreeMap.comp_id]
  · apply LinearMap.ext
    intro m
    simp only [comp_characterMap, id_characterMap]

/-- Composition of pairings is associative on compatible character domains, including cutoff
moduli. -/
theorem comp_assoc {Γ''' Λ''' : Type*} [AddCommMonoid Γ'''] [AddCommMonoid Λ''']
    {g : PositiveDegrees Γ'''} {ρ''' : Γ''' →+ Λ'''} {W : Submodule R (Λ'' →+ R)}
    (r : TropicalPairing f g ρ'' ρ''' W)
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W) :
    (r.comp q hq).comp p hp = r.comp (q.comp p hp) (p.comp_characterMap_mem q hp hq) := by
  apply TropicalPairing.ext
  · simp only [comp_degreeMap, PositiveDegreeMap.comp_assoc]
  · apply LinearMap.ext
    intro m
    simp only [comp_characterMap]

end Data

section LieHom

variable {R Γ Λ Γ' Λ' Γ'' Λ'' : Type*} [CommRing R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  [AddCommMonoid Γ''] [AddCommMonoid Λ'']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {f : PositiveDegrees Γ''}
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ρ'' : Γ'' →+ Λ''}
  {U : Submodule R (Λ →+ R)} {V : Submodule R (Λ' →+ R)}
  (p : TropicalPairing d e ρ ρ' U) (q : TropicalPairing e f ρ' ρ'' V)

/-- The identity pairing induces the inclusion into the ambient tropical vertex Lie algebra. -/
@[simp]
theorem gradedLieHom_id_apply [DecidableEq Γ] (x : characterSubalgebra d ρ U) :
    (id d ρ U).gradedLieHom x = x.val := by
  have he : (id d ρ U).gradedLieHom.toLieHom = (characterSubalgebra d ρ U).incl := by
    apply characterSubalgebra_lieHom_ext
    intro n m
    rw [GradedLieHom.coe_toLieHom, gradedLieHom_restrictedSingle, LieSubalgebra.coe_incl,
      coe_restrictedSingle]
    exact single_congr d ρ (by simp) (by simp)
  exact LieHom.congr_fun he x

/-- The identity pairing acts as the identity on the selected character domain. -/
@[simp]
theorem codRestrictGradedLieHom_id_apply [DecidableEq Γ] (x : characterSubalgebra d ρ U) :
    (id d ρ U).codRestrictGradedLieHom id_characterMap_mem x = x := by
  apply Subtype.ext
  rw [coe_codRestrictGradedLieHom]
  exact gradedLieHom_id_apply x

/-- Restricted to its original character domain, the identity pairing induces the identity Lie
homomorphism. -/
@[simp]
theorem toLieHom_codRestrictGradedLieHom_id [DecidableEq Γ] :
    ((id d ρ U).codRestrictGradedLieHom id_characterMap_mem).toLieHom = LieHom.id :=
  LieHom.ext codRestrictGradedLieHom_id_apply

/-- Composition of pairings agrees with composition of their graded Lie homomorphisms, using the
character restriction needed by the second pairing. -/
theorem gradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ']
    (h : ∀ m, p.characterMap m ∈ V) :
    (q.comp p h).gradedLieHom = q.gradedLieHom.comp (p.codRestrictGradedLieHom h) := by
  apply GradedLieHom.ext
  intro x
  suffices hh : (q.comp p h).gradedLieHom.toLieHom =
      q.gradedLieHom.toLieHom.comp (p.codRestrictGradedLieHom h).toLieHom by
    refine Eq.trans ?_ (GradedLieHom.comp_apply q.gradedLieHom (p.codRestrictGradedLieHom h) x).symm
    simpa only [GradedLieHom.coe_toLieHom, LieHom.comp_apply] using LieHom.congr_fun hh x
  apply characterSubalgebra_lieHom_ext
  intro n m
  simp only [LieHom.comp_apply, GradedLieHom.coe_toLieHom]
  rw [gradedLieHom_restrictedSingle, codRestrictGradedLieHom_restrictedSingle,
    gradedLieHom_restrictedSingle]
  exact single_congr f ρ'' (by simp) (by simp)

/-- The underlying Lie homomorphism of a composite pairing is the composite of its Lie maps. -/
@[simp]
theorem toLieHom_gradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ']
    (h : ∀ m, p.characterMap m ∈ V) :
    (q.comp p h).gradedLieHom.toLieHom =
      q.gradedLieHom.toLieHom.comp (p.codRestrictGradedLieHom h).toLieHom := by
  rw [gradedLieHom_comp, GradedLieHom.toLieHom_comp]

/-- On elements, a composite acts by applying the restricted first map and then the second. -/
@[simp]
theorem gradedLieHom_comp_apply [DecidableEq Γ] [DecidableEq Γ']
    (h : ∀ m, p.characterMap m ∈ V) (x : characterSubalgebra d ρ U) :
    (q.comp p h).gradedLieHom x = q.gradedLieHom (p.codRestrictGradedLieHom h x) := by
  simpa only [GradedLieHom.coe_toLieHom, LieHom.comp_apply] using
    LieHom.congr_fun (p.toLieHom_gradedLieHom_comp q h) x

/-- Composition of pairings agrees with composition of their restricted graded Lie homomorphisms. -/
theorem codRestrictGradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ']
    {W : Submodule R (Λ'' →+ R)}
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W) :
    (q.comp p hp).codRestrictGradedLieHom (p.comp_characterMap_mem q hp hq) =
      (q.codRestrictGradedLieHom hq).comp (p.codRestrictGradedLieHom hp) := by
  apply GradedLieHom.ext
  intro x
  apply Subtype.ext
  change ((q.comp p hp).codRestrictGradedLieHom (p.comp_characterMap_mem q hp hq) x).val =
    (((q.codRestrictGradedLieHom hq).comp (p.codRestrictGradedLieHom hp)) x).val
  simp only [GradedLieHom.comp_apply, coe_codRestrictGradedLieHom]
  exact p.gradedLieHom_comp_apply q hp x

/-- Restricting the underlying Lie homomorphism of a composite pairing commutes with composition. -/
@[simp]
theorem toLieHom_codRestrictGradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ']
    {W : Submodule R (Λ'' →+ R)}
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W) :
    ((q.comp p hp).codRestrictGradedLieHom (p.comp_characterMap_mem q hp hq)).toLieHom =
      (q.codRestrictGradedLieHom hq).toLieHom.comp (p.codRestrictGradedLieHom hp).toLieHom := by
  rw [codRestrictGradedLieHom_comp, GradedLieHom.toLieHom_comp]

section Completion

open scoped TropicalVertex

variable [Algebra ℚ R]

/-- On the completed BCH group of a selected character domain, the identity pairing induces the
identity group homomorphism. -/
@[simp]
theorem completedMap_codRestrictGradedLieHom_id [DecidableEq Γ] :
    ((id d ρ U).codRestrictGradedLieHom id_characterMap_mem).completedMap =
      MonoidHom.id (d.completedBCHGroup (restrictedGrading d ρ U)) := by
  exact (GradedLieHom.completedMap_congr _
    (GradedLieHom.id (restrictedGrading d ρ U))
    (LieHom.congr_fun (by
      rw [GradedLieHom.toLieHom_id, toLieHom_codRestrictGradedLieHom_id]))).trans
    GradedLieHom.completedMap_id

/-- Pairing maps compose on completed BCH groups, with cutoff modulus
`p.degreeMap.modulus ∘ q.degreeMap.modulus`. -/
@[simp]
theorem completedMap_gradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ'] [DecidableEq Γ'']
    (h : ∀ m, p.characterMap m ∈ V) :
    (q.comp p h).gradedLieHom.completedMap =
      q.gradedLieHom.completedMap.comp (p.codRestrictGradedLieHom h).completedMap := by
  exact (congrArg GradedLieHom.completedMap (p.gradedLieHom_comp q h)).trans
    (GradedLieHom.completedMap_comp _ _)

/-- Restricted completed maps compose through arbitrary intermediate and final character
submodules. -/
@[simp]
theorem completedMap_codRestrictGradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ'] [DecidableEq Γ'']
    {W : Submodule R (Λ'' →+ R)} (hp : ∀ m, p.characterMap m ∈ V)
    (hq : ∀ m, q.characterMap m ∈ W) :
    ((q.comp p hp).codRestrictGradedLieHom (p.comp_characterMap_mem q hp hq)).completedMap =
      (q.codRestrictGradedLieHom hq).completedMap.comp
        (p.codRestrictGradedLieHom hp).completedMap := by
  exact (congrArg GradedLieHom.completedMap (p.codRestrictGradedLieHom_comp q hp hq)).trans
    (GradedLieHom.completedMap_comp _ _)

end Completion

end LieHom

end TauCeti.TropicalPairing

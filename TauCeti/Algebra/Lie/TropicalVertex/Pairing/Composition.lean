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

Pairing composition is defined in `TauCeti.Algebra.Lie.TropicalVertex.Pairing.Basic`.
Here `gradedLieHom` and `codRestrictGradedLieHom` respect identities and composition, as do
their completed BCH maps. The composite uses the character restriction of the first map
and the composite cutoff modulus. Degree maps need not be injective.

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
  Example 2.1(i), arXiv:1503.06183v5.
-/

public section

noncomputable section

namespace TauCeti.TropicalPairing

open TropicalVertex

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
theorem toLieHom_gradedLieHom_id [DecidableEq Γ] :
    (id d ρ U).gradedLieHom.toLieHom = (characterSubalgebra d ρ U).incl := by
  apply characterSubalgebra_lieHom_ext
  intro n m
  rw [GradedLieHom.coe_toLieHom, gradedLieHom_restrictedSingle, LieSubalgebra.coe_incl,
    coe_restrictedSingle]
  exact single_congr d ρ (by simp) (by simp)

/-- The ambient Lie map of the identity pairing sends a character to its underlying element. -/
@[simp]
theorem gradedLieHom_id_apply [DecidableEq Γ] (x : characterSubalgebra d ρ U) :
    (id d ρ U).gradedLieHom x = x.val :=
  LieHom.congr_fun toLieHom_gradedLieHom_id x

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

/-- The underlying Lie homomorphism of a composite pairing is the composite of its Lie maps. -/
@[simp]
theorem toLieHom_gradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ']
    (h : ∀ m, p.characterMap m ∈ V) :
    (q.comp p h).gradedLieHom.toLieHom =
      q.gradedLieHom.toLieHom.comp (p.codRestrictGradedLieHom h).toLieHom := by
  apply characterSubalgebra_lieHom_ext
  intro n m
  simp only [LieHom.comp_apply, GradedLieHom.coe_toLieHom]
  rw [gradedLieHom_restrictedSingle, codRestrictGradedLieHom_restrictedSingle,
    gradedLieHom_restrictedSingle]
  exact single_congr f ρ'' (by simp) (by simp)

/-- On elements, a composite acts by applying the restricted first map and then the second. -/
@[simp]
theorem gradedLieHom_comp_apply [DecidableEq Γ] [DecidableEq Γ']
    (h : ∀ m, p.characterMap m ∈ V) (x : characterSubalgebra d ρ U) :
    (q.comp p h).gradedLieHom x = q.gradedLieHom (p.codRestrictGradedLieHom h x) := by
  simpa only [GradedLieHom.coe_toLieHom, LieHom.comp_apply] using
    LieHom.congr_fun (p.toLieHom_gradedLieHom_comp q h) x

/-- Composition of pairings agrees with composition of their graded Lie homomorphisms, using the
character restriction needed by the second pairing. -/
theorem gradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ']
    (h : ∀ m, p.characterMap m ∈ V) :
    (q.comp p h).gradedLieHom = q.gradedLieHom.comp (p.codRestrictGradedLieHom h) :=
  GradedLieHom.ext fun x ↦ (p.gradedLieHom_comp_apply q h x).trans
    (GradedLieHom.comp_apply q.gradedLieHom (p.codRestrictGradedLieHom h) x).symm

/-- Composition of pairings agrees with composition of their restricted graded Lie homomorphisms. -/
theorem codRestrictGradedLieHom_comp [DecidableEq Γ] [DecidableEq Γ']
    {W : Submodule R (Λ'' →+ R)}
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W) :
    (q.comp p hp).codRestrictGradedLieHom (p.comp_characterMap_mem q hp hq) =
      (q.codRestrictGradedLieHom hq).comp (p.codRestrictGradedLieHom hp) := by
  refine GradedLieHom.ext fun x ↦ Subtype.ext ?_
  calc
    _ = (q.comp p hp).gradedLieHom x := (q.comp p hp).coe_codRestrictGradedLieHom _ x
    _ = q.gradedLieHom (p.codRestrictGradedLieHom hp x) := p.gradedLieHom_comp_apply q hp x
    _ = (q.codRestrictGradedLieHom hq (p.codRestrictGradedLieHom hp x)).val :=
      (q.coe_codRestrictGradedLieHom hq _).symm
    _ = _ := congrArg Subtype.val
      (GradedLieHom.comp_apply (q.codRestrictGradedLieHom hq) (p.codRestrictGradedLieHom hp) x).symm

/-- Applying the restricted map of a composite transports the element in two steps.
Use `simp [hq]` to supply the second character restriction, which is not determined by the
composite restriction alone. -/
@[simp]
theorem codRestrictGradedLieHom_comp_apply [DecidableEq Γ] [DecidableEq Γ']
    {W : Submodule R (Λ'' →+ R)}
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W)
    (x : characterSubalgebra d ρ U) :
    (q.comp p hp).codRestrictGradedLieHom (p.comp_characterMap_mem q hp hq) x =
      q.codRestrictGradedLieHom hq (p.codRestrictGradedLieHom hp x) := by
  rw [codRestrictGradedLieHom_comp p q hp hq]
  exact GradedLieHom.comp_apply (q.codRestrictGradedLieHom hq) (p.codRestrictGradedLieHom hp) x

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
      MonoidHom.id (d.completedBCHGroup (restrictedGrading d ρ U)) :=
  GradedLieHom.completedMap_eq_id_of_toLieHom_eq_id _ toLieHom_codRestrictGradedLieHom_id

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

/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.RepresentationTheory.AsGroupHom
public import TauCeti.RepresentationTheory.Socle

/-!
# Finite orbits of socles and of the socle filtration

For a representation `ρ` of a group `G` on `V`, an automorphism `φ` of `G` fixes the conjugacy
class of `ρ.asGroupHom : G →* (V →ₗ V)ˣ` exactly when some linear equivalence `e : V ≃ V` carries
each `ρ g` to `ρ (φ g)` (`Representation.smul_conjugacyClass_asGroupHom_eq_iff`). A
subrepresentation carried to itself by every such `e` is then fixed along with `ρ`, as is the
quotient by it, so it and its quotient have finite orbit under a subgroup `H` of automorphisms of
`G` whenever `ρ` does (`TauCeti.HasFiniteConjugacyOrbitUnder.subrepresentation`,
`TauCeti.HasFiniteConjugacyOrbitUnder.quotient`).

The socle and the stages of the socle filtration are subrepresentations of this kind
(`Representation.map_socle_of_comp_eq`, `Representation.map_socleFiltration_of_comp_eq`). So for a
representation with finite orbit, the socle, every stage of the socle filtration and every quotient
by such a stage have finite orbit. Composing these, so do the socles of those quotients, which are
the graded pieces of the filtration (`Representation.map_mkQ_socleFiltration_succ`); over a field
they are semisimple (`Representation.isSemisimpleRepresentation_socle`). Matrix forms of a
representation in a basis have finite orbit exactly when the representation does
(`Representation.hasFiniteConjugacyOrbitUnder_matrixHom_iff`).

For a surface group and the subgroup of automorphisms representing the mapping class group this is
the step of Landesman and Litt that reduces questions about representations with finite orbit,
called MCG-finite there, to semisimple ones by induction on the socle filtration.

## Main results

* `TauCeti.HasFiniteConjugacyOrbitUnder.socle`: the socle of a representation with finite orbit has
  finite orbit.
* `TauCeti.HasFiniteConjugacyOrbitUnder.quotient_socle`: so does the quotient by the socle.
* `TauCeti.HasFiniteConjugacyOrbitUnder.socleFiltration`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.quotient_socleFiltration`: so do every stage of the socle
  filtration and the quotient by it.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), §8.7, which inducts on the socle filtration of an MCG-finite representation.
-/

public section

open MulAction

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- An automorphism `φ` of `G` fixes the conjugacy class of `ρ.asGroupHom` exactly when some linear
equivalence carries each `ρ g` to `ρ (φ g)`, that is, when `ρ` is equivalent to `ρ ∘ φ`. -/
theorem smul_conjugacyClass_asGroupHom_eq_iff (φ : MulAut G) :
    φ • ρ.asGroupHom.conjugacyClass = ρ.asGroupHom.conjugacyClass ↔
      ∃ e : V ≃ₗ[k] V, ∀ g, e ∘ₗ ρ g = ρ (φ g) ∘ₗ e := by
  rw [MonoidHom.ConjugacyClass.smul_conjugacyClass, MonoidHom.mulAut_smul_def,
    MonoidHom.conjugacyClass_eq_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨LinearMap.GeneralLinearGroup.generalLinearEquiv k V u⁻¹, fun g ↦ ?_⟩
    have hg := congrArg Units.val (DFunLike.congr_fun hu (φ g))
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      asGroupHom_apply, MulAut.conj_apply, Units.val_mul] at hg
    rw [LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap, hg]
    simp [← Module.End.mul_eq_comp, mul_assoc]
  · rintro ⟨e, he⟩
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e.symm,
      MonoidHom.ext fun g ↦ Units.ext <| LinearMap.ext fun v ↦ ?_⟩
    simpa [asGroupHom_apply, LinearMap.GeneralLinearGroup.ofLinearEquiv] using
      congrArg e.symm (LinearMap.congr_fun (he (φ.symm g)) v)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix form of a representation has finite conjugacy orbit exactly when the representation
does. -/
theorem hasFiniteConjugacyOrbitUnder_matrixHom_iff {H : Subgroup (MulAut G)}
    (b : Module.Basis ι k V) :
    TauCeti.HasFiniteConjugacyOrbitUnder H (ρ.matrixHom b) ↔
      TauCeti.HasFiniteConjugacyOrbitUnder H ρ.asGroupHom := by
  have : ρ.matrixHom b = (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).toMonoidHom.comp
      ρ.asGroupHom :=
    MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ by
      simp [asGroupHom_apply, LinearMap.toMatrixAlgEquiv_apply', LinearMap.toMatrix_apply]
  rw [this, TauCeti.hasFiniteConjugacyOrbitUnder_comp_mulEquiv_iff]

end Representation

namespace TauCeti.HasFiniteConjugacyOrbitUnder

section CommSemiring

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup (MulAut G)}

/-- A subrepresentation carried to itself by every linear equivalence between `ρ` and a twist
`ρ ∘ φ` by an automorphism `φ ∈ H` has finite orbit under `H` whenever `ρ` does. -/
theorem subrepresentation (h : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom)
    {W : Subrepresentation ρ}
    (hW : ∀ φ ∈ H, ∀ e : V ≃ₗ[k] V, (∀ g, e ∘ₗ ρ g = ρ (φ g) ∘ₗ e) →
      W.toSubmodule.map e.toLinearMap = W.toSubmodule) :
    HasFiniteConjugacyOrbitUnder H W.toRepresentation.asGroupHom := by
  refine h.of_stabilizer_le fun φ hφ ↦ ?_
  rw [mem_stabilizer_iff, Subgroup.smul_def, Representation.smul_conjugacyClass_asGroupHom_eq_iff]
    at hφ ⊢
  obtain ⟨e, he⟩ := hφ
  exact ⟨e.ofSubmodules _ _ (hW φ φ.property e he),
    fun g ↦ LinearMap.ext fun w ↦ Subtype.ext (LinearMap.congr_fun (he g) w)⟩

end CommSemiring

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup (MulAut G)}

/-- The quotient by a subrepresentation carried to itself by every linear equivalence between `ρ`
and a twist `ρ ∘ φ` by an automorphism `φ ∈ H` has finite orbit under `H` whenever `ρ` does. -/
theorem quotient (h : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) {W : Subrepresentation ρ}
    (hW : ∀ φ ∈ H, ∀ e : V ≃ₗ[k] V, (∀ g, e ∘ₗ ρ g = ρ (φ g) ∘ₗ e) →
      W.toSubmodule.map e.toLinearMap = W.toSubmodule) :
    HasFiniteConjugacyOrbitUnder H W.quotient.asGroupHom := by
  refine h.of_stabilizer_le fun φ hφ ↦ ?_
  rw [mem_stabilizer_iff, Subgroup.smul_def, Representation.smul_conjugacyClass_asGroupHom_eq_iff]
    at hφ ⊢
  obtain ⟨e, he⟩ := hφ
  exact ⟨Submodule.Quotient.equiv _ _ e (hW φ φ.property e he),
    fun g ↦ Submodule.linearMap_qext _ <|
      LinearMap.ext fun v ↦ congrArg Submodule.Quotient.mk (LinearMap.congr_fun (he g) v)⟩

/-- **The socle of a representation with finite orbit has finite orbit.** -/
theorem socle (h : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H (Representation.socle ρ).toRepresentation.asGroupHom :=
  h.subrepresentation fun φ _ e he ↦ Representation.map_socle_of_comp_eq φ e he

/-- **The quotient of a representation with finite orbit by its socle has finite orbit.** -/
theorem quotient_socle (h : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H (Representation.socle ρ).quotient.asGroupHom :=
  h.quotient fun φ _ e he ↦ Representation.map_socle_of_comp_eq φ e he

/-- **Every stage of the socle filtration of a representation with finite orbit has finite
orbit.** -/
theorem socleFiltration (h : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H (ρ.socleFiltration n).toRepresentation.asGroupHom :=
  h.subrepresentation fun φ _ e he ↦ Representation.map_socleFiltration_of_comp_eq φ e he n

/-- **The quotient of a representation with finite orbit by a stage of its socle filtration has
finite orbit.** The socle of this quotient, the next graded piece of the filtration, has finite
orbit by `TauCeti.HasFiniteConjugacyOrbitUnder.socle`. -/
theorem quotient_socleFiltration (h : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H (ρ.socleFiltration n).quotient.asGroupHom :=
  h.quotient fun φ _ e he ↦ Representation.map_socleFiltration_of_comp_eq φ e he n

end TauCeti.HasFiniteConjugacyOrbitUnder

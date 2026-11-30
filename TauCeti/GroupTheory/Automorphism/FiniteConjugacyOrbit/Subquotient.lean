/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RingTheory.SimpleModule.Loewy
import Mathlib.Algebra.Algebra.Pi
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Finite conjugacy orbits of characteristic subquotients, socle filtrations and semisimplifications

This file extends the closure properties of `TauCeti.HasFiniteConjugacyOrbitUnder` to
characteristic subquotients, the socle and socle filtration of a representation, and the
irreducible constituents of its semisimplification.

After bridging matrix-group homomorphisms (`Representation.ofGL`) and representation equivalences
to `HasFiniteConjugacyOrbitUnder`, we define the representation-level socle
`Representation.socle` and ascending socle filtration `Representation.socleFiltration` of a
representation over a field. Every bijective intertwining equivalence preserves the socle and every
filtration step, as does restriction along a surjective monoid homomorphism. For a
finite-dimensional representation, the filtration stabilizes at `⊤` in at most `finrank k V` steps,
has length at most `1` precisely when `ρ` is semisimple, and has semisimple graded pieces.

Consequently:
* any functorially defined characteristic subrepresentation family `F` and its quotient
  preserve `HasFiniteConjugacyOrbitUnder`
  (`TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_subrepresentation`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_quotient`);
* in particular, `ρ.socle`, `(ρ.socle).quotient`, `ρ.socleFiltration n`,
  `(ρ.socleFiltration n).quotient`, and every graded piece `(ρ.socleFiltration n).quotient.socle`
  inherit finite conjugacy orbits from `ρ`;
* for any automorphism `φ : MulAut G`, `ρ.semisimplification.comp φ` is equivalent to
  `(ρ.comp φ).semisimplification`, so `ρ.semisimplification` inherits `HasFiniteConjugacyOrbitUnder`
  from `ρ`;
* by Schur's lemma, every irreducible constituent of `ρ.semisimplification` (and in particular of
  `ρ` when `ρ` is semisimple) inherits `HasFiniteConjugacyOrbitUnder`.

## Main definitions

* `Representation.socle`: the socle of a representation as a subrepresentation.
* `Representation.socleFiltration`: the ascending socle filtration of a representation.

## Main results

* `Representation.isSemisimpleRepresentation_of_isTrivial`: every trivial representation over a
  field is semisimple.
* `TauCeti.hasFiniteConjugacyOrbitUnder_ofGL_iff`,
  `TauCeti.hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv`,
  `TauCeti.hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv`: bridge between
  `HasFiniteConjugacyOrbitUnder` and equivalence classes of representations.
* `TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_subrepresentation`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_quotient`: functorial characteristic
  subrepresentations and quotients preserve finite conjugacy orbits.
* `TauCeti.HasFiniteConjugacyOrbitUnder.socle`, `.socle_quotient`, `.socleFiltration`,
  `.socleFiltration_quotient`, `.socleFiltration_graded`: finite conjugacy orbits for the socle,
  socle filtration, and semisimple graded pieces.
* `Representation.equiv_semisimplification_comp`: `ρ.semisimplification.comp φ ≅ (ρ.comp φ)^ss`.
* `TauCeti.HasFiniteConjugacyOrbitUnder.semisimplification`: semisimplification preserves finite
  conjugacy orbits.
* `TauCeti.HasFiniteConjugacyOrbitUnder.of_intertwiningMap_semisimplification` and
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_semisimplification_intertwiningMap`: every irreducible
  constituent of `ρ.semisimplification` has finite conjugacy orbit.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Proposition 2.1.1 (p. 12) and §8.7 (p. 44).
-/

public section

open scoped MonoidAlgebra

section Trivial

/-- **Every trivial representation over a field is semisimple.** Any vector-space complement of a
subrepresentation is automatically `G`-invariant. -/
theorem Representation.isSemisimpleRepresentation_of_isTrivial {k G V : Type*} [Field k]
    [Monoid G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) [ρ.IsTrivial] :
    ρ.IsSemisimpleRepresentation := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_isCompl S.toSubmodule
  refine ⟨⟨C, fun g v hv ↦ by simpa [ρ.isTrivial_apply g v] using hv⟩, ?_⟩
  rw [← Subrepresentation.isCompl_toSubmodule]
  exact hC

end Trivial

namespace TauCeti

section Bridge

open Matrix

variable {G K K' : Type*} [Monoid G] [Group K] [Group K']

/-- Postcomposition by a multiplicative equivalence preserves and reflects finite conjugacy
orbits. -/
theorem _root_.MulEquiv.hasFiniteConjugacyOrbitUnder_comp_iff {H : Subgroup (MulAut G)}
    (e : K ≃* K') (ρ : G →* K) :
    HasFiniteConjugacyOrbitUnder H (e.toMonoidHom.comp ρ) ↔ HasFiniteConjugacyOrbitUnder H ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e.toMonoidHom⟩
  have hcomp : e.symm.toMonoidHom.comp (e.toMonoidHom.comp ρ) = ρ := by
    ext x
    simp
  simpa only [hcomp] using h.comp e.symm.toMonoidHom

/-- Passing between a matrix homomorphism `ρ : G →* GL n A` and its linear representation
`Representation.ofGL ρ` preserves and reflects `HasFiniteConjugacyOrbitUnder`. -/
theorem hasFiniteConjugacyOrbitUnder_ofGL_iff {G A n : Type*} [Group G] [CommSemiring A]
    [Fintype n] [DecidableEq n] {H : Subgroup (MulAut G)} (ρ : G →* GL n A) :
    HasFiniteConjugacyOrbitUnder H (Representation.ofGL ρ).asGroupHom ↔
      HasFiniteConjugacyOrbitUnder H ρ := by
  let e : GL n A ≃* (Module.End A (n → A))ˣ :=
    Units.mapEquiv (Matrix.toLinAlgEquiv' (R := A) (n := n)).toMulEquiv
  have hcomp : (Representation.ofGL ρ).asGroupHom = e.toMonoidHom.comp ρ :=
    MonoidHom.ext fun g ↦ Units.ext <| LinearMap.ext fun v ↦ by
      change (Representation.ofGL ρ g) v = (Matrix.toLin' (ρ g : Matrix n n A)) v
      rw [Representation.ofGL_apply]
  rw [hcomp]
  exact MulEquiv.hasFiniteConjugacyOrbitUnder_comp_iff e ρ

/-- If every `H`-pullback of a representation `ρ` is equivalent to one of a finite family of
representations `σ i` (possibly on different carrier spaces `W i`), then `ρ.asGroupHom` has finite
conjugacy orbit under `H`. -/
theorem hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv {R G V : Type*} [CommSemiring R]
    [Group G] [AddCommGroup V] [Module R V] {H : Subgroup (MulAut G)}
    (ρ : Representation R G V) {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (σ : ∀ i, Representation R G (W i))
    (hcover : ∀ φ ∈ H, ∃ i, Nonempty (_root_.Representation.Equiv (ρ.comp φ.toMonoidHom) (σ i))) :
    HasFiniteConjugacyOrbitUnder H ρ.asGroupHom := by
  classical
  let P (i : ι) : Prop :=
    ∃ φ ∈ H, Nonempty (_root_.Representation.Equiv (ρ.comp φ.toMonoidHom) (σ i))
  let rep : {i : ι // P i} → (G →* (Module.End R V)ˣ) := fun i ↦
    ρ.asGroupHom.comp i.property.choose.toMonoidHom
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨Set.range rep, Set.finite_range rep, fun φ hφ ↦ ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hcover φ hφ
  have hi : P i := ⟨φ, hφ, ⟨e⟩⟩
  let φ₀ : MulAut G := hi.choose
  obtain ⟨_, ⟨e₀⟩⟩ := hi.choose_spec
  let f : _root_.Representation.Equiv (ρ.comp φ.toMonoidHom) (ρ.comp φ₀.toMonoidHom) :=
    e.trans e₀.symm
  let u : (Module.End R V)ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv f.symm.toLinearEquiv
  refine ⟨rep ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, u, ?_⟩
  ext g v
  have hfv : f (ρ (φ g) v) = ρ (φ₀ g) (f v) := f.toIntertwiningMap.isIntertwining _ _ g v
  exact (f.symm_apply_apply (ρ (φ g) v)).symm.trans (congrArg f.symm hfv)

/-- A representation `ρ` has finite conjugacy orbit under `H` if and only if its `H`-pullbacks
fall into finitely many equivalence classes of representations on the same space. -/
theorem hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv {R G V : Type*}
    [CommSemiring R] [Group G] [AddCommGroup V] [Module R V] {H : Subgroup (MulAut G)}
    (ρ : Representation R G V) :
    HasFiniteConjugacyOrbitUnder H ρ.asGroupHom ↔
      ∃ S : Set (Representation R G V), S.Finite ∧
        ∀ φ ∈ H, ∃ σ ∈ S, Nonempty (_root_.Representation.Equiv (ρ.comp φ.toMonoidHom) σ) := by
  constructor
  · intro h
    obtain ⟨S, hS, hcover⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp h
    let ofHom (s : G →* (Module.End R V)ˣ) : Representation R G V :=
      (Units.coeHom (Module.End R V)).comp s
    refine ⟨ofHom '' S, hS.image ofHom, fun φ hφ ↦ ?_⟩
    obtain ⟨s, hs, u, hu⟩ := hcover φ hφ
    refine ⟨ofHom s, ⟨s, hs, rfl⟩, ⟨Representation.Equiv.mk
      (LinearMap.GeneralLinearGroup.toLinearEquiv u).symm fun g ↦ ?_⟩⟩
    ext v
    have hgu : ρ.asGroupHom (φ g) = u * s g * u⁻¹ := DFunLike.congr_fun hu g
    have hgu' := congrArg
      (fun (x : (Module.End R V)ˣ) ↦ ((u⁻¹ * x : (Module.End R V)ˣ) : V →ₗ[R] V) v) hgu
    simp only [← mul_assoc, inv_mul_cancel, one_mul, Units.val_mul, mul_apply_eq_comp] at hgu'
    exact hgu'
  · rintro ⟨S, hS, hcover⟩
    have : Finite S := hS.to_subtype
    exact hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv ρ (fun σ : S ↦ σ.val)
      fun φ hφ ↦ let ⟨σ, hσ, he⟩ := hcover φ hφ; ⟨⟨σ, hσ⟩, he⟩

end Bridge

end TauCeti

section SocleAndFiltration

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- **The socle of a representation**: the sum of its irreducible subrepresentations, realized via
the socle of the attached `k[G]`-module. -/
noncomputable def socle : Subrepresentation ρ :=
  Subrepresentation.ofSubmodule' (TauCeti.socle k[G] ρ.asModule)

variable {ρ}

/-- The `k[G]`-submodule underlying `ρ.socle` is `TauCeti.socle k[G] ρ.asModule`. -/
@[simp]
theorem asSubmodule_socle :
    ρ.socle.asSubmodule = TauCeti.socle k[G] ρ.asModule :=
  Subrepresentation.subrepresentationSubmoduleOrderIso.right_inv _

/-- A vector lies in `ρ.socle` if and only if it lies in `TauCeti.socle k[G] ρ.asModule`. -/
theorem mem_socle_iff {v : V} :
    v ∈ ρ.socle ↔ ρ.asModuleEquiv.symm v ∈ TauCeti.socle k[G] ρ.asModule :=
  Subrepresentation.mem_ofSubmodule'_iff

/-- Every irreducible subrepresentation is contained in the socle. -/
theorem le_socle {S : Subrepresentation ρ} (hS : S.toRepresentation.IsIrreducible) :
    S ≤ ρ.socle := by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).le_iff_le]
  change S.asSubmodule ≤ ρ.socle.asSubmodule
  rw [asSubmodule_socle]
  exact TauCeti.le_socle <| S.asModuleEquivAsSubmodule.isSimpleModule_iff.mp
    ((irreducible_iff_isSimpleModule_asModule S.toRepresentation).mp hS)

/-- A subrepresentation is contained in the socle if and only if it is semisimple. -/
theorem le_socle_iff_isSemisimpleRepresentation {S : Subrepresentation ρ} :
    S ≤ ρ.socle ↔ S.toRepresentation.IsSemisimpleRepresentation := by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).le_iff_le]
  change S.asSubmodule ≤ ρ.socle.asSubmodule ↔ _
  rw [asSubmodule_socle, TauCeti.le_socle_iff_isSemisimpleModule,
    isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    isSemisimpleModule_iff, isSemisimpleModule_iff]
  exact (OrderIso.complementedLattice_iff
    (Submodule.orderIsoMapComap S.asModuleEquivAsSubmodule)).symm

/-- **The socle of a representation is semisimple.** -/
instance isSemisimpleRepresentation_socle :
    ρ.socle.toRepresentation.IsSemisimpleRepresentation :=
  le_socle_iff_isSemisimpleRepresentation.mp le_rfl

/-- The socle is `⊤` if and only if `ρ` is semisimple. -/
theorem socle_eq_top_iff : ρ.socle = ⊤ ↔ ρ.IsSemisimpleRepresentation := by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).injective.eq_iff]
  change ρ.socle.asSubmodule =
    Subrepresentation.subrepresentationSubmoduleOrderIso (⊤ : Subrepresentation ρ) ↔ _
  rw [asSubmodule_socle, map_top, TauCeti.socle_eq_top_iff,
    isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]

/-- The socle of a semisimple representation is `⊤`. -/
@[simp]
theorem socle_eq_top [ρ.IsSemisimpleRepresentation] : ρ.socle = ⊤ :=
  socle_eq_top_iff.mpr inferInstance

/-- Equivalences of representations preserve membership in the socle. -/
theorem Equiv.mem_socle_iff {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    (e : ρ.Equiv σ) (v : V) : v ∈ ρ.socle ↔ e v ∈ σ.socle := by
  let f := TauCeti.Representation.asModuleLinearEquivOfEquiv e
  rw [Representation.mem_socle_iff (ρ := ρ), Representation.mem_socle_iff (ρ := σ)]
  have hf := SetLike.ext_iff.mp (LinearEquiv.comap_socle f) (ρ.asModuleEquiv.symm v)
  rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hf
  have hfe : f (ρ.asModuleEquiv.symm v) = σ.asModuleEquiv.symm (e v) :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv_apply e (ρ.asModuleEquiv.symm v)).trans
      (congrArg (fun x ↦ σ.asModuleEquiv.symm (e x)) (ρ.asModuleEquiv.apply_symm_apply v))
  rw [hfe] at hf
  exact hf.symm

/-- Equivalences of representations map the underlying subspace of the socle onto the socle of the
target. -/
@[simp]
theorem Equiv.map_socle {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    (e : ρ.Equiv σ) :
    ρ.socle.toSubmodule.map (e : V →ₗ[k] W) = σ.socle.toSubmodule := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (e.mem_socle_iff v).mp hv
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    exact (e.mem_socle_iff (e.symm w)).mpr (by simpa using hw)

private theorem mapDomainRingHom_surjective {G' G : Type*} [Monoid G'] [Monoid G] (f : G' →* G)
    (hf : Function.Surjective f) : Function.Surjective (MonoidAlgebra.mapDomainRingHom k f) := by
  intro b
  let g := Function.surjInv hf
  refine ⟨MonoidAlgebra.mapDomain g b, ?_⟩
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_mapDomain]
  have hfg : f ∘ g = id := funext (Function.surjInv_eq hf)
  rw [hfg, MonoidAlgebra.mapDomain_id]

private noncomputable def compAsModuleSemilinear {G' : Type*} [Monoid G']
    (f : G' →* G) (ρ : Representation k G V) :
    Representation.asModule (ρ.comp f : Representation k G' V) →ₛₗ[
      MonoidAlgebra.mapDomainRingHom k f] ρ.asModule where
  toFun x := ρ.asModuleEquiv.symm
    (Representation.asModuleEquiv (ρ.comp f : Representation k G' V) x)
  map_add' _ _ := by simp only [LinearEquiv.map_add]
  map_smul' a x := by
    apply ρ.asModuleEquiv.injective
    simp only [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, asAlgebraHom_def,
      MonoidAlgebra.mapDomainRingHom_apply]
    exact (congrArg (fun T : Module.End k V ↦
      T (Representation.asModuleEquiv (ρ.comp f : Representation k G' V) x))
      (MonoidAlgebra.lift_mapDomain ρ f a)).symm

private theorem compAsModuleSemilinear_bijective {G' : Type*} [Monoid G']
    (f : G' →* G) (ρ : Representation k G V) :
    Function.Bijective (compAsModuleSemilinear (k := k) f ρ) :=
  ⟨fun _a _b h ↦ (Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).injective
      (ρ.asModuleEquiv.symm.injective h),
    fun y ↦ ⟨(Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).symm
      (ρ.asModuleEquiv y),
      (congrArg ρ.asModuleEquiv.symm
        ((Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).apply_symm_apply
          (ρ.asModuleEquiv y))).trans (ρ.asModuleEquiv.symm_apply_apply y)⟩⟩

/-- Restricting along a surjective monoid homomorphism preserves the socle. -/
@[simp]
theorem _root_.MonoidHom.socle_comp_of_surjective {G' : Type*} [Monoid G'] (f : G' →* G)
    (hf : Function.Surjective f) (ρ : Representation k G V) :
    (Representation.socle (ρ.comp f : Representation k G' V)).toSubmodule =
      ρ.socle.toSubmodule := by
  have : RingHomSurjective (MonoidAlgebra.mapDomainRingHom k f) :=
    ⟨mapDomainRingHom_surjective f hf⟩
  let F := compAsModuleSemilinear (k := k) f ρ
  have hcomap := LinearMap.comap_socle_of_bijective F (compAsModuleSemilinear_bijective f ρ)
  ext v
  change v ∈ Representation.socle (ρ.comp f : Representation k G' V) ↔ v ∈ ρ.socle
  rw [Representation.mem_socle_iff (ρ := (ρ.comp f : Representation k G' V)),
    Representation.mem_socle_iff (ρ := ρ), ← hcomap, Submodule.mem_comap]
  have hFv : F ((Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).symm v) =
      ρ.asModuleEquiv.symm v :=
    congrArg ρ.asModuleEquiv.symm
      ((Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).apply_symm_apply v)
  rw [hFv]

/-! ### The ascending socle filtration -/

variable (ρ) in
/-- **The ascending socle filtration** of a representation: `ρ.socleFiltration 0 = ⊥` and
`ρ.socleFiltration (n + 1)` is the pullback of the socle of the quotient by `ρ.socleFiltration n`,
realized via `TauCeti.socleFiltration k[G] ρ.asModule`. -/
noncomputable def socleFiltration (n : ℕ) : Subrepresentation ρ :=
  Subrepresentation.ofSubmodule' (TauCeti.socleFiltration k[G] ρ.asModule n)

/-- The `k[G]`-submodule underlying `ρ.socleFiltration n` is
`TauCeti.socleFiltration k[G] ρ.asModule n`. -/
@[simp]
theorem asSubmodule_socleFiltration (n : ℕ) :
    (ρ.socleFiltration n).asSubmodule = TauCeti.socleFiltration k[G] ρ.asModule n :=
  Subrepresentation.subrepresentationSubmoduleOrderIso.right_inv _

/-- A vector lies in `ρ.socleFiltration n` if and only if it lies in
`TauCeti.socleFiltration k[G] ρ.asModule n`. -/
theorem mem_socleFiltration_iff (n : ℕ) {v : V} :
    v ∈ ρ.socleFiltration n ↔
      ρ.asModuleEquiv.symm v ∈ TauCeti.socleFiltration k[G] ρ.asModule n :=
  Subrepresentation.mem_ofSubmodule'_iff

@[simp]
theorem socleFiltration_zero : ρ.socleFiltration 0 = ⊥ := by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).injective.eq_iff]
  change (ρ.socleFiltration 0).asSubmodule =
    Subrepresentation.subrepresentationSubmoduleOrderIso (⊥ : Subrepresentation ρ)
  rw [asSubmodule_socleFiltration, TauCeti.socleFiltration_zero, map_bot]

@[simp]
theorem socleFiltration_one : ρ.socleFiltration 1 = ρ.socle := by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).injective.eq_iff]
  change (ρ.socleFiltration 1).asSubmodule = ρ.socle.asSubmodule
  rw [asSubmodule_socleFiltration, TauCeti.socleFiltration_one, asSubmodule_socle]

/-- **The socle filtration of a representation is monotone.** -/
theorem monotone_socleFiltration : Monotone ρ.socleFiltration := fun _ _ h ↦ by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).le_iff_le]
  change (ρ.socleFiltration _).asSubmodule ≤ (ρ.socleFiltration _).asSubmodule
  rw [asSubmodule_socleFiltration, asSubmodule_socleFiltration]
  exact TauCeti.monotone_socleFiltration k[G] ρ.asModule h

/-- For a semisimple representation, every positive step of the socle filtration is `⊤`. -/
theorem socleFiltration_eq_top_of_isSemisimpleRepresentation [ρ.IsSemisimpleRepresentation]
    {n : ℕ} (hn : 1 ≤ n) : ρ.socleFiltration n = ⊤ :=
  top_unique <| (socleFiltration_one (ρ := ρ) ▸ socle_eq_top (ρ := ρ)).ge.trans
    (monotone_socleFiltration hn)

/-- The first step of the socle filtration is `⊤` if and only if `ρ` is semisimple. -/
theorem socleFiltration_one_eq_top_iff :
    ρ.socleFiltration 1 = ⊤ ↔ ρ.IsSemisimpleRepresentation := by
  rw [socleFiltration_one, socle_eq_top_iff]

/-- A finite-dimensional representation reaches `⊤` in at most `Module.finrank k V` steps of the
socle filtration. -/
theorem socleFiltration_finrank_eq_top [FiniteDimensional k V] :
    ρ.socleFiltration (Module.finrank k V) = ⊤ := by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).injective.eq_iff]
  change (ρ.socleFiltration (Module.finrank k V)).asSubmodule =
    Subrepresentation.subrepresentationSubmoduleOrderIso (⊤ : Subrepresentation ρ)
  rw [asSubmodule_socleFiltration, map_top, ← ρ.asModuleEquiv.finrank_eq]
  exact TauCeti.socleFiltration_finrank_eq_top k

/-- Equivalences of representations preserve membership in every step of the socle filtration. -/
theorem Equiv.mem_socleFiltration_iff {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) (n : ℕ) (v : V) :
    v ∈ ρ.socleFiltration n ↔ e v ∈ σ.socleFiltration n := by
  let f := TauCeti.Representation.asModuleLinearEquivOfEquiv e
  rw [Representation.mem_socleFiltration_iff (ρ := ρ),
    Representation.mem_socleFiltration_iff (ρ := σ)]
  have hf := SetLike.ext_iff.mp (LinearEquiv.comap_socleFiltration f n) (ρ.asModuleEquiv.symm v)
  rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hf
  have hfe : f (ρ.asModuleEquiv.symm v) = σ.asModuleEquiv.symm (e v) :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv_apply e (ρ.asModuleEquiv.symm v)).trans
      (congrArg (fun x ↦ σ.asModuleEquiv.symm (e x)) (ρ.asModuleEquiv.apply_symm_apply v))
  rw [hfe] at hf
  exact hf.symm

/-- Equivalences of representations carry every step of the socle filtration onto the
corresponding step of the target. -/
@[simp]
theorem Equiv.map_socleFiltration {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) (n : ℕ) :
    (ρ.socleFiltration n).toSubmodule.map (e : V →ₗ[k] W) =
      (σ.socleFiltration n).toSubmodule := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (e.mem_socleFiltration_iff n v).mp hv
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    exact (e.mem_socleFiltration_iff n (e.symm w)).mpr (by simpa using hw)

/-- Restricting along a surjective monoid homomorphism preserves every step of the socle
filtration. -/
@[simp]
theorem _root_.MonoidHom.socleFiltration_comp_of_surjective {G' : Type*} [Monoid G']
    (f : G' →* G) (hf : Function.Surjective f) (ρ : Representation k G V) (n : ℕ) :
    (Representation.socleFiltration (ρ.comp f : Representation k G' V) n).toSubmodule =
      (ρ.socleFiltration n).toSubmodule := by
  have : RingHomSurjective (MonoidAlgebra.mapDomainRingHom k f) :=
    ⟨mapDomainRingHom_surjective f hf⟩
  let F := compAsModuleSemilinear (k := k) f ρ
  have hcomap := LinearMap.comap_socleFiltration_of_bijective F
    (compAsModuleSemilinear_bijective f ρ) n
  ext v
  change v ∈ Representation.socleFiltration (ρ.comp f : Representation k G' V) n ↔
    v ∈ ρ.socleFiltration n
  rw [Representation.mem_socleFiltration_iff (ρ := (ρ.comp f : Representation k G' V)),
    Representation.mem_socleFiltration_iff (ρ := ρ), ← hcomap, Submodule.mem_comap]
  have hFv : F ((Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).symm v) =
      ρ.asModuleEquiv.symm v :=
    congrArg ρ.asModuleEquiv.symm
      ((Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).apply_symm_apply v)
  rw [hFv]

private noncomputable def quotientAsModuleEquiv (S : Subrepresentation ρ) :
    (ρ.asModule ⧸ S.asSubmodule) ≃ₗ[k[G]] S.quotient.asModule :=
  let mk : IntertwiningMap ρ S.quotient := ⟨S.toSubmodule.mkQ, fun _ ↦ by ext; rfl⟩
  let f : ρ.asModule →ₗ[k[G]] S.quotient.asModule :=
    IntertwiningMap.equivLinearMapAsModule ρ S.quotient mk
  have hker : S.asSubmodule = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker]
    have hfx : f x = S.quotient.asModuleEquiv.symm (S.toSubmodule.mkQ (ρ.asModuleEquiv x)) :=
      rfl
    rw [hfx, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (S.mem_asSubmodule_iff (v := ρ.asModuleEquiv x)).symm
  (Submodule.quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivOfSurjective fun y ↦ by
      obtain ⟨v, hv⟩ := S.toSubmodule.mkQ_surjective (S.quotient.asModuleEquiv y)
      refine ⟨ρ.asModuleEquiv.symm v, S.quotient.asModuleEquiv.injective ?_⟩
      change S.toSubmodule.mkQ v = S.quotient.asModuleEquiv y
      exact hv)

/-- Step `n + 1` of the socle filtration is the preimage of the socle of the quotient by step
`n`. -/
theorem socleFiltration_succ_toSubmodule (n : ℕ) :
    (ρ.socleFiltration (n + 1)).toSubmodule =
      (ρ.socleFiltration n).quotient.socle.toSubmodule.comap
        (ρ.socleFiltration n).toSubmodule.mkQ := by
  let S := ρ.socleFiltration n
  let e := quotientAsModuleEquiv S
  have he_comap := LinearEquiv.comap_socle e
  ext v
  change v ∈ ρ.socleFiltration (n + 1) ↔
    S.toSubmodule.mkQ v ∈ S.quotient.socle
  rw [Representation.mem_socleFiltration_iff (ρ := ρ),
    Representation.mem_socle_iff (ρ := S.quotient),
    TauCeti.socleFiltration_succ, Submodule.mem_comap, ← asSubmodule_socleFiltration n]
  have hmk : S.quotient.asModuleEquiv.symm (S.toSubmodule.mkQ v) =
      e (S.asSubmodule.mkQ (ρ.asModuleEquiv.symm v)) :=
    rfl
  rw [hmk]
  exact (SetLike.ext_iff.mp he_comap (S.asSubmodule.mkQ (ρ.asModuleEquiv.symm v))).symm

/-- The image of step `n + 1` of the socle filtration in the quotient by step `n` is the socle of
that quotient, hence semisimple. -/
@[simp]
theorem map_socleFiltration_mkQ (n : ℕ) :
    (ρ.socleFiltration (n + 1)).toSubmodule.map (ρ.socleFiltration n).toSubmodule.mkQ =
      (ρ.socleFiltration n).quotient.socle.toSubmodule := by
  rw [socleFiltration_succ_toSubmodule,
    Submodule.map_comap_eq_of_surjective (ρ.socleFiltration n).toSubmodule.mkQ_surjective]

/-- **Every consecutive graded piece of the socle filtration is semisimple.** -/
theorem isSemisimpleRepresentation_socleFiltration_graded (n : ℕ) :
    (ρ.socleFiltration n).quotient.socle.toRepresentation.IsSemisimpleRepresentation :=
  inferInstance

end Representation

end SocleAndFiltration

namespace TauCeti

section CharacteristicSubquotient

namespace HasFiniteConjugacyOrbitUnder

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup (MulAut G)} {ρ : Representation k G V}

private noncomputable def subrepresentationEquivOfSubmoduleEq {σ : Representation k G V}
    (S₁ S₂ : Subrepresentation σ) (h : S₁.toSubmodule = S₂.toSubmodule) :
    S₁.toRepresentation.Equiv S₂.toRepresentation :=
  Representation.Equiv.mk (LinearEquiv.ofEq S₁.toSubmodule S₂.toSubmodule h) fun _ ↦ by
    ext x
    rfl

private noncomputable def quotientEquivOfSubmoduleEq {σ : Representation k G V}
    (S₁ S₂ : Subrepresentation σ) (h : S₁.toSubmodule = S₂.toSubmodule) :
    S₁.quotient.Equiv S₂.quotient :=
  Representation.Equiv.mk (Submodule.quotEquivOfEq S₁.toSubmodule S₂.toSubmodule h) fun _ ↦
    LinearMap.ext fun x ↦ by
      obtain ⟨v, rfl⟩ := S₁.toSubmodule.mkQ_surjective x
      rfl

/-- **Functorial characteristic subrepresentations preserve finite conjugacy orbits.** If `F`
associates a subrepresentation to every representation on `V` equivariantly under equivalences, and
is invariant under pullbacks along `H`, then `F ρ` has finite conjugacy orbit whenever `ρ` does. -/
theorem of_functorial_subrepresentation
    (F : ∀ σ : Representation k G V, Subrepresentation σ)
    (h_equiv : ∀ {σ₁ σ₂ : Representation k G V} (e : σ₁.Equiv σ₂) (v : V),
      v ∈ F σ₁ ↔ e v ∈ F σ₂)
    (h_aut : ∀ φ ∈ H, (F (ρ.comp φ.toMonoidHom)).toSubmodule = (F ρ).toSubmodule)
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H (F ρ).toRepresentation.asGroupHom := by
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv (F ρ).toRepresentation
    (fun σ : S ↦ (F σ.val).toRepresentation) fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hcover φ hφ
  let e_sub : _root_.Representation.Equiv ((F ρ).toRepresentation.comp φ.toMonoidHom)
      (F (ρ.comp φ.toMonoidHom)).toRepresentation :=
    subrepresentationEquivOfSubmoduleEq ((F ρ).res φ.toMonoidHom)
      (F (ρ.comp φ.toMonoidHom)) (h_aut φ hφ).symm
  let e_fun : (F (ρ.comp φ.toMonoidHom)).toRepresentation.Equiv (F σ).toRepresentation :=
    Representation.Equiv.mk
      (e.toLinearEquiv.ofSubmodules (F (ρ.comp φ.toMonoidHom)).toSubmodule
        (F σ).toSubmodule (by
          ext w
          rw [Submodule.mem_map]
          exact ⟨fun ⟨v, hv, hvw⟩ ↦ (hvw : e v = w) ▸ (h_equiv e v).mp hv, fun hw ↦
            ⟨e.symm w, (h_equiv e (e.symm w)).mpr (by rw [e.apply_symm_apply]; exact hw),
              e.apply_symm_apply w⟩⟩))
      fun g ↦ LinearMap.ext fun ⟨v, _hv⟩ ↦ by
        apply Subtype.ext
        exact e.toIntertwiningMap.isIntertwining _ _ g v
  exact ⟨⟨σ, hσ⟩, ⟨e_sub.trans e_fun⟩⟩

/-- **Functorial characteristic quotients preserve finite conjugacy orbits.** Under the same
hypotheses as `of_functorial_subrepresentation`, `(F ρ).quotient` has finite conjugacy orbit
whenever `ρ` does. -/
theorem of_functorial_quotient
    (F : ∀ σ : Representation k G V, Subrepresentation σ)
    (h_equiv : ∀ {σ₁ σ₂ : Representation k G V} (e : σ₁.Equiv σ₂) (v : V),
      v ∈ F σ₁ ↔ e v ∈ F σ₂)
    (h_aut : ∀ φ ∈ H, (F (ρ.comp φ.toMonoidHom)).toSubmodule = (F ρ).toSubmodule)
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H (F ρ).quotient.asGroupHom := by
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv (F ρ).quotient
    (fun σ : S ↦ (F σ.val).quotient) fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hcover φ hφ
  let e_quot : _root_.Representation.Equiv ((F ρ).quotient.comp φ.toMonoidHom)
      (F (ρ.comp φ.toMonoidHom)).quotient :=
    quotientEquivOfSubmoduleEq ((F ρ).res φ.toMonoidHom)
      (F (ρ.comp φ.toMonoidHom)) (h_aut φ hφ).symm
  let q_fun : (F (ρ.comp φ.toMonoidHom)).quotient.Equiv (F σ).quotient :=
    Representation.Equiv.mk
      (LinearEquiv.ofBijective
        ((F (ρ.comp φ.toMonoidHom)).toSubmodule.mapQ (F σ).toSubmodule
          e.toLinearMap fun v hv ↦ (h_equiv e v).mp hv)
        ⟨fun x y h ↦ by
          obtain ⟨x₀, rfl⟩ := (F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ_surjective x
          obtain ⟨y₀, rfl⟩ := (F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ_surjective y
          have h' : (F σ).toSubmodule.mkQ (e x₀) = (F σ).toSubmodule.mkQ (e y₀) := h
          simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at h' ⊢
          rw [← map_sub] at h'
          exact (h_equiv e (x₀ - y₀)).mpr h',
        fun y ↦ by
          obtain ⟨y₀, rfl⟩ := (F σ).toSubmodule.mkQ_surjective y
          refine ⟨(F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ (e.symm y₀), ?_⟩
          change (F σ).toSubmodule.mkQ (e (e.symm y₀)) = (F σ).toSubmodule.mkQ y₀
          rw [e.apply_symm_apply]⟩)
      fun g ↦ LinearMap.ext fun x ↦ by
        obtain ⟨v, rfl⟩ := (F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ_surjective x
        exact congrArg (F σ).toSubmodule.mkQ (e.toIntertwiningMap.isIntertwining _ _ g v)
  exact ⟨⟨σ, hσ⟩, ⟨e_quot.trans q_fun⟩⟩

/-- **The socle of a representation with finite conjugacy orbit has finite conjugacy orbit.** -/
theorem socle (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H ρ.socle.toRepresentation.asGroupHom :=
  of_functorial_subrepresentation (fun σ ↦ σ.socle)
    (fun e v ↦ e.mem_socle_iff v) (fun φ _ ↦ φ.toMonoidHom.socle_comp_of_surjective φ.surjective ρ)
    hρ

/-- **The quotient by the socle of a representation with finite conjugacy orbit has finite
conjugacy orbit.** -/
theorem socle_quotient (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H ρ.socle.quotient.asGroupHom :=
  of_functorial_quotient (fun σ ↦ σ.socle)
    (fun e v ↦ e.mem_socle_iff v) (fun φ _ ↦ φ.toMonoidHom.socle_comp_of_surjective φ.surjective ρ)
    hρ

/-- **Every step of the socle filtration has finite conjugacy orbit.** -/
theorem socleFiltration (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H (ρ.socleFiltration n).toRepresentation.asGroupHom :=
  of_functorial_subrepresentation (fun σ ↦ σ.socleFiltration n)
    (fun e v ↦ e.mem_socleFiltration_iff n v)
    (fun φ _ ↦ φ.toMonoidHom.socleFiltration_comp_of_surjective φ.surjective ρ n) hρ

/-- **Every quotient by a step of the socle filtration has finite conjugacy orbit.** -/
theorem socleFiltration_quotient (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H (ρ.socleFiltration n).quotient.asGroupHom :=
  of_functorial_quotient (fun σ ↦ σ.socleFiltration n)
    (fun e v ↦ e.mem_socleFiltration_iff n v)
    (fun φ _ ↦ φ.toMonoidHom.socleFiltration_comp_of_surjective φ.surjective ρ n) hρ

/-- **Every consecutive semisimple graded piece of the socle filtration has finite conjugacy
orbit.** -/
theorem socleFiltration_graded (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H
      ((ρ.socleFiltration n).quotient.socle).toRepresentation.asGroupHom :=
  (hρ.socleFiltration_quotient n).socle

end HasFiniteConjugacyOrbitUnder

end CharacteristicSubquotient

end TauCeti

section Semisimplification

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

private noncomputable def asModuleCompSemilinear (ρ : Representation k G V) (φ : MulAut G) :
    Representation.asModule (ρ.comp φ.toMonoidHom : Representation k G V) →ₛₗ[
      (MonoidAlgebra.mapDomainRingEquiv k φ : k[G] →+* k[G])] ρ.asModule where
  toFun x := ρ.asModuleEquiv.symm
    (Representation.asModuleEquiv (ρ.comp φ.toMonoidHom : Representation k G V) x)
  map_add' _ _ := by simp only [LinearEquiv.map_add]
  map_smul' a x := by
    apply ρ.asModuleEquiv.injective
    simp only [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, asAlgebraHom_def,
      RingHom.coe_coe, MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain]
    exact (congrArg (fun T : Module.End k V ↦
      T (Representation.asModuleEquiv (ρ.comp φ.toMonoidHom : Representation k G V) x))
      (MonoidAlgebra.lift_mapDomain ρ φ.toMonoidHom a)).symm

private noncomputable def mapSeriesFactorSemilinear
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂]
    (σ : k[G] ≃+* k[G]) (f : M₁ →ₛₗ[(σ : k[G] →+* k[G])] M₂) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) :
    have : RingHomSurjective (σ : k[G] →+* k[G]) := ⟨σ.surjective⟩
    let t := TauCeti.mapCompositionSeriesOfInjective f hf s
    let j : Fin t.length := i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf s).symm
    (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) →ₛₗ[(σ : k[G] →+* k[G])]
      (↥(t j.succ) ⧸ Submodule.comap (t j.succ).subtype (t j.castSucc)) :=
  have : RingHomSurjective (σ : k[G] →+* k[G]) := ⟨σ.surjective⟩
  let t := TauCeti.mapCompositionSeriesOfInjective f hf s
  let j : Fin t.length := i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf s).symm
  let f_sub : ↥(s i.succ) →ₛₗ[(σ : k[G] →+* k[G])] ↥(t j.succ) :=
    (f.comp (s i.succ).subtype).codRestrict (t j.succ) fun x ↦ by
      have ht : t j.succ = (s i.succ).map f :=
        TauCeti.mapCompositionSeriesOfInjective_apply f hf s j.succ
      rw [ht]
      exact Submodule.mem_map_of_mem x.property
  (Submodule.comap (s i.succ).subtype (s i.castSucc)).mapQ
    (Submodule.comap (t j.succ).subtype (t j.castSucc)) f_sub fun x hx ↦ by
      rw [Submodule.mem_comap] at hx ⊢
      change f x.val ∈ t j.castSucc
      have ht : t j.castSucc = (s i.castSucc).map f :=
        TauCeti.mapCompositionSeriesOfInjective_apply f hf s j.castSucc
      rw [ht]
      exact Submodule.mem_map_of_mem hx

private theorem mapSeriesFactorSemilinear_bijective
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂]
    (σ : k[G] ≃+* k[G]) (f : M₁ →ₛₗ[(σ : k[G] →+* k[G])] M₂) (hf : Function.Bijective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) :
    Function.Bijective (mapSeriesFactorSemilinear σ f hf.1 s i) := by
  have : RingHomSurjective (σ : k[G] →+* k[G]) := ⟨σ.surjective⟩
  let t := TauCeti.mapCompositionSeriesOfInjective f hf.1 s
  let j : Fin t.length := i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf.1 s).symm
  let f_sub : ↥(s i.succ) →ₛₗ[(σ : k[G] →+* k[G])] ↥(t j.succ) :=
    (f.comp (s i.succ).subtype).codRestrict (t j.succ) fun x ↦ by
      have ht : t j.succ = (s i.succ).map f :=
        TauCeti.mapCompositionSeriesOfInjective_apply f hf.1 s j.succ
      rw [ht]
      exact Submodule.mem_map_of_mem x.property
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x₀, rfl⟩ := (Submodule.comap (s i.succ).subtype (s i.castSucc)).mkQ_surjective x
    obtain ⟨y₀, rfl⟩ := (Submodule.comap (s i.succ).subtype (s i.castSucc)).mkQ_surjective y
    have h' : (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ (f_sub x₀) =
        (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ (f_sub y₀) := h
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at h' ⊢
    rw [← map_sub, Submodule.mem_comap] at h'
    change f (x₀.val - y₀.val) ∈ t j.castSucc at h'
    have ht : t j.castSucc = (s i.castSucc).map f :=
      TauCeti.mapCompositionSeriesOfInjective_apply f hf.1 s j.castSucc
    have h'' : f (x₀.val - y₀.val) ∈ (s i.castSucc).map f := ht ▸ h'
    obtain ⟨d, hd, hfd⟩ := Submodule.mem_map.mp h''
    refine Submodule.mem_comap.mpr ?_
    change (x₀ - y₀).val ∈ s i.castSucc
    rw [Submodule.coe_sub, ← hf.1 hfd]
    exact hd
  · obtain ⟨y₀, rfl⟩ := (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ_surjective y
    have ht : t j.succ = (s i.succ).map f :=
      TauCeti.mapCompositionSeriesOfInjective_apply f hf.1 s j.succ
    have hy₀ : y₀.val ∈ (s i.succ).map f := ht ▸ y₀.property
    obtain ⟨x₀, hx₀, hfx₀⟩ := Submodule.mem_map.mp hy₀
    exact ⟨(Submodule.comap (s i.succ).subtype (s i.castSucc)).mkQ ⟨x₀, hx₀⟩,
      congrArg (Submodule.comap (t j.succ).subtype (t j.castSucc)).mkQ (Subtype.ext hfx₀)⟩

private noncomputable def mapSeriesFactorLinearEquiv
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k[G] M₁] [Module k M₁] [IsScalarTower k k[G] M₁]
    [AddCommGroup M₂] [Module k[G] M₂] [Module k M₂] [IsScalarTower k k[G] M₂]
    (σ : k[G] ≃+* k[G]) (hσk : ∀ c : k, σ (algebraMap k k[G] c) = algebraMap k k[G] c)
    (f : M₁ →ₛₗ[(σ : k[G] →+* k[G])] M₂) (hf : Function.Bijective f)
    (s : CompositionSeries (Submodule k[G] M₁)) (i : Fin s.length) :
    have : RingHomSurjective (σ : k[G] →+* k[G]) := ⟨σ.surjective⟩
    let t := TauCeti.mapCompositionSeriesOfInjective f hf.1 s
    let j : Fin t.length := i.cast (TauCeti.mapCompositionSeriesOfInjective_length f hf.1 s).symm
    (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) ≃ₗ[k]
      (↥(t j.succ) ⧸ Submodule.comap (t j.succ).subtype (t j.castSucc)) :=
  let q := mapSeriesFactorSemilinear σ f hf.1 s i
  LinearEquiv.ofBijective
    { toFun := q
      map_add' := q.map_add
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul k[G] c x, q.map_smulₛₗ, RingHom.coe_coe, hσk c,
          algebraMap_smul k[G] c (q x)] }
    (mapSeriesFactorSemilinear_bijective σ f hf s i)

/-- **Pullback commutes with semisimplification.** For any automorphism `φ : MulAut G` and
finite-dimensional representation `ρ`, `(ρ.semisimplification).comp φ` is equivalent to
`(ρ.comp φ).semisimplification`. -/
theorem equiv_semisimplification_comp (ρ : Representation k G V) (φ : MulAut G) :
    Nonempty (Representation.Equiv (ρ.semisimplification.comp φ.toMonoidHom)
      (Representation.semisimplification (ρ.comp φ.toMonoidHom))) := by
  let σ : k[G] ≃+* k[G] := MonoidAlgebra.mapDomainRingEquiv k φ
  have hσk : ∀ c : k, σ (algebraMap k k[G] c) = algebraMap k k[G] c := fun c ↦ by
    simp only [σ, MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain, MonoidAlgebra.coe_algebraMap,
      Function.comp_apply, MonoidAlgebra.mapDomain_single, map_one]
  let ρφ : Representation k G V := ρ.comp φ.toMonoidHom
  let f := asModuleCompSemilinear ρ φ
  have hf_bij : Function.Bijective f :=
    ⟨fun a b h ↦ ρφ.asModuleEquiv.injective (ρ.asModuleEquiv.symm.injective h),
      fun y ↦ ⟨ρφ.asModuleEquiv.symm (ρ.asModuleEquiv y), rfl⟩⟩
  have : RingHomSurjective (σ : k[G] →+* k[G]) := ⟨σ.surjective⟩
  obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian
    k[G] ρφ.asModule
  let t := TauCeti.mapCompositionSeriesOfInjective f hf_bij.1 s
  have ht_bot : t.head = ⊥ := by
    rw [TauCeti.head_mapCompositionSeriesOfInjective f hf_bij.1 s, hs_bot, Submodule.map_bot]
  have ht_top : t.last = ⊤ := by
    rw [TauCeti.last_mapCompositionSeriesOfInjective f hf_bij.1 s, hs_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf_bij.2]
  obtain ⟨e₁⟩ := TauCeti.nonempty_linearEquiv_seriesSemisimplification s hs_bot hs_top
  obtain ⟨e₂⟩ := TauCeti.nonempty_linearEquiv_seriesSemisimplification t ht_bot ht_top
  let hlen : t.length = s.length := TauCeti.mapCompositionSeriesOfInjective_length f hf_bij.1 s
  let ψ (i : Fin s.length) := mapSeriesFactorLinearEquiv σ hσk f hf_bij s i
  let F (j : Fin t.length) :=
    ↥(t j.succ) ⧸ Submodule.comap (t j.succ).subtype (t j.castSucc)
  let eL := LinearEquiv.piCongrLeft' k F (finCongr hlen)
  let Ψ : TauCeti.seriesSemisimplification s ≃ₗ[k] TauCeti.seriesSemisimplification t :=
    (LinearEquiv.piCongrRight ψ).trans eL.symm
  have hΨ_smul (g : G) (x : TauCeti.seriesSemisimplification s) :
      Ψ (MonoidAlgebra.single g (1 : k) • x) = MonoidAlgebra.single (φ g) (1 : k) • Ψ x := by
    apply eL.injective
    have he1 : eL (Ψ (MonoidAlgebra.single g (1 : k) • x)) =
        LinearEquiv.piCongrRight ψ (MonoidAlgebra.single g (1 : k) • x) :=
      eL.apply_symm_apply _
    have he2 : eL (MonoidAlgebra.single (φ g) (1 : k) • Ψ x) =
        MonoidAlgebra.single (φ g) (1 : k) • LinearEquiv.piCongrRight ψ x := by
      ext i
      change MonoidAlgebra.single (φ g) (1 : k) • (Ψ x (i.cast hlen.symm)) =
        MonoidAlgebra.single (φ g) (1 : k) • ((LinearEquiv.piCongrRight ψ x) i)
      congr 1
    rw [he1, he2]
    ext i
    have hsmul := (mapSeriesFactorSemilinear σ f hf_bij.1 s i).map_smulₛₗ
      (MonoidAlgebra.single g (1 : k)) (x i)
    have hσg : σ (MonoidAlgebra.single g (1 : k)) = MonoidAlgebra.single (φ g) (1 : k) := by
      simp [σ, MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain]
    change (mapSeriesFactorSemilinear σ f hf_bij.1 s i) (MonoidAlgebra.single g (1 : k) • x i) =
      MonoidAlgebra.single (φ g) (1 : k) • (mapSeriesFactorSemilinear σ f hf_bij.1 s i) (x i)
    rw [hsmul, RingHom.coe_coe, hσg]
  let Φ : TauCeti.semisimplification k[G] ρφ.asModule ≃ₗ[k]
      TauCeti.semisimplification k[G] ρ.asModule :=
    (e₁.symm.restrictScalars k).trans (Ψ.trans (e₂.restrictScalars k))
  refine ⟨(Representation.Equiv.mk Φ fun g ↦ ?_).symm⟩
  ext x
  simp only [Φ, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, semisimplification_apply, LinearMap.comp_apply]
  have h1 := e₁.symm.map_smul (MonoidAlgebra.single g (1 : k)) x
  have h2 := e₂.map_smul (MonoidAlgebra.single (φ g) (1 : k)) (Ψ (e₁.symm x))
  rw [h1, hΨ_smul, h2]

end Representation

end Semisimplification

namespace TauCeti

namespace HasFiniteConjugacyOrbitUnder

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup (MulAut G)} {ρ : Representation k G V}

/-- **Semisimplification preserves finite conjugacy orbits.** -/
theorem semisimplification [FiniteDimensional k V]
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H ρ.semisimplification.asGroupHom := by
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv ρ.semisimplification
    (fun σ : S ↦ σ.val.semisimplification) fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hcover φ hφ
  obtain ⟨e₁⟩ := ρ.equiv_semisimplification_comp φ
  obtain ⟨e₂⟩ := Representation.nonempty_equiv_semisimplification_of_equiv e
  exact ⟨⟨σ, hσ⟩, ⟨e₁.trans e₂⟩⟩

private theorem nonempty_equivSeriesSemisimplificationOfEquiv
    [FiniteDimensional k V] {φ : MulAut G} {σ : Representation k G V}
    (e₀ : _root_.Representation.Equiv (ρ.comp φ.toMonoidHom) σ)
    (s : CompositionSeries (Submodule k[G] σ.asModule))
    (hs_bot : s.head = ⊥) (hs_top : s.last = ⊤) :
    Nonempty (_root_.Representation.Equiv (ρ.semisimplification.comp φ.toMonoidHom)
      (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s))) := by
  obtain ⟨e₁⟩ := ρ.equiv_semisimplification_comp φ
  obtain ⟨e₂⟩ := _root_.Representation.nonempty_equiv_semisimplification_of_equiv e₀
  obtain ⟨e₃⟩ := TauCeti.nonempty_linearEquiv_seriesSemisimplification s hs_bot hs_top
  let e₄ : σ.semisimplification.Equiv
      (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)) :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      (σ.semisimplificationAsModuleEquiv ≪≫ₗ e₃.symm ≪≫ₗ
        (TauCeti.Representation.ofModule'AsModuleEquiv _).symm)
  exact ⟨(e₁.trans e₂).trans e₄⟩

private theorem nonempty_equiv_factor_of_intertwiningMap_series
    {M : Type*} [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    (s : CompositionSeries (Submodule k[G] M))
    {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (g : τ.IntertwiningMap (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)))
    (hg : g ≠ 0) :
    ∃ i : Fin s.length, Nonempty (τ.Equiv (_root_.Representation.ofModule'
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)))) := by
  have hg_ne : ∃ u i, (g u) i ≠ 0 := by
    by_contra! hall
    exact hg (_root_.Representation.IntertwiningMap.ext <|
      LinearMap.ext fun u ↦ funext fun i ↦ hall u i)
  obtain ⟨u, i, hui⟩ := hg_ne
  let F : Representation k G
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) :=
    _root_.Representation.ofModule' _
  let proj : (_root_.Representation.ofModule'
      (TauCeti.seriesSemisimplification s)).IntertwiningMap F :=
    ⟨LinearMap.proj i, fun a ↦ LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.proj_apply,
        TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply]
      rfl⟩
  let h := proj.comp g
  have hh_ne : h ≠ 0 := fun h0 ↦ hui (DFunLike.congr_fun h0 u)
  have : F.IsIrreducible :=
    (TauCeti.Representation.isIrreducible_ofModule'_iff _).mpr
      (TauCeti.isSimpleModule_subquotient s i)
  have hh_bij := (_root_.Representation.IsIrreducible.bijective_or_eq_zero h).resolve_right hh_ne
  exact ⟨i, ⟨_root_.Representation.Equiv.mk
    (LinearEquiv.ofBijective h.toLinearMap hh_bij) fun a ↦ h.isIntertwining' a⟩⟩

private theorem nonempty_equiv_factor_of_series_intertwiningMap
    {M : Type*} [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    (s : CompositionSeries (Submodule k[G] M))
    {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (g : (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)).IntertwiningMap τ)
    (hg : g ≠ 0) :
    ∃ i : Fin s.length, Nonempty (τ.Equiv (_root_.Representation.ofModule'
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)))) := by
  classical
  have hg_ne : ∃ x, g x ≠ 0 := by
    by_contra! hall
    exact hg (_root_.Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ hall x)
  obtain ⟨x, hx⟩ := hg_ne
  let F (i : Fin s.length) : Representation k G
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) :=
    _root_.Representation.ofModule' _
  let incl (i : Fin s.length) : (F i).IntertwiningMap
      (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)) :=
    ⟨LinearMap.single k (fun j : Fin s.length ↦
        ↥(s j.succ) ⧸ Submodule.comap (s j.succ).subtype (s j.castSucc)) i,
      fun a ↦ LinearMap.ext fun y ↦ by
        change LinearMap.single k _ i ((F i) a y) =
          _root_.Representation.ofModule' (TauCeti.seriesSemisimplification s) a
            (LinearMap.single k _ i y)
        rw [TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply]
        funext j
        by_cases hj : j = i
        · subst hj
          simp [LinearMap.single_apply]
        · simp [LinearMap.single_apply, hj]⟩
  have hex_i : ∃ i, g (incl i (x i)) ≠ 0 := by
    by_contra! hall
    apply hx
    have hsum : (∑ i, incl i (x i)) = x := by
      ext j
      simp [incl, Finset.sum_apply]
    rw [← hsum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hall i
  obtain ⟨i, hi⟩ := hex_i
  let h := g.comp (incl i)
  have hh_ne : h ≠ 0 := fun h0 ↦ hi (DFunLike.congr_fun h0 (x i))
  have : (F i).IsIrreducible :=
    (TauCeti.Representation.isIrreducible_ofModule'_iff _).mpr
      (TauCeti.isSimpleModule_subquotient s i)
  have hh_bij := (_root_.Representation.IsIrreducible.bijective_or_eq_zero h).resolve_right hh_ne
  exact ⟨i, ⟨(_root_.Representation.Equiv.mk
    (LinearEquiv.ofBijective h.toLinearMap hh_bij) fun a ↦ h.isIntertwining' a).symm⟩⟩

/-- **Every irreducible subrepresentation / constituent mapping into `ρ.semisimplification` has
finite conjugacy orbit.** -/
theorem of_intertwiningMap_semisimplification [FiniteDimensional k V]
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (f : τ.IntertwiningMap ρ.semisimplification) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  classical
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  choose s hs_bot hs_top using fun σ : S ↦
    exists_compositionSeries_of_isNoetherian_isArtinian k[G] σ.val.asModule
  let ι := Σ σ : S, Fin (s σ).length
  let F (p : ι) : Representation k G (↥((s p.1) p.2.succ) ⧸
      Submodule.comap ((s p.1) p.2.succ).subtype ((s p.1) p.2.castSucc)) :=
    _root_.Representation.ofModule' _
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv τ F fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e₀⟩⟩ := hcover φ hφ
  obtain ⟨E⟩ := nonempty_equivSeriesSemisimplificationOfEquiv e₀ (s ⟨σ, hσ⟩)
    (hs_bot ⟨σ, hσ⟩) (hs_top ⟨σ, hσ⟩)
  let fφ : _root_.Representation.IntertwiningMap
      (τ.comp φ.toMonoidHom) (ρ.semisimplification.comp φ.toMonoidHom) :=
    ⟨f.toLinearMap, fun g ↦ f.isIntertwining' (φ g)⟩
  let g := E.toIntertwiningMap.comp fφ
  have hg : g ≠ 0 := fun hg0 ↦ hf (by
    ext u
    have h0 := DFunLike.congr_fun hg0 u
    change E (f u) = 0 at h0
    exact E.injective (h0.trans (map_zero E).symm))
  have : _root_.Representation.IsIrreducible (τ.comp φ.toMonoidHom) :=
    (φ.isIrreducible_comp_equiv_iff τ).mpr inferInstance
  obtain ⟨i, ⟨ei⟩⟩ := nonempty_equiv_factor_of_intertwiningMap_series (s ⟨σ, hσ⟩) g hg
  exact ⟨⟨⟨σ, hσ⟩, i⟩, ⟨ei⟩⟩

/-- **Every irreducible quotient / constituent receiving a nonzero map from `ρ.semisimplification`
has finite conjugacy orbit.** -/
theorem of_semisimplification_intertwiningMap [FiniteDimensional k V]
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (f : ρ.semisimplification.IntertwiningMap τ) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  classical
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  choose s hs_bot hs_top using fun σ : S ↦
    exists_compositionSeries_of_isNoetherian_isArtinian k[G] σ.val.asModule
  let ι := Σ σ : S, Fin (s σ).length
  let F (p : ι) : Representation k G (↥((s p.1) p.2.succ) ⧸
      Submodule.comap ((s p.1) p.2.succ).subtype ((s p.1) p.2.castSucc)) :=
    _root_.Representation.ofModule' _
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv τ F fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e₀⟩⟩ := hcover φ hφ
  obtain ⟨E⟩ := nonempty_equivSeriesSemisimplificationOfEquiv e₀ (s ⟨σ, hσ⟩)
    (hs_bot ⟨σ, hσ⟩) (hs_top ⟨σ, hσ⟩)
  let fφ : _root_.Representation.IntertwiningMap
      (ρ.semisimplification.comp φ.toMonoidHom) (τ.comp φ.toMonoidHom) :=
    ⟨f.toLinearMap, fun g ↦ f.isIntertwining' (φ g)⟩
  let g := fφ.comp E.symm.toIntertwiningMap
  have hg : g ≠ 0 := fun hg0 ↦ hf (by
    ext v
    have h0 := DFunLike.congr_fun hg0 (E v)
    change f (E.symm (E v)) = 0 at h0
    rwa [E.symm_apply_apply] at h0)
  have : _root_.Representation.IsIrreducible (τ.comp φ.toMonoidHom) :=
    (φ.isIrreducible_comp_equiv_iff τ).mpr inferInstance
  obtain ⟨i, ⟨ei⟩⟩ := nonempty_equiv_factor_of_series_intertwiningMap (s ⟨σ, hσ⟩) g hg
  exact ⟨⟨⟨σ, hσ⟩, i⟩, ⟨ei⟩⟩

/-- **Every irreducible subrepresentation of a finite-dimensional semisimple representation with
finite conjugacy orbit has finite conjugacy orbit.** -/
theorem of_intertwiningMap_of_isSemisimpleRepresentation [FiniteDimensional k V]
    [ρ.IsSemisimpleRepresentation] (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom)
    {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k G U} [τ.IsIrreducible]
    (f : τ.IntertwiningMap ρ) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  obtain ⟨e⟩ := ρ.nonempty_equiv_semisimplification_iff.mpr inferInstance
  refine of_intertwiningMap_semisimplification hρ (e.symm.toIntertwiningMap.comp f) fun h0 ↦ hf ?_
  ext u
  exact e.symm.toLinearEquiv.injective (by simpa using DFunLike.congr_fun h0 u)

/-- **Every irreducible quotient of a finite-dimensional semisimple representation with finite
conjugacy orbit has finite conjugacy orbit.** -/
theorem of_isSemisimpleRepresentation_intertwiningMap [FiniteDimensional k V]
    [ρ.IsSemisimpleRepresentation] (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom)
    {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k G U} [τ.IsIrreducible]
    (f : ρ.IntertwiningMap τ) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  obtain ⟨e⟩ := ρ.nonempty_equiv_semisimplification_iff.mpr inferInstance
  refine of_semisimplification_intertwiningMap hρ (f.comp e.toIntertwiningMap) fun h0 ↦ hf ?_
  ext v
  simpa using DFunLike.congr_fun h0 (e.symm v)

end HasFiniteConjugacyOrbitUnder

end TauCeti

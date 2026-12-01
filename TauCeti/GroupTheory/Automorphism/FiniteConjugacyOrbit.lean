/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.Algebra.Group.End
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.Automorphism.Outer
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Finite orbits of conjugacy classes of homomorphisms

The automorphism group of a group acts by pullback on conjugacy classes of homomorphisms from
the group. For a subgroup of automorphisms, an orbit is finite precisely when the stabilizer has
finite index. Finiteness is preserved by conjugation, group isomorphisms, and postcomposition.
Inner automorphisms act trivially, so the action factors through the outer automorphism group.

## Main declarations

* `TauCeti.HasFiniteConjugacyOrbitUnder`: finiteness of the orbit of a class under pullback.
* `TauCeti.hasFiniteConjugacyOrbitUnder_iff_finiteIndex`: the orbit-stabilizer criterion.
* `TauCeti.hasFiniteConjugacyOrbitUnder_iff_outer`: the equivalent condition on the outer orbit.
* `MulEquiv.hasFiniteConjugacyOrbitUnder_comp_iff`: postcomposition by a multiplicative equivalence
  preserves and reflects finite conjugacy orbits.
* `TauCeti.hasFiniteConjugacyOrbitUnder_of_forall_conjugacyClass_eq`: homomorphisms whose conjugacy
  class is fixed by every automorphism in `H` have finite (singleton) orbit.
* `TauCeti.HasFiniteConjugacyOrbitUnder.finite_range_ker_comp`: homomorphisms with finite conjugacy
  orbit have only finitely many distinct pullback kernels.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Definition 1.1.1. The finite orbit condition on representations of a surface
  group is formulated here for arbitrary source and target groups and a subgroup of source
  automorphisms.
-/

public section

namespace TauCeti

open MonoidHom _root_.MulAction

section MonoidSource

variable {G G' K K' : Type*} [Monoid G] [Monoid G'] [Group K] [Group K']

/-- The conjugacy class of `ρ` has finite orbit under the pullback action of `H`. -/
def HasFiniteConjugacyOrbitUnder (H : Subgroup (MulAut G)) (ρ : G →* K) : Prop :=
  (orbit H ρ.conjugacyClass).Finite

variable {H L : Subgroup (MulAut G)} {ρ σ : G →* K}

/-- A finite orbit is equivalent to the existence of a finite family of conjugacy representatives
covering the pullbacks of the original homomorphism. -/
theorem hasFiniteConjugacyOrbitUnder_iff_exists_finite :
    HasFiniteConjugacyOrbitUnder H ρ ↔
      ∃ S : Set (G →* K), S.Finite ∧ ∀ φ ∈ H, ∃ σ ∈ S, ∃ k : K,
        ρ.comp φ.toMonoidHom = (MulAut.conj k).toMonoidHom.comp σ := by
  unfold HasFiniteConjugacyOrbitUnder
  constructor
  · intro h
    refine ⟨Quotient.out '' orbit H ρ.conjugacyClass, h.image _, fun φ hφ ↦ ?_⟩
    have hmem : (ρ.comp φ.toMonoidHom).conjugacyClass ∈ orbit H ρ.conjugacyClass :=
      ⟨(⟨φ, hφ⟩ : H)⁻¹, by
        simp [Subgroup.smul_def, MulAut.inv_symm, MonoidHom.mulAut_smul_def]⟩
    refine ⟨_, ⟨_, hmem, rfl⟩, conjugacyClass_eq_iff.mp ?_⟩
    exact (ConjugacyClass.out_conjugacyClass _).symm
  · rintro ⟨S, hS, hcover⟩
    refine (hS.image conjugacyClass).subset ?_
    rintro _ ⟨φ, rfl⟩
    obtain ⟨σ, hσ, hk⟩ := hcover ((φ⁻¹ : H) : MulAut G) (φ⁻¹ : H).property
    exact ⟨σ, hσ, (conjugacyClass_eq_iff.mpr hk).symm.trans (by
      dsimp only
      rw [Subgroup.smul_def, ConjugacyClass.smul_conjugacyClass, MonoidHom.mulAut_smul_def,
        Subgroup.coe_inv, MulAut.inv_def])⟩

/-- A conjugacy class has finite pullback orbit precisely when its stabilizer has finite index. -/
theorem hasFiniteConjugacyOrbitUnder_iff_finiteIndex :
    HasFiniteConjugacyOrbitUnder H ρ ↔ (stabilizer H ρ.conjugacyClass).FiniteIndex :=
  finite_orbit_iff_finiteIndex_stabilizer _

namespace HasFiniteConjugacyOrbitUnder

/-- Finiteness depends only on the conjugacy class. -/
theorem congr (h : HasFiniteConjugacyOrbitUnder H ρ)
    (hρσ : ρ.conjugacyClass = σ.conjugacyClass) : HasFiniteConjugacyOrbitUnder H σ := by
  simpa only [HasFiniteConjugacyOrbitUnder, ← hρσ] using h

/-- Passing to a smaller subgroup preserves finiteness of the orbit. -/
theorem mono (h : HasFiniteConjugacyOrbitUnder H ρ) (hLH : L ≤ H) :
    HasFiniteConjugacyOrbitUnder L ρ :=
  h.subset (orbit_subgroup_mono hLH _)

/-- Finiteness for a subgroup of finite index implies finiteness for the larger group. -/
theorem of_finiteRelIndex (h : HasFiniteConjugacyOrbitUnder L ρ)
    (hLH : L.IsFiniteRelIndex H) : HasFiniteConjugacyOrbitUnder H ρ :=
  finite_orbit_of_isFiniteRelIndex h hLH

/-- Postcomposition by a group homomorphism preserves finite conjugacy orbits. -/
theorem comp (h : HasFiniteConjugacyOrbitUnder H ρ) (f : K →* K') :
    HasFiniteConjugacyOrbitUnder H (f.comp ρ) := by
  obtain ⟨S, hS, hcover⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp h
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨(f.comp ·) '' S, hS.image _, fun φ hφ ↦ ?_⟩
  obtain ⟨σ, hσ, k, hk⟩ := hcover φ hφ
  refine ⟨f.comp σ, ⟨σ, hσ, rfl⟩, f k, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hk x
  simpa [map_mul, map_inv] using congrArg f hx

/-- Transport the source and its automorphism subgroup along a multiplicative equivalence. -/
theorem transport (h : HasFiniteConjugacyOrbitUnder H ρ) (e : G ≃* G') :
    HasFiniteConjugacyOrbitUnder (H.map (e.mulAutCongr).toMonoidHom)
      (ρ.comp e.symm.toMonoidHom) := by
  obtain ⟨S, hS, hcover⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp h
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨(·.comp e.symm.toMonoidHom) '' S, hS.image _, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨σ, hσ, k, hk⟩ := hcover φ hφ
  refine ⟨σ.comp e.symm.toMonoidHom, ⟨σ, hσ, rfl⟩, k, ?_⟩
  ext x
  simpa using DFunLike.congr_fun hk (e.symm x)

end HasFiniteConjugacyOrbitUnder

/-- Postcomposition by a multiplicative equivalence preserves and reflects finite conjugacy
orbits. -/
theorem _root_.MulEquiv.hasFiniteConjugacyOrbitUnder_comp_iff (e : K ≃* K') (ρ : G →* K) :
    HasFiniteConjugacyOrbitUnder H (e.toMonoidHom.comp ρ) ↔ HasFiniteConjugacyOrbitUnder H ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e.toMonoidHom⟩
  have hcomp : e.symm.toMonoidHom.comp (e.toMonoidHom.comp ρ) = ρ := by
    ext x
    simp
  simpa only [hcomp] using h.comp e.symm.toMonoidHom

/-- Pullback along a source isomorphism preserves and reflects finiteness of conjugacy orbits
after transporting the automorphism subgroup. -/
theorem hasFiniteConjugacyOrbitUnder_transport_iff (e : G ≃* G') :
    HasFiniteConjugacyOrbitUnder (H.map (e.mulAutCongr).toMonoidHom) (ρ.comp e.symm.toMonoidHom) ↔
      HasFiniteConjugacyOrbitUnder H ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transport e⟩
  have he : (e.symm.mulAutCongr).toMonoidHom.comp (e.mulAutCongr).toMonoidHom =
      MonoidHom.id (MulAut G) := by
    ext φ x
    simp
  have hf : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by ext; simp
  simpa only [Subgroup.map_map, he, Subgroup.map_id, MulEquiv.symm_symm, MonoidHom.comp_assoc,
    hf, MonoidHom.comp_id] using h.transport e.symm

/-- Pullback by an automorphism normalizing the subgroup preserves and reflects finiteness. -/
theorem hasFiniteConjugacyOrbitUnder_comp_normalizer_iff {φ : MulAut G}
    (hφ : φ ∈ Subgroup.normalizer (H : Set (MulAut G))) :
    HasFiniteConjugacyOrbitUnder H (ρ.comp φ.toMonoidHom) ↔ HasFiniteConjugacyOrbitUnder H ρ := by
  have hm : (φ.symm.mulAutCongr).toMonoidHom = (MulAut.conj φ⁻¹).toMonoidHom := by
    ext ψ x
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.mulAutCongr_apply_apply,
      MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]
    rfl
  have hn : H.map (MulAut.conj φ⁻¹).toMonoidHom = H :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.inv_mem _ hφ)
  simpa only [hm, hn, MulEquiv.symm_symm] using
    (hasFiniteConjugacyOrbitUnder_transport_iff (H := H) (ρ := ρ) φ.symm)

/-- The trivial homomorphism has finite conjugacy orbit under any subgroup. -/
theorem hasFiniteConjugacyOrbitUnder_one (H : Subgroup (MulAut G)) :
    HasFiniteConjugacyOrbitUnder H (1 : G →* K) := by
  rw [HasFiniteConjugacyOrbitUnder, ConjugacyClass.orbit_conjugacyClass_one]
  exact Set.finite_singleton _

/-- A homomorphism whose conjugacy class is fixed by every automorphism in `H` has finite
(in fact singleton) conjugacy orbit under `H`. -/
theorem hasFiniteConjugacyOrbitUnder_of_forall_conjugacyClass_eq
    (h : ∀ φ ∈ H, (ρ.comp φ.toMonoidHom).conjugacyClass = ρ.conjugacyClass) :
    HasFiniteConjugacyOrbitUnder H ρ :=
  hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨{ρ}, Set.finite_singleton ρ, fun φ hφ ↦
      ⟨ρ, rfl, MonoidHom.conjugacyClass_eq_iff.mp (h φ hφ)⟩⟩

/-- A homomorphism from a finitely generated monoid with finite image has finite conjugacy orbit. -/
theorem hasFiniteConjugacyOrbitUnder_of_finite_range [Monoid.FG G] [Finite (MonoidHom.mrange ρ)] :
    HasFiniteConjugacyOrbitUnder H ρ := by
  have : Finite (G →* (MonoidHom.mrange ρ)) := inferInstance
  let f : (G →* (MonoidHom.mrange ρ)) → (G →* K) := (MonoidHom.mrange ρ).subtype.comp
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨Set.range f, Set.finite_range f, fun φ _ ↦ ?_⟩
  refine ⟨ρ.comp φ.toMonoidHom, ⟨ρ.mrangeRestrict.comp φ.toMonoidHom, ?_⟩, 1, ?_⟩
  · dsimp only [f]
    ext x
    rfl
  · ext x
    simp

end MonoidSource

variable {G K : Type*} [Group G] [Group K] {H : Subgroup (MulAut G)} {ρ : G →* K}

namespace HasFiniteConjugacyOrbitUnder

/-- Adding inner automorphisms preserves finiteness of the conjugacy orbit. -/
theorem sup_inner (h : HasFiniteConjugacyOrbitUnder H ρ) :
    HasFiniteConjugacyOrbitUnder (H ⊔ (MulAut.conj : G →* MulAut G).range) ρ := by
  refine h.subset ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨ψ, hψ, χ, ⟨g, rfl⟩, hm⟩ := Subgroup.mem_sup_of_normal_right.mp φ.property
  refine ⟨⟨ψ, hψ⟩, ?_⟩
  dsimp only
  rw [Subgroup.smul_def, Subgroup.smul_def, ← hm, mul_smul, ConjugacyClass.conj_smul]

/-- If `ρ : G →* K` has finite conjugacy orbit under `H`, then the pullbacks `ρ ∘ φ` (`φ ∈ H`)
have only finitely many distinct kernels. -/
theorem finite_range_ker_comp (h : HasFiniteConjugacyOrbitUnder H ρ) :
    (Set.range fun φ : H ↦ (ρ.comp φ.val.toMonoidHom).ker).Finite := by
  obtain ⟨S, hS, hcover⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp h
  refine (hS.image MonoidHom.ker).subset ?_
  rintro _ ⟨⟨φ, hφ⟩, rfl⟩
  obtain ⟨σ, hσ, k, hk⟩ := hcover φ hφ
  refine ⟨σ, hσ, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hk x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply] at hx ⊢
  rw [hx, mul_inv_eq_one, mul_eq_left, eq_comm]

end HasFiniteConjugacyOrbitUnder

/-- Adding inner automorphisms does not change whether the conjugacy orbit is finite. -/
@[simp]
theorem hasFiniteConjugacyOrbitUnder_sup_inner_iff :
    HasFiniteConjugacyOrbitUnder (H ⊔ (MulAut.conj : G →* MulAut G).range) ρ ↔
      HasFiniteConjugacyOrbitUnder H ρ :=
  ⟨fun h ↦ h.mono le_sup_left, HasFiniteConjugacyOrbitUnder.sup_inner⟩

/-- Finiteness is equivalent to finiteness of the orbit under the image subgroup in the outer
automorphism group. -/
theorem hasFiniteConjugacyOrbitUnder_iff_outer :
    HasFiniteConjugacyOrbitUnder H ρ ↔
      (orbit (H.map (OuterAut.mk (G := G))) ρ.conjugacyClass).Finite := by
  have horbit : orbit (H.map (OuterAut.mk (G := G))) ρ.conjugacyClass =
      orbit H ρ.conjugacyClass := by
    ext c
    constructor
    · rintro ⟨⟨_, φ, hφ, rfl⟩, rfl⟩
      refine ⟨⟨φ, hφ⟩, ?_⟩
      exact (ConjugacyClass.outerAut_coe_smul _ _).symm
    · rintro ⟨φ, rfl⟩
      refine ⟨⟨OuterAut.mk φ, ⟨φ, φ.property, rfl⟩⟩, ?_⟩
      exact ConjugacyClass.outerAut_coe_smul _ _
  rw [horbit, HasFiniteConjugacyOrbitUnder]

end TauCeti

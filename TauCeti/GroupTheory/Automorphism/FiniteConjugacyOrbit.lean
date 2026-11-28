/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.Automorphism.Outer

/-!
# Finite orbits of conjugacy classes of homomorphisms

The automorphism group of a group acts by pullback on conjugacy classes of homomorphisms from
the group. For a subgroup of automorphisms, an orbit is finite precisely when the stabilizer has
finite index. Finiteness is preserved by conjugation, group isomorphisms, and postcomposition.
Inner automorphisms act trivially, so the action factors through the outer automorphism group.

## Main declarations

* `MonoidHom.ConjugacyClass`: the classes of group homomorphisms under simultaneous conjugation.
* `MonoidHom.ConjugacyClass.pullback_id` and `MonoidHom.ConjugacyClass.pullback_comp`:
  identity and composition of pullbacks.
* `TauCeti.HasFiniteConjugacyOrbitUnder`: finiteness of the orbit of a class under pullback.
* `TauCeti.hasFiniteConjugacyOrbitUnder_iff_finiteIndex`: the orbit-stabilizer criterion.
* `TauCeti.hasFiniteConjugacyOrbitUnder_iff_outer`: the equivalent condition on the outer orbit.
-/

public section

namespace MonoidHom

variable {G G' K K' : Type*} [Group G] [Group G'] [Group K] [Group K']

/-- The conjugation action on group homomorphisms acts in the codomain. -/
instance instConjActMulAction : MulAction (ConjAct K) (G →* K) where
  smul k ρ := (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp ρ
  one_smul ρ := by
    ext x
    change (MulAut.conj (ConjAct.ofConjAct (1 : ConjAct K))) (ρ x) = ρ x
    simp
  mul_smul k l ρ := by
    ext x
    change MulAut.conj (ConjAct.ofConjAct (k * l)) (ρ x) =
      MulAut.conj (ConjAct.ofConjAct k) (MulAut.conj (ConjAct.ofConjAct l) (ρ x))
    simp [mul_assoc]

/-- Conjugating a homomorphism is conjugating its values. -/
theorem conjAct_smul_def (k : ConjAct K) (ρ : G →* K) :
    k • ρ = (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp ρ := rfl

/-- Group homomorphisms modulo simultaneous conjugation in the codomain. -/
abbrev ConjugacyClass (G K : Type*) [Group G] [Group K] :=
  MulAction.orbitRel.Quotient (ConjAct K) (G →* K)

/-- The conjugacy class of a homomorphism. -/
def conjugacyClass (ρ : G →* K) : ConjugacyClass G K := Quotient.mk _ ρ

/-- Equality of classes is conjugacy by a single codomain element. -/
theorem conjugacyClass_eq_iff {ρ σ : G →* K} :
    ρ.conjugacyClass = σ.conjugacyClass ↔ ∃ k : K, ρ = (MulAut.conj k).toMonoidHom.comp σ := by
  rw [conjugacyClass, conjugacyClass, Quotient.eq]
  change (∃ k : ConjAct K, k • σ = ρ) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.ofConjAct k, hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.toConjAct k, by rw [conjAct_smul_def, ConjAct.ofConjAct_toConjAct, ← hk]⟩

namespace ConjugacyClass

/-- Precomposition descends to a map on conjugacy classes. -/
def pullback (f : G' →* G) : ConjugacyClass G K → ConjugacyClass G' K :=
  Quotient.map (·.comp f) fun _ _ ⟨k, h⟩ ↦ ⟨k, congrArg (·.comp f) h⟩

/-- The pullback is given by precomposition on representatives. -/
@[simp]
theorem pullback_conjugacyClass (f : G' →* G) (ρ : G →* K) :
    pullback f ρ.conjugacyClass = (ρ.comp f).conjugacyClass := by
  unfold pullback conjugacyClass
  rfl

/-- Pullback along the identity leaves a conjugacy class unchanged. -/
@[simp]
theorem pullback_id (c : ConjugacyClass G K) : pullback (MonoidHom.id G) c = c := by
  refine Quotient.inductionOn c fun ρ ↦ ?_
  change pullback (MonoidHom.id G) ρ.conjugacyClass = ρ.conjugacyClass
  rw [pullback_conjugacyClass, comp_id]

/-- Pullback along a composite is successive pullback in the reverse order. -/
@[simp]
theorem pullback_comp {G'' : Type*} [Group G''] (f : G' →* G) (g : G'' →* G')
    (c : ConjugacyClass G K) :
    pullback (f.comp g) c = pullback g (pullback f c) := by
  refine Quotient.inductionOn c fun ρ ↦ ?_
  change pullback (f.comp g) ρ.conjugacyClass = pullback g (pullback f ρ.conjugacyClass)
  simp only [pullback_conjugacyClass, comp_assoc]

/-- The left action of source automorphisms on classes is precomposition by the inverse. -/
instance : MulAction (MulAut G) (ConjugacyClass G K) where
  smul φ := pullback φ.symm.toMonoidHom
  one_smul c := pullback_id c
  mul_smul φ ψ c := pullback_comp ψ.symm.toMonoidHom φ.symm.toMonoidHom c

/-- Source automorphisms act by pullback along their inverses. -/
@[simp]
theorem smul_conjugacyClass (φ : MulAut G) (ρ : G →* K) :
    φ • ρ.conjugacyClass = (ρ.comp φ.symm.toMonoidHom).conjugacyClass :=
  pullback_conjugacyClass _ _

/-- An inner automorphism acts trivially on conjugacy classes. -/
@[simp]
theorem conj_smul (g : G) (c : ConjugacyClass G K) : MulAut.conj g • c = c := by
  refine Quotient.inductionOn c fun ρ ↦ ?_
  change MulAut.conj g • ρ.conjugacyClass = ρ.conjugacyClass
  rw [smul_conjugacyClass, conjugacyClass_eq_iff]
  refine ⟨(ρ g)⁻¹, ?_⟩
  ext x
  simp

/-- The pullback action descends to the outer automorphism group. -/
instance : MulAction (TauCeti.OuterAut G) (ConjugacyClass G K) :=
  MulAction.ofEndHom <| QuotientGroup.lift _
    (MulAction.toEndHom (M := MulAut G) (α := ConjugacyClass G K)) <| by
      rintro _ ⟨g, rfl⟩
      exact funext (conj_smul g)

/-- Passing to the outer class preserves the action on conjugacy classes. -/
@[simp]
theorem outerAut_coe_smul (φ : MulAut G) (c : ConjugacyClass G K) :
    (φ : TauCeti.OuterAut G) • c = φ • c := by
  rfl

end ConjugacyClass

end MonoidHom

namespace TauCeti

open MonoidHom MulAction

variable {G G' K K' : Type*} [Group G] [Group G'] [Group K] [Group K']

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
  change (orbit H ρ.conjugacyClass).Finite ↔ _
  constructor
  · intro h
    refine ⟨Quotient.out '' orbit H ρ.conjugacyClass, h.image _, fun φ hφ ↦ ?_⟩
    have hmem : (ρ.comp φ.toMonoidHom).conjugacyClass ∈ orbit H ρ.conjugacyClass :=
      ⟨(⟨φ, hφ⟩ : H)⁻¹, by
        change ((⟨φ, hφ⟩ : H)⁻¹ : MulAut G) • ρ.conjugacyClass = _
        simp [MulAut.inv_symm]⟩
    refine ⟨_, ⟨_, hmem, rfl⟩, conjugacyClass_eq_iff.mp ?_⟩
    exact (Quotient.out_eq _).symm
  · rintro ⟨S, hS, hcover⟩
    refine (hS.image conjugacyClass).subset ?_
    rintro _ ⟨φ, rfl⟩
    obtain ⟨σ, hσ, hk⟩ := hcover ((φ⁻¹ : H) : MulAut G) (φ⁻¹ : H).property
    exact ⟨σ, hσ, (conjugacyClass_eq_iff.mpr hk).symm.trans (by
      change _ = (φ : MulAut G) • ρ.conjugacyClass
      rw [ConjugacyClass.smul_conjugacyClass, Subgroup.coe_inv, MulAut.inv_def])⟩

/-- A conjugacy class has finite pullback orbit precisely when its stabilizer has finite index. -/
theorem hasFiniteConjugacyOrbitUnder_iff_finiteIndex :
    HasFiniteConjugacyOrbitUnder H ρ ↔ (stabilizer H ρ.conjugacyClass).FiniteIndex := by
  rw [HasFiniteConjugacyOrbitUnder, ← Set.finite_coe_iff, Subgroup.finiteIndex_iff_finite_quotient]
  exact (orbitEquivQuotientStabilizer H ρ.conjugacyClass).finite_iff

namespace HasFiniteConjugacyOrbitUnder

/-- Finiteness depends only on the conjugacy class. -/
theorem congr (h : HasFiniteConjugacyOrbitUnder H ρ)
    (hρσ : ρ.conjugacyClass = σ.conjugacyClass) : HasFiniteConjugacyOrbitUnder H σ := by
  simpa only [HasFiniteConjugacyOrbitUnder, ← hρσ] using h

/-- Passing to a smaller subgroup preserves finiteness of the orbit. -/
theorem mono (h : HasFiniteConjugacyOrbitUnder H ρ) (hLH : L ≤ H) :
    HasFiniteConjugacyOrbitUnder L ρ := by
  refine h.subset ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨⟨φ, hLH φ.property⟩, rfl⟩

/-- Finiteness for a subgroup of finite index implies finiteness for the larger group. -/
theorem of_finiteRelIndex (h : HasFiniteConjugacyOrbitUnder L ρ)
    (hLH : L.IsFiniteRelIndex H) : HasFiniteConjugacyOrbitUnder H ρ := by
  rw [hasFiniteConjugacyOrbitUnder_iff_finiteIndex, ← stabilizer_subgroupOf,
    ← Subgroup.isFiniteRelIndex_iff_finiteIndex] at h ⊢
  exact h.trans hLH

/-- Adding inner automorphisms leaves the conjugacy orbit unchanged. -/
theorem sup_inner (h : HasFiniteConjugacyOrbitUnder H ρ) :
    HasFiniteConjugacyOrbitUnder (H ⊔ (MulAut.conj : G →* MulAut G).range) ρ := by
  refine h.subset ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨ψ, hψ, χ, ⟨g, rfl⟩, hm⟩ := Subgroup.mem_sup_of_normal_right.mp φ.property
  refine ⟨⟨ψ, hψ⟩, ?_⟩
  change ψ • ρ.conjugacyClass = (φ : MulAut G) • ρ.conjugacyClass
  rw [← hm, mul_smul, ConjugacyClass.conj_smul]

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

/-- Transport the source and its automorphism subgroup along a group isomorphism. -/
theorem transport (h : HasFiniteConjugacyOrbitUnder H ρ) (e : G ≃* G') :
    HasFiniteConjugacyOrbitUnder (H.map (MulAut.congr e).toMonoidHom)
      (ρ.comp e.symm.toMonoidHom) := by
  obtain ⟨S, hS, hcover⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp h
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨(·.comp e.symm.toMonoidHom) '' S, hS.image _, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨σ, hσ, k, hk⟩ := hcover φ hφ
  refine ⟨σ.comp e.symm.toMonoidHom, ⟨σ, hσ, rfl⟩, k, ?_⟩
  ext x
  simpa [MulAut.congr] using DFunLike.congr_fun hk (e.symm x)

end HasFiniteConjugacyOrbitUnder

/-- Adding inner automorphisms does not change whether the conjugacy orbit is finite. -/
@[simp]
theorem hasFiniteConjugacyOrbitUnder_sup_inner_iff :
    HasFiniteConjugacyOrbitUnder (H ⊔ (MulAut.conj : G →* MulAut G).range) ρ ↔
      HasFiniteConjugacyOrbitUnder H ρ :=
  ⟨fun h ↦ h.mono le_sup_left, HasFiniteConjugacyOrbitUnder.sup_inner⟩

/-- The orbit is also the orbit under the image subgroup in the outer automorphism group. -/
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

/-- Pullback along a source isomorphism preserves and reflects finiteness of conjugacy orbits
after transporting the automorphism subgroup. -/
theorem hasFiniteConjugacyOrbitUnder_transport_iff (e : G ≃* G') :
    HasFiniteConjugacyOrbitUnder (H.map (MulAut.congr e).toMonoidHom) (ρ.comp e.symm.toMonoidHom) ↔
      HasFiniteConjugacyOrbitUnder H ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transport e⟩
  have he : (MulAut.congr e.symm).toMonoidHom.comp (MulAut.congr e).toMonoidHom =
      MonoidHom.id (MulAut G) := by
    ext φ x
    simp [MulAut.congr]
  have hf : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by ext; simp
  simpa only [Subgroup.map_map, he, Subgroup.map_id, MulEquiv.symm_symm, MonoidHom.comp_assoc,
    hf, MonoidHom.comp_id] using h.transport e.symm

/-- Pullback by an automorphism normalizing the subgroup preserves and reflects finiteness. -/
theorem hasFiniteConjugacyOrbitUnder_comp_normalizer_iff {φ : MulAut G}
    (hφ : φ ∈ Subgroup.normalizer (H : Set (MulAut G))) :
    HasFiniteConjugacyOrbitUnder H (ρ.comp φ.toMonoidHom) ↔ HasFiniteConjugacyOrbitUnder H ρ := by
  have hm : (MulAut.congr φ.symm).toMonoidHom = (MulAut.conj φ⁻¹).toMonoidHom := by
    ext ψ x
    rfl
  have hn := Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.inv_mem _ hφ)
  change H.map (MulAut.conj φ⁻¹).toMonoidHom = H at hn
  simpa only [hm, hn, MulEquiv.symm_symm] using
    (hasFiniteConjugacyOrbitUnder_transport_iff (H := H) (ρ := ρ) φ.symm)

/-- The conjugacy orbit of the trivial homomorphism is a singleton. -/
@[simp]
theorem orbit_conjugacyClass_one (H : Subgroup (MulAut G)) :
    orbit H (1 : G →* K).conjugacyClass = {(1 : G →* K).conjugacyClass} := by
  ext c
  constructor
  · rintro ⟨φ, rfl⟩
    change (φ : MulAut G) • (1 : G →* K).conjugacyClass ∈ _
    simp
  · rintro rfl
    exact mem_orbit_self _

/-- The trivial homomorphism has finite conjugacy orbit under any subgroup. -/
theorem hasFiniteConjugacyOrbitUnder_one (H : Subgroup (MulAut G)) :
    HasFiniteConjugacyOrbitUnder H (1 : G →* K) := by
  rw [HasFiniteConjugacyOrbitUnder, orbit_conjugacyClass_one]
  exact Set.finite_singleton _

/-- A homomorphism from a finitely generated group with finite image has finite conjugacy orbit. -/
theorem hasFiniteConjugacyOrbitUnder_of_finite_range [Group.FG G] [Finite ρ.range] :
    HasFiniteConjugacyOrbitUnder H ρ := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp ‹Group.FG G›
  have : Finite S := Set.finite_coe_iff.mpr hfin
  have : Finite (G →* ρ.range) :=
    Finite.of_injective (fun (f : G →* ρ.range) (x : S) ↦ f x)
      (fun _ _ h ↦ MonoidHom.eq_of_eqOn_dense hS fun x hx ↦ congrFun h ⟨x, hx⟩)
  let f : (G →* ρ.range) → (G →* K) := ρ.range.subtype.comp
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨Set.range f, Set.finite_range f, fun φ _ ↦ ?_⟩
  refine ⟨ρ.comp φ.toMonoidHom, ⟨ρ.rangeRestrict.comp φ.toMonoidHom, ?_⟩, 1, ?_⟩
  · change ρ.range.subtype.comp (ρ.rangeRestrict.comp φ.toMonoidHom) = _
    rw [← MonoidHom.comp_assoc, subtype_comp_rangeRestrict]
  · ext x
    simp

end TauCeti

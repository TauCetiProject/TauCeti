/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Grassmannian
public import TauCeti.Algebra.Module.ProjectiveLattice.Quotient
public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Ideal.Colon

/-!
# Minuscule modifications of a lattice

Let `B` be a commutative ring, `K` a `B`-algebra, and `ϖ` an element of `B`. A *minuscule
modification* of rank `k` of a finite projective lattice `Λ` in a `K`-module `V` is a lattice `Λ'`
with `ϖ Λ ⊆ Λ' ⊆ Λ` for which `Λ ⧸ Λ'` is finite projective of rank `k` over `B ⧸ (ϖ)`
(`TauCeti.ProjectiveLattice.IsMinusculeModification`).

If `ϖ` is a nonzerodivisor of `B` which is invertible in `K`, the minuscule modifications of `Λ` are
the quotients of `Λ ⧸ ϖ Λ` which are finite projective of rank `k` over `B ⧸ (ϖ)`, that is, the
points of a Grassmannian (`TauCeti.ProjectiveLattice.minusculeModificationEquiv`). A lattice `Λ'`
corresponds to the image of `Λ'` in `Λ ⧸ ϖ Λ`, and a point of the Grassmannian to its kernel in `Λ`
(`TauCeti.ProjectiveLattice.ofGrassmannian`).

## Main definitions

* `TauCeti.ProjectiveLattice.IsMinusculeModification ϖ k Λ Λ'`: the lattice `Λ'` is a minuscule
  modification of `Λ` of rank `k`.
* `TauCeti.ProjectiveLattice.IsMinusculeModification.toGrassmannian`: the quotient `Λ ⧸ Λ'` of
  `Λ ⧸ ϖ Λ`, as a point of a Grassmannian.
* `TauCeti.ProjectiveLattice.minusculeModificationEquiv`: the minuscule modifications of `Λ` of rank
  `k` are the points of a Grassmannian.

## Main results

* `TauCeti.ProjectiveLattice.isMinusculeModification_ofGrassmannian`: the lattice attached to a
  point of the Grassmannian is a minuscule modification.
* `TauCeti.ProjectiveLattice.isMinusculeModification_iff_nonempty_demazureFiltration`: `Λ'` is a
  minuscule modification of `Λ` exactly when `Λ ⧸ Λ'` has a Demazure filtration of a type with parts
  at most one.
* `TauCeti.ProjectiveLattice.isMinusculeModification_map_iff`,
  `TauCeti.ProjectiveLattice.IsMinusculeModification.baseChange`: compatibility with linear
  equivalences and, if `K` is a localization of `B`, with base change of lattices along `B → B'`.
  `TauCeti.ProjectiveLattice.IsMinusculeModification.awayNatCastBaseChange` is the case of a ring
  map `B → B'` and lattices in `B[1/m]^ι`.

## References

* A. Caraiani, P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), Proposition 3.4.3.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Finset Module TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]

/-- **Minuscule modifications of a lattice.** The lattice `Λ'` is a minuscule modification of `Λ` of
rank `k`, with respect to `ϖ : B`, when `ϖ Λ ⊆ Λ' ⊆ Λ` and `Λ ⧸ Λ'` is finite projective of rank `k`
over `B ⧸ (ϖ)`. As `ϖ` kills `Λ ⧸ Λ'`, this is stated for the base change of `Λ ⧸ Λ'` to `B ⧸ (ϖ)`,
which is `Λ ⧸ Λ'` itself and is always finite. -/
structure IsMinusculeModification (ϖ : B) (k : ℕ) (Λ Λ' : ProjectiveLattice B K V) : Prop where
  /-- The lattice `Λ'` is contained in `Λ`. -/
  le : Λ' ≤ Λ
  /-- The lattice `Λ'` contains `ϖ Λ`. -/
  smul_mem : ∀ v ∈ Λ, ϖ • v ∈ Λ'
  /-- The quotient `Λ ⧸ Λ'` is projective over `B ⧸ (ϖ)`. -/
  projective : Module.Projective (B ⧸ Ideal.span {ϖ}) ((B ⧸ Ideal.span {ϖ}) ⊗[B] RelQuotient Λ Λ')
  /-- The quotient `Λ ⧸ Λ'` has rank `k` over `B ⧸ (ϖ)`. -/
  rankAtStalk_eq : ∀ 𝔭, rankAtStalk (R := B ⧸ Ideal.span {ϖ})
    ((B ⧸ Ideal.span {ϖ}) ⊗[B] RelQuotient Λ Λ') 𝔭 = k

variable {ϖ : B} {k : ℕ} {Λ Λ' : ProjectiveLattice B K V}

/-- The lattice attached to a point of the Grassmannian of `Λ ⧸ ϖ Λ` is a minuscule modification
of `Λ`. -/
theorem isMinusculeModification_ofGrassmannian (hϖ : ϖ ∈ nonZeroDivisors B)
    (hK : IsUnit (algebraMap B K ϖ)) (Λ : ProjectiveLattice B K V)
    (x : G(k, Λ.toSubmodule ⧸ Ideal.span {ϖ} • (⊤ : Submodule B Λ.toSubmodule);
      B ⧸ Ideal.span {ϖ})) :
    IsMinusculeModification ϖ k Λ (ofGrassmannian hϖ hK Λ x) := by
  have h : (ofGrassmannian hϖ hK Λ x).toSubmodule.comap Λ.toSubmodule.subtype = x.comapMkQ := by
    rw [toSubmodule_ofGrassmannian,
      Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _)]
  let e := ((Submodule.quotEquivOfEq _ _ h).baseChange B (B ⧸ Ideal.span {ϖ})).trans
    x.quotientComapMkQEquiv
  refine ⟨?_, fun v hv ↦ ?_, .of_equiv' e.symm,
    fun 𝔭 ↦ (congrFun (rankAtStalk_eq_of_equiv e) 𝔭).trans (x.rankAtStalk_eq 𝔭)⟩
  · rw [← toSubmodule_le_toSubmodule, toSubmodule_ofGrassmannian]
    exact Submodule.map_subtype_le _ _
  · rw [← mem_toSubmodule, toSubmodule_ofGrassmannian]
    exact x.smul_le_map_subtype_comapMkQ
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) hv)

/-- **Minuscule modifications and Demazure filtrations.** For a type `μ` with parts at most one, the
lattice `Λ' ⊆ Λ` is a minuscule modification of `Λ` whose rank is the number of parts of `μ` equal
to one exactly when `Λ ⧸ Λ'` has a Demazure filtration of type `μ` for the ideal `(ϖ)`. -/
theorem isMinusculeModification_iff_nonempty_demazureFiltration {ι : Type*} [Fintype ι]
    {μ : ι → ℕ} (hμ : ∀ j, μ j ≤ 1) : IsMinusculeModification ϖ #{j | 0 < μ j} Λ Λ' ↔
      Λ' ≤ Λ ∧ Nonempty ((Ideal.span {ϖ}).DemazureFiltration μ (RelQuotient Λ Λ')) := by
  have hsmul : Ideal.span {ϖ} • (⊤ : Submodule B (RelQuotient Λ Λ')) = ⊥ ↔
      ∀ v ∈ Λ, ϖ • v ∈ Λ' := by
    rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top, Ideal.span_singleton_le_iff_mem,
      Submodule.mem_annihilator_quotient_iff]
    simp
  rw [Ideal.DemazureFiltration.nonempty_iff_of_forall_le_one hμ, hsmul]
  exact ⟨fun h ↦ ⟨h.le, h.smul_mem, inferInstance, h.projective, h.rankAtStalk_eq⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

namespace IsMinusculeModification

/-- As a submodule of `Λ`, a minuscule modification `Λ'` contains `ϖ Λ`. -/
theorem smul_top_le (h : IsMinusculeModification ϖ k Λ Λ') :
    Ideal.span {ϖ} • (⊤ : Submodule B Λ.toSubmodule) ≤
      Λ'.toSubmodule.comap Λ.toSubmodule.subtype := by
  rw [Submodule.ideal_span_singleton_smul]
  rintro _ ⟨v, -, rfl⟩
  exact h.smul_mem v v.property

/-- **The point of the Grassmannian of a minuscule modification.** For a minuscule modification `Λ'`
of `Λ`, the quotient `Λ ⧸ Λ'` of `Λ ⧸ ϖ Λ`. -/
noncomputable def toGrassmannian (h : IsMinusculeModification ϖ k Λ Λ') :
    G(k, Λ.toSubmodule ⧸ Ideal.span {ϖ} • (⊤ : Submodule B Λ.toSubmodule); B ⧸ Ideal.span {ϖ}) :=
  .ofSMulTopLE _ h.smul_top_le inferInstance h.projective h.rankAtStalk_eq

/-- The kernel in `Λ` of the point of the Grassmannian attached to `Λ'` is `Λ'`. -/
@[simp]
theorem comapMkQ_toGrassmannian (h : IsMinusculeModification ϖ k Λ Λ') :
    h.toGrassmannian.comapMkQ = Λ'.toSubmodule.comap Λ.toSubmodule.subtype :=
  Grassmannian.comapMkQ_ofSMulTopLE ..

/-- The class of a vector of `Λ` lies in the point of the Grassmannian attached to `Λ'` exactly when
the vector lies in `Λ'`. -/
@[simp]
theorem mk_mem_toGrassmannian_iff (h : IsMinusculeModification ϖ k Λ Λ') {v : Λ.toSubmodule} :
    Submodule.Quotient.mk v ∈ h.toGrassmannian.toSubmodule ↔ (v : V) ∈ Λ' := by
  rw [← Grassmannian.mem_comapMkQ, comapMkQ_toGrassmannian, Submodule.mem_comap,
    Submodule.subtype_apply, mem_toSubmodule]

/-- A minuscule modification `Λ'` of `Λ` is the lattice attached to its point of the
Grassmannian. -/
@[simp]
theorem ofGrassmannian_toGrassmannian (h : IsMinusculeModification ϖ k Λ Λ')
    (hϖ : ϖ ∈ nonZeroDivisors B) (hK : IsUnit (algebraMap B K ϖ)) :
    ofGrassmannian hϖ hK Λ h.toGrassmannian = Λ' :=
  toSubmodule_injective <| by simpa using h.le

/-- The point of the Grassmannian attached to the lattice of a point `x` is `x`. -/
@[simp]
theorem toGrassmannian_ofGrassmannian (hϖ : ϖ ∈ nonZeroDivisors B)
    (hK : IsUnit (algebraMap B K ϖ)) (Λ : ProjectiveLattice B K V)
    (x : G(k, Λ.toSubmodule ⧸ Ideal.span {ϖ} • (⊤ : Submodule B Λ.toSubmodule);
      B ⧸ Ideal.span {ϖ})) :
    (isMinusculeModification_ofGrassmannian hϖ hK Λ x).toGrassmannian = x :=
  Grassmannian.comapMkQ_injective <| by
    rw [comapMkQ_toGrassmannian, toSubmodule_ofGrassmannian,
      Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _)]

/-- A linear equivalence carries minuscule modifications to minuscule modifications. -/
theorem map {W : Type*} [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower B K W]
    (h : IsMinusculeModification ϖ k Λ Λ') (e : V ≃ₗ[K] W) :
    IsMinusculeModification ϖ k (Λ.map e) (Λ'.map e) := by
  let f : RelQuotient (Λ.map e) (Λ'.map e) ≃ₗ[B] RelQuotient Λ Λ' :=
    (Submodule.Subquotient.congr (e.restrictScalars B) (toSubmodule_map e Λ).symm
      (toSubmodule_map e Λ').symm).symm
  let f' := f.baseChange B (B ⧸ Ideal.span {ϖ})
  have := h.projective
  refine ⟨(map_le_map_iff e).2 h.le, fun v hv ↦ ?_, .of_equiv' f'.symm,
    fun 𝔭 ↦ (congrFun (rankAtStalk_eq_of_equiv f') 𝔭).trans (h.rankAtStalk_eq 𝔭)⟩
  rw [mem_map] at hv ⊢
  simpa only [← algebraMap_smul K ϖ, map_smul] using h.smul_mem _ hv

end IsMinusculeModification

/-- Minuscule modifications are preserved and reflected by linear equivalences. -/
@[simp]
theorem isMinusculeModification_map_iff {W : Type*} [AddCommGroup W] [Module B W] [Module K W]
    [IsScalarTower B K W] (e : V ≃ₗ[K] W) :
    IsMinusculeModification ϖ k (Λ.map e) (Λ'.map e) ↔ IsMinusculeModification ϖ k Λ Λ' :=
  ⟨fun h ↦ by simpa [← map_trans] using h.map e.symm, fun h ↦ h.map e⟩

open Matrix in
/-- Translating both lattices by `g ∈ GL ι K` preserves and reflects minuscule modifications. -/
@[simp]
theorem isMinusculeModification_GL_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (g : GL ι K)
    {Λ Λ' : ProjectiveLattice B K (ι → K)} :
    IsMinusculeModification ϖ k (g • Λ) (g • Λ') ↔ IsMinusculeModification ϖ k Λ Λ' := by
  rw [GL_smul_def, GL_smul_def, isMinusculeModification_map_iff]

section Equiv

variable (k) (hϖ : ϖ ∈ nonZeroDivisors B) (hK : IsUnit (algebraMap B K ϖ))
  (Λ : ProjectiveLattice B K V)

/-- **Minuscule modifications are points of a Grassmannian.** Let `ϖ` be a nonzerodivisor of `B`
which is invertible in `K`. The minuscule modifications of `Λ` of rank `k` are the quotients of
`Λ ⧸ ϖ Λ` which are finite projective of rank `k` over `B ⧸ (ϖ)`: a lattice `Λ'` corresponds to the
quotient `Λ ⧸ Λ'`. -/
noncomputable def minusculeModificationEquiv :
    {Λ' : ProjectiveLattice B K V // IsMinusculeModification ϖ k Λ Λ'} ≃
      G(k, Λ.toSubmodule ⧸ Ideal.span {ϖ} • (⊤ : Submodule B Λ.toSubmodule);
        B ⧸ Ideal.span {ϖ}) where
  toFun Λ' := Λ'.property.toGrassmannian
  invFun x := ⟨ofGrassmannian hϖ hK Λ x, isMinusculeModification_ofGrassmannian hϖ hK Λ x⟩
  left_inv Λ' := Subtype.ext (Λ'.property.ofGrassmannian_toGrassmannian hϖ hK)
  right_inv x := IsMinusculeModification.toGrassmannian_ofGrassmannian hϖ hK Λ x

/-- The point of the Grassmannian attached to `Λ'` is the quotient `Λ ⧸ Λ'`. -/
@[simp]
theorem minusculeModificationEquiv_apply
    (Λ' : {Λ' : ProjectiveLattice B K V // IsMinusculeModification ϖ k Λ Λ'}) :
    minusculeModificationEquiv k hϖ hK Λ Λ' = Λ'.property.toGrassmannian :=
  (rfl)

/-- The minuscule modification attached to a point of the Grassmannian is its kernel in `Λ`. -/
@[simp]
theorem coe_minusculeModificationEquiv_symm_apply
    (x : G(k, Λ.toSubmodule ⧸ Ideal.span {ϖ} • (⊤ : Submodule B Λ.toSubmodule);
      B ⧸ Ideal.span {ϖ})) :
    ((minusculeModificationEquiv k hϖ hK Λ).symm x).val = ofGrassmannian hϖ hK Λ x :=
  (rfl)

end Equiv

section BaseChange

variable {B' K' V' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
variable [AddCommGroup V'] [Module B' V'] [Module K' V'] [IsScalarTower B' K' V']
variable [Algebra B B'] [Algebra K K'] [Algebra B K'] [IsScalarTower B K K']
  [IsScalarTower B B' K']
variable [Module B V'] [Module K V'] [IsScalarTower K K' V'] [IsScalarTower B K V']
  [IsScalarTower B B' V'] [IsScalarTower B K' V']

/-- **Base change of minuscule modifications.** Let `K` be the localization of `B` at `S` and `K'`
the localization of `B'` at the image of `S`, with `B' → K'` injective. Base change of lattices
along `B → B'` carries minuscule modifications with respect to `ϖ` to minuscule modifications of the
same rank with respect to the image of `ϖ` in `B'`. The map `B → B'` need not be flat. -/
theorem IsMinusculeModification.baseChange (h : IsMinusculeModification ϖ k Λ Λ')
    (S : Submonoid B) [IsLocalization S K]
    [IsLocalization (Algebra.algebraMapSubmonoid B' S) K'] [FaithfulSMul B' K']
    {f : V →ₗ[K] V'} (hf : IsBaseChange K' f) :
    IsMinusculeModification (algebraMap B B' ϖ) k (Λ.baseChange B' S hf)
      (Λ'.baseChange B' S hf) := by
  let A := B ⧸ Ideal.span {ϖ}
  let A' := B' ⧸ Ideal.span {algebraMap B B' ϖ}
  let : Algebra A A' := Ideal.Quotient.algebraQuotientOfLEComap
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _))
  -- The map `A → A'` is `Ideal.quotientMap`, which is defined on classes by `B → B'`.
  have : IsScalarTower B A A' := .of_algebraMap_eq' rfl
  -- The quotient of the base changed lattices is the base change of `Λ ⧸ Λ'`, so its reduction is
  -- the base change of the reduction of `Λ ⧸ Λ'` along `A → A'`.
  let e : A' ⊗[B'] RelQuotient (Λ.baseChange B' S hf) (Λ'.baseChange B' S hf) ≃ₗ[A']
      A' ⊗[A] (A ⊗[B] RelQuotient Λ Λ') :=
    (((relQuotientBaseChangeEquiv S hf h.le).symm.baseChange B' A').trans
      (AlgebraTensorModule.cancelBaseChange B B' A' A' _)).trans
      (AlgebraTensorModule.cancelBaseChange B A A' A' _).symm
  have := h.projective
  refine ⟨baseChange_mono S hf h.le, fun w hw ↦ smul_mem_baseChange S hf h.smul_mem hw,
    .of_equiv' e.symm, fun 𝔭 ↦ ?_⟩
  rw [rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, h.rankAtStalk_eq]

omit [Algebra B B'] in
/-- Base change along a ring map `f : B → B'` of lattices in `B[1/m]^ι`, for a natural number `m`
with `B' → B'[1/m]` injective, carries minuscule modifications with respect to `ϖ` to minuscule
modifications of the same rank with respect to `f ϖ`. -/
theorem IsMinusculeModification.awayNatCastBaseChange {m : ℕ} {ι : Type*} [Finite ι]
    {Λ Λ' : ProjectiveLattice B (Localization.Away (m : B)) (ι → Localization.Away (m : B))}
    (h : IsMinusculeModification ϖ k Λ Λ') (f : B →+* B')
    [FaithfulSMul B' (Localization.Away (m : B'))] :
    IsMinusculeModification (f ϖ) k (Λ.awayNatCastBaseChange f) (Λ'.awayNatCastBaseChange f) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap m f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap m f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast m f
  rw [awayNatCastBaseChange_eq_baseChange, awayNatCastBaseChange_eq_baseChange]
  simpa only [RingHom.algebraMap_toAlgebra] using h.baseChange (B' := B') _ _

end BaseChange

end TauCeti.ProjectiveLattice

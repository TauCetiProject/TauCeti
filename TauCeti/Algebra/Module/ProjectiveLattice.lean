/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Pi

/-!
# Finite projective lattices

Let `K` be a commutative `B`-algebra and `V` a `K`-module. A *finite projective lattice* in `V`
is a finitely generated projective `B`-submodule `Λ` of `V` whose `K`-span is all of `V`.

For `B = W(R)` the Witt vectors of a perfect `𝔽_p`-algebra `R`, `K = W(R)[1/p]` and `V = K ^ n`,
these are the `R`-points of the Witt vector affine Grassmannian of `GL_n`; for `B = R⟦t⟧` and
`K = R((t))` they are the `R`-points of the classical affine Grassmannian of `GL_n`. This file
develops the algebraic carrier over an arbitrary coefficient algebra:

* lattices are determined by their underlying submodules, and finite projectivity carries no
  further data (`TauCeti.ProjectiveLattice.ext`);
* when `B → K` is injective and `ι` is finite, the image of `ι → B` in `ι → K` is a lattice, the
  *standard lattice* (`TauCeti.ProjectiveLattice.standard`);
* the zero module has exactly one lattice, its zero submodule, while in a nonzero module no
  lattice is zero;
* `K`-linear automorphisms of `V`, such as the elements of `GL_n(K)` acting on `K ^ n`, act on
  lattices (`TauCeti.ProjectiveLattice.map`);
* when `K` is a localization of `B` at `S`, every lattice is a full lattice in the sense of
  `Submodule.IsFullLattice`, and any two lattices are commensurable: an element of `S` multiplies
  one into the other (`TauCeti.ProjectiveLattice.exists_smul_mem`). For `S` the powers of `p`
  these are the two pole bounds `p ^ a • Λ' ⊆ Λ ⊆ p ^ (-b) • Λ'`;
* lattices base change along coefficient maps `B → B'` whenever `K' = B'[S⁻¹]` and `B' → K'` is
  injective (as for `W(R) → W(R')`): the `B'`-span of the image of `Λ` is a lattice isomorphic to
  `B' ⊗[B] Λ` (`TauCeti.ProjectiveLattice.baseChange`). This gives the base change map on lattices
  along `B → B'`, and it carries the standard lattice to the standard lattice;
* `GL ι K` acts on lattices in `ι → K`, and when `B → K` is injective the stabilizer of the
  standard lattice is the image of `GL ι B` (`TauCeti.ProjectiveLattice.stabilizer_standard`), so
  `g • standard` depends exactly on the left coset of `g` modulo this image.
  When moreover `K` is a localization of `B`, the orbit of the standard lattice consists of the
  lattices that are free over `B`, and the cosets are in bijection with the free lattices
  (`TauCeti.ProjectiveLattice.quotientEquivFree`), so for a local ring `B`, such as `R⟦t⟧` for a
  field `R` or the valuation ring of a discretely valued field, `GL ι K` acts transitively on
  lattices (`TauCeti.ProjectiveLattice.isPretransitive`).

## Main declarations

* `TauCeti.ProjectiveLattice B K V`: finitely generated projective `B`-submodules of `V` spanning
  `V` over `K`.
* `TauCeti.ProjectiveLattice.standard`: the image of `ι → B` in `ι → K`.
* `TauCeti.ProjectiveLattice.mem_standard`: a vector lies in the standard lattice exactly when all
  its coordinates come from `B`.
* `TauCeti.ProjectiveLattice.standardEquiv`: the isomorphism of `ι → B` with the standard lattice.
* `TauCeti.ProjectiveLattice.map`: the image of a lattice under a `K`-linear equivalence, giving
  the action of `V ≃ₗ[K] V` on lattices in `V`.
* `TauCeti.ProjectiveLattice.isFullLattice`: over a localization, a lattice is a full lattice.
* `TauCeti.ProjectiveLattice.exists_smul_mem`: commensurability of lattices over a localization.
* `TauCeti.ProjectiveLattice.IsBoundedBy`: `s` multiplies the standard lattice into a lattice, and
  the lattice into the standard lattice; over a localization at `S` every lattice is bounded by an
  element of `S` (`TauCeti.ProjectiveLattice.exists_isBoundedBy`).
* `TauCeti.ProjectiveLattice.baseChange` and `TauCeti.ProjectiveLattice.baseChangeEquiv`: base
  change of lattices along `B → B'`, and its identification with `B' ⊗[B] Λ`.
* `TauCeti.ProjectiveLattice.baseChange_standard`: base change preserves the standard lattice.
* `TauCeti.ProjectiveLattice.baseChange_mono`: base change preserves inclusions of lattices.
* `TauCeti.ProjectiveLattice.smul_mem_baseChange` and
  `TauCeti.ProjectiveLattice.IsBoundedBy.baseChange`: base change preserves bounds.
* `TauCeti.ProjectiveLattice.baseChange_map` and `TauCeti.ProjectiveLattice.baseChange_GL_smul`:
  base change commutes with compatible linear equivalences, such as the action of the general
  linear group.
* `TauCeti.ProjectiveLattice.exists_le_baseChange`: every lattice is contained in the base change of
  a lattice.
* `TauCeti.ProjectiveLattice.toSubmodule_scalar_smul`: the submodule of `ξ^m Λ`.
* `TauCeti.ProjectiveLattice.scalar_smul_le_iff`: `ξ^m Λ ⊆ Λ'` exactly when `ξ ^ m` multiplies `Λ`
  into `Λ'`.
* `TauCeti.ProjectiveLattice.smul_standard_le_standard_iff`: `g • standard` is contained in the
  standard lattice exactly when `g` has entries in `B`.
* `TauCeti.ProjectiveLattice.piEquivGLSmulStandard`: multiplication by `g ∈ GL ι K` as an
  equivalence of `ι → B` with the lattice `g • standard`.
* `TauCeti.ProjectiveLattice.mapsTo_mulVec_standard_iff` and
  `TauCeti.ProjectiveLattice.image_mulVec_standard_eq_iff`: criteria for arbitrary matrices to
  preserve the standard lattice or carry it onto itself.
* `TauCeti.ProjectiveLattice.stabilizer_standard`: the stabilizer of the standard lattice in
  `GL ι K` is the image of `GL ι B`.
* `TauCeti.ProjectiveLattice.smul_standard_eq_smul_standard_iff`: two elements of `GL ι K` send
  the standard lattice to the same lattice exactly when they lie in the same left coset of the
  image of `GL ι B`.
* `TauCeti.ProjectiveLattice.smul_smul_standard_eq_iff`: an element of `GL ι K` stabilizes a
  translate `h • standard` exactly when its conjugate by `h⁻¹` lies in the image of `GL ι B`.
* `TauCeti.ProjectiveLattice.smul_standard_eq_smul_standard_iff_exists_mul_eq`: two lattices given
  by matrices over `B` agree exactly when the matrices differ by an element of `GL ι B` on the
  right.
* `TauCeti.ProjectiveLattice.exists_GL_smul_standard_eq_iff`: over a localization, a lattice is
  a translate of the standard lattice exactly when it is free.
* `TauCeti.ProjectiveLattice.quotientEquivFree`: over a localization, the left cosets of the
  image of `GL ι B` in `GL ι K` are the free lattices.
* `TauCeti.ProjectiveLattice.isPretransitive`: over a local ring, `GL ι K` acts transitively on
  lattices.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§8–9.
-/

public section

namespace TauCeti

/-- A *finite projective lattice* in a `K`-module `V`, for a commutative `B`-algebra `K`: a
finitely generated projective `B`-submodule of `V` whose `K`-span is `V`. -/
structure ProjectiveLattice (B K V : Type*) [CommRing B] [CommRing K] [Algebra B K]
    [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V] where
  /-- The underlying `B`-submodule of the lattice. -/
  toSubmodule : Submodule B V
  /-- A lattice is finitely generated over `B`. -/
  fg : toSubmodule.FG
  /-- A lattice is projective over `B`. -/
  projective : Module.Projective B toSubmodule
  /-- A lattice spans the ambient module over `K`. -/
  span_eq_top : Submodule.span K (toSubmodule : Set V) = ⊤

namespace ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]

section Basic

instance : SetLike (ProjectiveLattice B K V) V where
  coe Λ := Λ.toSubmodule
  coe_injective Λ Λ' h := by
    cases Λ
    cases Λ'
    congr
    exact SetLike.coe_injective h

instance : PartialOrder (ProjectiveLattice B K V) := .ofSetLike (ProjectiveLattice B K V)

instance : AddSubgroupClass (ProjectiveLattice B K V) V where
  zero_mem Λ := Λ.toSubmodule.zero_mem
  add_mem {Λ} := Λ.toSubmodule.add_mem
  neg_mem {Λ} := Λ.toSubmodule.neg_mem

instance : SMulMemClass (ProjectiveLattice B K V) B V where
  smul_mem {Λ} r _ hx := Λ.toSubmodule.smul_mem r hx

@[simp]
theorem coe_toSubmodule (Λ : ProjectiveLattice B K V) : (Λ.toSubmodule : Set V) = Λ :=
  rfl

@[simp]
theorem mem_toSubmodule {Λ : ProjectiveLattice B K V} {x : V} : x ∈ Λ.toSubmodule ↔ x ∈ Λ :=
  Iff.rfl

theorem toSubmodule_injective :
    Function.Injective (toSubmodule : ProjectiveLattice B K V → Submodule B V) :=
  fun _ _ h ↦ SetLike.coe_injective congr(($h : Set V))

@[simp]
theorem toSubmodule_inj {Λ Λ' : ProjectiveLattice B K V} :
    Λ.toSubmodule = Λ'.toSubmodule ↔ Λ = Λ' :=
  toSubmodule_injective.eq_iff

@[simp]
theorem toSubmodule_le_toSubmodule {Λ Λ' : ProjectiveLattice B K V} :
    Λ.toSubmodule ≤ Λ'.toSubmodule ↔ Λ ≤ Λ' :=
  ⟨fun h _ hx ↦ h hx, fun h _ hx ↦ h hx⟩

/-- Two lattices are equal when they have the same elements. -/
@[ext]
theorem ext {Λ Λ' : ProjectiveLattice B K V} (h : ∀ x, x ∈ Λ ↔ x ∈ Λ') : Λ = Λ' :=
  SetLike.ext h

instance (Λ : ProjectiveLattice B K V) : Module.Finite B Λ.toSubmodule :=
  Module.Finite.iff_fg.mpr Λ.fg

instance (Λ : ProjectiveLattice B K V) : Module.Projective B Λ.toSubmodule :=
  Λ.projective

/-- The `K`-span of a lattice is the whole ambient module. -/
@[simp]
theorem span_coe_eq_top (Λ : ProjectiveLattice B K V) : Submodule.span K (Λ : Set V) = ⊤ :=
  Λ.span_eq_top

/-- If `B → K` is surjective, then any two lattices in `V` are equal. -/
theorem eq_of_surjective_algebraMap (h : Function.Surjective (algebraMap B K))
    (Λ Λ' : ProjectiveLattice B K V) : Λ = Λ' := by
  have key (Λ : ProjectiveLattice B K V) : Λ.toSubmodule = ⊤ := by
    rw [← Submodule.span_eq Λ.toSubmodule, ← Submodule.restrictScalars_span B K h, Λ.span_eq_top,
      Submodule.restrictScalars_top]
  exact toSubmodule_injective ((key Λ).trans (key Λ').symm)

end Basic

section RankZero

/-- The zero submodule is the unique lattice in the zero module. -/
instance [Subsingleton V] : Unique (ProjectiveLattice B K V) where
  default :=
    { toSubmodule := ⊥
      fg := Submodule.fg_bot
      projective := Module.Projective.of_free
      span_eq_top := Subsingleton.elim _ _ }
  uniq Λ := ext fun x ↦ by simp [Subsingleton.elim x 0, zero_mem]

/-- In the zero module every lattice is the zero submodule. -/
theorem toSubmodule_eq_bot [Subsingleton V] (Λ : ProjectiveLattice B K V) : Λ.toSubmodule = ⊥ :=
  Subsingleton.elim _ _

/-- In a nonzero module no lattice is the zero submodule. -/
theorem toSubmodule_ne_bot [Nontrivial V] (Λ : ProjectiveLattice B K V) : Λ.toSubmodule ≠ ⊥ := by
  intro h
  have := Λ.span_eq_top
  rw [h, Submodule.bot_coe, Submodule.span_zero_singleton] at this
  exact bot_ne_top this

end RankZero

section Standard

variable (B K) (ι : Type*) [Finite ι] [FaithfulSMul B K]

/-- The *standard lattice* in `ι → K`: the image of `ι → B` under the coordinatewise map
`B → K`, which is assumed injective. -/
noncomputable def standard : ProjectiveLattice B K (ι → K) where
  toSubmodule := LinearMap.range ((Algebra.linearMap B K).compLeft ι)
  fg := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  projective := by
    have hinj : Function.Injective ((Algebra.linearMap B K).compLeft ι) := fun x y h ↦
      funext fun i ↦ FaithfulSMul.algebraMap_injective B K (congr_fun h i)
    exact Module.Projective.of_equiv (LinearEquiv.ofInjective _ hinj)
  span_eq_top := by
    classical
    rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Pi.single i 1, by simp⟩

variable {B K ι}

theorem toSubmodule_standard :
    (standard B K ι).toSubmodule = LinearMap.range ((Algebra.linearMap B K).compLeft ι) :=
  (rfl)

/-- A vector lies in the standard lattice exactly when all its coordinates come from `B`. -/
@[simp]
theorem mem_standard {x : ι → K} :
    x ∈ standard B K ι ↔ ∀ i, x i ∈ Set.range (algebraMap B K) := by
  rw [← mem_toSubmodule, toSubmodule_standard, LinearMap.range_compLeft]
  simp [Submodule.mem_pi, Set.mem_range]

variable (B K ι) in
/-- The standard lattice is free: `ι → B` maps isomorphically onto it. -/
noncomputable def standardEquiv : (ι → B) ≃ₗ[B] (standard B K ι).toSubmodule :=
  (LinearEquiv.ofInjective ((Algebra.linearMap B K).compLeft ι)
    fun _ _ h ↦ funext fun i ↦ FaithfulSMul.algebraMap_injective B K (congr_fun h i)).trans
      (LinearEquiv.ofEq _ _ toSubmodule_standard.symm)

@[simp]
theorem coe_standardEquiv_apply (x : ι → B) :
    (standardEquiv B K ι x : ι → K) = fun i ↦ algebraMap B K (x i) :=
  (rfl)

/-- The standard lattice contains the standard basis vectors. -/
theorem single_one_mem_standard [DecidableEq ι] (i : ι) : Pi.single i (1 : K) ∈ standard B K ι :=
  mem_toSubmodule.mp (LinearMap.mem_range.mpr ⟨Pi.single i 1, by simp⟩)

/-- The `B`-span of the standard basis vectors is the standard lattice. -/
theorem toSubmodule_standard_eq_span [DecidableEq ι] :
    (standard B K ι).toSubmodule = Submodule.span B (Set.range fun i ↦ Pi.single i (1 : K)) := by
  rw [toSubmodule_standard, LinearMap.range_eq_map, ← (Pi.basisFun B ι).span_eq,
    Submodule.map_span, ← Set.range_comp]
  congr
  ext i j
  by_cases h : j = i <;> simp [h]

variable (K ι) in
/-- When `B = K`, the standard lattice is the whole space. -/
@[simp]
theorem toSubmodule_standard_self : (standard K K ι).toSubmodule = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_standard.mpr fun i ↦ ⟨x i, rfl⟩

end Standard

section Map

variable {W : Type*} [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower B K W]

/-- The image of a lattice under a `K`-linear equivalence. -/
noncomputable def map (e : V ≃ₗ[K] W) (Λ : ProjectiveLattice B K V) : ProjectiveLattice B K W where
  toSubmodule := Λ.toSubmodule.map (e.restrictScalars B : V →ₗ[B] W)
  fg := Λ.fg.map _
  projective := Module.Projective.of_equiv (Λ.toSubmodule.equivMapOfInjective _
    (e.restrictScalars B).injective)
  span_eq_top := by simp [Submodule.map_coe]

@[simp]
theorem toSubmodule_map (e : V ≃ₗ[K] W) (Λ : ProjectiveLattice B K V) :
    (Λ.map e).toSubmodule = Λ.toSubmodule.map (e.restrictScalars B : V →ₗ[B] W) :=
  (rfl)

@[simp]
theorem mem_map {e : V ≃ₗ[K] W} {Λ : ProjectiveLattice B K V} {y : W} :
    y ∈ Λ.map e ↔ e.symm y ∈ Λ := by
  rw [← mem_toSubmodule, toSubmodule_map, Submodule.mem_map_equiv]
  simp

@[simp]
theorem map_refl (Λ : ProjectiveLattice B K V) : Λ.map (LinearEquiv.refl K V) = Λ :=
  ext fun _ ↦ by simp

/-- Taking images under a linear equivalence preserves and reflects inclusions of lattices. -/
@[simp]
theorem map_le_map_iff (e : V ≃ₗ[K] W) {Λ Λ' : ProjectiveLattice B K V} :
    Λ.map e ≤ Λ'.map e ↔ Λ ≤ Λ' :=
  ⟨fun h x hx ↦ by simpa using h (mem_map.mpr (by simpa using hx) : e x ∈ Λ.map e),
    fun h _ hy ↦ mem_map.mpr (h (mem_map.mp hy))⟩

theorem map_trans {U : Type*} [AddCommGroup U] [Module B U] [Module K U] [IsScalarTower B K U]
    (e : V ≃ₗ[K] W) (f : W ≃ₗ[K] U) (Λ : ProjectiveLattice B K V) :
    Λ.map (e.trans f) = (Λ.map e).map f :=
  ext fun _ ↦ by simp

/-- The group of `K`-linear automorphisms of `V` acts on lattices in `V` by taking images. -/
noncomputable instance : MulAction (V ≃ₗ[K] V) (ProjectiveLattice B K V) where
  smul e Λ := Λ.map e
  one_smul := map_refl
  mul_smul e f Λ := map_trans f e Λ

theorem smul_def (e : V ≃ₗ[K] V) (Λ : ProjectiveLattice B K V) : e • Λ = Λ.map e :=
  rfl

@[simp]
theorem mem_smul {e : V ≃ₗ[K] V} {Λ : ProjectiveLattice B K V} {y : V} :
    y ∈ e • Λ ↔ e.symm y ∈ Λ :=
  mem_map

end Map

section Localization

/-- When `K` is a localization of `B`, every finite projective lattice is a full lattice. -/
theorem isFullLattice (S : Submonoid B) [IsLocalization S K] (Λ : ProjectiveLattice B K V) :
    Λ.toSubmodule.IsFullLattice K where
  fg := Λ.fg
  linearIndepOn _ _ h := h.localization (Rₛ := K) S
  span_eq_top := Λ.span_eq_top

/-- **Commensurability.** When `K` is a localization of `B` at `S`, a single element of `S`
multiplies a lattice into any other lattice. For `ι → K` and the standard lattice this bounds the
denominators of a lattice, and the poles of the standard lattice with respect to it. -/
theorem exists_smul_mem (S : Submonoid B) [IsLocalization S K] (Λ Λ' : ProjectiveLattice B K V) :
    ∃ s ∈ S, ∀ x ∈ Λ, s • x ∈ Λ' :=
  Λ.fg.exists_smul_mem_of_le_span (F := K) S (M := Λ'.toSubmodule) (by simp)

end Localization

section IsBoundedBy

variable {ι : Type*} [Finite ι] [FaithfulSMul B K]

/-- A lattice `Λ` in `ι → K` is *bounded by* `s : B` when `s` multiplies the standard lattice
into `Λ` and `Λ` into the standard lattice. When `s` is invertible in `K`, this says
`s • B^ι ⊆ Λ ⊆ s⁻¹ • B^ι`; for `s = p ^ N` these are the two pole bounds of order `N`. -/
def IsBoundedBy (s : B) (Λ : ProjectiveLattice B K (ι → K)) : Prop :=
  (∀ v ∈ standard B K ι, s • v ∈ Λ) ∧ ∀ v ∈ Λ, s • v ∈ standard B K ι

theorem isBoundedBy_iff {s : B} {Λ : ProjectiveLattice B K (ι → K)} :
    Λ.IsBoundedBy s ↔ (∀ v ∈ standard B K ι, s • v ∈ Λ) ∧ ∀ v ∈ Λ, s • v ∈ standard B K ι :=
  Iff.rfl

/-- A bound `s` remains a bound after multiplying it by any `t`. -/
theorem IsBoundedBy.mul_left {s : B} {Λ : ProjectiveLattice B K (ι → K)} (h : Λ.IsBoundedBy s)
    (t : B) : Λ.IsBoundedBy (t * s) :=
  ⟨fun v hv ↦ mul_smul t s v ▸ SMulMemClass.smul_mem t (h.1 v hv),
    fun v hv ↦ mul_smul t s v ▸ SMulMemClass.smul_mem t (h.2 v hv)⟩

/-- The standard lattice is the only lattice bounded by `1`. -/
@[simp]
theorem isBoundedBy_one_iff {Λ : ProjectiveLattice B K (ι → K)} :
    Λ.IsBoundedBy 1 ↔ Λ = standard B K ι := by
  simp only [isBoundedBy_iff, one_smul]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, by rintro rfl; exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩⟩

/-- When `K` is a localization of `B` at `S`, every lattice in `ι → K` is bounded by an element
of `S`. -/
theorem exists_isBoundedBy (S : Submonoid B) [IsLocalization S K]
    (Λ : ProjectiveLattice B K (ι → K)) : ∃ s ∈ S, Λ.IsBoundedBy s := by
  obtain ⟨s, hs, h₁⟩ := exists_smul_mem S (standard B K ι) Λ
  obtain ⟨t, ht, h₂⟩ := exists_smul_mem S Λ (standard B K ι)
  exact ⟨t * s, mul_mem ht hs, fun v hv ↦ mul_smul t s v ▸ SMulMemClass.smul_mem t (h₁ v hv),
    fun v hv ↦ mul_comm s t ▸ mul_smul s t v ▸ SMulMemClass.smul_mem s (h₂ v hv)⟩

end IsBoundedBy

section BaseChange

open TensorProduct

variable {B' K' V' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
variable [AddCommGroup V'] [Module B' V'] [Module K' V'] [IsScalarTower B' K' V']
variable [Algebra B B'] [Algebra K K'] [Algebra B K'] [IsScalarTower B K K']
  [IsScalarTower B B' K']
variable [Module B V'] [Module K V'] [IsScalarTower K K' V'] [IsScalarTower B K V']
  [IsScalarTower B B' V'] [IsScalarTower B K' V']

/-- The `B'`-linear map `B' ⊗[B] Λ → V'` induced by a `K`-linear map `f : V → V'`; its image is
the base change of `Λ` along `f`. -/
noncomputable def baseChangeMap (f : V →ₗ[K] V') (Λ : ProjectiveLattice B K V) :
    B' ⊗[B] Λ.toSubmodule →ₗ[B'] V' :=
  ((f.restrictScalars B) ∘ₗ Λ.toSubmodule.subtype).liftBaseChange B'

@[simp]
theorem baseChangeMap_tmul (f : V →ₗ[K] V') (Λ : ProjectiveLattice B K V) (b : B')
    (x : Λ.toSubmodule) : baseChangeMap f Λ (b ⊗ₜ x) = b • f x :=
  (rfl)

theorem range_baseChangeMap (f : V →ₗ[K] V') (Λ : ProjectiveLattice B K V) :
    LinearMap.range (baseChangeMap (B' := B') f Λ) = Submodule.span B' (f '' Λ) := by
  simp [baseChangeMap, LinearMap.range_liftBaseChange, LinearMap.range_comp, Submodule.map_coe]

variable (S : Submonoid B) [IsLocalization S K]
  [IsLocalization (Algebra.algebraMapSubmonoid B' S) K']
include S

/-- If `K` is a localization of `B` at `S`, `K'` the corresponding localization of `B'`, and
`V'` the base change of `V` along `K → K'`, then `B' ⊗[B] Λ → V'` is a localization at the image
of `S`. -/
theorem isLocalizedModule_baseChangeMap {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    (Λ : ProjectiveLattice B K V) :
    IsLocalizedModule (Algebra.algebraMapSubmonoid B' S) (baseChangeMap f Λ) := by
  rw [isLocalizedModule_iff_isBaseChange (Algebra.algebraMapSubmonoid B' S) K']
  refine (TensorProduct.isBaseChange B Λ.toSubmodule B').of_comp ?_
  have h :=
    ((isLocalizedModule_iff_isBaseChange S K _).mp
      (Λ.toSubmodule.isLocalizedModule_subtype_of_span_eq_top S Λ.span_eq_top)).comp hf
  convert h using 1
  ext
  simp

variable [FaithfulSMul B' K']

/-- If moreover `B' → K'` is injective, then `B' ⊗[B] Λ → V'` is injective. -/
theorem baseChangeMap_injective {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    (Λ : ProjectiveLattice B K V) : Function.Injective (baseChangeMap (B' := B') f Λ) := by
  have := Λ.isLocalizedModule_baseChangeMap (B' := B') S hf
  refine (IsLocalizedModule.injective_iff_isRegular (Algebra.algebraMapSubmonoid B' S) _).mpr
    fun c ↦ ?_
  have hc0 : (c : B') ∈ nonZeroDivisors B' :=
    mem_nonZeroDivisors_of_injective (FaithfulSMul.algebraMap_injective B' K')
      (IsLocalization.map_units K' c).mem_nonZeroDivisors
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B' ⊗[B] Λ.toSubmodule) hc0

variable (B') in
/-- The *base change* of a lattice along a base change `f : V → V'` of `K`-modules to `K'`, where
`K'` is the localization of `B'` at the image of `S`: the `B'`-span of the image of the lattice.
It is isomorphic to `B' ⊗[B] Λ` (`TauCeti.ProjectiveLattice.baseChangeEquiv`). -/
noncomputable def baseChange {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    (Λ : ProjectiveLattice B K V) : ProjectiveLattice B' K' V' where
  toSubmodule := Submodule.span B' (f '' Λ)
  fg := by
    rw [← range_baseChangeMap, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  projective := by
    rw [← range_baseChangeMap]
    exact Module.Projective.of_equiv
      (LinearEquiv.ofInjective _ (Λ.baseChangeMap_injective (B' := B') S hf))
  span_eq_top := by
    have := Λ.isLocalizedModule_baseChangeMap (B' := B') S hf
    rw [← range_baseChangeMap, LinearMap.coe_range, ← Set.image_univ]
    exact span_eq_top_of_isLocalizedModule K' (Algebra.algebraMapSubmonoid B' S)
      (baseChangeMap f Λ) Submodule.span_univ

@[simp]
theorem toSubmodule_baseChange {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    (Λ : ProjectiveLattice B K V) :
    (Λ.baseChange B' S hf).toSubmodule = Submodule.span B' (f '' Λ) :=
  (rfl)

theorem apply_mem_baseChange {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {Λ : ProjectiveLattice B K V} {x : V} (hx : x ∈ Λ) : f x ∈ Λ.baseChange B' S hf :=
  Submodule.subset_span ⟨x, hx, rfl⟩

variable (B') in
/-- The base change of a lattice `Λ` is isomorphic to the scalar extension `B' ⊗[B] Λ`. -/
noncomputable def baseChangeEquiv {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    (Λ : ProjectiveLattice B K V) :
    B' ⊗[B] Λ.toSubmodule ≃ₗ[B'] (Λ.baseChange B' S hf).toSubmodule :=
  (LinearEquiv.ofInjective _ (Λ.baseChangeMap_injective (B' := B') S hf)).trans
    (LinearEquiv.ofEq _ _ ((range_baseChangeMap f Λ).trans (toSubmodule_baseChange S hf Λ).symm))

@[simp]
theorem baseChangeEquiv_tmul {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    (Λ : ProjectiveLattice B K V) (b : B') (x : Λ.toSubmodule) :
    (Λ.baseChangeEquiv B' S hf (b ⊗ₜ x) : V') = b • f x := by
  simp [baseChangeEquiv]

/-- The base change of the standard lattice in `ι → K` along the coordinatewise map
`ι → K → ι → K'` is the standard lattice in `ι → K'`. -/
theorem baseChange_standard [FaithfulSMul B K] (ι : Type*) [Finite ι] :
    (standard B K ι).baseChange B' S (.finitePow ι (.linearMap K K')) =
      standard B' K' ι := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm ?_ ?_
  · rw [← toSubmodule_le_toSubmodule, toSubmodule_baseChange, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    refine mem_standard.mpr fun i ↦ ?_
    obtain ⟨b, hb⟩ := mem_standard.mp hy i
    exact ⟨algebraMap B B' b, by simp [← hb, ← IsScalarTower.algebraMap_apply]⟩
  · intro x hx
    choose y hy using mem_standard.mp hx
    have hx : x = ∑ i, y i • Pi.single i (1 : K') := by
      ext j
      simp [hy, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
    rw [hx]
    refine sum_mem fun i _ ↦ SMulMemClass.smul_mem _ ?_
    simpa using apply_mem_baseChange S (.finitePow ι (.linearMap K K'))
      (single_one_mem_standard (B := B) i)

/-- Base change of lattices preserves inclusions. -/
@[gcongr]
theorem baseChange_mono {f : V →ₗ[K] V'} (hf : IsBaseChange K' f) {Λ Λ' : ProjectiveLattice B K V}
    (h : Λ ≤ Λ') : Λ.baseChange B' S hf ≤ Λ'.baseChange B' S hf := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_baseChange, toSubmodule_baseChange]
  exact Submodule.span_mono (Set.image_mono h)

/-- If `s` multiplies every vector of `Λ` into `Λ'`, then its image in `B'` multiplies the base
change of `Λ` into that of `Λ'`. For `s` a power of a uniformizer this says that base change
preserves pole bounds. -/
theorem smul_mem_baseChange {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {Λ Λ' : ProjectiveLattice B K V} {s : B} (h : ∀ v ∈ Λ, s • v ∈ Λ') {w : V'}
    (hw : w ∈ Λ.baseChange B' S hf) : algebraMap B B' s • w ∈ Λ'.baseChange B' S hf := by
  have hle : (Λ.baseChange B' S hf).toSubmodule ≤
      (Λ'.baseChange B' S hf).toSubmodule.comap (algebraMap B B' s • LinearMap.id) := by
    rw [toSubmodule_baseChange, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have := apply_mem_baseChange (B' := B') S hf (h v hv)
    rw [LinearMap.map_smul_of_tower, ← algebraMap_smul B'] at this
    simpa only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      mem_toSubmodule]
  exact hle hw

/-- Base change preserves bounds: if `Λ` is bounded by `s`, its base change is bounded by the
image of `s` in `B'`. -/
theorem IsBoundedBy.baseChange [FaithfulSMul B K] {ι : Type*} [Finite ι] {s : B}
    {Λ : ProjectiveLattice B K (ι → K)} (h : Λ.IsBoundedBy s) :
    (Λ.baseChange B' S (.finitePow ι (.linearMap K K'))).IsBoundedBy (algebraMap B B' s) := by
  rw [isBoundedBy_iff] at h ⊢
  rw [← baseChange_standard (K := K) S ι]
  exact ⟨fun _ hv ↦ smul_mem_baseChange S _ h.1 hv, fun _ hv ↦ smul_mem_baseChange S _ h.2 hv⟩

section Map

variable {W W' : Type*} [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower B K W]
  [AddCommGroup W'] [Module B' W'] [Module K' W'] [IsScalarTower B' K' W'] [Module B W']
  [Module K W'] [IsScalarTower K K' W'] [IsScalarTower B K W'] [IsScalarTower B B' W']
  [IsScalarTower B K' W']

/-- Base change of lattices commutes with linear equivalences: if `e : V ≃ W` and
`e' : V' ≃ W'` are compatible with the base changes `f : V → V'` and `g : W → W'`, then the base
change of the image of `Λ` under `e` is the image under `e'` of the base change of `Λ`. -/
theorem baseChange_map {f : V →ₗ[K] V'} (hf : IsBaseChange K' f) {g : W →ₗ[K] W'}
    (hg : IsBaseChange K' g) (e : V ≃ₗ[K] W) (e' : V' ≃ₗ[K'] W')
    (he : ∀ v, g (e v) = e' (f v)) (Λ : ProjectiveLattice B K V) :
    (Λ.map e).baseChange B' S hg = (Λ.baseChange B' S hf).map e' := by
  rw [← toSubmodule_inj, toSubmodule_map, toSubmodule_baseChange, toSubmodule_baseChange,
    Submodule.map_span]
  -- Both sides are spanned by the image of `Λ`, under `g ∘ e = e' ∘ f`.
  congr 1
  ext
  simp [e.surjective.exists, he]

end Map

/-- **Base changes of lattices are cofinal.** If `V` contains a lattice `Λ`, then every lattice in
the base change `V'` of `V` is contained in the base change of a lattice in `V`, namely of `s⁻¹ • Λ`
for some `s ∈ S`. -/
theorem exists_le_baseChange {f : V →ₗ[K] V'} (hf : IsBaseChange K' f) (Λ : ProjectiveLattice B K V)
    (Λ' : ProjectiveLattice B' K' V') :
    ∃ Λ₁ : ProjectiveLattice B K V, Λ' ≤ Λ₁.baseChange B' S hf := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ :=
    exists_smul_mem (Algebra.algebraMapSubmonoid B' S) Λ' (Λ.baseChange B' S hf)
  obtain ⟨c, hc⟩ := IsLocalization.map_units K (⟨s, hs⟩ : S)
  let e : V ≃ₗ[K] V := .smulOfUnit c
  let e' : V' ≃ₗ[K'] V' := .smulOfUnit (Units.map (algebraMap K K').toMonoidHom c)
  -- Both equivalences are multiplication by `s`.
  have he (v : V) : e v = (c : K) • v := rfl
  have he' (w : V') : e' w = algebraMap K K' c • w := rfl
  have hee' (v : V) : f (e.symm v) = e'.symm (f v) := by
    rw [LinearEquiv.eq_symm_apply, he', algebraMap_smul, ← map_smul, ← he, e.apply_symm_apply]
  refine ⟨Λ.map e.symm, fun w hw ↦ ?_⟩
  rw [baseChange_map S hf hf e.symm e'.symm hee', mem_map, LinearEquiv.symm_symm, he', hc,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B B' K', algebraMap_smul]
  exact h w hw

end BaseChange

section GeneralLinearGroup

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The general linear group `GL ι K` acts on lattices in `ι → K`: a matrix `g` sends `Λ` to its
image under multiplication by `g`. -/
noncomputable instance : MulAction (GL ι K) (ProjectiveLattice B K (ι → K)) :=
  MulAction.compHom _ ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)).toMonoidHom.comp
    GeneralLinearGroup.toLin.toMonoidHom)

/-- The action of `g ∈ GL ι K` on lattices is the action of the linear equivalence of `g`. -/
theorem GL_smul_def (g : GL ι K) (Λ : ProjectiveLattice B K (ι → K)) :
    g • Λ = Λ.map (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)
      (GeneralLinearGroup.toLin g)) :=
  rfl

@[simp]
theorem mem_GL_smul {g : GL ι K} {Λ : ProjectiveLattice B K (ι → K)} {y : ι → K} :
    y ∈ g • Λ ↔ (↑g⁻¹ : Matrix ι ι K) *ᵥ y ∈ Λ :=
  mem_map

/-- An invertible matrix fixes a lattice exactly when it and its inverse map vectors of the lattice
to vectors of the lattice. -/
theorem GL_smul_eq_self_iff {g : GL ι K} {Λ : ProjectiveLattice B K (ι → K)} :
    g • Λ = Λ ↔ ∀ y, (g : Matrix ι ι K) *ᵥ y ∈ Λ ↔ y ∈ Λ := by
  rw [← eq_inv_smul_iff, SetLike.ext_iff]
  refine forall_congr' fun y ↦ ?_
  rw [mem_GL_smul, inv_inv]
  exact Iff.comm

@[simp]
theorem toSubmodule_GL_smul (g : GL ι K) (Λ : ProjectiveLattice B K (ι → K)) :
    (g • Λ).toSubmodule = Λ.toSubmodule.map ((g : Matrix ι ι K).mulVecLin.restrictScalars B) :=
  (rfl)

/-- The underlying set of a translated lattice is its image under matrix multiplication. -/
theorem coe_GL_smul (g : GL ι K) (Λ : ProjectiveLattice B K (ι → K)) :
    (↑(g • Λ) : Set (ι → K)) = ((g : Matrix ι ι K) *ᵥ ·) '' (Λ : Set (ι → K)) := by
  rw [← coe_toSubmodule, toSubmodule_GL_smul, Submodule.map_coe, LinearMap.coe_restrictScalars,
    Matrix.coe_mulVecLin, coe_toSubmodule]

/-- The action of `GL ι K` on lattices preserves inclusions. -/
@[simp]
protected theorem smul_le_smul_iff (g : GL ι K) {Λ Λ' : ProjectiveLattice B K (ι → K)} :
    g • Λ ≤ g • Λ' ↔ Λ ≤ Λ' :=
  map_le_map_iff _

open scoped Pointwise in
/-- For a natural number `m`, the submodule underlying the lattice `ξ^m Λ` is the pointwise multiple
`ξ ^ m • Λ`. -/
theorem toSubmodule_scalar_smul {ξ : B} (m : ℕ) (hξ : IsUnit (algebraMap B K ξ))
    (Λ : ProjectiveLattice B K (ι → K)) :
    (GeneralLinearGroup.scalar ι (hξ.unit ^ (m : ℤ)) • Λ).toSubmodule =
      ξ ^ m • Λ.toSubmodule := by
  rw [toSubmodule_GL_smul, Submodule.pointwise_smul_def]
  congr 1
  ext v i
  simp [Algebra.smul_def, diagonal_pow, mulVec_diagonal]

/-- For a natural number `m`, the lattice `ξ^m Λ` lies in a lattice `Λ'` exactly when `ξ ^ m`
multiplies `Λ` into `Λ'`. -/
theorem scalar_smul_le_iff {ξ : B} (m : ℕ) (hξ : IsUnit (algebraMap B K ξ))
    {Λ Λ' : ProjectiveLattice B K (ι → K)} :
    GeneralLinearGroup.scalar ι (hξ.unit ^ (m : ℤ)) • Λ ≤ Λ' ↔ ∀ v ∈ Λ, ξ ^ m • v ∈ Λ' := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_scalar_smul, Submodule.pointwise_smul_def,
    Submodule.map_le_iff_le_comap]
  simp [IsMemLE.le_iff_mem_imp_mem]

variable [FaithfulSMul B K]

omit [DecidableEq ι] in
/-- A rectangular matrix carries the standard lattice into the standard lattice precisely
when all its entries come from the base ring. -/
theorem mapsTo_mulVec_standard_iff {κ : Type*} [Finite κ] {M : Matrix κ ι K} :
    Set.MapsTo (M *ᵥ ·) (standard B K ι) (standard B K κ) ↔
      ∃ A : Matrix κ ι B, A.map (algebraMap B K) = M := by
  classical
  constructor
  · intro hM
    choose A hA using fun i j ↦ mem_standard.mp (hM (single_one_mem_standard (B := B) j)) i
    exact ⟨Matrix.of A, Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.of_apply]; simpa [mulVec_single_one] using hA i j⟩
  rintro ⟨A, rfl⟩ y hy
  choose x hx using mem_standard.mp hy
  obtain rfl : (algebraMap B K ∘ x) = y := funext hx
  exact mem_standard.mpr fun i ↦ ⟨_, RingHom.map_mulVec _ A x i⟩

/-- A square matrix taking the standard lattice onto itself already descends to an
invertible matrix over the base ring. No invertibility over the ambient ring is assumed. -/
theorem image_mulVec_standard_eq_iff {M : Matrix ι ι K} :
    (M *ᵥ ·) '' (standard B K ι : Set (ι → K)) = standard B K ι ↔
      ∃ A : GL ι B, (A : Matrix ι ι B).map (algebraMap B K) = M := by
  rw [Set.image_eq_iff_surjOn_mapsTo]
  constructor
  · rintro ⟨hs, hm⟩
    obtain ⟨A, rfl⟩ := mapsTo_mulVec_standard_iff.mp hm
    suffices h : IsUnit A from ⟨h.unit, by rw [h.unit_spec]⟩
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    obtain ⟨v, hv, he⟩ := hs (show algebraMap B K ∘ y ∈ standard B K ι from
      mem_standard.mpr fun i ↦ ⟨y i, rfl⟩)
    choose x hx using mem_standard.mp hv
    obtain rfl : (algebraMap B K ∘ x) = v := funext hx
    refine ⟨x, funext fun i ↦ FaithfulSMul.algebraMap_injective B K ?_⟩
    exact (RingHom.map_mulVec _ A x i).trans (congrFun he i)
  rintro ⟨A, rfl⟩
  refine ⟨?_, mapsTo_mulVec_standard_iff.mpr ⟨A, rfl⟩⟩
  intro y hy
  choose v hv using mem_standard.mp hy
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr A.isUnit v
  refine ⟨algebraMap B K ∘ x, mem_standard.mpr fun i ↦ ⟨x i, rfl⟩, ?_⟩
  ext i
  dsimp only
  rw [← RingHom.map_mulVec, hx]
  exact hv i

/-- The lattice `g • B^ι` is contained in the standard lattice `B^ι` exactly when `g` is the image
of a matrix over `B`. -/
theorem smul_standard_le_standard_iff {g : GL ι K} :
    g • standard B K ι ≤ standard B K ι ↔ ∃ A : Matrix ι ι B, A.map (algebraMap B K) = g := by
  rw [← mapsTo_mulVec_standard_iff, Set.mapsTo_iff_image_subset, ← coe_GL_smul,
    SetLike.coe_subset_coe]

/-- The image of `GL ι B` in `GL ι K` fixes the standard lattice. -/
@[simp]
theorem map_smul_standard (A : GL ι B) :
    GeneralLinearGroup.map (algebraMap B K) A • standard B K ι = standard B K ι := by
  apply SetLike.coe_injective
  rw [coe_GL_smul, image_mulVec_standard_eq_iff]
  exact ⟨A, by ext; simp⟩

/-- **The stabilizer of the standard lattice.** If `B → K` is injective, the elements of `GL ι K`
fixing the standard lattice are exactly those of `GL ι B`. -/
theorem stabilizer_standard :
    MulAction.stabilizer (GL ι K) (standard B K ι) =
      (GeneralLinearGroup.map (algebraMap B K)).range := by
  ext g
  rw [MulAction.mem_stabilizer_iff, ← SetLike.coe_set_eq, coe_GL_smul,
    image_mulVec_standard_eq_iff, MonoidHom.mem_range]
  exact exists_congr fun A ↦ by simp [← Units.val_inj]

/-- The image of the standard lattice under `g ∈ GL ι K` depends only on the left coset of `g`
modulo the image of `GL ι B`. -/
@[simp]
theorem mul_map_smul_standard (g : GL ι K) (A : GL ι B) :
    (g * GeneralLinearGroup.map (algebraMap B K) A) • standard B K ι = g • standard B K ι := by
  rw [mul_smul, map_smul_standard]

/-- If `B → K` is injective, two elements of `GL ι K` send the standard lattice to the same
lattice exactly when they lie in the same left coset of the image of `GL ι B`. -/
theorem smul_standard_eq_smul_standard_iff {g g' : GL ι K} :
    g • standard B K ι = g' • standard B K ι ↔
      g⁻¹ * g' ∈ (GeneralLinearGroup.map (algebraMap B K)).range := by
  rw [← stabilizer_standard, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- **Stabilizers of free lattices.** If `B → K` is injective, `g ∈ GL ι K` stabilizes the lattice
`h • B^ι` exactly when its matrix `h⁻¹ * g * h` in the basis given by the columns of `h` lies in the
image of `GL ι B`. -/
theorem smul_smul_standard_eq_iff {g h : GL ι K} :
    g • h • standard B K ι = h • standard B K ι ↔
      h⁻¹ * g * h ∈ (GeneralLinearGroup.map (algebraMap B K)).range := by
  rw [← stabilizer_standard, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

/-- If `g, g' ∈ GL ι K` are the images of matrices `A, A'` over `B`, the lattices `g • B^ι` and
`g' • B^ι` agree exactly when `A * γ = A'` for some `γ ∈ GL ι B`. -/
theorem smul_standard_eq_smul_standard_iff_exists_mul_eq {A A' : Matrix ι ι B} {g g' : GL ι K}
    (hA : A.map (algebraMap B K) = g) (hA' : A'.map (algebraMap B K) = g') :
    g • standard B K ι = g' • standard B K ι ↔ ∃ γ : GL ι B, A * γ = A' := by
  rw [smul_standard_eq_smul_standard_iff, MonoidHom.mem_range]
  refine exists_congr fun γ ↦ ?_
  rw [eq_inv_mul_iff_mul_eq, Units.ext_iff, Units.val_mul, ← hA, ← hA',
    GeneralLinearGroup.val_map_apply, ← Matrix.map_mul,
    (Matrix.map_injective (FaithfulSMul.algebraMap_injective B K)).eq_iff]

/-- The `B`-linear equivalence from `ι → B` to the lattice `g • standard B K ι` given by an
invertible matrix `g` over `K`. -/
noncomputable def piEquivGLSmulStandard (g : GL ι K) :
    (ι → B) ≃ₗ[B] (g • standard B K ι).toSubmodule :=
  (LinearEquiv.ofInjective (((g : Matrix ι ι K).mulVecLin.restrictScalars B) ∘ₗ
      (Algebra.linearMap B K).compLeft ι)
    ((mulVec_injective_of_isUnit g.isUnit).comp
      (FaithfulSMul.algebraMap_injective B K).comp_left)).trans
    (LinearEquiv.ofEq _ _ (by rw [toSubmodule_GL_smul, toSubmodule_standard, LinearMap.range_comp]))

/-- The equivalence `piEquivGLSmulStandard g` is multiplication by `g`. -/
@[simp]
theorem coe_piEquivGLSmulStandard (g : GL ι K) (v : ι → B) :
    (piEquivGLSmulStandard g v : ι → K) = (g : Matrix ι ι K) *ᵥ (algebraMap B K ∘ v) :=
  (rfl)

variable (S : Submonoid B) [IsLocalization S K]
include S

/-- **Free lattices form one orbit.** When `K` is a localization of `B` and `B → K` is injective,
a lattice in `ι → K` is the image of the standard lattice under some element of `GL ι K` exactly
when it is free over `B`. -/
theorem exists_GL_smul_standard_eq_iff (Λ : ProjectiveLattice B K (ι → K)) :
    (∃ g : GL ι K, g • standard B K ι = Λ) ↔ Module.Free B Λ.toSubmodule := by
  constructor
  · rintro ⟨g, rfl⟩
    exact Module.Free.of_equiv (piEquivGLSmulStandard g)
  · intro hfree
    rcases subsingleton_or_nontrivial K with hK | hK
    · exact ⟨1, Subsingleton.elim _ _⟩
    -- A `B`-basis of `Λ` extends to a `K`-basis of `ι → K`; send the standard basis to it.
    have := Λ.isFullLattice S
    let b := (Module.Free.chooseBasis B Λ.toSubmodule).extendOfIsFullLattice K
    let e := b.indexEquiv (Pi.basisFun K ι)
    let f := (Pi.basisFun K ι).equiv (b.reindex e) (Equiv.refl ι)
    refine ⟨GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv K _).symm f), ?_⟩
    rw [GL_smul_def, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    refine toSubmodule_injective ?_
    have hf : (⇑(f.restrictScalars B : (ι → K) →ₗ[B] ι → K) ∘ fun i ↦ Pi.single i (1 : K)) =
        b ∘ e.symm := funext fun i ↦ by
      simpa [f] using (Pi.basisFun K ι).equiv_apply i (b.reindex e) (Equiv.refl ι)
    rw [toSubmodule_map, toSubmodule_standard_eq_span, Submodule.map_span, ← Set.range_comp, hf,
      e.symm.surjective.range_comp, Module.Basis.span_range_extendOfIsFullLattice]

/-- **The free lattices are the cosets.** When `K` is a localization of `B` and `B → K` is
injective, `g ↦ g • standard` identifies the left cosets of the image of `GL ι B` in `GL ι K` with
the lattices in `ι → K` that are free over `B`. -/
noncomputable def quotientEquivFree :
    GL ι K ⧸ (GeneralLinearGroup.map (algebraMap B K)).range ≃
      {Λ : ProjectiveLattice B K (ι → K) // Module.Free B Λ.toSubmodule} :=
  (Subgroup.quotientEquivOfEq (stabilizer_standard (B := B) (K := K) (ι := ι)).symm).trans
    ((MulAction.orbitEquivQuotientStabilizer _ (standard B K ι)).symm.trans
      (Equiv.subtypeEquivRight fun Λ ↦ exists_GL_smul_standard_eq_iff S Λ))

/-- The free lattice of the coset of `g` is `g • standard`. -/
@[simp]
theorem coe_quotientEquivFree_mk (g : GL ι K) :
    (quotientEquivFree S (g : GL ι K ⧸ (GeneralLinearGroup.map (algebraMap B K)).range) :
      ProjectiveLattice B K (ι → K)) = g • standard B K ι :=
  MulAction.orbitEquivQuotientStabilizer_symm_apply _ _ g

/-- **Transitivity on lattices over a local ring.** When `B` is local, `K` a localization of `B`
and `B → K` injective, every lattice in `ι → K` is the image of the standard lattice under some
element of `GL ι K`. -/
theorem exists_GL_smul_standard_eq [IsLocalRing B] (Λ : ProjectiveLattice B K (ι → K)) :
    ∃ g : GL ι K, g • standard B K ι = Λ :=
  (exists_GL_smul_standard_eq_iff S Λ).mpr Module.free_of_flat_of_isLocalRing

/-- When `B` is local, `K` a localization of `B` and `B → K` injective, `GL ι K` acts
transitively on the lattices in `ι → K`. -/
theorem isPretransitive [IsLocalRing B] :
    MulAction.IsPretransitive (GL ι K) (ProjectiveLattice B K (ι → K)) where
  exists_smul_eq Λ Λ' := by
    obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq S Λ
    obtain ⟨g', rfl⟩ := exists_GL_smul_standard_eq S Λ'
    exact ⟨g' * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

end GeneralLinearGroup

section BaseChangeGeneralLinearGroup

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {B' K' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
variable [Algebra B B'] [Algebra K K'] [Algebra B K'] [IsScalarTower B K K']
  [IsScalarTower B B' K']
variable (S : Submonoid B) [IsLocalization S K]
  [IsLocalization (Algebra.algebraMapSubmonoid B' S) K'] [FaithfulSMul B' K']

/-- Base change of lattices in `ι → K` along `K → K'` commutes with the action of the general
linear group: the base change of `g • Λ` is the image of `g` in `GL ι K'` applied to the base
change of `Λ`. -/
theorem baseChange_GL_smul (g : GL ι K) (Λ : ProjectiveLattice B K (ι → K)) :
    (g • Λ).baseChange B' S (.finitePow ι (.linearMap K K')) =
      GeneralLinearGroup.map (algebraMap K K') g •
        Λ.baseChange B' S (.finitePow ι (.linearMap K K')) := by
  rw [GL_smul_def, GL_smul_def]
  refine baseChange_map S _ _ _ _ (fun v ↦ ?_) Λ
  ext i
  exact RingHom.map_mulVec _ _ _ _

end BaseChangeGeneralLinearGroup

end ProjectiveLattice

end TauCeti

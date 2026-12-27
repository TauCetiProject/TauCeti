/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RepresentationTheory.NormInvariants

/-!
# Torsion of the coinvariants relative to a sublattice

Let `ρ` be a representation of a finite group `G` on a `k`-module `V`, let `W` be a submodule of
`V`, and let `I W` be the span of the elements `ρ g w - w` with `w` in `W`. If `V` is
torsion-free, `|G|` is regular in `k`, and a regular element of `k` multiplies `V` into `W`, then
the torsion of `V ⧸ I W` consists of the classes of the elements of norm zero.

For lattices `Y ⊆ Y'` of finite index with an action of `G`, this is Kaletha, *Rigid inner forms
of real and p-adic groups*, Fact 4.1: the group `Ȳ_{+,tor}` of a torus `S` with a finite central
subgroup `Z` is the torsion of `Y' ⧸ I Y`, where `Y = X_*(S)` and `Y' = X_*(S ⧸ Z)`. It is
`Submodule.torsion ℤ (V ⧸ ρ.augmentationSpan W)` in the notation of this file.

## Main definitions

* `Representation.augmentationSpan`: the submodule `I W`.
* `Representation.torsionAugmentationMap`: the map that a morphism of pairs induces on the torsion.
* `Representation.kerNormQuotientEquivTorsion`: the kernel of the norm modulo `I W` is the torsion
  of `V ⧸ I W`.

## Main results

* `Representation.torsion_quotient_augmentationSpan_eq`: the torsion of `V ⧸ I W` is the image of
  the kernel of the norm.
* `Representation.finite_torsion_quotient_augmentationSpan`: over `ℤ` this torsion is finite if `V`
  is finitely generated.

For `W = V` the quotient is the module of coinvariants (`Representation.augmentationSpan_top`),
and its torsion is Tate cohomology in degree `-1`
(`TauCeti.TateCohomology.HNegOneIsoTorsion`).
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (W : Submodule k V)

/-- The span of the elements `ρ g w - w` for `g` in `G` and `w` in the submodule `W`. It is the
augmentation ideal times `W` when `W` is stable under `G`. -/
def augmentationSpan : Submodule k V :=
  ⨆ g, W.map (ρ g - LinearMap.id)

variable {ρ W} in
/-- The generators of `augmentationSpan`. -/
theorem sub_mem_augmentationSpan (g : G) {w : V} (hw : w ∈ W) :
    ρ g w - w ∈ ρ.augmentationSpan W :=
  Submodule.mem_iSup_of_mem g ⟨w, hw, rfl⟩

variable {ρ W} in
/-- `augmentationSpan ρ W` lies in a submodule exactly when all its generators do. -/
theorem augmentationSpan_le_iff {U : Submodule k V} :
    ρ.augmentationSpan W ≤ U ↔ ∀ g, ∀ w ∈ W, ρ g w - w ∈ U := by
  simp only [augmentationSpan, iSup_le_iff, Submodule.map_le_iff_le_comap]
  -- Membership in the comap of `ρ g - id` unfolds to the condition on each `w`.
  rfl

/-- For `W = V` the span is the kernel of the map to the coinvariants. -/
@[simp]
theorem augmentationSpan_top : ρ.augmentationSpan ⊤ = Coinvariants.ker ρ := by
  refine le_antisymm (augmentationSpan_le_iff.2 fun g w _ ↦ Coinvariants.sub_mem_ker g w) ?_
  exact Submodule.span_le.2 fun _ ⟨p, hp⟩ ↦ hp ▸ sub_mem_augmentationSpan p.1 Submodule.mem_top

/-- The span `augmentationSpan ρ W` lies in the kernel of the norm. -/
theorem augmentationSpan_le_ker_norm [Fintype G] :
    ρ.augmentationSpan W ≤ LinearMap.ker ρ.norm :=
  augmentationSpan_le_iff.2 fun g w _ ↦ by simp

variable {ρ W} in
/-- If a regular element `m` multiplies `V` into `W` and `|G|` is regular, then the class of an
element of norm zero in `V ⧸ augmentationSpan ρ W` is torsion. -/
theorem mk_mem_torsion_of_norm_eq_zero [Fintype G] (hG : IsRegular (Nat.card G : k)) {m : k}
    (hm : IsRegular m) (hW : ∀ v, m • v ∈ W) {x : V} (hx : ρ.norm x = 0) :
    (Submodule.Quotient.mk x : V ⧸ ρ.augmentationSpan W) ∈ Submodule.torsion k _ := by
  have h : (Nat.card G : k) • x ∈ Coinvariants.ker ρ := by
    rw [← Coinvariants.mk_eq_zero, map_smul, Nat.cast_smul_eq_nsmul, ← Coinvariants.mk_norm_apply,
      hx, map_zero]
  have hmul : Coinvariants.ker ρ ≤ (ρ.augmentationSpan W).comap (m • LinearMap.id) := by
    rw [← augmentationSpan_top, augmentationSpan_le_iff]
    intro g v _
    simpa [smul_sub] using sub_mem_augmentationSpan g (hW v)
  refine ⟨⟨m * Nat.card G, isRegular_iff_mem_nonZeroDivisors.1 (hm.mul hG)⟩, ?_⟩
  rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mul_smul]
  exact hmul h

variable {ρ W} in
/-- On a torsion-free module, an element whose class in `V ⧸ augmentationSpan ρ W` is torsion
has norm zero. -/
theorem norm_eq_zero_of_mk_mem_torsion [Fintype G] [Module.IsTorsionFree k V] {x : V}
    (hx : (Submodule.Quotient.mk x : V ⧸ ρ.augmentationSpan W) ∈ Submodule.torsion k _) :
    ρ.norm x = 0 := by
  obtain ⟨⟨a, ha⟩, h⟩ := hx
  rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  have h' := augmentationSpan_le_ker_norm ρ W h
  rw [LinearMap.mem_ker, map_smul] at h'
  have hreg := Module.IsTorsionFree.isSMulRegular (M := V) (isRegular_iff_mem_nonZeroDivisors.2 ha)
  exact hreg (h'.trans (smul_zero a).symm)

/-- **Kaletha, Fact 4.1.** The torsion of `V ⧸ augmentationSpan ρ W` is the image of the kernel
of the norm. -/
theorem torsion_quotient_augmentationSpan_eq [Fintype G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) {m : k} (hm : IsRegular m) (hW : ∀ v, m • v ∈ W) :
    Submodule.torsion k (V ⧸ ρ.augmentationSpan W) =
      (LinearMap.ker ρ.norm).map (ρ.augmentationSpan W).mkQ := by
  refine le_antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨x, norm_eq_zero_of_mk_mem_torsion hy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mk_mem_torsion_of_norm_eq_zero hG hm hW hx

/-- The kernel of the norm modulo `augmentationSpan ρ W` is linearly equivalent to the torsion of
`V ⧸ augmentationSpan ρ W`. -/
noncomputable def kerNormQuotientEquivTorsion [Fintype G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) {m : k} (hm : IsRegular m) (hW : ∀ v, m • v ∈ W) :
    (LinearMap.ker ρ.norm ⧸ (ρ.augmentationSpan W).submoduleOf (LinearMap.ker ρ.norm)) ≃ₗ[k]
      Submodule.torsion k (V ⧸ ρ.augmentationSpan W) :=
  (LinearMap.ker ρ.norm).quotientComapSubtypeEquivMapMkQ (ρ.augmentationSpan W) ≪≫ₗ
    LinearEquiv.ofEq _ _ (torsion_quotient_augmentationSpan_eq ρ W hG hm hW).symm

/-- `kerNormQuotientEquivTorsion` sends the class of `x` to the class of `x`. -/
@[simp]
theorem coe_kerNormQuotientEquivTorsion_mk [Fintype G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) {m : k} (hm : IsRegular m) (hW : ∀ v, m • v ∈ W)
    (x : LinearMap.ker ρ.norm) :
    (kerNormQuotientEquivTorsion ρ W hG hm hW (Submodule.Quotient.mk x) :
      V ⧸ ρ.augmentationSpan W) = Submodule.Quotient.mk (x : V) := by
  simp only [kerNormQuotientEquivTorsion]
  exact Submodule.coe_quotientComapSubtypeEquivMapMkQ_mk _ (ρ.augmentationSpan W) x

section Map

variable {V' V'' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup V''] [Module k V'']
  {σ : Representation k G V'} {τ : Representation k G V''} {W' : Submodule k V'}
  {W'' : Submodule k V''}

variable {ρ W} in
/-- A morphism of pairs maps `augmentationSpan` into `augmentationSpan`. -/
theorem augmentationSpan_le_comap (f : IntertwiningMap ρ σ) (hf : W ≤ W'.comap f.toLinearMap) :
    ρ.augmentationSpan W ≤ (σ.augmentationSpan W').comap f.toLinearMap :=
  augmentationSpan_le_iff.2 fun g w hw ↦ by
    -- `hf hw` lies in the comap of `W'`; `show` states it as membership of the image in `W'`.
    have h := sub_mem_augmentationSpan (ρ := σ) g (show f.toLinearMap w ∈ W' from hf hw)
    simpa [f.isIntertwining] using h

/-- The map on the torsion of `V ⧸ augmentationSpan ρ W` that a morphism of pairs induces. -/
def torsionAugmentationMap (f : IntertwiningMap ρ σ) (hf : W ≤ W'.comap f.toLinearMap) :
    Submodule.torsion k (V ⧸ ρ.augmentationSpan W) →ₗ[k]
      Submodule.torsion k (V' ⧸ σ.augmentationSpan W') :=
  (Submodule.mapQ _ _ f.toLinearMap (augmentationSpan_le_comap f hf)).restrict
    fun _ ⟨a, ha⟩ ↦ ⟨a, by rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]⟩

/-- `torsionAugmentationMap` is given by `f` on representatives. -/
@[simp]
theorem coe_torsionAugmentationMap (f : IntertwiningMap ρ σ) (hf : W ≤ W'.comap f.toLinearMap)
    (y : Submodule.torsion k (V ⧸ ρ.augmentationSpan W)) :
    (torsionAugmentationMap ρ W f hf y : V' ⧸ σ.augmentationSpan W') =
      Submodule.mapQ _ _ f.toLinearMap (augmentationSpan_le_comap f hf) y :=
  (rfl)

/-- The identity induces the identity. -/
@[simp]
theorem torsionAugmentationMap_id :
    torsionAugmentationMap ρ W (IntertwiningMap.id ρ) (W' := W) le_rfl = LinearMap.id := by
  ext ⟨y, _⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

/-- The induced maps are compatible with composition. -/
theorem torsionAugmentationMap_comp (f : IntertwiningMap ρ σ) (hf : W ≤ W'.comap f.toLinearMap)
    (g : IntertwiningMap σ τ) (hg : W' ≤ W''.comap g.toLinearMap) :
    torsionAugmentationMap ρ W (g.comp f) (hf.trans (Submodule.comap_mono hg)) =
      (torsionAugmentationMap σ W' g hg).comp (torsionAugmentationMap ρ W f hf) := by
  ext ⟨y, _⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

end Map

/-- Over `ℤ`, the torsion of `V ⧸ augmentationSpan ρ W` is finite if `V` is finitely
generated. -/
theorem finite_torsion_quotient_augmentationSpan {V : Type*} [AddCommGroup V] [Module.Finite ℤ V]
    (ρ : Representation ℤ G V) (W : Submodule ℤ V) :
    Finite (Submodule.torsion ℤ (V ⧸ ρ.augmentationSpan W)) :=
  Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion

end Representation

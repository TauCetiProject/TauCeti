/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Torsion of the coinvariants relative to a sublattice

Let `ρ` be a representation of a finite group `G` on a `k`-module `V`, let `W` be a submodule of
`V`, and let `I W` be the span of the elements `ρ g w - w` with `w` in `W`. If `V` is
torsion-free, `|G|` is regular in `k`, and `V ⧸ W` is torsion, then
the torsion of `V ⧸ I W` consists of the classes of the elements of norm zero.

For lattices `Y ⊆ Y'` of finite index with an action of `G`, this is Kaletha, *Rigid inner forms
of real and p-adic groups*, Fact 4.1: the group `\bar Y_{+,tor}` of a torus `S` with a finite
central subgroup `Z` is the torsion of `Y' ⧸ I Y`, where `Y = X_*(S)` and `Y' = X_*(S ⧸ Z)`. It is
`Submodule.torsion ℤ (V ⧸ ρ.augmentationSpan W)` in the notation of this file.

## Main definitions

* `Representation.torsionQuotientAugmentationSpanMap`: the map that a morphism of pairs induces
  on the torsion.
* `Representation.kerNormQuotientEquivTorsion`: the kernel of the norm modulo `I W` is the torsion
  of `V ⧸ I W` under the hypotheses of `torsion_quotient_augmentationSpan_eq`.

## Main results

* `Representation.torsion_quotient_augmentationSpan_eq`: the torsion of `V ⧸ I W` is the image of
  the kernel of the norm for a finite group when `V` is torsion-free, `|G|` is regular and
  `V ⧸ W` is torsion.

For `W = V` the quotient is the module of coinvariants (`Representation.augmentationSpan_top`),
and its torsion is Tate cohomology in degree `-1`
(`TauCeti.TateCohomology.HNegOneIsoTorsion`).

## References

* Kaletha, *Rigid inner forms of real and p-adic groups*, Fact 4.1.
* The relative construction follows `Representation.Coinvariants.kerNormQuotientEquivTorsionBy`
  in `TauCeti.RepresentationTheory.Coinvariants.Torsion`.
-/

public section

namespace Representation

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

section Norm

variable {G : Type*} [Group G] (ρ : Representation k G V) (W : Submodule k V)

variable {ρ W} in
/-- If `m • x ∈ W` for a regular element `m` and `|G|` is regular, then the class of an
element of norm zero in `V ⧸ augmentationSpan ρ W` is torsion. -/
theorem mk_mem_torsion_of_norm_eq_zero [Fintype G] (hG : IsRegular (Nat.card G : k)) {m : k}
    (hm : IsRegular m) {x : V} (hW : m • x ∈ W) (hx : ρ.norm x = 0) :
    (Submodule.Quotient.mk x : V ⧸ ρ.augmentationSpan W) ∈ Submodule.torsion k _ := by
  refine ⟨⟨m * Nat.card G, isRegular_iff_mem_nonZeroDivisors.1 (hm.mul hG)⟩, ?_⟩
  rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, Nat.card_eq_fintype_card]
  have hsum : ∑ g : G, (ρ g (m • x) - m • x) ∈ ρ.augmentationSpan W :=
    Submodule.sum_mem _ fun g _ ↦ sub_mem_augmentationSpan g hW
  have hzero : ρ.norm (m • x) = 0 := by rw [map_smul, hx, smul_zero]
  rw [norm, LinearMap.sum_apply] at hzero
  rw [Finset.sum_sub_distrib, hzero, Finset.sum_const, Finset.card_univ, zero_sub,
    Submodule.neg_mem_iff] at hsum
  exact hsum

variable {ρ W} in
/-- On a torsion-free module, an element whose class in `V ⧸ augmentationSpan ρ W` is torsion
has norm zero. -/
theorem norm_eq_zero_of_mk_mem_torsion [Fintype G] [Module.IsTorsionFree k V] {x : V}
    (hx : (Submodule.Quotient.mk x : V ⧸ ρ.augmentationSpan W) ∈ Submodule.torsion k _) :
    ρ.norm x = 0 := by
  have h := ((ρ.augmentationSpan W).liftQ ρ.norm
    (augmentationSpan_le_ker_norm ρ W)).torsion_le_ker hx
  rw [LinearMap.mem_ker, Submodule.liftQ_apply] at h
  exact h

/-- **Kaletha, Fact 4.1.** The torsion of `V ⧸ augmentationSpan ρ W` is the image of the kernel
of the norm if `V` is torsion-free, `|G|` is regular and `V ⧸ W` is torsion. -/
theorem torsion_quotient_augmentationSpan_eq [Fintype G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) (hW : Module.IsTorsion k (V ⧸ W)) :
    Submodule.torsion k (V ⧸ ρ.augmentationSpan W) =
      (LinearMap.ker ρ.norm).map (ρ.augmentationSpan W).mkQ := by
  refine le_antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨x, LinearMap.mem_ker.mpr (norm_eq_zero_of_mk_mem_torsion hy),
      Submodule.mkQ_apply _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hmx⟩ := (Submodule.isTorsion'_quotient_iff W (nonZeroDivisors k)).mp hW x
    exact mk_mem_torsion_of_norm_eq_zero hG (isRegular_iff_mem_nonZeroDivisors.2 hm) hmx
      (LinearMap.mem_ker.mp hx)

/-- The kernel of the norm modulo `augmentationSpan ρ W` is linearly equivalent to the torsion of
`V ⧸ augmentationSpan ρ W` under the hypotheses of `torsion_quotient_augmentationSpan_eq`. -/
noncomputable def kerNormQuotientEquivTorsion [Fintype G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) (hW : Module.IsTorsion k (V ⧸ W)) :
    (LinearMap.ker ρ.norm ⧸ (ρ.augmentationSpan W).submoduleOf (LinearMap.ker ρ.norm)) ≃ₗ[k]
      Submodule.torsion k (V ⧸ ρ.augmentationSpan W) :=
  (LinearMap.ker ρ.norm).quotientComapSubtypeEquivMapMkQ (ρ.augmentationSpan W) ≪≫ₗ
    LinearEquiv.ofEq _ _ (torsion_quotient_augmentationSpan_eq ρ W hG hW).symm

/-- `kerNormQuotientEquivTorsion` sends the class of `x` to the class of `x`. -/
@[simp]
theorem coe_kerNormQuotientEquivTorsion_mk [Fintype G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) (hW : Module.IsTorsion k (V ⧸ W))
    (x : LinearMap.ker ρ.norm) :
    (kerNormQuotientEquivTorsion ρ W hG hW (Submodule.Quotient.mk x) :
      V ⧸ ρ.augmentationSpan W) = Submodule.Quotient.mk (x : V) := by
  simp only [kerNormQuotientEquivTorsion]
  exact Submodule.coe_quotientComapSubtypeEquivMapMkQ_mk _ (ρ.augmentationSpan W) x

end Norm

section Map

variable {G : Type*} [Monoid G] (ρ : Representation k G V) (W : Submodule k V)

variable {V' V'' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup V''] [Module k V'']
  {σ : Representation k G V'} {τ : Representation k G V''} {W' : Submodule k V'}
  {W'' : Submodule k V''}

/-- The map on the torsion of `V ⧸ augmentationSpan ρ W` that a morphism of pairs induces. -/
def torsionQuotientAugmentationSpanMap (f : IntertwiningMap ρ σ) (hf : W ≤ W'.comap f.toLinearMap) :
    Submodule.torsion k (V ⧸ ρ.augmentationSpan W) →ₗ[k]
      Submodule.torsion k (V' ⧸ σ.augmentationSpan W') :=
  let q := Submodule.mapQ _ _ f.toLinearMap (f.augmentationSpan_le_comap hf)
  q.restrict q.le_comap_torsion

/-- `torsionQuotientAugmentationSpanMap` is given by `f` on representatives. -/
@[simp]
theorem coe_torsionQuotientAugmentationSpanMap (f : IntertwiningMap ρ σ)
    (hf : W ≤ W'.comap f.toLinearMap)
    (y : Submodule.torsion k (V ⧸ ρ.augmentationSpan W)) :
    (torsionQuotientAugmentationSpanMap ρ W f hf y : V' ⧸ σ.augmentationSpan W') =
      Submodule.mapQ _ _ f.toLinearMap (f.augmentationSpan_le_comap hf) y :=
  (rfl)

/-- The identity induces the identity. -/
@[simp]
theorem torsionQuotientAugmentationSpanMap_id :
    torsionQuotientAugmentationSpanMap ρ W (IntertwiningMap.id ρ) (W' := W) le_rfl =
      LinearMap.id := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  refine (coe_torsionQuotientAugmentationSpanMap ρ W (IntertwiningMap.id ρ)
    (W' := W) le_rfl y).trans ?_
  have h := (IntertwiningMap.id ρ).augmentationSpan_le_comap (W := W) (W' := W) le_rfl
  rw [IntertwiningMap.toLinearMap_id] at h
  exact LinearMap.congr_fun (Submodule.mapQ_id (ρ.augmentationSpan W) h) y.val

/-- The composite of induced maps is the map induced by the composite. -/
@[simp]
theorem torsionQuotientAugmentationSpanMap_comp (f : IntertwiningMap ρ σ)
    (hf : W ≤ W'.comap f.toLinearMap)
    (g : IntertwiningMap σ τ) (hg : W' ≤ W''.comap g.toLinearMap) :
    (torsionQuotientAugmentationSpanMap σ W' g hg).comp
      (torsionQuotientAugmentationSpanMap ρ W f hf) =
      torsionQuotientAugmentationSpanMap ρ W (g.comp f) (hf.trans (Submodule.comap_mono hg)) := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, coe_torsionQuotientAugmentationSpanMap,
    IntertwiningMap.comp_toLinearMap]
  exact LinearMap.congr_fun
    (Submodule.mapQ_comp (ρ.augmentationSpan W) (σ.augmentationSpan W')
      (τ.augmentationSpan W'') f.toLinearMap g.toLinearMap
      (f.augmentationSpan_le_comap hf) (g.augmentationSpan_le_comap hg)).symm y

end Map

end Representation

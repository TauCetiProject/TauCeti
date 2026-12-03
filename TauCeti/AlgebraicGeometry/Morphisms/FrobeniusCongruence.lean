/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Frobenius congruence relations for separated morphisms of schemes

A *Frobenius congruence relation* modulo `𝔴 ⊆ R` between morphisms `u : I → (W ⟶ Y)` over
`Spec R`, with weights `m : I → ℤ` and exponents `a : I → ℕ`, says that for every field `k` of
characteristic `p` and point `x : Spec k ⟶ W` annihilating `𝔴`, the formal sum
`∑ i, m i • [Spec (Frob^{a i}) ≫ x ≫ u i]` vanishes (`AlgebraicGeometry.FrobeniusCongruence`).

When `Y ⟶ Spec R` is separated, this field-level relation propagates to every prime quotient
`T ⧸ 𝔭` of characteristic `p` containing the image of `𝔴` (`cancels_quotient`), via dominance of
`Spec κ(𝔭) ⟶ Spec (T ⧸ 𝔭)` and `ext_of_isDominant_of_isSeparated`, and then pulls back to any
characteristic-`p` ring `D` along a map annihilating `𝔭` (`cancels_of_spec_map_comp_eq`).

## Main definitions and results

* `AlgebraicGeometry.FibreCancels`, `AlgebraicGeometry.FibreCancels.mono`,
  `AlgebraicGeometry.FibreCancels.comp`, `AlgebraicGeometry.fibreCancels_iff_sum_fiber_eq_zero`:
  fibrewise cancellation `∑ i, m i • FreeAddCommGroup.of (v i) = 0` and its fibre-sum
  characterization.
* `AlgebraicGeometry.FrobeniusCongruence`, `AlgebraicGeometry.FrobeniusCongruence.postcomp`,
  `AlgebraicGeometry.FrobeniusCongruence.precomp`: Frobenius congruence relations modulo `𝔴 ⊆ R`
  and functoriality in `W` and `Y`.
* `AlgebraicGeometry.FrobeniusCongruence.cancels_quotient`,
  `AlgebraicGeometry.FrobeniusCongruence.cancels_of_spec_map_comp_eq`: propagation to prime
  quotients `T ⧸ 𝔭` and pullback to characteristic-`p` rings `D` for separated `Y ⟶ Spec R`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.Cancels`, `New.Variety.Cancels.mono`,
  `New.Variety.CongruenceRelation`) and `src/Lib/PadicComparison/CrystallineFrobenius.lean`
  (`New.Variety.cancels_quotient_of_congruenceRelation`,
  `New.Variety.cancels_frobPow_comp_of_spec_map_comp_eq`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. Generalized here from proper morphisms in `Type 0` to separated
  morphisms in an arbitrary universe.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {I V V' : Type*} [Fintype I]

/-- The integer weights `m : I → ℤ` cancel on every fibre of `v : I → V`, i.e.,
`∑ i, m i • FreeAddCommGroup.of (v i) = 0` in `FreeAddCommGroup V`. -/
def FibreCancels (m : I → ℤ) (v : I → V) : Prop :=
  ∑ i : I, m i • FreeAddCommGroup.of (v i) = 0

/-- If `m` cancels on the fibres of `v` and `v'` factors through `v`, then `m` cancels on `v'`. -/
theorem FibreCancels.mono {m : I → ℤ} {v : I → V} {v' : I → V'} (h : FibreCancels m v)
    (hv : Function.FactorsThrough v' v) : FibreCancels m v' := by
  let g : V → FreeAddCommGroup V' := Function.extend v (FreeAddCommGroup.of ∘ v') 0
  have hg (i : I) : g (v i) = FreeAddCommGroup.of (v' i) :=
    (hv.comp_left FreeAddCommGroup.of).extend_apply 0 i
  unfold FibreCancels at h ⊢
  calc ∑ i : I, m i • FreeAddCommGroup.of (v' i)
      = FreeAddCommGroup.lift g (∑ i : I, m i • FreeAddCommGroup.of (v i)) := by
        simp [map_sum, map_zsmul, FreeAddCommGroup.lift_apply_of, hg]
    _ = 0 := by rw [h, map_zero]

/-- Postcomposing `v` with any function preserves fibrewise cancellation. -/
theorem FibreCancels.comp {m : I → ℤ} {v : I → V} (h : FibreCancels m v) (g : V → V') :
    FibreCancels m (g ∘ v) :=
  h.mono fun _ _ hij ↦ congrArg g hij

/-- Weights `m` cancel on `v` iff the sum of `m i` over each fibre `v⁻¹(x)` is zero. -/
theorem fibreCancels_iff_sum_fiber_eq_zero [DecidableEq V] {m : I → ℤ} {v : I → V} :
    FibreCancels m v ↔ ∀ x : V, ∑ i ∈ Finset.univ.filter (fun i ↦ v i = x), m i = 0 := by
  refine ⟨fun h x ↦ by
    simpa [map_sum, map_zsmul, FreeAddCommGroup.lift_apply_of, Finset.sum_filter] using
      congrArg (FreeAddCommGroup.lift (fun y : V ↦ if y = x then (1 : ℤ) else 0)) h, fun hx ↦ ?_⟩
  classical
  rw [FibreCancels, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image v)
    (g := v) (fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).right],
    ← Finset.sum_smul, hx x, zero_zsmul]

variable {R : CommRingCat.{u}} {W Y : Over (Spec R)}

/-- A Frobenius congruence relation modulo `𝔴 ⊆ R` between morphisms `u : I → (W ⟶ Y)` over
`Spec R`, with integer weights `m : I → ℤ` and Frobenius exponents `a : I → ℕ`. -/
def FrobeniusCongruence (m : I → ℤ) (𝔴 : Set R) (p : ℕ) [Fact p.Prime] (a : I → ℕ)
    (u : I → (W ⟶ Y)) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
    (∀ r ∈ 𝔴, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
    FibreCancels m fun i ↦
      Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left

namespace FrobeniusCongruence

/-- Postcomposing `u i : W ⟶ Y` with `g : Y ⟶ Z` over `Spec R` preserves Frobenius congruences. -/
theorem postcomp {Z : Over (Spec R)} {m : I → ℤ} {𝔴 : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} (h : FrobeniusCongruence m 𝔴 p a u) (g : Y ⟶ Z) :
    FrobeniusCongruence m 𝔴 p a (fun i ↦ u i ≫ g) := fun k _ _ x hx ↦ by
  simpa [Function.comp_def, Category.assoc] using (h k x hx).comp (· ≫ g.left)

/-- Precomposing `u i : W ⟶ Y` with `f : W' ⟶ W` over `Spec R` preserves Frobenius congruences. -/
theorem precomp {W' : Over (Spec R)} {m : I → ℤ} {𝔴 : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} (h : FrobeniusCongruence m 𝔴 p a u) (f : W' ⟶ W) :
    FrobeniusCongruence m 𝔴 p a (fun i ↦ f ≫ u i) := fun k _ _ x hx ↦ by
  have hxf : ∀ r ∈ 𝔴, (Spec.preimage ((x ≫ f.left) ≫ W.hom)).hom r = 0 := by
    simpa [Category.assoc, Over.w f] using hx
  simpa [Category.assoc] using h k (x ≫ f.left) hxf

/-- **Propagation to prime quotients.** Over a separated `R`-scheme `Y`, a Frobenius congruence
relation modulo `𝔴` holds already over `T ⧸ 𝔭` for every prime `𝔭` of characteristic `p`
containing the image of `𝔴`. -/
theorem cancels_quotient {p : ℕ} [Fact p.Prime] {m : I → ℤ} {a : I → ℕ} {u : I → (W ⟶ Y)}
    [IsSeparated Y.hom] {𝔴 : Ideal R} (h : FrobeniusCongruence m (𝔴 : Set R) p a u)
    {T : CommRingCat.{u}} (t : Spec T ⟶ W.left) (𝔭 : Ideal T) [𝔭.IsPrime]
    (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔭) [CharP (T ⧸ 𝔭) p] :
    FibreCancels m fun i : I ↦
      Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a i)).comp
        (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u i).left := by
  let K : Type u := 𝔭.ResidueField
  have : CharP K p := charP_of_injective_algebraMap 𝔭.injective_algebraMap_quotient_residueField p
  let ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (T ⧸ 𝔭)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (T ⧸ 𝔭) K))
  have : IsDominant ι := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr fun x hx ↦ by
    have hx0 : x = 0 := 𝔭.injective_algebraMap_quotient_residueField (by simpa using hx)
    rw [hx0]; exact zero_mem _⟩
  have h_kills (r : R) (hr : r ∈ 𝔴) :
      (Spec.preimage ((Spec.map (CommRingCat.ofHom (algebraMap T K)) ≫ t) ≫ W.hom)).hom r = 0 := by
    have hcomp : Spec.preimage ((Spec.map (CommRingCat.ofHom (algebraMap T K)) ≫ t) ≫ W.hom) =
        Spec.preimage (t ≫ W.hom) ≫ CommRingCat.ofHom (algebraMap T K) :=
      Spec.map_injective (by simp [Category.assoc])
    rw [hcomp]
    exact (congrArg (algebraMap (T ⧸ 𝔭) K)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_comap_of_map_le h𝔴 hr))).trans (map_zero _)
  let q (l : I) : Spec (CommRingCat.of (T ⧸ 𝔭)) ⟶ Y.left :=
    Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a l)).comp
      (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u l).left
  refine (h K _ h_kills).mono (v' := q) fun i i' heq ↦ ?_
  have frob_comm (l : I) :
      ι ≫ Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a l)).comp
          (Ideal.Quotient.mk 𝔭))) =
        Spec.map (CommRingCat.ofHom (iterateFrobenius K p (a l))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap T K)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext x
    simp [iterateFrobenius_def, IsScalarTower.algebraMap_apply T (T ⧸ 𝔭) K]
  have h_pull : ι ≫ q i = ι ≫ q i' := by
    simpa only [q, Category.assoc, reassoc_of% frob_comm] using heq
  have h_base : q i ≫ Y.hom = q i' ≫ Y.hom :=
    ext_of_isDominant_of_isSeparated (Limits.terminal.from (Spec R)) (Limits.terminal.hom_ext _ _)
      ι (by simpa only [Category.assoc] using congrArg (· ≫ Y.hom) h_pull)
  exact ext_of_isDominant_of_isSeparated Y.hom h_base ι h_pull

/-- **Pullback to characteristic-`p` rings.** Under the hypotheses of `cancels_quotient`, if
`Spec β ≫ t = x` and `ρ : S →+* D` maps into a characteristic-`p` ring `D` killing `β(𝔮)`, then
the Frobenius-twisted `D`-points `Spec (Frob^{a i} ∘ ρ) ≫ x ≫ u i` cancel with weights `m`. -/
theorem cancels_of_spec_map_comp_eq {p : ℕ} [Fact p.Prime] {m : I → ℤ} {a : I → ℕ}
    {u : I → (W ⟶ Y)} [IsSeparated Y.hom] {𝔴 : Ideal R}
    (h : FrobeniusCongruence m (𝔴 : Set R) p a u) {T S : CommRingCat.{u}}
    (t : Spec T ⟶ W.left) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔮) [CharP (T ⧸ 𝔮) p]
    (β : T ⟶ S) {x : Spec S ⟶ W.left} (hβ : Spec.map β ≫ t = x)
    {D : Type u} [CommRing D] [CharP D p] (ρ : S →+* D) (hρ : ∀ r ∈ 𝔮, ρ (β.hom r) = 0) :
    FibreCancels m fun i : I ↦
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ x ≫ (u i).left := by
  let lift : T ⧸ 𝔮 →+* D := Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) hρ
  have h_point (i : I) :
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ x ≫ (u i).left =
        Spec.map (CommRingCat.ofHom lift) ≫
          Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp
            (Ideal.Quotient.mk 𝔮))) ≫ t ≫ (u i).left := by
    have h_ring : β ≫ CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ) =
        CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp (Ideal.Quotient.mk 𝔮)) ≫
          CommRingCat.ofHom lift := by
      ext r; simp [lift, iterateFrobenius_def, map_pow]
    rw [← hβ]; simp only [Category.assoc, ← Spec.map_comp_assoc, h_ring]
  simp_rw [h_point]
  exact (h.cancels_quotient t 𝔮 h𝔴).comp (Spec.map (CommRingCat.ofHom lift) ≫ ·)

end FrobeniusCongruence

end AlgebraicGeometry

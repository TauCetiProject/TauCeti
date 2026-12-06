/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.GroupTheory.FreeAbelianGroup.FiberCancels

import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Frobenius congruence relations for separated morphisms of schemes

A *Frobenius congruence relation* modulo `𝔴 ⊆ R` between morphisms `u : I → (W ⟶ Y)` over
`Spec R`, with weights `m : I → ℤ` and exponents `a : I → ℕ`, says that for every field `k` of
characteristic `p` and point `x : Spec k ⟶ W` annihilating `𝔴`, the formal sum
`∑ i, m i • [Spec (Frob^{a i}) ≫ x ≫ u i]` vanishes
(`TauCeti.AlgebraicGeometry.FrobeniusCongruence`).

When `Y ⟶ Spec R` is separated, this field-level relation propagates to every prime quotient
`T ⧸ 𝔭` of characteristic `p` containing the image of `𝔴`
(`FrobeniusCongruence.fiberCancels_quotient`), via dominance of `Spec κ(𝔭) ⟶ Spec (T ⧸ 𝔭)` and
`ext_of_isDominant_of_isSeparated`, and then pulls back to any characteristic-`p` ring `D` along a
map annihilating `𝔭` (`FrobeniusCongruence.fiberCancels_of_spec_map_comp_eq`).

## Main definitions and results

* `TauCeti.AlgebraicGeometry.FrobeniusCongruence`,
  `TauCeti.AlgebraicGeometry.frobeniusCongruence_def`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.mono_set`,
  `TauCeti.AlgebraicGeometry.frobeniusCongruence_span_iff`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.postcomp`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.precomp`: Frobenius congruence relations
  modulo `𝔴 ⊆ R`, their defining equivalence, modulus monotonicity/ideal-span equivalence, and
  functoriality in `W` and `Y`.
* `TauCeti.AlgebraicGeometry.spec_map_comp_iterateFrobenius`: `Spec.map` commutes with
  `iterateFrobenius` along a ring homomorphism precomposed with another ring homomorphism.
* `TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_quotient`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_of_spec_map_comp_eq`: propagation
  to prime
  quotients `T ⧸ 𝔭` and pullback to characteristic-`p` rings `D` for separated `Y ⟶ Spec R`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.CongruenceRelation`) and
  `src/Lib/PadicComparison/CrystallineFrobenius.lean`
  (`New.Variety.cancels_quotient_of_congruenceRelation`,
  `New.Variety.cancels_frobPow_comp_of_spec_map_comp_eq`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. Generalized here from proper morphisms in `Type 0` to separated
  morphisms in an arbitrary universe.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry TauCeti

universe u

namespace TauCeti.AlgebraicGeometry

variable {I : Type*} [Fintype I] {R : CommRingCat.{u}} {W Y : Over (Spec R)}

/-- A Frobenius congruence relation modulo `𝔴 ⊆ R` between morphisms `u : I → (W ⟶ Y)` over
`Spec R`, with integer weights `m : I → ℤ` and Frobenius exponents `a : I → ℕ`. -/
def FrobeniusCongruence (m : I → ℤ) (𝔴 : Set R) (p : ℕ) [Fact p.Prime] (a : I → ℕ)
    (u : I → (W ⟶ Y)) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
    (∀ r ∈ 𝔴, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
    FiberCancels m fun i ↦
      Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left

/-- Defining characterization of `FrobeniusCongruence` in terms of field-valued points. -/
theorem frobeniusCongruence_def {m : I → ℤ} {𝔴 : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} :
    FrobeniusCongruence m 𝔴 p a u ↔
      ∀ (k : Type u) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
        (∀ r ∈ 𝔴, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
        FiberCancels m fun i ↦
          Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left :=
  Iff.rfl

/-- `Spec.map` commutes with `iterateFrobenius` along a ring homomorphism `f : A →+* B`
precomposed with `g : C →+* A`. -/
theorem spec_map_comp_iterateFrobenius {A B C : CommRingCat.{u}} (p : ℕ) [Fact p.Prime]
    [CharP A p] [CharP B p] (n : ℕ) (f : A →+* B) (g : C →+* A) :
    Spec.map (CommRingCat.ofHom f) ≫
        Spec.map (CommRingCat.ofHom ((iterateFrobenius A p n).comp g)) =
      Spec.map (CommRingCat.ofHom (iterateFrobenius B p n)) ≫
        Spec.map (CommRingCat.ofHom (f.comp g)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc] using
    congrArg (·.comp g) (f.iterateFrobenius_comm p n)

namespace FrobeniusCongruence

/-- Enlarging the vanishing set `𝔴` weakens the Frobenius congruence condition. -/
theorem mono_set {m : I → ℤ} {𝔴 𝔴' : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} (h : FrobeniusCongruence m 𝔴 p a u) (h𝔴 : 𝔴 ⊆ 𝔴') :
    FrobeniusCongruence m 𝔴' p a u := fun k _ _ x hx ↦
  h k x fun r hr ↦ hx r (h𝔴 hr)

/-- A Frobenius congruence modulo `Ideal.span 𝔴` is equivalent to one modulo `𝔴`. -/
theorem _root_.TauCeti.AlgebraicGeometry.frobeniusCongruence_span_iff {m : I → ℤ} {𝔴 : Set R}
    {p : ℕ} [Fact p.Prime] {a : I → ℕ} {u : I → (W ⟶ Y)} :
    FrobeniusCongruence m (Ideal.span 𝔴 : Set R) p a u ↔ FrobeniusCongruence m 𝔴 p a u := by
  refine ⟨fun h k _ _ x hx ↦ h k x fun r hr ↦ ?_, fun h ↦ h.mono_set Ideal.subset_span⟩
  have hker : Ideal.span 𝔴 ≤ RingHom.ker (Spec.preimage (x ≫ W.hom)).hom :=
    Ideal.span_le.mpr fun s hs ↦ hx s hs
  exact hker hr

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
theorem fiberCancels_quotient {p : ℕ} [Fact p.Prime] {m : I → ℤ} {a : I → ℕ} {u : I → (W ⟶ Y)}
    [IsSeparated Y.hom] {𝔴 : Set R} (h : FrobeniusCongruence m 𝔴 p a u)
    {T : CommRingCat.{u}} (t : Spec T ⟶ W.left) (𝔭 : Ideal T) [𝔭.IsPrime]
    (h𝔴 : ∀ r ∈ 𝔴, (Spec.preimage (t ≫ W.hom)).hom r ∈ 𝔭) [CharP (T ⧸ 𝔭) p] :
    FiberCancels m fun i : I ↦
      Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a i)).comp
        (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u i).left := by
  let K : Type u := 𝔭.ResidueField
  have : CharP K p := charP_of_injective_algebraMap 𝔭.injective_algebraMap_quotient_residueField p
  let ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (T ⧸ 𝔭)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (T ⧸ 𝔭) K))
  have : IsDominant ι :=
    ⟨RingHom.denseRange_comap_of_injective _ 𝔭.injective_algebraMap_quotient_residueField⟩
  have h_kills (r : R) (hr : r ∈ 𝔴) :
      (Spec.preimage ((Spec.map (CommRingCat.ofHom (algebraMap T K)) ≫ t) ≫ W.hom)).hom r = 0 := by
    rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]
    exact Ideal.algebraMap_residueField_eq_zero.mpr (h𝔴 r hr)
  let q (l : I) : Spec (CommRingCat.of (T ⧸ 𝔭)) ⟶ Y.left :=
    Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a l)).comp
      (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u l).left
  refine (h K _ h_kills).mono (v' := q) fun i i' heq ↦ ?_
  have frob_comm (l : I) :
      ι ≫ Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a l)).comp
          (Ideal.Quotient.mk 𝔭))) =
        Spec.map (CommRingCat.ofHom (iterateFrobenius K p (a l))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap T K)) := by
    simpa only [ι, IsScalarTower.algebraMap_eq T (T ⧸ 𝔭) K, Ideal.Quotient.algebraMap_eq] using
      spec_map_comp_iterateFrobenius (A := CommRingCat.of (T ⧸ 𝔭)) (B := CommRingCat.of K)
        (C := T) p (a l) (algebraMap (T ⧸ 𝔭) K) (Ideal.Quotient.mk 𝔭)
  have h_pull : ι ≫ q i = ι ≫ q i' := by
    simpa only [q, Category.assoc, reassoc_of% frob_comm] using heq
  have h_base : q i ≫ Y.hom = q i' ≫ Y.hom :=
    ext_of_isDominant ι (by simpa only [Category.assoc] using congrArg (· ≫ Y.hom) h_pull)
  exact ext_of_isDominant_of_isSeparated Y.hom h_base ι h_pull

/-- **Pullback to characteristic-`p` rings.** Under the hypotheses of `fiberCancels_quotient`, if
`Spec β ≫ t = x` and `ρ : S →+* D` maps into a characteristic-`p` ring `D` killing `β(𝔮)`, then
the Frobenius-twisted `D`-points `Spec (Frob^{a i} ∘ ρ) ≫ x ≫ u i` cancel with weights `m`. -/
theorem fiberCancels_of_spec_map_comp_eq {p : ℕ} [Fact p.Prime] {m : I → ℤ} {a : I → ℕ}
    {u : I → (W ⟶ Y)} [IsSeparated Y.hom] {𝔴 : Set R}
    (h : FrobeniusCongruence m 𝔴 p a u) {T S : CommRingCat.{u}}
    (t : Spec T ⟶ W.left) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h𝔴 : ∀ r ∈ 𝔴, (Spec.preimage (t ≫ W.hom)).hom r ∈ 𝔮) [CharP (T ⧸ 𝔮) p]
    (β : T ⟶ S) {x : Spec S ⟶ W.left} (hβ : Spec.map β ≫ t = x)
    {D : Type u} [CommRing D] [CharP D p] (ρ : S →+* D) (hρ : ∀ r ∈ 𝔮, ρ (β.hom r) = 0) :
    FiberCancels m fun i : I ↦
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ x ≫ (u i).left := by
  let lift : T ⧸ 𝔮 →+* D := Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) hρ
  have h_point (i : I) :
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ x ≫ (u i).left =
        Spec.map (CommRingCat.ofHom lift) ≫
          Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp
            (Ideal.Quotient.mk 𝔮))) ≫ t ≫ (u i).left := by
    have h_comm : Spec.map (CommRingCat.ofHom lift) ≫
        Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp
          (Ideal.Quotient.mk 𝔮))) =
        Spec.map (CommRingCat.ofHom (iterateFrobenius D p (a i))) ≫
          Spec.map (CommRingCat.ofHom (ρ.comp β.hom)) := by
      simpa only [lift, Ideal.Quotient.lift_comp_mk] using
        spec_map_comp_iterateFrobenius (A := CommRingCat.of (T ⧸ 𝔮))
          (B := CommRingCat.of D) (C := T) p (a i) lift (Ideal.Quotient.mk 𝔮)
    have h_split : Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫
        Spec.map β = Spec.map (CommRingCat.ofHom (iterateFrobenius D p (a i))) ≫
          Spec.map (CommRingCat.ofHom (ρ.comp β.hom)) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (by simp [RingHom.comp_assoc]))
    rw [← hβ, ← Category.assoc, ← Category.assoc, h_split, ← h_comm, Category.assoc, Category.assoc]
  simp_rw [h_point]
  exact (h.fiberCancels_quotient t 𝔮 h𝔴).comp (Spec.map (CommRingCat.ofHom lift) ≫ ·)

end FrobeniusCongruence

end TauCeti.AlgebraicGeometry

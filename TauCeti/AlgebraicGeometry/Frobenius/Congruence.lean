/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.GroupTheory.FreeAbelianGroup.FiberCancels

import Mathlib.Algebra.CharP.Algebra
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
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
map annihilating `𝔭` (`FrobeniusCongruence.fiberCancels_of_eq_zero`).

After base change to `𝔽_q` annihilating `𝔴`, when all exponents are multiples of `[𝔽_q : 𝔽_p]`
and the target fiber is separated, the corresponding powers of `q`-power Frobenius give
cancellation on any integral `𝔽_q`-scheme mapping to the base-changed source. In particular,
the weights sum to zero on each class of equal morphisms from a reduced irreducible component.

## Main definitions and results

* `TauCeti.AlgebraicGeometry.FrobeniusCongruence`,
  `TauCeti.AlgebraicGeometry.frobeniusCongruence_def`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.mono_set`,
  `TauCeti.AlgebraicGeometry.frobeniusCongruence_span_iff`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.postcomp`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.precomp`: Frobenius congruence relations
  modulo `𝔴 ⊆ R`, their defining equivalence, modulus monotonicity/ideal-span equivalence, and
  functoriality in `W` and `Y`.
* `TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_quotient`,
  `TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_of_eq_zero`: propagation to prime
  quotients `T ⧸ 𝔭` and pullback to characteristic-`p` rings `D` for separated `Y ⟶ Spec R`.
* `TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_qPowerFrobeniusOver_pow_of_isIntegral`
  gives cancellation on integral schemes after passage to the finite-field fiber of a
  separated target.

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

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TauCeti

universe u

namespace TauCeti.AlgebraicGeometry

variable {I : Type*} [Fintype I] {R : CommRingCat.{u}} {W Y : Over (Spec R)}

/-- A Frobenius congruence relation modulo `𝔴 ⊆ R` between morphisms `u : I → (W ⟶ Y)` over
`Spec R`, with integer weights `m : I → ℤ` and Frobenius exponents `a : I → ℕ`: for every field
`k : Type u` of characteristic `p` and every point `x : Spec k ⟶ W.left` whose image in `Spec R`
annihilates `𝔴`, the Frobenius-twisted points `Spec (Frob_k^{a i}) ≫ x ≫ (u i).left` satisfy
`FiberCancels m` (i.e. `∑ i, m i • [Spec (Frob_k^{a i}) ≫ x ≫ (u i).left] = 0`). -/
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

namespace FrobeniusCongruence

/-- Enlarging the vanishing set `𝔴` weakens the Frobenius congruence condition. -/
theorem mono_set {m : I → ℤ} {𝔴 𝔴' : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} (h : FrobeniusCongruence m 𝔴 p a u) (h𝔴 : 𝔴 ⊆ 𝔴') :
    FrobeniusCongruence m 𝔴' p a u := fun k _ _ x hx ↦
  h k x fun r hr ↦ hx r (h𝔴 hr)

/-- A Frobenius congruence modulo `Ideal.span 𝔴` is equivalent to one modulo `𝔴`. -/
@[simp]
theorem _root_.TauCeti.AlgebraicGeometry.frobeniusCongruence_span_iff {m : I → ℤ} {𝔴 : Set R}
    {p : ℕ} [Fact p.Prime] {a : I → ℕ} {u : I → (W ⟶ Y)} :
    FrobeniusCongruence m (Ideal.span 𝔴 : Set R) p a u ↔ FrobeniusCongruence m 𝔴 p a u := by
  refine ⟨fun h k _ _ x hx ↦ h k x fun r hr ↦ ?_, fun h ↦ h.mono_set Ideal.subset_span⟩
  have hker : Ideal.span 𝔴 ≤ RingHom.ker (Spec.preimage (x ≫ W.hom)).hom :=
    Ideal.span_le.mpr fun s hs ↦ RingHom.mem_ker.mpr (hx s hs)
  exact RingHom.mem_ker.mp (hker hr)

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
      Scheme.Spec_map_comp_iterateFrobenius_comp (A := CommRingCat.of (T ⧸ 𝔭))
        (B := CommRingCat.of K) (C := T) p (a l) (algebraMap (T ⧸ 𝔭) K) (Ideal.Quotient.mk 𝔭)
  have h_pull : ι ≫ q i = ι ≫ q i' := by
    simpa only [q, Category.assoc, reassoc_of% frob_comm] using heq
  have h_base : q i ≫ Y.hom = q i' ≫ Y.hom :=
    ext_of_isDominant ι (by simpa only [Category.assoc] using congrArg (· ≫ Y.hom) h_pull)
  exact ext_of_isDominant_of_isSeparated Y.hom h_base ι h_pull

/-- **Pullback to characteristic-`p` rings.** Under the hypotheses of `fiberCancels_quotient`, if
`ρ : T →+* D` maps into a characteristic-`p` ring `D` killing `𝔮`, then the Frobenius-twisted
`D`-points `Spec (Frob^{a i} ∘ ρ) ≫ t ≫ u i` cancel with weights `m`. -/
theorem fiberCancels_of_eq_zero {p : ℕ} [Fact p.Prime] {m : I → ℤ} {a : I → ℕ}
    {u : I → (W ⟶ Y)} [IsSeparated Y.hom] {𝔴 : Set R}
    (h : FrobeniusCongruence m 𝔴 p a u) {T : CommRingCat.{u}}
    (t : Spec T ⟶ W.left) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h𝔴 : ∀ r ∈ 𝔴, (Spec.preimage (t ≫ W.hom)).hom r ∈ 𝔮) [CharP (T ⧸ 𝔮) p]
    {D : Type u} [CommRing D] [CharP D p] (ρ : T →+* D) (hρ : ∀ r ∈ 𝔮, ρ r = 0) :
    FiberCancels m fun i : I ↦
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ t ≫ (u i).left := by
  let lift : T ⧸ 𝔮 →+* D := Ideal.Quotient.lift 𝔮 ρ hρ
  have h_point (i : I) :
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ t ≫ (u i).left =
        Spec.map (CommRingCat.ofHom lift) ≫
          Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp
            (Ideal.Quotient.mk 𝔮))) ≫ t ≫ (u i).left := by
    have h_comm : Spec.map (CommRingCat.ofHom lift) ≫
        Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp
          (Ideal.Quotient.mk 𝔮))) =
        Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) := by
      rw [Scheme.Spec_map_comp_iterateFrobenius_comp (A := CommRingCat.of (T ⧸ 𝔮))
        (B := CommRingCat.of D) (C := T) p (a i) lift (Ideal.Quotient.mk 𝔮),
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      simp only [lift, Ideal.Quotient.lift_comp_mk]
    simp only [reassoc_of% h_comm]
  simp_rw [h_point]
  exact (h.fiberCancels_quotient t 𝔮 h𝔴).comp (Spec.map (CommRingCat.ofHom lift) ≫ ·)

/-- Let a Frobenius congruence have weights `m` and exponents `f * b i`. Suppose `κ` maps the
base ring to a field `k` of characteristic `p` with `q = p ^ f` elements, kills the modulus,
and gives a separated target fiber. Along `t` from an integral `k`-scheme, apply the `b i`-th
power of `q`-power Frobenius to the `i`-th base-changed morphism. The weights sum to zero on
every class of equal morphisms. -/
theorem fiberCancels_qPowerFrobeniusOver_pow_of_isIntegral {p : ℕ} [Fact p.Prime] {m : I → ℤ}
    {f : ℕ} {b : I → ℕ} {u : I → (W ⟶ Y)} {𝔴 : Set R}
    (h : FrobeniusCongruence m 𝔴 p (fun i ↦ f * b i) u)
    {k : Type u} [Field k] [CharP k p] (hf : Nat.card k = p ^ f)
    (κ : R ⟶ CommRingCat.of k) (hκ : ∀ r ∈ 𝔴, κ r = 0)
    [IsSeparated ((Over.pullback (Spec.map κ)).obj Y).hom]
    {C : Over (Spec (.of k))} [IsIntegral C.left]
    (t : C ⟶ (Over.pullback (Spec.map κ)).obj W) :
    FiberCancels m (fun i ↦ t ≫ (Over.pullback (Spec.map κ)).map (u i) ≫
      (End.of (Scheme.qPowerFrobeniusOver k f hf ((Over.pullback (Spec.map κ)).obj Y)) ^
        b i).asHom) := by
  let K : Type u := C.left.residueField (genericPoint C.left)
  let η : Spec (.of K) ⟶ C.left := C.left.fromSpecResidueField (genericPoint C.left)
  let j : Over.mk (η ≫ C.hom) ⟶ C := Over.homMk η
  have hj : j.left = η := by simp only [j, Over.homMk_left]
  let x : Spec (.of K) ⟶ W.left := η ≫ t.left ≫ pullback.fst W.hom (Spec.map κ)
  have : CharP K p :=
    CharP.of_ringHom_of_ne_zero (Spec.preimage (η ≫ C.hom)).hom p (Fact.out : p.Prime).ne_zero
  have ht : t.left ≫ pullback.snd W.hom (Spec.map κ) = C.hom := by
    simpa only [Over.pullback_obj_hom] using Over.w t
  have hx : x ≫ W.hom = (η ≫ C.hom) ≫ Spec.map κ := by
    simp only [x, Category.assoc, pullback.condition, reassoc_of% ht]
  have hkill (r : R) (hr : r ∈ 𝔴) : (Spec.preimage (x ≫ W.hom)).hom r = 0 := by
    rw [hx, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
      RingHom.comp_apply, hκ r hr, map_zero]
  let Yk := (Over.pullback (Spec.map κ)).obj Y
  let v (i : I) := t ≫ (Over.pullback (Spec.map κ)).map (u i) ≫
    (End.of (Scheme.qPowerFrobeniusOver k f hf Yk) ^ b i).asHom
  have hpoint (i : I) : (j ≫ v i).left ≫ pullback.fst Y.hom (Spec.map κ) =
      Spec.map (CommRingCat.ofHom (iterateFrobenius K p (f * b i))) ≫ x ≫ (u i).left := by
    have hv : (j ≫ v i).left = Spec.map (CommRingCat.ofHom (iterateFrobenius K p (f * b i))) ≫
        (j ≫ t ≫ (Over.pullback (Spec.map κ)).map (u i)).left := by
      simpa only [v, Yk, Category.assoc] using
        Scheme.comp_qPowerFrobeniusOver_pow_left_eq_SpecMap_comp k f hf
          (j ≫ t ≫ (Over.pullback (Spec.map κ)).map (u i)) (b i)
    rw [hv]
    simp only [Over.comp_left, hj, Category.assoc, Over.pullback_map_left, pullback.lift_fst, x]
  -- The residue-field point of the generic point detects equality on the integral source.
  refine (h K x hkill).mono (v' := v) fun i i' heq ↦ Over.OverMorphism.ext ?_
  have hbase := (Over.w (v i)).trans (Over.w (v i')).symm
  refine ext_of_isDominant_of_isSeparated ((Over.pullback (Spec.map κ)).obj Y).hom
    (by simpa only [Yk] using hbase) (C.left.fromSpecResidueField (genericPoint C.left)) ?_
  apply pullback.hom_ext
  · simpa only [Over.comp_left, hj] using
      (hpoint i).trans (heq.trans (hpoint i').symm)
  · simpa only [Category.assoc, Yk, Over.pullback_obj_hom] using
      congrArg (η ≫ ·) hbase

end FrobeniusCongruence

end TauCeti.AlgebraicGeometry

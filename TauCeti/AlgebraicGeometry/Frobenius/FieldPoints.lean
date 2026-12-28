/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
import TauCeti.AlgebraicGeometry.RationalPoint.FixedField
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Frobenius on field-valued points

For a scheme over a finite field `k` of cardinality `q`, the points over `k` can be recovered
inside the points over any extension field `E` as the fixed points of the `q`-power Frobenius.
We use descent of scheme points along a fixed field (`AlgHom.fromSpecOverEquivOfRangeEq`)
and the fixed-element criterion `TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap`.

Over an algebraic extension, the same scheme endomorphism and its iterates are induced by
Mathlib's arithmetic Frobenius automorphism. This identifies its inverse on geometric points.

More generally, for a finite extension `E` of `k` of degree `n` embedded in a field `Ω`, the
points over `E` are recovered inside the points over `Ω` as the fixed points of the `n`-th power
of the `q`-power Frobenius.

For the spectrum of a bialgebra `H` over `k`, whose points are the algebra maps out of `H`, the
scheme Frobenius corresponds to `TauCeti.FiniteField.frobeniusPoints`
(`TauCeti.FiniteField.mapMulEquiv_frobeniusPoints`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a)
variable (E : Type u) [Field E] [Algebra k E]

/-- On the spectrum of an algebraic extension, the iterated scheme Frobenius is induced by
the corresponding power of the arithmetic Frobenius field automorphism. -/
theorem qPowerFrobeniusOver_pow_left_eq_SpecMap [Fintype k] [Algebra.IsAlgebraic k E] (n : ℕ) :
    (End.of (qPowerFrobeniusOver k a ha (Over.mk (Spec.algebraMap k E))) ^ n).asHom.left =
      Spec.map (CommRingCat.ofHom ((FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ n : E ≃ₐ[k] E) :
        E →+* E)) := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  rw [qPowerFrobeniusOver_pow_asHom_left]
  refine (Spec_map_iterateFrobenius E (p := p) (a * n)).symm.trans ?_
  congr 2
  ext z
  calc
    _ = z ^ (Fintype.card k ^ n) := by
      rw [iterateFrobenius_def, ← Nat.card_eq_fintype_card, ha, pow_mul]
    _ = (FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ n) z := by
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- **Points over a finite extension inside points over a larger field.** Let `E` be a finite
extension of `k` of degree `n` and `e : E → Ω` an embedding over `k` into a field `Ω`. An
`Ω`-point `x` of a `k`-scheme comes from an `E`-point through `e` exactly when it is fixed by the
`n`-th power of the `q`-power Frobenius of `Spec Ω`. -/
theorem exists_SpecMap_comp_eq_iff_qPowerFrobeniusOver_pow_comp_eq [Module.Finite k E]
    (Ω : Type u) [Field Ω] [Algebra k Ω] (e : E →ₐ[k] Ω) {X : Over (Spec (.of k))}
    (x : Over.mk (Spec.algebraMap k Ω) ⟶ X) :
    (∃ y : Over.mk (Spec.algebraMap k E) ⟶ X,
        Spec.map (CommRingCat.ofHom (e : E →+* Ω)) ≫ y.left = x.left) ↔
      (End.of (qPowerFrobeniusOver k a ha _) ^ Module.finrank k E).asHom ≫ x = x := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : Finite k := Nat.finite_of_card_ne_zero (ha ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have : Finite E := Module.finite_of_finite k
  -- The image of `e` is the field of elements of `Ω` fixed by the `q ^ n`-power Frobenius `σ`.
  let σ := _root_.iterateFrobenius Ω p (a * Module.finrank k E)
  have hσ : Set.range e = {z | ∀ f ∈ ({σ} : Set (Ω →+* Ω)), f z = z} := by
    let : Algebra E Ω := e.toRingHom.toAlgebra
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, σ, iterateFrobenius_def]
    rw [pow_mul, ← ha, ← Module.natCard_eq_pow_finrank (K := k) (V := E),
      TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
    -- `rfl`: the algebra structure `e.toRingHom.toAlgebra` has `algebraMap E Ω = e`.
    rfl
  -- The `n`-th power of the `q`-power Frobenius of `Spec Ω` is `Spec.map σ`.
  have hF : (End.of (qPowerFrobeniusOver k a ha (Over.mk (Spec.algebraMap k Ω))) ^
      Module.finrank k E).asHom.left = Spec.map (CommRingCat.ofHom σ) := by
    rw [qPowerFrobeniusOver_pow_asHom_left, Spec_map_iterateFrobenius]
    -- `rfl`: both sides iterate the absolute Frobenius of `Spec Ω`, up to a proof argument.
    rfl
  constructor
  · rintro ⟨y, hy⟩
    have hσe : σ.comp (e : E →+* Ω) = e := RingHom.ext fun z ↦
      (Set.ext_iff.1 hσ (e z)).1 ⟨z, rfl⟩ σ rfl
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hF, ← hy, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      hσe]
  · intro hx
    have hσx : ∀ f ∈ ({σ} : Set (Ω →+* Ω)), Spec.map (CommRingCat.ofHom f) ≫ x.left = x.left := by
      rintro f ⟨⟩
      rw [← hF, ← Over.comp_left, hx]
    let y := (e.fromSpecOverEquivOfRangeEq {σ} hσ X.hom).symm ⟨x.left, Over.w x, hσx⟩
    exact ⟨Over.homMk y.val (by simpa using y.property),
      e.SpecMap_comp_fromSpecOverEquivOfRangeEq_symm_apply {σ} hσ X.hom ⟨x.left, Over.w x, hσx⟩⟩

/-- An `E`-point of a `k`-scheme is defined over the finite field `k` exactly when
precomposition with the `q`-power Frobenius of `Spec E` fixes it. -/
theorem exists_toUnit_comp_eq_iff_qPowerFrobeniusOver_comp_eq
    {X : Over (Spec (.of k))} (x : Over.mk (Spec.algebraMap k E) ⟶ X) :
    (∃ y : 𝟙_ (Over (Spec (.of k))) ⟶ X, toUnit _ ≫ y = x) ↔
      qPowerFrobeniusOver k a ha _ ≫ x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Category.assoc, comp_toUnit]
  · intro hx
    -- The case `E := k` of the descent to a finite extension, where `finrank k k = 1`.
    obtain ⟨y, hy⟩ := (exists_SpecMap_comp_eq_iff_qPowerFrobeniusOver_pow_comp_eq k a ha k E
      (Algebra.ofId k E) x).2 (by rwa [Module.finrank_self, pow_one])
    exact ⟨Over.homMk y.left (by simp), Over.OverMorphism.ext (by simpa using hy)⟩

end AlgebraicGeometry.Scheme

namespace TauCeti.FiniteField

open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.MonObj

/-- **The two Frobenius maps on points agree.** Under the identification of the `K`-points of a
bialgebra `H` over a finite field `k` with the morphisms `Spec K ⟶ Spec H` over `k`, the Frobenius
`frobeniusPoints k 1` is precomposition with the `q`-power Frobenius of `Spec K`. -/
theorem mapMulEquiv_frobeniusPoints {k : Type u} [Field k] [Fintype k] {p a : ℕ} [Fact p.Prime]
    [CharP k p] (ha : Nat.card k = p ^ a) {H : Type u} [CommRing H] [_root_.Bialgebra k H]
    {K : Type u} [CommRing K] [Algebra k K] (x : WithConv (H →ₐ[k] K)) :
    Spec.mapMulEquiv (frobeniusPoints k 1 x) =
      qPowerFrobeniusOver k a ha _ ≫ Spec.mapMulEquiv x := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have : Subsingleton (WithConv (H →ₐ[k] K)) :=
      ⟨fun _ _ ↦ WithConv.ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)⟩
    obtain ⟨y, hy⟩ := Spec.mapMulEquiv.surjective
      (qPowerFrobeniusOver k a ha _ ≫ Spec.mapMulEquiv x)
    rw [← hy, Subsingleton.elim y]
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  -- The scheme Frobenius of `Spec K` is `Spec.map` of the `q`-power map of `K`.
  have hq : (_root_.FiniteField.frobeniusAlgHom k K ^ 1).toRingHom = iterateFrobenius K p a := by
    ext z
    simp [iterateFrobenius_def, ← ha]
  have hF : (Spec.map (CommRingCat.ofHom
      (_root_.FiniteField.frobeniusAlgHom k K ^ 1).toRingHom)).asOver (Spec (.of k)) =
        qPowerFrobeniusOver k a ha _ := by
    apply Over.OverMorphism.ext
    simp only [OverClass.asOverHom_left, hq, Spec_map_iterateFrobenius, qPowerFrobeniusOver_left,
      qPowerFrobenius_eq_iterated]
    -- `rfl`: the scheme underlying `(Spec K).asOver (Spec k)` is `Spec K`.
    rfl
  rw [frobeniusPoints_eq_mapValue, ← CommHopfAlgCat.specMap_comp_mapMulEquiv, hF]

end TauCeti.FiniteField

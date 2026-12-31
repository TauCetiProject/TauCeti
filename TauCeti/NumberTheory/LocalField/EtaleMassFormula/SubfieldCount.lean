/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.MassFormula.Main
public import TauCeti.NumberTheory.LocalField.Unramified.IntermediateField
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.Relrank
import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.LocalField.Discriminant.Tower

/-!
# Subextensions of given degree and residue degree, weighted by discriminant

Let `K` be a nonarchimedean local field with `q` residue classes. For `f ≥ 1` and `e ≥ 0`, the
subextensions `L` of `SeparableClosure K` of degree `f * e` and residue degree `f` satisfy
`∑_L q ^ (-d(L)) = e · q ^ (-f(e - 1))`, where `d(L)` is the discriminant exponent of `L / K`.
This is the count of finite extensions of `K` by residue degree from which the mass of the
transitive Galois sets with a given splitting symbol is computed.

It is Serre's mass formula over the unramified extension `K_f` of degree `f`. Every such `L`
contains `K_f` (`IntermediateField.unramifiedExtension_inertiaDegree_le`) and is totally ramified
of degree `e` over it; conversely every totally ramified extension of `K_f` of degree `e` inside
`SeparableClosure K` has degree `f * e` and residue degree `f` over `K`. Since `SeparableClosure K`
is a separable closure of `K_f`, `IsSepClosure.equiv` identifies these extensions with Serre's
`σ_{K_f}(e)`, the totally ramified subextensions of degree `e` of `SeparableClosure K_f`. The
residue field of `K_f` has `q ^ f` elements, and the tower law for discriminants with
`d(K_f / K) = 0` gives `d(L / K) = f · d(L / K_f)`; the wild exponent `c = d(L / K_f) - e + 1`
then turns Serre's `∑ (q ^ f) ^ (-c) = e` into the formula above.

The same identification counts the subextensions themselves. Those of degree `f * e` and residue
degree `f` are as many as the members of `σ_F(e)` for any unramified extension `F / K` of degree
`f`, and sorting the subextensions of degree `n` by their residue degree gives Krasner's count
`#{L : [L : K] = n} = ∑_{f e = n} #σ_{K_f}(e)` of all extensions of degree `n`, in `ℕ∞`.

## Main results

* `TauCeti.map_mem_totallyRamifiedOfDegree_iff`: over a finite extension `F / K`, transporting an
  intermediate field of `SeparableClosure K / F` to `SeparableClosure F` lands in `σ_F(e)`
  precisely when its restriction of scalars to `K` has degree `[F : K] * e` and residue degree
  `f(F / K)`.
* `TauCeti.discriminantExponent_restrictScalars`: over a finite extension `F / K`, the tower law
  `d(E / K) = [E : F] · d(F / K) + f(F / K) · d(E / F)` for an intermediate field `E` of
  `SeparableClosure K / F`, with `d(E / F)` read in the separable closure of `F`.
  `TauCeti.discriminantExponent_restrictScalars_map` is the same law for the image in
  `SeparableClosure K` of an intermediate field of the separable closure of `F`.
* `IntermediateField.finrank_mul_discriminantExponent_le_of_le`: for subextensions `L ≤ M`,
  `[M : K] · d(L / K) ≤ [L : K] · d(M / K)`, a consequence of the tower law.
* `TauCeti.one_div_natCard_residueField_pow_discriminantExponent_restrictScalars`: the discriminant
  weight `q ^ (-d)` over `K` factors into the wild-exponent weight `(q ^ f) ^ (-c)` over `F` times
  `q ^ (-f(e - 1))`.
* `TauCeti.tsum_inertiaDegree_eq`: the subextensions of degree `f * e` and residue degree `f`
  satisfy `∑_L q ^ (-d(L)) = e · q ^ (-f(e - 1))`.
  `TauCeti.inv_mul_tsum_inertiaDegree_eq` is the same sum normalized by the degree,
  `(1 / (f e)) ∑_L q ^ (-d(L)) = (1 / f) q ^ (-f(e - 1))`.
* `TauCeti.finite_setOf_finrank_eq_and_inertiaDegree_eq`: if `e` is nonzero in `K`, there are
  finitely many such subextensions, by Serre's finiteness of `σ_{K_f}(e)`.
* `TauCeti.encard_setOf_finrank_eq_mul_and_inertiaDegree_eq`: for `F / K` unramified of degree
  `f`, the subextensions of degree `f * e` and residue degree `f` are as many as the members of
  `σ_F(e)`.
  `TauCeti.encard_setOf_finrank_eq_mul_and_inertiaDegree_eq_unramifiedExtension` is the case
  `F = K_f`, with its canonical local-field structure.
* `TauCeti.tsum_finrank_eq_sum_divisors`: for `n ≥ 1`, a sum over the subextensions of degree `n`
  splits by residue degree.
* `TauCeti.encard_setOf_finrank_eq_sum_divisors` and
  `TauCeti.encard_setOf_finrank_eq_sum_encard_totallyRamifiedOfDegree`: for `n ≥ 1`, the
  subextensions of degree `n` are counted by residue degree, `∑_{f e = n} #σ_{K_f}(e)`.

## References

* M. Bhargava, *Mass formulae for extensions of local fields, and conjectures on the density of
  number field discriminants*, IMRN **2007**, rnm052, §2.
* J.-P. Serre, *Une « formule de masse » pour les extensions totalement ramifiées de degré donné
  d'un corps local*, C. R. Acad. Sci. Paris Sér. A **286** (1978), 1031–1036, Théorème 1.
* M. Krasner, *Nombre des extensions d'un degré donné d'un corps p-adique*, Colloques
  Internationaux du CNRS **143**, Paris, 1966, 143–169.
* S. Pauli and X.-F. Roblot, *On the computation of all extensions of a p-adic field of a given
  degree*, Math. Comp. **70** (2001), 1641–1659.
-/

public section
noncomputable section

open ValuativeRel IntermediateField
open scoped ENNReal

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### Transport from `SeparableClosure K` to the separable closure of a finite base

Throughout, `F` is a finite extension of `K` with an embedding into `SeparableClosure K`, and `Φ`
identifies the separable closure of `F` with `SeparableClosure K` over `F`. The tower law for
discriminant exponents holds over any such `F`; `F` is assumed unramified over `K` only from the
weight factorization `one_div_natCard_residueField_pow_discriminantExponent_restrictScalars` on.
An intermediate field `E` of `SeparableClosure K / F` is then read over `K` as
`E.restrictScalars K`, and over `F` inside the separable closure of `F` as its image under
`Φ.symm`. -/

section Transport

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra K F] [ValuativeExtension K F] [Algebra F (SeparableClosure K)]
  [IsScalarTower K F (SeparableClosure K)] (Φ : SeparableClosure F ≃ₐ[F] SeparableClosure K)
  (E : IntermediateField F (SeparableClosure K))

/-- Over a finite extension `F / K`, the residue degree of `E.restrictScalars K` over `K` is
`f(F / K)` times that of the transported intermediate field over `F`, by multiplicativity of
residue degrees in the tower `K ⊆ F ⊆ E`. -/
private theorem inertiaDegree_restrictScalars
    (hE : Module.Finite F (E.map Φ.symm.toAlgHom)) :
    (E.restrictScalars K).inertiaDegree =
      inertiaDegree K F * (E.map Φ.symm.toAlgHom).inertiaDegree := by
  let e₁ := restrictScalarsAlgEquiv K E
  let e₂ : E ≃ₐ[F] E.map Φ.symm.toAlgHom := intermediateFieldMap Φ.symm E
  have : Module.Finite K F := finite_of_valuativeExtension K F
  have : Module.Finite F E := Module.Finite.equiv e₂.symm.toLinearEquiv
  have : Module.Finite K E := Module.Finite.trans F E
  have : Module.Finite K (E.restrictScalars K) := Module.Finite.equiv e₁.symm.toLinearEquiv
  rw [IntermediateField.inertiaDegree_eq, IntermediateField.inertiaDegree_eq]
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) (E.restrictScalars K)
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) (E.restrictScalars K)
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K)
    (E.restrictScalars K)
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) (E.restrictScalars K)
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) (E.map Φ.symm.toAlgHom)
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) (E.map Φ.symm.toAlgHom)
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F)
    (E.map Φ.symm.toAlgHom)
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) (E.map Φ.symm.toAlgHom)
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure K) E
  let _ := finiteIntermediateFieldTopology F (SeparableClosure K) E
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure K) E
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure K) E
  have : ValuativeExtension K E := ValuativeExtension.trans K F E
  rw [TauCeti.inertiaDegree_eq_of_algEquiv K _ E e₁, TauCeti.inertiaDegree_tower K F E,
    TauCeti.inertiaDegree_eq_of_algEquiv F E _ e₂]

/-- Over a finite extension `F / K`, the transported intermediate field lies in `σ_F(e)` exactly
when `E.restrictScalars K` has degree `[F : K] * e` and residue degree `f(F / K)` over `K`. -/
theorem map_mem_totallyRamifiedOfDegree_iff (e : ℕ) :
    E.map Φ.symm.toAlgHom ∈ totallyRamifiedOfDegree F e ↔
      Module.finrank K (E.restrictScalars K) = Module.finrank K F * e ∧
        (E.restrictScalars K).inertiaDegree = inertiaDegree K F := by
  let e₁ := restrictScalarsAlgEquiv K E
  let e₂ : E ≃ₐ[F] E.map Φ.symm.toAlgHom := intermediateFieldMap Φ.symm E
  have : Module.Finite K F := finite_of_valuativeExtension K F
  have hrank : Module.finrank K (E.restrictScalars K) =
      Module.finrank K F * Module.finrank F (E.map Φ.symm.toAlgHom) := by
    rw [e₁.toLinearEquiv.finrank_eq, ← e₂.toLinearEquiv.finrank_eq, Module.finrank_mul_finrank]
  have hf : 0 < inertiaDegree K F := inertiaDegree_pos
  rw [mem_totallyRamifiedOfDegree_iff, hrank,
    IntermediateField.isTotallyRamified_iff_inertiaDegree_eq_one]
  constructor
  · rintro ⟨he, hM⟩
    have : Module.Finite F (E.map Φ.symm.toAlgHom) := by
      by_contra h
      rw [← inertiaDegree_eq_zero_iff] at h
      omega
    rw [he, inertiaDegree_restrictScalars F Φ E this, hM, mul_one]
    exact ⟨rfl, rfl⟩
  · rintro ⟨he, hi⟩
    -- A subextension of positive residue degree is finite.
    have : Module.Finite K (E.restrictScalars K) := by
      by_contra h
      rw [← inertiaDegree_eq_zero_iff] at h
      omega
    have : Module.Finite K E := Module.Finite.equiv e₁.toLinearEquiv
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
    have : Module.Finite F (E.map Φ.symm.toAlgHom) := Module.Finite.equiv e₂.toLinearEquiv
    rw [inertiaDegree_restrictScalars F Φ E this] at hi
    exact ⟨Nat.eq_of_mul_eq_mul_left Module.finrank_pos he,
      Nat.eq_of_mul_eq_mul_left hf (hi.trans (mul_one _).symm)⟩

/-- Over a finite extension `F / K`, the intermediate fields of `SeparableClosure K` containing `F`,
of degree `[F : K] * e` and residue degree `f(F / K)` over `K`, correspond to `σ_F(e)`: read them
over `F` and transport them along `Φ`. -/
private def subtypeEquivTotallyRamifiedOfDegree (e : ℕ) :
    {L : IntermediateField K (SeparableClosure K) //
        (∀ x : F, algebraMap F (SeparableClosure K) x ∈ L) ∧
          Module.finrank K L = Module.finrank K F * e ∧ L.inertiaDegree = inertiaDegree K F} ≃
      totallyRamifiedOfDegree F e :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (Equiv.subtypeEquiv ((restrictScalarsOrderIso K).symm.trans
        (orderIsoMapComap Φ.symm)).toEquiv fun L ↦ by
      rw [OrderIso.coe_toEquiv, OrderIso.trans_apply, orderIsoMapComap_apply,
        map_mem_totallyRamifiedOfDegree_iff F Φ _ e, restrictScalars_restrictScalarsOrderIso_symm])

/-- **The discriminant tower law over a finite base, read inside `SeparableClosure K`**: over a
finite extension `F / K`, the discriminant exponent of `E.restrictScalars K` over `K` is
`[E : F] · d(F / K) + f(F / K) · d(E / F)`, where `d(E / F)` is the discriminant exponent of the
transported intermediate field of the separable closure of `F`. -/
theorem discriminantExponent_restrictScalars :
    letI : Algebra.IsSeparable K F :=
      Algebra.isSeparable_tower_bot_of_isSeparable K F (SeparableClosure K)
    (E.restrictScalars K).discriminantExponent =
      Module.finrank F (E.map Φ.symm.toAlgHom) * discriminantExponent K F +
        inertiaDegree K F * (E.map Φ.symm.toAlgHom).discriminantExponent := by
  let e₂ : E ≃ₐ[F] E.map Φ.symm.toAlgHom := intermediateFieldMap Φ.symm E
  by_cases hE : ¬Module.Finite F (E.map Φ.symm.toAlgHom)
  · -- An infinite `E / F` is infinite over `K`, and every term is the junk value `0`.
    have hK : ¬Module.Finite K (E.restrictScalars K) := fun _ ↦ hE <| by
      have : Module.Finite K E := Module.Finite.equiv (restrictScalarsAlgEquiv K E).toLinearEquiv
      have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
      exact Module.Finite.equiv e₂.toLinearEquiv
    rw [IntermediateField.discriminantExponent_of_not_finite hK,
      IntermediateField.discriminantExponent_of_not_finite hE, Module.finrank_of_not_finite hE]
    simp
  rw [not_not] at hE
  have : Module.Finite K F := finite_of_valuativeExtension K F
  have : Module.Finite F E := Module.Finite.equiv e₂.symm.toLinearEquiv
  have : Module.Finite K E := Module.Finite.trans F E
  have : Module.Finite K (E.restrictScalars K) :=
    Module.Finite.equiv (restrictScalarsAlgEquiv K E).symm.toLinearEquiv
  rw [IntermediateField.discriminantExponent_eq, IntermediateField.discriminantExponent_eq]
  -- The local-field structures: `E.restrictScalars K` over `K`, the transported field over `F`,
  -- and `E` itself over `F`, which is also an extension of `K` through `F`.
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) (E.restrictScalars K)
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) (E.restrictScalars K)
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K)
    (E.restrictScalars K)
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) (E.restrictScalars K)
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) (E.map Φ.symm.toAlgHom)
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) (E.map Φ.symm.toAlgHom)
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F)
    (E.map Φ.symm.toAlgHom)
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F)
    (E.map Φ.symm.toAlgHom)
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure K) E
  let _ := finiteIntermediateFieldTopology F (SeparableClosure K) E
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure K) E
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure K) E
  have : ValuativeExtension K E := ValuativeExtension.trans K F E
  have : Algebra.IsSeparable K F :=
    Algebra.isSeparable_tower_bot_of_isSeparable K F (SeparableClosure K)
  have : Algebra.IsSeparable K E :=
    Algebra.isSeparable_tower_bot_of_isSeparable K E (SeparableClosure K)
  have : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure K)
  rw [TauCeti.discriminantExponent_eq_of_algEquiv K _ E (restrictScalarsAlgEquiv K E),
    ← TauCeti.discriminantExponent_eq_of_algEquiv F E _ e₂, ← e₂.toLinearEquiv.finrank_eq]
  exact TauCeti.discriminantExponent_tower K F E

/-- The discriminant tower law over a finite base `F / K`, for the image `T.map Φ` in
`SeparableClosure K` of an intermediate field `T` of the separable closure of `F`:
`d(T / K) = [T : F] · d(F / K) + f(F / K) · d(T / F)`. -/
theorem discriminantExponent_restrictScalars_map (T : IntermediateField F (SeparableClosure F)) :
    letI : Algebra.IsSeparable K F :=
      Algebra.isSeparable_tower_bot_of_isSeparable K F (SeparableClosure K)
    ((T.map Φ.toAlgHom).restrictScalars K).discriminantExponent =
      Module.finrank F T * discriminantExponent K F +
        inertiaDegree K F * T.discriminantExponent := by
  have hT : (T.map Φ.toAlgHom).map Φ.symm.toAlgHom = T := by
    rw [IntermediateField.map_map, Φ.symm_comp, IntermediateField.map_id]
  have h := discriminantExponent_restrictScalars F Φ (T.map Φ.toAlgHom)
  rwa [hT] at h

/-- Over a finite extension `F / K`, an intermediate field `E` of `SeparableClosure K / F` has
`[E : F] · d(F / K) ≤ d(E / K)`, by the tower law. -/
private theorem finrank_mul_discriminantExponent_le_restrictScalars :
    letI : Algebra.IsSeparable K F :=
      Algebra.isSeparable_tower_bot_of_isSeparable K F (SeparableClosure K)
    Module.finrank F E * discriminantExponent K F ≤ (E.restrictScalars K).discriminantExponent := by
  have := isSepClosure_tower_top K F (SeparableClosure K)
  let Ψ := IsSepClosure.equiv F (SeparableClosure F) (SeparableClosure K)
  rw [discriminantExponent_restrictScalars F Ψ E,
    ← (intermediateFieldMap Ψ.symm E).toLinearEquiv.finrank_eq]
  exact Nat.le_add_right _ _

variable [IsUnramified K F]

/-- For `E` whose transport lies in `σ_F(e)`, the weight `q ^ (-d)` of `E.restrictScalars K`
splits as `(q ^ f) ^ (-c) · q ^ (-f(e - 1))`, where `f = f(F / K)`, `q ^ f` is the residue
cardinality of `F` and `c` is the wild exponent of the transport over `F`: indeed
`d(E / K) = f · d(E / F)` and `d(E / F) = c + e - 1`. -/
theorem one_div_natCard_residueField_pow_discriminantExponent_restrictScalars {e : ℕ}
    (hE : E.map Φ.symm.toAlgHom ∈ totallyRamifiedOfDegree F e) :
    1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (E.restrictScalars K).discriminantExponent =
      1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (E.map Φ.symm.toAlgHom).wildExponent *
        (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (inertiaDegree K F * (e - 1))) := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hE
  have hc := IntermediateField.wildExponent_add_eq_discriminantExponent_add_one hE
  have hd := discriminantExponent_restrictScalars F Φ E
  have : Algebra.IsSeparable K F :=
    Algebra.isSeparable_tower_bot_of_isSeparable K F (SeparableClosure K)
  rw [(discriminantExponent_eq_zero_iff K F).2 ‹_›, mul_zero, zero_add] at hd
  have hdc : (E.map Φ.symm.toAlgHom).discriminantExponent =
      (E.map Φ.symm.toAlgHom).wildExponent + (e - 1) := by
    omega
  rw [hd, natCard_residueField K F, Nat.cast_pow, hdc]
  simp only [one_div, ← pow_mul, mul_add, pow_add]
  exact ENNReal.mul_inv (.inr (by simp)) (.inl (by simp))

/-- **Serre's mass formula over an unramified base, read over `K`**: for `F` unramified over `K`
with residue degree `f`, the subextensions of `SeparableClosure K` containing `F`, of degree
`f * e` and residue degree `f` over `K`, satisfy `∑_L q ^ (-d(L)) = e · q ^ (-f(e - 1))`. -/
private theorem tsum_one_div_natCard_residueField_pow_discriminantExponent_eq (e : ℕ) :
    ∑' L : {L : IntermediateField K (SeparableClosure K) //
        (∀ x : F, algebraMap F (SeparableClosure K) x ∈ L) ∧
          Module.finrank K L = Module.finrank K F * e ∧ L.inertiaDegree = inertiaDegree K F},
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent =
      e / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (inertiaDegree K F * (e - 1)) := by
  have := isSepClosure_tower_top K F (SeparableClosure K)
  let Φ := IsSepClosure.equiv F (SeparableClosure F) (SeparableClosure K)
  let ε := subtypeEquivTotallyRamifiedOfDegree F Φ e
  have hw (L) : 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent =
      1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (ε L).val.wildExponent *
        (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (inertiaDegree K F * (e - 1))) := by
    let ρ := restrictScalarsOrderIso K (L' := F) (L := SeparableClosure K)
    have hε : (ε L).val = (ρ.symm ⟨L.val, L.property.1⟩).map Φ.symm.toAlgHom
        := orderIsoMapComap_apply _ _
    have hM := (ε L).property
    rw [hε] at hM ⊢
    have h := one_div_natCard_residueField_pow_discriminantExponent_restrictScalars F Φ
      (ρ.symm ⟨L.val, L.property.1⟩) hM
    rwa [restrictScalars_restrictScalarsOrderIso_symm] at h
  calc _ = ∑' L, 1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (ε L).val.wildExponent *
        (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (inertiaDegree K F * (e - 1))) := tsum_congr hw
    _ = (∑' M : totallyRamifiedOfDegree F e, 1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ M.val.wildExponent) *
        (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (inertiaDegree K F * (e - 1))) := by
      rw [ε.tsum_eq (fun M ↦ 1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ M.val.wildExponent *
        (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (inertiaDegree K F * (e - 1)))), ENNReal.tsum_mul_right]
    _ = _ := by rw [tsum_one_div_natCard_residueField_pow_wildExponent, mul_one_div]

end Transport

/-- **Discriminant exponents in a tower grow at least with the degree**: for subextensions
`L ≤ M` of `SeparableClosure K`, `[M : K] · d(L / K) ≤ [L : K] · d(M / K)`. For finite `M` this
is `[M : L] · d(L / K) ≤ d(M / K)`, read off the tower law
`d(M / K) = [M : L] · d(L / K) + f(L / K) · d(M / L)`; for infinite `M` both sides are zero. -/
theorem _root_.IntermediateField.finrank_mul_discriminantExponent_le_of_le
    {L M : IntermediateField K (SeparableClosure K)} (h : L ≤ M) :
    Module.finrank K M * L.discriminantExponent ≤
      Module.finrank K L * M.discriminantExponent := by
  by_cases hM : Module.Finite K M
  swap
  · simp [Module.finrank_of_not_finite hM]
  have : Module.Finite K L :=
    Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
      (IntermediateField.inclusion h).injective
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  have hd := finrank_mul_discriminantExponent_le_restrictScalars L (extendScalars h)
  rw [extendScalars_restrictScalars, ← relfinrank_eq_finrank_of_le h] at hd
  rw [← finrank_bot_mul_relfinrank h, IntermediateField.discriminantExponent_eq L, mul_assoc]
  exact Nat.mul_le_mul_left _ hd

/-- The subextensions of degree `f * e` and residue degree `f ≥ 1` are those of the same degree
and residue degree that contain the unramified extension of degree `f`. -/
private def subtypeEquivSubtypeUnramifiedExtension {f : ℕ} (hf : f ≠ 0) (e : ℕ) :
    {L : IntermediateField K (SeparableClosure K) //
        Module.finrank K L = f * e ∧ L.inertiaDegree = f} ≃
      {L : IntermediateField K (SeparableClosure K) //
        (∀ x : unramifiedExtension K (SeparableClosure K) f,
          algebraMap (unramifiedExtension K (SeparableClosure K) f) (SeparableClosure K) x ∈ L) ∧
          Module.finrank K L = f * e ∧ L.inertiaDegree = f} :=
  Equiv.subtypeEquivRight fun L ↦
    ⟨fun h ↦ ⟨fun x ↦ L.unramifiedExtension_le_of_inertiaDegree_eq hf h.2 x.property, h⟩,
      And.right⟩

/-- **The subfield count by residue degree** ([Bhargava 2007, §2]): for `f ≥ 1`, the
subextensions `L` of `SeparableClosure K` of degree `f * e` and residue degree `f` satisfy
`∑_L q ^ (-d(L)) = e · q ^ (-f(e - 1))`, where `q` is the residue cardinality of `K` and `d(L)` the
discriminant exponent of `L / K`. The sum is in `ℝ≥0∞`, so the equation also asserts that it is
finite. For `e = 0` both sides vanish. -/
theorem tsum_inertiaDegree_eq {f : ℕ} (hf : f ≠ 0) (e : ℕ) :
    ∑' L : {L : IntermediateField K (SeparableClosure K) //
        Module.finrank K L = f * e ∧ L.inertiaDegree = f},
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent =
      e / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (f * (e - 1)) := by
  set U := unramifiedExtension K (SeparableClosure K) f
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) U
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) U
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) U
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) U
  have : IsUnramified K U := isUnramified_unramifiedExtension
  have hUr : Module.finrank K U = f := finrank_unramifiedExtension hf
  have hUf : inertiaDegree K U = f := by rw [IsUnramified.inertiaDegree_eq_finrank, hUr]
  have h := tsum_one_div_natCard_residueField_pow_discriminantExponent_eq (K := K) U e
  rw [hUr, hUf] at h
  rw [← h]
  exact (subtypeEquivSubtypeUnramifiedExtension hf e).tsum_eq
    (fun L ↦ 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent)

/-- **The subfield count by residue degree, normalized by the degree.** For `f, e ≥ 1`, the
subextensions `L` of `SeparableClosure K` of degree `f * e` and residue degree `f` satisfy
`(1 / (f e)) ∑_L q ^ (-d(L)) = 1 / (f · q ^ (f(e - 1)))`, where `q` is the residue cardinality of
`K` and `d(L)` the discriminant exponent of `L / K`. This is their contribution to the mass of the
transitive Galois sets of size `f * e`. -/
theorem inv_mul_tsum_inertiaDegree_eq {f e : ℕ} (hf : f ≠ 0) (he : e ≠ 0) :
    ((f * e : ℕ) : ℝ≥0∞)⁻¹ *
        ∑' L : {L : IntermediateField K (SeparableClosure K) //
          Module.finrank K L = f * e ∧ L.inertiaDegree = f},
          1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent =
      1 / ((f : ℝ≥0∞) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (f * (e - 1))) := by
  have hf0 : (f : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hf
  have he0 : (e : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 he
  rw [tsum_inertiaDegree_eq hf, Nat.cast_mul, ENNReal.mul_inv (.inl hf0) (.inr he0),
    div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel_right he0 (by finiteness), one_div,
    ENNReal.mul_inv (.inl hf0) (.inl (by finiteness))]

/-! ### Counting subextensions by their unramified part -/

/-- **Subextensions of given degree and residue degree, counted over the unramified part.** For an
unramified extension `F / K` of degree `f`, the subextensions of `SeparableClosure K` of degree
`f * e` and residue degree `f` over `K` are as many as the members of `σ_F(e)`, the totally
ramified subextensions of degree `e` of the separable closure of `F`. The count is in `ℕ∞`, so it
also covers the infinite case. -/
theorem encard_setOf_finrank_eq_mul_and_inertiaDegree_eq (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F]
    [IsUnramified K F] (e : ℕ) :
    {L : IntermediateField K (SeparableClosure K) |
        Module.finrank K L = Module.finrank K F * e ∧
          L.inertiaDegree = Module.finrank K F}.encard =
      (totallyRamifiedOfDegree F e).encard := by
  have := IsUnramified.isGalois K F
  have hf : inertiaDegree K F = Module.finrank K F := IsUnramified.inertiaDegree_eq_finrank
  have hf0 : Module.finrank K F ≠ 0 := hf ▸ inertiaDegree_pos.ne'
  -- Embed `F` in `SeparableClosure K`; its image is the unramified extension of degree `f`, which
  -- every subextension of residue degree `f` contains.
  let ι : F →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let _ : Algebra F (SeparableClosure K) := ι.toAlgebra
  have : IsScalarTower K F (SeparableClosure K) := .of_algHom ι
  have hι : ι.fieldRange = unramifiedExtension K (SeparableClosure K) (Module.finrank K F) :=
    hf ▸ ι.fieldRange_eq_unramifiedExtension
  have := isSepClosure_tower_top K F (SeparableClosure K)
  let Φ := IsSepClosure.equiv F (SeparableClosure F) (SeparableClosure K)
  refine Set.encard_congr <| (subtypeEquivSubtypeUnramifiedExtension hf0 e).trans <|
    (Equiv.subtypeEquivRight fun L ↦ ?_).trans (subtypeEquivTotallyRamifiedOfDegree F Φ e)
  rw [hf, ← hι]
  refine and_congr_left' ⟨fun h x ↦ h ⟨ι x, x, rfl⟩, ?_⟩
  rintro h ⟨_, x, rfl⟩
  exact h x

/-- **Subextensions of given degree and residue degree, counted over `K_f`.** For `f ≥ 1`, the
subextensions of `SeparableClosure K` of degree `f * e` and residue degree `f` over `K` are as many
as the members of `σ_{K_f}(e)`, where `K_f` is the unramified extension of `K` of degree `f` inside
`SeparableClosure K`, with its canonical local-field structure. The count is in `ℕ∞`, so it also
covers the infinite case. -/
theorem encard_setOf_finrank_eq_mul_and_inertiaDegree_eq_unramifiedExtension {f : ℕ} (hf : f ≠ 0)
    (e : ℕ) :
    {L : IntermediateField K (SeparableClosure K) |
        Module.finrank K L = f * e ∧ L.inertiaDegree = f}.encard =
      letI := finiteIntermediateFieldValuativeRel K (SeparableClosure K)
        (unramifiedExtension K (SeparableClosure K) f)
      letI := finiteIntermediateFieldTopology K (SeparableClosure K)
        (unramifiedExtension K (SeparableClosure K) f)
      haveI := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K)
        (unramifiedExtension K (SeparableClosure K) f)
      (totallyRamifiedOfDegree (unramifiedExtension K (SeparableClosure K) f) e).encard := by
  set U := unramifiedExtension K (SeparableClosure K) f
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) U
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) U
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) U
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) U
  have : IsUnramified K U := isUnramified_unramifiedExtension
  have h := encard_setOf_finrank_eq_mul_and_inertiaDegree_eq (K := K) U e
  rwa [finrank_unramifiedExtension hf] at h

/-- **Finitely many subextensions of a given degree and residue degree**: for `f ≥ 1` and `e`
nonzero in `K`, `SeparableClosure K` has only finitely many subextensions of degree `f * e` and
residue degree `f`. They are the totally ramified extensions of degree `e` of the unramified
extension `K_f` of degree `f`, and `σ_{K_f}(e)` is finite because `e` is nonzero in `K_f`. -/
theorem finite_setOf_finrank_eq_and_inertiaDegree_eq {f e : ℕ} (hf : f ≠ 0) (he : (e : K) ≠ 0) :
    {L : IntermediateField K (SeparableClosure K) |
      Module.finrank K L = f * e ∧ L.inertiaDegree = f}.Finite := by
  set U := unramifiedExtension K (SeparableClosure K) f
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) U
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) U
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) U
  have heU : (e : U) ≠ 0 := by
    rwa [← map_natCast (algebraMap K U), map_ne_zero]
  have hfin : (totallyRamifiedOfDegree U e).Finite :=
    (tsum_one_div_natCard_residueField_pow_wildExponent_ne_top_iff_finite heU).1
      (by rw [tsum_one_div_natCard_residueField_pow_wildExponent]; exact ENNReal.natCast_ne_top e)
  exact Set.encard_ne_top_iff.1 <|
    encard_setOf_finrank_eq_mul_and_inertiaDegree_eq_unramifiedExtension (K := K) hf e ▸
      hfin.encard_lt_top.ne

/-- For `n ≥ 1`, the subextensions of `SeparableClosure K` of degree `n` are the union, over the
divisors `f` of `n`, of those of residue degree `f`. -/
private theorem setOf_finrank_eq_biUnion_divisors {n : ℕ} (hn : n ≠ 0) :
    {L : IntermediateField K (SeparableClosure K) | Module.finrank K L = n} =
      ⋃ f ∈ n.divisors, {L : IntermediateField K (SeparableClosure K) |
        Module.finrank K L = n ∧ L.inertiaDegree = f} := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Nat.mem_divisors, exists_prop]
  refine ⟨fun hL ↦ ⟨L.inertiaDegree, ⟨hL ▸ L.inertiaDegree_dvd_finrank, hn⟩, hL, rfl⟩, ?_⟩
  rintro ⟨_, _, hL, _⟩
  exact hL

/-- **Subextensions of given degree, sorted by residue degree.** For `n ≥ 1`, the number of
subextensions of `SeparableClosure K` of degree `n` is the sum, over the divisors `f` of `n`, of the
number of those of residue degree `f`. The count is in `ℕ∞`, so it also covers the infinite case. -/
theorem encard_setOf_finrank_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    {L : IntermediateField K (SeparableClosure K) | Module.finrank K L = n}.encard =
      ∑ f ∈ n.divisors, {L : IntermediateField K (SeparableClosure K) |
        Module.finrank K L = n ∧ L.inertiaDegree = f}.encard := by
  rw [setOf_finrank_eq_biUnion_divisors hn, ← finsum_mem_coe_finset]
  exact n.divisors.finite_toSet.encard_biUnion <|
    (Set.pairwiseDisjoint_fiber IntermediateField.inertiaDegree _).mono fun _ _ h ↦ h.2

/-- **Sums over subextensions of given degree, by residue degree.** For `n ≥ 1`, the sum of any
weight `g` over the subextensions of `SeparableClosure K` of degree `n` is the sum, over the
divisors `f` of `n`, of its sums over those of residue degree `f`. -/
theorem tsum_finrank_eq_sum_divisors {n : ℕ} (hn : n ≠ 0)
    (g : IntermediateField K (SeparableClosure K) → ℝ≥0∞) :
    ∑' L : {L : IntermediateField K (SeparableClosure K) // Module.finrank K L = n}, g L.val =
      ∑ f ∈ n.divisors, ∑' L : {L : IntermediateField K (SeparableClosure K) //
        Module.finrank K L = n ∧ L.inertiaDegree = f}, g L.val :=
  (tsum_congr_set_coe g (setOf_finrank_eq_biUnion_divisors hn)).trans <|
    Summable.tsum_finset_bUnion_disjoint
      ((Set.pairwiseDisjoint_fiber IntermediateField.inertiaDegree _).mono fun _ _ h ↦ h.2)
      fun _ _ ↦ CompleteLattice.summable

/-- **Krasner's total count of extensions of degree `n`.** For `n ≥ 1`, the number of
subextensions of `SeparableClosure K` of degree `n` over `K` is `∑_{f e = n} #σ_{K_f}(e)`, where
`K_f` is the unramified extension of `K` of degree `f` inside `SeparableClosure K`, with its
canonical local-field structure, and `σ_{K_f}(e)` is the set of totally ramified subextensions of
degree `e` of the separable closure of `K_f`. Each extension `L` is counted once, through its
unramified part `K_{f(L/K)}`, over which it is totally ramified. The count is in `ℕ∞`; it is
infinite exactly when `K` has equal characteristic `p` and `p ∣ n`
(`TauCeti.infinite_setOf_finrank_eq_iff`). -/
theorem encard_setOf_finrank_eq_sum_encard_totallyRamifiedOfDegree {n : ℕ} (hn : n ≠ 0) :
    {L : IntermediateField K (SeparableClosure K) | Module.finrank K L = n}.encard =
      ∑ f ∈ n.divisors,
        letI := finiteIntermediateFieldValuativeRel K (SeparableClosure K)
          (unramifiedExtension K (SeparableClosure K) f)
        letI := finiteIntermediateFieldTopology K (SeparableClosure K)
          (unramifiedExtension K (SeparableClosure K) f)
        haveI := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K)
          (unramifiedExtension K (SeparableClosure K) f)
        (totallyRamifiedOfDegree (unramifiedExtension K (SeparableClosure K) f)
          (n / f)).encard := by
  rw [encard_setOf_finrank_eq_sum_divisors hn]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have h := encard_setOf_finrank_eq_mul_and_inertiaDegree_eq_unramifiedExtension (K := K)
    (Nat.pos_of_mem_divisors hf).ne' (n / f)
  rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hf)] at h

end TauCeti

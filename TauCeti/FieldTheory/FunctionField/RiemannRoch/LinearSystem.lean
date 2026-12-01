/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
-- Proof-only: shrinking finite constant extensions to the base universes.
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
-- Proof-only: Clifford's theorem, high-degree Riemann–Roch, constant splitting, and degree bounds.
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv

/-!
# Base-point-free and very ample divisors

This file defines **base-point-free** and **very ample** divisors on an algebraic function field
`F / k` and establishes their basic properties, high-degree criteria, and positivity of the
canonical system.

A divisor `D` is *base-point-free* (`TauCeti.Divisor.IsBasePointFree`) when subtracting any place
strictly lowers the dimension `ℓ(D)`.  Over a base field that need not be algebraically closed,
point separation and tangent-vector separation must be tested after finite constant extensions
(for instance, a quadratic extension splits a degree-two closed point into conjugate rational
places); over a perfect constant field with exact constants, a divisor `D` is therefore
*very ample* (`TauCeti.Divisor.IsVeryAmple`) when, after every finite constant field extension
`F' = F · k'`, every effective divisor `E` of degree at most two imposes `deg E` independent
conditions on `Con D`:

`ℓ(Con D - E) + deg E = ℓ(D)`.

## Main definitions

* `TauCeti.Divisor.IsBasePointFree`: removing any place strictly lowers `ℓ(D)`.
* `TauCeti.Divisor.IsVeryAmple`: over a perfect field with exact constants, every effective divisor
  of degree at most two in every finite constant extension lowers `ℓ(Con D)` by its degree.

## Main results

* `TauCeti.Divisor.IsBasePointFree.of_linearlyEquivalent`,
  `TauCeti.Divisor.IsVeryAmple.of_linearlyEquivalent`: both properties depend only on the divisor
  class.
* `TauCeti.Divisor.IsVeryAmple.isBasePointFree`, `TauCeti.Divisor.IsVeryAmple.two_le_dim`: over a
  perfect field with exact constants, every very ample divisor is base-point-free and has
  `ℓ(D) ≥ 2`.
* `TauCeti.Divisor.isVeryAmple_iff_forall_dim_sub_ofPoint_eq`: over an algebraically closed
  constant field, very ampleness is `ℓ(D - P - Q) + 2 = ℓ(D)` for all places `P, Q`.
* `TauCeti.Divisor.isBasePointFree_of_two_mul_genus_le`,
  `TauCeti.Divisor.isVeryAmple_of_two_mul_genus_add_one_le`: divisors of degree at least `2g` are
  base-point-free, and divisors of degree at least `2g + 1` over a perfect field are very ample.
* `TauCeti.Divisor.isBasePointFree_of_isRiemannRochDivisor`: in genus at least one, every
  canonical divisor is base-point-free.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter IV, Corollary 3.2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Chapter 1.
-/

public section

open scoped IntermediateField

namespace TauCeti

open AlgebraicGeometry

universe u v u' v'

section Definitions

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- A divisor `D` is **base-point-free** when subtracting any place strictly lowers the
Riemann–Roch dimension: `ℓ(D - P) < ℓ(D)` for every place `P` of `F / k`. -/
def Divisor.IsBasePointFree (D : Divisor k F) : Prop :=
  ∀ P : Place k F, Divisor.dim (D - WeilDivisor.ofPoint P) < Divisor.dim D

/-- The defining property of a base-point-free divisor, as an `Iff` for rewriting. -/
theorem Divisor.isBasePointFree_iff {D : Divisor k F} :
    D.IsBasePointFree ↔
      ∀ P : Place k F, Divisor.dim (D - WeilDivisor.ofPoint P) < Divisor.dim D :=
  Iff.rfl

/-- Over a perfect constant field `k` with exact constants `IsIntegrallyClosedIn k F`, a divisor
`D` is **very ample** when, over every finite constant field extension `F' = F · k'`, every
effective divisor `E` of degree at most two imposes `deg E` independent conditions on `Con D`:
`ℓ(Con D - E) + deg E = ℓ(D)`.

Quantifying over finite constant extensions is necessary when `k` is not algebraically closed: a
divisor that separates points and tangents only over `k` itself can fail to separate conjugate
points over a quadratic extension. Restricting to a perfect constant field `k` with exact
constants ensures that every finite constant extension `k' / k` is separable, so `k'` stays exact
in `F'` and `dim (Con D)` agrees with the global sections of the base-changed curve. -/
structure Divisor.IsVeryAmple [PerfectField k] (D : Divisor k F)
    (hex : IsIntegrallyClosedIn k F) : Prop where
  /-- Over every finite constant extension `F' = F · k'`, every effective divisor `E` of degree at
  most two lowers `ℓ(Con D)` by `deg E`. -/
  forall_dim_conorm_sub_add_degree :
    ∀ (k' : Type u) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
      [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
      [FiniteDimensional k k'] [FiniteDimensional F F'],
      constantCompositum F k' F' = ⊤ →
        ∀ E : Divisor k' F', 0 ≤ E → Divisor.degree E ≤ 2 →
          (Divisor.dim (Divisor.conorm k' F' D - E) : ℤ) + Divisor.degree E = Divisor.dim D

/-- The defining property of a very ample divisor, as an `Iff` for rewriting. -/
theorem Divisor.isVeryAmple_iff [PerfectField k] {D : Divisor k F}
    (hex : IsIntegrallyClosedIn k F) :
    D.IsVeryAmple hex ↔
      ∀ (k' : Type u) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
        [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
        [FiniteDimensional k k'] [FiniteDimensional F F'],
        constantCompositum F k' F' = ⊤ →
          ∀ E : Divisor k' F', 0 ≤ E → Divisor.degree E ≤ 2 →
            (Divisor.dim (Divisor.conorm k' F' D - E) : ℤ) + Divisor.degree E = Divisor.dim D :=
  ⟨fun h ↦ h.forall_dim_conorm_sub_add_degree, fun h ↦ ⟨h⟩⟩

end Definitions

section BasePointFree

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
variable {D D' : Divisor k F}

/-- A base-point-free divisor on an algebraic function field has positive Riemann–Roch dimension. -/
theorem Divisor.IsBasePointFree.pos_dim (hF : IsFunctionField k F)
    (hD : D.IsBasePointFree) : 0 < D.dim := by
  obtain ⟨P⟩ := Place.nonempty hF
  exact (Nat.zero_le _).trans_lt (hD P)

/-- Being base-point-free depends only on the linear equivalence class of the divisor. -/
theorem Divisor.IsBasePointFree.of_linearlyEquivalent (hF : IsFunctionField k F)
    (hD : D.IsBasePointFree) (h : (Place.orderSystem hF).LinearlyEquivalent D D') :
    D'.IsBasePointFree := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  intro P
  have hequiv : (Place.orderSystem hF).LinearlyEquivalent
      (D - WeilDivisor.ofPoint P) (D' - WeilDivisor.ofPoint P) :=
    (Divisor.linearlyEquivalent_iff hF).mpr ⟨z, by rw [hz]; abel⟩
  rw [← Divisor.dim_eq_of_linearlyEquivalent hF hequiv, ← Divisor.dim_eq_of_linearlyEquivalent hF h]
  exact hD P

/-- Linearly equivalent divisors are base-point-free together. -/
theorem Divisor.isBasePointFree_iff_of_linearlyEquivalent (hF : IsFunctionField k F)
    (h : (Place.orderSystem hF).LinearlyEquivalent D D') :
    D.IsBasePointFree ↔ D'.IsBasePointFree :=
  ⟨fun hD ↦ hD.of_linearlyEquivalent hF h, fun hD' ↦ hD'.of_linearlyEquivalent hF h.symm⟩

/-- Being base-point-free is invariant under semilinear field isomorphisms carrying the constant
fields onto one another. -/
theorem Divisor.isBasePointFree_congr_equivOfRingEquiv {k' F' : Type*} [Field k'] [Field F']
    [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (D : Divisor k F) :
    Divisor.IsBasePointFree (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D : Divisor k' F') ↔
      D.IsBasePointFree := by
  let e := Place.equivOfRingEquiv σ τ h
  refine ⟨fun hD P ↦ ?_, fun hD Q ↦ ?_⟩
  · have hstep := hD (e P)
    rw [← WeilDivisor.domCongr_ofPoint e P, ← map_sub,
      Divisor.dim_domCongr_equivOfRingEquiv, Divisor.dim_domCongr_equivOfRingEquiv] at hstep
    exact hstep
  · obtain ⟨P, rfl⟩ := e.surjective Q
    have hstep : Divisor.dim (Finsupp.domCongr e (D - WeilDivisor.ofPoint P)) <
        Divisor.dim (Finsupp.domCongr e D) := by
      rw [Divisor.dim_domCongr_equivOfRingEquiv, Divisor.dim_domCongr_equivOfRingEquiv]
      exact hD P
    rwa [map_sub, WeilDivisor.domCongr_ofPoint] at hstep

end BasePointFree

section ShrinkHelpers

private lemma small_of_finiteDimensional {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Small.{u} L :=
  small_of_injective (Module.finBasis K L).equivFun.injective

/-- Transporting `conorm` along compatible semilinear field isomorphisms on the bottom, constant,
and top fields. -/
private lemma conorm_domCongr_equivOfRingEquiv {k k' L₀ L F F' F₁ M : Type*} [Field k] [Field k']
    [Field L₀] [Field L] [Field F] [Field F'] [Field F₁] [Field M]
    [Algebra L₀ k] [Algebra L₀ F] [Algebra k F₁] [Algebra F F₁] [Algebra L₀ F₁]
    [IsScalarTower L₀ k F₁] [IsScalarTower L₀ F F₁]
    [Algebra L k'] [Algebra L F'] [Algebra k' M] [Algebra F' M] [Algebra L M]
    [IsScalarTower L k' M] [IsScalarTower L F' M]
    [Algebra.IsIntegral F F₁] [Algebra.IsIntegral F' M]
    [∀ P : Place L₀ F, Finite {P' : Place k F₁ // P'.restrict L₀ F = P}]
    [∀ P : Place L F', Finite {P' : Place k' M // P'.restrict L F' = P}]
    (σ₀ : L₀ ≃+* L) (τ₀ : F ≃+* F') (h₀ : ∀ c, τ₀ (algebraMap L₀ F c) = algebraMap L F' (σ₀ c))
    (σ : k ≃+* k') (τ : F₁ ≃+* M) (h : ∀ c, τ (algebraMap k F₁ c) = algebraMap k' M (σ c))
    (hFτ : ∀ x, τ (algebraMap F F₁ x) = algebraMap F' M (τ₀ x)) (D : Divisor L₀ F) :
    Divisor.conorm k' M (Finsupp.domCongr (Place.equivOfRingEquiv σ₀ τ₀ h₀) D : Divisor L F') =
      Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (Divisor.conorm k F₁ D) := by
  let e₀ := Place.equivOfRingEquiv σ₀ τ₀ h₀
  let e := Place.equivOfRingEquiv σ τ h
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P', rfl⟩ := e.surjective Q
  have hres : (e P').restrict L F' = e₀ (P'.restrict L₀ F) := by
    rw [Place.restrict_eq_iff_integers_le]
    intro x hx
    have hx₀ : algebraMap F F₁ (τ₀.symm x) ∈ P'.integers := by
      rw [← Place.mem_integers_restrict_iff (k := L₀), Place.mem_integers_iff]
      simpa [e₀, Place.valuation_equivOfRingEquiv] using
        (e₀ (P'.restrict L₀ F)).mem_integers_iff.mp hx
    rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv, ← Place.mem_integers_iff]
    rwa [τ.symm_apply_eq.mpr (by rw [hFτ, τ₀.apply_symm_apply])]
  have hram : Place.ramificationIdx F' (e P') = Place.ramificationIdx F P' :=
    Place.ramificationIdx_equivOfRingEquiv_of_comm σ τ h τ₀ hFτ P'
  calc (Divisor.conorm k' M (Finsupp.domCongr e₀ D : Divisor L F')) (e P')
    _ = (Place.ramificationIdx F' (e P') : ℤ) *
        (Finsupp.domCongr e₀ D : Divisor L F') ((e P').restrict L F') :=
      Divisor.coeff_conorm ..
    _ = (Place.ramificationIdx F P' : ℤ) * D (P'.restrict L₀ F) := by
      rw [hram, hres, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    _ = (Divisor.conorm k F₁ D) P' := (Divisor.coeff_conorm ..).symm
    _ = (Finsupp.domCongr e (Divisor.conorm k F₁ D) : Divisor k' M) (e P') := by
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]

private lemma constantCompositum_eq_top_of_ringEquiv {k' L F F' M : Type*} [Field k']
    [Field L] [Field F] [Field F'] [Field M]
    [Algebra F M] [Algebra F F'] [Algebra k' F'] [Algebra L M]
    (σ : k' ≃+* L) (τ : F' ≃+* M)
    (hστ : ∀ c, τ (algebraMap k' F' c) = algebraMap L M (σ c))
    (τ₀ : F ≃+* F) (hFτ : ∀ x, τ (algebraMap F F' x) = algebraMap F M (τ₀ x))
    (hcomp : constantCompositum F k' F' = ⊤) : constantCompositum F L M = ⊤ := by
  have hstep : ∀ x ∈ IntermediateField.adjoin F (Set.range (algebraMap k' F')),
      τ x ∈ IntermediateField.adjoin F (Set.range (algebraMap L M)) := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨c, rfl⟩ := hz
      exact IntermediateField.subset_adjoin F _ ⟨σ c, (hστ c).symm⟩
    | algebraMap f =>
      rw [hFτ]
      exact IntermediateField.algebraMap_mem _ (τ₀ f)
    | add _ _ _ _ ha hb => simpa only [map_add] using add_mem ha hb
    | mul _ _ _ _ ha hb => simpa only [map_mul] using mul_mem ha hb
    | inv _ _ ha => simpa only [map_inv₀] using inv_mem ha
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨x, rfl⟩ := τ.surjective y
  rw [constantCompositum_def]
  exact hstep x (by rw [← constantCompositum_def, hcomp]; exact IntermediateField.mem_top)

private lemma domCongr_nonneg_of_nonneg {α β : Type*} (e : α ≃ β) {D : WeilDivisor α}
    (hD : 0 ≤ D) : 0 ≤ (Finsupp.domCongr e D : WeilDivisor β) :=
  WeilDivisor.le_iff.mpr fun Q ↦ by
    simpa only [WeilDivisor.coeff, Finsupp.zero_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply] using WeilDivisor.le_iff.mp hD (e.symm Q)

private lemma domCongr_equivOfRingEquiv_refl {k L : Type*} [Field k] [Field L] [Algebra k L]
    (h : ∀ c : k, (RingEquiv.refl L) (algebraMap k L c) = algebraMap k L ((RingEquiv.refl k) c))
    (D : Divisor k L) :
    (Finsupp.domCongr (Place.equivOfRingEquiv (RingEquiv.refl k) (RingEquiv.refl L) h) D :
      Divisor k L) = D := by
  have he : Place.equivOfRingEquiv (RingEquiv.refl k) (RingEquiv.refl L) h = Equiv.refl _ :=
    Equiv.ext fun P ↦ Place.ext (Valuation.ext fun x ↦
      Place.valuation_equivOfRingEquiv (RingEquiv.refl k) (RingEquiv.refl L) h P x)
  rw [he, Finsupp.domCongr_refl]
  rfl

end ShrinkHelpers

section VeryAmple

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private lemma isScalarTower_shrink_base {k : Type u} {F : Type v} {F' : Type v'}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [Small.{v} F'] :
    IsScalarTower k F (Shrink.{v} F') :=
  ⟨fun c x y ↦ by
    apply (Shrink.algEquiv F F').injective
    have h1 : (Shrink.algEquiv F F') ((c • x) • y) = (c • x) • (Shrink.algEquiv F F') y :=
      map_smul (Shrink.algEquiv F F') (c • x) y
    have h2 : (Shrink.algEquiv k F') (c • (x • y)) = c • (x • (Shrink.algEquiv F F') y) := by
      rw [map_smul]
      exact congrArg (c • ·) (map_smul (Shrink.algEquiv F F') x y)
    have h3 : (Shrink.algEquiv F F') (c • (x • y)) = (Shrink.algEquiv k F') (c • (x • y)) := rfl
    rw [h1, h3, h2, smul_assoc]⟩

private lemma isScalarTower_shrink_left {k : Type u} {k' : Type u'} {F' : Type v'}
    [Field k] [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
    [IsScalarTower k k' F'] [Small.{u} k'] [Small.{v} F'] :
    let : Algebra (Shrink.{u} k') (Shrink.{v} F') :=
      (((Shrink.algEquiv k F').symm.toRingEquiv.toRingHom).comp
        ((algebraMap k' F').comp (Shrink.algEquiv k k').toRingEquiv.toRingHom)).toAlgebra
    IsScalarTower k (Shrink.{u} k') (Shrink.{v} F') := by
  let σ : k' ≃ₐ[k] Shrink.{u} k' := (Shrink.algEquiv k k').symm
  let τ : F' ≃ₐ[k] Shrink.{v} F' := (Shrink.algEquiv k F').symm
  let : Algebra (Shrink.{u} k') (Shrink.{v} F') :=
    ((τ.toRingEquiv.toRingHom).comp
      ((algebraMap k' F').comp σ.symm.toRingEquiv.toRingHom)).toAlgebra
  refine .of_algebraMap_eq fun c ↦ ?_
  rw [RingHom.algebraMap_toAlgebra]
  simp [σ, τ, ← IsScalarTower.algebraMap_apply k k' F']

/-- A very ample divisor satisfies `ℓ(Con D - E) + deg E = ℓ(D)` for finite constant extensions
in arbitrary universes, by shrinking them to the base universes. -/
theorem Divisor.IsVeryAmple.dim_conorm_sub_add_degree [PerfectField k] {D : Divisor k F}
    {hex : IsIntegrallyClosedIn k F} (hD : D.IsVeryAmple hex)
    {k' : Type u'} {F' : Type v'} [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
    [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F']
    (hcomp : constantCompositum F k' F' = ⊤)
    {E : Divisor k' F'} (hE0 : 0 ≤ E) (hE2 : Divisor.degree E ≤ 2) :
    (Divisor.dim (Divisor.conorm k' F' D - E) : ℤ) + Divisor.degree E = Divisor.dim D := by
  have : Small.{u} k' := small_of_finiteDimensional (K := k) (L := k')
  have : Small.{v} F' := small_of_finiteDimensional (K := F) (L := F')
  let L : Type u := Shrink.{u} k'
  let M : Type v := Shrink.{v} F'
  let σ : k' ≃ₐ[k] L := (Shrink.algEquiv k k').symm
  let τ : F' ≃ₐ[F] M := (Shrink.algEquiv F F').symm
  let : Algebra L M :=
    ((τ.toRingEquiv.toRingHom).comp
      ((algebraMap k' F').comp σ.symm.toRingEquiv.toRingHom)).toAlgebra
  have hστ : ∀ c, τ (algebraMap k' F' c) = algebraMap L M (σ c) := fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : IsScalarTower k F M := isScalarTower_shrink_base
  have : IsScalarTower k L M := isScalarTower_shrink_left
  have : FiniteDimensional k L := σ.toLinearEquiv.finiteDimensional
  have : FiniteDimensional F M := τ.toLinearEquiv.finiteDimensional
  have : Algebra.IsIntegral F F' := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral F M := Algebra.IsAlgebraic.isIntegral
  have (P : Place k F) : Finite {P' : Place L M // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq k F P).to_subtype
  have (P : Place k F) : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq k F P).to_subtype
  have hcompLM : constantCompositum F L M = ⊤ :=
    constantCompositum_eq_top_of_ringEquiv σ.toRingEquiv τ.toRingEquiv hστ (RingEquiv.refl F)
      (fun x ↦ τ.commutes x) hcomp
  let e := Place.equivOfRingEquiv σ.toRingEquiv τ.toRingEquiv hστ
  have hmain := hD.forall_dim_conorm_sub_add_degree L M hcompLM (Finsupp.domCongr e E)
    (domCongr_nonneg_of_nonneg e hE0) (by rwa [Divisor.degree_domCongr_equivOfRingEquiv])
  have hcon := conorm_domCongr_equivOfRingEquiv (RingEquiv.refl k) (RingEquiv.refl F)
    (fun _ ↦ rfl) σ.toRingEquiv τ.toRingEquiv hστ (fun x ↦ τ.commutes x) D
  have hrefl := domCongr_equivOfRingEquiv_refl (k := k) (L := F) (fun _ ↦ rfl) D
  rw [hrefl] at hcon
  rw [hcon, ← map_sub] at hmain
  dsimp only [e] at hmain
  rw [Divisor.dim_domCongr_equivOfRingEquiv σ.toRingEquiv τ.toRingEquiv hστ,
    Divisor.degree_domCongr_equivOfRingEquiv σ.toRingEquiv τ.toRingEquiv hστ] at hmain
  exact hmain

/-- Being very ample depends only on the linear equivalence class of the divisor. -/
theorem Divisor.IsVeryAmple.of_linearlyEquivalent [PerfectField k] (hF : IsFunctionField k F)
    {D D' : Divisor k F} {hex : IsIntegrallyClosedIn k F} (hD : D.IsVeryAmple hex)
    (h : (Place.orderSystem hF).LinearlyEquivalent D D') : D'.IsVeryAmple hex := by
  refine ⟨fun k' F' _ _ _ _ _ _ _ _ _ _ hcomp E hE0 hE2 ↦ ?_⟩
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hcon := Divisor.linearlyEquivalent_conorm k' F' hF hF' h
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF').mp hcon
  have hsub : (Place.orderSystem hF').LinearlyEquivalent
      (Divisor.conorm k' F' D - E) (Divisor.conorm k' F' D' - E) :=
    (Divisor.linearlyEquivalent_iff hF').mpr ⟨z, by rw [hz]; abel⟩
  rw [← Divisor.dim_eq_of_linearlyEquivalent hF' hsub, ← Divisor.dim_eq_of_linearlyEquivalent hF h]
  exact hD.forall_dim_conorm_sub_add_degree k' F' hcomp E hE0 hE2

/-- Linearly equivalent divisors are very ample together. -/
theorem Divisor.isVeryAmple_iff_of_linearlyEquivalent [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D D' : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent D D') :
    D.IsVeryAmple hex ↔ D'.IsVeryAmple hex :=
  ⟨fun hD ↦ hD.of_linearlyEquivalent hF h, fun hD' ↦ hD'.of_linearlyEquivalent hF h.symm⟩

private lemma finiteDimensional_of_ringEquiv {k k' L : Type*} [Field k] [Field k'] [Field L]
    [Algebra k' L] (σ : k ≃+* k') [FiniteDimensional k' L] :
    let : Algebra k L := ((algebraMap k' L).comp σ.toRingHom).toAlgebra
    FiniteDimensional k L := by
  let : Algebra k L := ((algebraMap k' L).comp σ.toRingHom).toAlgebra
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k') (M := L)
  refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x ∈ Submodule.span k' (s : Set L) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
    (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun c y _ hy ↦ ?_) hx
  simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, σ.apply_symm_apply] using
    Submodule.smul_mem _ (σ.symm c) hy

private lemma isVeryAmple_of_ringEquiv {k : Type u} {F : Type v} {k' : Type u'} {F' : Type v'}
    [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k' F']
    [PerfectField k] [PerfectField k']
    (σ : k ≃+* k') (τ : F ≃+* F') (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
    {hex : IsIntegrallyClosedIn k F} {D : Divisor k F} (hD : D.IsVeryAmple hex) :
    Divisor.IsVeryAmple (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D : Divisor k' F')
      (hex.of_ringEquiv σ τ h) := by
  refine ⟨fun L' M' _ _ _ _ _ _ _ _ _ _ hcomp E hE0 hE2 ↦ ?_⟩
  let : Algebra k L' := ((algebraMap k' L').comp σ.toRingHom).toAlgebra
  let : Algebra k M' := ((algebraMap k' M').comp σ.toRingHom).toAlgebra
  let : Algebra F M' := ((algebraMap F' M').comp τ.toRingHom).toAlgebra
  have : IsScalarTower k L' M' := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply k' L' M']
  have : IsScalarTower k F M' := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, h, IsScalarTower.algebraMap_apply k' F' M']
  have : FiniteDimensional k L' := finiteDimensional_of_ringEquiv σ
  have : FiniteDimensional F M' := finiteDimensional_of_ringEquiv τ
  have : Algebra.IsIntegral F M' := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral F' M' := Algebra.IsAlgebraic.isIntegral
  have (P : Place k F) : Finite {P' : Place L' M' // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq k F P).to_subtype
  have (P : Place k' F') : Finite {P' : Place L' M' // P'.restrict k' F' = P} :=
    (Place.finite_setOf_restrict_eq k' F' P).to_subtype
  have hcomp₀ : constantCompositum F L' M' = ⊤ := by
    have hstep : ∀ y ∈ IntermediateField.adjoin F' (Set.range (algebraMap L' M')),
        y ∈ IntermediateField.adjoin F (Set.range (algebraMap L' M')) := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz => exact IntermediateField.subset_adjoin F _ hz
      | algebraMap f =>
        have hf : algebraMap F' M' f = algebraMap F M' (τ.symm f) := by
          simp [RingHom.algebraMap_toAlgebra]
        rw [hf]
        exact IntermediateField.algebraMap_mem _ (τ.symm f)
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | mul _ _ _ _ ha hb => exact mul_mem ha hb
      | inv _ _ ha => exact inv_mem ha
    refine eq_top_iff.mpr fun y _ ↦ ?_
    rw [constantCompositum_def]
    exact hstep y (by rw [← constantCompositum_def, hcomp]; exact IntermediateField.mem_top)
  have hcon := conorm_domCongr_equivOfRingEquiv σ τ h (RingEquiv.refl L') (RingEquiv.refl M')
    (fun _ ↦ rfl) (fun _ ↦ by simp [RingHom.algebraMap_toAlgebra]) D
  have hrefl := domCongr_equivOfRingEquiv_refl (k := L') (L := M') (fun _ ↦ rfl)
    (Divisor.conorm L' M' D)
  rw [hrefl] at hcon
  rw [hcon, Divisor.dim_domCongr_equivOfRingEquiv]
  exact hD.dim_conorm_sub_add_degree hcomp₀ hE0 hE2

/-- Being very ample is invariant under semilinear field isomorphisms carrying the constant fields
onto one another. -/
theorem Divisor.isVeryAmple_congr_equivOfRingEquiv [PerfectField k] {k' : Type u'} {F' : Type v'}
    [Field k'] [Field F'] [Algebra k' F'] [PerfectField k'] (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    Divisor.IsVeryAmple (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D : Divisor k' F')
      (hex.of_ringEquiv σ τ h) ↔ D.IsVeryAmple hex := by
  have hinv : ∀ c, τ.symm (algebraMap k' F' c) = algebraMap k F (σ.symm c) := fun c ↦ by
    apply τ.injective
    simp [h]
  refine ⟨fun hD ↦ ?_, isVeryAmple_of_ringEquiv σ τ h⟩
  have hback := isVeryAmple_of_ringEquiv σ.symm τ.symm hinv hD
  have hcomp : (Finsupp.domCongr (Place.equivOfRingEquiv σ.symm τ.symm hinv)
      (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D : Divisor k' F') : Divisor k F) = D := by
    refine WeilDivisor.ext fun P ↦ ?_
    simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    congr 1
    exact Place.ext (Valuation.ext fun x ↦ by simp)
  rwa [hcomp] at hback

/-- Being very ample is invariant under `k`-algebra isomorphisms of the function field. -/
theorem _root_.AlgEquiv.isVeryAmple_domCongr_iff [PerfectField k] {F' : Type v'} [Field F']
    [Algebra k F'] (e : F ≃ₐ[k] F') (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    Divisor.IsVeryAmple (Finsupp.domCongr (Place.mapEquiv e) D : Divisor k F')
      (hex.of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)) ↔
      D.IsVeryAmple hex := by
  rw [Place.mapEquiv_eq_equivOfRingEquiv]
  exact Divisor.isVeryAmple_congr_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv _ hex D

/-- Over a perfect constant field with exact constants, a very ample divisor is base-point-free. -/
theorem Divisor.IsVeryAmple.isBasePointFree [PerfectField k] (hF : IsFunctionField k F)
    {hex : IsIntegrallyClosedIn k F} {D : Divisor k F} (hD : D.IsVeryAmple hex) :
    D.IsBasePointFree := by
  intro P
  have : Algebra.IsSeparable k P.ResidueField := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨F', k', _, _, hcomp, hdeg⟩ :=
    Place.exists_constantCompositum_eq_top_and_forall_degree_eq_one hF hex P
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  have : Algebra.IsIntegral F F' := Algebra.IsAlgebraic.isIntegral
  have (Q : Place k F) : Finite {P' : Place k' F' // P'.restrict k F = Q} :=
    (Place.finite_setOf_restrict_eq k F Q).to_subtype
  obtain ⟨P', hP'⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have hP'deg : P'.degree = 1 := hdeg P' hP'
  have hE := hD.dim_conorm_sub_add_degree hcomp
    (WeilDivisor.ofPoint_nonneg P') (by rw [Divisor.degree_ofPoint, hP'deg]; norm_num)
  rw [Divisor.degree_ofPoint, hP'deg] at hE
  have hle : Divisor.conorm k' F' (D - WeilDivisor.ofPoint P) ≤
      Divisor.conorm k' F' D - WeilDivisor.ofPoint P' := by
    rw [map_sub]
    refine sub_le_sub_left (WeilDivisor.le_iff.mpr fun Q ↦ ?_) _
    rw [Divisor.coeff_conorm]
    rcases eq_or_ne Q P' with rfl | hne
    · rw [show Q.restrict k F = P from hP', WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_self, mul_one]
      exact_mod_cast Place.ramificationIdx_pos F Q
    · rw [WeilDivisor.coeff_ofPoint_of_ne hne]
      exact mul_nonneg (Nat.cast_nonneg _)
        (WeilDivisor.le_iff.mp (WeilDivisor.ofPoint_nonneg P) _)
  have hdimle := Divisor.dim_mono hF' hle
  rw [Divisor.dim_conorm hex hcomp hF] at hdimle
  omega

/-- Over a perfect constant field with exact constants, a very ample divisor satisfies
`ℓ(D) ≥ 2`. -/
theorem Divisor.IsVeryAmple.two_le_dim [PerfectField k] (hF : IsFunctionField k F)
    {hex : IsIntegrallyClosedIn k F} {D : Divisor k F} (hD : D.IsVeryAmple hex) :
    2 ≤ D.dim := by
  obtain ⟨P⟩ := Place.nonempty hF
  have : Algebra.IsSeparable k P.ResidueField := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨F', k', _, _, hcomp, hdeg⟩ :=
    Place.exists_constantCompositum_eq_top_and_forall_degree_eq_one hF hex P
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  obtain ⟨P', hP'⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have hP'deg : P'.degree = 1 := hdeg P' hP'
  let E : Divisor k' F' := (2 : ℤ) • WeilDivisor.ofPoint P'
  have hE0 : 0 ≤ E := smul_nonneg (by norm_num) (WeilDivisor.ofPoint_nonneg P')
  have hEdeg : Divisor.degree E = 2 := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP'deg]; norm_num
  have hE := hD.dim_conorm_sub_add_degree hcomp hE0 hEdeg.le
  rw [hEdeg] at hE
  omega

/-- Every effective divisor of degree two over an algebraically closed field is a sum of two
places. -/
theorem Divisor.exists_eq_ofPoint_add_ofPoint_of_degree_eq_two [IsAlgClosed k]
    (hF : IsFunctionField k F) {E : Divisor k F} (hE0 : 0 ≤ E) (hdeg : Divisor.degree E = 2) :
    ∃ P Q : Place k F, E = WeilDivisor.ofPoint P + WeilDivisor.ofPoint Q := by
  have hne : E ≠ 0 := fun h ↦ by simp [h] at hdeg
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hEP : WeilDivisor.ofPoint P ≤ E := WeilDivisor.le_iff.mpr fun Q ↦ by
    rcases eq_or_ne Q P with rfl | hneQ
    · rw [WeilDivisor.coeff_ofPoint_self]
      exact lt_of_le_of_ne (WeilDivisor.le_iff.mp hE0 Q)
        (Ne.symm (WeilDivisor.mem_support_iff.mp hP))
    · rw [WeilDivisor.coeff_ofPoint_of_ne hneQ]
      exact WeilDivisor.le_iff.mp hE0 Q
  have hE'0 : 0 ≤ E - WeilDivisor.ofPoint P := sub_nonneg.mpr hEP
  have hE'deg : Divisor.degree (E - WeilDivisor.ofPoint P) = 1 := by
    rw [Divisor.degree_sub, Divisor.degree_ofPoint,
      P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, hdeg]
    norm_num
  obtain ⟨Q, -, hQ⟩ := Divisor.exists_eq_ofPoint_of_degree_eq_one hF hE'0 hE'deg
  exact ⟨P, Q, by rw [← hQ]; abel⟩

private lemma dim_sub_add_degree_of_forall_dim_sub_ofPoint_eq [IsAlgClosed k]
    (hF : IsFunctionField k F) (D : Divisor k F)
    (hPQ : ∀ P Q : Place k F, (Divisor.dim (D - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) : ℤ)
      + 2 = Divisor.dim D)
    {E₀ : Divisor k F} (hE₀0 : 0 ≤ E₀) (hE₀2 : Divisor.degree E₀ ≤ 2) :
    (Divisor.dim (D - E₀) : ℤ) + Divisor.degree E₀ = Divisor.dim D := by
  have hdeg0 : 0 ≤ Divisor.degree E₀ := Divisor.degree_nonneg hE₀0
  rcases (by omega : Divisor.degree E₀ = 0 ∨ Divisor.degree E₀ = 1 ∨
      Divisor.degree E₀ = 2) with h0 | h1 | h2
  · rw [h0, (Divisor.degree_eq_zero_iff hF hE₀0).mp h0, sub_zero, add_zero]
  · obtain ⟨P, -, hP⟩ := Divisor.exists_eq_ofPoint_of_degree_eq_one hF hE₀0 h1
    rw [h1, hP]
    have hPP := hPQ P P
    have hPdeg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    have hstep1 := finrank_riemannRochSpace_add_ofPoint_le hF
      (D - WeilDivisor.ofPoint P - WeilDivisor.ofPoint P) P
      (finiteDimensional_riemannRochSpace hF _)
    have hstep2 := finrank_riemannRochSpace_add_ofPoint_le hF
      (D - WeilDivisor.ofPoint P) P (finiteDimensional_riemannRochSpace hF _)
    rw [sub_add_cancel, ← Divisor.dim_def, ← Divisor.dim_def, hPdeg] at hstep1 hstep2
    omega
  · obtain ⟨P, Q, hPQeq⟩ := Divisor.exists_eq_ofPoint_add_ofPoint_of_degree_eq_two hF hE₀0 h2
    rw [h2, hPQeq, sub_add_eq_sub_sub]
    exact hPQ P Q

private lemma isVeryAmple_of_forall_dim_sub_ofPoint_eq [IsAlgClosed k]
    (hF : IsFunctionField k F) (D : Divisor k F)
    (hPQ : ∀ P Q : Place k F, (Divisor.dim (D - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) : ℤ)
      + 2 = Divisor.dim D) : D.IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed := by
  refine ⟨fun k' F' _ _ _ _ _ _ _ _ _ _ hcomp E hE0 hE2 ↦ ?_⟩
  have : Algebra.IsIntegral k k' := (Algebra.IsAlgebraic.of_finite k k').isIntegral
  obtain ⟨hinjK, hsurjK⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k')
  have hsurjF : Function.Surjective (algebraMap F F') := by
    have hle : constantCompositum F k' F' ≤ ⊥ := by
      rw [constantCompositum_def, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := hsurjK c
      rw [← IsScalarTower.algebraMap_apply k k' F', IsScalarTower.algebraMap_apply k F F']
      exact ⟨algebraMap k F a, rfl⟩
    intro y
    exact hle (hcomp ▸ IntermediateField.mem_top)
  let σ : k ≃+* k' := RingEquiv.ofBijective (algebraMap k k') ⟨hinjK, hsurjK⟩
  let τ : F ≃+* F' := RingEquiv.ofBijective (algebraMap F F')
    ⟨(algebraMap F F').injective, hsurjF⟩
  have hστ : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c) := fun c ↦
    (IsScalarTower.algebraMap_apply k F F' c).symm.trans (IsScalarTower.algebraMap_apply k k' F' c)
  let e := Place.equivOfRingEquiv σ τ hστ
  have : Algebra.IsIntegral F F' := Algebra.IsAlgebraic.isIntegral
  have (P : Place k F) : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq k F P).to_subtype
  have hcon : Finsupp.domCongr e D = Divisor.conorm k' F' D := by
    have h := conorm_domCongr_equivOfRingEquiv (RingEquiv.refl k) (RingEquiv.refl F)
      (fun _ ↦ rfl) σ τ hστ (fun _ ↦ rfl) D
    have hrefl := domCongr_equivOfRingEquiv_refl (k := k) (L := F) (fun _ ↦ rfl) D
    rw [hrefl, Divisor.conorm_self] at h
    exact h.symm
  let E₀ : Divisor k F := Finsupp.domCongr e.symm E
  have hE₀map : Finsupp.domCongr e E₀ = E := WeilDivisor.ext fun Q ↦ by simp [E₀, WeilDivisor.coeff]
  have hE₀deg : Divisor.degree E₀ = Divisor.degree E := by
    rw [← hE₀map, Divisor.degree_domCongr_equivOfRingEquiv]
  rw [← hcon, ← hE₀map, ← map_sub, Divisor.dim_domCongr_equivOfRingEquiv,
    Divisor.degree_domCongr_equivOfRingEquiv]
  exact dim_sub_add_degree_of_forall_dim_sub_ofPoint_eq hF D hPQ
    (domCongr_nonneg_of_nonneg e.symm hE0) (hE₀deg.symm ▸ hE2)

/-- **Hartshorne's criterion over an algebraically closed constant field**: `D` is very ample
exactly when `ℓ(D - P - Q) + 2 = ℓ(D)` for all places `P` and `Q` (including `P = Q`). -/
theorem Divisor.isVeryAmple_iff_forall_dim_sub_ofPoint_eq [IsAlgClosed k]
    (hF : IsFunctionField k F) (D : Divisor k F) :
    D.IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed ↔
      ∀ P Q : Place k F, (Divisor.dim (D - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) : ℤ) + 2 =
        Divisor.dim D := by
  refine ⟨fun hD P Q ↦ ?_, isVeryAmple_of_forall_dim_sub_ofPoint_eq hF D⟩
  let E : Divisor k F := WeilDivisor.ofPoint P + WeilDivisor.ofPoint Q
  have hEdeg : Divisor.degree E = 2 := by
    rw [Divisor.degree_add, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
      Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
    norm_num
  have hcomp : constantCompositum F k F = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ (constantCompositum F k F).algebraMap_mem x
  have h := hD.dim_conorm_sub_add_degree hcomp
    (add_nonneg (WeilDivisor.ofPoint_nonneg P) (WeilDivisor.ofPoint_nonneg Q)) hEdeg.le
  rw [Divisor.conorm_self, hEdeg] at h
  simpa only [E, sub_add_eq_sub_sub] using h

end VeryAmple

section Criteria

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- **Divisors of degree at least `2g` are base-point-free**. -/
theorem Divisor.isBasePointFree_of_two_mul_genus_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) ≤ Divisor.degree D) : D.IsBasePointFree := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hdegW : Divisor.degree W = 2 * (genus k F : ℤ) - 2 := hW.degree_eq hF hex
  have hneg : Divisor.degree (W - D) < 0 := by
    rw [Divisor.degree_sub, hdegW]
    omega
  have hWD0 : Divisor.dim (W - D) = 0 := Divisor.dim_eq_zero_of_degree_neg hF hneg
  have hRRD := Divisor.isRiemannRochDivisor_iff.mp hW D
  rw [hWD0, Nat.cast_zero, add_zero] at hRRD
  intro P
  have hRRDP := Divisor.isRiemannRochDivisor_iff.mp hW (D - WeilDivisor.ofPoint P)
  have heq : W - (D - WeilDivisor.ofPoint P) = W - D + WeilDivisor.ofPoint P := by abel
  rw [heq, Divisor.degree_sub, Divisor.degree_ofPoint] at hRRDP
  have hbound : (Divisor.dim (W - D + WeilDivisor.ofPoint P) : ℤ) < P.degree := by
    by_cases hbot : riemannRochSpace (W - D + WeilDivisor.ofPoint P) = ⊥
    · have hzero : Divisor.dim (W - D + WeilDivisor.ofPoint P) = 0 := by
        rw [Divisor.dim_def, hbot, finrank_bot]
      rw [hzero, Nat.cast_zero]
      exact_mod_cast P.one_le_degree_of_isFunctionField hF
    · have hle := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hbot
      rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex, Divisor.degree_add,
        Divisor.degree_sub, hdegW, Divisor.degree_ofPoint] at hle
      omega
  omega

/-- **Divisors of degree at least `2g + 1` are very ample**, over a perfect constant field with
exact constants. -/
theorem Divisor.isVeryAmple_of_two_mul_genus_add_one_le [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree D) : D.IsVeryAmple hex := by
  refine ⟨fun k' F' _ _ _ _ _ _ _ _ _ _ hcomp E _ hE2 ↦ ?_⟩
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hex' : IsIntegrallyClosedIn k' F' := hex.of_constantCompositum_eq_top hcomp
  have hg : genus k' F' = genus k F := genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp
  have hdegD : Divisor.degree (Divisor.conorm k' F' D) = Divisor.degree D :=
    Divisor.degree_conorm_of_constantCompositum_eq_top hF hex hcomp D
  have hdimD : (Divisor.conorm k' F' D).dim = D.dim := Divisor.dim_conorm hex hcomp hF D
  have hhigh1 : 2 * (genus k' F' : ℤ) - 1 ≤ Divisor.degree (Divisor.conorm k' F' D - E) := by
    rw [Divisor.degree_sub, hdegD, hg]
    omega
  have hhigh2 : 2 * (genus k' F' : ℤ) - 1 ≤ Divisor.degree (Divisor.conorm k' F' D) := by
    rw [hdegD, hg]
    omega
  have h1 := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hF' hex' hhigh1
  have h2 := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hF' hex' hhigh2
  rw [Divisor.degree_sub, hdegD] at h1
  rw [hdimD, hdegD] at h2
  omega

/-- **In genus at least one, every canonical divisor is base-point-free**. -/
theorem Divisor.isBasePointFree_of_isRiemannRochDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) : W.IsBasePointFree := by
  intro P
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW (WeilDivisor.ofPoint P)
  have hWdim : W.dim = genus k F := hW.dim_eq hF hex
  rw [Divisor.degree_ofPoint] at hRR
  have hdimle : Divisor.dim (WeilDivisor.ofPoint P) ≤ P.degree := by
    have hupper := Divisor.dim_le_degree_posPart_add_one hF hex (WeilDivisor.ofPoint P)
    rw [posPart_eq_self.mpr (WeilDivisor.ofPoint_nonneg P),
      Divisor.degree_ofPoint] at hupper
    by_contra hlt
    push Not at hlt
    have heq : Divisor.dim (WeilDivisor.ofPoint P) = P.degree + 1 := by omega
    by_cases hdeg : (P.degree : ℤ) ≤ 2 * genus k F - 2
    · have hcl := Divisor.two_mul_dim_le_degree_add_two hF hex (D := WeilDivisor.ofPoint P)
        (by rw [Divisor.degree_ofPoint]; exact Int.natCast_nonneg P.degree)
        (by rw [Divisor.degree_ofPoint]; exact hdeg)
      rw [Divisor.degree_ofPoint, heq] at hcl
      have hP : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
      omega
    · have hhigh := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        hF hex (D := WeilDivisor.ofPoint P) (by rw [Divisor.degree_ofPoint]; omega)
      rw [Divisor.degree_ofPoint, heq] at hhigh
      omega
  omega

end Criteria

end TauCeti

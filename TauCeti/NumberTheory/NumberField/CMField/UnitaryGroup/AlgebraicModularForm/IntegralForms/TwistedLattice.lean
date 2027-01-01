/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.WeylTwistedLattice
import TauCeti.NumberTheory.Height.FamilyOverPairs.IntegralScalars
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Pairing

/-!
# Twisted lattices of integral algebraic modular forms

Let `E` be a CM field with CM type `Φ`, and let `lift t` be a family of linear maps from a complex
vector space `U` into the forms of weight `(μ, e)`, level `K t` and character `χ t` on the standard
definite hermitian space. This file builds the twisted lattice of these lifts in which integrality
at a prime-adic pair `ι` is read through the gauge: the integral vectors at `t` and `ι` are the
integral forms `Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom (K t) (χ t)`, those of gauge at
most `1` at every finite adelic point. The archimedean data are the class coordinates and the Gram
matrix of `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms`.

The two lattices differ in their integral vectors. In `weylTwistedLatticeOfLevelForms`, a form is
integral when the Weyl coordinates of its values at the chosen class representatives are integral.
The condition here does not refer to representatives. For a level integral at the induced primes it
is the integrality of the coordinates at any representatives that are integral at these primes
(`TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep`).

That these data form a twisted lattice is the bound
`TauCeti.CMType.norm_map_levelClassInnerProductSpace_inner_le_one` on the class inner product of a
form integral at the conjugate pair `ι.conj` and a form integral at `ι`.

## Main definitions

* `TauCeti.CMType.twistedLatticeOfIntegralForms`: the twisted lattice of a family of lifts into
  algebraic modular forms at varying character levels, with integrality read through the gauge.

## Main results

* `TauCeti.CMType.mem_integral_twistedLatticeOfIntegralForms_iff`: the integral vectors at a twist
  are the integral forms of its level and character.
* `TauCeti.CMType.mem_integralVectors_twistedLatticeOfIntegralForms_iff`: a source vector is
  integral at a pair exactly when its lift is an integral form at every allowed level.
* `TauCeti.CMType.smul_mem_integralVectors_twistedLatticeOfIntegralForms`: scaling a source vector
  by `a` with `‖ι.iso a‖ * c ≤ 1` gives an integral vector whenever every allowed lift has gauge at
  most `c`.
* `TauCeti.CMType.twistedLatticeOfIntegralForms_normSqAt`: the conjugate squared norm is the sum
  over classes of the Gram norms of the conjugated Weyl coordinates.
* `TauCeti.CMType.twistedLatticeOfIntegralForms_normSqAt_eq_weylLevelFormNormSqAt`: at a free
  distinguished level with finitely many double cosets, the twisted-lattice `normSqAt` equals
  `weylLevelFormNormSqAt` of the distinguished lift.

## Provenance

This follows `New.Data.targetLattice`, `New.Data.mem_integralVectors_targetLattice` and
`New.Data.normSqAt_targetLattice` of `New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`. The levels, the characters, the lifts and
the allowed rule are arbitrary here; the chains of lifts of the target forms are not built in this
file.
-/

public section
noncomputable section

open Matrix NumberField TauCeti.DualWeylModule
open scoped InnerProductSpace

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {T U : Type*} [One T] [AddCommMonoid U] [Module ℂ U]
  (K : T → Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : ∀ t, K t →* ℂ)
  [∀ t, Fintype (DoubleCoset.Quotient
    ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
    (K t : Set (finiteAdelicUnitaryGroup E (Fin n))))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e
local notation "Classes[" t "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n)))
  (K t : Set (finiteAdelicUnitaryGroup E (Fin n)))
local notation "Forms[" t "]" =>
  FramedHermitianSpace.algebraicModularFormsOfLevel X ρ (K t) (χ t)

/-- The twisted lattice of a family of lifts into the algebraic modular forms of weight `(μ, e)`
at varying character levels, in which the integral vectors at a pair `ι` are the forms of gauge at
most `1` at every finite adelic point, `TauCeti.CMType.integralFormsOfLevel`. The class coordinates
and the Gram matrix are those of `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms`. -/
def twistedLatticeOfIntegralForms (lift : ∀ t, U →ₗ[ℂ] Forms[t])
    (allowed : T → Nat.Primes → Prop) :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    TwistedLattice (fun t ↦ Forms[t]) (Classes[1] × ∀ τ, BoundedSSYT n (μ τ)) U :=
  letI : ∀ t, NormedAddCommGroup Forms[t] :=
    fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
  letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
    fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
  { (X).weylTwistedLatticeOfLevelForms (fun _ ↦ n) μ ρ K χ lift allowed with
    integral t ι _ :=
      ι.restrictIntegers (Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom (K t) (χ t))
    norm_iso_inner_le_one t ι _ φ φ' hφ hφ' := by
      -- `ι.conj` keeps the prime and composes the embedding with complex conjugation.
      rw [PrimePadicIso.mem_restrictIntegers, PrimePadicIso.conj_def] at hφ
      rw [PrimePadicIso.mem_restrictIntegers] at hφ'
      have hφ := (Φ.mem_integralFormsOfLevel μ e _ _).1 hφ
      have hφ' := (Φ.mem_integralFormsOfLevel μ e _ _).1 hφ'
      exact Φ.norm_map_levelClassInnerProductSpace_inner_le_one ι.prime ι.iso.toRingHom (d := 1)
        ((Φ.mem_integralFormsAt ..).2 fun g ↦ (mul_one g).symm ▸ hφ g)
        ((Φ.mem_integralFormsAt ..).2 fun g ↦ (mul_one g).symm ▸ hφ' g) }

-- The notations `X` and `ρ` mention section variables, so they do not elaborate in `variable`.
variable (lift : ∀ t, U →ₗ[ℂ] (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
    (Φ.schurWeightRep n μ e) (K t) (χ t))
  (allowed : T → Nat.Primes → Prop)

/-- The lift maps of the twisted lattice of integral forms are the given maps. -/
@[simp] theorem twistedLatticeOfIntegralForms_lift :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).lift = lift :=
  FramedHermitianSpace.weylTwistedLatticeOfLevelForms_lift ..

/-- The twisted lattice of integral forms uses the given rule for allowed levels. -/
@[simp] theorem twistedLatticeOfIntegralForms_allowed :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).allowed = allowed :=
  FramedHermitianSpace.weylTwistedLatticeOfLevelForms_allowed ..

/-- The archimedean coordinates of the twisted lattice of integral forms are the class coordinates
at the distinguished level, in the Weyl coordinates `WeylCoord.toCoords`. -/
@[simp] theorem twistedLatticeOfIntegralForms_coord :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).coord =
      (X).levelClassCoord ρ (K 1) (χ 1) (WeylCoord.toCoords (fun _ ↦ n) μ).toLinearMap :=
  FramedHermitianSpace.weylTwistedLatticeOfLevelForms_coord ..

open scoped Kronecker in
/-- The archimedean Gram matrix of the twisted lattice of integral forms has one copy of the
rational Gram matrix `prodGramMatrix ℚ (fun _ ↦ n) μ` per class at the distinguished level. -/
@[simp] theorem twistedLatticeOfIntegralForms_gram [DecidableEq Classes[1]] :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).gram =
      (1 : Matrix Classes[1] Classes[1] ℚ) ⊗ₖ prodGramMatrix ℚ (fun _ ↦ n) μ :=
  FramedHermitianSpace.weylTwistedLatticeOfLevelForms_gram ..

/-- At an allowed level, the integral vectors of the twisted lattice of integral forms are the
integral forms of that level and character. -/
@[simp] theorem mem_integral_twistedLatticeOfIntegralForms_iff (t : T) (ι : PrimePadicIso) :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    let L := Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed
    ∀ (ht : L.allowed t ι.primeIndex) {φ : Forms[t]}, φ ∈ L.integral t ι ht ↔
      φ ∈ Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom (K t) (χ t) :=
  fun _ _ ↦ PrimePadicIso.mem_restrictIntegers

/-- A source vector is integral at `ι` in the twisted lattice of integral forms exactly when its
lift is an integral form at every level allowed at the prime of `ι`. -/
theorem mem_integralVectors_twistedLatticeOfIntegralForms_iff (ι : PrimePadicIso) {u : U} :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    u ∈ (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).integralVectors ι ↔
      ∀ t, allowed t ι.primeIndex →
        lift t u ∈ Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom (K t) (χ t) := by
  simp only [TwistedLattice.mem_integralVectors_iff, twistedLatticeOfIntegralForms_lift,
    mem_integral_twistedLatticeOfIntegralForms_iff, twistedLatticeOfIntegralForms_allowed]

/-- Scaling a source vector `u` by `a` gives an integral vector of
`Φ.twistedLatticeOfIntegralForms` at `ι` whenever every allowed lift of `u` has Weyl gauge at most
`c` and `‖ι.iso a‖ * c ≤ 1`. -/
theorem smul_mem_integralVectors_twistedLatticeOfIntegralForms (ι : PrimePadicIso) {c : ℝ}
    {a : ℂ} (ha : ‖ι.iso a‖ * c ≤ 1) {u : U}
    (hu : ∀ t, allowed t ι.primeIndex →
      Φ.GaugeLe μ e ι.prime ι.iso.toRingHom 1 c (lift t u).val) :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    a • u ∈ (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).integralVectors ι := by
  rw [Φ.mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e K χ lift allowed ι]
  intro t ht
  rw [map_smul]
  exact (hu t ht).smul_mem_integralFormsOfLevel ha

/-- The conjugate squared norm in the twisted lattice of integral forms is the sum over the classes
of the Gram norms of the conjugated Weyl coordinates of the values of the distinguished lift. -/
theorem twistedLatticeOfIntegralForms_normSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    let value : Classes[1] → (∀ τ, BoundedSSYT n (μ τ)) → ℂ :=
      fun q A ↦ σ (((lift 1 u).val.val q.out).coords A)
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).normSqAt σ u =
      ∑ q, (star (value q) ⬝ᵥ (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ value q)).re := by
  classical
  refine Eq.trans ?_
    ((X).weylTwistedLatticeOfLevelForms_normSqAt (fun _ ↦ n) μ ρ K χ lift allowed σ u)
  simp only [TwistedLattice.normSqAt_def, twistedLatticeOfIntegralForms_lift,
    twistedLatticeOfIntegralForms_coord, twistedLatticeOfIntegralForms_gram,
    FramedHermitianSpace.weylTwistedLatticeOfLevelForms_lift,
    FramedHermitianSpace.weylTwistedLatticeOfLevelForms_coord,
    FramedHermitianSpace.weylTwistedLatticeOfLevelForms_gram]

/-- At a free distinguished level with finitely many double cosets, the conjugate squared norm of
the gauge twisted lattice `CMType.twistedLatticeOfIntegralForms` equals `weylLevelFormNormSqAt` of
the distinguished lift. -/
theorem twistedLatticeOfIntegralForms_normSqAt_eq_weylLevelFormNormSqAt
    (hfree : ∀ q : Classes[1],
      Nat.card (mackeySubgroup q.out (K 1) (X).finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).normSqAt σ u =
      (X).weylLevelFormNormSqAt (fun _ ↦ n) μ ρ (K 1) (χ 1) σ (lift 1 u) := by
  rw [Φ.twistedLatticeOfIntegralForms_normSqAt,
    ← (X).weylTwistedLatticeOfLevelForms_normSqAt (fun _ ↦ n) μ ρ K χ lift allowed,
    (X).weylTwistedLatticeOfLevelForms_normSqAt_eq_weylLevelFormNormSqAt _ _ _ _ _ _ _ hfree]

end TauCeti.CMType

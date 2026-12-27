/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ConjugateNorm
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct

/-!
# Twisted lattices of algebraic modular forms with values in a Weyl module

Specialize `TauCeti.FramedHermitianSpace.twistedLatticeOfLevelForms` to forms with values in the
Weyl coordinate space `TauCeti.DualWeylModule.WeylCoord N μ`: the coefficient coordinates are
`WeylCoord.toCoords`, the coordinates dual to the basis of products of minors, and the coefficient
Gram matrix is the rational Gram matrix `prodGramMatrix ℚ N μ` of the contravariant form. Its
positive definiteness, the identity `⟪x, y⟫ = xᴴ G y` and the integrality of its entries are the
hypotheses of the general construction. A form is then integral at an allowed level exactly when
the Weyl coordinates of its values at the class representatives are integral.

## Main definitions

* `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms`: the twisted lattice of lifts
  into Weyl-valued algebraic modular forms at varying character levels.
* `TauCeti.FramedHermitianSpace.weylLevelFormNormSqAt`: the conjugate squared norm of a Weyl-valued
  form, `levelFormNormSqAt` with `WeylCoord.toCoords` and `prodGramMatrix ℚ N μ`.

## Main results

* `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms_gram`: the archimedean Gram matrix
  is `1 ⊗ₖ prodGramMatrix ℚ N μ`.
* `TauCeti.FramedHermitianSpace.mem_integral_weylTwistedLatticeOfLevelForms_iff`: integrality
  is integrality of the Weyl coordinates of the values at the class representatives.
* `TauCeti.FramedHermitianSpace.mem_integralVectors_weylTwistedLatticeOfLevelForms_iff`: a source
  vector is integral exactly when its lifts at all allowed levels have integral Weyl coordinates.
* `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms_normSqAt`: the conjugate squared
  norm is the sum over classes of the Gram norms of the conjugated Weyl coordinates.
* `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms_normSqAt_eq`: at a free distinguished
  level, it is the conjugate squared norm `weylLevelFormNormSqAt` of the distinguished lift.

## Provenance

This adapts the coefficient data of the target lattice `New.Data.targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, namely the value coordinates
`New.LevelPlaces.LevelForm.valueCoord` and the Gram matrix `New.LevelPlaces.LevelForm.valueMetric`
of `Lib/Adelic/AutomorphicForms/PAdicGauge.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`. The lifts and the allowed rule are
arbitrary here; the target lattice itself, with the chain lifts and the allowed rule of the
`m`-fold twists, is not built in this file. The conjugate squared norm of a form adapts
`New.LevelPlaces.LevelForm.normSqAt` and `New.LevelPlaces.LevelForm.normSqAt_eq_re_valueCoord` of
`PAdicGauge.lean`.
-/

public section
noncomputable section

open Matrix NumberField TauCeti.DualWeylModule
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti

variable {Φ : Type*} [Fintype Φ] (N : Φ → ℕ) (μ : Φ → YoungDiagram)

namespace FramedHermitianSpace

variable [DecidableEq Φ] {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) (WeylCoord N μ))

/-- **Conjugate squared norm of a Weyl-valued algebraic modular form.** The specialization of
`levelFormNormSqAt` to `WeylCoord.toCoords N μ` and `prodGramMatrix ℚ N μ`. -/
abbrev weylLevelFormNormSqAt (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
    (σ : ℂ ≃+* ℂ) (φ : V.algebraicModularFormsOfLevel ρ K χ) : ℝ :=
  V.levelFormNormSqAt ρ K χ (WeylCoord.toCoords N μ).toLinearMap (prodGramMatrix ℚ N μ) σ φ

/-- The conjugate squared norm of a Weyl-valued form is the weighted class sum of the squared
`WeylCoord` norms of the coordinatewise `σ`-conjugates of its values. -/
theorem weylLevelFormNormSqAt_eq_doubleCosetClassSum_norm_sq
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ) (σ : ℂ ≃+* ℂ)
    (φ : V.algebraicModularFormsOfLevel ρ K χ) :
    V.weylLevelFormNormSqAt N μ ρ K χ σ φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦
        ‖WeylCoord.ofCoords (N := N) (μ := μ) (σ ∘ (φ.val.val g).coords)‖ ^ 2 := by
  rw [weylLevelFormNormSqAt, levelFormNormSqAt_def]
  congr 1
  funext g
  rw [WeylCoord.norm_sq_eq, prodGramMatrix_map]
  simp only [LinearEquiv.coe_toLinearMap, WeylCoord.toCoords_apply]

variable {T U : Type*} [One T] [AddCommMonoid U] [Module ℂ U]
  (K : T → Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : ∀ t, K t →* ℂ)
  [∀ t, Fintype (DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (K t : Set (finiteAdelicUnitaryGroup E ι)))]

local notation "Classes[" t "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K t : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms[" t "]" => V.algebraicModularFormsOfLevel ρ (K t) (χ t)

/-- The target lattice of lifts into algebraic modular forms with values in the Weyl coordinate
space `WeylCoord N μ` at varying character levels: `twistedLatticeOfLevelForms` with the Weyl
coordinates `WeylCoord.toCoords` and the rational Gram matrix `prodGramMatrix ℚ N μ`. -/
def weylTwistedLatticeOfLevelForms (lift : ∀ t, U →ₗ[ℂ] Forms[t])
    (allowed : T → Nat.Primes → Prop) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    TwistedLattice (fun t ↦ Forms[t]) (Classes[1] × ∀ τ, BoundedSSYT (N τ) (μ τ)) U :=
  V.twistedLatticeOfLevelForms ρ K χ lift allowed (WeylCoord.toCoords N μ).toLinearMap
    (prodGramMatrix ℚ N μ) (posDef_map_prodGramMatrix μ) WeylCoord.inner_eq_map_rat
    fun _ v _ ↦ algebraMap_prodGramMatrix_mem v.integers μ

variable (lift : ∀ t, U →ₗ[ℂ] V.algebraicModularFormsOfLevel ρ (K t) (χ t))
  (allowed : T → Nat.Primes → Prop)

/-- The lift maps of the Weyl target lattice are the given maps into the level spaces. -/
@[simp] theorem weylTwistedLatticeOfLevelForms_lift :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).lift = lift :=
  twistedLatticeOfLevelForms_lift ..

/-- The Weyl target lattice uses the given rule for allowed levels. -/
@[simp] theorem weylTwistedLatticeOfLevelForms_allowed :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).allowed = allowed :=
  twistedLatticeOfLevelForms_allowed ..

/-- The archimedean coordinates of the Weyl target lattice are the class coordinates at the
distinguished level, in the Weyl coordinates `WeylCoord.toCoords`. -/
@[simp] theorem weylTwistedLatticeOfLevelForms_coord :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).coord =
      V.levelClassCoord ρ (K 1) (χ 1) (WeylCoord.toCoords N μ).toLinearMap :=
  twistedLatticeOfLevelForms_coord ..

/-- The archimedean Gram matrix of the Weyl target lattice has one copy of the rational Gram
matrix `prodGramMatrix ℚ N μ` per class at the distinguished level. -/
@[simp] theorem weylTwistedLatticeOfLevelForms_gram [DecidableEq Classes[1]] :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).gram =
      (1 : Matrix Classes[1] Classes[1] ℚ) ⊗ₖ prodGramMatrix ℚ N μ :=
  twistedLatticeOfLevelForms_gram ..

/-- At an allowed level, a form is integral in the Weyl target lattice exactly when the Weyl
coordinates of its values at the class representatives are integral. -/
@[simp] theorem mem_integral_weylTwistedLatticeOfLevelForms_iff (t : T) (v : PrimePadicIso) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    let L := V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed
    ∀ (ht : L.allowed t v.primeIndex) {f : Forms[t]}, f ∈ L.integral t v ht ↔
      ∀ q : Classes[t], ∀ A, (f.val.val q.out).coords A ∈ v.integers := by
  intro L ht f
  simpa only [L, weylTwistedLatticeOfLevelForms, LinearEquiv.coe_toLinearMap,
    WeylCoord.toCoords_apply] using
    mem_integral_twistedLatticeOfLevelForms_iff V ρ K χ lift allowed _ _
      (posDef_map_prodGramMatrix μ) WeylCoord.inner_eq_map_rat
      (fun _ v _ ↦ algebraMap_prodGramMatrix_mem v.integers μ) t v ht (f := f)

/-- A source vector is integral in the Weyl target lattice exactly when, at every allowed level, the
Weyl coordinates of the values of its lift at the class representatives are integral. -/
theorem mem_integralVectors_weylTwistedLatticeOfLevelForms_iff (v : PrimePadicIso) {u : U} :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    u ∈ (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).integralVectors v ↔
      ∀ t, allowed t v.primeIndex → ∀ q : Classes[t], ∀ A,
        ((lift t u).val.val q.out).coords A ∈ v.integers := by
  simp only [TwistedLattice.mem_integralVectors_iff, weylTwistedLatticeOfLevelForms_lift,
    mem_integral_weylTwistedLatticeOfLevelForms_iff, weylTwistedLatticeOfLevelForms_allowed]

/-- The conjugate squared norm in the Weyl target lattice is the sum over the classes of the Gram
norms of the conjugated Weyl coordinates of the values of the distinguished lift. -/
theorem weylTwistedLatticeOfLevelForms_normSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    let value : Classes[1] → (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ :=
      fun q A ↦ σ (((lift 1 u).val.val q.out).coords A)
    (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).normSqAt σ u =
      ∑ q, (star (value q) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ value q)).re := by
  simpa only [weylTwistedLatticeOfLevelForms, prodGramMatrix_map, LinearEquiv.coe_toLinearMap,
    WeylCoord.toCoords_apply] using
    twistedLatticeOfLevelForms_normSqAt V ρ K χ lift allowed
    (WeylCoord.toCoords N μ).toLinearMap (prodGramMatrix ℚ N μ) (posDef_map_prodGramMatrix μ)
    WeylCoord.inner_eq_map_rat (fun _ v _ ↦ algebraMap_prodGramMatrix_mem v.integers μ) σ u

/-- At a free distinguished level, the conjugate squared norm of `weylTwistedLatticeOfLevelForms`
equals the conjugate squared norm `weylLevelFormNormSqAt` of the distinguished lift. -/
theorem weylTwistedLatticeOfLevelForms_normSqAt_eq
    (hfree : ∀ q : Classes[1], Nat.card (mackeySubgroup q.out (K 1) V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).normSqAt σ u =
      V.weylLevelFormNormSqAt N μ ρ (K 1) (χ 1) σ (lift 1 u) :=
  V.twistedLatticeOfLevelForms_normSqAt_eq ρ (WeylCoord.toCoords N μ).toLinearMap
    (prodGramMatrix ℚ N μ) K χ lift allowed (posDef_map_prodGramMatrix μ) WeylCoord.inner_eq_map_rat
    (fun _ v _ ↦ algebraMap_prodGramMatrix_mem v.integers μ) hfree σ u

end FramedHermitianSpace

end TauCeti

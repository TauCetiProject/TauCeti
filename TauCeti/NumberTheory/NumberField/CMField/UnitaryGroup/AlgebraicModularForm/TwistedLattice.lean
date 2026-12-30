/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ConjugateNorm
public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Twisted lattices of algebraic modular forms

For lifts to a family of character levels, the natural coordinates are the coefficient coordinates
of the values at the finite adelic class representatives. The Gram matrix for these coordinates
repeats the coefficient Gram matrix once per class. At free levels this represents the class-sum
inner product without any stabilizer denominators. Local integrality of the coefficient Gram
entries suffices to test integrality of each lift in the class coordinates. Combining
`TwistedLattice.mem_integralVectors_iff` with the class-coordinate test gives integrality
of a source vector exactly when the test succeeds for every allowed lift.

At free levels with finitely many double cosets, `levelFormNormSqAt` equals the real part of the
Gram pairing of `1 ⊗ₖ Q` on the conjugated class coordinates
(`levelFormNormSqAt_eq_re_levelClassCoord`), and the twisted-lattice `normSqAt` agrees with
`levelFormNormSqAt` of the distinguished lift
(`twistedLatticeOfLevelForms_normSqAt_eq_levelFormNormSqAt`).

This is the class-coordinate construction of `New.Data.targetLattice` in
`New/Reduction/IntegralTargetForms.lean` and `New.LevelPlaces.LevelForm.normSqAt_eq_re_valueCoord`
in `Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section
noncomputable section

open Matrix NumberField
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

section Coordinates

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ) {J : Type*}

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- Coefficient coordinates of the values at the chosen finite adelic class representatives. -/
def levelClassCoord (e : W →ₗ[ℂ] (J → ℂ)) : Forms →ₗ[ℂ] (Classes × J → ℂ) :=
  LinearMap.pi fun i ↦ ((LinearMap.proj i.2).comp e).comp
    (((LinearMap.proj i.1).comp (WithLp.linearEquiv 2 ℂ (Classes → W)).toLinearMap).comp
      (V.levelClassEval ρ K χ))

/-- The `(q, j)` coordinate is the `j`th coefficient of the value at `q.out`. -/
@[simp] theorem levelClassCoord_apply (e : W →ₗ[ℂ] (J → ℂ))
    (f : Forms) (q : Classes) (j : J) :
    V.levelClassCoord ρ K χ e f (q, j) = e (f.val.val q.out) j := by
  simp only [levelClassCoord, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv, levelClassEval_apply]

/-- At a free level with finitely many double cosets, `levelFormNormSqAt` is the real part of the
Gram pairing of the block-diagonal matrix `1 ⊗ₖ Q` on the conjugated class coordinates
`σ ∘ V.levelClassCoord ρ K χ e φ`. -/
theorem levelFormNormSqAt_eq_re_levelClassCoord [Fintype Classes] [DecidableEq Classes]
    [Fintype J] (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      (star (σ ∘ V.levelClassCoord ρ K χ e φ) ⬝ᵥ
        (((1 : Matrix Classes Classes ℂ) ⊗ₖ Q.map (algebraMap ℚ ℂ)) *ᵥ
          (σ ∘ V.levelClassCoord ρ K χ e φ))).re := by
  rw [V.levelFormNormSqAt_eq_sum_of_free ρ K χ e Q hfree,
    Matrix.dotProduct_one_kronecker_mulVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.star_def, Function.comp_def, levelClassCoord_apply]

end Coordinates

section InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ) {J : Type*}

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- The class inner product has block diagonal Gram matrix, with one coefficient Gram matrix
per class. No positivity condition on the whole coordinate space is needed for this identity. -/
theorem levelClassInnerProductSpace_inner_eq_dotProduct
    [Fintype (DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)))]
    [DecidableEq (DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)))]
    [Fintype J] (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℂ)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q *ᵥ e y)) (f g : Forms) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    letI := V.levelClassInnerProductSpace ρ K χ
    ⟪f, g⟫_ℂ = star (V.levelClassCoord ρ K χ e f) ⬝ᵥ
      (((1 : Matrix Classes Classes ℂ) ⊗ₖ Q) *ᵥ V.levelClassCoord ρ K χ e g) := by
  rw [V.levelClassInnerProductSpace_inner, Matrix.dotProduct_one_kronecker_mulVec]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simpa only [Pi.star_def, levelClassCoord_apply] using
    hinner (f.val.val q.out) (g.val.val q.out)

end InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  {T J U : Type*} [One T] [Fintype J] [AddCommMonoid U] [Module ℂ U]
  (K : T → Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : ∀ t, K t →* ℂ)
  [∀ t, Fintype (DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (K t : Set (finiteAdelicUnitaryGroup E ι)))]

local notation "Classes[" t "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K t : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms[" t "]" => V.algebraicModularFormsOfLevel ρ (K t) (χ t)

/-- The twisted lattice of lifts into algebraic modular forms at varying character levels.
Its integral vectors are tested in the class coordinates of each allowed lift. The norm on each
space of forms is the unweighted class norm, which is the class-sum norm at free levels. -/
def twistedLatticeOfLevelForms (lift : ∀ t, U →ₗ[ℂ] Forms[t]) (allowed : T → Nat.Primes → Prop)
    (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (hpos : (Q.map (algebraMap ℚ ℂ)).PosDef)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (hQ : ∀ t (v : PrimePadicIso), allowed t v.primeIndex → ∀ i j,
      algebraMap ℚ ℂ (Q i j) ∈ v.integers) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    TwistedLattice (fun t ↦ Forms[t]) (Classes[1] × J) U := by
  classical
  letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
  letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
  refine TwistedLattice.ofIntegralGram lift allowed (fun t ↦ V.levelClassCoord ρ (K t) (χ t) e)
    (fun t ↦ (1 : Matrix Classes[t] Classes[t] ℚ) ⊗ₖ Q) ?_ ?_ ?_
  · simpa only [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)] using
      hpos.one_kronecker (m := Classes[1])
  · intro t f g
    simpa only [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)] using
      V.levelClassInnerProductSpace_inner_eq_dotProduct ρ (K t) (χ t) e _ hinner f g
  · intro t v ht i j
    by_cases hij : i.1 = j.1
    · simpa [kronecker_apply, Matrix.one_apply, hij] using hQ t v ht i.2 j.2
    · simp [hij]

variable (lift : ∀ t, U →ₗ[ℂ] V.algebraicModularFormsOfLevel ρ (K t) (χ t))
  (allowed : T → Nat.Primes → Prop) (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
  (hpos : (Q.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
  (hQ : ∀ t (v : PrimePadicIso), allowed t v.primeIndex → ∀ i j,
    algebraMap ℚ ℂ (Q i j) ∈ v.integers)

/-- The lift maps of the twisted lattice are the given maps into the level spaces. -/
@[simp] theorem twistedLatticeOfLevelForms_lift :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).lift = lift := by
  simp only [twistedLatticeOfLevelForms, TwistedLattice.ofIntegralGram_lift]

/-- The twisted lattice uses the given rule for allowed levels. -/
@[simp] theorem twistedLatticeOfLevelForms_allowed :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).allowed = allowed := by
  simp only [twistedLatticeOfLevelForms, TwistedLattice.ofIntegralGram_allowed]

/-- The archimedean coordinates are the class coordinates at the distinguished level. -/
@[simp] theorem twistedLatticeOfLevelForms_coord :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).coord =
      V.levelClassCoord ρ (K 1) (χ 1) e := by
  simp only [twistedLatticeOfLevelForms, TwistedLattice.ofIntegralGram_coord]

/-- The archimedean Gram matrix has one copy of `Q` per class at the distinguished level. -/
@[simp] theorem twistedLatticeOfLevelForms_gram [d : DecidableEq Classes[1]] :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).gram =
      (1 : Matrix Classes[1] Classes[1] ℚ) ⊗ₖ Q := by
  rw [Subsingleton.elim d (Classical.decEq Classes[1])]
  simp only [twistedLatticeOfLevelForms, TwistedLattice.ofIntegralGram_gram]

/-- At an allowed level, a form is integral exactly when its class coordinates are integral. -/
@[simp] theorem mem_integral_twistedLatticeOfLevelForms_iff (t : T) (v : PrimePadicIso) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    let L := V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ
    ∀ (ht : L.allowed t v.primeIndex) {f : Forms[t]}, f ∈ L.integral t v ht ↔
      ∀ q : Classes[t], ∀ j, e (f.val.val q.out) j ∈ v.integers := by
  intro L ht f
  simp only [L, twistedLatticeOfLevelForms, TwistedLattice.mem_integral_ofIntegralGram_iff,
    Prod.forall, levelClassCoord_apply]

/-- The conjugate squared norm is the sum of the coefficient Gram norms of the conjugate
coordinate vectors of the distinguished lift, one term per class. -/
theorem twistedLatticeOfLevelForms_normSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    let value : Classes[1] → J → ℂ := fun q j ↦ σ (e ((lift 1 u).val.val q.out) j)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).normSqAt σ u =
      ∑ q, (star (value q) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ value q)).re := by
  classical
  simp only [TwistedLattice.normSqAt_def, twistedLatticeOfLevelForms_lift,
    twistedLatticeOfLevelForms_coord, twistedLatticeOfLevelForms_gram, Matrix.map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.dotProduct_one_kronecker_mulVec,
    Complex.re_sum, Pi.star_def, levelClassCoord_apply]

/-- At a free distinguished level with finitely many double cosets, the conjugate squared norm of
`u` in `twistedLatticeOfLevelForms` equals `levelFormNormSqAt` of its distinguished lift
`lift 1 u`. -/
theorem twistedLatticeOfLevelForms_normSqAt_eq_levelFormNormSqAt
    (hfree : ∀ q : Classes[1], Nat.card (mackeySubgroup q.out (K 1) V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).normSqAt σ u =
      V.levelFormNormSqAt ρ (K 1) (χ 1) e Q σ (lift 1 u) := by
  rw [V.twistedLatticeOfLevelForms_normSqAt, V.levelFormNormSqAt_eq_sum_of_free _ _ _ _ _ hfree]
  simp only [Function.comp_def]

end TauCeti.FramedHermitianSpace

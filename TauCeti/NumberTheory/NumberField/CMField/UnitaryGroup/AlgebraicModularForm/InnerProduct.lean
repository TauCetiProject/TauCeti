/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.GroupTheory.DoubleCoset.ClassSum

/-!
# The class inner product on algebraic modular forms

The evaluations at representatives of the finite adelic double cosets determine an algebraic
modular form (`levelClassEval`), and composing with a linear coordinate map gives its class
coordinates (`levelClassCoord`). Pulling back the finite `ℓ²` product gives an inner product on
the space of forms of a character level. When the level is free, this is the class sum of the
pointwise inner products. With isometric rational action and unitary level character, it is
independent of the choice of representatives.

The free-level sum is the pairing of `New.LevelPlaces.LevelForm.inner_eq_valueCoord` in
`Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section
noncomputable section

open Matrix NumberField
open scoped InnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {𝕜 W : Type*}

section Eval

variable [CommSemiring 𝕜] [AddCommGroup W] [Module 𝕜 W]
  (ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* 𝕜)

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- Evaluate a form at the chosen representative of each finite adelic double coset. -/
def levelClassEval : Forms →ₗ[𝕜] PiLp 2 (fun _ : Classes ↦ W) :=
  (WithLp.linearEquiv 2 𝕜 (Classes → W)).symm.toLinearMap.comp
    (LinearMap.pi fun q : Classes ↦ ((LinearMap.proj q.out).comp
      (Representation.coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).subtype).comp
        (V.algebraicModularFormsOfLevel ρ K χ).subtype)

/-- Each component of the evaluation map is evaluation at the associated representative. -/
@[simp] theorem levelClassEval_apply (f : Forms) (q : Classes) :
    V.levelClassEval ρ K χ f q = f.val.val q.out := (rfl)

/-- Values at the class representatives distinguish forms at the same character level. -/
theorem levelClassEval_injective : Function.Injective (V.levelClassEval ρ K χ) := by
  intro f g h
  exact V.algebraicModularFormsOfLevel_ext ρ _ DoubleCoset.out_eq' fun q ↦ by
    simpa only [levelClassEval_apply] using congrArg (fun x : PiLp 2 (fun _ : Classes ↦ W) ↦ x q) h

end Eval

section Coord

variable [CommSemiring 𝕜] [AddCommMonoid W] [Module 𝕜 W]
  (ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* 𝕜) {J : Type*}

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- Coefficient coordinates of the values at the chosen finite adelic class representatives. -/
def levelClassCoord (e : W →ₗ[𝕜] (J → 𝕜)) : Forms →ₗ[𝕜] (Classes × J → 𝕜) :=
  LinearMap.pi fun i ↦ (((LinearMap.proj i.2).comp e).comp
    ((LinearMap.proj i.1.out).comp
      (Representation.coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).subtype)).comp
    (V.algebraicModularFormsOfLevel ρ K χ).subtype

/-- The `(q, j)` coordinate is the `j`th coefficient of the value at `q.out`. -/
@[simp] theorem levelClassCoord_apply (e : W →ₗ[𝕜] (J → 𝕜))
    (f : Forms) (q : Classes) (j : J) :
    V.levelClassCoord ρ K χ e f (q, j) = e (f.val.val q.out) j := (rfl)

end Coord

section Norm

variable [CommRing 𝕜] [NormedAddCommGroup W] [Module 𝕜 W]
  (ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* 𝕜)
  [Fintype (DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)))]

/-- The norm on forms given by the square root of the sum of squared evaluation norms. -/
abbrev levelClassNormedAddCommGroup : NormedAddCommGroup (V.algebraicModularFormsOfLevel ρ K χ) :=
  NormedAddCommGroup.induced _ _ (V.levelClassEval ρ K χ) (V.levelClassEval_injective ρ K χ)

/-- The class norm is the square root of the sum of squared norms at the class representatives. -/
theorem levelClassNormedAddCommGroup_norm (f : V.algebraicModularFormsOfLevel ρ K χ) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    ‖f‖ = √(∑ q : DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)),
      ‖f.val.val q.out‖ ^ 2) := by
  -- `NormedAddCommGroup.induced` takes the norm of the image by definition;
  -- Mathlib has no separate norm lemma for this construction.
  change ‖V.levelClassEval ρ K χ f‖ = _
  simp only [PiLp.norm_eq_of_L2, levelClassEval_apply]

end Norm

variable [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  (ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* 𝕜)
  [Fintype (DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)))]

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- Pull back the finite `ℓ²` inner product along the injective class evaluation map. -/
abbrev levelClassInnerProductSpace :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    InnerProductSpace 𝕜 Forms :=
  InnerProductSpace.induced (V.levelClassEval ρ K χ)

/-- The class inner product is the sum of the inner products of the representative values. -/
theorem levelClassInnerProductSpace_inner (f g : Forms) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    letI := V.levelClassInnerProductSpace ρ K χ
    ⟪f, g⟫_𝕜 = ∑ q : Classes, ⟪f.val.val q.out, g.val.val q.out⟫_𝕜 := by
  rw [inner_induced_eq (𝕜 := 𝕜) f g (V.levelClassEval ρ K χ), PiLp.inner_apply]
  simp only [levelClassEval_apply]

/-- With isometric rational action and unitary level character, the sum of inner products does
not depend on the representatives of the double cosets. -/
theorem levelClassInnerProductSpace_inner_eq_sum (f g : Forms)
    (c : Classes → finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints K (c q) = q)
    (hρ : ∀ γ : unitaryGroupOf V.gram, ∀ x y : W,
      ⟪V.coefficientRep ρ γ x, V.coefficientRep ρ γ y⟫_𝕜 = ⟪x, y⟫_𝕜)
    (hχ : ∀ k, ‖χ k‖ = 1) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    letI := V.levelClassInnerProductSpace ρ K χ
    ⟪f, g⟫_𝕜 = ∑ q : Classes, ⟪f.val.val (c q), g.val.val (c q)⟫_𝕜 := by
  rw [levelClassInnerProductSpace_inner]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨γ, hγ, k, hk, he⟩ := DoubleCoset.mk_out_eq_mul V.finiteRationalPoints K (c q)
  rw [hc q] at he
  rw [V.finiteRationalPoints_def] at hγ
  obtain ⟨a, rfl⟩ := hγ
  have hf := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp f.property
  have hg := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp g.property
  have hunit : χ ⟨k, hk⟩ * star (χ ⟨k, hk⟩) = 1 := by
    simpa only [RCLike.star_def, hχ, RCLike.ofReal_one, one_pow] using RCLike.mul_conj (χ ⟨k, hk⟩)
  have hleftf := Representation.mem_coindV.mp f.val.property a (c q)
  have hleftg := Representation.mem_coindV.mp g.val.property a (c q)
  simp only [he, hf.2 ⟨k, hk⟩, hg.2 ⟨k, hk⟩, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← RCLike.star_def, hunit, one_mul, hleftf, hleftg, hρ]

/-- When the stabilizers are trivial the weighted class sum is the class inner product. -/
theorem levelClassInnerProductSpace_inner_eq_doubleCosetClassSum (f g : Forms)
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    letI := V.levelClassInnerProductSpace ρ K χ
    ⟪f, g⟫_𝕜 = doubleCosetClassSum V.finiteRationalPoints K
      (fun a ↦ ⟪f.val.val a, g.val.val a⟫_𝕜) := by
  rw [levelClassInnerProductSpace_inner, doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

end TauCeti.FramedHermitianSpace

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule

/-!
# Transfer through the projection of a point lattice

An upper bound on the intersection of a finite adelic point lattice with a summand
controls the image of the reference lattice under a map on that summand. This uses
self-duality of the ambient lattices: test the proposed image against the target
lattice and pull the test vector back through the adjoints. Only the ambient
self-duality is needed, not double duality on the projected lattices.

The application to shortening a string is the lower-bound step of
`New.Grading.smul_latticeMinus_le_of_map_latticePlus` in
[lsernau/grh-lean, `New/UpperBound/Seesaw/Sandwich.lean`][sandwich].

[sandwich]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Sandwich.lean
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ}

local notation "A" => 𝔸ᶠ[E]
local notation "O" => FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- Every linear map between the finite adelic realizations has an adjoint for their
Hermitian pairings. `IsAdjointPair` is applied to the flipped forms so their first variable
is linear. -/
theorem exists_isAdjointPair_finiteForm (V : FramedHermitianSpace E s)
    (V' : FramedHermitianSpace E t) (f : (ι → A) →ₗ[A] (κ → A)) :
    ∃ g : (κ → A) →ₗ[A] (ι → A), V.finiteForm.flip.IsAdjointPair V'.finiteForm.flip f g := by
  let J := V.gram.map (algebraMap E A)
  let J' := V'.gram.map (algebraMap E A)
  have hJ : IsUnit J := V.isUnit_gram.map (algebraMap E A).mapMatrix
  refine ⟨(J⁻¹ * (f.toMatrix'ᴴ * J')).mulVecLin, fun x y ↦ ?_⟩
  -- Take conjugates so that the source Gram matrix multiplies the proposed adjoint on the left.
  apply star_injective
  rw [LinearMap.flip_apply, LinearMap.flip_apply, V'.star_finiteForm, V.star_finiteForm,
    V'.finiteForm_def, V.finiteForm_def, ← f.toMatrix'_mulVec x, star_mulVec, dotProduct_mulVec,
    vecMul_vecMul, ← dotProduct_mulVec, Matrix.mulVecLin_apply, mulVec_mulVec]
  have hcancel : V.gram.map (algebraMap E A) * J⁻¹ = 1 :=
    J.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det J).1 hJ)
  rw [← Matrix.mul_assoc, hcancel, Matrix.one_mul]

/-- If scaling the moved point lattice on an orthogonal summand by `a` places it in the
reference lattice, then any map on that summand whose `b`-scaled image of the moved lattice
is integral in the target lattice has `star a * b`-scaled integral image on the reference
lattice. The image is taken after projection to the summand; no containment of the entire
moved lattice in the reference lattice is required. -/
theorem smul_map_projection_finiteLattice_le_of_smul_inf_le (V : FramedHermitianSpace E s)
    (V' : FramedHermitianSpace E t) {W Q : Submodule A (ι → A)} (h : IsCompl W Q)
    (hQ : Q ≤ W.orthogonalBilin V.finiteForm) (f : (ι → A) →ₗ[A] (κ → A))
    (x x₀ : finiteAdelicUnitaryGroup E ι) (y : finiteAdelicUnitaryGroup E κ) {a b : A}
    (hbound : a • (V.finiteLattice x ⊓ W.restrictScalars O) ≤ V.finiteLattice x₀)
    (himage : b • (V.finiteLattice x).map ((f ∘ₗ W.projection Q h).restrictScalars O) ≤
      V'.finiteLattice y) :
    (star a * b) • (V.finiteLattice x₀).map ((f ∘ₗ W.projection Q h).restrictScalars O) ≤
      V'.finiteLattice y := by
  obtain ⟨g, hg⟩ := V.exists_isAdjointPair_finiteForm V' f
  let p := W.projection Q h
  have hp (v : ι → A) : p v ∈ W := by
    rw [← W.range_projection h]
    exact LinearMap.mem_range_self _ v
  have hpair (v : ι → A) (z : κ → A) : V.finiteForm (p (g z)) v = V'.finiteForm z (f (p v)) := by
    calc
      V.finiteForm (p (g z)) v = V.finiteForm (p (g z)) (p v) :=
        (V.finiteForm.apply_projection_of_le_orthogonalBilin h hQ (hp _) _).symm
      _ = V.finiteForm (g z) (p v) := by
        apply star_injective
        simpa only [V.star_finiteForm] using
          V.finiteForm.apply_projection_of_le_orthogonalBilin h hQ (hp _) (g z)
      _ = _ := (hg _ _).symm
  intro u hu
  obtain ⟨_, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  rw [V'.mem_finiteLattice_iff_finiteForm]
  intro z hz
  -- Pull `z` back through the adjoints and use the bound on the intersection.
  have htest (r : A) (w : ι → A) :
      V.finiteForm (star r • p (g z)) w = V'.finiteForm z (r • f (p w)) := by
    simp only [map_smulₛₗ, starRingEnd_apply, star_star, LinearMap.smul_apply, RingHom.id_apply,
      hpair]
  have hzₓ : star b • p (g z) ∈ V.finiteLattice x := by
    rw [V.mem_finiteLattice_iff_finiteForm]
    intro w hw
    rw [← V.star_finiteForm, star_mem_integralAdeles_iff, htest]
    exact V'.finiteForm_mem_integralAdeles y hz
      (himage (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.mem_map_of_mem hw)))
  have hz₀ : a • star b • p (g z) ∈ V.finiteLattice x₀ :=
    hbound (Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.mem_inf.mpr ⟨hzₓ, W.smul_mem _ (hp _)⟩))
  have hs : star (star a * b) = a * star b := by simp [star_mul, mul_comm]
  rw [smul_smul, ← hs] at hz₀
  simpa only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, htest] using
    V.finiteForm_mem_integralAdeles x₀ hz₀ hv

/-- One step of the string-lattice bound. If the image of the reference projection under the
string map contains `c • L` and its `star q / c` multiple sends the moved projection into the
next point's lattice, then `star q ^ (k + 1) • L` lies in that lattice. In the string application,
`L` is the intersection of the next reference lattice with its string summand. -/
theorem star_pow_smul_le_finiteLattice_of_map_projection (V : FramedHermitianSpace E s)
    (V' : FramedHermitianSpace E t) {W Q : Submodule A (ι → A)} (h : IsCompl W Q)
    (hQ : Q ≤ W.orthogonalBilin V.finiteForm) (f : (ι → A) →ₗ[A] (κ → A))
    (x x₀ : finiteAdelicUnitaryGroup E ι) (y : finiteAdelicUnitaryGroup E κ)
    (L : Submodule O (κ → A)) (q : A) (c : Aˣ) (k : ℕ)
    (hbound : q ^ k • (V.finiteLattice x ⊓ W.restrictScalars O) ≤ V.finiteLattice x₀)
    (href : (c : A) • L ≤ (V.finiteLattice x₀).map ((f ∘ₗ W.projection Q h).restrictScalars O))
    (hmove : (star q * (↑c⁻¹ : A)) •
      (V.finiteLattice x).map ((f ∘ₗ W.projection Q h).restrictScalars O) ≤ V'.finiteLattice y) :
    star q ^ (k + 1) • L ≤ V'.finiteLattice y := by
  have htransfer :=
    V.smul_map_projection_finiteLattice_le_of_smul_inf_le V' h hQ f x x₀ y hbound hmove
  have hscaled := (smul_le_smul_left (star (q ^ k) * (star q * (↑c⁻¹ : A))) href).trans htransfer
  rwa [smul_smul, star_pow, mul_assoc (star q ^ k), mul_assoc (star q), Units.inv_mul,
    mul_one, ← pow_succ] at hscaled

end TauCeti.FramedHermitianSpace

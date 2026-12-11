/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic

/-!
# Transfer through the projection of a point lattice

An upper bound on the intersection of a finite adelic point lattice with a summand
controls the image of the reference lattice under a map on that summand. This uses
self-duality of the ambient lattices: test the proposed image against the target
lattice and pull the test vector back through the adjoints
(`TauCeti.FramedHermitianSpace.exists_isAdjointPair_finiteForm`). Only the ambient
self-duality is needed, not double duality on the projected lattices. We write `Λ_x` for
`V.finiteLattice x` and `Λ'_y` for `V'.finiteLattice y`.

## Provenance

* The lower-bound step of `New.Grading.smul_latticeMinus_le_of_map_latticePlus` in
  `grh/src/New/UpperBound/Seesaw/Sandwich.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0), the shortening of a string.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #50923](https://github.com/TauCetiProject/TauCeti/pull/50923).
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ}

local notation "A" => 𝔸ᶠ[E]
local notation "O" => FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- Let `W` be a summand whose complement `Q` is orthogonal to it for the finite form, and `p`
the projection onto `W` along `Q`. If `a` times the intersection of `Λ_x` with `W` lies in
`Λ_{x₀}`, and `b` times the image of `Λ_x` under `f ∘ p` lies in `Λ'_y`, then `star a * b` times
the image of `Λ_{x₀}` under `f ∘ p` lies in `Λ'_y`. No containment of all of `Λ_x` in `Λ_{x₀}`
is required. -/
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
  have hpair (v : ι → A) (z : κ → A) : V.finiteForm (p (g z)) v = V'.finiteForm z (f (p v)) := by
    calc
      V.finiteForm (p (g z)) v = V.finiteForm (p (g z)) (p v) :=
        (V.finiteForm.apply_projection_of_le_orthogonalBilin h hQ
          (W.projection_apply_mem h _) _).symm
      _ = V.finiteForm (g z) (p v) := by
        apply star_injective
        simpa only [V.star_finiteForm] using
          V.finiteForm.apply_projection_of_le_orthogonalBilin h hQ (W.projection_apply_mem h _)
            (g z)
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
      (Submodule.mem_inf.mpr ⟨hzₓ, W.smul_mem _ (W.projection_apply_mem h _)⟩))
  have hs : star (star a * b) = a * star b := by simp [star_mul, mul_comm]
  rw [smul_smul, ← hs] at hz₀
  simpa only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, htest] using
    V.finiteForm_mem_integralAdeles x₀ hz₀ hv

/-- Let `W` be a summand whose complement `Q` is orthogonal to it for the finite form, and `p`
the projection onto `W` along `Q`. If `q ^ k` times the intersection of `Λ_x` with `W` lies in
`Λ_{x₀}`, the image of `Λ_{x₀}` under `f ∘ p` contains `c • L` for a unit `c`, and
`star q * c⁻¹` times the image of `Λ_x` under `f ∘ p` lies in `Λ'_y`, then
`star q ^ (k + 1) • L ≤ Λ'_y`.

This is one step of the string-lattice bound, where `L` is the intersection of the next
reference lattice with its string summand. -/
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
  have hscalar : star (q ^ k) * (star q * (↑c⁻¹ : A)) * c = star q ^ (k + 1) := by
    simp [star_pow, pow_succ, mul_assoc]
  rwa [smul_smul, hscalar] at hscaled

end TauCeti.FramedHermitianSpace

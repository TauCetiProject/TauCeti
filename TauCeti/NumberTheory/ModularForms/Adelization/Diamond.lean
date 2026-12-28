/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Adelization.Nebentypus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Congruence
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Diamond operators on adelic lifts

Let `N ≥ 1` and let `u ∈ K₀(N)` have the lower-right entry `d ∈ (ℤ/N)^×`. On the adelic lift of a
form with nebentypus `χ`, right translation by `u` is multiplication by `χ(d)⁻¹`, whereas the
classical diamond operator `⟨d⟩` multiplies the form by `χ(d)`. So `⟨d⟩` is the *inverse* right
translation `φ ↦ (x ↦ φ(x u⁻¹))`. This holds without a nebentypus: for every form on `Γ₁(N)` with
adelic lift `φ` at level `K₁(N)`, the function `x ↦ φ(x u⁻¹)` is the adelic lift of `⟨d⟩ f`.

## Main results

* `TauCeti.AdelicGL2.IsAdelicLift.apply_ofReal_mul_ofFinite`: the value of an adelic lift at
  `g u`, for a finite part `u` that a rational matrix moves into the level.
* `TauCeti.AdelicGL2.diamond_adelize`: right translation by `u ∈ K₀(N)` multiplies the adelization
  of a form with nebentypus `χ` by `χ(d_u)⁻¹`.
* `TauCeti.AdelicGL2.diamond_adelize_inv`: right translation by `u⁻¹` multiplies it by `χ(d_u)`.
* `TauCeti.AdelicGL2.IsAdelicLift.diamondOp`, `TauCeti.AdelicGL2.IsAdelicLift.diamondOpCusp`:
  right translation by `u⁻¹` is the classical diamond operator, on all forms for `Γ₁(N)`.
* `TauCeti.AdelicGL2.adelize_diamondOp`, `TauCeti.AdelicGL2.adelize_diamondOpCusp`: the same for
  the adelization.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf),
  §6.4, Lemma 6.19 and Remark 6.20.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

/-! ### Values of a lift away from the level -/

section General

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}
  {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- **The value of an adelic lift at `g u`** for `g ∈ GL₂⁺(ℝ)` and a finite part `u` outside the
level: if `γ ∈ GL₂(ℚ)⁺` has `γ_f u ∈ J`, then `φ(g u) = η(γ_f u) ((f |ᵤ γ) |ᵤ g)(i)`. -/
theorem IsAdelicLift.apply_ofReal_mul_ofFinite (h : IsAdelicLift J η k f φ) {γ : GL (Fin 2) ℚ}
    (hγ : 0 < γ.det.val) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hu : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u ∈ J) :
    φ (ofReal g * ofFinite u) = η ⟨_, hu⟩ *
      unitarySlash k g (unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f)
        UpperHalfPlane.I := by
  have hdet : 0 < (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * g).det.val := by
    rw [map_mul, Units.val_mul, GeneralLinearGroup.val_det_map, eq_ratCast]
    exact mul_pos (by exact_mod_cast hγ) hg
  -- In `GL₂(𝔸)`, `g u = γ⁻¹ · (γ g) · (γ_f u)`.
  have key : ofReal g * ofFinite u =
      ofRat γ⁻¹ * ofReal (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * g) *
        ofFinite ((⟨_, hu⟩ : J) : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
    glEquiv.injective (by simp)
  rw [key, h.apply_mul γ⁻¹ hdet, unitarySlash_mul]

end General

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Forms with nebentypus -/

section Nebentypus

variable {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ} {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- Right translation by `u ∈ K₀(N)` multiplies an adelic lift with nebentypus `χ` by
`χ(d_u)⁻¹`. -/
theorem IsAdelicLift.mul_ofFinite_level0
    (h : IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f φ)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    φ (x * ofFinite u) = ((χ (lowerRightZMod N u))⁻¹ : ℂˣ) * φ x := by
  rw [h.mul_ofFinite, levelCharacter_apply]

/-- Right translation by `u⁻¹`, for `u ∈ K₀(N)`, multiplies an adelic lift with nebentypus `χ` by
`χ(d_u)`, the scalar by which the diamond operator `⟨d_u⟩` acts on the form. -/
theorem IsAdelicLift.mul_ofFinite_inv_level0
    (h : IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f φ)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    φ (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) =
      (χ (lowerRightZMod N u) : ℂ) * φ x := by
  have h' := h.mul_ofFinite_level0 x u⁻¹
  rwa [map_inv, map_inv, inv_inv, Subgroup.coe_inv] at h'

/-- **The diamond action on the adelization.** Let `f` have weight `k`, level `N` and nebentypus
`χ`, and let `u ∈ K₀(N)` have the lower-right entry `d_u` modulo `N`. Then right translation by `u`
multiplies the adelization of `f` by `χ(d_u)⁻¹`. -/
theorem diamond_adelize (hf : f ∈ functionCharSpace k χ) (x : GL (Fin 2) (AdeleRing ℤ ℚ))
    (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f (x * ofFinite u) =
      ((χ (lowerRightZMod N u))⁻¹ : ℂˣ) *
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f x :=
  (isAdelicLift_of_mem_functionCharSpace hf).mul_ofFinite_level0 x u

/-- **The inverse right translation is the classical normalization**: right translation by `u⁻¹`,
for `u ∈ K₀(N)`, multiplies the adelization of a form with nebentypus `χ` by `χ(d_u)`. -/
theorem diamond_adelize_inv (hf : f ∈ functionCharSpace k χ) (x : GL (Fin 2) (AdeleRing ℤ ℚ))
    (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f
        (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) =
      (χ (lowerRightZMod N u) : ℂ) *
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f x :=
  (isAdelicLift_of_mem_functionCharSpace hf).mul_ofFinite_inv_level0 x u

end Nebentypus

/-! ### All forms on `Γ₁(N)` -/

section Gamma1

variable {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- Let `φ` be an adelic lift of `f : ℍ → ℂ` at level `K₁(N)`, let `u ∈ K₀(N)` and let
`γ ∈ Γ₀(N)` have the same lower-right entry modulo `N` as `u`. Then `x ↦ φ(x u⁻¹)` is an adelic
lift of `f ∣[k] γ`. -/
theorem IsAdelicLift.mul_ofFinite_inv_of_toHomUnits_eq {f : ℍ → ℂ}
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ)
    (u : level0 ℚ (Ideal.span {(N : ℤ)})) (γ : Gamma0 N)
    (hγ : (Gamma0Map N).toHomUnits γ = lowerRightZMod N u) :
    IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k
      (f ∣[k] (mapGL ℝ (γ : SL(2, ℤ)) : GL (Fin 2) ℝ))
      fun x ↦ φ (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) where
  ofRat_mul δ x := by
    simpa only [mul_assoc] using
      h.ofRat_mul δ (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹)
  mul_ofFinite x w := by
    -- `K₁(N)` is normal in `K₀(N)`, being the kernel of the lower-right character
    let W : level0 ℚ (Ideal.span {(N : ℤ)}) := ⟨w, level1_le_level0 ℚ _ w.property⟩
    have hW : lowerRightZMod N W = 1 := lowerRightZMod_eq_one_iff.mpr w.property
    have hw : ((u * W * u⁻¹ : level0 ℚ (Ideal.span {(N : ℤ)})) :
        GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) :=
      lowerRightZMod_eq_one_iff.mp (by
        rw [map_mul, map_mul, map_inv, hW, mul_one, mul_inv_cancel])
    have hx : x * ofFinite (w : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) *
          ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹ =
        x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹ *
          ofFinite ((u * W * u⁻¹ : level0 ℚ (Ideal.span {(N : ℤ)})) :
            GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) := by
      simp [W, mul_assoc]
    have h' := h.mul_ofFinite (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) ⟨_, hw⟩
    exact (congrArg φ hx).trans (h'.trans (by simp))
  apply_ofReal g hg := by
    refine Eq.trans ?_ (unitarySlash_apply_of_det_pos k hg _ UpperHalfPlane.I)
    have hγ0 : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
        (mapGL ℚ (γ : SL(2, ℤ))) ∈ level0 ℚ (Ideal.span {(N : ℤ)}) :=
      AdelicExamples.GL2.map_mapGL_mem_of_componentGroup_eq_map
        (AdelicExamples.GL2.componentGroup_level0 N) γ.property
    have hmem : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
        (mapGL ℚ (γ : SL(2, ℤ))) * (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹ ∈
          level1 ℚ (Ideal.span {(N : ℤ)}) :=
      (lowerRightZMod_eq_one_iff (u := ⟨_, hγ0⟩ * u⁻¹)).mp (by
        rw [map_mul, map_inv, lowerRightZMod_map_mapGL, hγ, mul_inv_cancel])
    refine (h.apply_ofReal_mul_ofFinite (γ := mapGL ℚ (γ : SL(2, ℤ))) (by simp) hg hmem).trans ?_
    rw [_root_.one_apply, Units.val_one, one_mul, map_mapGL, unitarySlash_mapGL]

/-- **The diamond operator is the inverse right translation**: if `φ` is an adelic lift of a
modular form `f` for `Γ₁(N)` and `u ∈ K₀(N)`, then `x ↦ φ(x u⁻¹)` is an adelic lift of
`⟨d_u⟩ f`. -/
theorem IsAdelicLift.diamondOp {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ)
    (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k
      (TauCeti.diamondOp k (lowerRightZMod N u) f)
      fun x ↦ φ (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) := by
  obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective (lowerRightZMod N u)
  rw [coe_diamondOp k _ γ hγ f]
  exact h.mul_ofFinite_inv_of_toHomUnits_eq u γ hγ

/-- The diamond operator on cusp forms is the inverse right translation of adelic lifts. -/
theorem IsAdelicLift.diamondOpCusp {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ)
    (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k
      (TauCeti.diamondOpCusp k (lowerRightZMod N u) f)
      fun x ↦ φ (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) := by
  obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective (lowerRightZMod N u)
  rw [coe_diamondOpCusp k _ γ hγ f]
  exact h.mul_ofFinite_inv_of_toHomUnits_eq u γ hγ

/-- **The adelization of `⟨d⟩ f`** is the right translate by `u⁻¹` of the adelization of `f`, for
every `u ∈ K₀(N)` with lower-right entry `d`. -/
theorem adelize_diamondOp (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (u : level0 ℚ (Ideal.span {(N : ℤ)})) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k (diamondOp k (lowerRightZMod N u) f) x =
      adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f
        (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) :=
  (congrFun (((isAdelicLift_slashInvariantForm_Gamma1 f).diamondOp u).eq_adelize
    (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    (map_det_level1 ℚ _).ge) x).symm

/-- The adelization of `⟨d⟩ f`, for a cusp form `f`, is the right translate by `u⁻¹` of the
adelization of `f`, for every `u ∈ K₀(N)` with lower-right entry `d`. -/
theorem adelize_diamondOpCusp (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (u : level0 ℚ (Ideal.span {(N : ℤ)})) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k (diamondOpCusp k (lowerRightZMod N u) f) x =
      adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f
        (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) :=
  (congrFun (((isAdelicLift_slashInvariantForm_Gamma1 f).diamondOpCusp u).eq_adelize
    (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    (map_det_level1 ℚ _).ge) x).symm

end Gamma1

end AdelicGL2

end TauCeti

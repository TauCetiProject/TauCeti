/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Adelization.Group
public import TauCeti.NumberTheory.ModularForms.UnitarySlash
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Adelization of functions on the upper half-plane

Let `J` be a subgroup of `GL₂(𝔸_f)` over `ℚ`, let `η : J → ℂ^×` be a character and let `k` be an
integer. The rational intersection of `J` is `Γ_J = GL₂(ℚ)^+ ∩ J`. A function `f : ℍ → ℂ` **has
level `J` and character `η`** in weight `k` if

`f |ᵤ γ = η(γ_f)⁻¹ f` for all `γ ∈ Γ_J`,

where `|ᵤ` is the unitary slash `TauCeti.unitarySlash`. An **adelic lift** of `f` is a function `φ`
on `GL₂(𝔸)` with

* `φ(γ x) = φ(x)` for `γ ∈ GL₂(ℚ)`;
* `φ(x u) = η(u) φ(x)` for `u ∈ J`;
* `φ(g) = (det g)^{k/2} j(g, i)^{-k} f(g • i)` for `g ∈ GL₂⁺(ℝ)`.

This predicate is `TauCeti.AdelicGL2.IsAdelicLift J η k f φ`. A lift exists exactly when `f` has
level `J` and character `η`; then `TauCeti.AdelicGL2.adelize J η k f`, given by
`φ(γ g u) = η(u) (f |ᵤ g)(i)` and by `0` outside `GL₂(ℚ) · (GL₂⁺(ℝ) × J)`, is one. If `J` is open
and `det J` contains the everywhere-integral units, then `GL₂(𝔸) = GL₂(ℚ) · (GL₂⁺(ℝ) × J)`, and the
lift is unique.

For `Γ₀(N)` and a Dirichlet character `χ` one takes `J = K₀(N)` and `η(u) = χ(d_u)⁻¹`, and for
`Γ₁(N)` one takes `J = K₁(N)` and `η = 1`: see
`TauCeti.NumberTheory.ModularForms.Adelization.Nebentypus`.

The real factor is restricted to `GL₂⁺(ℝ)`; a decomposition with an arbitrary element of `GL₂(ℝ)`
does not give a well-defined value.

## Main definitions

* `TauCeti.AdelicGL2.levelFunctions J η k`: the functions of level `J` and character `η`.
* `TauCeti.AdelicGL2.IsAdelicLift J η k f φ`: the function `φ` is an adelic lift of `f`.
* `TauCeti.AdelicGL2.adelize J η k f`: the adelization of `f`.

## Main results

* `TauCeti.AdelicGL2.adelize_wellDefined`: the value `η(u) (f |ᵤ g)(i)` depends only on `γ g u`.
* `TauCeti.AdelicGL2.adelize_isAdelicLift`: the adelization is an adelic lift.
* `TauCeti.AdelicGL2.IsAdelicLift.mul_ofFinite_of_mem_map_ker`: an adelic lift is right invariant
  under the kernel of `η`.
* `TauCeti.AdelicGL2.IsAdelicLift.apply_ofReal_mul_ofFinite`: the value of an adelic lift at
  `g u`, for a finite part `u` that a rational matrix moves into the level.
* `TauCeti.AdelicGL2.IsAdelicLift.of_apply_mul`: a function with `φ(γ g u) = η(u) (f |ᵤ g)(i)` is an
  adelic lift of `f`, if `J` is open and `det J` contains the everywhere-integral units.
* `TauCeti.AdelicGL2.IsAdelicLift.unique`: there is at most one adelic lift, if `J` is open and
  `det J` contains the everywhere-integral units.
* `TauCeti.AdelicGL2.exists_isAdelicLift_iff`: `f` has an adelic lift exactly when it has level `J`
  and character `η`.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf),
  §6.4, Lemma 6.19 and Remark 6.20.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.SpecialLinearGroup NumberField
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

variable (J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) (η : J →* ℂˣ) (k : ℤ)

/-- The functions `f : ℍ → ℂ` of **level `J` and character `η`** in weight `k`: those with
`f |ᵤ γ = η(γ_f)⁻¹ f` for every `γ ∈ GL₂(ℚ)^+` whose image `γ_f` in `GL₂(𝔸_f)` lies in `J`. -/
def levelFunctions : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∀ γ : GL (Fin 2) ℚ, 0 < γ.det.val →
    ∀ h : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈ J,
      unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f = (η ⟨_, h⟩ : ℂ)⁻¹ • f}
  zero_mem' := by simp
  add_mem' := by
    intro f₁ f₂ h₁ h₂ γ hγ h
    rw [unitarySlash_add, h₁ γ hγ h, h₂ γ hγ h, smul_add]
  smul_mem' := by
    intro c f hf γ hγ h
    rw [unitarySlash_smul k (by rw [GeneralLinearGroup.val_det_map, eq_ratCast]; exact_mod_cast hγ),
      hf γ hγ h, smul_comm]

variable {J η k} {f f' : ℍ → ℂ} {φ φ' : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- Membership in `levelFunctions J η k`: covariance under `Γ_J` for the unitary slash. -/
theorem mem_levelFunctions_iff :
    f ∈ levelFunctions J η k ↔ ∀ γ : GL (Fin 2) ℚ, 0 < γ.det.val →
      ∀ h : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈ J,
        unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) f = (η ⟨_, h⟩ : ℂ)⁻¹ • f :=
  Iff.rfl

variable (J η k f φ) in
/-- The function `φ` on `GL₂(𝔸)` is an **adelic lift** of `f : ℍ → ℂ` for the level `J`, the
character `η` of `J` and the weight `k`: it is left `GL₂(ℚ)`-invariant, transforms by `η` under
right translation by `J`, and on `GL₂⁺(ℝ)` it is `g ↦ (det g)^{k/2} j(g, i)^{-k} f(g • i)`. -/
structure IsAdelicLift : Prop where
  /-- An adelic lift is left `GL₂(ℚ)`-invariant. -/
  ofRat_mul (γ : GL (Fin 2) ℚ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : φ (ofRat γ * x) = φ x
  /-- An adelic lift transforms by `η` under right translation by `J`. -/
  mul_ofFinite (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (u : J) : φ (x * ofFinite u) = η u * φ x
  /-- The values of an adelic lift on `GL₂⁺(ℝ)`. -/
  apply_ofReal (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) :
    φ (ofReal g) = ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      UpperHalfPlane.denom g UpperHalfPlane.I ^ (-k) * f (g • UpperHalfPlane.I)

namespace IsAdelicLift

/-- The kernel of `η`, as a subgroup of `GL₂(𝔸_f)`, fixes an adelic lift on the right. -/
theorem mul_ofFinite_of_mem_map_ker (h : IsAdelicLift J η k f φ)
    {v : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hv : v ∈ η.ker.map J.subtype)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : φ (x * ofFinite v) = φ x := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hv
  rw [Subgroup.subtype_apply, h.mul_ofFinite, MonoidHom.mem_ker.mp hu, Units.val_one, one_mul]

/-- On `GL₂⁺(ℝ)` an adelic lift of `f` is the value at `i` of the unitary slash of `f`. -/
theorem apply_ofReal_eq_unitarySlash (h : IsAdelicLift J η k f φ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) : φ (ofReal g) = unitarySlash k g f UpperHalfPlane.I := by
  rw [h.apply_ofReal g hg, unitarySlash_apply_of_det_pos k hg]

/-- **The formula for an adelic lift**: `φ(γ g u) = η(u) (f |ᵤ g)(i)` for `γ ∈ GL₂(ℚ)`,
`g ∈ GL₂⁺(ℝ)` and `u ∈ J`. -/
theorem apply_mul (h : IsAdelicLift J η k f φ) (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (u : J) :
    φ (ofRat γ * ofReal g * ofFinite u) = η u * unitarySlash k g f UpperHalfPlane.I := by
  rw [h.mul_ofFinite, h.ofRat_mul, h.apply_ofReal_eq_unitarySlash hg]

/-- **The value of an adelic lift at `g u`** for `g ∈ GL₂⁺(ℝ)` and a finite part `u` outside the
level: if `γ ∈ GL₂(ℚ)⁺` has `γ_f u ∈ J`, then `φ(g u) = η(γ_f u) ((f |ᵤ γ) |ᵤ g)(i)`. -/
theorem apply_ofReal_mul_ofFinite (h : IsAdelicLift J η k f φ) {γ : GL (Fin 2) ℚ}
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

/-- **Adelic lifts from the formula**: if `J` is open and `det J` contains the everywhere-integral
units, then a function `φ` with `φ(γ g u) = η(u) (f |ᵤ g)(i)` for `γ ∈ GL₂(ℚ)`, `g ∈ GL₂⁺(ℝ)` and
`u ∈ J` is an adelic lift of `f`. -/
theorem of_apply_mul (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)
    (h : ∀ (γ : GL (Fin 2) ℚ) (g : GL (Fin 2) ℝ) (u : J), 0 < g.det.val →
      φ (ofRat γ * ofReal g * ofFinite u) = η u * unitarySlash k g f UpperHalfPlane.I) :
    IsAdelicLift J η k f φ where
  ofRat_mul γ x := by
    obtain ⟨γ', g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet x
    rw [← mul_assoc, ← mul_assoc, ← map_mul, h _ _ _ hg, h _ _ _ hg]
  mul_ofFinite x v := by
    obtain ⟨γ', g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet x
    rw [mul_assoc, ← map_mul, ← Subgroup.coe_mul, h _ _ _ hg, h _ _ _ hg, map_mul, Units.val_mul,
      mul_assoc, mul_left_comm]
  apply_ofReal g hg := by
    simpa [unitarySlash_apply_of_det_pos k hg] using h 1 g 1 hg

/-- **Uniqueness of the adelic lift**: if `J` is open and `det J` contains the everywhere-integral
units, then two adelic lifts of `f` for the same data agree. -/
theorem unique (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)
    (h : IsAdelicLift J η k f φ) (h' : IsAdelicLift J η k f φ') : φ = φ' := by
  funext x
  obtain ⟨γ, g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet x
  rw [h.apply_mul γ hg, h'.apply_mul γ hg]

/-- The zero function lifts the zero function. -/
protected theorem zero : IsAdelicLift J η k 0 0 where
  ofRat_mul _ _ := rfl
  mul_ofFinite _ _ := by simp
  apply_ofReal _ _ := by simp

/-- Adelic lifts for a fixed character are additive. -/
protected theorem add (h : IsAdelicLift J η k f φ) (h' : IsAdelicLift J η k f' φ') :
    IsAdelicLift J η k (f + f') (φ + φ') where
  ofRat_mul γ x := by simp only [Pi.add_apply, h.ofRat_mul, h'.ofRat_mul]
  mul_ofFinite x u := by simp only [Pi.add_apply, h.mul_ofFinite, h'.mul_ofFinite, mul_add]
  apply_ofReal g hg := by
    simp only [Pi.add_apply, h.apply_ofReal g hg, h'.apply_ofReal g hg, mul_add]

/-- Adelic lifts for a fixed character are compatible with complex scalars. -/
protected theorem smul (c : ℂ) (h : IsAdelicLift J η k f φ) :
    IsAdelicLift J η k (c • f) (c • φ) where
  ofRat_mul γ x := by simp only [Pi.smul_apply, h.ofRat_mul]
  mul_ofFinite x u := by simp only [Pi.smul_apply, h.mul_ofFinite, smul_eq_mul, mul_left_comm]
  apply_ofReal g hg := by
    simp only [Pi.smul_apply, h.apply_ofReal g hg, smul_eq_mul, mul_left_comm]

/-- **Passing to a smaller level**: an adelic lift for the level `J` and the character `η` is an
adelic lift for every subgroup `J'` of `J` and the restriction of `η` to `J'`. -/
theorem mono {J' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (hJ : J' ≤ J)
    (h : IsAdelicLift J η k f φ) :
    IsAdelicLift J' (η.comp (Subgroup.inclusion hJ)) k f φ where
  ofRat_mul := h.ofRat_mul
  mul_ofFinite x u := h.mul_ofFinite x (Subgroup.inclusion hJ u)
  apply_ofReal := h.apply_ofReal

/-- An adelic lift for the level `J` and the character `η` is an adelic lift with trivial character
for every subgroup `J'` of `J` on which `η` is trivial. -/
theorem mono_of_forall_eq_one {J' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (hJ : J' ≤ J)
    (hη : ∀ u : J, (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ J' → η u = 1)
    (h : IsAdelicLift J η k f φ) : IsAdelicLift J' 1 k f φ := by
  have h' := h.mono hJ
  rwa [show η.comp (Subgroup.inclusion hJ) = 1 from
    MonoidHom.ext fun u ↦ hη (Subgroup.inclusion hJ u) u.property] at h'

/-- **A function with an adelic lift has level `J` and character `η`.** The covariance under `Γ_J`
follows from the invariance of the lift under `GL₂(ℚ)` and its covariance under `J`. -/
theorem mem_levelFunctions (h : IsAdelicLift J η k f φ) : f ∈ levelFunctions J η k := by
  intro γ hγ hγJ
  funext z
  set M := GeneralLinearGroup.map (algebraMap ℚ ℝ) γ with hM
  set s : GL (Fin 2) ℝ := mapGL ℝ z.toSL2R with hs
  have hMs : 0 < (M * s).det.val := by
    simpa only [map_mul, hs, det_mapGL, mul_one, hM, GeneralLinearGroup.val_det_map, eq_ratCast,
      Rat.cast_pos] using hγ
  -- In `GL₂(𝔸)`, the real matrix `γ s` is `γ · s · γ_f⁻¹`.
  have key : ofReal (M * s) = ofRat γ * ofReal s * ofFinite ((⟨_, hγJ⟩ : J)⁻¹ : J) :=
    glEquiv.injective (by simp [hM])
  have h₁ := h.apply_mul γ (g := s) (by simp [hs]) (⟨_, hγJ⟩ : J)⁻¹
  rw [← key, h.apply_ofReal_eq_unitarySlash hMs, unitarySlash_mul, hs, unitarySlash_toSL2R_apply_I,
    unitarySlash_toSL2R_apply_I, map_inv, Units.val_inv_eq_inv_val, mul_left_comm] at h₁
  have hy : ((√z.im : ℝ) : ℂ) ^ k ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_sqrt_ne_zero z.im_pos)
  exact mul_left_cancel₀ hy h₁

end IsAdelicLift

/-- **The adelization is well defined**: if `f` has level `J` and character `η`, the value
`η(u) (f |ᵤ g)(i)` depends only on the product `γ g u` in `GL₂(𝔸)`, for `γ ∈ GL₂(ℚ)`,
`g ∈ GL₂⁺(ℝ)` and `u ∈ J`. -/
theorem adelize_wellDefined (hf : f ∈ levelFunctions J η k) {γ γ' : GL (Fin 2) ℚ}
    {g g' : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (hg' : 0 < g'.det.val) {u u' : J}
    (h : ofRat γ * ofReal g * ofFinite u = ofRat γ' * ofReal g' * ofFinite u') :
    η u * unitarySlash k g f UpperHalfPlane.I = η u' * unitarySlash k g' f UpperHalfPlane.I := by
  obtain ⟨hreal, hfin⟩ := ofRat_mul_ofReal_mul_ofFinite_eq_iff.mp h
  set δ := γ'⁻¹ * γ
  -- The rational matrix `δ` lies in `Γ_J`.
  have hδ : 0 < δ.det.val := by
    rw [hreal, map_mul, Units.val_mul, GeneralLinearGroup.val_det_map, eq_ratCast] at hg'
    exact_mod_cast pos_of_mul_pos_left hg' hg.le
  have hδJ : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) δ ∈ J := by
    rw [← mul_inv_eq_iff_eq_mul] at hfin
    exact hfin ▸ mul_mem u'.property (inv_mem u.property)
  have hu : u' = ⟨_, hδJ⟩ * u := Subtype.ext hfin
  rw [hreal, unitarySlash_mul, mem_levelFunctions_iff.mp hf δ hδ hδJ, unitarySlash_smul k hg, hu,
    map_mul, Units.val_mul, Pi.smul_apply, smul_eq_mul]
  field_simp

variable (J η k f) in
open Classical in
/-- The **adelization** of `f : ℍ → ℂ` for the level `J`, the character `η` of `J` and the weight
`k`: the function on `GL₂(𝔸)` with `φ(γ g u) = η(u) (f |ᵤ g)(i)` for `γ ∈ GL₂(ℚ)`, `g ∈ GL₂⁺(ℝ)` and
`u ∈ J`. The value is independent of the decomposition when `f` has level `J` and character `η`
(`TauCeti.AdelicGL2.adelize_apply_mul`). At an element without such a decomposition the value is
`0`; there is no such element if `J` is open and `det J` contains the everywhere-integral units. -/
def adelize (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : ℂ :=
  if h : ∃ p : GL (Fin 2) ℚ × GL (Fin 2) ℝ × J,
      0 < p.2.1.det.val ∧ ofRat p.1 * ofReal p.2.1 * ofFinite p.2.2 = x then
    η h.choose.2.2 * unitarySlash k h.choose.2.1 f UpperHalfPlane.I
  else 0

/-- **The formula for the adelization**: `φ(γ g u) = η(u) (f |ᵤ g)(i)`. -/
theorem adelize_apply_mul (hf : f ∈ levelFunctions J η k) (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (u : J) :
    adelize J η k f (ofRat γ * ofReal g * ofFinite u) =
      η u * unitarySlash k g f UpperHalfPlane.I := by
  have h : ∃ p : GL (Fin 2) ℚ × GL (Fin 2) ℝ × J, 0 < p.2.1.det.val ∧
      ofRat p.1 * ofReal p.2.1 * ofFinite p.2.2 = ofRat γ * ofReal g * ofFinite u :=
    ⟨(γ, g, u), hg, rfl⟩
  rw [adelize, dite_eq_left h]
  exact adelize_wellDefined hf h.choose_spec.1 hg h.choose_spec.2

/-- Outside `GL₂(ℚ) · (GL₂⁺(ℝ) × J)` the adelization is `0`. -/
theorem adelize_eq_zero {x : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : ∀ (γ : GL (Fin 2) ℚ) (g : GL (Fin 2) ℝ) (u : J), 0 < g.det.val →
      ofRat γ * ofReal g * ofFinite u ≠ x) : adelize J η k f x = 0 :=
  dite_eq_right fun ⟨p, hp, h⟩ ↦ hx p.1 p.2.1 p.2.2 hp h

/-- **The adelization is an adelic lift**: if `f` has level `J` and character `η`, then
`adelize J η k f` is an adelic lift of `f`. -/
theorem adelize_isAdelicLift (hf : f ∈ levelFunctions J η k) :
    IsAdelicLift J η k f (adelize J η k f) where
  ofRat_mul γ x := by
    by_cases hx : ∃ (γ' : GL (Fin 2) ℚ) (g : GL (Fin 2) ℝ) (u : J), 0 < g.det.val ∧
        ofRat γ' * ofReal g * ofFinite u = x
    · obtain ⟨γ', g, u, hg, rfl⟩ := hx
      rw [adelize_apply_mul hf γ' hg, ← mul_assoc, ← mul_assoc, ← map_mul,
        adelize_apply_mul hf _ hg]
    · rw [adelize_eq_zero fun γ' g u hg h ↦ hx ⟨γ', g, u, hg, h⟩,
        adelize_eq_zero fun γ' g u hg h ↦ hx ⟨γ⁻¹ * γ', g, u, hg, by
          rw [map_mul, map_inv, mul_assoc, mul_assoc, ← mul_assoc (ofRat γ'), h,
            inv_mul_cancel_left]⟩]
  mul_ofFinite x v := by
    by_cases hx : ∃ (γ' : GL (Fin 2) ℚ) (g : GL (Fin 2) ℝ) (u : J), 0 < g.det.val ∧
        ofRat γ' * ofReal g * ofFinite u = x
    · obtain ⟨γ', g, u, hg, rfl⟩ := hx
      rw [adelize_apply_mul hf γ' hg, mul_assoc, ← map_mul, ← Subgroup.coe_mul,
        adelize_apply_mul hf γ' hg, map_mul, Units.val_mul, mul_assoc, mul_left_comm]
    · rw [adelize_eq_zero fun γ' g u hg h ↦ hx ⟨γ', g, u, hg, h⟩,
        adelize_eq_zero fun γ' g u hg h ↦ hx ⟨γ', g, u * v⁻¹, hg, by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ← mul_assoc, h,
            mul_inv_cancel_right]⟩, mul_zero]
  apply_ofReal g hg := by
    simpa [unitarySlash_apply_of_det_pos k hg] using adelize_apply_mul hf 1 hg 1

/-- If `J` is open and `det J` contains the everywhere-integral units, then an adelic lift of `f` is
the adelization of `f`. -/
theorem IsAdelicLift.eq_adelize (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (h : IsAdelicLift J η k f φ) :
    φ = adelize J η k f :=
  h.unique hJ hdet (adelize_isAdelicLift h.mem_levelFunctions)

/-- **Existence of the adelic lift**: a function on `ℍ` has an adelic lift exactly when it has level
`J` and character `η`. -/
theorem exists_isAdelicLift_iff :
    (∃ φ, IsAdelicLift J η k f φ) ↔ f ∈ levelFunctions J η k :=
  ⟨fun ⟨_, h⟩ ↦ h.mem_levelFunctions, fun hf ↦ ⟨_, adelize_isAdelicLift hf⟩⟩

end AdelicGL2

end TauCeti

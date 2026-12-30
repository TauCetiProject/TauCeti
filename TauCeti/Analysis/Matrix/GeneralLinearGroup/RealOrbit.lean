/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.SquareRoot
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit
import TauCeti.Topology.Instances.Matrix

/-!
# Real points of a closed complex orbit

Let `ρ` be a continuous representation of `GL ι ℂ` on `κ → ℂ` which commutes with complex
conjugation, so that it restricts to a representation of `GL ι ℝ` on `κ → ℝ`; for example `ρ` may be
an algebraic representation defined over `ℝ`. Let `w` be a real vector. If the orbit of `w` under
`GL ι ℂ` is closed, then so is its orbit under `GL ι ℝ`. The real points of the complex orbit may
form several real orbits: when `g` in `GL₁` sends `(x, y)` to `(g ^ 2 x, g⁻² y)`, the points with
`x y = 1` form one complex orbit, and two real orbits, given by the sign of `x`.

The proof shows that each real orbit is open in the set `X` of real points of the complex orbit. Let
`y` and `z` be points of `X` which are close to each other. The orbit map of `GL ι ℂ` onto the
complex orbit is open, so `z = ρ(g) y` with `g` close to `1`. Write `σ` for complex conjugation.
Then `h = g⁻¹ σ(g)` is close to `1`, fixes `y` and satisfies `σ(h) = h⁻¹`. So `h = k ^ 2` with `k`
close to `1` and `σ(k) = k⁻¹`. As `(ρ(k) + 1) (ρ(k) - 1) y = 0` and `ρ(k) + 1` is invertible, `k`
fixes `y`. Hence `z = ρ(g k) y`, and `g k` is real.

## Main results

* `TauCeti.isClosed_range_mulVec_of_isClosed_range_complex`: if the complex orbit of a real vector
  is closed, then so is its real orbit.
* `TauCeti.GeneralLinear.isClosed_range_matrixHom_mulVec_of_isClosed_range_complex`: the case of an
  algebraic representation of `GLₙ` defined over a subring of `ℝ`, or over any ring mapping to `ℝ`.

## References

* A. Borel, Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, Proposition 2.3. The proof here is different.
-/

public section

open Matrix Matrix.GeneralLinearGroup MulAction Set Topology
open scoped ComplexConjugate Matrix.Norms.Operator

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {ρ : GL ι ℝ →* GL κ ℝ} {ρ' : GL ι ℂ →* GL κ ℂ}

/-- Near the identity, an element of `GL ι ℂ` which carries a real vector `y` to a real vector
may be replaced by an element of `GL ι ℝ`. -/
private theorem eventually_exists_real_mulVec_eq (hρ' : Continuous ρ')
    (hconj : ∀ g, ρ' (GeneralLinearGroup.map (starRingEnd ℂ) g) =
      GeneralLinearGroup.map (starRingEnd ℂ) (ρ' g)) :
    ∀ᶠ g in 𝓝 (1 : GL ι ℂ), ∀ y z : κ → ℂ, conj ∘ y = y → conj ∘ z = z →
      (ρ' g : Matrix κ κ ℂ) *ᵥ y = z → ∃ r : GL ι ℝ,
        (ρ' (GeneralLinearGroup.map Complex.ofRealHom r) : Matrix κ κ ℂ) *ᵥ y = z := by
  have hc : Continuous (GeneralLinearGroup.map (n := ι) (starRingEnd ℂ)) :=
    Complex.continuous_conj.generalLinearGroup_map
  -- The `k` for which `ρ(k) + 1` is invertible form a neighbourhood of `1`.
  have hV : {k : GL ι ℂ | IsUnit ((ρ' k : Matrix κ κ ℂ) + 1)} ∈ 𝓝 1 := by
    refine (Units.isOpen.preimage ((Units.continuous_val.comp hρ').add_const 1)).mem_nhds ?_
    simp only [mem_preimage, Function.comp_apply, map_one, Units.val_one, one_add_one_eq_two]
    exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ (Matrix κ κ ℂ))
  have hh : Filter.Tendsto (fun g : GL ι ℂ ↦ g⁻¹ * GeneralLinearGroup.map (starRingEnd ℂ) g)
      (𝓝 1) (𝓝 1) := by
    simpa only [map_one, inv_one, one_mul] using
      (show Continuous fun g : GL ι ℂ ↦ g⁻¹ * GeneralLinearGroup.map (starRingEnd ℂ) g from
        continuous_inv.mul hc).tendsto 1
  filter_upwards [hh.eventually
    (Units.eventually_exists_mul_self_eq_and_map_eq_inv hc.continuousAt hV)] with g hg y z hy hz hgy
  have hcc (g : GL ι ℂ) :
      GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (starRingEnd ℂ) g) = g := by
    ext; simp
  obtain ⟨k, hkV, hkk, hk⟩ := hg (by rw [map_mul, map_inv, hcc, _root_.mul_inv_rev, inv_inv])
  -- The conjugate of `g` carries `y` to `z` as well, so `k * k` fixes `y`.
  have hgy' : (ρ' (GeneralLinearGroup.map (starRingEnd ℂ) g) : Matrix κ κ ℂ) *ᵥ y = z := by
    have h := comp_smul_eq_map_smul (starRingEnd ℂ) (ρ' g) y
    simp only [Units.smul_def, smul_eq_mulVec, hy, hgy, hz] at h
    rw [hconj, ← h]
  have hky : (ρ' k : Matrix κ κ ℂ) *ᵥ y = y := by
    have hρk : ρ' k * ρ' k = (ρ' g)⁻¹ * ρ' (GeneralLinearGroup.map (starRingEnd ℂ) g) := by
      rw [← map_mul, hkk, map_mul, map_inv]
    have hkky : (ρ' k : Matrix κ κ ℂ) *ᵥ (ρ' k : Matrix κ κ ℂ) *ᵥ y = y := by
      rw [mulVec_mulVec, ← Units.val_mul, hρk, Units.val_mul, ← mulVec_mulVec, hgy', ← hgy,
        inv_mulVec_mulVec]
    -- As `ρ(k) + 1` is invertible, it suffices that `(ρ(k) + 1) ρ(k) y = (ρ(k) + 1) y`.
    refine mulVec_injective_of_isUnit hkV ?_
    rw [add_mulVec, add_mulVec, hkky, one_mulVec, one_mulVec, add_comm]
  have hgk : GeneralLinearGroup.map (starRingEnd ℂ) (g * k) = g * k := by
    rw [map_mul, hk, mul_inv_eq_iff_eq_mul, mul_assoc, hkk, mul_inv_cancel_left]
  -- An invertible matrix fixed by complex conjugation is real.
  obtain ⟨r, hr⟩ := exists_map_eq_of_forall_map_eq (T := Unit) (ρ := fun _ ↦ starRingEnd ℂ)
    (f := Complex.ofRealHom) Complex.ofReal_injective
    (fun _ hx ↦ (Complex.conj_eq_iff_real.1 (hx ())).imp fun _ h ↦ h.symm) fun _ ↦ hgk
  exact ⟨r, by rw [hr, map_mul, Units.val_mul, ← mulVec_mulVec, hky, hgy]⟩

/-- **Closed complex orbits have closed real orbits.** Let `ρ'` be a continuous representation of
`GL ι ℂ` on `κ → ℂ` which commutes with complex conjugation, with restriction `ρ` to real matrices.
If the orbit of a real vector `w` under `GL ι ℂ` is closed in `κ → ℂ`, then its orbit under
`GL ι ℝ` is closed in `κ → ℝ`. -/
theorem isClosed_range_mulVec_of_isClosed_range_complex (hρ' : Continuous ρ')
    (hconj : ∀ g, ρ' (GeneralLinearGroup.map (starRingEnd ℂ) g) =
      GeneralLinearGroup.map (starRingEnd ℂ) (ρ' g))
    (hρ : ∀ g, ρ' (GeneralLinearGroup.map Complex.ofRealHom g) =
      GeneralLinearGroup.map Complex.ofRealHom (ρ g)) {w : κ → ℝ}
    (h : IsClosed (range fun g ↦ (ρ' g : Matrix κ κ ℂ) *ᵥ (Complex.ofReal ∘ w))) :
    IsClosed (range fun g ↦ (ρ g : Matrix κ κ ℝ) *ᵥ w) := by
  let _ : MulAction (GL ι ℂ) (κ → ℂ) := MulAction.compHom _ ρ'
  have : ContinuousSMul (GL ι ℂ) (κ → ℂ) := continuousSMul_compHom hρ'
  have hsmul (g : GL ι ℂ) (v : κ → ℂ) : (ρ' g : Matrix κ κ ℂ) *ᵥ v = g • v := by
    rw [compHom_smul_def ρ', Units.smul_def, smul_eq_mulVec]
  have hreal (g : GL ι ℝ) (v : κ → ℝ) : GeneralLinearGroup.map Complex.ofRealHom g •
      (Complex.ofReal ∘ v : κ → ℂ) = Complex.ofReal ∘ ((ρ g : Matrix κ κ ℝ) *ᵥ v) := by
    rw [← hsmul, hρ, coe_map_ofRealHom]
    exact map_ofReal_mulVec _ v
  simp only [hsmul] at h
  have hcont : Continuous fun v : κ → ℝ ↦ (Complex.ofReal ∘ v : κ → ℂ) := by fun_prop
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  -- The limit `y` lies on the complex orbit.
  have hyX : (Complex.ofReal ∘ y : κ → ℂ) ∈ orbit (GL ι ℂ) (Complex.ofReal ∘ w : κ → ℂ) := by
    refine closure_minimal ?_ (h.preimage hcont) hy
    rintro _ ⟨g, rfl⟩
    exact ⟨_, hreal g w⟩
  have hX : IsLocallyClosed (orbit (GL ι ℂ) (Complex.ofReal ∘ y : κ → ℂ)) := by
    rw [orbit_eq_iff.2 hyX]
    exact h.isLocallyClosed
  -- So points of the real orbit near `y` are of the form `ρ(r) y` with `r` real.
  have hnhds := (isOpenMap_smul_orbit_of_isLocallyClosed hX).image_mem_nhds
    (eventually_exists_real_mulVec_eq hρ' hconj)
  rw [one_smul, mem_nhds_subtype] at hnhds
  obtain ⟨U, hU, hUsub⟩ := hnhds
  obtain ⟨_, hzU, g, rfl⟩ := mem_closure_iff_nhds.1 hy _ (hcont.continuousAt.preimage_mem_nhds hU)
  obtain ⟨g', hg', hgg'⟩ := @hUsub ⟨Complex.ofReal ∘ ((ρ g : Matrix κ κ ℝ) *ᵥ w), by
    rw [orbit_eq_iff.2 hyX]; exact ⟨_, hreal g w⟩⟩ hzU
  have hconj_real (v : κ → ℝ) : conj ∘ (Complex.ofReal ∘ v) = (Complex.ofReal ∘ v : κ → ℂ) :=
    funext fun i ↦ Complex.conj_ofReal (v i)
  obtain ⟨r, hr⟩ := hg' _ _ (hconj_real y) (hconj_real _)
    ((hsmul _ _).trans (congrArg Subtype.val hgg'))
  rw [hsmul, hreal] at hr
  have hr' : (ρ r : Matrix κ κ ℝ) *ᵥ y = (ρ g : Matrix κ κ ℝ) *ᵥ w :=
    Complex.ofReal_injective.comp_left hr
  refine ⟨r⁻¹ * g, ?_⟩
  dsimp only
  rw [map_mul, Units.val_mul, ← mulVec_mulVec, ← hr', map_inv, inv_mulVec_mulVec]

/-- **Closed complex orbits of algebraic representations have closed real orbits.** Let `φ` be a
representation of `GLₙ` on `Rᵐ` for a commutative ring `R` with a homomorphism to `ℝ`. If the orbit
of a real vector `w` under `GLₙ(ℂ)` is closed in `ℂᵐ`, then its orbit under `GLₙ(ℝ)` is closed in
`ℝᵐ`. -/
theorem GeneralLinear.isClosed_range_matrixHom_mulVec_of_isClosed_range_complex {R : Type*}
    [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ] {m n : ℕ}
    (φ : coordinateHopfAlgebra R m →ₐc[R] coordinateHopfAlgebra R n) {w : Fin m → ℝ}
    (h : IsClosed (range fun g ↦
      (matrixHom φ ℂ g : Matrix (Fin m) (Fin m) ℂ) *ᵥ (Complex.ofReal ∘ w))) :
    IsClosed (range fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) := by
  have hconj : ((Complex.conjAe.toAlgHom.restrictScalars R : ℂ →ₐ[R] ℂ) : ℂ →+* ℂ) =
      starRingEnd ℂ := RingHom.ext fun x ↦ by simp
  have hreal : (IsScalarTower.toAlgHom R ℝ ℂ : ℝ →+* ℂ) = Complex.ofRealHom :=
    RingHom.ext fun x ↦ by simp
  refine isClosed_range_mulVec_of_isClosed_range_complex (continuous_matrixHom φ)
    (fun g ↦ ?_) (fun g ↦ ?_) h
  · rw [← hconj, map_matrixHom]
  · rw [← hreal, map_matrixHom]

end TauCeti

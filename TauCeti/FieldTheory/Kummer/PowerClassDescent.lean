/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.KrullTopology
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Descent of power classes

Let `E/L` be a Galois extension and `x ∈ Eˣ ⧸ (Eˣ) ^ n` an `n`-th power class. When is `x` the class
of an element of `Lˣ`? It has to be fixed by the Galois group, but this is not enough. Let `u` be a
representative of a fixed class. Then `σ u = u * v σ ^ n` for some `v σ ∈ Eˣ`, and the elements
`c σ τ` with `v σ * σ (v τ) = v (σ * τ) * c σ τ` are `n`-th roots of unity. If `L` contains the
`n`-th roots of unity they lie in `Lˣ` and form a `2`-cocycle. Its class is the image of `x` under
the connecting homomorphisms

`H⁰(Eˣ ⧸ (Eˣ) ^ n) → H¹((Eˣ) ^ n) → H²(μ_n)`

of the exact sequences `1 → (Eˣ) ^ n → Eˣ → Eˣ ⧸ (Eˣ) ^ n → 1` and `1 → μ_n → Eˣ → (Eˣ) ^ n → 1`.
This file works with the cocycles themselves: `TauCeti.IsConnectingCocycle n x c` says that `c`
arises from `x` in this way, for a locally constant `v`.

By Hilbert 90 the class `x` comes from `Lˣ` exactly when the constant cocycle `1` arises from it
(`TauCeti.isConnectingCocycle_one_iff`). If `L` contains the `n`-th roots of unity, there is an
obstruction which can be read off from any cocycle: if `x` comes from `Lˣ`, every `c` arising from
`x` satisfies `c σ τ = c τ σ` for commuting `σ` and `τ` (`TauCeti.IsConnectingCocycle.apply_comm`).

## Main definitions

* `TauCeti.IsConnectingCocycle n x c`: the function `c : Gal(E/L) → Gal(E/L) → Lˣ` arises from the
  power class `x`.

## Main results

* `TauCeti.powerClassMap_algebraMap_mem_range`: in a tower `L → K → E`, power classes of `Kˣ` coming
  from `Lˣ` map to power classes of `Eˣ` coming from `Lˣ`.
* `TauCeti.IsConnectingCocycle.pow_eq_one`, `TauCeti.IsConnectingCocycle.mul_eq_mul`,
  `TauCeti.IsConnectingCocycle.isMulCocycle₂`: a function arising from a power class is a
  `2`-cocycle with values in the `n`-th roots of unity.
* `TauCeti.IsConnectingCocycle.mul`, `TauCeti.IsConnectingCocycle.inv`: products and inverses.
* `TauCeti.IsConnectingCocycle.one_of_mem_range`: the cocycle `1` arises from the class of an
  element of `Lˣ`.
* `TauCeti.IsConnectingCocycle.inflation`: a cocycle arising from a power class of a normal
  subextension `K` inflates to a cocycle arising from its image in `Eˣ`.
* `TauCeti.IsConnectingCocycle.mul_coboundary`: changing `v` by a function with values in the `n`-th
  roots of unity of `L`.
* `TauCeti.IsConnectingCocycle.exists_eq_mul_coboundary`: if `E/L` is algebraic and `L` contains the
  `n`-th roots of unity, two cocycles arising from the same power class differ by such a change.
* `TauCeti.isConnectingCocycle_one_iff`: the cocycle `1` arises from `x` exactly when `x` is the
  class of an element of `Lˣ`.
* `TauCeti.IsConnectingCocycle.apply_comm`: if `L` contains the `n`-th roots of unity, the cocycles
  arising from the class of an element of `Lˣ` are symmetric on commuting automorphisms.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter X, §§1–3,
  for Hilbert 90 and Kummer theory.
-/

public section

open groupCohomology

namespace TauCeti

/-- In a tower `L → K → E`, if a power class of `Kˣ` is the class of a unit of `L`, so is its image
among the power classes of `Eˣ`. -/
theorem powerClassMap_algebraMap_mem_range {L K E : Type*} [CommSemiring L] [CommSemiring K]
    [CommSemiring E] [Algebra L K] [Algebra K E] [Algebra L E] [IsScalarTower L K E] {n : ℕ}
    {x : powerClassQuotient Kˣ n}
    (hx : x ∈ (powerClassMap n (Units.map (algebraMap L K : L →* K))).range) :
    powerClassMap n (Units.map (algebraMap K E : K →* E)) x ∈
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).range := by
  have hL : (Units.map (algebraMap K E : K →* E)).comp (Units.map (algebraMap L K : L →* K)) =
      Units.map (algebraMap L E : L →* E) :=
    MonoidHom.ext fun a ↦ Units.ext <| by simp [← IsScalarTower.algebraMap_apply L K E]
  exact hL ▸ powerClassMap_mem_range_comp n _ hx

variable {L E : Type*} [Field L] [Field E] [Algebra L E] {n : ℕ}

/-- The function `c : Gal(E/L) → Gal(E/L) → Lˣ` *arises from the power class* `x ∈ Eˣ ⧸ (Eˣ) ^ n`:
there are a representative `u` of `x` and a locally constant `v : Gal(E/L) → Eˣ` such that
`σ u = u * v σ ^ n` and `v σ * σ (v τ) = v (σ * τ) * c σ τ`. Then `c` is a `2`-cocycle representing
the image of `x` under the connecting homomorphisms
`H⁰(Eˣ ⧸ (Eˣ) ^ n) → H¹((Eˣ) ^ n) → H²(μ_n)`. -/
def IsConnectingCocycle (n : ℕ) (x : powerClassQuotient Eˣ n)
    (c : Gal(E/L) → Gal(E/L) → Lˣ) : Prop :=
  ∃ (u : Eˣ) (v : Gal(E/L) → Eˣ), IsLocallyConstant v ∧ powerClassHom Eˣ n u = x ∧
    (∀ σ, σ • u = u * v σ ^ n) ∧
    ∀ σ τ, v σ * σ • v τ = v (σ * τ) * Units.map (algebraMap L E : L →* E) (c σ τ)

theorem isConnectingCocycle_iff {x : powerClassQuotient Eˣ n} {c : Gal(E/L) → Gal(E/L) → Lˣ} :
    IsConnectingCocycle n x c ↔
      ∃ (u : Eˣ) (v : Gal(E/L) → Eˣ), IsLocallyConstant v ∧ powerClassHom Eˣ n u = x ∧
        (∀ σ, σ • u = u * v σ ^ n) ∧
        ∀ σ τ, v σ * σ • v τ = v (σ * τ) * Units.map (algebraMap L E : L →* E) (c σ τ) :=
  Iff.rfl

namespace IsConnectingCocycle

variable {x y : powerClassQuotient Eˣ n} {c d : Gal(E/L) → Gal(E/L) → Lˣ}

/-- A function arising from a power class has values in the `n`-th roots of unity. -/
theorem pow_eq_one (hx : IsConnectingCocycle n x c) (σ τ : Gal(E/L)) : c σ τ ^ n = 1 := by
  obtain ⟨u, v, -, -, hu, hc⟩ := hx
  -- Compute `(σ * τ) u` in two ways.
  have h : v (σ * τ) ^ n = (v σ * σ • v τ) ^ n := by
    refine mul_left_cancel (a := u) ?_
    rw [← hu, mul_smul, hu τ, smul_mul', smul_pow', hu σ, mul_pow, mul_assoc]
  rw [hc, mul_pow, left_eq_mul, ← map_pow] at h
  exact Units.map_injective (algebraMap L E).injective (h.trans (map_one _).symm)

/-- A function arising from a power class satisfies the `2`-cocycle identity for the trivial action
on `Lˣ`. -/
theorem mul_eq_mul (hx : IsConnectingCocycle n x c) (σ τ ρ : Gal(E/L)) :
    c (σ * τ) ρ * c σ τ = c τ ρ * c σ (τ * ρ) := by
  obtain ⟨u, v, -, -, -, hc⟩ := hx
  -- Expand `v σ * σ (v τ) * (σ * τ) (v ρ)` in two ways.
  have h₁ : v σ * σ • v τ * (σ * τ) • v ρ =
      v (σ * τ * ρ) * Units.map (algebraMap L E : L →* E) (c (σ * τ) ρ * c σ τ) := by
    rw [hc, mul_right_comm, hc, mul_assoc, map_mul]
  have h₂ : v σ * σ • v τ * (σ * τ) • v ρ =
      v (σ * τ * ρ) * Units.map (algebraMap L E : L →* E) (c τ ρ * c σ (τ * ρ)) := by
    rw [mul_smul, mul_assoc, ← smul_mul', hc τ, smul_mul', AlgEquiv.smul_units_map_algebraMap,
      ← mul_assoc, hc, mul_assoc, ← map_mul, mul_assoc σ, mul_comm (c τ ρ)]
  exact Units.map_injective (algebraMap L E).injective (mul_left_cancel (h₁.symm.trans h₂))

/-- A function arising from a power class, as a function to `Eˣ`, is a `2`-cocycle of `Gal(E/L)`. -/
theorem isMulCocycle₂ (hx : IsConnectingCocycle n x c) :
    IsMulCocycle₂ fun p : Gal(E/L) × Gal(E/L) ↦
      Units.map (algebraMap L E : L →* E) (c p.1 p.2) := fun σ τ ρ ↦ by
  rw [AlgEquiv.smul_units_map_algebraMap, ← map_mul, ← map_mul, hx.mul_eq_mul]

/-- Cocycles arising from two power classes multiply to one arising from the product. -/
theorem mul (hx : IsConnectingCocycle n x c) (hy : IsConnectingCocycle n y d) :
    IsConnectingCocycle n (x * y) (c * d) := by
  obtain ⟨u, v, hv, rfl, hu, hc⟩ := hx
  obtain ⟨u', v', hv', rfl, hu', hd⟩ := hy
  refine ⟨u * u', v * v', hv.mul hv', map_mul _ _ _, fun σ ↦ ?_, fun σ τ ↦ ?_⟩
  · rw [smul_mul', hu, hu', Pi.mul_apply, mul_pow, mul_mul_mul_comm]
  · simp only [Pi.mul_apply, smul_mul', map_mul]
    rw [mul_mul_mul_comm, hc, hd, mul_mul_mul_comm]

/-- The inverse of a cocycle arising from a power class arises from the inverse class. -/
theorem inv (hx : IsConnectingCocycle n x c) : IsConnectingCocycle n x⁻¹ c⁻¹ := by
  obtain ⟨u, v, hv, rfl, hu, hc⟩ := hx
  refine ⟨u⁻¹, v⁻¹, hv.inv, map_inv _ _, fun σ ↦ ?_, fun σ τ ↦ ?_⟩
  · rw [smul_inv', hu, Pi.inv_apply, inv_pow, mul_inv]
  · simp only [Pi.inv_apply, smul_inv', map_inv]
    rw [← mul_inv, hc, mul_inv]

/-- A cocycle arising from a power class can be multiplied by the coboundary of a locally constant
function with values in the `n`-th roots of unity of `L`. -/
theorem mul_coboundary (hx : IsConnectingCocycle n x c) {w : Gal(E/L) → Lˣ}
    (hw : IsLocallyConstant w) (hwn : ∀ σ, w σ ^ n = 1) :
    IsConnectingCocycle n x fun σ τ ↦ c σ τ * (w σ * w τ / w (σ * τ)) := by
  obtain ⟨u, v, hv, rfl, hu, hc⟩ := hx
  refine ⟨u, fun σ ↦ v σ * Units.map (algebraMap L E : L →* E) (w σ),
    hv.mul (hw.comp _), rfl, fun σ ↦ ?_, fun σ τ ↦ ?_⟩
  · rw [hu, mul_pow, ← map_pow, hwn, map_one, mul_one]
  · rw [smul_mul', AlgEquiv.smul_units_map_algebraMap, mul_mul_mul_comm, hc]
    dsimp only
    rw [map_mul, map_div, map_mul, mul_mul_mul_comm (v (σ * τ)) _ _ (_ / _),
      mul_div_cancel]

/-- The constant cocycle `1` arises from the class of an element of `Lˣ`. -/
theorem one_of_mem_range (hx : x ∈ (powerClassMap n (Units.map (algebraMap L E : L →* E))).range) :
    IsConnectingCocycle (L := L) n x 1 := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := powerClassHom_surjective Lˣ n y
  exact ⟨Units.map (algebraMap L E : L →* E) a, 1, .const 1, by simp,
    fun σ ↦ by rw [AlgEquiv.smul_units_map_algebraMap, Pi.one_apply, one_pow, mul_one],
    fun σ τ ↦ by simp⟩

/-- Two cocycles arising from the same power class differ by the coboundary of a function `w` with
values in the `n`-th roots of unity of `L`, which has an explicit description in terms of `v`. -/
private theorem exists_eq_mul_coboundary_aux [NeZero n] [HasEnoughRootsOfUnity L n]
    (hc : IsConnectingCocycle n x c) (hd : IsConnectingCocycle n x d) :
    ∃ (w : Gal(E/L) → Lˣ) (h : Eˣ) (v : Gal(E/L) → Eˣ), IsLocallyConstant v ∧
      (∀ σ, Units.map (algebraMap L E : L →* E) (w σ) = v σ * σ • h) ∧ (∀ σ, w σ ^ n = 1) ∧
      ∀ σ τ, c σ τ = d σ τ * (w σ * w τ / w (σ * τ)) := by
  obtain ⟨u, v, hv, hux, hu, hc⟩ := hc
  obtain ⟨u', v', hv', rfl, hu', hd⟩ := hd
  obtain ⟨h, hh⟩ : ∃ h, h ^ n = u⁻¹ * u' := by
    rw [powerClassHom_apply, powerClassHom_apply, QuotientGroup.eq, mem_powerSubgroup_iff] at hux
    exact hux
  have hinj : Function.Injective (Units.map (algebraMap L E : L →* E)) :=
    Units.map_injective (algebraMap L E).injective
  -- `σ u' = u' * v' σ ^ n` and `u' = u * h ^ n` give `(v σ * σ h) ^ n = (h * v' σ) ^ n`.
  have hpow (σ : Gal(E/L)) : (v σ * σ • h) ^ n = (h * v' σ) ^ n := by
    rw [mul_pow, mul_pow, ← smul_pow', hh, smul_mul', smul_inv', hu, hu']
    group
  choose w hw using fun σ ↦ exists_eq_algebraMap_mul_of_pow_eq (K := L) (n := n)
    (x := ((v σ * σ • h : Eˣ) : E)) (y := ((h * v' σ : Eˣ) : E)) (by exact_mod_cast hpow σ)
  replace hw (σ : Gal(E/L)) :
      v σ * σ • h = Units.map (algebraMap L E : L →* E) (w σ) * (h * v' σ) :=
    Units.ext (by simpa using hw σ)
  refine ⟨w, h, fun σ ↦ v σ * (h * v' σ)⁻¹, hv.mul (hv'.comp fun a ↦ (h * a)⁻¹),
    fun σ ↦ ?_, fun σ ↦ hinj ?_, fun σ τ ↦ hinj ?_⟩
  · rw [mul_right_comm, hw, mul_inv_cancel_right]
  · have := hpow σ
    rw [hw, mul_pow, mul_eq_right] at this
    rw [map_pow, this, map_one]
  · -- Apply `hw` to `v σ * σ (v τ) * (σ τ) h` in two ways.
    have key : v (σ * τ) * Units.map (algebraMap L E : L →* E) (c σ τ) * (σ * τ) • h =
        Units.map (algebraMap L E : L →* E) (w σ * w τ) *
          (h * (v' (σ * τ) * Units.map (algebraMap L E : L →* E) (d σ τ))) := by
      have h' : v σ * σ • (v τ * τ • h) = v (σ * τ) * Units.map (algebraMap L E : L →* E) (c σ τ) *
          (σ * τ) • h := by rw [smul_mul', ← mul_assoc, hc, mul_smul]
      rw [← h', hw, smul_mul', smul_mul', AlgEquiv.smul_units_map_algebraMap, ← hd, map_mul]
      calc v σ * (Units.map (algebraMap L E : L →* E) (w τ) * (σ • h * σ • v' τ))
          = v σ * σ • h * (Units.map (algebraMap L E : L →* E) (w τ) * σ • v' τ) := by ac_rfl
        _ = _ := by rw [hw]; ac_rfl
    rw [mul_right_comm, hw] at key
    rw [map_mul, map_div]
    refine mul_left_cancel (a := Units.map (algebraMap L E : L →* E) (w (σ * τ)) *
      (h * v' (σ * τ))) (key.trans ?_)
    rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff_mul_eq']
    simp only [mul_comm, mul_left_comm, mul_assoc]

/-- **Uniqueness of the connecting cocycle up to coboundaries.** If `E/L` is algebraic and `L`
contains the `n`-th roots of unity, two cocycles arising from the same power class differ by the
coboundary of a locally constant function with values in the `n`-th roots of unity of `L`. -/
theorem exists_eq_mul_coboundary [Algebra.IsIntegral L E] [NeZero n]
    [HasEnoughRootsOfUnity L n] (hc : IsConnectingCocycle n x c) (hd : IsConnectingCocycle n x d) :
    ∃ w : Gal(E/L) → Lˣ, IsLocallyConstant w ∧ (∀ σ, w σ ^ n = 1) ∧
      ∀ σ τ, c σ τ = d σ τ * (w σ * w τ / w (σ * τ)) := by
  obtain ⟨w, h, v, hv, hwv, hwn, hcd⟩ := exists_eq_mul_coboundary_aux hc hd
  refine ⟨w, .desc _ (Units.map (algebraMap L E : L →* E)) ?_
    (Units.map_injective (algebraMap L E).injective), hwn, hcd⟩
  have hh : IsLocallyConstant fun σ : Gal(E/L) ↦ σ • h :=
    isLocallyConstant_smul_of_isOpen_stabilizer <|
      h.stabilizer_isOpen_of_isIntegral (Algebra.IsIntegral.isIntegral _)
  have hcomp : Units.map (algebraMap L E : L →* E) ∘ w = v * fun σ ↦ σ • h := funext hwv
  exact hcomp ▸ hv.mul hh

/-- **The symmetry obstruction to descent.** Let `L` contain the `n`-th roots of unity. If the power
class `x` is the class of an element of `Lˣ`, every cocycle arising from `x` is symmetric on
commuting automorphisms `σ` and `τ`. -/
theorem apply_comm [NeZero n] [HasEnoughRootsOfUnity L n] (hc : IsConnectingCocycle n x c)
    (hx : x ∈ (powerClassMap n (Units.map (algebraMap L E : L →* E))).range) {σ τ : Gal(E/L)}
    (hστ : Commute σ τ) : c σ τ = c τ σ := by
  obtain ⟨w, -, -, -, -, -, hw⟩ := exists_eq_mul_coboundary_aux hc (one_of_mem_range hx)
  rw [hw, hw, hστ.eq, mul_comm (w σ), Pi.one_apply, Pi.one_apply, Pi.one_apply, Pi.one_apply]

/-- **Inflation.** Let `K` be an intermediate field of `E/L`, normal over `L`. A cocycle arising
from a power class of `Kˣ` gives, composed with restriction to `K`, a cocycle arising from the image
of that class in `Eˣ`. -/
theorem inflation {K : IntermediateField L E} [Normal L K] {x : powerClassQuotient Kˣ n}
    {c : Gal(K/L) → Gal(K/L) → Lˣ} (hx : IsConnectingCocycle n x c) :
    IsConnectingCocycle n (powerClassMap n (Units.map (algebraMap K E : K →* E)) x)
      fun σ τ ↦ c (AlgEquiv.restrictNormalHom K σ) (AlgEquiv.restrictNormalHom K τ) := by
  obtain ⟨u, v, hv, rfl, hu, hc⟩ := hx
  let r : Gal(E/L) →* Gal(K/L) := AlgEquiv.restrictNormalHom K
  let U := Units.map (algebraMap K E : K →* E)
  have hval : Units.map K.val.toRingHom.toMonoidHom = U :=
    MonoidHom.ext fun a ↦ Units.ext <| by simp [U]
  have hU (σ : Gal(E/L)) (a : Kˣ) : σ • U a = U (r σ • a) := by
    rw [← hval, ← K.units_map_val_restrictNormalHom, AlgEquiv.smul_units_def (r σ)]
  refine ⟨U u, fun σ ↦ U (v (r σ)),
    (hv.comp_continuous (InfiniteGalois.restrictNormalHom_continuous K)).comp _,
    by rw [powerClassHom_apply, powerClassHom_apply, powerClassMap_mk], fun σ ↦ ?_, fun σ τ ↦ ?_⟩
  · rw [hU, hu, map_mul, map_pow]
  · rw [hU, ← map_mul, hc, map_mul, ← map_mul r]
    exact congrArg _ (Units.ext <| by simp [U, r, ← IsScalarTower.algebraMap_apply L K E])

end IsConnectingCocycle

/-- **Descent of power classes.** For a Galois extension `E/L`, the constant cocycle `1` arises from
a power class of `Eˣ` exactly when that class is the class of an element of `Lˣ`. -/
theorem isConnectingCocycle_one_iff [IsGalois L E] {x : powerClassQuotient Eˣ n} :
    IsConnectingCocycle (L := L) n x 1 ↔
      x ∈ (powerClassMap n (Units.map (algebraMap L E : L →* E))).range := by
  refine ⟨?_, .one_of_mem_range⟩
  rintro ⟨u, v, hv, rfl, hu, hc⟩
  obtain ⟨h, hh⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant (f := v)
    (fun σ τ ↦ by simpa [mul_comm] using (hc σ τ).symm) hv
  -- `σ u / u = v σ ^ n = (σ h / h) ^ n`, so `u / h ^ n` is fixed by the Galois group.
  have hfix (σ : Gal(E/L)) : σ • (u / h ^ n) = u / h ^ n := by
    rw [smul_div', smul_pow', hu, ← hh, div_pow, mul_div_assoc, div_div_cancel_left, div_eq_mul_inv]
  obtain ⟨a, ha⟩ := (mem_range_iff_exists_units_map_eq (algebraMap L E) (u / h ^ n)).1 <|
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ by
      simpa only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass] using
        congrArg Units.val (hfix σ)
  refine ⟨powerClassHom Lˣ n a, ?_⟩
  rw [powerClassHom_apply, powerClassMap_mk, ha, ← powerClassHom_apply, map_div, map_pow,
    powerClassQuotient_pow_eq_one, div_one]

end TauCeti

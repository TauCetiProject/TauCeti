/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.SesquilinearForm
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.LinearAlgebra.ExteriorPower.Kernel

/-!
# Similitudes of sesquilinear forms on exterior powers

A similitude of multiplier `ν` acts on the degree `l` Gram form with multiplier `ν ^ l`.

The homomorphism `LinearMap.exteriorPowerSimilitude` acts on the Gram form and keeps track
of the multiplier. In degree two its kernel is central in rank at least three. When the
multiplier group acts faithfully, the kernel on the rank-four locus `det g = ν ^ 2` consists
precisely of scalar actions by square roots of unity. These can include more than the two
signs over a split algebra.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*,
  §5.1 and §5.2, Proposition 5.6, equations (5.7)–(5.10).
-/

public section

open Module

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {σ : R →+* R}
variable (H : M →ₛₗ[σ] M →ₗ[R] R) (S : Type*) [CommMonoid S] [DistribMulAction S R]
  [IsScalarTower S R R]

/-- The exterior representation of the similitude group. The multiplier may come from
a smaller ring of scalars, as for a Hermitian form over a quadratic extension. -/
noncomputable def exteriorPowerSimilitude (n : ℕ) :
    H.similitudeGroup S →* (H.sesqExteriorPower n).similitudeGroup S where
  toFun g := ⟨(g.val.1.exteriorPower n, g.val.2 ^ n), by
    rw [mem_similitudeGroup_iff]
    intro x y
    simp only [← LinearEquiv.coe_toLinearMap, LinearEquiv.exteriorPower_toLinearMap]
    exact sesqExteriorPower_map_map_of_similitude (f := g.val.1.toLinearMap)
      (H.similitudeGroup_map_app S g) n x y⟩
  map_one' := Subtype.ext <| Prod.ext (LinearEquiv.exteriorPower_refl n) (one_pow n)
  map_mul' g h := Subtype.ext <| Prod.ext
    (h.val.1.exteriorPower_trans g.val.1 n) (mul_pow g.val.2 h.val.2 n)

/-- The induced similitude acts by the exterior power and raises the multiplier
to the corresponding power. -/
@[simp]
theorem coe_exteriorPowerSimilitude (n : ℕ) (g : H.similitudeGroup S) :
    (H.exteriorPowerSimilitude S n g).val = (g.val.1.exteriorPower n, g.val.2 ^ n) :=
  (rfl)

/-- In rank at least three the kernel on the exterior square consists of scalar actions
squaring to one whose multiplier also squares to one. Both conditions matter for the zero
form, where the multiplier is independent of the action. -/
theorem mem_ker_exteriorPowerSimilitude_two_iff {ι : Type*} (b : Basis ι R M)
    (hι : 3 ≤ ENat.card ι) (g : H.similitudeGroup S) :
    g ∈ (H.exteriorPowerSimilitude S 2).ker ↔
      (∃ c : R, c ^ 2 = 1 ∧ g.val.1.toLinearMap = c • LinearMap.id) ∧ g.val.2 ^ 2 = 1 := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_exteriorPowerSimilitude, OneMemClass.coe_one,
    Prod.mk.injEq, Prod.fst_one, Prod.snd_one]
  rw [← LinearEquiv.toLinearMap_injective.eq_iff, LinearEquiv.exteriorPower_toLinearMap,
    LinearEquiv.one_eq_refl, LinearEquiv.refl_toLinearMap, b.exteriorPower_map_eq_id_iff hι]

/-- The exterior-square homomorphism has central kernel in rank at least three. -/
theorem ker_exteriorPowerSimilitude_two_le_center {ι : Type*} (b : Basis ι R M)
    (hι : 3 ≤ ENat.card ι) :
    (H.exteriorPowerSimilitude S 2).ker ≤ Subgroup.center (H.similitudeGroup S) := by
  intro g hg
  obtain ⟨⟨c, _, hc⟩, _⟩ := (H.mem_ker_exteriorPowerSimilitude_two_iff S b hι g).mp hg
  refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext (Prod.ext ?_ (mul_comm h.val.2 g.val.2))
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [Subgroup.coe_mul, Prod.fst_mul, mul_apply_eq_comp]
  simp only [← LinearEquiv.coe_toLinearMap, hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- On the locus `det g = ν ^ 2` in even rank at least four, the exterior-square kernel
consists exactly of scalar actions by square roots of unity. The determinant condition
makes the square of the multiplier automatic, even over rings with zero divisors. -/
theorem mem_ker_exteriorPowerSimilitude_two_iff_of_det_eq [Module.Free R M]
    [FaithfulSMul Sˣ R] (hr : 3 ≤ finrank R M) (heven : Even (finrank R M))
    (g : H.similitudeGroup S) (hd : LinearMap.det g.val.1.toLinearMap = g.val.2 ^ 2 • (1 : R)) :
    g ∈ (H.exteriorPowerSimilitude S 2).ker ↔
      ∃ c : R, c ^ 2 = 1 ∧ g.val.1.toLinearMap = c • LinearMap.id := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp at hr
  have := Module.finite_of_finrank_pos (R := R) (M := M) (by omega)
  have hι : 3 ≤ ENat.card (Fin (finrank R M)) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hr
  rw [H.mem_ker_exteriorPowerSimilitude_two_iff S (Module.finBasis R M) hι]
  refine and_iff_left_of_imp ?_
  rintro ⟨c, hc, hact⟩
  obtain ⟨n, hn⟩ := heven.two_dvd
  simp only [hact, LinearMap.det_smul, LinearMap.det_id, hn, pow_mul, hc, one_pow, mul_one] at hd
  exact eq_of_smul_eq_smul (α := R) fun x ↦ by rw [← smul_one_mul, ← hd, one_mul, one_smul]

end LinearMap

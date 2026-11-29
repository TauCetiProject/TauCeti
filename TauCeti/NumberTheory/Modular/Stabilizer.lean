/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.NumberTheory.Modular.Orbits

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-!
# Orders of the point stabilisers of the modular group

The stabiliser of a point of `ℍ` in `SL(2, ℤ)` is finite, and its order depends only on the
orbit. Off the two elliptic orbits that order is `2` — the centre `±1`, which acts trivially —
while on the orbit of `i` it is `4` and on the orbit of `ρ` it is `6`. Dividing by the centre
these are the `PSL(2, ℤ)`-orders `e_i = 2`, `e_ρ = 3` and `e_P = 1` elsewhere, the weights the
valence formula attaches to its orbits.

Finiteness, for `SL(2, ℤ)` and each of its subgroups, is the instance
`TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul` applied to the proper discontinuity
instance `TauCeti.ModularGroup.properlyDiscontinuousSMul`. The imported module
`TauCeti.NumberTheory.ModularForms.ProperlyDiscontinuous` proves the latter and re-exports the
former, together with Mathlib's instance passing proper discontinuity to subgroups.

Mathlib classifies the stabilising matrices (`ModularGroup.stabilizer_I`,
`ModularGroup.stabilizer_ρ`, `ModularGroup.stabilizer_of_ne`), but only at a point of the closed
fundamental domain `𝒟`. Added here is the passage to an arbitrary point of `ℍ`, which
`ModularGroup.exists_smul_mem_fd` and conjugation supply, together with the resulting counts.

The three orbit-level counts are stated with their hypotheses on the class of `z` in
`MulAction.orbitRel.Quotient SL(2, ℤ) ℍ`, rather than on a fundamental-domain representative,
because that is the form the valence formula's index type consumes: its non-elliptic orbits are
literally the `q` with `q ≠ ⟦i⟧` and `q ≠ ⟦ρ⟧`.

The integral trace criterion uses Mathlib's
`UpperHalfPlane.isElliptic_of_exists_smul_eq_self`, which classifies a noncentral
positive-determinant matrix fixing a point as elliptic.

## Main declarations

* `TauCeti.ModularGroup.trace_sq_lt_four_of_smul_eq_self_of_not_mem_center`: a noncentral
  integral matrix fixing a point has trace strictly between `-2` and `2`; this detects the
  absence of elliptic points in congruence subgroups via congruences on the trace.
* `TauCeti.ModularGroup.card_stabilizer_I` and `TauCeti.ModularGroup.card_stabilizer_ρ`: the
  orders `4` and `6` at the two elliptic points themselves.
* `TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_I` and
  `TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ`: the same orders everywhere on those two
  orbits.
* `TauCeti.ModularGroup.card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ`: order `2` on every
  other orbit.
* `TauCeti.ModularGroup.card_stabilizer_eq_card_center_mul_card_stabilizer_psl`,
  `Subgroup.card_stabilizer_eq_card_center_mul_card_stabilizer_effective`,
  `Subgroup.card_stabilizer_mapGL`,
  `TauCeti.ModularGroup.instFiniteStabilizerSubgroupMapGL`, and
  `TauCeti.ModularGroup.cardStabilizerOnOrbit_eq_card_center_mul_cardStabilizerOnOrbit_effective`:
  for `Γ ≤ SL(2, ℤ)`, the pointwise and orbitwise stabiliser orders in `Γ` (and its `GL(2, ℝ)`
  image) split off `{±I} ∩ Γ`, leaving the projective order in `PSL(2, ℤ)` or `PSL(2, ℝ)`.
* `TauCeti.ModularGroup.card_stabilizer_eq_two_mul_card_stabilizer_psl`: the projective order is
  the matrix one halved.
* `TauCeti.ModularGroup.card_stabilizer_psl_I`, `TauCeti.ModularGroup.card_stabilizer_psl_ρ` and
  `TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ`: the resulting
  elliptic orders `e_i = 2`, `e_ρ = 3` and `e_P = 1`.
* `TauCeti.ModularGroup.ellipticOrder`: those orders assembled into a single function `e_P` on
  the orbit space, with `TauCeti.ModularGroup.ellipticOrder_I`,
  `TauCeti.ModularGroup.ellipticOrder_ρ`, `TauCeti.ModularGroup.ellipticOrder_pos`,
  `TauCeti.ModularGroup.ellipticOrder_le_three` and
  `TauCeti.ModularGroup.cardStabilizerOnOrbit_eq_two_mul_ellipticOrder`.
* `TauCeti.ModularGroup.ellipticOrderOnSubgroupOrbit`: the effective elliptic order `e_P` of an
  orbit of a subgroup `Γ ≤ SL(2, ℤ)`, the stabiliser order in the image of `Γ` in `PSL(2, ℤ)`, with
  `TauCeti.ModularGroup.cardStabilizerOnOrbit_eq_card_center_mul_ellipticOrderOnSubgroupOrbit`
  (`|Stab_Γ P| = |Γ ∩ {±I}| · e_P`) and
  `TauCeti.ModularGroup.ellipticOrderOnSubgroupOrbit_top_mk` (at level one it is `ellipticOrder`).

## References

* Diamond–Shurman, *A First Course in Modular Forms*, §2.3 — the elliptic points of `SL(2, ℤ)`
  and their stabiliser orders.
-/

public section

open MulAction UpperHalfPlane ModularGroup

open scoped MatrixGroups Modular

namespace TauCeti

namespace ModularGroup

variable {w z : ℍ}

/-- A noncentral integral matrix fixing a point of the upper half-plane has trace
strictly between `-2` and `2`, equivalently trace squared less than `4`. -/
theorem trace_sq_lt_four_of_smul_eq_self_of_not_mem_center {γ : SL(2, ℤ)}
    (hz : γ • z = z) (hγ : γ ∉ Subgroup.center SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 < 4 := by
  have hd : (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  have hell := UpperHalfPlane.isElliptic_of_exists_smul_eq_self
    (g := Matrix.SpecialLinearGroup.mapGL ℝ γ) (by rw [hd]; norm_num)
    (fun hc ↦ ?_) ⟨z, by simpa only [MulAction.compHom_smul_def] using hz⟩
  · unfold Matrix.GeneralLinearGroup.IsElliptic Matrix.IsElliptic at hell
    rw [Matrix.discr_fin_two, hd, Matrix.trace_fin_two] at hell
    simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      algebraMap_int_eq, Int.coe_castRingHom] at hell
    rw [Matrix.trace_fin_two]
    exact_mod_cast (by linarith :
      ((γ 0 0 : ℝ) + (γ 1 1 : ℝ)) ^ 2 < 4)
  · have hfix := UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mpr hc
    have hq : (γ : PSL(2, ℤ)) = 1 := eq_of_smul_eq_smul fun w : ℍ ↦ by
      rw [UpperHalfPlane.pslMk_smul, one_smul, MulAction.compHom_smul_def]
      exact hfix w
    exact hγ ((QuotientGroup.eq_one_iff γ).mp hq)

private theorem card_stabilizer_of_coe_eq {s : Finset SL(2, ℤ)}
    (h : (stabilizer SL(2, ℤ) w : Set SL(2, ℤ)) = ↑s) :
    Nat.card (stabilizer SL(2, ℤ) w) = s.card := by
  rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq]
  simp

-- None of the `SL(2, ℤ)` counts below is `@[simp]`, and none can be: their common
-- left-hand side `Nat.card (stabilizer SL(2, ℤ) z)` is not in simp-normal form, because
-- `MulAction.mem_stabilizer_iff` and `ModularGroup.sl_moeb` rewrite the membership condition
-- underneath the `Nat.card`, so `simpNF` rejects the attribute on every one of them.

/-- **The stabiliser of `i` has order `4`**: the centre `±1` together with `±S`, the inversion
fixing `i`. In `PSL(2, ℤ)` this is the elliptic order `e_i = 2`. -/
theorem card_stabilizer_I : Nat.card (stabilizer SL(2, ℤ) I) = 4 :=
  (card_stabilizer_of_coe_eq (s := {1, -1, S, -S}) (by ext g; simpa using stabilizer_I)).trans
    (by decide)

/-- **The stabiliser of `ρ` has order `6`**: the centre `±1` together with `±ST` and `±T⁻¹S`,
the two rotations of order three fixing `ρ`. In `PSL(2, ℤ)` this is the elliptic order
`e_ρ = 3`. -/
theorem card_stabilizer_ρ : Nat.card (stabilizer SL(2, ℤ) ρ) = 6 :=
  (card_stabilizer_of_coe_eq (s := {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)})
    (by ext g; simpa using stabilizer_ρ)).trans (by decide)

/-- **Order `4` everywhere on the orbit of `i`**, not just at `i`: conjugate stabilisers have
equal order, so `card_stabilizer_I` propagates along the orbit. -/
theorem card_stabilizer_of_orbit_eq_I
    (hz : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' I) :
    Nat.card (stabilizer SL(2, ℤ) z) = 4 := by
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g • (I : ℍ) = z := Quotient.exact' hz
  exact (card_stabilizer_smul g I).trans card_stabilizer_I

/-- **Order `6` everywhere on the orbit of `ρ`**, not just at `ρ`; the companion of
`card_stabilizer_of_orbit_eq_I`. -/
theorem card_stabilizer_of_orbit_eq_ρ
    (hz : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' ρ) :
    Nat.card (stabilizer SL(2, ℤ) z) = 6 := by
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g • (ρ : ℍ) = z := Quotient.exact' hz
  exact (card_stabilizer_smul g ρ).trans card_stabilizer_ρ

/-- **Away from the two elliptic orbits the stabiliser is just the centre**, of order `2`, so
`e_P = 1` in `PSL(2, ℤ)`. No fundamental-domain membership is asked of `z`: the exclusions are
read on its orbit, which is what the valence formula's non-elliptic index type carries. -/
theorem card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ (z : ℍ)
    (hI : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠ Quotient.mk'' I)
    (hρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠ Quotient.mk'' ρ) :
    Nat.card (stabilizer SL(2, ℤ) z) = 2 := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  have hq : (Quotient.mk'' (g • z) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' z :=
    Quotient.sound' ⟨g, rfl⟩
  -- the representative in `𝒟` inherits both exclusions, so Mathlib's classification applies
  have hI' : g • z ≠ I := fun h ↦ hI (hq ▸ (orbit_mk_eq_I_iff hg).mpr h)
  have hρ' : g • z ≠ ρ := fun h ↦ hρ (hq ▸ (orbit_mk_eq_ρ_iff hg).mpr (Or.inl h))
  have hρ'' : g • z ≠ (1 : ℝ) +ᵥ ρ := fun h ↦ hρ (hq ▸ (orbit_mk_eq_ρ_iff hg).mpr (Or.inr h))
  rw [← card_stabilizer_smul g z]
  refine (card_stabilizer_of_coe_eq (s := {1, -1}) ?_).trans (by decide)
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases stabilizer_of_ne hg hx hI' hρ' hρ'' with rfl | rfl <;> simp
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [MulAction.mem_stabilizer_iff]

/-! ### The projective orders `e_P` -/

/-- **The stabiliser order in `Γ` splits off the part of the centre that `Γ` contains.** For any
`Γ ≤ SL(2, ℤ)`, the order of the stabiliser of `z` in `Γ` is the order of `Γ ⊓ ±1` times the
order of the stabiliser in the image of `Γ` in `PSL(2, ℤ)` — the projective, elliptic order. The
factor is `2` when `-I ∈ Γ` and `1` otherwise, by
`Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_two_iff`.

This is the general-level form of the halving below, and it is exactly one application of
`TauCeti.card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map`: no quotient action of `Γ`
has to be built, because the image of `Γ` in `PSL(2, ℤ)` is a subgroup of `PSL(2, ℤ)`, which
already acts on `ℍ`. Compatibility of the two actions is definitional, since `PSL(2, R)` is
`SL(2, R) ⧸ center` and `pslMk_smul` is `rfl`. -/
theorem card_stabilizer_eq_card_center_mul_card_stabilizer_psl {Γ : Subgroup SL(2, ℤ)} (z : ℍ) :
    Nat.card (stabilizer Γ z) =
      Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf Γ) *
        Nat.card (stabilizer (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) z) :=
  TauCeti.card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map _ Γ z
    fun _ ↦ UpperHalfPlane.pslMk_smul _ _

/-- **The stabiliser order in `Γ ≤ SL(2, ℤ)` splits off `{±I} ∩ Γ` above the effective image in
`PSL(2, ℝ)`.** This is the `PSL(2, ℝ)` counterpart of
`TauCeti.ModularGroup.card_stabilizer_eq_card_center_mul_card_stabilizer_psl`, stated directly on
`Γ.map sl2zToPSL2R`. -/
theorem _root_.Subgroup.card_stabilizer_eq_card_center_mul_card_stabilizer_effective
    (Γ : Subgroup SL(2, ℤ)) (z : ℍ) :
    Nat.card (stabilizer Γ z) =
      Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf Γ) *
        Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) := by
  have h := TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer
    (sl2zToPSL2R.subgroupMap Γ) (MonoidHom.subgroupMap_surjective _ _) z
    fun g ↦ by simp [Subgroup.smul_def]
  rwa [Subgroup.ker_subgroupMap, sl2zToPSL2R_ker] at h

/-- The matrix image `Γ.map (mapGL ℝ)` has the same point stabiliser orders on `ℍ` as
`Γ ≤ SL(2, ℤ)`. -/
theorem _root_.Subgroup.card_stabilizer_mapGL (Γ : Subgroup SL(2, ℤ)) (z : ℍ) :
    Nat.card (stabilizer (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) z) =
      Nat.card (stabilizer Γ z) :=
  TauCeti.card_stabilizer_congr
    (Γ.equivMapOfInjective (Matrix.SpecialLinearGroup.mapGL ℝ)
      Matrix.SpecialLinearGroup.mapGL_injective)
    (f := id) z (fun g ↦ by simp [Subgroup.smul_def, MulAction.compHom_smul_def])
    fun _ h ↦ h

/-- Every point of `ℍ` has finite stabiliser in the `GL(2, ℝ)` image of `Γ ≤ SL(2, ℤ)`. -/
instance instFiniteStabilizerSubgroupMapGL (Γ : Subgroup SL(2, ℤ)) (z : ℍ) :
    Finite (stabilizer (Γ : Subgroup (GL (Fin 2) ℝ)) z) :=
  Subgroup.finite_stabilizer_of_le
    (Subgroup.map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ) Γ) z

/-- Orbitwise stabiliser splitting: `|Stab_Γ o| = |{±I} ∩ Γ| · e_P`. -/
theorem cardStabilizerOnOrbit_eq_card_center_mul_cardStabilizerOnOrbit_effective
    {Γ : Subgroup SL(2, ℤ)} (o : orbitRel.Quotient (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) ℍ) :
    cardStabilizerOnOrbit o =
      Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf Γ) *
        cardStabilizerOnOrbit (Γ.subgroupOrbitEquivEffectiveOrbit o) := by
  induction o using Quotient.inductionOn' with | h z =>
    rw [Subgroup.subgroupOrbitEquivEffectiveOrbit_mk, cardStabilizerOnOrbit_mk,
      cardStabilizerOnOrbit_mk, Γ.card_stabilizer_mapGL,
      Γ.card_stabilizer_eq_card_center_mul_card_stabilizer_effective]

/-- **The `SL(2, ℤ)`-stabiliser order is twice the `PSL(2, ℤ)` one.** The two differ exactly by
the centre `±1`, which acts trivially on `ℍ`, so every projective stabiliser is the matrix one
halved — the passage from the counts `4`, `6`, `2` to the elliptic orders `e_P`. -/
theorem card_stabilizer_eq_two_mul_card_stabilizer_psl (z : ℍ) :
    Nat.card (stabilizer SL(2, ℤ) z) = 2 * Nat.card (stabilizer PSL(2, ℤ) z) := by
  -- `-I ≠ I` over `ℤ`, read off the `(0,0)` entry, is what turns the general bound into the value
  have hne : (-1 : SL(2, ℤ)) ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    norm_num at h00
  rw [TauCeti.card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient _ z
    fun g ↦ UpperHalfPlane.pslMk_smul g z,
    Matrix.SpecialLinearGroup.card_center_eq_two hne]

-- Neither elliptic order below is `@[simp]`, tested: `MulAction.mem_stabilizer_iff` rewrites
-- `Nat.card (stabilizer G z)` into a `Nat.card` of a subtype underneath, so the left-hand side is
-- not in simp-normal form and `simpNF` rejects the attribute — the same reason recorded above for
-- the `SL(2, ℤ)` counts.

/-- **The elliptic order at `i` is `e_i = 2`** — the order of the `PSL(2, ℤ)`-stabiliser, not the
weight: the valence formula weights that orbit by the reciprocal `1 / e_i = 1 / 2`. -/
theorem card_stabilizer_psl_I : Nat.card (stabilizer PSL(2, ℤ) I) = 2 := by
  have h := card_stabilizer_eq_two_mul_card_stabilizer_psl I
  rw [card_stabilizer_I] at h
  omega

/-- **The elliptic order at `ρ` is `e_ρ = 3`** — again the stabiliser order; the valence formula
weights that orbit by `1 / e_ρ = 1 / 3`. -/
theorem card_stabilizer_psl_ρ : Nat.card (stabilizer PSL(2, ℤ) ρ) = 3 := by
  have h := card_stabilizer_eq_two_mul_card_stabilizer_psl ρ
  rw [card_stabilizer_ρ] at h
  omega

/-- **Every non-elliptic orbit has `e_P = 1`**: away from the orbits of `i` and `ρ`, the
`PSL(2, ℤ)`-action on `ℍ` is free. -/
theorem card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ (z : ℍ)
    (hI : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠ Quotient.mk'' I)
    (hρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠ Quotient.mk'' ρ) :
    Nat.card (stabilizer PSL(2, ℤ) z) = 1 := by
  have h := card_stabilizer_eq_two_mul_card_stabilizer_psl z
  rw [card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ z hI hρ] at h
  omega

/-! ### The elliptic order of an orbit -/

/-- **The elliptic order `e_P` of an `SL(2, ℤ)`-orbit of `ℍ`**: the order of the stabiliser, in
`PSL(2, ℤ)`, of any point of the orbit. It is `2` on the orbit of `i`, `3` on the orbit of `ρ`
and `1` everywhere else, and the valence formula weights an orbit by its reciprocal `1 / e_P`.

The index type is the `SL(2, ℤ)`-orbit space, because that is the one the order divisor
`TauCeti.ModularForm.orderOfVanishingOnOrbit` is defined on, while the count is taken in
`PSL(2, ℤ)`, which is the group acting effectively. So this is not an instance of the generic
`TauCeti.cardStabilizerOnOrbit`, whose quotient and whose group are the same; the two are
related by `cardStabilizerOnOrbit_eq_two_mul_ellipticOrder`. -/
noncomputable def ellipticOrder (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) : ℕ :=
  Quotient.liftOn' q (fun z ↦ Nat.card (stabilizer PSL(2, ℤ) z)) fun a b h ↦ by
    -- the `SL(2, ℤ)`-orders agree along the orbit, and each is twice the `PSL(2, ℤ)` one
    have ha := card_stabilizer_eq_two_mul_card_stabilizer_psl a
    have hb := card_stabilizer_eq_two_mul_card_stabilizer_psl b
    have hab := TauCeti.card_stabilizer_of_orbitRel h
    omega

/-- Evaluating `ellipticOrder` on the orbit of `z` recovers the `PSL(2, ℤ)`-stabiliser order
at `z`. -/
theorem ellipticOrder_mk (z : ℍ) :
    ellipticOrder (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
      Nat.card (stabilizer PSL(2, ℤ) z) := by
  unfold ellipticOrder
  rfl

/-- **The matrix stabiliser order is twice the elliptic order**, orbitwise: the centre `±1` acts
trivially. This is `card_stabilizer_eq_two_mul_card_stabilizer_psl` read on the orbit space, and
it is what relates `ellipticOrder` to the generic `TauCeti.cardStabilizerOnOrbit`. -/
theorem cardStabilizerOnOrbit_eq_two_mul_ellipticOrder
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    TauCeti.cardStabilizerOnOrbit q = 2 * ellipticOrder q := by
  induction q using Quotient.inductionOn' with
  | _ z => simpa only [TauCeti.cardStabilizerOnOrbit_mk, ellipticOrder_mk] using
      card_stabilizer_eq_two_mul_card_stabilizer_psl z

/-- **`e_i = 2`.** -/
@[simp]
theorem ellipticOrder_I :
    ellipticOrder (Quotient.mk'' I : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = 2 := by
  rw [ellipticOrder_mk, card_stabilizer_psl_I]

/-- **`e_ρ = 3`.** -/
@[simp]
theorem ellipticOrder_ρ :
    ellipticOrder (Quotient.mk'' ρ : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = 3 := by
  rw [ellipticOrder_mk, card_stabilizer_psl_ρ]

/-- **`e_P = 1` off the two elliptic orbits**: away from them `PSL(2, ℤ)` acts freely. -/
theorem ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ
    {q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ}
    (hI : q ≠ Quotient.mk'' I) (hρ : q ≠ Quotient.mk'' ρ) : ellipticOrder q = 1 := by
  induction q using Quotient.inductionOn' with
  | _ z =>
    rw [ellipticOrder_mk]
    exact card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ z hI hρ

/-- **The elliptic order is positive**, so the weight `1 / e_P` is defined and nonzero. -/
theorem ellipticOrder_pos (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) : 0 < ellipticOrder q := by
  induction q using Quotient.inductionOn' with
  | _ z =>
    have h := card_stabilizer_eq_two_mul_card_stabilizer_psl z
    have : 0 < Nat.card (stabilizer SL(2, ℤ) z) := Nat.card_pos
    rw [ellipticOrder_mk]
    omega

/-- **Every elliptic order is at most `3`.** -/
theorem ellipticOrder_le_three (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    ellipticOrder q ≤ 3 := by
  by_cases hI : q = Quotient.mk'' I
  · rw [hI, ellipticOrder_I]
    omega
  by_cases hρ : q = Quotient.mk'' ρ
  · rw [hρ, ellipticOrder_ρ]
  · rw [ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hI hρ]
    omega

/-! ### The effective elliptic order of a subgroup orbit -/

section Subgroup

variable {Γ : Subgroup SL(2, ℤ)}

/-- **The effective elliptic order `e_P` of a `Γ`-orbit of `ℍ`**: the order of the stabiliser of
any point of the orbit in the image of `Γ` in `PSL(2, ℤ)`, the group acting effectively on `ℍ`.
It is the order of the matrix stabiliser divided by `|Γ ∩ {±I}|`
(`cardStabilizerOnOrbit_eq_card_center_mul_ellipticOrderOnSubgroupOrbit`). For `Γ = SL(2, ℤ)` it
is the level-one elliptic order `ellipticOrder` (`ellipticOrderOnSubgroupOrbit_top_mk`): `2` on
the orbit of `i`, `3` on the orbit of `ρ` and `1` elsewhere. -/
noncomputable def ellipticOrderOnSubgroupOrbit
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) : ℕ :=
  Quotient.liftOn' o
    (fun p ↦ Nat.card (stabilizer (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) p))
    fun _ b h ↦ by
      obtain ⟨g, rfl⟩ := h
      obtain ⟨γ, hγ, hg⟩ := Subgroup.mem_map.mp g.property
      refine card_stabilizer_of_orbitRel
        (mem_orbit_iff.mpr ⟨⟨QuotientGroup.mk' _ γ, γ, hγ, rfl⟩, ?_⟩)
      dsimp only
      rw [Subgroup.smul_def g, ← hg, ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
        ← ModularGroup.sl_moeb]
      exact (Subgroup.smul_def _ _).trans (UpperHalfPlane.pslMk_smul γ b)

/-- Evaluating the effective elliptic order on the orbit of `p` recovers the order of the
stabiliser of `p` in the image of `Γ` in `PSL(2, ℤ)`. -/
@[simp]
theorem ellipticOrderOnSubgroupOrbit_mk (p : ℍ) :
    ellipticOrderOnSubgroupOrbit
        (Quotient.mk'' p : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) =
      Nat.card (stabilizer (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) p) :=
  (rfl)

/-- **At level one the effective elliptic order is `ellipticOrder`**: for `Γ = SL(2, ℤ)` the
image of `Γ` in `PSL(2, ℤ)` is all of `PSL(2, ℤ)`, so the two orders agree on the orbit of every
`p`. With `ellipticOrder_I`, `ellipticOrder_ρ` and
`ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ` this gives the values `2`, `3` and `1`. -/
theorem ellipticOrderOnSubgroupOrbit_top_mk (p : ℍ) :
    ellipticOrderOnSubgroupOrbit
        (Quotient.mk'' p :
          orbitRel.Quotient ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ℍ) =
      ellipticOrder (Quotient.mk'' p) := by
  rw [ellipticOrderOnSubgroupOrbit_mk, ellipticOrder_mk,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  -- `⊤` acts on `ℍ` through its inclusion, which is `Subgroup.topEquiv`
  exact (card_stabilizer_congr Subgroup.topEquiv (f := id) p
    (fun g ↦ by rw [id_eq, id_eq, Subgroup.topEquiv_apply, Subgroup.smul_def]) fun _ h ↦ h).symm

/-- **The matrix stabiliser order is `|Γ ∩ {±I}|` times the effective elliptic order.** -/
theorem cardStabilizerOnOrbit_eq_card_center_mul_ellipticOrderOnSubgroupOrbit
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    cardStabilizerOnOrbit o =
      Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf Γ) * ellipticOrderOnSubgroupOrbit o := by
  induction o using Quotient.inductionOn' with
  | h p =>
    rw [cardStabilizerOnOrbit_mk, ellipticOrderOnSubgroupOrbit_mk,
      ← card_stabilizer_eq_card_center_mul_card_stabilizer_psl]
    -- `Γ` and its image in `GL(2, ℝ)` act on `ℍ` through the same Möbius transformations, by
    -- definition of the action of `SL(2, ℤ)` on `ℍ` (`ModularGroup.sl_moeb` is `rfl`)
    exact card_stabilizer_congr
      (Γ.equivMapOfInjective _ Matrix.SpecialLinearGroup.mapGL_injective) (f := id) p
      (fun _ ↦ rfl) fun _ h ↦ h

/-- **The effective-orbit stabiliser order equals `ellipticOrderOnSubgroupOrbit`**: transporting a
`Γ`-orbit of `ℍ` along `Γ.subgroupOrbitEquivEffectiveOrbit` preserves the effective stabiliser
order. -/
@[simp]
theorem cardStabilizerOnOrbit_subgroupOrbitEquivEffectiveOrbit_eq_ellipticOrderOnSubgroupOrbit
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    cardStabilizerOnOrbit (Γ.subgroupOrbitEquivEffectiveOrbit o) =
      ellipticOrderOnSubgroupOrbit o := by
  induction o using Quotient.inductionOn' with
  | h p =>
    have h := (cardStabilizerOnOrbit_eq_card_center_mul_cardStabilizerOnOrbit_effective
      (Quotient.mk'' p : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ)).symm.trans
      (cardStabilizerOnOrbit_eq_card_center_mul_ellipticOrderOnSubgroupOrbit
        (Quotient.mk'' p : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ))
    have hpos : 0 < Nat.card (stabilizer Γ p) := Nat.card_pos
    rw [← Γ.card_stabilizer_mapGL, ← cardStabilizerOnOrbit_mk,
      cardStabilizerOnOrbit_eq_card_center_mul_ellipticOrderOnSubgroupOrbit] at hpos
    exact mul_left_cancel₀ (left_ne_zero_of_mul hpos.ne') h

/-- The effective elliptic order is positive. -/
theorem ellipticOrderOnSubgroupOrbit_pos
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    0 < ellipticOrderOnSubgroupOrbit o := by
  induction o using Quotient.inductionOn' with
  | h p =>
    have h := card_stabilizer_eq_card_center_mul_card_stabilizer_psl (Γ := Γ) p
    have : 0 < Nat.card (stabilizer Γ p) := Nat.card_pos
    rw [ellipticOrderOnSubgroupOrbit_mk]
    exact Nat.pos_of_mul_pos_left (h ▸ this)

end Subgroup

end ModularGroup

end TauCeti

end

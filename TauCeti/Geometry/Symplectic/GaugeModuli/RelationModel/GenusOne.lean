/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
import TauCeti.Topology.Algebra.GroupAction.Transitive

/-!
# Genus-one coprime `SU(r)` moduli and orbit homeomorphism

Let `ζ : ℂ` be a primitive `r`-th root of unity. By
`TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne`, `TauCeti.relationSet r ζ 1`
is nonempty (`TauCeti.nonempty_relationSet_genus_one`), and simultaneous conjugation by `SU(r)` and
`PSU(r)` acts pretransitively on it (`TauCeti.isPretransitive_conjAct_relationSet_genus_one`,
`TauCeti.isPretransitive_psu_relationSet_genus_one`).

Consequently, the genus-one representation model `relationModuli r ζ 1` is a single point
(`TauCeti.GaugeModuli.nonempty_relationModuli_genus_one`,
`TauCeti.GaugeModuli.subsingleton_relationModuli_genus_one`), hence simply connected, and the
induced `PSU(r)` action identifies `PSU(r)` homeomorphically with `relationSet r ζ 1`
(`TauCeti.GaugeModuli.psuOrbitHomeomorphGenusOne`). Since `SU(r)` is connected, so is
`relationSet r ζ 1` (`TauCeti.GaugeModuli.isPreconnected_relationSet_genus_one`).

As immediate consequences (still for a primitive `r`-th root of unity `ζ`), we also deduce
nonemptiness of `relationModuli r ζ g` for every positive genus `g ≥ 1`
(`TauCeti.GaugeModuli.nonempty_relationModuli_of_pos`), triviality of the central-twist action of
`(Z(SU(r)) × Z(SU(r)))^1` (representing `H¹(T²; μ_r)` for `r ≥ 1`, and trivial at `r = 0`) on the
genus-one quotient `relationModuli r ζ 1` (in contrast to its action on `relationSet r ζ 1`)
(`TauCeti.GaugeModuli.centerTwist_smul_eq_self_relationModuli_genus_one`), and hence non-freeness
of the central-twist action on `relationModuli r ζ 1` for every `r ≥ 2` and primitive `ζ`
(`TauCeti.GaugeModuli.exists_ne_one_centerTwist_smul_eq_self_genus_one`). At the non-coprime
parameter `r = 2`, `ζ = 1`, the moduli `relationModuli 2 1 1` is not a subsingleton
(`TauCeti.GaugeModuli.not_subsingleton_relationModuli_two_one_one`).

## Main definitions

* `TauCeti.GaugeModuli.psuOrbitHomeomorphGenusOne`: for a primitive `r`-th root of unity `ζ`
  and any basepoint `x₀ : relationSet r ζ 1`, the orbit homeomorphism
  `PSU(r) ≃ₜ relationSet r ζ 1`.

## Main results

* `TauCeti.GaugeModuli.nonempty_relationModuli_genus_one`,
  `TauCeti.GaugeModuli.subsingleton_relationModuli_genus_one`, and
  `TauCeti.GaugeModuli.simplyConnectedSpace_relationModuli_genus_one`: the genus-one moduli is a
  single point, hence simply connected.
* `TauCeti.GaugeModuli.isPreconnected_relationSet_genus_one`: the genus-one relation set is
  preconnected.
* `TauCeti.GaugeModuli.nonempty_relationModuli_of_pos`: nonemptiness of `relationModuli r ζ g` for
  every genus `g ≥ 1` and primitive `r`-th root of unity `ζ`.
* `TauCeti.GaugeModuli.centerTwist_smul_eq_self_relationModuli_genus_one` and
  `TauCeti.GaugeModuli.exists_ne_one_centerTwist_smul_eq_self_genus_one`: the central-twist action
  on the genus-one quotient `relationModuli r ζ 1` is trivial for primitive `ζ` (rather than on
  `relationSet r ζ 1`), hence not free for any `r ≥ 2` and primitive `ζ`.
* `TauCeti.GaugeModuli.not_subsingleton_relationModuli_two_one_one`: explicit rank-two non-coprime
  contrast at `ζ = 1`.

## References

* Katrin Wehrheim and Chris T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, §3 (Theorem 3.3.3(c) and Remark 3.3.7).
* Aliakbar Daemi, Kenji Fukaya, and Maksim Lipyanskiy, *Lagrangians, SO(3)-instantons and the
  Atiyah–Floer conjecture*, arXiv:2109.07032, Remark 2.2 and Lemma 2.43.
-/

public section

open Matrix Matrix.specialUnitaryGroup

namespace TauCeti

namespace GaugeModuli

section GenusOneTheorems

/-- **Genus-one representation model (existence).** For a primitive `r`-th root of unity `ζ`, the
genus-one moduli space `relationModuli r ζ 1` is nonempty. -/
theorem nonempty_relationModuli_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    Nonempty (relationModuli r ζ 1) := by
  obtain ⟨x⟩ := nonempty_relationSet_genus_one r ζ hζ
  exact ⟨Quotient.mk _ x⟩

/-- **Genus-one representation model (uniqueness).** For a primitive `r`-th root of unity `ζ`,
any two solutions of `⁅A, B⁆ = ζ • 1` in `SU(r)` are simultaneously `SU(r)`-conjugate, so the
genus-one moduli space `relationModuli r ζ 1` is a subsingleton. -/
theorem subsingleton_relationModuli_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    Subsingleton (relationModuli r ζ 1) :=
  haveI := isPretransitive_conjAct_relationSet_genus_one hζ
  (MulAction.pretransitive_iff_subsingleton_quotient
    (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ 1)).mp inferInstance

/-- **The genus-one relation set is preconnected.** For a primitive `r`-th root of unity `ζ`, the
pairs `(A, B)` in `SU(r)` with `⁅A, B⁆ = ζ • 1` form a preconnected set, as a single conjugation
orbit of the connected group `SU(r)`. -/
theorem isPreconnected_relationSet_genus_one {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) :
    IsPreconnected (relationSet r ζ 1) := by
  have := isPretransitive_conjAct_relationSet_genus_one hζ
  obtain ⟨x⟩ := nonempty_relationSet_genus_one r ζ hζ
  convert isPreconnected_range (f := fun u : specialUnitaryGroup (Fin r) ℂ ↦
    ConjAct.toConjAct u • (x : Fin 1 → specialUnitaryGroup (Fin r) ℂ ×
      specialUnitaryGroup (Fin r) ℂ)) ?_ using 1
  · ext y
    constructor
    · intro hy
      obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (ConjAct (specialUnitaryGroup (Fin r) ℂ)) x ⟨y, hy⟩
      exact ⟨ConjAct.ofConjAct u, congrArg Subtype.val hu⟩
    · rintro ⟨u, rfl⟩
      exact conjAct_smul_mem_relationSet _ x.property
  · refine continuous_pi fun j ↦ ?_
    simp only [Pi.smul_apply, Prod.smul_def, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    fun_prop

/-- At genus one, for a primitive `r`-th root of unity `ζ`, `relationModuli r ζ 1` is simply
connected. -/
theorem simplyConnectedSpace_relationModuli_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    SimplyConnectedSpace (relationModuli r ζ 1) := by
  -- `SimplyConnectedSpace.ofContractible` consumes both `Nonempty` and `Subsingleton` via
  -- Mathlib's `ContractibleSpace` instance.
  have : Nonempty (relationModuli r ζ 1) := nonempty_relationModuli_genus_one r ζ hζ
  have : Subsingleton (relationModuli r ζ 1) := subsingleton_relationModuli_genus_one r ζ hζ
  exact SimplyConnectedSpace.ofContractible _

/-- **Genus-one orbit homeomorphism.** For a primitive `r`-th root of unity `ζ` and any basepoint
`x₀ : relationSet r ζ 1`, the induced `PSU(r)` action induces a homeomorphism
`PSU(r) ≃ₜ relationSet r ζ 1`. -/
noncomputable def psuOrbitHomeomorphGenusOne {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (x₀ : relationSet r ζ 1) :
    (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range ≃ₜ relationSet r ζ 1 :=
  letI : MulAction.IsPretransitive (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ 1) :=
    isPretransitive_psu_relationSet_genus_one hζ
  have htriv : ∀ ⦃p q : (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range⦄,
      QuotientGroup.leftRel (MulAction.stabilizer _ x₀) p q → p = q := by
    intro p q hpq
    rw [QuotientGroup.leftRel_apply, stabilizer_psu_relationSet_eq_bot hζ x₀,
      Subgroup.mem_bot, inv_mul_eq_one] at hpq
    exact hpq
  (Homeomorph.quotientTrivial (QuotientGroup.leftRel (MulAction.stabilizer _ x₀)) htriv).symm.trans
    (TauCeti.quotientStabilizerHomeomorph _ x₀ (continuous_id.smul continuous_const))

/-- The genus-one orbit homeomorphism evaluates to the `PSU(r)` action on `x₀`. -/
@[simp]
theorem psuOrbitHomeomorphGenusOne_apply {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (x₀ : relationSet r ζ 1)
    (p : (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range) :
    psuOrbitHomeomorphGenusOne hζ x₀ p = p • x₀ := by
  have := isPretransitive_psu_relationSet_genus_one hζ
  dsimp only [psuOrbitHomeomorphGenusOne, Homeomorph.trans_apply,
    Homeomorph.quotientTrivial_symm_apply]
  exact TauCeti.quotientStabilizerHomeomorph_mk _ x₀ (continuous_id.smul continuous_const) p

/-- For every positive genus `g ≥ 1` and primitive `r`-th root of unity `ζ`, the representation
model `relationModuli r ζ g` is nonempty. -/
theorem nonempty_relationModuli_of_pos (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (g : ℕ) (hg : 1 ≤ g) : Nonempty (relationModuli r ζ g) := by
  obtain ⟨x⟩ := nonempty_relationSet_of_pos r ζ hζ g hg
  exact ⟨Quotient.mk _ x⟩

/-- At genus one, when `ζ` is a primitive `r`-th root of unity, the central-twist action of
`(Z(SU(r)) × Z(SU(r)))^1` (representing `H¹(T²; μ_r)` for `r ≥ 1`, and trivial at `r = 0`) on
`relationModuli r ζ 1` is trivial. -/
@[simp]
theorem centerTwist_smul_eq_self_relationModuli_genus_one (r : ℕ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ r)
    (ε : Fin 1 → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
    (q : relationModuli r ζ 1) : ε • q = q := by
  have := subsingleton_relationModuli_genus_one r ζ hζ
  exact Subsingleton.elim _ _

/-- For every `r ≥ 2` and primitive `r`-th root of unity `ζ`, the central-twist `H¹(T²; μ_r)`
action on `relationModuli r ζ 1` is not free: the nontrivial twist `(ζ • 1, 1)` fixes the unique
point of `relationModuli r ζ 1`. -/
theorem exists_ne_one_centerTwist_smul_eq_self_genus_one {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    ∃ (ε : Fin 1 → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
        Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
      (q : relationModuli r ζ 1), ε ≠ 1 ∧ ε • q = q := by
  let z : Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) :=
    Matrix.specialUnitaryGroup.scalarCenter (n := Fin r) (by simpa using hζ.pow_eq_one)
  let ε : Fin 1 → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) := fun _ => (z, 1)
  obtain ⟨q⟩ := nonempty_relationModuli_of_pos r ζ hζ 1 le_rfl
  refine ⟨ε, q, ?_, centerTwist_smul_eq_self_relationModuli_genus_one r ζ hζ ε q⟩
  intro h
  have h0 : z = 1 := congrArg Prod.fst (congrFun h 0)
  have hval := congr_fun₂ (congrArg
    (fun c : Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) =>
      ((c : Matrix.specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) h0)
    ⟨0, by omega⟩ ⟨0, by omega⟩
  have hζ1 : ζ = 1 := by
    simpa [z, Matrix.specialUnitaryGroup.coe_scalarCenter, Matrix.scalar_apply] using hval
  exact hζ.ne_one (by omega) hζ1

end GenusOneTheorems

section RankTwoChecks

/-- At the non-coprime parameter `r = 2`, `ζ = 1`, `g = 1`, the moduli space `relationModuli 2 1 1`
is not a subsingleton (distinguishing the classes of `(1, 1)` and
`(TauCeti.SU2.binaryDihedralRotation 2, 1)`). -/
theorem not_subsingleton_relationModuli_two_one_one : ¬ Subsingleton (relationModuli 2 1 1) := by
  intro hsub
  let x₁ : relationSet 2 1 1 := ⟨1, one_mem_relationSet 2 1⟩
  let x₂ : relationSet 2 1 1 := ⟨fun _ => (TauCeti.SU2.binaryDihedralRotation 2, 1), by
    rw [mem_relationSet_one_iff]
    simp⟩
  have heq : (Quotient.mk _ x₁ : relationModuli 2 1 1) = Quotient.mk _ x₂ :=
    Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := (quotient_mk_relationModuli_eq_iff x₁ x₂).mp heq
  have h0 := congrArg Prod.fst (congrFun hu 0)
  simp only [Pi.smul_apply, Prod.smul_fst, x₁, x₂, Pi.one_apply, Prod.fst_one] at h0
  rw [smul_one] at h0
  refine TauCeti.SU2.binaryDihedralRotation_pow_self_ne_one 2 ?_
  rw [← h0, one_pow]

end RankTwoChecks

end GaugeModuli

end TauCeti

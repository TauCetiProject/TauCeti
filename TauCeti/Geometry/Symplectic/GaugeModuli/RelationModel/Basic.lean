/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Homeomorph.Quotient

/-!
# The twisted `SU(r)` representation model of surface moduli

Fix a rank `r : ℕ`, a complex scalar `ζ : ℂ`, and a genus `g : ℕ`. The **twisted relation set**
`TauCeti.relationSet r ζ g` (defined in `TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary`,
along with the algebraic simultaneous conjugation, projective conjugation, and central-twist
actions and stabilizer/freeness criteria) consists of the tuples `(A₁, B₁, …, A_g, B_g)` in
`SU(r)` satisfying the punctured-surface relation

`⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = ζ • 1`.

For positive rank `r ≥ 1` and a primitive `r`-th root of unity `ζ = exp(2πi d / r)`
(corresponding to `gcd(r, d) = 1`), the quotient `TauCeti.GaugeModuli.relationModuli r ζ g` of
`relationSet r ζ g` by simultaneous conjugation is the representation model of the
fixed-determinant coprime `U(r)` moduli space of central-curvature connections on a closed oriented
surface of genus `g` (Wehrheim–Woodward, *Floer field theory for coprime rank and degree*, §3).

## Main definitions

* `TauCeti.GaugeModuli.relationModuli`: the orbit quotient of `TauCeti.relationSet r ζ g` by
  simultaneous `SU(r)`-conjugation, with the quotient topology.
* `TauCeti.GaugeModuli.relationModuliEquivPSUOrbitQuotient`: homeomorphism identifying
  `relationModuli r ζ g` with the orbit space of the induced action of
  `PSU(r) = (Matrix.specialUnitaryGroup.toPSL).range`.

## Main results

* `TauCeti.GaugeModuli.continuous_commutatorProduct`,
  `TauCeti.GaugeModuli.relationSet_eq_preimage_commutatorProduct`,
  `TauCeti.GaugeModuli.isClosed_relationSet`, `TauCeti.GaugeModuli.isCompact_relationSet`,
  `TauCeti.GaugeModuli.continuous_conjAct_smul_relationSet`, and
  `T2Space (relationModuli r ζ g)`: `TauCeti.commutatorProduct` is continuous with
  `relationSet r ζ g` as its coerced fiber, the relation set is compact, the simultaneous `SU(r)`
  conjugation map and induced `PSU(r)` action are continuous (with the `PSU(r)` action proper),
  and the quotient `relationModuli r ζ g` is compact Hausdorff.
* `TauCeti.GaugeModuli.isEmpty_relationModuli_zero`: the genus-zero moduli is empty for `r ≥ 2`
  and primitive `ζ`.
* `TauCeti.GaugeModuli.nonempty_relationModuli_rank_one` and
  `TauCeti.GaugeModuli.simplyConnectedSpace_relationModuli_rank_one`: for `r = 1` and `ζ = 1`, the
  moduli is a point (hence simply connected) in every genus.
* Continuous central-twist action of `(Z(SU(r)) × Z(SU(r)))^g` (representing `H¹(X; μ_r)` for
  `r ≥ 1`, and trivial at `r = 0`) on both `relationSet r ζ g` and `relationModuli r ζ g`.

## References

* Katrin Wehrheim and Chris T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, §3 (Theorem 3.3.3 and Remark 3.3.7).
* Aliakbar Daemi, Kenji Fukaya, and Maksim Lipyanskiy, *Lagrangians, SO(3)-instantons and the
  Atiyah–Floer conjecture*, arXiv:2109.07032, Remark 2.2 and Lemma 2.43.
-/

public section

open Matrix Matrix.specialUnitaryGroup

namespace TauCeti

namespace GaugeModuli

section Definitions

/-- For arbitrary rank `r : ℕ`, scalar `ζ : ℂ`, and genus `g : ℕ`, the orbit quotient of
`relationSet r ζ g` by simultaneous `SU(r)`-conjugation, equipped with the quotient topology.
For positive rank `r ≥ 1` and a primitive `r`-th root of unity `ζ = exp(2πi d / r)` (coprime
degree `d`), this is the representation model `R_g / SU(r)` of the fixed-determinant coprime `U(r)`
moduli space of central-curvature connections on a closed oriented surface of genus `g`. -/
abbrev relationModuli (r : ℕ) (ζ : ℂ) (g : ℕ) : Type :=
  MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g)

end Definitions

section ActionsAndTopology

instance instContinuousConstSMulConjActRelationSet (r : ℕ) (ζ : ℂ) (g : ℕ) :
    ContinuousConstSMul (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g) where
  continuous_const_smul u :=
    continuous_induced_rng.mpr <|
      (continuous_const_smul u).comp continuous_subtypeVal

/-- Two elements of `relationSet r ζ g` have the same class in `relationModuli r ζ g` if and only
if they are simultaneously conjugate by some `u ∈ SU(r)`. -/
theorem quotient_mk_relationModuli_eq_iff {r : ℕ} {ζ : ℂ} {g : ℕ} (x y : relationSet r ζ g) :
    (Quotient.mk _ x : relationModuli r ζ g) = Quotient.mk _ y ↔
      ∃ u : Matrix.specialUnitaryGroup (Fin r) ℂ, ConjAct.toConjAct u • x.val = y.val := by
  rw [MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  exact ⟨fun ⟨u, hu⟩ => ⟨ConjAct.ofConjAct u, congrArg Subtype.val hu⟩,
    fun ⟨u, hu⟩ => ⟨ConjAct.toConjAct u, Subtype.ext hu⟩⟩

/-- Characterization of `relationSet r ζ g` as the coerced fiber of `commutatorProduct g` over
`ζ • 1`. -/
theorem relationSet_eq_preimage_commutatorProduct (r : ℕ) (ζ : ℂ) (g : ℕ) :
    relationSet r ζ g =
      (fun x => (commutatorProduct (G := Matrix.specialUnitaryGroup (Fin r) ℂ) g x :
        Matrix (Fin r) (Fin r) ℂ)) ⁻¹' {ζ • 1} := by
  ext x
  simp

/-- The ordered commutator product `commutatorProduct g` is continuous. -/
theorem continuous_commutatorProduct (r g : ℕ) :
    Continuous (commutatorProduct (G := Matrix.specialUnitaryGroup (Fin r) ℂ) g) := by
  simp_rw [funext (commutatorProduct_apply (G := Matrix.specialUnitaryGroup (Fin r) ℂ) (g := g)),
    List.ofFn_eq_map]
  refine continuous_list_prod (List.finRange g) fun j _ => ?_
  have hA : Continuous fun x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ => (x j).1 :=
    continuous_fst.comp (continuous_apply j)
  have hB : Continuous fun x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ => (x j).2 :=
    continuous_snd.comp (continuous_apply j)
  exact ((hA.mul hB).mul hA.inv).mul hB.inv

/-- The twisted relation set is closed in `(SU(r) × SU(r))^g`. -/
theorem isClosed_relationSet (r : ℕ) (ζ : ℂ) (g : ℕ) : IsClosed (relationSet r ζ g) := by
  rw [relationSet_eq_preimage_commutatorProduct]
  exact isClosed_singleton.preimage (continuous_subtypeVal.comp (continuous_commutatorProduct r g))

/-- The twisted relation set is compact. -/
theorem isCompact_relationSet (r : ℕ) (ζ : ℂ) (g : ℕ) : IsCompact (relationSet r ζ g) :=
  (isClosed_relationSet r ζ g).isCompact

instance instCompactSpaceRelationSet (r : ℕ) (ζ : ℂ) (g : ℕ) :
    CompactSpace (relationSet r ζ g) :=
  isCompact_iff_compactSpace.mp (isCompact_relationSet r ζ g)

instance instContinuousSMulPSURelationSet (r : ℕ) (ζ : ℂ) (g : ℕ) :
    ContinuousSMul (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ g) where
  continuous_smul :=
    continuous_induced_rng.mpr <|
      (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).congr fun ⟨p, x⟩ =>
        (coe_psu_smul_relationSet p x).symm

/-- The simultaneous conjugation map `SU(r) × relationSet r ζ g → relationSet r ζ g` is
continuous. -/
theorem continuous_conjAct_smul_relationSet (r : ℕ) (ζ : ℂ) (g : ℕ) :
    Continuous fun p : Matrix.specialUnitaryGroup (Fin r) ℂ × relationSet r ζ g =>
      ConjAct.toConjAct p.1 • p.2 :=
  (continuous_smul.comp
    (isOpenQuotientMap_toPSL_rangeRestrict.continuous.prodMap continuous_id)).congr
      fun ⟨u, x⟩ => toPSL_rangeRestrict_smul_relationSet u x

/-- The induced `PSU(r)` action on `relationSet r ζ g` is proper, since `PSU(r)` is compact
and `relationSet r ζ g` is Hausdorff. -/
instance instProperSMulPSURelationSet (r : ℕ) (ζ : ℂ) (g : ℕ) :
    ProperSMul (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ g) :=
  TauCeti.properSMul_of_compactSpace _ _

/-- The moduli space `relationModuli r ζ g` is homeomorphic to the orbit space of the induced
`PSU(r)` action on `relationSet r ζ g`. -/
noncomputable def relationModuliEquivPSUOrbitQuotient (r : ℕ) (ζ : ℂ) (g : ℕ) :
    relationModuli r ζ g ≃ₜ
      MulAction.orbitRel.Quotient (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
        ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ g) :=
  Homeomorph.Quotient.congrRight fun _ _ => by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨toPSL.rangeRestrict (ConjAct.ofConjAct u), by
        simpa [toPSL_rangeRestrict_smul_relationSet] using hu⟩
    · rintro ⟨p, hp⟩
      obtain ⟨u, rfl⟩ := toPSL.rangeRestrict_surjective p
      rw [toPSL_rangeRestrict_smul_relationSet] at hp
      exact ⟨ConjAct.toConjAct u, hp⟩

@[simp]
theorem relationModuliEquivPSUOrbitQuotient_mk {r : ℕ} {ζ : ℂ} {g : ℕ} (x : relationSet r ζ g) :
    relationModuliEquivPSUOrbitQuotient r ζ g (Quotient.mk _ x) = Quotient.mk'' x :=
  Homeomorph.Quotient.congrRight_mk _ x

@[simp]
theorem relationModuliEquivPSUOrbitQuotient_symm_mk {r : ℕ} {ζ : ℂ} {g : ℕ}
    (x : relationSet r ζ g) :
    (relationModuliEquivPSUOrbitQuotient r ζ g).symm (Quotient.mk'' x) = Quotient.mk _ x := by
  rw [← relationModuliEquivPSUOrbitQuotient_mk x, Homeomorph.symm_apply_apply]

/-- The representation model `relationModuli r ζ g` is Hausdorff, as the orbit space of the proper
`PSU(r)` action on `relationSet r ζ g`. -/
instance instT2SpaceRelationModuli (r : ℕ) (ζ : ℂ) (g : ℕ) : T2Space (relationModuli r ζ g) :=
  (relationModuliEquivPSUOrbitQuotient r ζ g).isEmbedding.t2Space

end ActionsAndTopology

section BoundaryCases

/-- For `r ≥ 2` and a primitive `r`-th root of unity `ζ`, the genus-zero (sphere) moduli is
empty. -/
theorem isEmpty_relationModuli_zero {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) :
    IsEmpty (relationModuli r ζ 0) := by
  have : IsEmpty (relationSet r ζ 0) := isEmpty_relationSet_zero hr hζ
  infer_instance

/-- At rank one with a primitive `1`-st root of unity (`ζ = 1`), the moduli space is nonempty in
every genus (and a subsingleton by `TauCeti.instSubsingletonRelationSet`). -/
theorem nonempty_relationModuli_rank_one {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 1) (g : ℕ) :
    Nonempty (relationModuli 1 ζ g) := by
  obtain ⟨x⟩ := nonempty_relationSet_rank_one hζ g
  exact ⟨Quotient.mk _ x⟩

/-- At rank one with `ζ = 1`, the moduli space is simply connected in every genus. -/
theorem simplyConnectedSpace_relationModuli_rank_one {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 1) (g : ℕ) :
    SimplyConnectedSpace (relationModuli 1 ζ g) := by
  -- `Subsingleton` is inferred via `Quotient.instSubsingletonQuotient`; only `Nonempty` is needed.
  have : Nonempty (relationModuli 1 ζ g) := nonempty_relationModuli_rank_one hζ g
  exact SimplyConnectedSpace.ofContractible _

end BoundaryCases

section CentralTwistAction

instance instContinuousSMulCenterTwistRelationSet (r : ℕ) (ζ : ℂ) (g : ℕ) :
    ContinuousSMul
      (Fin g → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
        Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
      (relationSet r ζ g) where
  continuous_smul := by
    have hcoord (j : Fin g)
        (π₁ : Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
            Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) →
          Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ)) (hπ₁ : Continuous π₁)
        (π₂ : Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ →
          Matrix.specialUnitaryGroup (Fin r) ℂ) (hπ₂ : Continuous π₂) :
        Continuous fun p :
          (Fin g → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
            Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ)) × relationSet r ζ g =>
          (π₁ (p.1 j)).val * π₂ (p.2.val j) :=
      (continuous_subtypeVal.comp (hπ₁.comp ((continuous_apply j).comp continuous_fst))).mul
        (hπ₂.comp ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)))
    refine continuous_induced_rng.mpr ?_
    refine (continuous_pi fun j =>
      (hcoord j Prod.fst continuous_fst Prod.fst continuous_fst).prodMk
        (hcoord j Prod.snd continuous_snd Prod.snd continuous_snd)).congr ?_
    rintro ⟨ε, x⟩
    exact funext fun j => (coe_centerTwist_smul_relationSet ε x j).symm

/-- The homeomorphism between `relationModuli r ζ g` and the `PSU(r)` orbit quotient is
equivariant with respect to the central-twist action. -/
@[simp]
theorem relationModuliEquivPSUOrbitQuotient_smul {r : ℕ} {ζ : ℂ} {g : ℕ}
    (ε : Fin g → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
    (q : relationModuli r ζ g) :
    relationModuliEquivPSUOrbitQuotient r ζ g (ε • q) =
      ε • relationModuliEquivPSUOrbitQuotient r ζ g q :=
  Quotient.inductionOn q fun _ => by
    simp only [MulAction.orbitRel.Quotient.smul_mk, relationModuliEquivPSUOrbitQuotient_mk]

/-- The inverse homeomorphism between `relationModuli r ζ g` and the `PSU(r)` orbit quotient
is equivariant with respect to the central-twist action. -/
@[simp]
theorem relationModuliEquivPSUOrbitQuotient_symm_smul {r : ℕ} {ζ : ℂ} {g : ℕ}
    (ε : Fin g → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
    (q : MulAction.orbitRel.Quotient (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ g)) :
    (relationModuliEquivPSUOrbitQuotient r ζ g).symm (ε • q) =
      ε • (relationModuliEquivPSUOrbitQuotient r ζ g).symm q :=
  Quotient.inductionOn q fun _ => by
    simp only [MulAction.orbitRel.Quotient.smul_mk, relationModuliEquivPSUOrbitQuotient_symm_mk]

/-- The central-twist action on `relationModuli r ζ g` is continuous. -/
instance instContinuousSMulCenterTwistRelationModuli (r : ℕ) (ζ : ℂ) (g : ℕ) :
    ContinuousSMul
      (Fin g → Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ) ×
        Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ))
      (relationModuli r ζ g) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (MulAction.isOpenQuotientMap_quotientMk (Γ := ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ))
        (T := relationSet r ζ g))).continuous_comp_iff,
      MulAction.orbitRel.Quotient.smul_comp_prodMap_mk]
    exact continuous_quot_mk.comp continuous_smul

end CentralTwistAction

end GaugeModuli

end TauCeti

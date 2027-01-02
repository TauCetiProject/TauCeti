/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Alternating.FiveRecognition
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints
public import TauCeti.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Pole

import Mathlib.Tactic

/-!
# Klein's identification of the finite rotation groups

This file identifies the groups in the pole-signature list for a finite subgroup of
`SO(3, ℝ)`: cyclic, dihedral, `A₄`, `S₄`, and `A₅`.  It consumes the native pole, orbit and
stabilizer results of `TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Pole`; it does not
repeat their fixed-axis theorem, Burnside count, or signature arithmetic.

The proofs are modified from Fedor K. Popov's Apache-2.0 Lean_VOA source, commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`, file
`VOA/Maintained/Foundations/Dependencies/Classification/COne/FiniteRotationGroups.lean`.
The mathematical classification is described in A. Kirillov Jr., _Quiver Representations and
Quiver Varieties_, Theorem 8.2 and Corollary 8.3, printed p.135, and F. Popov--D. Rastelli,
_Vertex Operator Algebras in Lean_ v1.1, printed p.1156.  The roadmap target is
TauCetiRoadmap McKaySkewGroup §0.2.

Only identification up to abstract group isomorphism is proved here.  Conjugacy inside `SO(3)`,
the real rotation character, and the lift through `SU(2) → SO(3)` remain open parts of
McKaySkewGroup §0.2.
-/

public section

open Matrix MulAction

namespace TauCeti.Matrix.SpecialOrthogonalGroup

variable {K : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}

/-! ### Cyclic and dihedral cases -/

/-- **Cyclic identification.** A finite rotation group with two pole orbits is explicitly
isomorphic to the cyclic group of its order. -/
noncomputable def cyclicMulEquivOfCardOrbitRelQuotientPolesEqTwo [Finite K]
    (h : Nat.card (orbitRel.Quotient K (poles K)) = 2) :
    K ≃* Multiplicative (ZMod (Nat.card K)) :=
  (zmodCyclicMulEquiv (isCyclic_of_card_orbitRel_quotient_poles_eq_two h)).symm

/-- An element outside an index-two pole stabilizer sends the pole to its antipode. -/
theorem smul_eq_neg_of_notMem_stabilizer_of_index_eq_two [Finite K] (p : poles K)
    (hidx : (stabilizer K p).index = 2) {s : K} (hs : s ∉ stabilizer K p) :
    s • p = -p := by
  have horbit : Nat.card (orbit K p) = 2 := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
    exact hidx
  exact (smul_eq_or_eq_neg_of_natCard_orbit_le_two horbit.le s).resolve_left
    (fun h => hs (mem_stabilizer_iff.mpr h))

/-- An element outside an index-two pole stabilizer is a half-turn. -/
theorem mul_self_eq_one_of_notMem_stabilizer_of_index_eq_two [Finite K] (p : poles K)
    (hidx : (stabilizer K p).index = 2) {s : K} (hs : s ∉ stabilizer K p) : s * s = 1 := by
  have hsp := smul_eq_neg_of_notMem_stabilizer_of_index_eq_two p hidx hs
  obtain ⟨w, hw1, hsw⟩ :=
    exists_dotProduct_self_eq_one_mulVec_eq_self_of_mem_specialOrthogonalGroup
      (by decide) (s : specialOrthogonalGroup (Fin 3) ℝ).property
  have hwp : w ⬝ᵥ (p : Fin 3 → ℝ) = 0 := by
    have hsorth := (mem_specialOrthogonalGroup_iff.mp
      (s : specialOrthogonalGroup (Fin 3) ℝ).property).1
    have hdot := mem_orthogonalGroup_iff_dotProduct_mulVec.mp hsorth w (p : Fin 3 → ℝ)
    rw [hsw, ← poles.coe_smul_eq_mulVec, hsp, poles.coe_neg, dotProduct_neg] at hdot
    linarith
  have hcross : (w ⨯₃ (p : Fin 3 → ℝ)) ⬝ᵥ (w ⨯₃ (p : Fin 3 → ℝ)) = 1 := by
    rw [cross_dot_cross, hw1, poles.coe_dotProduct_self, hwp, dotProduct_comm, hwp]
    norm_num
  have hsq : ((s * s : K) : specialOrthogonalGroup (Fin 3) ℝ) = 1 := by
    apply Subtype.ext
    refine eq_one_of_mem_specialOrthogonalGroup_of_mulVec_eq_self_of_isRegular_cross_dotProduct
      ((s * s : K) : specialOrthogonalGroup (Fin 3) ℝ).property ?_ ?_
        (IsRegular.of_ne_zero (hcross.symm ▸ one_ne_zero))
    · change (((s : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (s : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w = w
      rw [← Matrix.mulVec_mulVec, hsw, hsw]
    · change (((s : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (s : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (p : Fin 3 → ℝ) = p
      rw [← Matrix.mulVec_mulVec, ← poles.coe_smul_eq_mulVec, hsp,
        poles.coe_neg, Matrix.mulVec_neg, ← poles.coe_smul_eq_mulVec, hsp, poles.coe_neg, neg_neg]
  exact Subtype.ext hsq

/-- **Dihedral identification.** An index-two pole stabilizer supplies the rotation subgroup;
the elements outside it are the half-turns, so the abstract index-two recognition theorem gives
an explicit dihedral isomorphism. -/
noncomputable def dihedralMulEquivOfStabilizerIndexEqTwo [Finite K] (p : poles K)
    (hidx : (stabilizer K p).index = 2) :
    K ≃* DihedralGroup (Nat.card (stabilizer K p)) :=
  (Classical.choice (Subgroup.nonempty_dihedralGroup_mulEquiv_of_index_eq_two
    (stabilizer K p) hidx (fun _s hs => by
      rw [pow_two]
      exact mul_self_eq_one_of_notMem_stabilizer_of_index_eq_two p hidx hs))).symm

/-! ### Faithful actions on pole orbits -/

/-- A nonidentity rotation cannot fix three distinct poles. -/
theorem eq_one_of_forall_smul_eq_on_set [Finite K] (S : Set (poles K))
    (hS : 3 ≤ Nat.card S) (g : K) (hg : ∀ q ∈ S, g • q = q) : g = 1 := by
  by_contra hne
  have hsub : S ⊆ fixedBy (poles K) g := fun q hq => mem_fixedBy.mpr (hg q hq)
  let f : S → fixedBy (poles K) g := fun q => ⟨q, hsub q.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun q : fixedBy (poles K) g => (q : poles K)) h
  have hle := Nat.card_le_card_of_injective f hf
  rw [card_fixedBy_poles hne] at hle
  omega

/-- The permutation representation on an orbit containing at least three poles is faithful. -/
theorem toPermHom_orbit_injective [Finite K] (p : poles K)
    (h3 : 3 ≤ Nat.card (orbit K p)) :
    Function.Injective (toPermHom K (orbit K p)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine eq_one_of_forall_smul_eq_on_set (orbit K p) h3 g fun q hq => ?_
  have h := congrArg (fun σ : Equiv.Perm (orbit K p) => (σ ⟨q, hq⟩ : poles K)) hg
  exact h

/-- **Tetrahedral identification.** A rotation group of order twelve with a four-point pole orbit
is explicitly isomorphic to `A₄` through its faithful action on that orbit. -/
noncomputable def alternatingFourMulEquivOfCardOrbitEqFour [Finite K] (p : poles K)
    (hO : Nat.card (orbit K p) = 4) (hK : Nat.card K = 12) :
    K ≃* alternatingGroup (Fin 4) := by
  let e : orbit K p ≃ Fin 4 := Finite.equivFinOfCardEq hO
  let ψ : K →* Equiv.Perm (Fin 4) :=
    (Equiv.permCongrHom e).toMonoidHom.comp (toPermHom K (orbit K p))
  have hψ : Function.Injective ψ :=
    (Equiv.permCongrHom e).injective.comp (toPermHom_orbit_injective p (by omega))
  have hcard : Nat.card ψ.range = 12 := by
    rw [← hK]
    exact (Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv).symm
  have hidx : ψ.range.index = 2 := by
    have h := ψ.range.index_mul_card
    rw [hcard, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    norm_num [Nat.factorial] at h
    omega
  exact (MonoidHom.ofInjective hψ).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx))

/-- Read the stabilizer order of the chosen representative of an orbit. -/
theorem card_stabilizer_out (ω : orbitRel.Quotient K (poles K)) :
    Nat.card (stabilizer K ω.out) = cardStabilizerOnOrbit ω := by
  rw [← cardStabilizerOnOrbit_mk, Quotient.out_eq']

/-- The tetrahedral `(2,3,3)` pole data determines an explicit `A₄` isomorphism. -/
noncomputable def alternatingFourMulEquivOfPoleData [Finite K]
    (e : Fin 3 ≃ orbitRel.Quotient K (poles K))
    (h3 : cardStabilizerOnOrbit (e 2) = 3) (hK : Nat.card K = 12) :
    K ≃* alternatingGroup (Fin 4) := by
  let p := (e 2).out
  have hp : Nat.card (stabilizer K p) = 3 := (card_stabilizer_out (e 2)).trans h3
  have hO : Nat.card (orbit K p) = 4 := by
    have h : Nat.card (orbit K p) * Nat.card (stabilizer K p) = Nat.card K := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (orbitProdStabilizerEquivGroup K p)
    rw [hp, hK] at h
    omega
  exact alternatingFourMulEquivOfCardOrbitEqFour p hO hK

/-! ### Octahedral case -/

/-- Two poles which are neither equal nor antipodal have nonzero cross product. -/
theorem cross_ne_zero_of_poles {q w : poles K} (h1 : w ≠ q) (h2 : w ≠ -q) :
    (q : Fin 3 → ℝ) ⨯₃ (w : Fin 3 → ℝ) ≠ 0 := by
  intro h0
  rcases (TauCeti.cross_eq_zero_iff_eq_or_eq_neg
    (poles.coe_dotProduct_self q |>.trans (poles.coe_dotProduct_self w).symm)).mp h0 with h | h
  · exact h1 (Subtype.ext h)
  · exact h2 (Subtype.ext h)

/-- A rotation fixing two nonantipodal poles is the identity. -/
theorem eq_one_of_fixes_poles {q w : poles K} (h1 : w ≠ q) (h2 : w ≠ -q) (g : K)
    (hq : g • q = q) (hw : g • w = w) : g = 1 := by
  have hmat : ((g : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    eq_one_of_mem_specialOrthogonalGroup_of_mulVec_eq_self_of_isRegular_cross_dotProduct
      (u := (q : Fin 3 → ℝ)) (w := (w : Fin 3 → ℝ))
      (g : specialOrthogonalGroup (Fin 3) ℝ).property
      (by simpa [← poles.coe_smul_eq_mulVec] using congrArg Subtype.val hq)
      (by simpa [← poles.coe_smul_eq_mulVec] using congrArg Subtype.val hw)
      (IsRegular.of_ne_zero (dotProduct_self_eq_zero.not.mpr (cross_ne_zero_of_poles h1 h2)))
  exact Subtype.ext (Subtype.ext hmat)

/-- A finite set of at least three poles contains a pole different from a prescribed antipodal
pair. -/
theorem exists_third_pole [Finite K] (S : Set (poles K)) (hS : 3 ≤ Nat.card S) (q : poles K) :
    ∃ w ∈ S, w ≠ q ∧ w ≠ -q := by
  by_contra hall
  push Not at hall
  have hsub : S ⊆ {q, -q} := fun w hw => by
    by_cases h : w = q
    · exact Or.inl h
    · exact Or.inr (hall w hw h)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({q, -q} : Set (poles K)).ncard ≤ 2 :=
    (Set.ncard_insert_le q {-q}).trans (by rw [Set.ncard_singleton])
  rw [Nat.card_coe_set_eq] at hS
  omega

/-- If a stable set of at least three poles has stabilizers of order three, a rotation sending
each pole either to itself or to its antipode is the identity. -/
theorem eq_one_of_fix_or_neg [Finite K] (S : Set (poles K)) (hS : 3 ≤ Nat.card S)
    (hstab : ∀ x : K, ∀ q ∈ S, x • q ∈ S)
    (h3 : ∀ q ∈ S, Nat.card (stabilizer K q) = 3)
    (g : K) (hg : ∀ q ∈ S, g • q = q ∨ g • q = -q) : g = 1 := by
  have hcube : ∀ x : K, ∀ q ∈ S, x • q = q → x ^ 3 = 1 := by
    intro x q hq hxq
    have h := pow_card_eq_one' (G := stabilizer K q) (x := ⟨x, hxq⟩)
    rw [h3 q hq] at h
    exact congrArg Subtype.val h
  obtain ⟨q0, hq0⟩ : ∃ q, q ∈ S := by
    by_contra h0
    push Not at h0
    have : S = ∅ := Set.eq_empty_of_forall_notMem h0
    rw [this] at hS
    simp at hS
  by_cases hfix : ∃ q ∈ S, g • q = q
  · obtain ⟨q, hq, hgq⟩ := hfix
    obtain ⟨w, hw, hw1, hw2⟩ := exists_third_pole S hS q
    rcases hg w hw with hgw | hgw
    · exact eq_one_of_fixes_poles hw1 hw2 g hgq hgw
    · have hg2 : g ^ 2 = 1 := by
        refine eq_one_of_fixes_poles hw1 hw2 _ ?_ ?_
        · rw [pow_two, mul_smul, hgq, hgq]
        · rw [pow_two, mul_smul, hgw, poles.smul_neg, hgw, neg_neg]
      have hg3 := hcube g q hq hgq
      calc
        g = g ^ 3 * (g ^ 2)⁻¹ := by group
        _ = 1 := by rw [hg3, hg2]; group
  · push Not at hfix
    have hneg : ∀ q ∈ S, g • q = -q := fun q hq => (hg q hq).resolve_left (hfix q hq)
    by_contra hne
    have hneBot : stabilizer K q0 ≠ ⊥ := by
      rw [← Subgroup.one_lt_card_iff_ne_bot, h3 q0 hq0]
      norm_num
    obtain ⟨ρ', hρ'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hneBot
    set ρ : K := ρ'.val
    have hρq : ρ • q0 = q0 := ρ'.property
    have hρ1 : ρ ≠ 1 := fun h => hρ' (Subtype.ext h)
    have hcomm : g⁻¹ * (ρ * g * ρ⁻¹) = 1 := by
      refine eq_one_of_forall_smul_eq_on_set S hS _ fun q hq => ?_
      have hq' : ρ⁻¹ • q ∈ S := hstab _ _ hq
      have hgq : g • q = -q := hneg q hq
      rw [mul_smul, mul_smul, mul_smul, hneg _ hq', poles.smul_neg, smul_inv_smul,
        inv_smul_eq_iff, hgq]
    have hcomm' : ρ * g = g * ρ := by
      have h := congrArg (g * · * ρ) hcomm
      simpa [mul_assoc] using h
    have hg1 : ((g : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 :=
      fun h => hne (Subtype.ext (Subtype.ext h))
    obtain ⟨x, hx1, hgx⟩ :=
      exists_dotProduct_self_eq_one_mulVec_eq_self_of_mem_specialOrthogonalGroup
        (by decide) (g : specialOrthogonalGroup (Fin 3) ℝ).property
    have hgq0 : ((g : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ q0 =
        -(q0 : Fin 3 → ℝ) := by
      simpa [← poles.coe_smul_eq_mulVec] using congrArg Subtype.val (hneg q0 hq0)
    have hcross : (q0 : Fin 3 → ℝ) ⨯₃ x ≠ 0 := by
      intro h0
      rcases (TauCeti.cross_eq_zero_iff_eq_or_eq_neg
        (poles.coe_dotProduct_self q0 |>.trans hx1.symm)).mp h0 with h | h
      · rw [h, hgq0] at hgx
        apply poles.neg_ne_self q0
        apply Subtype.ext
        change -(q0 : Fin 3 → ℝ) = q0
        exact hgx
      · rw [h, Matrix.mulVec_neg, hgq0, neg_neg] at hgx
        apply poles.neg_ne_self q0
        apply Subtype.ext
        change -(q0 : Fin 3 → ℝ) = q0
        exact hgx.symm
    have hρq' : ((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ q0 = q0 :=
      by simpa [← poles.coe_smul_eq_mulVec] using congrArg Subtype.val hρq
    have hρxfix : ((g : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) =
        ((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := by
      calc
        _ = ((((g * ρ : K) : specialOrthogonalGroup (Fin 3) ℝ) :
              Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
          rw [Subgroup.coe_mul, Submonoid.coe_mul, Matrix.mulVec_mulVec]
        _ = ((((ρ * g : K) : specialOrthogonalGroup (Fin 3) ℝ) :
              Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by rw [hcomm']
        _ = ((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := by
          rw [Subgroup.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hgx]
    have hnorm : (((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) ⬝ᵥ
        (((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = x ⬝ᵥ x :=
      mem_orthogonalGroup_iff_dotProduct_mulVec.mp
        ((mem_specialOrthogonalGroup_iff.mp
          (ρ : specialOrthogonalGroup (Fin 3) ℝ).property).1) x x
    have hρx : ((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x ∨
        ((ρ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = -x :=
      eq_or_eq_neg_of_mem_specialOrthogonalGroup_of_mulVec_eq_self
        (g : specialOrthogonalGroup (Fin 3) ℝ).property hg1 hnorm.symm hgx hρxfix
    rcases hρx with h | h
    · apply hρ1
      exact Subtype.ext (Subtype.ext
        (eq_one_of_mem_specialOrthogonalGroup_of_mulVec_eq_self_of_isRegular_cross_dotProduct
          (u := (q0 : Fin 3 → ℝ)) (w := x)
          (ρ : specialOrthogonalGroup (Fin 3) ℝ).property hρq' h
          (IsRegular.of_ne_zero (dotProduct_self_eq_zero.not.mpr hcross))))
    · have hρ2 : ρ ^ 2 = 1 := by
        have hq2 : (((ρ ^ 2 : K) : specialOrthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ q0 = q0 := by
          rw [pow_two, Subgroup.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hρq', hρq']
        have hx2 : (((ρ ^ 2 : K) : specialOrthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x := by
          rw [pow_two, Subgroup.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, h,
            Matrix.mulVec_neg, h, neg_neg]
        exact Subtype.ext (Subtype.ext
          (eq_one_of_mem_specialOrthogonalGroup_of_mulVec_eq_self_of_isRegular_cross_dotProduct
            (u := (q0 : Fin 3 → ℝ)) (w := x)
            ((ρ ^ 2 : K) : specialOrthogonalGroup (Fin 3) ℝ).property hq2 hx2
            (IsRegular.of_ne_zero (dotProduct_self_eq_zero.not.mpr hcross))))
      have hρ3 := hcube ρ q0 hq0 hρq
      exact hρ1 (calc
        ρ = ρ ^ 3 * (ρ ^ 2)⁻¹ := by group
        _ = 1 := by rw [hρ3, hρ2]; group)

/-- The antipode belongs to a pole's orbit when its stabilizer order occurs in exactly one of the
three listed pole orbits. -/
theorem neg_mem_orbit_of_unique_stabilizer
    (e : Fin 3 ≃ orbitRel.Quotient K (poles K)) (i : Fin 3)
    (huniq : ∀ j, cardStabilizerOnOrbit (e j) = cardStabilizerOnOrbit (e i) → j = i) :
    -((e i).out) ∈ orbit K (e i).out := by
  have hcard : cardStabilizerOnOrbit
      (Quotient.mk'' (-((e i).out)) : orbitRel.Quotient K (poles K)) =
      cardStabilizerOnOrbit (e i) := by
    rw [cardStabilizerOnOrbit_mk, poles.stabilizer_neg, ← card_stabilizer_out]
  have heq : (Quotient.mk'' (-((e i).out)) : orbitRel.Quotient K (poles K)) = e i := by
    rw [← e.apply_symm_apply
      (Quotient.mk'' (-((e i).out)) : orbitRel.Quotient K (poles K))]
    exact congrArg e (huniq _ (by simpa only [e.apply_symm_apply] using hcard))
  exact Quotient.eq''.mp (heq.trans (Quotient.out_eq' (e i)).symm)

open scoped Pointwise in
/-- **Octahedral identification.** A group of order twenty-four with a pole orbit of stabilizer
order three, closed under antipodes, is explicitly isomorphic to `S₄` through its action on the
four unoriented axes. -/
noncomputable def permFourMulEquivOfOrbit [Finite K] (p : poles K) (hK : Nat.card K = 24)
    (h3 : Nat.card (stabilizer K p) = 3) (hneg : -p ∈ orbit K p) :
    K ≃* Equiv.Perm (Fin 4) := by
  classical
  let O := orbit K p
  have hO : Nat.card O = 8 := by
    have h : Nat.card (orbit K p) * Nat.card (stabilizer K p) = Nat.card K := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (orbitProdStabilizerEquivGroup K p)
    rw [h3, hK] at h
    change Nat.card O * 3 = 24 at h
    omega
  let A0 : Set (poles K) := {p, -p}
  have smulA0 : ∀ x : K, x • A0 = {x • p, -(x • p)} := by
    intro x
    change x • ({p, -p} : Set (poles K)) = {x • p, -(x • p)}
    rw [Set.smul_set_insert, Set.smul_set_singleton, poles.smul_neg]
  let Ax := orbit K A0
  have hle : stabilizer K p ≤ stabilizer K A0 := by
    intro x hx
    rw [mem_stabilizer_iff] at hx ⊢
    rw [smulA0, hx]
  let h : K := Classical.choose (mem_orbit_iff.mp hneg)
  have hh : h • p = -p := Classical.choose_spec (mem_orbit_iff.mp hneg)
  have hhA : h ∈ stabilizer K A0 := by
    rw [mem_stabilizer_iff, smulA0, hh, neg_neg, Set.pair_comm]
  have hhp : h ∉ stabilizer K p := fun hm => by
    rw [mem_stabilizer_iff, hh] at hm
    exact poles.neg_ne_self p hm
  have hdvd : 3 ∣ Nat.card (stabilizer K A0) := by
    have h := Subgroup.card_dvd_of_le hle
    rwa [h3] at h
  have hne3 : Nat.card (stabilizer K A0) ≠ 3 := fun he =>
    hhp ((Subgroup.eq_of_le_of_card_ge hle (by rw [he, h3])) ▸ hhA)
  have hAx : Nat.card Ax * Nat.card (stabilizer K A0) = 24 := by
    rw [← hK, Nat.card_coe_set_eq, ← index_stabilizer, Subgroup.index_mul_card]
  have hAxLe : Nat.card Ax ≤ 4 := by
    obtain ⟨c, hc⟩ := hdvd
    obtain ⟨k, hk⟩ : ∃ k, Nat.card Ax = k := ⟨_, rfl⟩
    rw [hc, hk] at hAx
    rw [hc] at hne3
    rw [hk]
    have hc1 : c ≠ 1 := fun h1 => hne3 (by rw [h1])
    have hc0 : c ≠ 0 := fun h0 => by rw [h0] at hAx; simp at hAx
    by_contra hlt
    have : 5 * (3 * 2) ≤ k * (3 * c) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 3 (by omega))
    omega
  have hinj : Function.Injective (toPermHom K Ax) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hfixA : ∀ A ∈ Ax, g • A = A := fun A hA => by
      have h := congrArg (fun σ : Equiv.Perm Ax => (σ ⟨A, hA⟩ : Set (poles K))) hg
      exact h
    refine eq_one_of_fix_or_neg O (by omega)
      (fun x q hq => mem_orbit_of_mem_orbit x hq)
      (fun q hq => (card_stabilizer_of_orbitRel
        (orbitRel_apply.mpr hq)).trans h3) g fun q hq => ?_
    obtain ⟨x, rfl⟩ := mem_orbit_iff.mp hq
    have hA : x • A0 ∈ Ax := mem_orbit A0 x
    have hmem : g • (x • p) ∈ g • (x • A0) := Set.smul_mem_smul_set (by rw [smulA0]; simp)
    rw [hfixA _ hA, smulA0] at hmem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hAx4 : Nat.card Ax = 4 := by
    have hle' := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_perm, hK] at hle'
    obtain ⟨k, hk⟩ : ∃ k, Nat.card Ax = k := ⟨_, rfl⟩
    rw [hk] at hle' ⊢
    by_contra hne
    have _hk4 : k ≤ 4 := by simpa [hk] using hAxLe
    have hk3 : k ≤ 3 := by omega
    have hfac := Nat.factorial_le hk3
    norm_num [Nat.factorial] at hfac
    omega
  let e : Ax ≃ Fin 4 := Finite.equivFinOfCardEq hAx4
  let ψ : K →* Equiv.Perm (Fin 4) :=
    (Equiv.permCongrHom e).toMonoidHom.comp (toPermHom K Ax)
  have hψ : Function.Injective ψ := (Equiv.permCongrHom e).injective.comp hinj
  have hcard : Nat.card K = Nat.card (Equiv.Perm (Fin 4)) := by
    rw [hK, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  exact MulEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ, hcard⟩)

/-- The octahedral `(2,3,4)` pole data determines an explicit `S₄` isomorphism. -/
noncomputable def permFourMulEquivOfPoleData [Finite K]
    (e : Fin 3 ≃ orbitRel.Quotient K (poles K))
    (h0 : cardStabilizerOnOrbit (e 0) = 2)
    (h1 : cardStabilizerOnOrbit (e 1) = 3)
    (h2 : cardStabilizerOnOrbit (e 2) = 4) (hK : Nat.card K = 24) :
    K ≃* Equiv.Perm (Fin 4) := by
  let p := (e 1).out
  have hp : Nat.card (stabilizer K p) = 3 := (card_stabilizer_out (e 1)).trans h1
  have hneg : -p ∈ orbit K p := neg_mem_orbit_of_unique_stabilizer e 1 fun j hj => by
    fin_cases j
    · have hj' : cardStabilizerOnOrbit (e 0) = cardStabilizerOnOrbit (e 1) := by
        simpa using hj
      have _hbad : (2 : ℕ) = 3 := h0.symm.trans (hj'.trans h1)
      omega
    · rfl
    · have hj' : cardStabilizerOnOrbit (e 2) = cardStabilizerOnOrbit (e 1) := by
        simpa using hj
      have _hbad : (4 : ℕ) = 3 := h2.symm.trans (hj'.trans h1)
      omega
  exact permFourMulEquivOfOrbit p hK hp hneg

/-! ### Icosahedral case -/

/-- Every nonidentity rotation fixes a pole. -/
theorem exists_pole_smul_eq_self {g : K} (hg : g ≠ 1) : ∃ q : poles K, g • q = q := by
  obtain ⟨q, hq⟩ := exists_fixedBy_poles_eq_pair hg
  refine ⟨q, mem_fixedBy.mp ?_⟩
  rw [hq]
  simp

/-- Double counting of pairs `(x, v)` with `1 ≠ x ∈ H` fixing the pole `v ∈ O`. -/
theorem double_count_fixed_poles [Finite K] (H : Subgroup K) (O : Set (poles K)) (n : ℕ)
    (hOH : ∀ v ∈ O, ∀ x ∈ stabilizer K v, x ∈ H)
    (hn : ∀ v ∈ O, Nat.card (stabilizer K v) = n) :
    Nat.card O * (n - 1) ≤ (Nat.card H - 1) * 2 := by
  classical
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Fintype (poles K) := Fintype.ofFinite _
  set Hf : Finset K := Finset.univ.filter fun x => x ∈ H ∧ x ≠ 1
  set Of : Finset (poles K) := O.toFinset
  have hcomm : ∑ x ∈ Hf, (Of.filter fun v => x • v = v).card =
      ∑ v ∈ Of, (Hf.filter fun x => x • v = v).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hHf : Hf.card + 1 = Nat.card H := by
    have h1 : Hf = (Finset.univ.filter fun x => x ∈ H).erase 1 := by
      ext x
      simp [Hf, and_comm]
    rw [h1, Finset.card_erase_of_mem (by simp [H.one_mem]), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have : 0 < (Finset.univ.filter fun x => x ∈ H).card :=
      Finset.card_pos.mpr ⟨1, by simp [H.one_mem]⟩
    omega
  have hle : ∀ x ∈ Hf, (Of.filter fun v => x • v = v).card ≤ 2 := by
    intro x hx
    have hx1 : x ≠ 1 := (Finset.mem_filter.mp hx).2.2
    calc
      (Of.filter fun v => x • v = v).card =
          Set.ncard (↑(Of.filter fun v => x • v = v) : Set (poles K)) :=
        (Set.ncard_coe_finset _).symm
      _ ≤ (fixedBy (poles K) x).ncard :=
        Set.ncard_le_ncard (fun v hv => by simpa using (Finset.mem_filter.mp hv).2)
          (Set.toFinite _)
      _ = 2 := by rw [← Nat.card_coe_set_eq]; exact card_fixedBy_poles hx1
  have heq : ∀ v ∈ Of, (Hf.filter fun x => x • v = v).card = n - 1 := by
    intro v hv
    have hvO : v ∈ O := Set.mem_toFinset.mp hv
    have h1 : Hf.filter (fun x => x • v = v) =
        (Finset.univ.filter fun x => x ∈ stabilizer K v).erase 1 := by
      ext x
      simp only [Hf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        mem_stabilizer_iff]
      constructor
      · rintro ⟨⟨-, hx1⟩, hx2⟩
        exact ⟨hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨⟨hOH v hvO x (mem_stabilizer_iff.mpr hx2), hx1⟩, hx2⟩
    rw [h1, Finset.card_erase_of_mem (by simp)]
    have hc : (Finset.univ.filter fun x => x ∈ stabilizer K v).card = n := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hn v hvO
    rw [hc]
  have hL := Finset.sum_le_card_nsmul Hf (fun x => (Of.filter fun v => x • v = v).card) 2 hle
  rw [hcomm, Finset.sum_congr rfl heq, Finset.sum_const, Set.toFinset_card,
    ← Nat.card_eq_fintype_card] at hL
  simp only [smul_eq_mul] at hL
  rw [← hHf, Nat.add_sub_cancel]
  exact hL

/-- Under `(2,3,5)` pole data, every nontrivial normal subgroup has at least sixteen elements. -/
theorem sixteen_le_card_normal_of_stabilizer_cases [Finite K] (hK : Nat.card K = 60)
    (hcases : ∀ q : poles K, Nat.card (stabilizer K q) = 2 ∨
      Nat.card (stabilizer K q) = 3 ∨ Nat.card (stabilizer K q) = 5)
    (H : Subgroup K) [hHn : H.Normal] (hH : H ≠ ⊥) : 16 ≤ Nat.card H := by
  obtain ⟨k', hk'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  set k : K := k'.val
  have hk1 : k ≠ 1 := fun h => hk' (Subtype.ext h)
  obtain ⟨q, hkq⟩ := exists_pole_smul_eq_self hk1
  obtain ⟨n, hn⟩ : ∃ n, Nat.card (stabilizer K q) = n := ⟨_, rfl⟩
  have hncases := hcases q
  rw [hn] at hncases
  have hprime : n.Prime := by
    rcases hncases with h | h | h <;> rw [h] <;> norm_num
  let _ : Fact n.Prime := Fact.mk hprime
  have hstabH : ∀ x ∈ stabilizer K q, x ∈ H := by
    intro x hx
    have hne : (⟨k, hkq⟩ : stabilizer K q) ≠ 1 := fun h =>
      hk1 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_prime_card hn (g' := ⟨x, hx⟩) hne)
    have hm' := congrArg Subtype.val hm
    simp only [Subgroup.coe_zpow] at hm'
    rw [← hm']
    exact H.zpow_mem k'.property m
  have horbitH : ∀ v ∈ orbit K q, ∀ x ∈ stabilizer K v, x ∈ H := by
    intro v hv x hx
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hv
    have h1 : g⁻¹ * x * g ∈ stabilizer K q := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.mp hx, inv_smul_smul]
    have hc := hHn.conj_mem _ (hstabH _ h1) g
    simpa [mul_assoc] using hc
  have hOn : Nat.card (orbit K q) * n = 60 := by
    rw [← hK, ← hn]
    rw [← Nat.card_prod]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup K q)
  have hL := double_count_fixed_poles H (orbit K q) n horbitH
    (fun v hv => (card_stabilizer_of_orbitRel (orbitRel_apply.mpr hv)).trans hn)
  rcases hncases with h | h | h <;> rw [h] at hOn hL <;> omega

/-- Under `(2,3,5)` pole data, no element of order five centralizes a subgroup of order four. -/
theorem not_five_normalizes_of_stabilizer_cases [Finite K]
    (hcases : ∀ q : poles K, Nat.card (stabilizer K q) = 2 ∨
      Nat.card (stabilizer K q) = 3 ∨ Nat.card (stabilizer K q) = 5)
    (V : Subgroup K) (hV : Nat.card V = 4) (ρ : K) (hρ : orderOf ρ = 5)
    (hcomm : ∀ v ∈ V, ρ * v * ρ⁻¹ = v) : False := by
  have hρ1 : ρ ≠ 1 := fun h => by rw [h, orderOf_one] at hρ; norm_num at hρ
  obtain ⟨w, hρw⟩ := exists_pole_smul_eq_self hρ1
  have h5 : Nat.card (stabilizer K w) = 5 := by
    have hd := orderOf_dvd_natCard (⟨ρ, hρw⟩ : stabilizer K w)
    rw [← Subgroup.orderOf_coe] at hd
    rw [hρ] at hd
    rcases hcases w with h | h | h <;> rw [h] at hd ⊢ <;> norm_num at hd
  have hrev : ∀ v ∈ V, v ≠ 1 → v • w = -w := by
    intro v hv hv1
    have hfix : ρ • (v • w) = v • w := by
      rw [← mul_smul, ← (show ρ * v * ρ⁻¹ * ρ = ρ * v by group), hcomm v hv, mul_smul, hρw]
    have hmem : v • w ∈ fixedBy (poles K) ρ := mem_fixedBy.mpr hfix
    rw [fixedBy_poles_eq_pair hρ1 hρw] at hmem
    rcases hmem with h | h
    · exfalso
      have h1 := orderOf_dvd_natCard (⟨v, h⟩ : stabilizer K w)
      rw [← Subgroup.orderOf_coe] at h1
      rw [h5] at h1
      have h2 : orderOf v ∣ 4 := by
        have hd := orderOf_dvd_natCard (⟨v, hv⟩ : V)
        rwa [← Subgroup.orderOf_coe, hV] at hd
      have ho : orderOf v = 1 :=
        Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 5 4) h1 h2
      exact hv1 (orderOf_eq_one_iff.mp ho)
    · exact h
  have hne : V ≠ ⊥ := fun h => by rw [h, Subgroup.card_bot] at hV; norm_num at hV
  obtain ⟨v1', hv1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  set v1 : K := v1'.val
  have hv1 : v1 ≠ 1 := fun h => hv1' (Subtype.ext h)
  obtain ⟨v2, hv2V, hv21, hv22⟩ : ∃ v2 ∈ V, v2 ≠ 1 ∧ v2 ≠ v1⁻¹ := by
    by_contra hall
    push Not at hall
    have hsub : (V : Set K) ⊆ {1, v1⁻¹} := fun x hx => by
      by_cases h : x = 1
      · exact Or.inl h
      · exact Or.inr (hall x hx h)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({1, v1⁻¹} : Set K).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hV] at hle
    omega
  have h12 : v1 * v2 ≠ 1 := fun h => hv22 (eq_inv_of_mul_eq_one_right h)
  have hbad := hrev _ (V.mul_mem v1'.property hv2V) h12
  rw [mul_smul, hrev v2 hv2V hv21, poles.smul_neg, hrev v1 v1'.property hv1,
    neg_neg] at hbad
  exact poles.neg_ne_self w hbad.symm

/-- Read the `(2,3,5)` stabilizer alternatives from an explicit listing of the pole orbits. -/
theorem card_stabilizer_cases_of_pole_data
    (e : Fin 3 ≃ orbitRel.Quotient K (poles K))
    (h0 : cardStabilizerOnOrbit (e 0) = 2)
    (h1 : cardStabilizerOnOrbit (e 1) = 3)
    (h2 : cardStabilizerOnOrbit (e 2) = 5) (q : poles K) :
    Nat.card (stabilizer K q) = 2 ∨ Nat.card (stabilizer K q) = 3 ∨
      Nat.card (stabilizer K q) = 5 := by
  generalize hi : e.symm (Quotient.mk'' q) = i
  fin_cases i
  · left
    have he : Quotient.mk'' q = e 0 := by
      have he' := congrArg e hi
      simp only [e.apply_symm_apply] at he'
      exact he'.trans (congrArg e (Fin.ext rfl))
    have hc : Nat.card (stabilizer K q) = cardStabilizerOnOrbit (e 0) := by
      rw [← cardStabilizerOnOrbit_mk, he]
    exact hc.trans h0
  · right; left
    have he : Quotient.mk'' q = e 1 := by
      have he' := congrArg e hi
      simp only [e.apply_symm_apply] at he'
      exact he'.trans (congrArg e (Fin.ext rfl))
    have hc : Nat.card (stabilizer K q) = cardStabilizerOnOrbit (e 1) := by
      rw [← cardStabilizerOnOrbit_mk, he]
    exact hc.trans h1
  · right; right
    have he : Quotient.mk'' q = e 2 := by
      have he' := congrArg e hi
      simp only [e.apply_symm_apply] at he'
      exact he'.trans (congrArg e (Fin.ext rfl))
    have hc : Nat.card (stabilizer K q) = cardStabilizerOnOrbit (e 2) := by
      rw [← cardStabilizerOnOrbit_mk, he]
    exact hc.trans h2

/-- The icosahedral `(2,3,5)` pole data determines an explicit `A₅` isomorphism. -/
noncomputable def alternatingFiveMulEquivOfPoleData [Finite K]
    (e : Fin 3 ≃ orbitRel.Quotient K (poles K))
    (h0 : cardStabilizerOnOrbit (e 0) = 2)
    (h1 : cardStabilizerOnOrbit (e 1) = 3)
    (h2 : cardStabilizerOnOrbit (e 2) = 5) (hK : Nat.card K = 60) :
    K ≃* alternatingGroup (Fin 5) :=
  TauCeti.AlternatingFiveRecognition.alternatingGroupFinFiveMulEquiv hK
    (sixteen_le_card_normal_of_stabilizer_cases hK
      (card_stabilizer_cases_of_pole_data e h0 h1 h2))
    (not_five_normalizes_of_stabilizer_cases
      (card_stabilizer_cases_of_pole_data e h0 h1 h2))

/-! ### Assembly -/

/-- **Klein's classification of finite rotation groups.** Every finite subgroup of `SO(3, ℝ)` is
isomorphic to a cyclic group, a dihedral group `Dₙ` with `n ≥ 2`, `A₄`, `S₄`, or `A₅`.

The cyclic alternative includes the trivial group. -/
theorem finiteRotationGroupClassification [Finite K] :
    Nonempty (K ≃* Multiplicative (ZMod (Nat.card K))) ∨
      (∃ n, 2 ≤ n ∧ Nat.card K = 2 * n ∧ Nonempty (K ≃* DihedralGroup n)) ∨
      Nonempty (K ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (K ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (K ≃* alternatingGroup (Fin 5)) := by
  by_cases hKbot : K = ⊥
  · left
    have hK1 : Nat.card K = 1 := (Subgroup.card_eq_one).mpr hKbot
    let _ : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hK1).1
    exact ⟨(zmodCyclicMulEquiv isCyclic_of_subsingleton).symm⟩
  let _ : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hKbot
  obtain htwo | hthree := natCard_orbitRel_quotient_eq_two_or_three K (poles K)
    (fun _ hg => card_fixedBy_poles hg) poles.exists_ne_one_smul_eq
  · left
    exact ⟨cyclicMulEquivOfCardOrbitRelQuotientPolesEqTwo htwo⟩
  obtain ⟨e, hdihedral | htetrahedral | hoctahedral | hicosahedral⟩ :=
    exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three
      K (poles K) (fun _ hg => card_fixedBy_poles hg) poles.exists_ne_one_smul_eq hthree
  · right; left
    rcases hdihedral with ⟨_h0, _h1, hK⟩
    let n := cardStabilizerOnOrbit (e 2)
    let p := (e 2).out
    have hn : 2 ≤ n := one_lt_cardStabilizerOnOrbit poles.exists_ne_one_smul_eq (e 2)
    have hp : Nat.card (stabilizer K p) = n := card_stabilizer_out (e 2)
    have hidx : (stabilizer K p).index = 2 := by
      have hm := (stabilizer K p).index_mul_card
      rw [hp, hK] at hm
      exact Nat.eq_of_mul_eq_mul_right (by omega) hm
    refine ⟨n, hn, hK, ⟨(dihedralMulEquivOfStabilizerIndexEqTwo p hidx).trans ?_⟩⟩
    rw [hp]
  · right; right; left
    exact ⟨alternatingFourMulEquivOfPoleData e htetrahedral.2.2.1 htetrahedral.2.2.2⟩
  · right; right; right; left
    exact ⟨permFourMulEquivOfPoleData e hoctahedral.1 hoctahedral.2.1
      hoctahedral.2.2.1 hoctahedral.2.2.2⟩
  · right; right; right; right
    exact ⟨alternatingFiveMulEquivOfPoleData e hicosahedral.1 hicosahedral.2.1
      hicosahedral.2.2.1 hicosahedral.2.2.2⟩

end TauCeti.Matrix.SpecialOrthogonalGroup

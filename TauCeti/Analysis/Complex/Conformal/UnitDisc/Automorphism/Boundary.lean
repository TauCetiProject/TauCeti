/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Basic

/-!
# Boundary values of disc automorphisms and the stability of marked discs

A holomorphic automorphism `z ↦ u (z - a) / (1 - conj a z)` of the unit disc `𝔻` extends
continuously to the unit circle, where the same formula is a permutation of `S¹`. This file makes
the automorphism group `Aut(𝔻)` (`TauCeti.unitDiscAut`) act on `Circle` by these boundary values.
The action is characterized by continuity at the boundary: `e • ζ` is the limit of `e • z` as
`z ∈ 𝔻` tends to `ζ` (`TauCeti.tendsto_unitDiscAut_smul_comap_nhds_iff`).

A disc with interior marks `P ⊆ 𝔻` and boundary marks `B ⊆ S¹` has as automorphisms the elements
of `Aut(𝔻)` fixing every mark, the subgroup `fixingSubgroup unitDiscAut P ⊓ fixingSubgroup
unitDiscAut B`. The marked disc is *stable*, that is, it has only finitely many automorphisms,
exactly when `|B| + 2 |P| ≥ 3`, and then its only automorphism is the identity. This is the
stability condition for a disc component of a bordered nodal curve with `|B|` boundary and `|P|`
interior special points. It matches the criterion for the sphere
(`Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard`): the double of the disc along its boundary
is a sphere with `|B| + 2 |P|` marks.

In the unstable cases there are infinitely many automorphisms: the rotations about the mark when
there is one interior mark, and a one-parameter family of hyperbolic automorphisms fixing two
boundary points when there are at most two boundary marks. For two boundary marks, sent to the two
ends of the strip `ℝ × (0, 1)`, these are the real translations of the strip
(`TauCeti.exists_eqOn_add_of_bijOn_strip`).

## Main results

* `TauCeti.unitDiscStandardAutomorphismBoundary`: the boundary value `u (ζ - a) / (1 - conj a ζ)`
  of a standard automorphism at a point `ζ` of the unit circle.
* `TauCeti.unitDiscAut.instMulActionCircle`: the action of `Aut(𝔻)` on `Circle` by boundary
  values, with `TauCeti.tendsto_unitDiscAut_smul_comap_nhds_iff` its characterization by
  continuity.
* `TauCeti.eq_one_of_smul_eq_of_smul_circle_eq` and
  `TauCeti.fixingSubgroup_unitDiscAut_circle_eq_bot_of_two_lt_encard`: an automorphism fixing a
  point of the disc and a point of the circle, or three points of the circle, is the identity.
* `TauCeti.fixingSubgroup_unitDiscAut_inf_fixingSubgroup_eq_bot` and
  `TauCeti.finite_fixingSubgroup_unitDiscAut_inf_fixingSubgroup_iff`: **stability of marked
  discs**, the automorphisms fixing `P ⊆ 𝔻` and `B ⊆ S¹` are trivial when `2 < |B| + 2 |P|`, and
  finite exactly then.
* `TauCeti.infinite_fixingSubgroup_unitDiscAut_singleton` and
  `TauCeti.infinite_fixingSubgroup_unitDiscAut_pair`: one interior mark, or at most two boundary
  marks, leave infinitely many automorphisms.
* `TauCeti.existsUnique_smul_eq_zero_and_smul_circle_eq_one`: a disc with one interior and one
  boundary mark has a unique normalization sending them to `0` and `1`.

## References

* L. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Ch. 1, Section 3 (fixed points of
  linear fractional transformations) and Ch. 4, Section 3 (the automorphisms of the disc).
* C.-C. M. Liu, *Moduli of J-holomorphic curves with Lagrangian boundary conditions and open
  Gromov–Witten invariants for an S¹-equivariant pair*, arXiv:math/0210257 (stable bordered
  Riemann surfaces and their automorphisms).
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace Complex.UnitDisc

/-- A point of the closed unit disc is a limit of points of the open disc: its neighbourhood
filter, pulled back to `𝔻`, is nontrivial. -/
theorem comap_coe_nhds_neBot {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (comap ((↑) : Complex.UnitDisc → ℂ) (𝓝 w)).NeBot :=
  comap_neBot fun t ht ↦ by
    obtain ⟨z, hzt, hz⟩ := mem_closure_iff_nhds.1
      (by rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]) t ht
    exact ⟨.mk z (mem_ball_zero_iff.1 hz), by rwa [coe_mk]⟩

end Complex.UnitDisc

namespace TauCeti

/-! ### Boundary values of the standard automorphisms -/

/-- On the unit circle, the standard disc-automorphism formula `ζ ↦ u (ζ - a) / (1 - conj a ζ)`
takes values on the unit circle. -/
theorem norm_unitDiscStandardAutomorphismFormula_of_norm_eq_one (u : Circle)
    (a : Complex.UnitDisc) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖(u : ℂ) * ((ζ - a) / (1 - conj (a : ℂ) * ζ))‖ = 1 := by
  have hne : ζ - a ≠ 0 :=
    (sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one a.norm_lt_one hζ).1
  rw [norm_mul, Circle.norm_coe, one_mul, norm_div, norm_one_sub_conj_mul_comm,
    norm_one_sub_conj_mul hζ, norm_sub_rev (a : ℂ), div_self (norm_ne_zero_iff.2 hne)]

/-- The boundary value at a point `ζ` of the unit circle of the standard disc automorphism
`z ↦ u (z - a) / (1 - conj a z)`: the point `u (ζ - a) / (1 - conj a ζ)` of the unit circle. -/
noncomputable def unitDiscStandardAutomorphismBoundary (u : Circle) (a : Complex.UnitDisc)
    (ζ : Circle) : Circle :=
  ⟨(u : ℂ) * ((ζ - a) / (1 - conj (a : ℂ) * ζ)),
    mem_sphere_zero_iff_norm.2 (norm_unitDiscStandardAutomorphismFormula_of_norm_eq_one u a
      ζ.norm_coe)⟩

@[simp, norm_cast]
theorem coe_unitDiscStandardAutomorphismBoundary (u : Circle) (a : Complex.UnitDisc)
    (ζ : Circle) :
    (unitDiscStandardAutomorphismBoundary u a ζ : ℂ) =
      (u : ℂ) * ((ζ - a) / (1 - conj (a : ℂ) * ζ)) :=
  (rfl)

/-- **Continuity at the boundary.** As `z ∈ 𝔻` tends to a point `ζ` of the unit circle, the
standard automorphism `z ↦ u (z - a) / (1 - conj a z)` tends to its boundary value at `ζ`. -/
theorem tendsto_unitDiscStandardAutomorphismEquiv_comap_nhds (u : Circle) (a : Complex.UnitDisc)
    (ζ : Circle) :
    Tendsto (fun z ↦ (unitDiscStandardAutomorphismEquiv u a z : ℂ)) (comap (↑) (𝓝 (ζ : ℂ)))
      (𝓝 (unitDiscStandardAutomorphismBoundary u a ζ : ℂ)) := by
  have hd : 1 - conj (a : ℂ) * ζ ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ζ.norm_coe.le a.norm_lt_one
  have hM : ContinuousAt (fun w : ℂ ↦ (u : ℂ) * ((w - a) / (1 - conj (a : ℂ) * w))) ζ :=
    continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hd)
  rw [coe_unitDiscStandardAutomorphismBoundary]
  exact (hM.tendsto.comp tendsto_comap).congr fun z ↦
    (coe_unitDiscStandardAutomorphismEquiv_apply u a z).symm

/-! ### The action of `Aut(𝔻)` on the unit circle -/

/-- `Aut(𝔻)` acts on the unit circle by boundary values: `e • ζ` is the boundary value at `ζ` of
the standard form `z ↦ u (z - a) / (1 - conj a z)` of `e`. -/
noncomputable instance unitDiscAut.instSMulCircle : SMul unitDiscAut Circle where
  smul e ζ := unitDiscStandardAutomorphismBoundary (unitDiscAutEquivProd e).1
    (unitDiscAutEquivProd e).2 ζ

/-- The boundary action, read through the standard parametrisation `TauCeti.unitDiscAutEquivProd`
of `Aut(𝔻)` by a rotation and a centre. -/
theorem unitDiscAut_smul_circle_def (e : unitDiscAut) (ζ : Circle) :
    e • ζ = unitDiscStandardAutomorphismBoundary (unitDiscAutEquivProd e).1
      (unitDiscAutEquivProd e).2 ζ :=
  (rfl)

/-- The boundary value of an automorphism with standard form `z ↦ u (z - a) / (1 - conj a z)`. -/
theorem unitDiscAut_smul_circle_eq_unitDiscStandardAutomorphismBoundary {e : unitDiscAut}
    {u : Circle} {a : Complex.UnitDisc}
    (he : (e : Equiv.Perm Complex.UnitDisc) = unitDiscStandardAutomorphismEquiv u a)
    (ζ : Circle) : e • ζ = unitDiscStandardAutomorphismBoundary u a ζ := by
  rw [unitDiscAut_smul_circle_def, (unitDiscAutEquivProd_eq_iff (p := (u, a))).2 he]

/-- The boundary value of the automorphism `z ↦ u (z - a) / (1 - conj a z)` with parameters
`p = (u, a)`. -/
@[simp]
theorem unitDiscAutEquivProd_symm_smul_circle (p : Circle × Complex.UnitDisc) (ζ : Circle) :
    unitDiscAutEquivProd.symm p • ζ = unitDiscStandardAutomorphismBoundary p.1 p.2 ζ :=
  unitDiscAut_smul_circle_eq_unitDiscStandardAutomorphismBoundary
    (coe_unitDiscAutEquivProd_symm_apply p) ζ

/-- As `z ∈ 𝔻` tends to a point `ζ` of the unit circle, `e • z` tends to `e • ζ`. -/
theorem tendsto_unitDiscAut_smul_comap_nhds (e : unitDiscAut) (ζ : Circle) :
    Tendsto (fun z : Complex.UnitDisc ↦ ((e • z : Complex.UnitDisc) : ℂ))
      (comap (↑) (𝓝 (ζ : ℂ))) (𝓝 ((e • ζ : Circle) : ℂ)) := by
  obtain ⟨u, a, he⟩ := mem_unitDiscAut_iff.1 e.property
  simpa only [unitDiscAut_smul_circle_eq_unitDiscStandardAutomorphismBoundary he,
    Subgroup.smul_def, Equiv.Perm.smul_def, he] using
    tendsto_unitDiscStandardAutomorphismEquiv_comap_nhds u a ζ

/-- **The boundary action is characterized by continuity.** The limit of `e • z` as `z ∈ 𝔻` tends
to a point `ζ` of the unit circle is `e • ζ`, and only `e • ζ`. -/
theorem tendsto_unitDiscAut_smul_comap_nhds_iff {e : unitDiscAut} {ζ : Circle} {w : ℂ} :
    Tendsto (fun z : Complex.UnitDisc ↦ ((e • z : Complex.UnitDisc) : ℂ))
      (comap (↑) (𝓝 (ζ : ℂ))) (𝓝 w) ↔ ((e • ζ : Circle) : ℂ) = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tendsto_unitDiscAut_smul_comap_nhds e ζ⟩
  have := Complex.UnitDisc.comap_coe_nhds_neBot ζ.norm_coe.le
  exact tendsto_nhds_unique (tendsto_unitDiscAut_smul_comap_nhds e ζ) h

/-- **`Aut(𝔻)` acts on the unit circle** by the boundary values of its elements. Both action
laws hold because boundary values are limits (`TauCeti.tendsto_unitDiscAut_smul_comap_nhds_iff`)
and the action of `Aut(𝔻)` on the disc satisfies them. -/
noncomputable instance unitDiscAut.instMulActionCircle : MulAction unitDiscAut Circle where
  one_smul ζ := Circle.ext <| tendsto_unitDiscAut_smul_comap_nhds_iff.1 <| by
    simpa only [one_smul] using tendsto_comap
  mul_smul e f ζ := Circle.ext <| tendsto_unitDiscAut_smul_comap_nhds_iff.1 <| by
    simpa only [mul_smul, Function.comp_def] using
      (tendsto_unitDiscAut_smul_comap_nhds e (f • ζ)).comp
        (tendsto_comap_iff.2 (tendsto_unitDiscAut_smul_comap_nhds f ζ))

/-! ### Rigidity: automorphisms fixing enough marks -/

/-- An automorphism whose standard form has trivial rotation and centre is the identity. -/
private theorem eq_one_of_coe_eq_unitDiscStandardAutomorphismEquiv {e : unitDiscAut}
    {u : Circle} {a : Complex.UnitDisc}
    (he : (e : Equiv.Perm Complex.UnitDisc) = unitDiscStandardAutomorphismEquiv u a)
    (ha : (a : ℂ) = 0) (hu : (u : ℂ) = 1) : e = 1 :=
  OneMemClass.coe_eq_one.1 <| he.trans <| unitDiscStandardAutomorphismEquiv_eq_one_iff.2
    ⟨Circle.coe_eq_one.1 hu, Complex.UnitDisc.coe_eq_zero.1 ha⟩

/-- **An automorphism of the disc fixing a point of the disc and a point of the unit circle is the
identity.** -/
theorem eq_one_of_smul_eq_of_smul_circle_eq {e : unitDiscAut} {p : Complex.UnitDisc}
    {ζ : Circle} (hp : e • p = p) (hζ : e • ζ = ζ) : e = 1 := by
  obtain ⟨u, a, he⟩ := mem_unitDiscAut_iff.1 e.property
  have hp' := congrArg ((↑) : Complex.UnitDisc → ℂ) hp
  rw [Subgroup.smul_def, Equiv.Perm.smul_def, he, coe_unitDiscStandardAutomorphismEquiv_apply]
    at hp'
  have hζ' := congrArg ((↑) : Circle → ℂ) hζ
  rw [unitDiscAut_smul_circle_eq_unitDiscStandardAutomorphismBoundary he,
    coe_unitDiscStandardAutomorphismBoundary] at hζ'
  obtain ⟨ha, hu⟩ :=
    eq_zero_and_eq_one_of_unitDiscStandardAutomorphismFormula_eq_self_of_norm_mul_ne_one
      u.norm_coe (fun h ↦ p.norm_ne_one (by rw [h]; exact ζ.norm_coe))
      (by rw [Circle.norm_coe, mul_one]; exact p.norm_ne_one) hp' hζ'
  exact eq_one_of_coe_eq_unitDiscStandardAutomorphismEquiv he ha hu

/-- **An automorphism of the disc fixing three points of the unit circle is the identity**: the
automorphisms fixing every point of a set of at least three points of the circle form the trivial
group. -/
theorem fixingSubgroup_unitDiscAut_circle_eq_bot_of_two_lt_encard {B : Set Circle}
    (hB : 2 < B.encard) : fixingSubgroup unitDiscAut B = ⊥ := by
  obtain ⟨t, htB, ht⟩ := exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt hB)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 ht
  refine (Subgroup.eq_bot_iff_forall _).2 fun e he ↦ ?_
  obtain ⟨u, a, he'⟩ := mem_unitDiscAut_iff.1 e.property
  have hfix {w : Circle} (hw : w ∈ ({x, y, z} : Set Circle)) :
      (u : ℂ) * ((w - a) / (1 - conj (a : ℂ) * w)) = w := by
    have h := congrArg ((↑) : Circle → ℂ) ((mem_fixingSubgroup_iff _).1 he w (htB hw))
    rwa [unitDiscAut_smul_circle_eq_unitDiscStandardAutomorphismBoundary he',
      coe_unitDiscStandardAutomorphismBoundary] at h
  obtain ⟨ha, hu⟩ := eq_zero_and_eq_one_of_unitDiscStandardAutomorphismFormula_eq_self
    (Circle.coe_injective.ne hxy) (Circle.coe_injective.ne hxz) (Circle.coe_injective.ne hyz)
    (hfix (by simp)) (hfix (by simp)) (hfix (by simp))
  exact eq_one_of_coe_eq_unitDiscStandardAutomorphismEquiv he' ha hu

/-- **Stability of marked discs.** The automorphisms of the disc fixing every point of
`P ⊆ 𝔻` and of `B ⊆ S¹` form the trivial group as soon as `2 < |B| + 2 |P|`: when there are two
interior marks, one interior and one boundary mark, or three boundary marks. -/
theorem fixingSubgroup_unitDiscAut_inf_fixingSubgroup_eq_bot {P : Set Complex.UnitDisc}
    {B : Set Circle} (h : 2 < B.encard + 2 * P.encard) :
    fixingSubgroup unitDiscAut P ⊓ fixingSubgroup unitDiscAut B = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun e he ↦ ?_
  obtain ⟨hP, hB⟩ := Subgroup.mem_inf.1 he
  rw [mem_fixingSubgroup_iff] at hP hB
  by_cases hP₂ : 1 < P.encard
  · -- Two interior marks.
    obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_encard_iff.1 hP₂
    exact OneMemClass.coe_eq_one.1 <| eq_one_of_mem_unitDiscAut_of_isFixedPt e.property hpq
      (hP p hp) (hP q hq)
  obtain rfl | ⟨p, hp⟩ := P.eq_empty_or_nonempty
  · -- No interior mark: at least three boundary marks.
    rw [encard_empty, mul_zero, add_zero] at h
    exact (Subgroup.eq_bot_iff_forall _).1
      (fixingSubgroup_unitDiscAut_circle_eq_bot_of_two_lt_encard h) e
      ((mem_fixingSubgroup_iff _).2 hB)
  · -- One interior mark and at least one boundary mark.
    rw [le_antisymm (not_lt.1 hP₂) (one_le_encard_iff_nonempty.2 ⟨p, hp⟩), mul_one] at h
    obtain ⟨ζ, hζ⟩ : B.Nonempty := by
      rw [← encard_pos]
      exact pos_of_ne_zero fun h0 ↦ by simp [h0] at h
    exact eq_one_of_smul_eq_of_smul_circle_eq (hP p hp) (hB ζ hζ)

/-! ### The unstable marked discs -/

/-- The rotations of the disc fix its centre. -/
private theorem unitDiscAutEquivProd_symm_smul_zero (v : Circle) :
    unitDiscAutEquivProd.symm (v, 0) • (0 : Complex.UnitDisc) = 0 := by
  rw [Subgroup.smul_def, Equiv.Perm.smul_def, coe_unitDiscAutEquivProd_symm_apply,
    unitDiscStandardAutomorphismEquiv_zero]
  exact Complex.UnitDisc.circle_smul_zero v

/-- **A disc with one interior mark has infinitely many automorphisms**: the rotations about the
mark. -/
theorem infinite_fixingSubgroup_unitDiscAut_singleton (p : Complex.UnitDisc) :
    Infinite (fixingSubgroup unitDiscAut ({p} : Set Complex.UnitDisc)) := by
  have : Infinite Circle := Set.infinite_univ_iff.1 <|
    ((Ico_infinite Real.two_pi_pos).image (Circle.exp_injOn_Ico (by simp))).mono (subset_univ _)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq unitDiscAut (0 : Complex.UnitDisc) p
  -- The rotation by `v`, conjugated by an automorphism `g` sending `0` to `p`.
  let r (v : Circle) : unitDiscAut := unitDiscAutEquivProd.symm (v, 0)
  refine Infinite.of_injective (fun v ↦ ⟨g * r v * g⁻¹, ?_⟩) fun v w hvw ↦ ?_
  · rw [mem_fixingSubgroup_iff]
    rintro _ rfl
    rw [← hg, mul_smul, mul_smul, inv_smul_smul, unitDiscAutEquivProd_symm_smul_zero]
  · have h := mul_right_cancel (mul_left_cancel (congrArg Subtype.val hvw))
    exact congrArg Prod.fst (unitDiscAutEquivProd.symm.injective h)

/-- For distinct points `x ≠ y` of the unit circle, `Re (x conj y) < 1`. -/
private theorem re_mul_conj_lt_one {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    (x * conj y).re < 1 := by
  have hn : ‖x * conj y‖ = 1 := by rw [norm_mul, norm_conj, hx, hy, one_mul]
  refine lt_of_le_of_ne (hn ▸ re_le_norm _) fun h ↦ hxy ?_
  have h1 : x * conj y = 1 := by
    rw [eq_coe_norm_of_nonneg (re_eq_norm.1 (h.trans hn.symm)), hn, ofReal_one]
  have hyy : conj y * y = 1 := by rw [conj_mul', hy, ofReal_one, one_pow]
  linear_combination y * h1 - x * hyy

/-- For distinct points `x ≠ y` of the unit circle and `t > 0`, `|t - 1| < ‖t x - y‖`. -/
private theorem abs_sub_one_lt_norm_mul_sub {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) : |t - 1| < ‖(t : ℂ) * x - y‖ := by
  refine abs_lt_of_sq_lt_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_mul, normSq_ofReal, normSq_eq_norm_sq x,
    normSq_eq_norm_sq y, hx, hy, mul_assoc (t : ℂ), re_ofReal_mul]
  nlinarith [re_mul_conj_lt_one hx hy hxy]

/-- For points `x`, `y` of the unit circle and real `t`, `‖x - t y‖ = ‖t x - y‖`. -/
private theorem norm_sub_mul_eq_norm_mul_sub {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) :
    ‖x - (t : ℂ) * y‖ = ‖(t : ℂ) * x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub, normSq_sub, normSq_mul, normSq_mul,
    normSq_ofReal, normSq_eq_norm_sq x, normSq_eq_norm_sq y, hx, hy, map_mul, conj_ofReal,
    mul_left_comm, re_ofReal_mul, mul_assoc (t : ℂ), re_ofReal_mul]
  ring

/-- The rotation parameter `u = (x - t y) / (t x - y)` of the hyperbolic automorphism fixing two
distinct points `x`, `y` of the unit circle, for `t > 0`, lies on the unit circle. -/
private theorem norm_sub_mul_div_mul_sub {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
    {t : ℝ} (ht : 0 < t) : ‖(x - t * y) / (t * x - y)‖ = 1 := by
  have hd := norm_pos_iff.2 <| norm_pos_iff.1 <|
    (abs_nonneg _).trans_lt (abs_sub_one_lt_norm_mul_sub hx hy hxy ht)
  rw [norm_div, norm_sub_mul_eq_norm_mul_sub hx hy, div_self hd.ne']

/-- The centre parameter `a = (t - 1) / conj (t x - y)` of the hyperbolic automorphism fixing two
distinct points `x`, `y` of the unit circle, for `t > 0`, lies in the unit disc. -/
private theorem norm_sub_one_div_conj_mul_sub_lt_one {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) : ‖((t : ℂ) - 1) / conj ((t : ℂ) * x - y)‖ < 1 := by
  have hd := abs_sub_one_lt_norm_mul_sub hx hy hxy ht
  rw [norm_div, norm_conj, div_lt_one ((abs_nonneg _).trans_lt hd), ← ofReal_one, ← ofReal_sub,
    norm_real, Real.norm_eq_abs]
  exact hd

/-- The hyperbolic automorphism `w ↦ u (w - a) / (1 - conj a w)` with `u = (x - t y) / (t x - y)`
and `a = (t - 1) / conj (t x - y)` fixes the two distinct points `x`, `y` of the unit circle. -/
private theorem hyperbolicFormula_eq_self {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
    {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w = x ∨ w = y) :
    (x - t * y) / (t * x - y) * ((w - ((t : ℂ) - 1) / conj ((t : ℂ) * x - y)) /
      (1 - conj (((t : ℂ) - 1) / conj ((t : ℂ) * x - y)) * w)) = w := by
  have hd₁0 : (t : ℂ) * x - y ≠ 0 := norm_pos_iff.1 <|
    (abs_nonneg _).trans_lt (abs_sub_one_lt_norm_mul_sub hx hy hxy ht)
  have hd₂0 : (t : ℂ) * y - x ≠ 0 := norm_pos_iff.1 <|
    (abs_nonneg _).trans_lt (abs_sub_one_lt_norm_mul_sub hy hx hxy.symm ht)
  have hd₁0' : x * t - y ≠ 0 := by rwa [mul_comm]
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (hy ▸ one_ne_zero)
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  -- On the unit circle `conj w = w⁻¹`, and the identities are rational.
  have hcx : conj x = x⁻¹ := by
    rw [inv_def, normSq_eq_norm_sq, hx, one_pow, inv_one, ofReal_one, mul_one]
  have hcy : conj y = y⁻¹ := by
    rw [inv_def, normSq_eq_norm_sq, hy, one_pow, inv_one, ofReal_one, mul_one]
  have hca : conj (((t : ℂ) - 1) / conj ((t : ℂ) * x - y)) = ((t : ℂ) - 1) / ((t : ℂ) * x - y) :=
    by rw [map_div₀, Complex.conj_conj, map_sub, conj_ofReal, map_one]
  have hcd : conj ((t : ℂ) * x - y) = (t : ℂ) * x⁻¹ - y⁻¹ := by
    rw [map_sub, map_mul, conj_ofReal, hcx, hcy]
  rcases hw with hw | hw <;> rw [hw, hca, hcd]
  · rw [show 1 - ((t : ℂ) - 1) / ((t : ℂ) * x - y) * x = (x - y) / ((t : ℂ) * x - y)
      by field_simp; ring]
    field_simp
    ring
  · rw [show 1 - ((t : ℂ) - 1) / ((t : ℂ) * x - y) * y =
      (t : ℂ) * (x - y) / ((t : ℂ) * x - y) by field_simp; ring]
    field_simp
    ring

/-- The hyperbolic automorphisms fixing two distinct points of the unit circle are infinitely
many. -/
private theorem infinite_fixingSubgroup_unitDiscAut_pair_of_ne {ζ₁ ζ₂ : Circle} (h : ζ₁ ≠ ζ₂) :
    Infinite (fixingSubgroup unitDiscAut ({ζ₁, ζ₂} : Set Circle)) := by
  have hne : (ζ₁ : ℂ) ≠ ζ₂ := Circle.coe_injective.ne h
  -- The hyperbolic automorphism with parameters `u t` and `a t`.
  let u (t : Ioi (0 : ℝ)) : Circle := ⟨_, mem_sphere_zero_iff_norm.2
    (norm_sub_mul_div_mul_sub ζ₁.norm_coe ζ₂.norm_coe hne t.property)⟩
  let a (t : Ioi (0 : ℝ)) : Complex.UnitDisc :=
    .mk _ (norm_sub_one_div_conj_mul_sub_lt_one ζ₁.norm_coe ζ₂.norm_coe hne t.property)
  have : Infinite (Ioi (0 : ℝ)) := (Ioi_infinite 0).to_subtype
  refine Infinite.of_injective
    (fun t ↦ ⟨unitDiscAutEquivProd.symm (u t, a t), ?_⟩) fun s t hst ↦ ?_
  · rw [mem_fixingSubgroup_iff]
    intro w hw
    rw [unitDiscAutEquivProd_symm_smul_circle]
    refine Circle.ext (hyperbolicFormula_eq_self ζ₁.norm_coe ζ₂.norm_coe hne t.property ?_)
    rcases hw with rfl | rfl <;> simp
  · -- The centres `(t - 1) / conj (t ζ₁ - ζ₂)` determine `t`.
    have ha := congrArg (fun p : Circle × Complex.UnitDisc ↦ ((p.snd : ℂ)))
      (unitDiscAutEquivProd.symm.injective (congrArg Subtype.val hst))
    simp only [a, Complex.UnitDisc.coe_mk] at ha
    have hd (r : Ioi (0 : ℝ)) : ((r : ℝ) : ℂ) * ζ₁ - ζ₂ ≠ 0 := norm_pos_iff.1 <|
      (abs_nonneg _).trans_lt (abs_sub_one_lt_norm_mul_sub ζ₁.norm_coe ζ₂.norm_coe hne r.property)
    have hc := congrArg conj ha
    simp only [map_div₀, Complex.conj_conj, map_sub, conj_ofReal, map_one] at hc
    rw [div_eq_div_iff (hd s) (hd t)] at hc
    have hst : (((s : ℝ) : ℂ) - (t : ℝ)) * (ζ₁ - ζ₂) = 0 := by linear_combination hc
    exact Subtype.ext <| ofReal_injective <|
      sub_eq_zero.1 ((mul_eq_zero.1 hst).resolve_right (sub_ne_zero.2 hne))

/-- **A disc with at most two boundary marks has infinitely many automorphisms**: the hyperbolic
automorphisms fixing two points of the unit circle. -/
theorem infinite_fixingSubgroup_unitDiscAut_pair (ζ₁ ζ₂ : Circle) :
    Infinite (fixingSubgroup unitDiscAut ({ζ₁, ζ₂} : Set Circle)) := by
  obtain h | rfl := ne_or_eq ζ₁ ζ₂
  · exact infinite_fixingSubgroup_unitDiscAut_pair_of_ne h
  · -- A single mark `ζ₁` is fixed by the automorphisms fixing `ζ₁` and `-ζ₁`.
    have hle : fixingSubgroup unitDiscAut ({ζ₁, -ζ₁} : Set Circle) ≤
        fixingSubgroup unitDiscAut ({ζ₁, ζ₁} : Set Circle) :=
      fixingSubgroup_antitone _ _ (by simp)
    have := infinite_fixingSubgroup_unitDiscAut_pair_of_ne (Circle.neg_ne_self ζ₁).symm
    exact Infinite.of_injective _ (Subgroup.inclusion_injective hle)

/-- **Stability of marked discs.** The automorphisms of the disc fixing every point of `P ⊆ 𝔻`
and of `B ⊆ S¹` form a finite group exactly when `2 < |B| + 2 |P|`. Otherwise there is no
interior mark and at most two boundary marks, or one interior mark and no boundary mark, and
there are infinitely many automorphisms. -/
theorem finite_fixingSubgroup_unitDiscAut_inf_fixingSubgroup_iff {P : Set Complex.UnitDisc}
    {B : Set Circle} :
    Finite ↥(fixingSubgroup unitDiscAut P ⊓ fixingSubgroup unitDiscAut B) ↔
      2 < B.encard + 2 * P.encard := by
  refine ⟨fun hfin ↦ lt_of_not_ge fun hle ↦ ?_, fun h ↦ ?_⟩
  · -- An infinite subgroup fixing the marks contradicts finiteness.
    have key (H : Subgroup unitDiscAut) [Infinite H]
        (hH : H ≤ fixingSubgroup unitDiscAut P ⊓ fixingSubgroup unitDiscAut B) : False :=
      have := Finite.of_injective _ (Subgroup.inclusion_injective hH)
      not_finite H
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
      (ne_top_of_le_ne_top (by decide) (le_self_add.trans hle) : B.encard ≠ ⊤)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
      (ne_top_of_le_ne_top (by decide) (le_add_self.trans hle |>.trans' (by
        rw [two_mul]; exact le_add_self)) : P.encard ≠ ⊤)
    rw [← hm, ← hn] at hle
    have hmn : m + 2 * n ≤ 2 := by exact_mod_cast hle
    obtain rfl | ⟨rfl, rfl⟩ : n = 0 ∨ n = 1 ∧ m = 0 := by omega
    · -- No interior mark and at most two boundary marks, contained in a pair.
      obtain rfl : P = ∅ := encard_eq_zero.1 (hn.symm.trans Nat.cast_zero)
      obtain ⟨r, hBr, -, hr⟩ := exists_superset_subset_encard_eq (subset_univ B)
        (k := 2) (by rw [← hm]; exact_mod_cast (by omega : m ≤ 2))
        ((encard_pair (Circle.neg_ne_self 1).symm).symm.le.trans (encard_le_encard
          (subset_univ _)))
      obtain ⟨x, y, -, rfl⟩ := encard_eq_two.1 hr
      have := infinite_fixingSubgroup_unitDiscAut_pair x y
      exact key _ (le_inf (by simp) (fixingSubgroup_antitone _ _ hBr))
    · -- One interior mark and no boundary mark.
      obtain ⟨p, rfl⟩ := encard_eq_one.1 (hn.symm.trans Nat.cast_one)
      obtain rfl : B = ∅ := encard_eq_zero.1 (hm.symm.trans Nat.cast_zero)
      have := infinite_fixingSubgroup_unitDiscAut_singleton p
      exact key _ (le_inf le_rfl (by simp))
  · rw [fixingSubgroup_unitDiscAut_inf_fixingSubgroup_eq_bot h]
    infer_instance

/-- **Normalizing an interior and a boundary mark.** For a point `p` of the disc and a point `ζ`
of the unit circle, exactly one automorphism of the disc sends `p` to `0` and `ζ` to `1`. -/
theorem existsUnique_smul_eq_zero_and_smul_circle_eq_one (p : Complex.UnitDisc) (ζ : Circle) :
    ∃! e : unitDiscAut, e • p = 0 ∧ e • ζ = 1 := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq unitDiscAut p 0
  -- Move `p` to `0` by `g`, then rotate `g • ζ` to `1`.
  let r : unitDiscAut := unitDiscAutEquivProd.symm ((g • ζ)⁻¹, 0)
  have hrζ : r • (g • ζ) = 1 := Circle.ext <| by simp [r]
  refine ⟨r * g, ⟨by rw [mul_smul, hg, unitDiscAutEquivProd_symm_smul_zero],
    by rw [mul_smul, hrζ]⟩, ?_⟩
  rintro e ⟨hp, hζ⟩
  -- `(r * g)⁻¹ * e` fixes `p` and `ζ`, so it is the identity.
  refine (inv_mul_eq_one.1 (eq_one_of_smul_eq_of_smul_circle_eq (p := p) (ζ := ζ) ?_ ?_)).symm
  · rw [mul_smul, hp, inv_smul_eq_iff, mul_smul, hg, unitDiscAutEquivProd_symm_smul_zero]
  · rw [mul_smul, hζ, inv_smul_eq_iff, mul_smul, hrζ]

end TauCeti

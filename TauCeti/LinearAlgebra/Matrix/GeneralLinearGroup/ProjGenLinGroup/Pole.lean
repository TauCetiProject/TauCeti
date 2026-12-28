/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine

/-!
# Poles of finite subgroups of `PGL₂` of order prime to the characteristic

Let `K` be a field and `H` a subgroup of `PGL₂(K)` whose order is nonzero in `K`, that is, finite
and prime to the characteristic of `K`. `PGL₂(K)` acts on the projective line `ℙ¹(K)`, modelled by
`OnePoint K`. This file proves the two facts about this action on which Dickson's classification
of such subgroups rests.

* **Point stabilizers are cyclic** (`Matrix.ProjGenLinGroup.isCyclic_stabilizer`), over any field.
  Moving the point to `∞`, its stabilizer consists of classes of upper triangular matrices
  `!![a, b; 0, d]`, and `a / d` is a homomorphism to `Kˣ`. Its kernel consists of the classes of
  `!![1, b; 0, 1]`, whose `n`-th power is `!![1, n b; 0, 1]`; for `n` the order of an element of
  `H`, which is nonzero in `K`, this forces `b = 0`. So the stabilizer embeds in `Kˣ`, and a finite
  subgroup of the units of a field is cyclic.
* **A nonidentity element of order prime to the characteristic fixes exactly two points**
  (`Matrix.ProjGenLinGroup.natCard_fixedBy_eq_two`), over an algebraically closed field. It fixes
  some point, since its matrix has an eigenvector. Moving that point to `∞`, if the two diagonal
  entries differ there is a second fixed point; if they agree, the class is a unipotent one of
  order prime to the characteristic, hence trivial, by the computation above. A nonscalar matrix
  fixes at most two points (`Matrix.GeneralLinearGroup.ncard_fixedBy_le_two`).

The **poles** of `H` (`Matrix.ProjGenLinGroup.poles`) are the points of `ℙ¹(K)` fixed by some
nonidentity element of `H`; they form an `H`-stable set. By the second fact every nonidentity
element of `H` fixes exactly two poles (`Matrix.ProjGenLinGroup.natCard_fixedBy_poles`), which is
the hypothesis of the counting theorems of `TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints`.
Applied to the action of `H` on its poles they give the class equation of Dickson,
`Σⱼ (1 - 1 / mⱼ) = 2 - 2 / |H|` over the orbits of poles, with stabilizers of orders `mⱼ`
(`TauCeti.finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard`). For nontrivial
`H` there are two or three orbits (`TauCeti.natCard_orbitRel_quotient_eq_two_or_three`). With two
orbits, `H` fixes a pole, so it is cyclic
(`Matrix.ProjGenLinGroup.isCyclic_of_natCard_orbitRel_quotient_poles_eq_two`). With three orbits
the stabilizer orders and `|H|` are `(2, 2, n; 2n)`, `(2, 3, 3; 12)`, `(2, 3, 4; 24)` or
`(2, 3, 5; 60)`
(`TauCeti.exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three`), the orders
of the dihedral, tetrahedral, octahedral and icosahedral groups. In particular a subgroup of odd
order fixes each of its poles (`TauCeti.stabilizer_eq_top_of_odd_natCard`), so it is cyclic.

The hypothesis on the order cannot be dropped: in characteristic `p` the translations
`t ↦ t + b`, `b ∈ 𝔽_p`, form a group of order `p` fixing only `∞`.

## Main definitions

* `Matrix.ProjGenLinGroup.poles H`: the points of the projective line fixed by a nonidentity
  element of a subgroup `H` of `PGL₂(K)`, as an `H`-stable set.

## Main results

* `Matrix.ProjGenLinGroup.isCyclic_stabilizer`: the stabilizer in `H` of a point is cyclic.
* `Matrix.ProjGenLinGroup.natCard_fixedBy_eq_two`: over an algebraically closed field, an element
  of `PGL₂(K)` other than the identity whose order is nonzero in `K` fixes exactly two points.
* `Matrix.ProjGenLinGroup.finite_poles`: a finite subgroup has finitely many poles, over any
  field.
* `Matrix.ProjGenLinGroup.natCard_fixedBy_poles`, `Matrix.ProjGenLinGroup.nonempty_poles_iff`:
  over an algebraically closed field, every nonidentity element of order prime to the
  characteristic fixes exactly two poles, and there is a pole exactly when `H` is nontrivial.
* `Matrix.ProjGenLinGroup.isCyclic_of_natCard_orbitRel_quotient_poles_eq_two`: if the poles form
  two orbits, `H` is cyclic.

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner, 1901,
  §§255–256 (the finite subgroups of the projective linear group of order prime to the
  characteristic).
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §2.5, Proposition 16.
-/

public section

open MulAction OnePoint TauCeti

open scoped MatrixGroups Pointwise

namespace Matrix.ProjGenLinGroup

variable {K : Type*} [Field K]

/-! ### Unipotent classes of order prime to the characteristic -/

/-- The class in `PGL₂(K)` of an upper triangular matrix with equal diagonal entries is trivial
as soon as its `n`-th power is, for some `n` that is nonzero in `K`. Such a matrix is a scalar
times `!![1, b; 0, 1]`, whose `n`-th power `!![1, n b; 0, 1]` is scalar only for `b = 0`. -/
private theorem mk_eq_one_of_mem_gl2Borel_of_pow_eq_one {g : GL (Fin 2) K} (hg : g ∈ GL2Borel K)
    (hdiag : g 0 0 = g 1 1) {n : ℕ} (hn : (n : K) ≠ 0) (hpow : mk g ^ n = 1) : mk g = 1 := by
  have h10 : g 1 0 = 0 := GL2Borel.mem_iff.mp hg
  -- The diagonal entry `a = g 0 0` is a unit, since `det g = a ^ 2`.
  have ha : g 0 0 ≠ 0 := fun ha ↦ by
    have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two, ← hdiag, ha, h10] at hdet
    simp at hdet
  set b := g 0 1 / g 0 0
  -- `g` is `!![1, b; 0, 1]` times the scalar `a`.
  have hmk : mk g = mk (GeneralLinearGroup.upperRightHom b) := by
    refine (mk_eq_mk_iff.mpr ⟨Units.mk0 _ ha, GeneralLinearGroup.ext fun i j ↦ ?_⟩).symm
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.upperRightHom, Matrix.mul_apply, Fin.sum_univ_two, b, ← hdiag,
        h10, ha]
  rw [hmk, ← map_pow, ← AddChar.map_nsmul_eq_pow, mk_eq_one,
    GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hpow
  obtain ⟨c, hc⟩ := hpow
  -- The upper right entry of the scalar matrix `!![1, n b; 0, 1]` vanishes.
  have h01 := congrFun (congrFun hc 0) 1
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ zero_ne_one,
    GeneralLinearGroup.upperRightHom, AddChar.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, nsmul_eq_mul] at h01
  have hb : b = 0 := (mul_eq_zero.mp h01.symm).resolve_left hn
  rw [hmk, hb, AddChar.map_zero_eq_one, mk_one]

/-! ### The stabilizer of `∞` -/

/-- The ratio `a / d` of the diagonal entries of `!![a, b; 0, d]`. -/
private def gl2BorelRatio : GL2Borel K →* Kˣ :=
  (MonoidHom.mk' (fun p : Kˣ × Kˣ ↦ p.1 / p.2) fun _ _ ↦ (div_mul_div_comm _ _ _ _).symm).comp
    GL2Borel.diag

private theorem gl2BorelRatio_eq_one_iff (g : GL2Borel K) :
    gl2BorelRatio g = 1 ↔ (g : GL (Fin 2) K) 0 0 = (g : GL (Fin 2) K) 1 1 := by
  rw [gl2BorelRatio, MonoidHom.comp_apply, MonoidHom.mk'_apply, div_eq_one, Units.ext_iff,
    GL2Borel.diag_fst_val, GL2Borel.diag_snd_val]

variable [DecidableEq K]

/-- An element of `PGL₂(K)` fixing `∞` is the class of an upper triangular matrix. -/
private theorem exists_mem_gl2Borel_of_smul_infty {x : PGL(2, K)} (hx : x • (∞ : OnePoint K) = ∞) :
    ∃ g ∈ GL2Borel K, mk g = x := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [pglMk_smul] at hx
  refine ⟨g, ?_, rfl⟩
  rw [← GL2Borel.stabilizer_infty]
  exact mem_stabilizer_iff.mpr hx

/-- The projection of the Borel subgroup onto the stabilizer of `∞` in `PGL₂(K)`. -/
private def gl2BorelToStabilizerInfty :
    GL2Borel K →* stabilizer PGL(2, K) (∞ : OnePoint K) :=
  (mk.comp (GL2Borel K).subtype).codRestrict _ fun g ↦ by
    have hg : (g : GL (Fin 2) K) ∈ stabilizer (GL (Fin 2) K) (∞ : OnePoint K) := by
      rw [GL2Borel.stabilizer_infty]
      exact g.property
    rw [mem_stabilizer_iff, MonoidHom.comp_apply, Subgroup.coe_subtype, pglMk_smul]
    exact mem_stabilizer_iff.mp hg

private theorem coe_gl2BorelToStabilizerInfty (g : GL2Borel K) :
    (gl2BorelToStabilizerInfty g : PGL(2, K)) = mk (g : GL (Fin 2) K) :=
  rfl

private theorem gl2BorelToStabilizerInfty_surjective :
    Function.Surjective (gl2BorelToStabilizerInfty (K := K)) := fun ⟨x, hx⟩ ↦ by
  obtain ⟨g, hg, rfl⟩ := exists_mem_gl2Borel_of_smul_infty (mem_stabilizer_iff.mp hx)
  exact ⟨⟨g, hg⟩, rfl⟩

/-- The ratio of the diagonal entries, read on the stabilizer of `∞` in `PGL₂(K)`: it is trivial
on the scalar matrices. -/
private noncomputable def stabilizerInftyRatio :
    stabilizer PGL(2, K) (∞ : OnePoint K) →* Kˣ :=
  gl2BorelToStabilizerInfty.liftOfSurjective gl2BorelToStabilizerInfty_surjective
    ⟨gl2BorelRatio, fun g hg ↦ by
      rw [MonoidHom.mem_ker, gl2BorelRatio_eq_one_iff]
      have hc : mk (g : GL (Fin 2) K) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
      rw [mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hc
      obtain ⟨c, hc⟩ := hc
      rw [← hc]
      simp⟩

/-- An element of the stabilizer of `∞` with trivial diagonal ratio and with `y ^ n = 1` for some
`n` nonzero in `K` is trivial. -/
private theorem eq_one_of_stabilizerInftyRatio_eq_one
    {y : stabilizer PGL(2, K) (∞ : OnePoint K)} (hy : stabilizerInftyRatio y = 1) {n : ℕ}
    (hn : (n : K) ≠ 0) (hpow : y ^ n = 1) : y = 1 := by
  obtain ⟨g, rfl⟩ := gl2BorelToStabilizerInfty_surjective y
  rw [stabilizerInftyRatio, MonoidHom.liftOfRightInverse_comp_apply,
    gl2BorelRatio_eq_one_iff] at hy
  refine Subtype.ext (mk_eq_one_of_mem_gl2Borel_of_pow_eq_one g.property hy hn ?_)
  simpa [coe_gl2BorelToStabilizerInfty] using congrArg Subtype.val hpow

/-! ### Point stabilizers are cyclic -/

/-- Some element of `PGL₂(K)` carries `∞` to a given point: `PSL(2, K)` is transitive on the
projective line. -/
private theorem exists_smul_infty_eq (x : OnePoint K) : ∃ τ : PGL(2, K), τ • (∞ : OnePoint K) = x :=
  let ⟨σ, hσ⟩ := exists_smul_eq PSL(2, K) (∞ : OnePoint K) x
  ⟨ProjectiveSpecialLinearGroup.toPGL σ, by rw [ProjectiveSpecialLinearGroup.toPGL_smul, hσ]⟩

/-- **The stabilizer of a point in a subgroup of `PGL₂(K)` of order prime to the characteristic is
cyclic.** If the order of `H` is nonzero in `K` (so `H` is finite), then for every point `x` of
the projective line the elements of `H` fixing `x` form a cyclic group. -/
theorem isCyclic_stabilizer (H : Subgroup PGL(2, K)) (hH : (Nat.card H : K) ≠ 0)
    (x : OnePoint K) : IsCyclic (stabilizer H x) := by
  have : Finite H := Nat.finite_of_card_ne_zero fun h ↦ hH (by rw [h, Nat.cast_zero])
  obtain ⟨τ, hτ⟩ := exists_smul_infty_eq x
  -- Conjugating by `τ` moves the stabilizer of `x` into that of `∞`.
  let c : stabilizer H x →* stabilizer PGL(2, K) (∞ : OnePoint K) :=
    ((MulAut.conj τ⁻¹).toMonoidHom.comp (H.subtype.comp (stabilizer H x).subtype)).codRestrict _
      fun h ↦ by
        have hx : (h : PGL(2, K)) • x = x := mem_stabilizer_iff.mp h.property
        rw [mem_stabilizer_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          inv_inv, mul_smul, mul_smul, hτ]
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
        rw [hx, ← hτ, inv_smul_smul]
  -- The order of the stabilizer divides `|H|`, so it is nonzero in `K`.
  have hn : (Nat.card (stabilizer H x) : K) ≠ 0 := by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card (stabilizer H x)
    exact fun h ↦ hH (by rw [hm, Nat.cast_mul, h, zero_mul])
  refine isCyclic_of_injective_ringHom ((Units.coeHom K).comp (stabilizerInftyRatio.comp c))
    ((injective_iff_map_eq_one _).mpr fun h hh ↦ ?_)
  have hratio : stabilizerInftyRatio (c h) = 1 := Units.ext hh
  have hch : c h = 1 :=
    eq_one_of_stabilizerInftyRatio_eq_one hratio hn (by rw [← map_pow, pow_card_eq_one', map_one])
  -- `c` is injective, being a conjugation followed by inclusions.
  have hval : τ⁻¹ * ((h : H) : PGL(2, K)) * τ = 1 := by
    simpa [c, MulAut.conj_apply] using congrArg Subtype.val hch
  rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at hval
  exact Subtype.ext (Subtype.ext hval)

/-! ### Fixed points of elements of order prime to the characteristic -/

/-- Over an algebraically closed field every element of `PGL₂(K)` fixes a point of the projective
line, the line spanned by an eigenvector of a representing matrix. -/
private theorem exists_smul_eq_self [IsAlgClosed K] (g : PGL(2, K)) :
    ∃ x : OnePoint K, g • x = x := by
  obtain ⟨A, rfl⟩ := mk_surjective g
  obtain ⟨σ, hσ⟩ := GeneralLinearGroup.exists_psl_forall_smul_eq_smul A
  obtain ⟨p, hp⟩ := ProjectiveSpecialLinearGroup.exists_smul_eq_self σ
  exact ⟨p, by rw [pglMk_smul, ← hσ, hp]⟩

/-- **An element of `PGL₂(K)` of order prime to the characteristic fixes exactly two points.**
Over an algebraically closed field `K`, an element `g ≠ 1` of `PGL₂(K)` whose order is nonzero in
`K` (so in particular finite) fixes exactly two points of the projective line. -/
theorem natCard_fixedBy_eq_two [IsAlgClosed K] {g : PGL(2, K)} (hg : g ≠ 1)
    (hn : (orderOf g : K) ≠ 0) : Nat.card (fixedBy (OnePoint K) g) = 2 := by
  rw [Nat.card_coe_set_eq]
  refine le_antisymm ?_ ?_
  · -- A matrix that is not scalar fixes at most two points.
    obtain ⟨A, rfl⟩ := mk_surjective g
    have hfix : fixedBy (OnePoint K) (mk A) = fixedBy (OnePoint K) A :=
      Set.ext fun c ↦ by rw [mem_fixedBy, mem_fixedBy, pglMk_smul]
    rw [hfix]
    exact GeneralLinearGroup.ncard_fixedBy_le_two (fun h ↦ hg (mk_eq_one.mpr h))
  · -- `g` fixes some point `p`; move it to `∞` by conjugating.
    obtain ⟨p, hp⟩ := exists_smul_eq_self g
    obtain ⟨A, rfl⟩ := mk_surjective g
    obtain ⟨τ, hτ⟩ := exists_smul_infty_eq p
    set g' := MulAut.conj τ⁻¹ (mk A) with hg'
    have hfix : fixedBy (OnePoint K) (mk A) = τ • fixedBy (OnePoint K) g' := by
      rw [smul_fixedBy, hg', MulAut.conj_apply, inv_inv]
      simp [mul_assoc]
    rw [hfix, Set.ncard_smul_set]
    have hg'inf : g' • (∞ : OnePoint K) = ∞ := by
      rw [hg', MulAut.conj_apply, inv_inv, mul_smul, mul_smul, hτ, hp, inv_smul_eq_iff, hτ]
    obtain ⟨B, hB, hBg'⟩ := exists_mem_gl2Borel_of_smul_infty hg'inf
    have hB10 : B 1 0 = 0 := GL2Borel.mem_iff.mp hB
    by_cases hdiag : B 0 0 = B 1 1
    · -- Equal diagonal entries: the class of `B` is a unipotent class of order prime to the
      -- characteristic, hence trivial, and so is its conjugate `mk A`.
      refine absurd ?_ hg
      have hpow : mk B ^ orderOf (mk A) = 1 := by
        rw [hBg', hg', ← map_pow, pow_orderOf_eq_one, map_one]
      have h1 := mk_eq_one_of_mem_gl2Borel_of_pow_eq_one hB hdiag hn hpow
      rw [hBg', hg'] at h1
      exact (map_eq_one_iff _ (MulAut.conj τ⁻¹).injective).mp h1
    · -- Distinct diagonal entries: `∞` and `B 0 1 / (B 1 1 - B 0 0)` are fixed by `B`.
      have hne : B 1 1 - B 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hdiag)
      have hBc : B ∉ Subgroup.center (GL (Fin 2) K) := fun h ↦ by
        obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h
        exact hdiag (by simp [← hc])
      have hfixB : fixedBy (OnePoint K) g' = fixedBy (OnePoint K) B := by
        rw [← hBg']
        exact Set.ext fun c ↦ by rw [mem_fixedBy, mem_fixedBy, pglMk_smul]
      rw [hfixB]
      have hinf : B • (∞ : OnePoint K) = ∞ := smul_infty_eq_self_iff.mpr hB10
      have hpt : B • ((B 0 1 / (B 1 1 - B 0 0) : K) : OnePoint K) =
          ((B 0 1 / (B 1 1 - B 0 0) : K) : OnePoint K) := by
        rw [← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff,
          GeneralLinearGroup.fixpointPolynomial]
        simp [hB10, mul_div_cancel₀ _ hne]
      calc 2 = ({∞, ((B 0 1 / (B 1 1 - B 0 0) : K) : OnePoint K)} : Set (OnePoint K)).ncard :=
            (Set.ncard_pair (infty_ne_coe _)).symm
        _ ≤ (fixedBy (OnePoint K) B).ncard :=
          Set.ncard_le_ncard (by rintro c (rfl | rfl) <;> assumption)
            (GeneralLinearGroup.finite_fixedBy_of_notMem_center hBc)

/-! ### Poles -/

/-- The **poles** of a subgroup `H` of `PGL₂(K)`: the points of the projective line fixed by some
nonidentity element of `H`, as an `H`-stable set. It is stable since `k` carries the fixed points
of `g` to those of `k g k⁻¹`. -/
def poles (H : Subgroup PGL(2, K)) : SubMulAction H (OnePoint K) where
  carrier := {x | ∃ g : H, g ≠ 1 ∧ g • x = x}
  smul_mem' k x := by
    rintro ⟨g, hg, hgx⟩
    exact ⟨k * g * k⁻¹, by simpa using hg, by rw [mul_smul, mul_smul, inv_smul_smul, hgx]⟩

variable {H : Subgroup PGL(2, K)}

@[simp]
theorem mem_poles {x : OnePoint K} : x ∈ poles H ↔ ∃ g : H, g ≠ 1 ∧ g • x = x :=
  Iff.rfl

/-- **Every pole is fixed by a nonidentity element of `H`**, by definition. -/
theorem poles.exists_ne_one_smul_eq (x : poles H) : ∃ g : H, g ≠ 1 ∧ g • x = x := by
  obtain ⟨g, hg, hgx⟩ := x.property
  exact ⟨g, hg, Subtype.ext (by rw [SubMulAction.val_smul, hgx])⟩

/-- The stabilizer of a pole is nontrivial. -/
instance (x : poles H) : Nontrivial (stabilizer H x) := by
  obtain ⟨g, hg, hgx⟩ := poles.exists_ne_one_smul_eq x
  exact (Subgroup.nontrivial_iff_exists_ne_one _).mpr ⟨g, mem_stabilizer_iff.mpr hgx, hg⟩

/-- **A finite subgroup of `PGL₂(K)` has finitely many poles**, over any field: each nonidentity
element is the class of a nonscalar matrix, which has finitely many fixed points. -/
theorem finite_poles [Finite H] : Finite (poles H) := by
  refine Set.finite_coe_iff.mpr ((Set.finite_iUnion (f := fun g : {g : H // g ≠ 1} ↦
    fixedBy (OnePoint K) ((g : H) : PGL(2, K))) fun g ↦ ?_).subset ?_)
  · obtain ⟨A, hA⟩ := mk_surjective ((g : H) : PGL(2, K))
    have hfix : fixedBy (OnePoint K) ((g : H) : PGL(2, K)) = fixedBy (OnePoint K) A :=
      Set.ext fun c ↦ by rw [mem_fixedBy, mem_fixedBy, ← hA, pglMk_smul]
    rw [hfix]
    exact GeneralLinearGroup.finite_fixedBy_of_notMem_center fun h ↦
      g.property (Subtype.ext (by rw [← hA, mk_eq_one.mpr h, Subgroup.coe_one]))
  · rintro x ⟨g, hg, hgx⟩
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hgx⟩

/-- **A nonidentity element of `H` of order prime to the characteristic fixes exactly two poles**,
when `K` is algebraically closed: every point it fixes is a pole, and it fixes exactly two points
(`Matrix.ProjGenLinGroup.natCard_fixedBy_eq_two`). -/
theorem natCard_fixedBy_poles [IsAlgClosed K] {g : H} (hg : g ≠ 1) (hn : (orderOf g : K) ≠ 0) :
    Nat.card (fixedBy (poles H) g) = 2 := by
  -- Every point fixed by `g` is a pole, so the poles fixed by `g` are all its fixed points.
  refine (Nat.card_congr ?_).trans
    (natCard_fixedBy_eq_two (fun h ↦ hg (Subtype.ext h)) (by rwa [Subgroup.orderOf_coe]))
  exact
    { toFun x := ⟨(x : poles H), congrArg Subtype.val (mem_fixedBy.mp x.property)⟩
      invFun x := ⟨⟨x, g, hg, mem_fixedBy.mp x.property⟩, Subtype.ext (mem_fixedBy.mp x.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **`H` has a pole exactly when it is nontrivial**, when `K` is algebraically closed: every
element of `PGL₂(K)` fixes a point. -/
theorem nonempty_poles_iff [IsAlgClosed K] : Nonempty (poles H) ↔ Nontrivial H := by
  refine ⟨fun ⟨⟨_, g, hg, _⟩⟩ ↦ nontrivial_of_ne g 1 hg, fun _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  obtain ⟨x, hx⟩ := exists_smul_eq_self (g : PGL(2, K))
  exact ⟨⟨x, g, hg, hx⟩⟩

/-- **In the two-orbit case, `H` is cyclic.** If `K` is algebraically closed, the order of `H` is
nonzero in `K`, and the poles of `H` form exactly two orbits, then `H` fixes every pole
(`TauCeti.stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two`), so it is the stabilizer of a
point, which is cyclic (`Matrix.ProjGenLinGroup.isCyclic_stabilizer`). -/
theorem isCyclic_of_natCard_orbitRel_quotient_poles_eq_two [IsAlgClosed K]
    (hH : (Nat.card H : K) ≠ 0) (h : Nat.card (orbitRel.Quotient H (poles H)) = 2) :
    IsCyclic H := by
  have : Finite H := Nat.finite_of_card_ne_zero fun h ↦ hH (by rw [h, Nat.cast_zero])
  obtain ⟨ω⟩ : Nonempty (orbitRel.Quotient H (poles H)) := (Nat.card_pos_iff.mp (by omega)).1
  -- The order of every element of `H` divides `|H|`, so it is nonzero in `K`.
  have hn (g : H) : (orderOf g : K) ≠ 0 := by
    obtain ⟨m, hm⟩ := orderOf_dvd_natCard g
    exact fun h ↦ hH (by rw [hm, Nat.cast_mul, h, zero_mul])
  have htop := stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two
    (fun g hg ↦ natCard_fixedBy_poles hg (hn g)) h ω.out
  rw [SubMulAction.stabilizer_of_subMul] at htop
  have := isCyclic_stabilizer H hH (ω.out : OnePoint K)
  rwa [htop, (Subgroup.topEquiv (G := H)).isCyclic] at this

end Matrix.ProjGenLinGroup

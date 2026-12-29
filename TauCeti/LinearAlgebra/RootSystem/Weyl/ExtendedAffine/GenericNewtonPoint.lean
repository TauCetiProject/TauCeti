/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.StraightFiniteParabolic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.NewtonPoint
import TauCeti.Analysis.Convex.Orbit
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Dominance

/-!
# The generic Newton point of an element of the extended affine Weyl group

Let `P` be an irreducible, reduced and crystallographic root system over an archimedean ordered
field, with a base `b`, and let `σ` be the conjugation of the extended affine Weyl group
`W_ext = P∨ ⋊ W` by a based automorphism `δ`. For `w ∈ W_ext` consider the dominant Newton points of
the elements `v ≤ w` in the Bruhat order. This file proves that one of them is the **greatest** in
cone dominance, and that it is that of a `σ`-straight element below `w`
(`RootPairing.Base.exists_isStraight_forall_rootConeLE_dominantNewtonVector`). It is the
**generic Newton point** of `w` (`RootPairing.Base.genericNewtonVector`).

In the theory of loop groups this is the Newton point of the generic `σ`-conjugacy class `[b_w]` of
the Iwahori double coset `I w I`, which for `GL_n` is described by `TauCeti.ADLV.IsGenericClass`.
That identification rests on the classes which occur in `I w I` and is not made here.

## The argument

The proof follows the reduction method of He and Nie. An element `w` reduces, by steps
`w ↦ s w σ(s)⁻¹` with affine simple reflections `s` that do not raise the length, to a product
`u x`, where `u` lies in a finite standard parabolic subgroup `W_J` and `x` is `σ`-straight, minimal
in `W_J x`, and satisfies `x σ(W_J) x⁻¹ = W_J`.

* If the step preserves the length and `v ≤ w`, then `v` or `s v σ(s)⁻¹` lies below `s w σ(s)⁻¹`. If
  it lowers the length, `v` or `s v σ(s)⁻¹` lies below `s w`, which is itself below `w` and shorter.
  The dominant Newton points of `v` and `s v σ(s)⁻¹` agree, so an induction leaves the case
  `w = u x`.
* If `v ≤ u x`, every twisted norm `N_n(v)` is `q y` with `q ∈ W_J` and `y ≤ N_n(x)`. For suitable
  `n` both norms are translations, by `n ν(v)` and `n ν(x)`. As the Bruhat order bounds translation
  parts, `n ν(v)` lies in the convex hull of the Weyl orbit of `n ν(x)` up to one of the finitely
  many vectors `q 0`. In the limit `ν(v)` lies in the convex hull of the Weyl orbit of `ν(x)`. This
  says that the dominant Newton point of `v` lies below that of `x`.

## Main definitions

* `RootPairing.Base.genericNewtonVector`: the generic Newton point.

## Main results

* `RootPairing.Base.exists_isStraight_forall_rootConeLE_dominantNewtonVector`: **among the elements
  below `w` a `σ`-straight one has the greatest dominant Newton point.**
* `RootPairing.Base.eq_genericNewtonVector_iff`: the characterization of the generic Newton point.
* `RootPairing.Base.ExtendedAffineBruhatLE.genericNewtonVector_mono`: it is monotone in the Bruhat
  order.
* `RootPairing.Base.genericNewtonVector_extendedAffineSimple_mul_mul_inv` and
  `RootPairing.Base.genericNewtonVector_extendedAffineSimple_mul`: it is the same for `w` and
  `s w σ(s)⁻¹` if these have the same length, and for `w` and `s w` if `s w σ(s)⁻¹` is shorter than
  `w`.
* `RootPairing.Base.genericNewtonVector_eq_of_isTwistedTerminal` and
  `RootPairing.Base.genericNewtonVector_eq_of_isStraight`: an element whose length no sequence of
  steps lowers, and in particular a straight element, has its own dominant Newton point as generic
  Newton point.
* `RootPairing.Base.IsStraightFiniteParabolic.rootConeLE_dominantNewtonVector`: the Newton points
  below `u x`.

## References

* E. Viehmann, *Truncations of level 1 of elements in the loop group of a reductive group*, Ann. of
  Math. 179 (2014), Proposition 5.5 and Corollary 5.6, for the generic class of `I w I` as the
  greatest class of the elements below `w`.
* E. Milićević and E. Viehmann, *Generic Newton points and the Newton poset in Iwahori-double
  cosets*, Forum Math. Sigma 8 (2020), e50, §3.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §4.1.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), for the reduction to `u x`.
-/

public section

open Function Set TauCeti
open scoped Pointwise

namespace RootPairing.Base

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [DecidableEq ι] {b : P.Base} {δ : P.Aut} {J : Set (Option b.support)}
  {u v w w' x : P.extendedAffineWeylGroup}

/-! ### The Newton points below a straight–finite-parabolic product -/

/-- **The Newton points below `u x`**: let `(J, x)` be a straight–finite-parabolic pair for the
conjugation by a based automorphism, and let `u ∈ W_J`. If `v ≤ u x`, the dominant Newton point of
`v` lies below that of `x`. Here `x` itself lies below `u x`
(`RootPairing.Base.IsStraightFiniteParabolic.extendedAffineBruhatLE_mul`). -/
theorem IsStraightFiniteParabolic.rootConeLE_dominantNewtonVector
    (hx : b.IsStraightFiniteParabolic δ J x) (hδ : δ ∈ b.basedAut)
    (hu : u ∈ b.extendedAffineParabolic J) (h : b.ExtendedAffineBruhatLE v (u * x)) :
    P.flip.rootConeLE b.flip
      (b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom v)
      (b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom x) := by
  have := P.finite_weylGroup
  have := P.flip.finite_weylGroup
  have := hx.finite
  obtain ⟨n₁, y₁, h₁⟩ :=
    exists_isNormTranslation (P.mem_periodicPts_conjExtendedAffineWeylGroup δ v)
  obtain ⟨n₂, y₂, h₂⟩ :=
    exists_isNormTranslation (P.mem_periodicPts_conjExtendedAffineWeylGroup δ x)
  -- For a common exponent `n` the twisted norms are the translations by some `y` and `z`.
  obtain ⟨n, y, z, h₁, h₂⟩ : ∃ n y z,
      P.extendedAffineWeylGroup.subtype.IsNormTranslation
        (P.conjExtendedAffineWeylGroup δ).toMonoidHom v n y ∧
      P.extendedAffineWeylGroup.subtype.IsNormTranslation
        (P.conjExtendedAffineWeylGroup δ).toMonoidHom x n z :=
    ⟨_, _, _, h₁.mul_right h₂.ne_zero, mul_comm n₂ n₁ ▸ h₂.mul_right h₁.ne_zero⟩
  rw [dominantNewtonVector_eq h₁, dominantNewtonVector_eq h₂]
  refine P.flip.rootConeLE_smul b.flip (by positivity)
    ((rootConeLE_dominantRepresentative_iff b.flip).mpr ?_)
  refine (Finite.finite_mulAction_orbit z).mem_convexHull_of_forall_nsmul_eq
    (finite_range fun q : b.extendedAffineParabolic J ↦ q.val.val 0) fun k hk ↦ ?_
  replace h₁ := congr($((h₁.mul_right hk).map_twistedNorm_eq) 0)
  replace h₂ := congr($((h₂.mul_right hk).map_twistedNorm_eq) 0)
  simp only [Subgroup.subtype_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero] at h₁ h₂
  -- The twisted norm of `v` is `q y'` with `q ∈ W_J` and `y'` below the translation by `k z`.
  obtain ⟨q, hq, y', hy', heq⟩ := hx.exists_mul_eq_twistedNorm hδ hu h (n * k)
  have hmem := hy'.apply_zero_mem_convexHull_orbit
  have hk' : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr hk
  obtain ⟨z', hz'⟩ : ∃ z', y'.val 0 = (k : R) • z' := ⟨_, (smul_inv_smul₀ hk' _).symm⟩
  rw [h₂, ← Nat.cast_smul_eq_nsmul R, hz', MulAction.convexHull_orbit_smul,
    smul_mem_smul_set_iff₀ hk'] at hmem
  obtain ⟨g, hg⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp q.property).1
  refine ⟨g • z', ?_, _, ⟨⟨q, hq⟩, rfl⟩, ?_⟩
  · rw [← MulAction.smul_convexHull_orbit g z]
    exact smul_mem_smul_set hmem
  · calc k • y = q.val (y'.val 0) := by
          rw [← h₁, ← heq, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply]
      _ = g • k • z' + q.val 0 := by
          rw [AffineEquiv.apply_eq_linear_add, ← hg, hz', Nat.cast_smul_eq_nsmul]
      _ = k • g • z' + q.val 0 := by rw [smul_comm]

/-- **Multiplication by an element of `W_J` does not change the dominant Newton point**: `u x` and
`x` have the same one for a straight–finite-parabolic pair `(J, x)` and `u ∈ W_J`. -/
theorem IsStraightFiniteParabolic.dominantNewtonVector_mul
    (hx : b.IsStraightFiniteParabolic δ J x) (hu : u ∈ b.extendedAffineParabolic J) :
    b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom (u * x) =
      b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom x := by
  have := P.finite_weylGroup
  obtain ⟨n, hn, h⟩ := hx.exists_twistedNorm_mul_eq hu
  have hex (f) := exists_isNormTranslation (P.mem_periodicPts_conjExtendedAffineWeylGroup δ f)
  rw [dominantNewtonVector_def, dominantNewtonVector_def,
    MonoidHom.newtonVector_eq_of_twistedNorm_eq (hex _) (hex _) hn h]

/-! ### Reductions and Newton points -/

/-- A reduction does not change the dominant Newton point. -/
theorem dominantNewtonVector_eq_of_twistedReduces {f g : P.extendedAffineWeylGroup}
    (h : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
      b.extendedAffineSimple f g) :
    b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom g =
      b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom f := by
  obtain ⟨x, -, rfl⟩ := h.exists_mem_closure
  exact dominantNewtonVector_mul_mul_inv f (P.mem_periodicPts_conjExtendedAffineWeylGroup δ x)

/-- The result of a reduction of a straight element is straight. -/
private lemma isStraight_of_twistedReduces (hδ : δ ∈ b.basedAut)
    (hx : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength x)
    (h : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
      b.extendedAffineSimple x v) :
    (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength v :=
  hx.of_twistedReduces b.extendedAffineLength_mul_le
    (fun f ↦ (b.extendedAffineLength_conjExtendedAffineWeylGroup hδ f).le) h

/-! ### The greatest Newton point below an element -/

/-- **The greatest Newton point below an element of the extended affine Weyl group.** Let `σ` be the
conjugation by a based automorphism `δ`. For every `w` there is a `σ`-straight element `x ≤ w` whose
dominant Newton point lies, in cone dominance, above that of every `v ≤ w`. -/
theorem exists_isStraight_forall_rootConeLE_dominantNewtonVector (hδ : δ ∈ b.basedAut)
    (w : P.extendedAffineWeylGroup) :
    ∃ x, b.ExtendedAffineBruhatLE x w ∧
      (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength x ∧
      ∀ v, b.ExtendedAffineBruhatLE v w →
        P.flip.rootConeLE b.flip
          (b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom v)
          (b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom x) := by
  induction hn : b.extendedAffineLength w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  obtain ⟨J, x, hx, u, hu, hred, -⟩ := b.exists_twistedReduces_isStraightFiniteParabolic hδ w
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at hred
  induction hred using Relation.ReflTransGen.head_induction_on with
  | refl =>
    -- The terminal case: `w = u x`.
    exact ⟨x, hx.extendedAffineBruhatLE_mul hu, hx.isStraight,
      fun v hv ↦ hx.rootConeLE_dominantNewtonVector hδ hu hv⟩
  | @head w w' hstep _ ih' =>
    obtain ⟨k, rfl, hle⟩ := MonoidHom.twistedReductionStep_iff.mp hstep
    rcases hle.lt_or_eq with hlt | heq
    · -- The step shortens `w`: the elements below `w` reduce to elements below `sₖ w`.
      have hsw := extendedAffineLength_extendedAffineSimple_mul_lt_of_twistedConj_lt hδ hlt
      obtain ⟨x, hxw, hx, hmax⟩ := ih _ (hn ▸ hsw) (b.extendedAffineSimple k * w) rfl
      refine ⟨x, ?_, hx, fun v hv ↦ ?_⟩
      · exact hxw.trans ((b.extendedAffineBruhatLE_refl w).extendedAffineSimple_mul hsw)
      · obtain ⟨v', hvv', hv'⟩ := hv.exists_twistedReduces_of_length_lt hδ hlt
        exact dominantNewtonVector_eq_of_twistedReduces hvv' ▸ hmax v' hv'
    · -- The step preserves the length: the elements below `w` and `w'` reduce to each other.
      have hk := b.extendedAffineSimple_mul_self k
      obtain ⟨x, hxw, hx, hmax⟩ := ih' (heq.trans hn)
      obtain ⟨x', hxx', hx'⟩ := hxw.exists_twistedReduces_of_length_eq hδ (k := k) (by
        rw [MonoidHom.mul_mul_mul_inv_mul_inv_of_mul_self_eq_one _ hk, heq])
      rw [MonoidHom.mul_mul_mul_inv_mul_inv_of_mul_self_eq_one _ hk] at hx'
      refine ⟨x', hx', isStraight_of_twistedReduces hδ hx hxx', fun v hv ↦ ?_⟩
      obtain ⟨v', hvv', hv'⟩ := hv.exists_twistedReduces_of_length_eq hδ heq
      rw [dominantNewtonVector_eq_of_twistedReduces hxx',
        ← dominantNewtonVector_eq_of_twistedReduces hvv']
      exact hmax v' hv'

section Generic

variable (b) (δ : b.basedAut)

/-- **The generic Newton point** of an element `w` of the extended affine Weyl group, for the
conjugation by a based automorphism `δ`: the greatest dominant Newton point, in cone dominance, of
an element below `w` in the Bruhat order. -/
noncomputable def genericNewtonVector (w : P.extendedAffineWeylGroup) : N :=
  b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom
    (exists_isStraight_forall_rootConeLE_dominantNewtonVector δ.property w).choose

/-- **The generic Newton point is attained at a straight element** below `w`. -/
theorem exists_isStraight_dominantNewtonVector_eq_genericNewtonVector
    (w : P.extendedAffineWeylGroup) :
    ∃ x, b.ExtendedAffineBruhatLE x w ∧
      (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength x ∧
      b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom x =
        b.genericNewtonVector δ w :=
  have h := (exists_isStraight_forall_rootConeLE_dominantNewtonVector δ.property w).choose_spec
  ⟨_, h.1, h.2.1, rfl⟩

variable {b δ}

/-- **The generic Newton point is an upper bound**: if `v ≤ w`, the dominant Newton point of `v`
lies below the generic Newton point of `w`. -/
theorem ExtendedAffineBruhatLE.rootConeLE_genericNewtonVector (h : b.ExtendedAffineBruhatLE v w) :
    P.flip.rootConeLE b.flip
      (b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom v)
      (b.genericNewtonVector δ w) :=
  (exists_isStraight_forall_rootConeLE_dominantNewtonVector δ.property w).choose_spec.2.2 v h

/-- The generic Newton point is dominant. -/
theorem genericNewtonVector_mem_dominantChamber :
    b.genericNewtonVector δ w ∈ dominantChamber P.flip b.flip :=
  dominantNewtonVector_mem_dominantChamber _

/-- The generic Newton point of `w` is the only vector which is the dominant Newton point of an
element below `w` and lies above the dominant Newton points of all of them. -/
theorem eq_genericNewtonVector_iff {ν : N} :
    ν = b.genericNewtonVector δ w ↔
      (∃ v, b.ExtendedAffineBruhatLE v w ∧
          b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom v = ν) ∧
        ∀ v, b.ExtendedAffineBruhatLE v w →
          P.flip.rootConeLE b.flip
            (b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom v)
            ν := by
  obtain ⟨x, hxw, -, hx⟩ := b.exists_isStraight_dominantNewtonVector_eq_genericNewtonVector δ w
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨⟨x, hxw, hx⟩, fun v hv ↦ hv.rootConeLE_genericNewtonVector⟩
  · rintro ⟨⟨v, hv, rfl⟩, hmax⟩
    exact P.flip.rootConeLE_antisymm b.flip hv.rootConeLE_genericNewtonVector (hx ▸ hmax x hxw)

/-- If every element below `w` reduces to an element below `w'`, the generic Newton point of `w`
lies below that of `w'`. -/
private lemma rootConeLE_genericNewtonVector_of_forall
    (h : ∀ v, b.ExtendedAffineBruhatLE v w → ∃ v',
      (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
        b.extendedAffineSimple v v' ∧ b.ExtendedAffineBruhatLE v' w') :
    P.flip.rootConeLE b.flip (b.genericNewtonVector δ w) (b.genericNewtonVector δ w') := by
  obtain ⟨x, hxw, -, hx⟩ := b.exists_isStraight_dominantNewtonVector_eq_genericNewtonVector δ w
  obtain ⟨x', hxx', hx'⟩ := h x hxw
  rw [← hx, ← dominantNewtonVector_eq_of_twistedReduces hxx']
  exact hx'.rootConeLE_genericNewtonVector

/-- **The generic Newton point is monotone for the Bruhat order.** -/
theorem ExtendedAffineBruhatLE.genericNewtonVector_mono (h : b.ExtendedAffineBruhatLE w w') :
    P.flip.rootConeLE b.flip (b.genericNewtonVector δ w) (b.genericNewtonVector δ w') :=
  rootConeLE_genericNewtonVector_of_forall fun v hv ↦ ⟨v, .refl v, hv.trans h⟩

/-- **The generic Newton point is invariant under cyclic shifts**: it is the same for `w` and for
`s w σ(s)⁻¹`, if `s` is an affine simple reflection for which these have the same length. -/
theorem genericNewtonVector_extendedAffineSimple_mul_mul_inv {k : Option b.support}
    (hw : b.extendedAffineLength (b.extendedAffineSimple k * w *
      ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹) =
        b.extendedAffineLength w) :
    b.genericNewtonVector δ (b.extendedAffineSimple k * w *
      ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹) =
        b.genericNewtonVector δ w := by
  refine P.flip.rootConeLE_antisymm b.flip (rootConeLE_genericNewtonVector_of_forall fun v hv ↦ ?_)
    (rootConeLE_genericNewtonVector_of_forall fun v hv ↦
      hv.exists_twistedReduces_of_length_eq δ.property hw)
  have h := hv.exists_twistedReduces_of_length_eq δ.property (k := k)
  rw [MonoidHom.mul_mul_mul_inv_mul_inv_of_mul_self_eq_one _
    (b.extendedAffineSimple_mul_self k)] at h
  exact h hw.symm

/-- **The generic Newton point under a step that lowers the length**: if `s w σ(s)⁻¹` is shorter
than `w`, for an affine simple reflection `s`, then `w` and `s w` have the same generic Newton
point. -/
theorem genericNewtonVector_extendedAffineSimple_mul {k : Option b.support}
    (hw : b.extendedAffineLength (b.extendedAffineSimple k * w *
      ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹) <
        b.extendedAffineLength w) :
    b.genericNewtonVector δ (b.extendedAffineSimple k * w) = b.genericNewtonVector δ w :=
  P.flip.rootConeLE_antisymm b.flip
    ((b.extendedAffineBruhatLE_refl w).extendedAffineSimple_mul
      (extendedAffineLength_extendedAffineSimple_mul_lt_of_twistedConj_lt δ.property hw)
      ).genericNewtonVector_mono
    (rootConeLE_genericNewtonVector_of_forall fun _ hv ↦
      hv.exists_twistedReduces_of_length_lt δ.property hw)

/-- **The generic Newton point of a product `u x`** for a straight–finite-parabolic pair `(J, x)`
and `u ∈ W_J` is the dominant Newton point of `x`. -/
theorem IsStraightFiniteParabolic.genericNewtonVector_mul
    (hx : b.IsStraightFiniteParabolic δ J x) (hu : u ∈ b.extendedAffineParabolic J) :
    b.genericNewtonVector δ (u * x) =
      b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom x :=
  (eq_genericNewtonVector_iff.mpr ⟨⟨x, hx.extendedAffineBruhatLE_mul hu, rfl⟩,
    fun _ hv ↦ hx.rootConeLE_dominantNewtonVector δ.property hu hv⟩).symm

/-- **The generic Newton point of a straight element is its own dominant Newton point.** -/
theorem genericNewtonVector_eq_of_isStraight
    (hx : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength x) :
    b.genericNewtonVector δ x =
      b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom x := by
  simpa using ((b.isStraightFiniteParabolic_empty_iff δ).mpr hx).genericNewtonVector_mul (one_mem _)

/-- The generic Newton point of an element of length zero is its own dominant Newton point. -/
theorem genericNewtonVector_eq_of_length_eq_zero (hw : b.extendedAffineLength w = 0) :
    b.genericNewtonVector δ w =
      b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom w :=
  genericNewtonVector_eq_of_isStraight <| MonoidHom.isStraight_of_length_eq_zero
    b.extendedAffineLength_one b.extendedAffineLength_mul_le
    (fun f ↦ (b.extendedAffineLength_conjExtendedAffineWeylGroup δ.property f).le) hw

variable (b δ) in
/-- The generic Newton point of `1` is `0`. -/
@[simp]
theorem genericNewtonVector_one : b.genericNewtonVector δ 1 = 0 := by
  rw [genericNewtonVector_eq_of_length_eq_zero b.extendedAffineLength_one, dominantNewtonVector_one]

/-- **The generic Newton point of a terminal element is its own dominant Newton point.** This
applies to the elements of minimal length in their `σ`-conjugacy class. -/
theorem genericNewtonVector_eq_of_isTwistedTerminal
    (hw : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsTwistedTerminal b.extendedAffineLength
      b.extendedAffineSimple w) :
    b.genericNewtonVector δ w =
      b.dominantNewtonVector (P.conjExtendedAffineWeylGroup δ).toMonoidHom w := by
  obtain ⟨J, x, hx, u, hu, hred, -⟩ :=
    b.exists_twistedReduces_isStraightFiniteParabolic δ.property w
  rw [← dominantNewtonVector_eq_of_twistedReduces hred, hx.dominantNewtonVector_mul hu,
    ← hx.genericNewtonVector_mul hu]
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at hred
  clear hx hu
  induction hred using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ ih =>
    -- Every step preserves the length, as `w` is terminal.
    have hred := MonoidHom.twistedReduces_iff_reflTransGen.mpr (.single hstep)
    rw [← ih (hw.of_twistedReduces hred)]
    obtain ⟨k, rfl, -⟩ := MonoidHom.twistedReductionStep_iff.mp hstep
    exact (genericNewtonVector_extendedAffineSimple_mul_mul_inv (hw.length_eq hred)).symm

end Generic

end RootPairing.Base

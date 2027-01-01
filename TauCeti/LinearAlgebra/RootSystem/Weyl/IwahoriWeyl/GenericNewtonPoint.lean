/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.TwistedReduction
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.RootSpan
import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.GenericNewtonPoint

/-!
# The generic Newton point of an element of the Iwahori–Weyl group

Let `P` be a reduced root datum with cocharacter lattice `N` and base `b`. The dominant Newton
points of the elements `v ≤ w` of the Iwahori–Weyl group `N ⋊ W` have a greatest element for the
dominance order on `ℚ ⊗ N`. For the Iwahori–Weyl group of a split reductive group over a local field
it is the Newton point of the generic `σ`-conjugacy class of the Iwahori double coset of `w`. This
file proves that the greatest element exists, and that it is the dominant Newton point of the end of
a reduction path of the Deligne–Lusztig reduction method that starts at `w`.

If no reduction of `w` is shorter than `w`, the greatest element is the dominant Newton point of `w`
itself. This is deduced from the corresponding statement
`RootPairing.Base.genericNewtonVector_eq_of_isTwistedTerminal` for the extended affine Weyl groups
of the irreducible components. In general, `w` reduces without change of length to an element `w'`
with `ℓ(s w' s) < ℓ(w')` for a simple reflection `s`. Every `v ≤ w` then reduces to an element
`v' ≤ s w'`, and one continues with the shorter element `s w'`. So the greatest element is the
dominant Newton point of the end of every reduction path to a terminal element in which no step
lowers the length by two.

The Frobenius acts trivially on the Iwahori–Weyl group throughout.

## Main results

* `RootPairing.Base.IwahoriWeylBruhatLE.rootConeLE_dominantNewtonPoint_of_isTwistedTerminal`: the
  dominant Newton point of a terminal `w` is the greatest one among the `v ≤ w`.
* `RootPairing.Base.IwahoriWeylBruhatLE.rootConeLE_dominantNewtonPoint_of_hasReductionPath`: the
  same for the end `x` of a reduction path from `w` to a terminal element in which no step lowers
  the length by two.
* `RootPairing.Base.exists_hasReductionPath_forall_rootConeLE_dominantNewtonPoint`: every `w` has a
  reduction path to a terminal element whose dominant Newton point is above those of all `v ≤ w`.
* `RootPairing.Base.exists_iwahoriWeylBruhatLE_forall_rootConeLE_dominantNewtonPoint`: **the
  dominant Newton points of the `v ≤ w` have a greatest element.**

## References

* E. Viehmann, *Truncations of level 1 of elements in the loop group of a reductive group*,
  Ann. of Math. 179 (2014), 1009–1040, Corollary 5.6.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §4.1.
* E. Milićević and E. Viehmann, *Generic Newton points and the Newton poset in Iwahori-double
  cosets*, Forum Math. Sigma 8 (2020), e50.
-/

public section

open Function Module TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] {b : P.Base}
  [DecidableEq ι]

/-- Let `v ≤ w` in one component `C`, and let the image of `w` be terminal there. If the `n`-th
powers of `v` and `w` are the translations by `x` and `y`, the dominant representative of `x` is
below that of `y` in `C`. -/
private theorem rootConeLE_componentCoweight_dominantRepresentative [P.flip.IsReduced]
    {C : P.rationalRootSystem.Component} {v w : P.extendedAffineWeylGroup}
    {n : ℕ} {x y : N}
    (hx : P.extendedAffineWeylGroup.subtype.IsNormTranslation (.id _) v n x)
    (hy : P.extendedAffineWeylGroup.subtype.IsNormTranslation (.id _) w n y)
    (hw : (MonoidHom.id _).IsTwistedTerminal (b.rationalBase.componentBase C).extendedAffineLength
      (b.rationalBase.componentBase C).extendedAffineSimple
      (P.extendedAffineWeylGroupComponentHom C w))
    (h : (b.rationalBase.componentBase C).ExtendedAffineBruhatLE
      (P.extendedAffineWeylGroupComponentHom C v) (P.extendedAffineWeylGroupComponentHom C w)) :
    (P.rationalRootSystem.componentPairing C).flip.rootConeLE (b.rationalBase.componentBase C).flip
      (P.componentCoweight C (P.flip.dominantRepresentative b.flip x))
      (P.componentCoweight C (P.flip.dominantRepresentative b.flip y)) := by
  have hone : ((P.rationalRootSystem.componentPairing C).conjExtendedAffineWeylGroup
      1).toMonoidHom = MonoidHom.id _ := MonoidHom.ext fun _ ↦ by simp
  have key {v : P.extendedAffineWeylGroup} {x : N}
      (hx : P.extendedAffineWeylGroup.subtype.IsNormTranslation (.id _) v n x) :
      (P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup.subtype.IsNormTranslation
        (.id _) (P.extendedAffineWeylGroupComponentHom C v) n (P.componentCoweight C x) := by
    have h := (P.extendedAffineWeylGroupComponentHom C).map_twistedNorm (τ := .id _)
      (τ' := .id _) (fun _ ↦ rfl) n v
    rw [twistedNorm_eq_cocharacterTranslation hx] at h
    refine ⟨hx.ne_zero, Function.iterate_fixed rfl n, ?_⟩
    rw [← h, Subgroup.subtype_apply,
      coe_extendedAffineWeylGroupComponentHom_cocharacterTranslation]
  have h := h.rootConeLE_genericNewtonVector (δ := (1 : (b.rationalBase.componentBase C).basedAut))
  rw [genericNewtonVector_eq_of_isTwistedTerminal (by simpa only [OneMemClass.coe_one, hone])] at h
  simp only [OneMemClass.coe_one, hone, dominantNewtonVector_eq (key hx),
    dominantNewtonVector_eq (key hy), dominantRepresentative_componentCoweight C b] at h
  have hn : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx.ne_zero))
  exact (rootConeLE_smul_iff _ _ hn _ _).mp h

variable [Free ℤ M] [Module.Finite ℤ M] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-- **The Newton point of a terminal element is generic**: if no reduction of `w` is shorter than
`w`, the dominant Newton point of `w` is above those of all `v ≤ w`. -/
theorem IwahoriWeylBruhatLE.rootConeLE_dominantNewtonPoint_of_isTwistedTerminal
    {v w : P.extendedAffineWeylGroup}
    (h : b.IwahoriWeylBruhatLE v w)
    (hw : (MonoidHom.id _).IsTwistedTerminal b.iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) w) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint (.id _) v)
        (b.dominantNewtonPoint (.id _) w) := by
  have := P.finite_weylGroup_of_isCrystallographic
  have := P.flip_isReduced
  have hex (f : P.extendedAffineWeylGroup) := exists_isNormTranslation (σ := .id _) (w := f)
    (mk_mem_periodicPts one_pos (is_periodic_id 1 _))
  obtain ⟨n, x, y, hx, hy⟩ := MonoidHom.exists_isNormTranslation_and (hex v) (hex w)
  rw [rootConeLE_dominantNewtonPoint_iff b hx hy]
  obtain ⟨h0, hC⟩ := (b.iwahoriWeylBruhatLE_iff_forall v w).mp h
  refine ratLE_of_rootLE _ (rootLE_flip_of_forall_rootConeLE_componentCoweight b ?_ fun C ↦
    rootConeLE_componentCoweight_dominantRepresentative hx hy
      (isTwistedTerminal_extendedAffineWeylGroupComponentHom hw C) (hC C))
  -- `v` and `w` have the same class modulo the coroot lattice, and so have their norms.
  have hx' : x - y ∈ P.corootSpan ℤ := by
    have hq : P.extendedAffineWeylGroupToQuotient v = P.extendedAffineWeylGroupToQuotient w := by
      simpa [Submodule.Quotient.eq] using h0
    have hnorm := P.extendedAffineWeylGroupToQuotient.map_twistedNorm (τ := .id _)
      (τ' := .id _) (fun _ ↦ rfl) n
    have h := (hnorm v).trans ((congrArg _ hq).trans (hnorm w).symm)
    rw [twistedNorm_eq_cocharacterTranslation hx, twistedNorm_eq_cocharacterTranslation hy] at h
    simpa [Submodule.Quotient.eq] using h
  have hdom (z : N) : P.flip.dominantRepresentative b.flip z - z ∈ P.corootSpan ℤ := by
    rw [← rootSpan_flip]
    exact dominantRepresentative_sub_self_mem_rootSpan b.flip
      (P.flip.flip.coweightLattice_eq_top ▸ Submodule.mem_top)
  have := sub_mem (sub_mem (hdom y) (hdom x)) hx'
  convert this using 1
  abel

/-- **Reduction paths to the generic Newton point.** Suppose that there is a reduction path from `w`
to a terminal element `x` whose number `n` of steps `f ↦ s f` is `ℓ(w) - ℓ(x)`, so that no step
lowers the length by two. Then the dominant Newton point of `x` is above those of all `v ≤ w`. -/
theorem IwahoriWeylBruhatLE.rootConeLE_dominantNewtonPoint_of_hasReductionPath
    {v w x : P.extendedAffineWeylGroup} {n : ℕ} (h : b.IwahoriWeylBruhatLE v w)
    (hwx : (MonoidHom.id _).HasReductionPath b.iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) n w x)
    (hx : (MonoidHom.id _).IsTwistedTerminal b.iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) x)
    (hn : b.iwahoriWeylLength x + n = b.iwahoriWeylLength w) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint (.id _) v)
        (b.dominantNewtonPoint (.id _) x) := by
  induction hwx generalizing v with
  | refl => exact h.rootConeLE_dominantNewtonPoint_of_isTwistedTerminal hx
  | conj s hs _ ih =>
    obtain ⟨v', hvv', hv'⟩ := h.exists_twistedReduces_of_twistedReduces (fun s ↦ ⟨s, rfl⟩)
      ((MonoidHom.TwistedReduces.refl _).conj s hs.le) hs.ge
    rw [← b.dominantNewtonPoint_eq_of_twistedReduces
      (fun _ ↦ mk_mem_periodicPts one_pos (is_periodic_id 1 _)) hvv']
    exact ih hv' hx (hn.trans hs.symm)
  | mul s hs hs' _ ih =>
    obtain ⟨v', hvv', hv'⟩ := h.exists_twistedReduces_of_length_lt (σ := .id _)
      (fun s ↦ ⟨s, rfl⟩) (s := s) (by omega)
    rw [← b.dominantNewtonPoint_eq_of_twistedReduces
      (fun _ ↦ mk_mem_periodicPts one_pos (is_periodic_id 1 _)) hvv']
    exact ih hv' hx (by omega)
  | conj_of_lt s hs hs' hpath _ =>
    -- Such a step lowers the length by two, and the other steps by at least `n`.
    obtain ⟨j, hj⟩ := hpath.exists_length_add_eq
    omega

variable (b) in
/-- **Reduction to the generic Newton point.** Every `w` has a reduction path to an element `x`
such that no reduction of `x` is shorter than `x`, and such that the dominant Newton point of `x`
is above those of all `v ≤ w`. The number of steps `f ↦ s f` of the path is `ℓ(w) - ℓ(x)`. -/
theorem exists_hasReductionPath_forall_rootConeLE_dominantNewtonPoint
    (w : P.extendedAffineWeylGroup) :
    ∃ n x, (MonoidHom.id _).HasReductionPath b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) n w x ∧
      (MonoidHom.id _).IsTwistedTerminal b.iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) x ∧
      b.iwahoriWeylLength x + n = b.iwahoriWeylLength w ∧
      ∀ v, b.IwahoriWeylBruhatLE v w →
        (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint (.id _) v)
          (b.dominantNewtonPoint (.id _) x) := by
  obtain ⟨n, x, hwx, hx, hn⟩ :=
    MonoidHom.exists_hasReductionPath_isTwistedTerminal_length_add_eq (τ := .id _)
      b.iwahoriWeylLength_inclusion_simple_mul
      (fun s f ↦ by simpa using b.iwahoriWeylLength_mul_inclusion_simple f s) w
  exact ⟨n, x, hwx, hx, hn, fun v hv ↦
    hv.rootConeLE_dominantNewtonPoint_of_hasReductionPath hwx hx hn⟩

variable (b) in
/-- **The generic Newton point exists**: among the dominant Newton points of the elements `v ≤ w`
there is a greatest one for the dominance order. -/
theorem exists_iwahoriWeylBruhatLE_forall_rootConeLE_dominantNewtonPoint
    (w : P.extendedAffineWeylGroup) :
    ∃ x, b.IwahoriWeylBruhatLE x w ∧ ∀ v, b.IwahoriWeylBruhatLE v w →
      (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint (.id _) v)
        (b.dominantNewtonPoint (.id _) x) := by
  obtain ⟨n, x, hwx, -, -, hx⟩ := b.exists_hasReductionPath_forall_rootConeLE_dominantNewtonPoint w
  obtain ⟨x', hxx', hx'⟩ := exists_twistedReduces_iwahoriWeylBruhatLE_of_hasReductionPath
    (fun s ↦ ⟨s, rfl⟩) hwx
  refine ⟨x', hx', ?_⟩
  rwa [b.dominantNewtonPoint_eq_of_twistedReduces
      (fun _ ↦ mk_mem_periodicPts one_pos (is_periodic_id 1 _)) hxx']

end RootPairing.Base

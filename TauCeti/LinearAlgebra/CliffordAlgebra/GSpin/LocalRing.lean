/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Dickson
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Algebra.Central.End
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Determinant
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Isometry
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Odd
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.IsometryEquiv
import TauCeti.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import TauCeti.RepresentationTheory.Spin.Structure
import TauCeti.RingTheory.LocalRing.Module

/-!
# The vector action of `GSpin(Q)` over a local ring is onto `SO(Q)`

Let `R` be a local ring and `Q` a split quadratic form over `R`, with no assumption on `2`. Every
element `g` of the special orthogonal group is conjugation by an element `u` of `GSpin(Q)`, that is
`ι(g v) = u ι(v) u⁻¹` for every vector `v`. In even rank `2n ≥ 2` the special orthogonal group
consists of the `g` with Dickson invariant `0`, in odd rank of the `g` with determinant `1`.

## Main results

* `TauCeti.exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_splitEvenDickson_eq_zero`: the
  split form of rank `2n`, and
  `TauCeti.exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_isometryEquiv_splitEvenForm`: a form
  isometric to it.
* `TauCeti.exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_isometryEquiv_splitOddForm`: a form
  isometric to the split form of rank `2n + 1`, and
  `CliffordAlgebra.exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_det_eq_one`: any form of odd
  rank which takes a unit value and whose even Clifford algebra is an endomorphism algebra.

## Implementation notes

In even rank `C(Q)` is a matrix algebra, so by the Skolem–Noether theorem over a local ring the
automorphism of `C(Q)` induced by `g` is conjugation by a unit `u`. If `g` has Dickson invariant
`0`, it fixes the central idempotent `z` of the even algebra, so `u` commutes with `z`. An odd
element `y` satisfies `y z = (1 - z) y`, so the odd part of `u` vanishes.

In odd rank only the even algebra is a matrix algebra. The automorphism induced by `g` is
conjugation by an even unit `u` there, and a comparison with a vector `e` such that `Q e` is a unit
gives `ι(g v) = r u ι(v) u⁻¹` for a scalar `r` with `r² = 1`. Conjugation by an even unit has
determinant `1` on the vectors, so `det g = 1` forces `r = 1`, the rank being odd.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, for the surjectivity of the vector action in
  the fppf topology: Lemma C.4.1 (p. 336) and p. 338 in even rank, and Propositions C.4.6 and
  C.4.10 (pp. 340, 344) in odd rank.
-/

public section

open CliffordAlgebra Module

/-! ### Isometries of determinant one in odd rank -/

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- If the even Clifford algebra of a form on a finite module over a local ring is the endomorphism
algebra of a projective module `S`, then `S` is free: it is a quotient of the even algebra, by
evaluation at a suitable vector, so it is finite. -/
private theorem free_of_even_algEquiv_end [IsLocalRing R] [Module.Finite R M] {S : Type*}
    [AddCommGroup S] [Module R S] [Module.Projective R S] (φ : even Q ≃ₐ[R] Module.End R S) :
    Module.Free R S := by
  cases subsingleton_or_nontrivial S
  · infer_instance
  obtain ⟨x, d, hd⟩ := Projective.exists_dual_apply_eq_one_of_isLocalRing (R := R) (M := S)
  have : Module.Finite R (even Q) :=
    .of_surjective _ (Submodule.projectionOnto_surjective (evenOdd_isCompl Q))
  have : Module.Finite R S := .of_surjective (LinearMap.applyₗ x ∘ₗ φ.toLinearMap)
    fun y ↦ ⟨φ.symm (d.smulRight y), by simp [hd]⟩
  exact free_of_projective_of_isLocalRing

/-- **Lifting an isometry of determinant one to `GSpin` in odd rank.** Let `Q` be a quadratic form
on a free module of odd rank over a local ring, taking a unit value, whose even Clifford algebra is
the endomorphism algebra of a projective module. Then every isometry of determinant one is
conjugation by an element of `GSpin(Q)`. -/
theorem exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_det_eq_one [IsLocalRing R]
    [Module.Free R M] (hM : Odd (finrank R M)) {S : Type*} [AddCommGroup S] [Module R S]
    [Module.Projective R S] (φ : even Q ≃ₐ[R] Module.End R S) {e : M} (he : IsUnit (Q e))
    (g : Q.IsometryEquiv Q)
    (hg : LinearMap.det (g.toLinearEquiv : M →ₗ[R] M) = 1) :
    ∃ u ∈ specialCliffordGroup Q, ∀ v, ι Q (g v) = u * ι Q v * ↑u⁻¹ := by
  -- the automorphism of the even algebra induced by `g` is conjugation by an even unit `u`
  obtain ⟨u₀, hu₀⟩ := φ.exists_units_forall_eq_mul_mul_inv (evenEquivOfIsometry g)
  let u : (CliffordAlgebra Q)ˣ := Units.map ((even Q).val : even Q →* CliffordAlgebra Q) u₀
  have hu : (u : CliffordAlgebra Q) ∈ even Q := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, Subalgebra.coe_val]
    exact (u₀ : even Q).property
  have hσ (x : CliffordAlgebra Q) (hx : x ∈ even Q) : equivOfIsometry g x = u * x * ↑u⁻¹ := by
    have h := congrArg (even Q).val (hu₀ ⟨x, hx⟩)
    rw [map_mul, map_mul, Subalgebra.coe_val, coe_evenEquivOfIsometry_apply] at h
    rw [Units.coe_map, Units.coe_map_inv, MonoidHom.coe_ofClass, Subalgebra.coe_val]
    exact h
  have := Module.finite_of_finrank_pos hM.pos
  have := free_of_even_algEquiv_end φ
  have : Algebra.IsCentral R (even Q) := .of_algEquiv' R φ.symm
  obtain ⟨r, hr2, hr⟩ := exists_forall_ι_eq_smul_conj_of_forall_mem_even he g hu hσ
  -- comparing determinants, `r` to the odd rank is `1`, so `r = 1`
  have hr1 : r = 1 := by
    have h1 := det_eq_one_of_mem_even_of_forall_ι_eq_conj (Q := Q) hu
      (f := r • (g.toLinearEquiv : M →ₗ[R] M)) fun v ↦ by
        rw [LinearMap.smul_apply, map_smul]
        refine (congrArg (r • ·) (hr v)).trans ?_
        rw [smul_smul, hr2, one_smul]
    obtain ⟨k, hk⟩ := hM
    rwa [LinearMap.det_smul, hg, mul_one, hk, pow_succ, pow_mul, pow_two, hr2, one_pow,
      one_mul] at h1
  have hι (v : M) : ι Q (g v) = u * ι Q v * ↑u⁻¹ := by rw [hr, hr1, one_smul]
  exact ⟨u, mem_specialCliffordGroup_of_forall_ι_eq_conj hu g.surjective hι, hι⟩

end CliffordAlgebra

namespace TauCeti

variable {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}

local notation "q" => splitEvenForm R n

/-- **Lifting to `GSpin` in even rank**: over a local ring, an orthogonal automorphism of the split
form of rank `2n` with Dickson invariant `0` is conjugation by an element of `GSpin`. The converse
is `TauCeti.splitEvenDickson_eq_zero_of_forall_ι_eq_conj`. -/
theorem exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_splitEvenDickson_eq_zero [NeZero n]
    {g : QuadraticMap.orthogonalGroup (splitEvenForm R n)} (hg : splitEvenDickson g = 0) :
    ∃ u ∈ specialCliffordGroup (splitEvenForm R n), ∀ v,
      ι (splitEvenForm R n) ((g : SplitEvenSpace R n ≃ₗ[R] SplitEvenSpace R n) v) =
        u * ι (splitEvenForm R n) v * ↑u⁻¹ := by
  set σ := equivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g) with hσdef
  obtain ⟨u, hσ⟩ := ((splitEvenPolarization R n).cliffordEquivEndOfLineEqBot
    (splitEvenPolarization_line R n)).exists_units_forall_eq_mul_mul_inv σ
  have hι (v : SplitEvenSpace R n) :
      ι q ((g : SplitEvenSpace R n ≃ₗ[R] SplitEvenSpace R n) v) = u * ι q v * ↑u⁻¹ := by
    rw [← hσ, hσdef, equivOfIsometry_ι, QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv]
  refine ⟨u, mem_specialCliffordGroup_of_forall_ι_eq_conj ?_ (LinearEquiv.surjective _) hι, hι⟩
  -- `u` commutes with the central idempotent `z` of the even algebra, since `g` fixes `z`
  set z := (splitEvenCentralIdempotent R n : CliffordAlgebra q)
  have hz : (u : CliffordAlgebra q) * z = z * u := by
    have h := hσ z
    rw [hσdef, equivOfIsometry_splitEvenCentralIdempotent, hg, zero_smul, zero_add, sub_zero,
      one_smul] at h
    rw [Units.eq_mul_inv_iff_mul_eq] at h
    exact h.symm
  -- an odd element `y` satisfies `y z = (1 - z) y`, so the odd part `b` of `u` vanishes
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
    ((evenOdd_isCompl q).sup_eq_top.symm ▸ Submodule.mem_top : (u : CliffordAlgebra q) ∈ _)
  have hzz : z * z = z := isIdempotentElem_coe_splitEvenCentralIdempotent
  have hb0 : b = 0 := by
    have h1 : (1 - z) * b = z * b := by
      rw [← hab, add_mul, mul_add,
        (commute_splitEvenCentralIdempotent_of_mem_evenOdd_zero ha).eq,
        (semiconjBy_splitEvenCentralIdempotent_of_mem_evenOdd_one hb).eq] at hz
      exact add_left_cancel hz
    have h2 : z * b = 0 := by
      have := congrArg (z * ·) h1
      simpa [← mul_assoc, mul_sub, hzz] using this.symm
    simpa [sub_mul, h2] using h1
  rw [← hab, hb0, add_zero]
  exact ha

/-- **Lifting to `GSpin` in even rank, in split coordinates**: let `e` be an isometry from `Q` to
the split form of rank `2n` over a local ring, and let `g` be an orthogonal automorphism of the
split form with Dickson invariant `0`. If `g(e(v)) = e(f(v))`, then `f` is conjugation by an element
of `GSpin(Q)`. -/
theorem exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_isometryEquiv_splitEvenForm [NeZero n]
    {M : Type*} [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
    (e : Q.IsometryEquiv (splitEvenForm R n))
    {g : QuadraticMap.orthogonalGroup (splitEvenForm R n)} (hg : splitEvenDickson g = 0)
    {f : M → M}
    (hf : ∀ v, (g : SplitEvenSpace R n ≃ₗ[R] SplitEvenSpace R n) (e v) = e (f v)) :
    ∃ u ∈ specialCliffordGroup Q, ∀ v, ι Q (f v) = u * ι Q v * ↑u⁻¹ := by
  obtain ⟨u, hu, h⟩ :=
    exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_splitEvenDickson_eq_zero hg
  obtain ⟨w, rfl⟩ := (Units.mapEquiv (equivOfIsometry e).toMulEquiv).surjective u
  refine ⟨w, e.units_map_mem_specialCliffordGroup_iff.mp hu, fun v ↦
    (equivOfIsometry e).injective ?_⟩
  rw [equivOfIsometry_ι, ← hf, h, map_mul, map_mul, equivOfIsometry_ι, ← map_inv,
    Units.coe_mapEquiv, Units.coe_mapEquiv]
  simp

/-- **Lifting to `GSpin` in odd rank**: over a local ring, an isometry of determinant `1` of a form
isometric to the split form of rank `2n + 1` is conjugation by an element of `GSpin(Q)`. -/
theorem exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_isometryEquiv_splitOddForm
    {M : Type*} [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
    (e : Q.IsometryEquiv (splitOddForm R n)) (g : Q.IsometryEquiv Q)
    (hg : LinearMap.det (g.toLinearEquiv : M →ₗ[R] M) = 1) :
    ∃ u ∈ specialCliffordGroup Q, ∀ v, ι Q (g v) = u * ι Q v * ↑u⁻¹ := by
  have : Module.Free R M := .of_equiv e.toLinearEquiv.symm
  refine exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_det_eq_one ?_
    ((evenEquivOfIsometry e).trans (evenSplitOddFormEquivEnd R n)) (e := e.symm (0, 1)) ?_ g hg
  · rw [e.toLinearEquiv.finrank_eq, ← (splitFormOddIsometryEquiv R n).toLinearEquiv.finrank_eq,
      finrank_fin_fun]
    exact odd_two_mul_add_one n
  · rw [e.symm.map_app]
    simp

end TauCeti

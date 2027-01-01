/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Dickson
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
public import Mathlib.Algebra.Central.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Determinant
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Scaling
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.IsometryEquiv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.RepresentationTheory.Spin.Representation
import TauCeti.RepresentationTheory.Spin.Structure
import Mathlib.Algebra.Central.Matrix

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
  isometric to the split form of rank `2n + 1`.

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

/-! ### Conjugation by an even unit -/

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- An even unit `u` of `C(Q)` such that `v ↦ u v u⁻¹` maps the vectors onto the vectors lies in
`GSpin(Q)`. -/
private theorem mem_specialCliffordGroup_of_forall_ι_eq_conj {u : (CliffordAlgebra Q)ˣ}
    (hu : (u : CliffordAlgebra Q) ∈ even Q) {f : M → M} (hf : Function.Surjective f)
    (h : ∀ v, ι Q (f v) = u * ι Q v * ↑u⁻¹) : u ∈ specialCliffordGroup Q := by
  refine mem_specialCliffordGroup_iff_conj.mpr ⟨hu, fun v ↦ ⟨f v, h v⟩, fun v ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hf v
  exact ⟨w, by simp [h, mul_assoc]⟩

/-- An isometry `g` which acts on the even Clifford algebra as conjugation by an even unit `u` acts
on the vectors as conjugation by `u` up to a scalar `r` with `r² = 1`, if some `Q e` is a unit and
the even Clifford algebra is central. -/
private theorem exists_forall_ι_eq_smul_conj_of_forall_mem_even [Module.Projective R M]
    [Algebra.IsCentral R (even Q)] {e : M} (he : IsUnit (Q e)) (g : Q.IsometryEquiv Q)
    {u : (CliffordAlgebra Q)ˣ} (hu : (u : CliffordAlgebra Q) ∈ even Q)
    (h : ∀ x ∈ even Q, equivOfIsometry g x = u * x * ↑u⁻¹) :
    ∃ r : R, r * r = 1 ∧ ∀ v, ι Q (g v) = r • (u * ι Q v * ↑u⁻¹) := by
  obtain ⟨d, hd⟩ := he
  have hu' : ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q :=
    (mem_evenUnits_iff Q).mp (inv_mem ((mem_evenUnits_iff Q).mpr hu))
  -- `τ(x) = u⁻¹ g(x) u` fixes the even algebra
  obtain ⟨τ, hτdef⟩ : ∃ τ : CliffordAlgebra Q → CliffordAlgebra Q,
      ∀ x, τ x = ↑u⁻¹ * equivOfIsometry g x * u := ⟨_, fun _ ↦ rfl⟩
  have hτ (x : CliffordAlgebra Q) (hx : x ∈ even Q) : τ x = x := by
    rw [hτdef, h x hx]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have hτmul (x y : CliffordAlgebra Q) : τ (x * y) = τ x * τ y := by
    simp only [hτdef, map_mul, mul_assoc, Units.mul_inv_cancel_left]
  have hconj (v w : M) (x : CliffordAlgebra Q) (hx : x ∈ even Q) : ι Q v * x * ι Q w ∈ even Q :=
    SetLike.mul_mem_graded (SetLike.mul_mem_graded (ι_mem_evenOdd_one Q v) hx)
      (ι_mem_evenOdd_one Q w)
  -- the even element `s = e τ(e)` satisfies `d τ(v) = v s` on vectors, where `d = Q e`
  set E := ι Q e with hEdef
  have hE : E * E = algebraMap R _ (d : R) := by rw [hd]; exact ι_sq_scalar Q e
  have hτE : τ E * τ E = algebraMap R _ (d : R) := by
    rw [← hτmul, hE, hτ _ (Subalgebra.algebraMap_mem _ _)]
  have hτι (v : M) : (d : R) • τ (ι Q v) = ι Q v * (E * τ E) := by
    rw [← mul_assoc, ← hτ _ (ι_mul_ι_mem_evenOdd_zero Q v e), hτmul, mul_assoc, hτE,
      Algebra.smul_def, Algebra.commutes]
  have hs : E * τ E ∈ even Q := by
    have h1 : E * τ E = E * ↑u⁻¹ * ι Q (g e) * u := by
      rw [hτdef, hEdef, equivOfIsometry_ι]
      simp only [mul_assoc]
    exact h1 ▸ mul_mem (hconj _ _ _ hu') hu
  -- it is central in the even algebra, hence a scalar
  have hcomm (x : CliffordAlgebra Q) (hx : x ∈ even Q) : x * (E * τ E) = E * τ E * x := by
    have h1 : τ E * x * τ E = E * x * E := by
      rw [← hτ _ (hconj e e x hx), hτmul, hτmul, hτ x hx]
    refine d.isUnit.smul_left_cancel.mp ?_
    calc (d : R) • (x * (E * τ E)) = E * (E * x * E) * τ E := by
          simp only [Algebra.smul_def, ← hE, mul_assoc]
      _ = E * τ E * x * (τ E * τ E) := by simp only [← h1, mul_assoc]
      _ = (d : R) • (E * τ E * x) := by rw [hτE, Algebra.smul_def, Algebra.commutes]
  obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff R (x := (⟨_, hs⟩ : even Q))).mp
    (Subalgebra.mem_center_iff.mpr fun x ↦ Subtype.ext (hcomm x x.property))
  replace hc : E * τ E = algebraMap R _ c := congrArg Subtype.val hc
  have hr (v : M) : ι Q (g v) = (↑d⁻¹ * c) • (u * ι Q v * ↑u⁻¹) := by
    have h1 : τ (ι Q v) = (↑d⁻¹ * c) • ι Q v := by
      rw [mul_smul, ← Units.smul_def, eq_inv_smul_iff, Units.smul_def, hτι, hc, Algebra.smul_def,
        Algebra.commutes]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← h1, hτdef, equivOfIsometry_ι]
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  refine ⟨_, ?_, hr⟩
  -- comparing the values of `Q` at `e` and `g e`
  have h1 := ι_sq_scalar Q (g e)
  have h2 : (u * E * ↑u⁻¹ : CliffordAlgebra Q) * (u * E * ↑u⁻¹) = algebraMap R _ (d : R) := by
    calc _ = u * (E * E) * ↑u⁻¹ := by simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = _ := by rw [hE, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  rw [hr, g.map_app, smul_mul_smul_comm, h2, Algebra.smul_def, ← map_mul, ← hd] at h1
  exact d.isUnit.mul_right_cancel
    ((algebraMap_injective_of_projective Q h1).trans (one_mul _).symm)

/-- **Lifting an isometry of determinant one to `GSpin` in odd rank.** Let `Q` be a quadratic form
on a free module of odd rank over a local ring, taking a unit value, whose even Clifford algebra is
the endomorphism algebra of a finite free module. Then every isometry of determinant one is
conjugation by an element of `GSpin(Q)`. -/
private theorem exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_det_eq_one [IsLocalRing R]
    [Module.Free R M] (hM : Odd (finrank R M)) {S : Type*} [AddCommGroup S] [Module R S]
    [Module.Free R S] [Module.Finite R S] (φ₀ : even Q ≃ₐ[R] Module.End R S) {e : M}
    (he : IsUnit (Q e)) (g : Q.IsometryEquiv Q)
    (hg : LinearMap.det (g.toLinearEquiv : M →ₗ[R] M) = 1) :
    ∃ u ∈ specialCliffordGroup Q, ∀ v, ι Q (g v) = u * ι Q v * ↑u⁻¹ := by
  classical
  let φ := φ₀.trans (algEquivMatrix (Module.Free.chooseBasis R S))
  -- the automorphism of the even algebra induced by `g` is conjugation by an even unit `u`
  obtain ⟨P, hP⟩ := φ.exists_forall_eq_mul_mul_inv ((evenEquivOfIsometry g).trans φ)
  let u₀ : (even Q)ˣ := Units.map (φ.symm : Matrix _ _ R →* even Q) P
  let u : (CliffordAlgebra Q)ˣ := Units.map ((even Q).val : even Q →* CliffordAlgebra Q) u₀
  have hu : (u : CliffordAlgebra Q) ∈ even Q := (u₀ : even Q).property
  have hσ (x : CliffordAlgebra Q) (hx : x ∈ even Q) : equivOfIsometry g x = u * x * ↑u⁻¹ := by
    have h1 : evenEquivOfIsometry g ⟨x, hx⟩ = u₀ * ⟨x, hx⟩ * ↑u₀⁻¹ := by
      apply φ.injective
      rw [← AlgEquiv.trans_apply, hP]
      simp [u₀]
    exact (coe_evenEquivOfIsometry_apply g ⟨x, hx⟩).symm.trans (congrArg Subtype.val h1)
  have : Algebra.IsCentral R (even Q) := ⟨fun x hx ↦ by
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff R).mp (MulEquivClass.apply_mem_center φ hx)
    exact Algebra.mem_bot.mpr ⟨c, φ.injective (by rw [hc, AlgEquiv.commutes])⟩⟩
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

variable (R n) in
/-- The Clifford algebra of the split even form is the endomorphism algebra of the Fock module. -/
private noncomputable def equivEnd :
    CliffordAlgebra q ≃ₐ[R] Module.End R (ExteriorAlgebra R (splitEvenPolarization R n).W) :=
  .ofBijective (spinAction _ (splitEvenPolarization R n))
    ⟨spinAction_injective_of_line_eq_bot _ (splitEvenPolarization_line R n),
      spinAction_surjective _⟩

/-- **Lifting to `GSpin` in even rank**: over a local ring, an orthogonal automorphism of the split
form of rank `2n` with Dickson invariant `0` is conjugation by an element of `GSpin`. The converse
is `TauCeti.splitEvenDickson_eq_zero_of_forall_ι_eq_conj`. -/
theorem exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_splitEvenDickson_eq_zero [NeZero n]
    {g : QuadraticMap.orthogonalGroup (splitEvenForm R n)} (hg : splitEvenDickson g = 0) :
    ∃ u ∈ specialCliffordGroup (splitEvenForm R n), ∀ v,
      ι (splitEvenForm R n) ((g : SplitEvenSpace R n ≃ₗ[R] SplitEvenSpace R n) v) =
        u * ι (splitEvenForm R n) v * ↑u⁻¹ := by
  classical
  let φ := (equivEnd R n).trans (algEquivMatrix (Module.Free.chooseBasis R _))
  set σ := equivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g) with hσdef
  obtain ⟨P, hP⟩ := φ.exists_forall_eq_mul_mul_inv (σ.trans φ)
  let u : (CliffordAlgebra q)ˣ := Units.map (φ.symm : Matrix _ _ R →* CliffordAlgebra q) P
  have hσ (x : CliffordAlgebra q) : σ x = u * x * ↑u⁻¹ := by
    apply φ.injective
    rw [← AlgEquiv.trans_apply, hP]
    simp [u]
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
  have hodd (y : CliffordAlgebra q) (hy : y ∈ evenOdd q 1) : y * z = (1 - z) * y := by
    induction y, hy using odd_induction with
    | ι v => exact ι_mul_splitEvenCentralIdempotent v
    | add x y _ _ hx hy => rw [add_mul, hx, hy, mul_add]
    | ι_mul_ι_mul v w x _ hx =>
      have hvw : ι q v * ι q w * (1 - z) = (1 - z) * (ι q v * ι q w) := by
        rw [mul_assoc, (ι_mul_one_sub_splitEvenCentralIdempotent w).eq, ← mul_assoc,
          ι_mul_splitEvenCentralIdempotent, mul_assoc]
      rw [mul_assoc, hx, ← mul_assoc, hvw, mul_assoc]
  have heven (y : CliffordAlgebra q) (hy : y ∈ even q) : y * z = z * y :=
    congrArg Subtype.val
      (Subalgebra.mem_center_iff.mp splitEvenCentralIdempotent_mem_center ⟨y, hy⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
    ((evenOdd_isCompl q).sup_eq_top.symm ▸ Submodule.mem_top : (u : CliffordAlgebra q) ∈ _)
  have hzz : z * z = z := isIdempotentElem_coe_splitEvenCentralIdempotent
  have hb0 : b = 0 := by
    have h1 : (1 - z) * b = z * b := by
      rw [← hab, add_mul, mul_add, heven a ha, hodd b hb] at hz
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
  rw [equivOfIsometry_ι, ← hf, h, map_mul, map_mul, equivOfIsometry_ι]
  rfl

variable (R n) in
/-- The even Clifford algebra of the split odd form `q ⊥ z²` is isomorphic to the Clifford algebra
of `-q ≅ q`, hence to the endomorphism algebra of the Fock module. -/
private noncomputable def evenEquivEnd :
    even (splitOddForm R n) ≃ₐ[R]
      Module.End R (ExteriorAlgebra R (splitEvenPolarization R n).W) :=
  let e₁ : (splitOddForm R n).IsometryEquiv
      ((splitEvenForm R n).prod (((1 : Rˣ) : R) • QuadraticMap.sq)) :=
    { LinearEquiv.refl R _ with
      map_app' := fun x ↦ by simp [splitOddForm_eq_prod] }
  let e₂ : (-(↑(1 : Rˣ)⁻¹ : R) • splitEvenForm R n).IsometryEquiv (splitEvenForm R n) :=
    { LinearEquiv.prodCongr (LinearEquiv.neg R) (LinearEquiv.refl R _) with
      map_app' := fun x ↦ by simp }
  (evenEquivOfIsometry e₁).trans ((CliffordAlgebra.evenProdSMulSqEquiv _ 1).trans
    ((equivOfIsometry e₂).trans (equivEnd R n)))

/-- **Lifting to `GSpin` in odd rank**: over a local ring, an isometry of determinant `1` of a form
isometric to the split form of rank `2n + 1` is conjugation by an element of `GSpin(Q)`. -/
theorem exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_isometryEquiv_splitOddForm
    {M : Type*} [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
    (e : Q.IsometryEquiv (splitOddForm R n)) (g : Q.IsometryEquiv Q)
    (hg : LinearMap.det (g.toLinearEquiv : M →ₗ[R] M) = 1) :
    ∃ u ∈ specialCliffordGroup Q, ∀ v, ι Q (g v) = u * ι Q v * ↑u⁻¹ := by
  have : Module.Free R M := .of_equiv e.toLinearEquiv.symm
  refine exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_det_eq_one ?_
    ((evenEquivOfIsometry e).trans (evenEquivEnd R n)) (e := e.symm (0, 1)) ?_ g hg
  · rw [e.toLinearEquiv.finrank_eq, ← (splitFormOddIsometryEquiv R n).toLinearEquiv.finrank_eq,
      finrank_fin_fun]
    exact odd_two_mul_add_one n
  · rw [e.symm.map_app]
    simp

end TauCeti

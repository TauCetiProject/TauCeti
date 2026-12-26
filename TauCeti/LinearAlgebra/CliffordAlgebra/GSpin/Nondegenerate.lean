/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.Scalar
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
import TauCeti.LinearAlgebra.CliffordAlgebra.EvenConjugation
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.VectorCommutator

/-!
# The unit-valued Clifford norm and the kernel of the vector action, for a nondegenerate form

Let `Q` be a quadratic form on a module over a commutative ring `R`. The norms
`CliffordAlgebra.cliffordGroupNorm` and `CliffordAlgebra.specialCliffordGroupNorm` of the Clifford
group `GPin(Q)` and the general spin group `GSpin(Q)` take values in the centre of the unit group
of `C(Q)`. When `Q` is nondegenerate (`QuadraticForm.IsDiscrNondegenerate`), an even element of
`C(Q)` commuting with every vector is a scalar
(`QuadraticForm.IsDiscrNondegenerate.exists_eq_algebraMap_of_mem_even`), so these norms take values
in `Rˣ`, in every rank and with no assumption on `2`. For the same reason the elements of `GSpin(Q)`
acting trivially on the vectors are the scalars `Rˣ`.

On `GPin(Q)` the last statement needs the rank to be even or `2` to be invertible: for `Q = z²` over
`𝔽₂`, the odd element `ι(1)` lies in `GPin(Q)`, acts trivially on the vectors and is not a scalar.

The file also records that `GSpin(Q)` acts on the vectors with determinant one, for every
quadratic form on a finite free module.

## Main declarations

* `QuadraticForm.IsDiscrNondegenerate.cliffordGroupNorm`: the Clifford norm `N : GPin(Q) →* Rˣ`,
  with `N(g) = star(g) g`; its kernel is `Pin(Q)`
  (`QuadraticForm.IsDiscrNondegenerate.cliffordGroupNorm_eq_one_iff`).
* `QuadraticForm.IsDiscrNondegenerate.specialCliffordGroupNorm`: the Clifford norm
  `ν : GSpin(Q) →* Rˣ`, with `ν(g) = reverse(g) g`; its kernel is `Spin(Q)`
  (`QuadraticForm.IsDiscrNondegenerate.specialCliffordGroupNorm_eq_one_iff`), and `ν(c) = c²` on
  scalars.
* `QuadraticForm.IsDiscrNondegenerate.cliffordGroupToOrthogonal_eq_one_iff_of_mem_even`,
  `QuadraticForm.IsDiscrNondegenerate.cliffordGroupToOrthogonal_eq_one_iff`: the kernel of the
  vector action.
* `CliffordAlgebra.det_cliffordGroupToOrthogonal_of_mem_even`: even elements act with determinant
  one.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the Clifford norm of the Clifford
  group of a nondegenerate quadratic space over a ring and for the kernel of the vector action.
* H. Bass, *Clifford algebras and spinor norms over a commutative ring*, Amer. J. Math. 96
  (1974), §3.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- The Clifford norm `star(g) g` of a locally homogeneous element is even. -/
theorem IsLocallyHomogeneous.star_mul_self_mem_even {x : CliffordAlgebra Q}
    (hx : IsLocallyHomogeneous x) : star x * x ∈ even Q := by
  obtain ⟨e, he, h0, h1⟩ := isLocallyHomogeneous_iff.mp hx
  have key {f : R} (hf : IsIdempotentElem f) {i : ZMod 2} (h : f • x ∈ evenOdd Q i) :
      f • (star x * x) ∈ evenOdd Q 0 := by
    have hstar : star (f • x) ∈ evenOdd Q i := by
      rw [star_def, reverse_mem_evenOdd_iff, involute_mem_evenOdd_iff]
      exact h
    have hmul := SetLike.mul_mem_graded hstar h
    rwa [(by decide : ∀ j : ZMod 2, j + j = 0) i, star_smul, smul_mul_smul, hf.eq] at hmul
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  have hsplit : star x * x = e • (star x * x) + (1 - e) • (star x * x) := by
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [hsplit]
  exact add_mem (key he h0) (key he.one_sub h1)

/-- An element `g` of the Clifford group acts trivially on the vectors exactly when
`α(g) ι(v) = ι(v) g` for every vector `v`. -/
theorem cliffordGroupToOrthogonal_eq_one_iff_forall (hι : Function.Injective (ι Q))
    (hinj : Function.Injective (algebraMap R (CliffordAlgebra Q))) {x : cliffordGroup Q} :
    cliffordGroupToOrthogonal Q hι hinj x = 1 ↔
      ∀ v, involute ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v =
        ι Q v * (x : (CliffordAlgebra Q)ˣ) := by
  rw [Subtype.ext_iff, LinearEquiv.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← hι.eq_iff, ι_cliffordGroupToOrthogonal_apply, Units.mul_inv_eq_iff_eq_mul]
  simp

/-- **Even elements of the Clifford group act on the vectors with determinant one**, for every
quadratic form on a finite free module over a commutative ring. -/
theorem det_cliffordGroupToOrthogonal_of_mem_even [Module.Free R M] [Module.Finite R M]
    (hι : Function.Injective (ι Q)) (hinj : Function.Injective (algebraMap R (CliffordAlgebra Q)))
    {x : cliffordGroup Q} (hx : ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q) :
    LinearMap.det ((cliffordGroupToOrthogonal Q hι hinj x : M ≃ₗ[R] M) : M →ₗ[R] M) = 1 :=
  det_eq_one_of_mem_even_of_forall_ι_eq_conj hx fun m ↦ by
    rw [LinearEquiv.coe_toLinearMap, ι_cliffordGroupToOrthogonal_apply, involute_eq_of_mem_even hx]

end CliffordAlgebra

namespace QuadraticForm.IsDiscrNondegenerate

open CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- The scalars embed in the Clifford algebra of a nondegenerate form. -/
theorem algebraMap_cliffordAlgebra_injective (hQ : IsDiscrNondegenerate Q) :
    Function.Injective (algebraMap R (CliffordAlgebra Q)) :=
  have := hQ.free
  algebraMap_injective_of_projective Q

/-- **An even unit of the Clifford algebra commuting with every vector is a unit scalar**, for a
nondegenerate form. -/
theorem exists_unitsMap_algebraMap_eq (hQ : IsDiscrNondegenerate Q) {x : (CliffordAlgebra Q)ˣ}
    (hx : (x : CliffordAlgebra Q) ∈ even Q) (hc : ∀ v, Commute (x : CliffordAlgebra Q) (ι Q v)) :
    ∃ c : Rˣ, Units.map (algebraMap R (CliffordAlgebra Q) : R →* CliffordAlgebra Q) c = x := by
  obtain ⟨r, hr⟩ := hQ.exists_eq_algebraMap_of_mem_even hx hc
  obtain ⟨s, hs⟩ := hQ.exists_eq_algebraMap_of_mem_even
    ((mem_evenUnits_iff Q).mp (inv_mem ((mem_evenUnits_iff Q).mpr hx)))
    fun v ↦ (hc v).units_inv_left
  have hrs : r * s = 1 := hQ.algebraMap_cliffordAlgebra_injective <| by
    rw [map_mul, ← hr, ← hs, Units.mul_inv, map_one]
  exact ⟨Units.mkOfMulEqOne r s hrs, Units.ext hr.symm⟩

/-- The Clifford norm of an element of `GPin(Q)` is a unit scalar. -/
private theorem coe_cliffordGroupNorm_mem_range (hQ : IsDiscrNondegenerate Q)
    (x : CliffordAlgebra.cliffordGroup Q) :
    (Subgroup.center (CliffordAlgebra Q)ˣ).subtype (CliffordAlgebra.cliffordGroupNorm Q x) ∈
      (Units.map (algebraMap R (CliffordAlgebra Q) : R →* CliffordAlgebra Q)).range := by
  refine hQ.exists_unitsMap_algebraMap_eq ?_ fun v ↦ ?_
  · rw [Subgroup.coe_subtype, coe_cliffordGroupNorm]
    exact (mem_cliffordGroup_iff.mp x.property).2.star_mul_self_mem_even
  · rw [Subgroup.coe_subtype, coe_cliffordGroupNorm]
    exact commute_star_mul_self x.property _

/-- **The Clifford norm** `N : GPin(Q) →* Rˣ` of a nondegenerate form, `N(g) = star(g) g`. -/
noncomputable def cliffordGroupNorm (hQ : IsDiscrNondegenerate Q) :
    CliffordAlgebra.cliffordGroup Q →* Rˣ :=
  (MonoidHom.ofInjective
      (Units.map_injective hQ.algebraMap_cliffordAlgebra_injective)).symm.toMonoidHom.comp
    (((Subgroup.center (CliffordAlgebra Q)ˣ).subtype.comp
      (CliffordAlgebra.cliffordGroupNorm Q)).codRestrict _ hQ.coe_cliffordGroupNorm_mem_range)

/-- The Clifford norm of `g ∈ GPin(Q)`, as a scalar of the Clifford algebra, is `star(g) g`. -/
theorem algebraMap_cliffordGroupNorm (hQ : IsDiscrNondegenerate Q)
    (x : CliffordAlgebra.cliffordGroup Q) :
    algebraMap R (CliffordAlgebra Q) (hQ.cliffordGroupNorm x) =
      star ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (x : (CliffordAlgebra Q)ˣ) := by
  have h := MonoidHom.apply_ofInjective_symm
    (Units.map_injective hQ.algebraMap_cliffordAlgebra_injective)
    ⟨_, hQ.coe_cliffordGroupNorm_mem_range x⟩
  rw [← coe_cliffordGroupNorm]
  exact congrArg Units.val h

/-- **The kernel of the Clifford norm on `GPin(Q)` is `Pin(Q)`.** -/
theorem cliffordGroupNorm_eq_one_iff (hQ : IsDiscrNondegenerate Q)
    (x : CliffordAlgebra.cliffordGroup Q) :
    hQ.cliffordGroupNorm x = 1 ↔ (x : (CliffordAlgebra Q)ˣ) ∈ normOnePinGroup Q := by
  rw [mem_normOnePinGroup_iff, ← hQ.algebraMap_cliffordGroupNorm, and_iff_right x.property,
    ← map_one (algebraMap R (CliffordAlgebra Q)),
    hQ.algebraMap_cliffordAlgebra_injective.eq_iff, Units.val_eq_one]

/-- **The Clifford norm** `ν : GSpin(Q) →* Rˣ` of a nondegenerate form, `ν(g) = reverse(g) g`. -/
noncomputable def specialCliffordGroupNorm (hQ : IsDiscrNondegenerate Q) :
    CliffordAlgebra.specialCliffordGroup Q →* Rˣ :=
  hQ.cliffordGroupNorm.comp (Subgroup.inclusion (specialCliffordGroup_le_cliffordGroup Q))

/-- The Clifford norm on `GSpin(Q)` is the restriction of the Clifford norm on `GPin(Q)`. -/
theorem cliffordGroupNorm_inclusion (hQ : IsDiscrNondegenerate Q)
    (x : CliffordAlgebra.specialCliffordGroup Q) :
    hQ.cliffordGroupNorm (Subgroup.inclusion (specialCliffordGroup_le_cliffordGroup Q) x) =
      hQ.specialCliffordGroupNorm x := by
  rw [specialCliffordGroupNorm, MonoidHom.comp_apply]

/-- The Clifford norm of `g ∈ GSpin(Q)`, as a scalar of the Clifford algebra, is `reverse(g) g`. -/
theorem algebraMap_specialCliffordGroupNorm (hQ : IsDiscrNondegenerate Q)
    (x : CliffordAlgebra.specialCliffordGroup Q) :
    algebraMap R (CliffordAlgebra Q) (hQ.specialCliffordGroupNorm x) =
      reverse ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (x : (CliffordAlgebra Q)ˣ) := by
  rw [← cliffordGroupNorm_inclusion, algebraMap_cliffordGroupNorm, Subgroup.coe_inclusion,
    star_mul_self_eq_reverse_mul_self_of_mem_even
      (mem_specialCliffordGroup_iff.mp x.property).2]

/-- **The kernel of the Clifford norm on `GSpin(Q)` is `Spin(Q)`.** -/
theorem specialCliffordGroupNorm_eq_one_iff (hQ : IsDiscrNondegenerate Q)
    (x : CliffordAlgebra.specialCliffordGroup Q) :
    hQ.specialCliffordGroupNorm x = 1 ↔ (x : (CliffordAlgebra Q)ˣ) ∈ normOneSpinGroup Q := by
  rw [mem_normOneSpinGroup_iff, ← hQ.algebraMap_specialCliffordGroupNorm,
    and_iff_right x.property, ← map_one (algebraMap R (CliffordAlgebra Q)),
    hQ.algebraMap_cliffordAlgebra_injective.eq_iff, Units.val_eq_one]

/-- **The Clifford norm of a scalar is its square**: `ν(c) = c²`. -/
@[simp]
theorem specialCliffordGroupNorm_scalarSpecialCliffordGroup (hQ : IsDiscrNondegenerate Q)
    (c : Rˣ) : hQ.specialCliffordGroupNorm (scalarSpecialCliffordGroup Q c) = c ^ 2 := by
  refine Units.ext (hQ.algebraMap_cliffordAlgebra_injective ?_)
  rw [algebraMap_specialCliffordGroupNorm, ← coe_specialCliffordGroupNorm,
    CliffordAlgebra.specialCliffordGroupNorm_scalarSpecialCliffordGroup, Units.val_pow_eq_pow_val]

/-! ### The kernel of the vector action -/

/-- **An element of `GSpin(Q)` acts trivially on the vectors exactly when it is a scalar**, for a
nondegenerate form of any rank. -/
theorem cliffordGroupToOrthogonal_eq_one_iff_of_mem_even (hQ : IsDiscrNondegenerate Q)
    (hι : Function.Injective (ι Q)) (hinj : Function.Injective (algebraMap R (CliffordAlgebra Q)))
    {x : CliffordAlgebra.cliffordGroup Q}
    (hx : ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q) :
    cliffordGroupToOrthogonal Q hι hinj x = 1 ↔
      ∃ c : Rˣ, Units.map (algebraMap R (CliffordAlgebra Q) : R →* CliffordAlgebra Q) c = x := by
  rw [cliffordGroupToOrthogonal_eq_one_iff_forall]
  refine ⟨fun h ↦ hQ.exists_unitsMap_algebraMap_eq hx fun v ↦ ?_, ?_⟩
  · have := h v
    rwa [involute_eq_of_mem_even hx] at this
  · rintro ⟨c, hc⟩ v
    rw [involute_eq_of_mem_even hx, ← hc]
    exact Algebra.commutes _ _

/-- **An element of `GPin(Q)` acts trivially on the vectors exactly when it is a scalar**, for a
nondegenerate form, when the rank is even or `2` is invertible. -/
theorem cliffordGroupToOrthogonal_eq_one_iff (hQ : IsDiscrNondegenerate Q)
    (h2 : Even (Module.finrank R M) ∨ IsUnit (2 : R))
    (hι : Function.Injective (ι Q)) (hinj : Function.Injective (algebraMap R (CliffordAlgebra Q)))
    {x : CliffordAlgebra.cliffordGroup Q} :
    cliffordGroupToOrthogonal Q hι hinj x = 1 ↔
      ∃ c : Rˣ, Units.map (algebraMap R (CliffordAlgebra Q) : R →* CliffordAlgebra Q) c = x := by
  have heven (h : ∃ r, ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap R _ r) :
      ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q := by
    obtain ⟨r, hr⟩ := h
    rw [hr]
    exact Subalgebra.algebraMap_mem _ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (hQ.cliffordGroupToOrthogonal_eq_one_iff_of_mem_even hι hinj (heven ?_)).mp h
    exact hQ.exists_eq_algebraMap_of_involute_mul_ι h2
      ((cliffordGroupToOrthogonal_eq_one_iff_forall hι hinj).mp h)
  · refine (hQ.cliffordGroupToOrthogonal_eq_one_iff_of_mem_even hι hinj (heven ?_)).mpr h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [← hc, Units.coe_map, MonoidHom.coe_ofClass]⟩

end QuadraticForm.IsDiscrNondegenerate

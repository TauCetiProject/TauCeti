/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.Algebra.Module.ProjectiveLattice.Quotient
public import TauCeti.RingTheory.FittingIdeal.Basic

import TauCeti.Algebra.Regular.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# The determinant of a lattice contained in the standard lattice

Let `B → K` be an injective map of commutative rings and `Λ` a finite projective `B`-lattice in
`K^ι` contained in the standard lattice `B^ι`. The determinants of the families of `#ι` vectors of
`Λ` generate an ideal of `B`, the ideal of maximal minors of `Λ ⊆ B^ι`; it is the zeroth Fitting
ideal of `B^ι ⧸ Λ`. The lattice *has determinant `d`* when this ideal is `(d)`
(`TauCeti.ProjectiveLattice.HasDeterminant`).

For a lattice `g • B^ι` with `g ∈ GL ι K`, this says that `g` has entries in `B` and that its
determinant is `d` up to a unit of `B`, so for `d = π ^ N` it says that `g` lies in the determinant
locus `Matrix.detLocus ι π N`. The definition makes sense for lattices that are not free and is
stable under base change. For `B = W(k)` the Witt vectors of a perfect field and `d = p ^ N` it says
that `W(k)^ι ⧸ Λ` has length `N`, so these are the points of the bounded piece of type
`(N, 0, …, 0)` of the Witt vector affine Grassmannian.

## Main definitions

* `TauCeti.ProjectiveLattice.integral`: the vectors of `B^ι` whose image in `K^ι` lies in `Λ`.
* `TauCeti.ProjectiveLattice.toPi`: the inclusion `Λ → B^ι` of a lattice contained in the standard
  lattice.
* `TauCeti.ProjectiveLattice.quotientIntegralEquiv`: the quotient of `B^ι` by the integral vectors
  of `Λ` is the quotient of the standard lattice by `Λ`.
* `TauCeti.ProjectiveLattice.HasDeterminant d`: `Λ ⊆ B^ι`, and the maximal minors of `Λ` generate
  the ideal `(d)`.

## Main results

* `TauCeti.ProjectiveLattice.hasDeterminant_iff_fittingIdeal`: the ideal of maximal minors is the
  zeroth Fitting ideal of `B^ι ⧸ Λ`.
* `TauCeti.ProjectiveLattice.hasDeterminant_GL_smul_standard_iff`: `g • B^ι` has determinant `d`
  exactly when `g` is the image of a matrix over `B` with determinant associated to `d`.
* `TauCeti.ProjectiveLattice.HasDeterminant.eq_of_le`: nested lattices of the same determinant are
  equal.
* `TauCeti.ProjectiveLattice.HasDeterminant.isBoundedBy`: a lattice of determinant `d` is bounded
  by `d`.
* `TauCeti.ProjectiveLattice.HasDeterminant.baseChange`: base change preserves determinants.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti.ProjectiveLattice

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] {ι : Type*}

section Integral

/-- The integral vectors of a lattice `Λ` in `K^ι`: the vectors of `B^ι` whose image in `K^ι` lies
in `Λ`. -/
def integral (Λ : ProjectiveLattice B K (ι → K)) : Submodule B (ι → B) :=
  Λ.toSubmodule.comap ((Algebra.linearMap B K).compLeft ι)

@[simp]
theorem mem_integral {Λ : ProjectiveLattice B K (ι → K)} {v : ι → B} :
    v ∈ Λ.integral ↔ algebraMap B K ∘ v ∈ Λ :=
  Iff.rfl

variable [Finite ι] [FaithfulSMul B K]

/-- A lattice contained in the standard lattice is the image of its integral vectors. -/
theorem map_integral {Λ : ProjectiveLattice B K (ι → K)} (h : Λ ≤ standard B K ι) :
    Λ.integral.map ((Algebra.linearMap B K).compLeft ι) = Λ.toSubmodule :=
  Submodule.map_comap_eq_of_le (toSubmodule_standard (B := B) (K := K) (ι := ι) ▸
    toSubmodule_le_toSubmodule.mpr h)

/-- The inclusion `Λ → B^ι` of a lattice contained in the standard lattice: the vector of `B^ι`
whose image in `K^ι` is the given vector of `Λ`. -/
noncomputable def toPi (Λ : ProjectiveLattice B K (ι → K)) (h : Λ ≤ standard B K ι) :
    Λ.toSubmodule →ₗ[B] ι → B :=
  (LinearEquiv.ofInjective ((Algebra.linearMap B K).compLeft ι)
      (FaithfulSMul.algebraMap_injective B K).comp_left).symm.toLinearMap ∘ₗ
    Submodule.inclusion (toSubmodule_standard (B := B) (K := K) (ι := ι) ▸
      toSubmodule_le_toSubmodule.mpr h)

@[simp]
theorem algebraMap_comp_toPi {Λ : ProjectiveLattice B K (ι → K)} (h : Λ ≤ standard B K ι)
    (x : Λ.toSubmodule) : algebraMap B K ∘ Λ.toPi h x = x :=
  LinearEquiv.ofInjective_symm_apply (f := (Algebra.linearMap B K).compLeft ι)
    (h := (FaithfulSMul.algebraMap_injective B K).comp_left) _

/-- The integral coordinates of the image of `v ∈ B^ι` are `v`. -/
theorem toPi_eq {Λ : ProjectiveLattice B K (ι → K)} (h : Λ ≤ standard B K ι) {x : Λ.toSubmodule}
    {v : ι → B} (hx : (x : ι → K) = algebraMap B K ∘ v) : Λ.toPi h x = v :=
  (FaithfulSMul.algebraMap_injective B K).comp_left ((algebraMap_comp_toPi h x).trans hx)

/-- The inclusion `Λ → B^ι` takes values in the integral vectors of `Λ`. -/
theorem toPi_mem_integral {Λ : ProjectiveLattice B K (ι → K)} (h : Λ ≤ standard B K ι)
    (x : Λ.toSubmodule) : Λ.toPi h x ∈ Λ.integral := by
  rw [mem_integral, algebraMap_comp_toPi]
  exact x.property

/-- The range of the inclusion `Λ → B^ι` consists of the integral vectors of `Λ`. -/
@[simp]
theorem range_toPi {Λ : ProjectiveLattice B K (ι → K)} (h : Λ ≤ standard B K ι) :
    LinearMap.range (Λ.toPi h) = Λ.integral :=
  le_antisymm (LinearMap.range_le_iff_comap.mpr <| Submodule.eq_top_iff'.mpr (toPi_mem_integral h))
    fun _ hv ↦ ⟨⟨_, mem_integral.mp hv⟩, toPi_eq h rfl⟩

/-- The quotient of `B^ι` by the integral vectors of `Λ` is the quotient of the standard lattice by
`Λ`, through the isomorphism of `B^ι` with the standard lattice. -/
noncomputable def quotientIntegralEquiv (Λ : ProjectiveLattice B K (ι → K)) :
    ((ι → B) ⧸ Λ.integral) ≃ₗ[B] RelQuotient (standard B K ι) Λ :=
  Submodule.Quotient.equiv _ _ (standardEquiv B K ι) <| by
    ext x
    obtain ⟨v, rfl⟩ := (standardEquiv B K ι).surjective x
    simp [Submodule.mem_map_equiv, mem_integral, Function.comp_def]

@[simp]
theorem quotientIntegralEquiv_mk (Λ : ProjectiveLattice B K (ι → K)) (v : ι → B) :
    Λ.quotientIntegralEquiv (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (standardEquiv B K ι v) :=
  (rfl)

end Integral

variable [Fintype ι] [FaithfulSMul B K]

/-- A lattice `Λ` in `K^ι` *has determinant* `d : B` if it is contained in the standard lattice
`B^ι` and the determinants of the families of `#ι` vectors of `Λ` generate the ideal `(d)`. This
ideal is the zeroth Fitting ideal of `B^ι ⧸ Λ`
(`TauCeti.ProjectiveLattice.hasDeterminant_iff_fittingIdeal`). Only the ideal `(d)` matters, so `d`
is relevant up to units. -/
def HasDeterminant (d : B) (Λ : ProjectiveLattice B K (ι → K)) : Prop :=
  Λ ≤ standard B K ι ∧ Λ.integral.minorsIdeal (Fintype.card ι) = Ideal.span {d}

variable {d : B} {Λ : ProjectiveLattice B K (ι → K)}

theorem hasDeterminant_iff : Λ.HasDeterminant d ↔
    Λ ≤ standard B K ι ∧ Λ.integral.minorsIdeal (Fintype.card ι) = Ideal.span {d} :=
  Iff.rfl

theorem HasDeterminant.le_standard (h : Λ.HasDeterminant d) : Λ ≤ standard B K ι :=
  h.1

/-- A lattice contained in the standard lattice has determinant `d` exactly when the zeroth Fitting
ideal of `B^ι ⧸ Λ` is `(d)`. -/
theorem hasDeterminant_iff_fittingIdeal : Λ.HasDeterminant d ↔
    Λ ≤ standard B K ι ∧ fittingIdeal B ((ι → B) ⧸ Λ.integral) 0 = Ideal.span {d} := by
  rcases subsingleton_or_nontrivial B with _ | _
  · simp [hasDeterminant_iff, eq_iff_true_of_subsingleton]
  rw [hasDeterminant_iff, fittingIdeal_eq_minorsIdeal_ker Λ.integral.mkQ_surjective,
    Submodule.ker_mkQ, Module.finrank_fintype_fun_eq_card, Nat.sub_zero]

/-- If `Λ` has determinant `d`, then `d • B^ι` is contained in `Λ`. -/
theorem HasDeterminant.smul_mem_integral (h : Λ.HasDeterminant d) (v : ι → B) :
    d • v ∈ Λ.integral := by
  have hd : d ∈ Module.annihilator B ((ι → B) ⧸ Λ.integral) :=
    fittingIdeal_zero_le_annihilator <|
      (hasDeterminant_iff_fittingIdeal.mp h).2 ▸ Ideal.mem_span_singleton_self d
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact Module.mem_annihilator.mp hd _

/-- A lattice of determinant `d` is bounded by `d`. -/
theorem HasDeterminant.isBoundedBy (h : Λ.HasDeterminant d) : Λ.IsBoundedBy d := by
  refine isBoundedBy_iff.mpr ⟨fun v hv ↦ ?_, fun v hv ↦ SMulMemClass.smul_mem d (h.le_standard hv)⟩
  choose w hw using mem_standard.mp hv
  obtain rfl : algebraMap B K ∘ w = v := funext hw
  have := mem_integral.mp (h.smul_mem_integral w)
  convert this using 1
  ext i
  simp [Algebra.smul_def]

/-- The determinant of a lattice only matters up to units. -/
theorem HasDeterminant.of_associated (h : Λ.HasDeterminant d) {d' : B} (hd : Associated d d') :
    Λ.HasDeterminant d' := by
  obtain ⟨u, rfl⟩ := hd
  exact ⟨h.1, h.2.trans (Ideal.span_singleton_mul_right_unit u.isUnit d).symm⟩

/-- The determinant of a lattice is invertible in `K`, since the lattice spans `K^ι`. -/
theorem HasDeterminant.isUnit_algebraMap (h : Λ.HasDeterminant d) : IsUnit (algebraMap B K d) := by
  have hs : Submodule.span K ((Algebra.linearMap B K).compLeft ι '' Λ.integral) = ⊤ := by
    rw [← Submodule.map_coe, map_integral h.le_standard, coe_toSubmodule, span_coe_eq_top]
  rw [← Ideal.span_singleton_eq_top, ← Set.image_singleton, ← Ideal.map_span, ← h.2,
    ← (IsBaseChange.finitePow ι (IsBaseChange.linearMap B K)).minorsIdeal_span_image, hs]
  nontriviality K
  exact Submodule.minorsIdeal_top_eq_top_of_le_finrank (Module.finrank_fintype_fun_eq_card K).ge

/-- **Nested lattices of the same determinant are equal.** If `Λ ⊆ Λ'` and both lattices have
determinant `d`, they agree. -/
theorem HasDeterminant.eq_of_le {Λ' : ProjectiveLattice B K (ι → K)} (h : Λ.HasDeterminant d)
    (h' : Λ'.HasDeterminant d) (hle : Λ ≤ Λ') : Λ = Λ' := by
  rcases subsingleton_or_nontrivial B with _ | _
  · have := Module.subsingleton B K
    exact Subsingleton.elim _ _
  refine le_antisymm hle fun x hx ↦ ?_
  choose v hv using mem_standard.mp (h'.le_standard hx)
  obtain rfl : algebraMap B K ∘ v = x := funext hv
  -- By Cramer's rule `d • v` lies in `d • Λ`, and `d` is a nonzerodivisor.
  have hdv : d • v ∈ Ideal.span {d} • Λ.integral := by
    have := Submodule.minorsIdeal_finrank_smul_le
      (show Λ.integral ≤ Λ'.integral from fun _ hw ↦ hle hw)
    rw [Module.finrank_fintype_fun_eq_card, h.2, h'.2] at this
    exact this (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self d) hx)
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hdv
  obtain ⟨w, hw, hwv⟩ := hdv
  have hd : d ∈ nonZeroDivisors B := mem_nonZeroDivisors_of_injective
    (FaithfulSMul.algebraMap_injective B K) h.isUnit_algebraMap.mem_nonZeroDivisors
  obtain rfl : w = v := funext fun i ↦ (mul_cancel_left_mem_nonZeroDivisors hd).mp (congrFun hwv i)
  exact hw

section GeneralLinearGroup

variable [DecidableEq ι] {A : Matrix ι ι B} {g : GL ι K}

/-- If `g ∈ GL ι K` is the image of a matrix `A` over `B`, the integral vectors of `g • B^ι` are the
column span of `A`. -/
theorem integral_GL_smul_standard (hA : A.map (algebraMap B K) = g) :
    (g • standard B K ι).integral = LinearMap.range A.mulVecLin := by
  have hinj : Function.Injective ((Algebra.linearMap B K).compLeft ι) :=
    (FaithfulSMul.algebraMap_injective B K).comp_left
  have hcomp : ((g : Matrix ι ι K).mulVecLin.restrictScalars B) ∘ₗ
      (Algebra.linearMap B K).compLeft ι = (Algebra.linearMap B K).compLeft ι ∘ₗ A.mulVecLin := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : (Algebra.linearMap B K).compLeft ι v = algebraMap B K ∘ v := funext fun j ↦ by simp
    ext i
    simp [← hA, hv, RingHom.map_mulVec]
  rw [integral, toSubmodule_GL_smul, toSubmodule_standard, ← LinearMap.range_comp, hcomp,
    LinearMap.range_comp, Submodule.comap_map_eq_of_injective hinj]

/-- **The determinant of a free lattice.** For `g : GL ι K`, the lattice `g • B^ι` has determinant
`d` exactly when `g` is the image of a matrix over `B` whose determinant is associated to `d`. -/
theorem hasDeterminant_GL_smul_standard_iff : (g • standard B K ι).HasDeterminant d ↔
    ∃ A : Matrix ι ι B, A.map (algebraMap B K) = g ∧ Associated d A.det := by
  -- If `g` is the image of `A`, the ideal of maximal minors is `(det A)`.
  have key {A : Matrix ι ι B} (hA : A.map (algebraMap B K) = g) :
      (g • standard B K ι).integral.minorsIdeal (Fintype.card ι) = Ideal.span {A.det} := by
    rcases subsingleton_or_nontrivial B with _ | _
    · exact Subsingleton.elim _ _
    rw [integral_GL_smul_standard hA, ← Module.finrank_fintype_fun_eq_card B,
      LinearMap.minorsIdeal_range_finrank_eq_span_det, det_mulVecLin]
  constructor
  · rintro ⟨hle, hd⟩
    obtain ⟨A, hA⟩ := smul_standard_le_standard_iff.mp hle
    refine ⟨A, hA, ?_⟩
    rw [key hA] at hd
    have hdet : A.det ∈ nonZeroDivisors B := det_mem_nonZeroDivisors_of_isUnit_map
      (FaithfulSMul.algebraMap_injective B K) (hA ▸ g.isUnit)
    exact ((isRegular_iff_mem_nonZeroDivisors.mpr hdet).left.associated_of_dvd_dvd
      (Ideal.span_singleton_le_span_singleton.mp hd.ge)
      (Ideal.span_singleton_le_span_singleton.mp hd.le)).symm
  · rintro ⟨A, hA, u, hu⟩
    refine ⟨smul_standard_le_standard_iff.mpr ⟨A, hA⟩, ?_⟩
    rw [key hA, ← hu, Ideal.span_singleton_mul_right_unit u.isUnit]

end GeneralLinearGroup

section BaseChange

variable {B' K' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K'] [Algebra B B'] [Algebra K K']
  [Algebra B K'] [IsScalarTower B K K'] [IsScalarTower B B' K']
  (S : Submonoid B) [IsLocalization S K] [IsLocalization (Algebra.algebraMapSubmonoid B' S) K']
  [FaithfulSMul B' K']

omit [Fintype ι] in
/-- The integral vectors of the base change of a lattice `Λ ⊆ B^ι` are spanned by the images of the
integral vectors of `Λ`. -/
theorem integral_baseChange [Finite ι] (h : Λ ≤ standard B K ι) :
    (Λ.baseChange B' S (.finitePow ι (.linearMap K K'))).integral =
      Submodule.span B' ((Algebra.linearMap B B').compLeft ι '' Λ.integral) := by
  have hinj : Function.Injective ((Algebra.linearMap B' K').compLeft ι) :=
    (FaithfulSMul.algebraMap_injective B' K').comp_left
  rw [integral, toSubmodule_baseChange, ← Submodule.comap_map_eq_of_injective hinj
    (Submodule.span B' _), Submodule.map_span]
  congr 2
  rw [← coe_toSubmodule, ← map_integral h, Submodule.map_coe, Set.image_image, Set.image_image]
  refine Set.image_congr fun v _ ↦ funext fun i ↦ ?_
  simp [← IsScalarTower.algebraMap_apply]

/-- Base change preserves determinants: if `Λ` has determinant `d`, its base change along `B → B'`
has determinant the image of `d`. -/
theorem HasDeterminant.baseChange (h : Λ.HasDeterminant d) :
    (Λ.baseChange B' S (.finitePow ι (.linearMap K K'))).HasDeterminant (algebraMap B B' d) := by
  refine ⟨?_, ?_⟩
  · rw [← baseChange_standard (K := K) S ι, ← toSubmodule_le_toSubmodule, toSubmodule_baseChange,
      toSubmodule_baseChange]
    exact Submodule.span_mono (Set.image_mono h.1)
  · rw [integral_baseChange S h.1, (IsBaseChange.finitePow ι
      (IsBaseChange.linearMap B B')).minorsIdeal_span_image, h.2, Ideal.map_span,
      Set.image_singleton]

end BaseChange

/-- Base change of lattices in `B[1/n]^ι` along a ring map `f : B →+* B'` preserves determinants: if
`Λ` has determinant `d`, its base change has determinant `f d`. -/
theorem HasDeterminant.awayNatCastBaseChange {B' : Type*} [CommRing B'] {n : ℕ} (f : B →+* B')
    [FaithfulSMul B (Localization.Away (n : B))] [FaithfulSMul B' (Localization.Away (n : B'))]
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ.HasDeterminant d) : (Λ.awayNatCastBaseChange f).HasDeterminant (f d) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  rw [awayNatCastBaseChange_eq_baseChange]
  simpa only [RingHom.algebraMap_toAlgebra] using h.baseChange (B' := B') _

end TauCeti.ProjectiveLattice

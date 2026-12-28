/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel

import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.MulAdjoin
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Scalar extension of the kernels of the skew derivatives

Let `f_R` be Lusztig's half algebra over a commutative ring `R` at parameters `χ`, and let `f_S` be
the half algebra over an `R`-algebra `S` at the images of `χ`. An algebra map `f_R → f_S` which
preserves the generators commutes with the skew derivatives `Rᵢ` and `Lᵢ`, so it induces maps of
their kernels. The image of `ker Rᵢ` over `R` spans `ker Rᵢ` over `S`, and the same holds for
`ker Lᵢ`.

The kernel of `Rᵢ` is a direct summand of `f_R`. Consequently, if `f_S` is the scalar extension of
`f_R`, then the kernel of `Rᵢ` on `f_S` is the scalar extension of the kernel of `Rᵢ` on `f_R`. The
same holds for `ker Lᵢ`.

## Main definitions and results

* `map_mem_halfRemoveRightKer`, `map_mem_halfRemoveKer`: an algebra map `f_R → f_S` which preserves
  the generators maps the kernels over `R` into the kernels over `S`.
* `halfRemoveRightKerMap`, `halfRemoveKerMap`: the maps of kernels induced by an algebra map
  `f_R → f_S` which preserves the generators.
* `map_halfRemoveRightKer`, `map_halfRemoveKer`: the image of the kernel over `R` is the
  intersection of the kernel over `S` with the image of `f_R`.
* `toSubmodule_halfRemoveRightKer_eq_span_image`, `toSubmodule_halfRemoveKer_eq_span_image`: the
  kernel over `S` is the `S`-span of the image of the kernel over `R`.
* `isBaseChange_halfRemoveRightKerMap`, `isBaseChange_halfRemoveKerMap`: these maps are scalar
  extensions when `f_R → f_S` is.
-/

public section

noncomputable section

namespace TauCeti

variable {R S I : Type*} [CommRing R] [CommRing S] [Algebra R S] [DecidableEq I]
  {χ : I → I → R} {hχ : ∀ i j, χ i j = χ j i} {χ' : I → I → S} {hχ' : ∀ i j, χ' i j = χ' j i}
  {ρ : Half χ hχ →ₐ[R] Half χ' hχ'} (hχχ' : ∀ i j, χ' i j = algebraMap R S (χ i j))
  (hρ : ∀ i, ρ (halfGenerator χ hχ i) = halfGenerator χ' hχ' i)

include hχχ' hρ in
/-- An algebra map `f_R → f_S` of half algebras which preserves the generators maps the kernel of
`Rᵢ` into the kernel of `Rᵢ`, when the parameters of `f_S` are the images of those of `f_R`. -/
theorem map_mem_halfRemoveRightKer {i : I} {x : Half χ hχ} (hx : x ∈ halfRemoveRightKer χ hχ i) :
    ρ x ∈ halfRemoveRightKer χ' hχ' i := by
  rw [mem_halfRemoveRightKer, halfRemoveRight_map_of_generator hχχ' hρ,
    mem_halfRemoveRightKer.1 hx, map_zero]

include hχχ' hρ in
/-- An algebra map `f_R → f_S` of half algebras which preserves the generators maps the kernel of
`Lᵢ` into the kernel of `Lᵢ`, when the parameters of `f_S` are the images of those of `f_R`. -/
theorem map_mem_halfRemoveKer {i : I} {x : Half χ hχ} (hx : x ∈ halfRemoveKer χ hχ i) :
    ρ x ∈ halfRemoveKer χ' hχ' i := by
  rw [mem_halfRemoveKer, halfRemove_map_of_generator hχχ' hρ, mem_halfRemoveKer.1 hx, map_zero]

/-- The map of kernels of `Rᵢ` induced by an algebra map `f_R → f_S` of half algebras which
preserves the generators, when the parameters of `f_S` are the images of those of `f_R`. -/
def halfRemoveRightKerMap (i : I) :
    halfRemoveRightKer χ hχ i →ₐ[R] halfRemoveRightKer χ' hχ' i :=
  (ρ.comp (halfRemoveRightKer χ hχ i).val).codRestrict
    ((halfRemoveRightKer χ' hχ' i).restrictScalars R) fun x =>
      map_mem_halfRemoveRightKer hχχ' hρ x.property

@[simp]
theorem coe_halfRemoveRightKerMap (i : I) (x : halfRemoveRightKer χ hχ i) :
    (halfRemoveRightKerMap hχχ' hρ i x : Half χ' hχ') = ρ x := (rfl)

/-- The map of kernels of `Lᵢ` induced by an algebra map `f_R → f_S` of half algebras which
preserves the generators, when the parameters of `f_S` are the images of those of `f_R`. -/
def halfRemoveKerMap (i : I) : halfRemoveKer χ hχ i →ₐ[R] halfRemoveKer χ' hχ' i :=
  (ρ.comp (halfRemoveKer χ hχ i).val).codRestrict
    ((halfRemoveKer χ' hχ' i).restrictScalars R) fun x =>
      map_mem_halfRemoveKer hχχ' hρ x.property

@[simp]
theorem coe_halfRemoveKerMap (i : I) (x : halfRemoveKer χ hχ i) :
    (halfRemoveKerMap hχχ' hρ i x : Half χ' hχ') = ρ x := (rfl)

include hχχ' hρ

/-- Let the parameters over `S` be the images of the parameters over `R`. Then the image of the
kernel of `Rᵢ` over `R` under an algebra map which preserves the generators consists of the elements
of the image of the half algebra on which `Rᵢ` vanishes. -/
theorem map_halfRemoveRightKer (i : I) :
    (halfRemoveRightKer χ hχ i).map ρ =
      ρ.range ⊓ (halfRemoveRightKer χ' hχ' i).restrictScalars R := by
  ext y
  rw [Algebra.mem_inf, AlgHom.mem_range, Subalgebra.mem_restrictScalars, Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, map_mem_halfRemoveRightKer hχχ' hρ hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨a, ha, z, rfl⟩ := Submodule.exists_add_mul_eq
      ((halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i).ge (Submodule.mem_top (x := x)))
    refine ⟨a, ha, ?_⟩
    rw [map_add, map_mul, hρ] at hx ⊢
    rw [mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer
      ((add_mem_cancel_left (map_mem_halfRemoveRightKer hχχ' hρ ha)).1 hx), add_zero]

/-- Let the parameters over `S` be the images of the parameters over `R`. Then the image of the
kernel of `Lᵢ` over `R` under an algebra map which preserves the generators consists of the elements
of the image of the half algebra on which `Lᵢ` vanishes. -/
theorem map_halfRemoveKer (i : I) :
    (halfRemoveKer χ hχ i).map ρ = ρ.range ⊓ (halfRemoveKer χ' hχ' i).restrictScalars R := by
  ext y
  rw [Algebra.mem_inf, AlgHom.mem_range, Subalgebra.mem_restrictScalars, Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, map_mem_halfRemoveKer hχχ' hρ hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have hx' : ρ (halfReverse χ hχ x) ∈ (halfRemoveRightKer χ' hχ' i).restrictScalars R := by
      rw [← halfReverse_map_of_generator hρ]
      exact halfReverse_mem_halfRemoveRightKer_iff.2 hx
    obtain ⟨z, hz, hzx⟩ := Subalgebra.mem_map.1 ((map_halfRemoveRightKer hχχ' hρ i).ge
      (Algebra.mem_inf.2 ⟨ρ.mem_range_self _, hx'⟩))
    refine ⟨halfReverse χ hχ z, halfReverse_mem_halfRemoveKer_iff.2 hz, ?_⟩
    rw [← halfReverse_map_of_generator hρ, hzx, halfReverse_map_of_generator hρ,
      halfReverse_halfReverse]

/-- Let the parameters over `S` be the images of the parameters over `R`. Then the kernel of `Rᵢ`
over `S` is spanned over `S` by the image of the kernel of `Rᵢ` over `R` under an algebra map which
preserves the generators. -/
theorem toSubmodule_halfRemoveRightKer_eq_span_image (i : I) :
    Subalgebra.toSubmodule (halfRemoveRightKer χ' hχ' i) =
      Submodule.span S (ρ '' halfRemoveRightKer χ hχ i) := by
  rw [← Subalgebra.coe_map, ← Algebra.adjoin_coe_eq_span]
  let A : Subalgebra S (Half χ' hχ') := Algebra.adjoin S ((halfRemoveRightKer χ hχ i).map ρ)
  have hmem {x : Half χ hχ} (hx : x ∈ halfRemoveRightKer χ hχ i) : ρ x ∈ A :=
    Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have hskew (x : Half χ' hχ') (hx : x ∈ A) :
      halfScale χ' hχ' (χ' i) x ∈ A ∧ halfAd χ' hχ' i x ∈ A := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_coe_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      have h1 := hmem (halfScale_mem_halfRemoveRightKer (χ i) hx)
      have h2 := hmem (halfAd_mem_halfRemoveRightKer hx)
      simp only [halfAd_apply, map_sub, map_mul, hρ,
        ← halfScale_map_of_generator hρ (hχχ' i)] at h1 h2
      exact ⟨h1, by rwa [halfAd_apply]⟩
    | zero => simp only [map_zero, A.zero_mem, and_self]
    | add x y _ _ hx hy =>
      simp only [map_add]
      exact ⟨A.add_mem hx.1 hy.1, A.add_mem hx.2 hy.2⟩
    | smul s x _ hx =>
      simp only [map_smul]
      exact ⟨A.smul_mem hx.1 s, A.smul_mem hx.2 s⟩
  refine congrArg Subalgebra.toSubmodule (Eq.symm (eq_halfRemoveRightKer (A := A) ?_ ?_ ?_))
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact map_mem_halfRemoveRightKer hχχ' hρ hx
  · intro j hj
    rw [← hρ]
    exact hmem (by simp [hj.symm])
  · intro x hx
    exact ⟨_, (hskew x hx).1, by simpa only [halfAd_apply] using (hskew x hx).2⟩

/-- Let the parameters over `S` be the images of the parameters over `R`. Then the kernel of `Lᵢ`
over `S` is spanned over `S` by the image of the kernel of `Lᵢ` over `R` under an algebra map which
preserves the generators. -/
theorem toSubmodule_halfRemoveKer_eq_span_image (i : I) :
    Subalgebra.toSubmodule (halfRemoveKer χ' hχ' i) =
      Submodule.span S (ρ '' halfRemoveKer χ hχ i) := by
  have hker : halfReverse χ hχ '' halfRemoveRightKer χ hχ i = halfRemoveKer χ hχ i :=
    congrArg SetLike.coe (map_halfReverse_toSubmodule_halfRemoveRightKer χ hχ i)
  rw [← map_halfReverse_toSubmodule_halfRemoveRightKer,
    toSubmodule_halfRemoveRightKer_eq_span_image hχχ' hρ, Submodule.map_span, ← hker,
    Set.image_image, Set.image_image]
  simp only [LinearEquiv.coe_toLinearMap, halfReverse_map_of_generator hρ]

/-- Let the parameters over `S` be the images of the parameters over `R`. If the half algebra over
`S` is the scalar extension of the half algebra over `R`, then the kernel of `Rᵢ` over `S` is the
scalar extension of the kernel of `Rᵢ` over `R`. -/
theorem isBaseChange_halfRemoveRightKerMap {i : I}
    (hb : IsBaseChange S ρ.toLinearMap) :
    IsBaseChange S (halfRemoveRightKerMap hχχ' hρ i).toLinearMap := by
  refine (IsBaseChange.restrict_iff_injective_and_injOn_and_eq_span
    (P := Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i))
    (Q := Subalgebra.toSubmodule (halfRemoveRightKer χ' hχ' i))
    (f := ρ.toLinearMap) (g := (halfRemoveRightKerMap hχχ' hρ i).toLinearMap)
    fun x => coe_halfRemoveRightKerMap hχχ' hρ i x).2 ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.baseChange_eq_lTensor]
    exact Submodule.baseChange_subtype_injective_of_isComplemented _
      ⟨_, isCompl_halfRemoveRightKer_range_mulRight χ hχ i⟩
  · exact hb.liftBaseChange_bijective.1.injOn
  · exact toSubmodule_halfRemoveRightKer_eq_span_image hχχ' hρ i

/-- Let the parameters over `S` be the images of the parameters over `R`. If the half algebra over
`S` is the scalar extension of the half algebra over `R`, then the kernel of `Lᵢ` over `S` is the
scalar extension of the kernel of `Lᵢ` over `R`. -/
theorem isBaseChange_halfRemoveKerMap {i : I}
    (hb : IsBaseChange S ρ.toLinearMap) :
    IsBaseChange S (halfRemoveKerMap hχχ' hρ i).toLinearMap := by
  refine (IsBaseChange.iff_of_equiv_comm (halfRemoveRightKerEquiv χ hχ i)
    (halfRemoveRightKerEquiv χ' hχ' i) ?_).1 (isBaseChange_halfRemoveRightKerMap hχχ' hρ hb)
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp [halfReverse_map_of_generator hρ]

end TauCeti

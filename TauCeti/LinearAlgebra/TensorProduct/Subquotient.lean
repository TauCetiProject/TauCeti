/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Base change of subquotients

Let `p` and `q` be submodules of a module `M` over a commutative ring `A`. This file describes the
base change of the subquotient `p / q` (`Submodule.Subquotient`) in two cases.

* If `A' ⊗[A] p → A' ⊗[A] M` is injective for an `A`-algebra `A'`, and one of `p` and `q` contains
  the other, then `A' ⊗[A] (p / q)` is the subquotient of the `A'`-span of `p` by that of `q`.
  If `A'` is flat over `A`, this holds for all `p` and `q`.
* If an ideal `I` satisfies `I • p ≤ q`, then `(A ⧸ I) ⊗[A] (p / q)` is `p / q` itself.

## Main definitions

* `Submodule.baseChangeSubquotientMap`: the projection from the `A'`-span of `p` onto
  `A' ⊗[A] (p / q)`, if `A' ⊗[A] p → A' ⊗[A] M` is injective.
* `Submodule.baseChangeSubquotientEquiv`: the resulting equivalence of `A' ⊗[A] (p / q)` with the
  subquotient of the `A'`-span of `p` by that of `q`.
* `Submodule.baseChangeSubquotientEquivOfFlat`: the same equivalence for flat `A'` and arbitrary `p`
  and `q`.

## Main results

* `Submodule.baseChangeSubquotientMap_surjective`, `Submodule.ker_baseChangeSubquotientMap`:
  `baseChangeSubquotientMap` is surjective, and its kernel consists of the elements of the
  `A'`-span of `q` if one of `p` and `q` contains the other.
* `Submodule.mk_one_subquotient_bijective`: if `I • p ≤ q`, then `x ↦ 1 ⊗ x` identifies `p / q`
  with `(A ⧸ I) ⊗[A] (p / q)`.
-/

public section

open Function TensorProduct

namespace Submodule

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- If `I • p ≤ q`, then `x ↦ 1 ⊗ x` identifies `p / q` with its reduction modulo `I`. -/
theorem mk_one_subquotient_bijective {I : Ideal A} {p q : Submodule A M} (h : I • p ≤ q) :
    Bijective (TensorProduct.mk A (A ⧸ I) (p.Subquotient q) 1) := by
  refine TensorProduct.mk_one_bijective_of_ker_le_annihilator Ideal.Quotient.mk_surjective ?_
  rw [annihilator_subquotient, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  exact fun r hr ↦ mem_colon.2 fun x hx ↦ h (smul_mem_smul hr hx)

variable {A' : Type*} [Ring A'] [Algebra A A'] {p : Submodule A M}
  (hinj : Injective (p.subtype.lTensor A')) (q : Submodule A M)

/-- **Subquotients after base change.** If `A' ⊗[A] p → A' ⊗[A] M` is injective, the base
change `A' ⊗[A] p → A' ⊗[A] (p / q)` of the projection, read on the `A'`-span
`Submodule.baseChange A' p` of `p` through `Submodule.baseChangeEquivOfInjective`. It is
surjective (`Submodule.baseChangeSubquotientMap_surjective`). If one of `p` and `q` contains the
other, its kernel consists of the elements of the `A'`-span of `q`
(`Submodule.ker_baseChangeSubquotientMap`), so it identifies the subquotient of these spans with the
base change of `p / q` (`Submodule.baseChangeSubquotientEquiv`). -/
noncomputable def baseChangeSubquotientMap :
    p.baseChange A' →ₗ[A'] A' ⊗[A] p.Subquotient q :=
  (mkQ _).baseChange A' ∘ₗ (p.baseChangeEquivOfInjective hinj).symm.toLinearMap

/-- The base-changed projection `Submodule.baseChangeSubquotientMap` is surjective. -/
theorem baseChangeSubquotientMap_surjective : Surjective (baseChangeSubquotientMap hinj q) :=
  (LinearMap.baseChange_surjective A' (mkQ_surjective _)).comp
    (p.baseChangeEquivOfInjective hinj).symm.surjective

/-- On `A' ⊗[A] p`, the base-changed projection is `1 ⊗ mkQ`. -/
theorem baseChangeSubquotientMap_baseChangeEquivOfInjective (y : A' ⊗[A] ↥p) :
    baseChangeSubquotientMap hinj q (p.baseChangeEquivOfInjective hinj y) =
      (mkQ (q.comap p.subtype)).lTensor A' y := by
  rw [baseChangeSubquotientMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_eq_lTensor]

/-- The base-changed projection sends `r ⊗ x` to `r ⊗ [x]`. -/
@[simp]
theorem baseChangeSubquotientMap_tmul (r : A') (x : p) :
    baseChangeSubquotientMap hinj q
        ⟨r ⊗ₜ[A] (x : M), tmul_mem_baseChange_of_mem r x.property⟩ =
      r ⊗ₜ[A] Quotient.mk x := by
  have hx : p.baseChangeEquivOfInjective hinj (r ⊗ₜ x) =
      ⟨r ⊗ₜ[A] (x : M), tmul_mem_baseChange_of_mem r x.property⟩ :=
    Subtype.ext (by rw [baseChangeEquivOfInjective_apply, coe_toBaseChange_tmul])
  rw [← hx, baseChangeSubquotientMap_baseChangeEquivOfInjective, LinearMap.lTensor_tmul,
    mkQ_apply]

variable {q}

/-- If one of `p` and `q` contains the other, the kernel of the base-changed projection consists of
the elements of the `A'`-span of `q`. -/
theorem ker_baseChangeSubquotientMap (h : q ≤ p ∨ p ≤ q) :
    LinearMap.ker (baseChangeSubquotientMap hinj q) =
      (q.baseChange A').comap (p.baseChange A').subtype := by
  obtain hqp | hpq := h; swap
  · -- If `p ≤ q`, then `p / q = 0` and the span of `p` lies in that of `q`.
    have : Subsingleton (p.Subquotient q) := Subquotient.subsingleton_iff.2 hpq
    rw [comap_subtype_eq_top.2 (baseChange_mono A' hpq)]
    exact LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
  have hex := lTensor_exact A' (LinearMap.exact_iff.2 (by rw [ker_mkQ, range_inclusion]) :
    Exact (inclusion hqp) (mkQ (q.comap p.subtype))) (mkQ_surjective _)
  ext x
  obtain ⟨y, rfl⟩ := (p.baseChangeEquivOfInjective hinj).surjective x
  -- The substantive step is `hex`: the kernel of `1 ⊗ mkQ` is the image of `A' ⊗ q`.
  rw [LinearMap.mem_ker, baseChangeSubquotientMap_baseChangeEquivOfInjective, hex]
  simp only [mem_comap, subtype_apply, baseChangeEquivOfInjective_apply, toBaseChange]
  have hcomp (w : A' ⊗[A] ↥q) :
      p.subtype.lTensor A' ((inclusion hqp).lTensor A' w) = q.subtype.baseChange A' w := by
    rw [← LinearMap.lTensor_comp_apply, subtype_comp_inclusion, LinearMap.baseChange_eq_lTensor]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, (hcomp w).symm⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hinj ((hcomp w).trans hw)⟩

/-- **The base change of a subquotient.** If `A' ⊗[A] p → A' ⊗[A] M` is injective and one of `p` and
`q` contains the other, the base change `A' ⊗[A] (p / q)` is the subquotient of the `A'`-span of `p`
by the `A'`-span of `q`. It is not enough to assume injectivity: for `A = ℤ`, `A' = ℤ/2` and the
submodules `p` and `q` of `ℤ²` spanned by `(1, 0)` and `(1, 2)`, the module `A' ⊗[A] (p / q)` is
`ℤ/2`, but the spans of `p` and `q` are equal.
The inverse is induced by `Submodule.baseChangeSubquotientMap`. -/
noncomputable def baseChangeSubquotientEquiv (h : q ≤ p ∨ p ≤ q) :
    -- Fix the additive structure of the tensor product before synthesizing the nested quotient.
    letI : AddCommGroup (A' ⊗[A] M) := TensorProduct.addCommGroup
    A' ⊗[A] p.Subquotient q ≃ₗ[A'] (p.baseChange A').Subquotient (q.baseChange A') :=
  (quotEquivOfEq _ _ (ker_baseChangeSubquotientMap hinj h).symm ≪≫ₗ
    (baseChangeSubquotientMap hinj q).quotKerEquivOfSurjective
      (baseChangeSubquotientMap_surjective hinj q)).symm

/-- The inverse of `Submodule.baseChangeSubquotientEquiv` is induced by
`Submodule.baseChangeSubquotientMap`. -/
@[simp]
theorem baseChangeSubquotientEquiv_symm_mk (h : q ≤ p ∨ p ≤ q) (y : p.baseChange A') :
    (baseChangeSubquotientEquiv hinj h).symm (Quotient.mk y) =
      baseChangeSubquotientMap hinj q y := by
  rw [baseChangeSubquotientEquiv, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The equivalence `Submodule.baseChangeSubquotientEquiv` sends `r ⊗ [x]` to `[r ⊗ x]`. -/
@[simp]
theorem baseChangeSubquotientEquiv_tmul_mk (h : q ≤ p ∨ p ≤ q) (r : A') (x : p) :
    baseChangeSubquotientEquiv hinj h (r ⊗ₜ[A] Quotient.mk x) =
      Quotient.mk ⟨r ⊗ₜ[A] (x : M), tmul_mem_baseChange_of_mem r x.property⟩ := by
  rw [← LinearEquiv.eq_symm_apply, baseChangeSubquotientEquiv_symm_mk,
    baseChangeSubquotientMap_tmul]

variable (A' p q) in
/-- **The flat base change of a subquotient.** If `A'` is flat over `A`, the base change
`A' ⊗[A] (p / q)` is the subquotient of the `A'`-span of `p` by the `A'`-span of `q`, for any two
submodules `p` and `q`. For comparable `p` and `q`, `Submodule.baseChangeSubquotientEquiv` needs
only the injectivity of `A' ⊗[A] p → A' ⊗[A] M`. -/
noncomputable def baseChangeSubquotientEquivOfFlat [Module.Flat A A'] :
    letI : AddCommGroup (A' ⊗[A] M) := TensorProduct.addCommGroup
    A' ⊗[A] p.Subquotient q ≃ₗ[A'] (p.baseChange A').Subquotient (q.baseChange A') :=
  -- The subquotient depends only on `p` and `p ⊓ q`, and flat base change commutes with `⊓`.
  (quotEquivOfEq _ ((p ⊓ q).comap p.subtype) (by simp)).baseChange A A' _ _ ≪≫ₗ
    baseChangeSubquotientEquiv (Module.Flat.lTensor_preserves_injective_linearMap _
      p.injective_subtype) (.inl inf_le_left) ≪≫ₗ
    quotEquivOfEq _ _ (by simp [baseChange_inf_of_flat])

/-- The equivalence `Submodule.baseChangeSubquotientEquivOfFlat` sends `r ⊗ [x]` to `[r ⊗ x]`. -/
@[simp]
theorem baseChangeSubquotientEquivOfFlat_tmul_mk [Module.Flat A A'] (r : A') (x : p) :
    baseChangeSubquotientEquivOfFlat A' p q (r ⊗ₜ[A] Quotient.mk x) =
      Quotient.mk ⟨r ⊗ₜ[A] (x : M), tmul_mem_baseChange_of_mem r x.property⟩ := by
  rw [baseChangeSubquotientEquivOfFlat, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, quotEquivOfEq_mk, baseChangeSubquotientEquiv_tmul_mk,
    quotEquivOfEq_mk]

/-- The inverse of `Submodule.baseChangeSubquotientEquivOfFlat` is induced by
`Submodule.baseChangeSubquotientMap`. -/
@[simp]
theorem baseChangeSubquotientEquivOfFlat_symm_mk [Module.Flat A A'] (y : p.baseChange A') :
    (baseChangeSubquotientEquivOfFlat A' p q).symm (Quotient.mk y) =
      baseChangeSubquotientMap
        (Module.Flat.lTensor_preserves_injective_linearMap _ p.injective_subtype) q y := by
  obtain ⟨y, rfl⟩ := (p.baseChangeEquivOfInjective
    (Module.Flat.lTensor_preserves_injective_linearMap _ p.injective_subtype)).surjective y
  rw [LinearEquiv.symm_apply_eq]
  induction y with
  | add y z hy hz => simp only [map_add, Quotient.mk_add, hy, hz]
  | tmul r x =>
    rw [baseChangeSubquotientMap_baseChangeEquivOfInjective, LinearMap.lTensor_tmul, mkQ_apply,
      baseChangeSubquotientEquivOfFlat_tmul_mk]
    exact congrArg _ (Subtype.ext (by simp))

end Submodule

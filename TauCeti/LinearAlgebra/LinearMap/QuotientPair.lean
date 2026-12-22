/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Colon

/-!
# Comparing a module with a pair of scalar quotients

Consider two surjections from `M` to `P` and `N`, and reduce their targets modulo `a` and
`b`, respectively. The ideal `(a, b)` kills the cokernel of the resulting map to the product.
If `ab` kills `M` and each original kernel is killed by the *other* scalar, the same ideal
kills the kernel. This gives an integral form of the Chinese remainder argument even when
the scalars only become coprime after localization.
-/

public section

open scoped Pointwise

namespace LinearMap

variable {R M P N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

/-- The map to the product obtained by reducing the values of `f` modulo `aP` and
those of `g` modulo `bN`. -/
def prodQuotSMulTop (f : M →ₗ[R] P) (g : M →ₗ[R] N) (a b : R) :
    M →ₗ[R] QuotSMulTop a P × QuotSMulTop b N :=
  ((a • (⊤ : Submodule R P)).mkQ ∘ₗ f).prod ((b • (⊤ : Submodule R N)).mkQ ∘ₗ g)

@[simp]
theorem prodQuotSMulTop_apply (f : M →ₗ[R] P) (g : M →ₗ[R] N) (a b : R) (x : M) :
    f.prodQuotSMulTop g a b x =
      (Submodule.Quotient.mk (f x), Submodule.Quotient.mk (g x)) := by
  simp [prodQuotSMulTop]

variable {f : M →ₗ[R] P} {g : M →ₗ[R] N} {a b : R}

/-- For two surjections, the kernel after reduction is the intersection of the original
kernels enlarged by the corresponding scalar multiples of the source. -/
theorem ker_prodQuotSMulTop (hf : Function.Surjective f) (hg : Function.Surjective g) (a b : R) :
    ker (f.prodQuotSMulTop g a b) = (a • ⊤ ⊔ ker f) ⊓ (b • ⊤ ⊔ ker g) := by
  simp only [prodQuotSMulTop, ker_prod, ker_comp, Submodule.ker_mkQ,
    ← Submodule.ideal_span_singleton_smul, Submodule.comap_smul_top_of_surjective _ f hf,
    Submodule.comap_smul_top_of_surjective _ g hg]

/-- If `ab` kills the source and `b` kills the kernel of `f`, then `b` still kills the
kernel after reducing the target modulo `a`. -/
theorem mem_annihilator_ker_mkQ_comp_of_mul_mem (hf : Function.Surjective f)
    (hab : a * b ∈ Module.annihilator R M) (hb : b ∈ (ker f).annihilator) :
    b ∈ (ker ((a • (⊤ : Submodule R P)).mkQ ∘ₗ f)).annihilator := by
  rw [ker_comp, Submodule.ker_mkQ, ← Submodule.ideal_span_singleton_smul,
    Submodule.comap_smul_top_of_surjective _ _ hf, Submodule.annihilator_sup,
    Submodule.ideal_span_singleton_smul]
  refine ⟨Submodule.mem_annihilator.mpr ?_, hb⟩
  intro x hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [← mul_smul, mul_comm, Module.mem_annihilator.mp hab]

/-- The two scalars annihilate the comparison kernel when their product annihilates
the source and each annihilates the kernel of the opposite surjection. -/
theorem span_pair_le_annihilator_ker_prodQuotSMulTop (hf : Function.Surjective f)
    (hg : Function.Surjective g) (hab : a * b ∈ Module.annihilator R M)
    (hb : b ∈ (ker f).annihilator) (ha : a ∈ (ker g).annihilator) :
    Ideal.span {a, b} ≤ (ker (f.prodQuotSMulTop g a b)).annihilator := by
  rw [prodQuotSMulTop, ker_prod]
  exact Ideal.span_le.mpr (Set.pair_subset
    (Submodule.annihilator_mono inf_le_right
      (mem_annihilator_ker_mkQ_comp_of_mul_mem hg (mul_comm a b ▸ hab) ha))
    (Submodule.annihilator_mono inf_le_left
      (mem_annihilator_ker_mkQ_comp_of_mul_mem hf hab hb)))

/-- If the second map is surjective, multiplying any pair of classes by the first
scalar puts it in the image of the comparison map. -/
theorem smul_mem_range_prodQuotSMulTop (f : M →ₗ[R] P) {g : M →ₗ[R] N}
    (hg : Function.Surjective g) (a b : R) (x : QuotSMulTop a P) (y : QuotSMulTop b N) :
    a • (x, y) ∈ range (f.prodQuotSMulTop g a b) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨m, rfl⟩ := hg z
  have h := Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator P a)
  refine ⟨a • m, ?_⟩
  simp [Prod.smul_mk, h]

/-- Both scalars kill the comparison cokernel. No condition on the kernels is needed. -/
theorem span_pair_le_annihilator_coker_prodQuotSMulTop (hf : Function.Surjective f)
    (hg : Function.Surjective g) (a b : R) :
    Ideal.span {a, b} ≤ Module.annihilator R
      ((QuotSMulTop a P × QuotSMulTop b N) ⧸ range (f.prodQuotSMulTop g a b)) := by
  refine Ideal.span_le.mpr (Set.pair_subset
    (Submodule.mem_annihilator_quotient_iff.mpr ?_)
    (Submodule.mem_annihilator_quotient_iff.mpr ?_))
  · rintro ⟨x, y⟩
    exact f.smul_mem_range_prodQuotSMulTop hg a b x y
  · rintro ⟨x, y⟩
    obtain ⟨m, hm⟩ := g.smul_mem_range_prodQuotSMulTop hf b a y x
    exact ⟨m, by simpa using congrArg Prod.swap hm⟩

end LinearMap

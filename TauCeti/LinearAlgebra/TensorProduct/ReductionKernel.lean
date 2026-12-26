/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The kernel of reduction modulo a principal ideal

For an injection `f : M → N` and an element `r` acting injectively on `N`, the kernel of
`M/rM → N/rN` identifies with the `r`-torsion in the cokernel of `f`. If `f x = r • y`,
`LinearMap.kerLTensorQuotientEquiv` sends the class of `x` to the class of `y`.

For example, let `f` be the inclusion of two lattices over a discrete valuation ring
whose quotient has length one, and let `r` be a uniformizer. Then the kernel is a line.
Given a lift `x` of any generator of that line, adjoining `f x / r` to the smaller lattice
recovers the larger one. More generally, `LinearMap.span_eq_ker_lTensor_quotient_iff`
characterizes families of generators for the kernel by the submodule they recover.
-/

public section

open TensorProduct Submodule

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} {r : R}

private theorem one_tmul_mem_ker_lTensor_quotient_iff (x : M) :
    (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] x ∈ ker (f.lTensor (R ⧸ Ideal.span {r})) ↔
      ∃ y, r • y = f x := by
  rw [mem_ker, lTensor_tmul, one_tmul_eq_zero_iff_exists_smul_eq]

private theorem exists_kerLTensorQuotientEquiv (hf : Function.Injective f)
    (hr : IsSMulRegular N r) :
    ∃ e : ker (f.lTensor (R ⧸ Ideal.span {r})) ≃ₗ[R] torsionBy R (N ⧸ range f) r,
      ∀ (z : ker (f.lTensor (R ⧸ Ideal.span {r}))) (x : M) (y : N),
        z.val = 1 ⊗ₜ[R] x → f x = r • y → (e z).val = (range f).mkQ y := by
  -- The pairs (x, y) with f x = r • y map onto both sides, with the same kernel.
  let P := ker (f.comp (fst R M N) - (lsmul R N r).comp (snd R M N))
  have hp (p : P) : f p.val.1 = r • p.val.2 := sub_eq_zero.mp p.property
  let a : P →ₗ[R] ker (f.lTensor (R ⧸ Ideal.span {r})) :=
    ((TensorProduct.mk R (R ⧸ Ideal.span {r}) M 1).comp
      ((fst R M N).comp P.subtype)).codRestrict _ fun p ↦
        (one_tmul_mem_ker_lTensor_quotient_iff p.val.1).mpr ⟨_, (hp p).symm⟩
  let b : P →ₗ[R] torsionBy R (N ⧸ range f) r :=
    ((range f).mkQ.comp ((snd R M N).comp P.subtype)).codRestrict _ fun p ↦ by
      rw [mem_torsionBy_iff, comp_apply, comp_apply, coe_subtype, snd_apply]
      rw [← map_smul, ← hp p, mkQ_apply, Quotient.mk_eq_zero]
      exact mem_range_self _ _
  have ha : Function.Surjective a := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := exists_one_tmul_eq _ z
    rw [one_tmul_mem_ker_lTensor_quotient_iff] at hz
    obtain ⟨y, hy⟩ := hz
    exact ⟨⟨(x, y), sub_eq_zero.mpr hy.symm⟩, rfl⟩
  have hb : Function.Surjective b := by
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (range f).mkQ_surjective z
    rw [mem_torsionBy_iff, ← map_smul, mkQ_apply, Quotient.mk_eq_zero] at hz
    obtain ⟨x, hx⟩ := hz
    exact ⟨⟨(x, y), sub_eq_zero.mpr hx⟩, rfl⟩
  have hk : ker a = ker b := by
    ext p
    rw [mem_ker, mem_ker, Subtype.ext_iff, Subtype.ext_iff]
    have hap : (a p).val = (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] p.val.1 := rfl
    have hbp : (b p).val = (range f).mkQ p.val.2 := rfl
    rw [hap, hbp, Submodule.coe_zero, Submodule.coe_zero]
    rw [one_tmul_eq_zero_iff_exists_smul_eq, mkQ_apply, Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hr (show r • f x = r • p.val.2 by rw [← map_smul, hx, hp])⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, hf (by rw [map_smul, hx, hp])⟩
  refine ⟨(equivOfSurjectiveOfKerEq b a hb ha hk.symm).symm, ?_⟩
  intro z x y hz hy
  let p : P := ⟨(x, y), sub_eq_zero.mpr hy⟩
  rw [show z = a p from Subtype.ext hz, equivOfSurjectiveOfKerEq_symm_apply]
  rfl

/-- For an injection into a module on which `r` acts injectively, the kernel after
reduction modulo `r` is the `r`-torsion in the cokernel. -/
noncomputable def kerLTensorQuotientEquiv (hf : Function.Injective f) (hr : IsSMulRegular N r) :
    ker (f.lTensor (R ⧸ Ideal.span {r})) ≃ₗ[R] torsionBy R (N ⧸ range f) r :=
  (exists_kerLTensorQuotientEquiv hf hr).choose

/-- To compute the class in the cokernel, lift the kernel vector and divide its image by
`r`. The resulting class is independent of the lift. -/
theorem kerLTensorQuotientEquiv_apply (hf : Function.Injective f) (hr : IsSMulRegular N r)
    {z : ker (f.lTensor (R ⧸ Ideal.span {r}))} {x : M} {y : N}
    (hz : z.val = 1 ⊗ₜ[R] x) (hxy : f x = r • y) :
    (kerLTensorQuotientEquiv hf hr z).val = (range f).mkQ y :=
  (exists_kerLTensorQuotientEquiv hf hr).choose_spec z x y hz hxy

/-- The inverse sends the class of `y` to the reduction of a preimage of `r • y`. -/
theorem kerLTensorQuotientEquiv_symm_apply (hf : Function.Injective f) (hr : IsSMulRegular N r)
    {z : torsionBy R (N ⧸ range f) r} {x : M} {y : N}
    (hz : z.val = (range f).mkQ y) (hxy : f x = r • y) :
    ((kerLTensorQuotientEquiv hf hr).symm z).val = 1 ⊗ₜ[R] x := by
  have hx : (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] x ∈ ker (f.lTensor (R ⧸ Ideal.span {r})) :=
    (one_tmul_mem_ker_lTensor_quotient_iff x).mpr ⟨y, hxy.symm⟩
  suffices (kerLTensorQuotientEquiv hf hr).symm z = ⟨_, hx⟩ from congrArg Subtype.val this
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (hz.trans (kerLTensorQuotientEquiv_apply hf hr rfl hxy).symm)

/-- Dividing the images of lifts of generators of the reduction kernel by `r` recovers the
whole submodule of elements whose `r`-multiples lie in the range. Conversely, generators
modulo the range give generators of the reduction kernel. -/
theorem span_eq_ker_lTensor_quotient_iff (hf : Function.Injective f) (hr : IsSMulRegular N r)
    {ι : Type*} (x : ι → M) (y : ι → N) (hxy : ∀ i, f (x i) = r • y i) :
    span R (Set.range fun i ↦ (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] x i) =
        ker (f.lTensor (R ⧸ Ideal.span {r})) ↔
      range f ⊔ span R (Set.range y) = (range f).comap (lsmul R N r) := by
  let K := ker (f.lTensor (R ⧸ Ideal.span {r}))
  let e := kerLTensorQuotientEquiv hf hr
  let a := (torsionBy R (N ⧸ range f) r).subtype.comp e.toLinearMap
  have ha : Function.Injective a := (injective_subtype _).comp e.injective
  have hx (i : ι) : (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] x i ∈ K :=
    (one_tmul_mem_ker_lTensor_quotient_iff _).mpr ⟨_, (hxy i).symm⟩
  have ht : (⊤ : Submodule R K).map a = torsionBy R (N ⧸ range f) r := by
    unfold a
    rw [Submodule.map_top, range_comp, LinearEquiv.range, Submodule.map_top, range_subtype]
  have hc : (torsionBy R (N ⧸ range f) r).comap (range f).mkQ =
      (range f).comap (lsmul R N r) := by
    ext z
    rw [mem_comap, mem_torsionBy_iff, ← map_smul, mkQ_apply, Quotient.mk_eq_zero]
    rfl
  rw [← span_range_subtype_eq_top_iff K hx, ← (map_injective_of_injective ha).eq_iff,
    ht, map_span, ← Set.range_comp]
  have he : a ∘ (fun i ↦ (⟨_, hx i⟩ : K)) = (range f).mkQ ∘ y :=
    funext fun i ↦ kerLTensorQuotientEquiv_apply hf hr rfl (hxy i)
  rw [he, Set.range_comp, ← map_span,
    ← (comap_injective_of_surjective (range f).mkQ_surjective).eq_iff, hc, comap_map_mkQ]

end LinearMap

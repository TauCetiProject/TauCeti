/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Exact
import TauCeti.LinearAlgebra.Determinant.Exact.Naturality
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The determinant line of a hyperplane transverse to a vector

Let `f : W → V` be an injective linear map of finite-dimensional vector spaces whose range is a
hyperplane, `dim W + 1 = dim V`, and let `v` be a vector of `V` outside the range of `f`. Then
`a ↦ v ∧ f a` is an isomorphism of determinant lines

`det W ≃ det V`

(`TauCeti.detLineTransverseEquiv`), whose value in the exterior algebra of `V` is
`ι v * f a` (`TauCeti.coe_detLineTransverseEquiv`). Placing `v` first is the outward-normal-first
convention for boundaries: when `f` includes the tangent space of the boundary of a manifold and
`v` points outwards, this is the determinant-line form of the outward-first boundary orientation
`Orientation.transverse`. It depends on `v` only modulo the range of `f`
(`TauCeti.detLineTransverseEquiv_congr`) and linearly on it
(`TauCeti.detLineTransverseEquiv_smul`).

The isomorphism is compatible with the subspace-first isomorphism `TauCeti.detLineShortExactEquiv`
of short exact sequences: if `0 → U' → V' → W → 0` maps into `0 → U → V → W → 0` along an
inclusion `i : U' → U` of a hyperplane and a compatible `j : V' → V` over the identity of `W`, then
the image of `(v ∧ i a) ⊗ w` in `det V` is `v ∧ j` of the image of `a ⊗ w` in `det V'`
(`TauCeti.coe_detLineShortExactEquiv_rTensor_detLineTransverseEquiv`). This is how the boundary of
a fibre product, cut out of a product by a short exact sequence, is compared with the boundary of
its factors (`TauCeti.LinearAlgebra.Determinant.FiberProduct`).

The vanishing that makes the isomorphism independent of the representative of `v` is that a vector
times an element of the top exterior power `det W` is zero (`TauCeti.ι_mul_coe_detLine_eq_zero`,
for any finite free module).

## Main definitions

* `TauCeti.detLineTransverseEquiv`: the isomorphism `det W ≃ det V`, `a ↦ v ∧ f a`.

## Main results

* `TauCeti.coe_detLineTransverseEquiv`: its value in the exterior algebra.
* `TauCeti.detLineTransverseEquiv_congr`, `TauCeti.detLineTransverseEquiv_smul`: its dependence
  on `v`.
* `TauCeti.coe_detLineShortExactEquiv_rTensor_detLineTransverseEquiv`: its compatibility with
  short exact sequences.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 15
  (the outward-first orientation of the boundary of an oriented manifold).
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

/-- A vector times an element of the top exterior power `det M` of a finite free module vanishes in
the exterior algebra of `M`, since it lies in the exterior power of degree `dim M + 1`. -/
theorem ι_mul_coe_detLine_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (m : M) (a : detLine R M) :
    ExteriorAlgebra.ι R m * (a : ExteriorAlgebra R M) = 0 := by
  have hmem : ExteriorAlgebra.ι R m * (a : ExteriorAlgebra R M) ∈ ⋀[R]^(1 + finrank R M) M :=
    SetLike.GradedMul.mul_mem (ExteriorAlgebra.ι_mem_exteriorPower_one m) a.property
  exact congrArg Subtype.val
    (exteriorPower.eq_zero_of_finrank_lt _ (by omega) ⟨_, hmem⟩ : (⟨_, hmem⟩ : ⋀[R]^_ M) = 0)

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable [FiniteDimensional K W] {f : W →ₗ[K] V} {v : V}

omit [FiniteDimensional K W] in
/-- For `dim W + 1 = dim V`, the product `v ∧ f a` of a vector of `V` with the image of an element
of `det W` lies in `det V`. -/
private theorem ι_mul_map_mem_detLine (f : W →ₗ[K] V) (v : V)
    (hdim : finrank K W + 1 = finrank K V) (a : detLine K W) :
    ExteriorAlgebra.ι K v * ExteriorAlgebra.map f (a : ExteriorAlgebra K W) ∈
      ⋀[K]^(finrank K V) V := by
  rw [← hdim, add_comm]
  exact SetLike.GradedMul.mul_mem (ExteriorAlgebra.ι_mem_exteriorPower_one v)
    (f.exteriorAlgebra_map_mem_exteriorPower a.property)

/-- The linear map `a ↦ v ∧ f a` from `det W` to `det V`. -/
private def detLineTransverseMap (f : W →ₗ[K] V) (v : V) (hdim : finrank K W + 1 = finrank K V) :
    detLine K W →ₗ[K] detLine K V :=
  (LinearMap.mulLeft K (ExteriorAlgebra.ι K v) ∘ₗ (ExteriorAlgebra.map f).toLinearMap ∘ₗ
    (⋀[K]^(finrank K W) W).subtype).codRestrict _ (ι_mul_map_mem_detLine f v hdim)

/-- For injective `f` and `v` outside its range, `a ↦ v ∧ f a` is bijective: it sends
`b₁ ∧ ⋯ ∧ bₖ`, for a basis `b` of `W`, to `v ∧ f b₁ ∧ ⋯ ∧ f bₖ`, which is nonzero because these
vectors are independent, and a nonzero map between lines is bijective. -/
private theorem bijective_detLineTransverseMap (hf : Function.Injective f)
    (hv : v ∉ LinearMap.range f) (hdim : finrank K W + 1 = finrank K V) :
    Function.Bijective (detLineTransverseMap f v hdim) := by
  have hW : finrank K (detLine K W) = 1 := finrank_detLine K W
  have hV : finrank K (detLine K V) = 1 := finrank_detLine K V
  have : FiniteDimensional K (detLine K W) := Module.finite_of_finrank_eq_succ hW
  have : FiniteDimensional K (detLine K V) := Module.finite_of_finrank_eq_succ hV
  set b := Module.finBasis K W
  have hli : LinearIndependent K (Fin.cons v (f ∘ b) : Fin (finrank K W + 1) → V) := by
    refine linearIndependent_finCons.2
      ⟨b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hf), ?_⟩
    rwa [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  have hne : detLineTransverseMap f v hdim (exteriorPower.ιMulti K _ b) ≠ 0 := by
    intro h0
    have h1 : ExteriorAlgebra.ι K v * ExteriorAlgebra.map f
        ((exteriorPower.ιMulti K _ b : detLine K W) : ExteriorAlgebra K W) = 0 :=
      congrArg Subtype.val h0
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti] at h1
    refine (exteriorPower.ιMulti_ne_zero_iff _).2 hli (Subtype.ext ?_)
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
    convert h1 using 3
    · exact Fin.cons_zero _ _
    · exact Fin.tail_cons _ _
  have hs : Function.Surjective (detLineTransverseMap f v hdim) :=
    surjective_of_ne_zero_of_finrank_eq_one hV fun h0 ↦ hne (by rw [h0, LinearMap.zero_apply])
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hW.trans hV.symm)).2 hs, hs⟩

/-- **The determinant line of a hyperplane transverse to a vector.** For an injective
`f : W → V` onto a hyperplane, `dim W + 1 = dim V`, and a vector `v ∉ range f`, the isomorphism
`det W ≃ det V` sending `a` to `v ∧ f a` (`TauCeti.coe_detLineTransverseEquiv`). With `v`
pointing out of a half-space bounded by the range of `f`, this is the outward-first boundary
convention. -/
def detLineTransverseEquiv (hf : Function.Injective f) (hv : v ∉ LinearMap.range f)
    (hdim : finrank K W + 1 = finrank K V) : detLine K W ≃ₗ[K] detLine K V :=
  LinearEquiv.ofBijective (detLineTransverseMap f v hdim)
    (bijective_detLineTransverseMap hf hv hdim)

/-- `TauCeti.detLineTransverseEquiv` sends `a` to `v ∧ f a`, as elements of the exterior algebra
of `V`. -/
@[simp]
theorem coe_detLineTransverseEquiv (hf : Function.Injective f) (hv : v ∉ LinearMap.range f)
    (hdim : finrank K W + 1 = finrank K V) (a : detLine K W) :
    (detLineTransverseEquiv hf hv hdim a : ExteriorAlgebra K V) =
      ExteriorAlgebra.ι K v * ExteriorAlgebra.map f (a : ExteriorAlgebra K W) :=
  (rfl)

/-- **`TauCeti.detLineTransverseEquiv` depends on `v` only modulo the range of `f`.** -/
theorem detLineTransverseEquiv_congr (hf : Function.Injective f) (hv : v ∉ LinearMap.range f)
    {v' : V} (hv' : v' ∉ LinearMap.range f) (hvv' : v' - v ∈ LinearMap.range f)
    (hdim : finrank K W + 1 = finrank K V) :
    detLineTransverseEquiv hf hv' hdim = detLineTransverseEquiv hf hv hdim := by
  obtain ⟨w, hw⟩ := hvv'
  ext a
  -- `v' ∧ f a = v ∧ f a + f (w ∧ a)`, and `w ∧ a = 0` since `a` has top degree.
  rw [coe_detLineTransverseEquiv, coe_detLineTransverseEquiv, show v' = v + f w by rw [hw]; abel,
    map_add, add_mul, ← ExteriorAlgebra.map_apply_ι, ← map_mul, ι_mul_coe_detLine_eq_zero, map_zero,
    add_zero]

/-- **`TauCeti.detLineTransverseEquiv` is linear in `v`:** replacing `v` by `c • v` multiplies it
by `c`. -/
theorem detLineTransverseEquiv_smul (hf : Function.Injective f) (hv : v ∉ LinearMap.range f)
    {c : K} (hcv : c • v ∉ LinearMap.range f) (hdim : finrank K W + 1 = finrank K V)
    (a : detLine K W) :
    detLineTransverseEquiv hf hcv hdim a = c • detLineTransverseEquiv hf hv hdim a := by
  ext
  simp [coe_detLineTransverseEquiv]

section ShortExact

variable {U U' V' : Type*} [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K U] [FiniteDimensional K U']
  {g : U →ₗ[K] V} {h : V →ₗ[K] W} {g' : U' →ₗ[K] V'} {h' : V' →ₗ[K] W}
  (hg : Function.Injective g) (hgh : Function.Exact g h) (hh : Function.Surjective h)
  (hg' : Function.Injective g') (hgh' : Function.Exact g' h') (hh' : Function.Surjective h')

/-- **Boundaries of the subspace of a short exact sequence.** Let `0 → U' → V' → W → 0` map into
`0 → U → V → W → 0` by an injection `i : U' → U` onto a hyperplane and a map `j : V' → V`, over the
identity of `W`. For `u ∉ range i`, the subspace-first isomorphism `det U ⊗ det W ≃ det V` sends
`(u ∧ i a) ⊗ w` to `g u ∧ j` of the image of `a ⊗ w` under the isomorphism
`det U' ⊗ det W ≃ det V'`: informally, `[u][U'][W] = [u][U]`. -/
theorem coe_detLineShortExactEquiv_rTensor_detLineTransverseEquiv {i : U' →ₗ[K] U}
    {j : V' →ₗ[K] V} (hi : Function.Injective i) {u : U} (hu : u ∉ LinearMap.range i)
    (hdim : finrank K U' + 1 = finrank K U) (hgi : g ∘ₗ i = j ∘ₗ g') (hhj : h ∘ₗ j = h')
    (z : detLine K U' ⊗[K] detLine K W) :
    (detLineShortExactEquiv hg hgh hh
        (LinearEquiv.rTensor (detLine K W) (detLineTransverseEquiv hi hu hdim) z) :
        ExteriorAlgebra K V) =
      ExteriorAlgebra.ι K (g u) *
        ExteriorAlgebra.map j (detLineShortExactEquiv hg' hgh' hh' z : ExteriorAlgebra K V') := by
  -- A section `s'` of `h'` gives the section `j ∘ s'` of `h`.
  obtain ⟨s', hs'⟩ := h'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hh')
  have hs : h ∘ₗ (j ∘ₗ s') = LinearMap.id := by rw [← LinearMap.comp_assoc, hhj, hs']
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, Submodule.coe_add, hz, hz', mul_add]
  | tmul a w =>
    rw [LinearEquiv.rTensor_tmul, coe_detLineShortExactEquiv_tmul_eq_map_mul_map hg hgh hh hs,
      coe_detLineShortExactEquiv_tmul_eq_map_mul_map hg' hgh' hh' hs', coe_detLineTransverseEquiv,
      map_mul, map_mul, ExteriorAlgebra.map_apply_ι, mul_assoc]
    simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hgi]

end ShortExact

end TauCeti

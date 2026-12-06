/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Comp.Basic
public import TauCeti.LinearAlgebra.Determinant.Exact.Dual

/-!
# The composition law of determinant lines and dual maps

For linear maps `f : M → N` and `g : N → P` between vector spaces with finite-dimensional kernels
and cokernels, the determinant line of a composite splits as `det (g ∘ f) ≃ det f ⊗ det g`
(`LinearMap.detLineCompEquiv`), and the determinant line of a dual map is that of the map,
`det h^* ≃ det h` (`LinearMap.detLineDualMapEquiv`). The dual of `g ∘ f` is `f^* ∘ g^*`, so there
are two ways to identify `det (g ∘ f)^*` with `det f ⊗ det g`: through `det (g ∘ f)^* ≃ det (g ∘ f)`
and the composition law of `g ∘ f`, or through the composition law
`det (f^* ∘ g^*) ≃ det g^* ⊗ det f^*` of the dual maps, followed by `det g^* ≃ det g`,
`det f^* ≃ det f` and the exchange of the two factors. This file shows that the two agree up to
the sign

`(-1) ^ ((k_f + k_{gf}) (k_{gf} + k_g) + (c_f + c_{gf}) (c_{gf} + c_g))`,

where `k` and `c` are the dimensions of the kernels and cokernels
(`LinearMap.detLineCompEquiv_detLineDualMapEquiv`). For Fredholm operators this says that the
orientations of determinant lines of composites are compatible with transposition, up to this
explicit sign.

The kernel–cokernel sequence `0 → ker g^* → ker (f^* ∘ g^*) → ker f^* → coker g^* →
coker (f^* ∘ g^*) → coker f^* → 0` of `f^* ∘ g^*` is the dual of the kernel–cokernel sequence of
`g ∘ f`, through `ker h^* ≃ (coker h)^*` and `coker h^* ≃ (ker h)^*` for `h = g`, `g ∘ f` and `f`,
so this is `TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv_congr` for these two sequences.

## Main results

* `LinearMap.detLineCompEquiv_detLineDualMapEquiv`: the composition law of determinant lines is
  compatible with dual maps, up to the sign above.

## References

* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. **118** (2016), 203–268, arXiv:1304.6368 (dualization of
  determinant lines).
-/

public section

noncomputable section

open Module TensorProduct TauCeti

namespace LinearMap

variable {K : Type*} [Field K] {M N P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [AddCommGroup P] [Module K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P)

/-- `ker (g ∘ f)^* ≃ (coker (g ∘ f))^*`, written on `ker (f^* ∘ g^*)`, the kernel of the second
term of the kernel–cokernel sequence of `f^* ∘ g^*`. -/
private noncomputable def kerDualMapCompEquiv :
    ker (f.dualMap ∘ₗ g.dualMap) ≃ₗ[K] Dual K (P ⧸ range (g ∘ₗ f)) :=
  (g ∘ₗ f).kerDualMapEquiv

/-- `coker (g ∘ f)^* ≃ (ker (g ∘ f))^*`, written on `coker (f^* ∘ g^*)`. -/
private noncomputable def cokerDualMapCompEquiv :
    (Dual K M ⧸ range (f.dualMap ∘ₗ g.dualMap)) ≃ₗ[K] Dual K (ker (g ∘ₗ f)) :=
  (g ∘ₗ f).cokerDualMapEquiv

private theorem kerDualMapCompEquiv_apply_mk (φ : ker (f.dualMap ∘ₗ g.dualMap)) (p : P) :
    kerDualMapCompEquiv f g φ (Submodule.Quotient.mk p) = (φ : Dual K P) p :=
  kerDualMapEquiv_apply_mk (g ∘ₗ f) φ p

private theorem cokerDualMapCompEquiv_mk_apply (θ : Dual K M) (u : ker (g ∘ₗ f)) :
    cokerDualMapCompEquiv f g (Submodule.Quotient.mk θ) u = θ u :=
  cokerDualMapEquiv_mk_apply (g ∘ₗ f) θ u

variable [FiniteDimensional K (ker f)] [FiniteDimensional K (ker g)]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (P ⧸ range g)]

/-- **The composition law of determinant lines is compatible with dual maps.** For `f : M → N` and
`g : N → P` with finite-dimensional kernels and cokernels, and `z` in the determinant line of
`(g ∘ f)^* = f^* ∘ g^*` (`LinearMap.dualMap_comp_dualMap`), identifying `z` with an element of
`det f ⊗ det g` through `det (g ∘ f)^* ≃ det (g ∘ f) ≃ det f ⊗ det g` gives
`(-1) ^ ((k_f + k_{gf}) (k_{gf} + k_g) + (c_f + c_{gf}) (c_{gf} + c_g))` times the identification
through `det (f^* ∘ g^*) ≃ det g^* ⊗ det f^* ≃ det g ⊗ det f ≃ det f ⊗ det g`, where `k` and `c`
denote the dimensions of kernels and cokernels. The kernel and cokernel of `g ∘ f` are
finite-dimensional when those of `f` and `g` are; they are assumed as instances so that
`det (g ∘ f)^* ≃ det (g ∘ f)` can be stated. -/
theorem detLineCompEquiv_detLineDualMapEquiv [FiniteDimensional K (ker (g ∘ₗ f))]
    [FiniteDimensional K (P ⧸ range (g ∘ₗ f))] (z : (g ∘ₗ f).dualMap.detLine) :
    f.detLineCompEquiv g ((g ∘ₗ f).detLineDualMapEquiv z) =
      (-1 : K) ^ ((finrank K (ker f) + finrank K (ker (g ∘ₗ f))) *
            (finrank K (ker (g ∘ₗ f)) + finrank K (ker g)) +
          (finrank K (N ⧸ range f) + finrank K (P ⧸ range (g ∘ₗ f))) *
            (finrank K (P ⧸ range (g ∘ₗ f)) + finrank K (P ⧸ range g))) •
        TensorProduct.comm K _ _ (TensorProduct.congr g.detLineDualMapEquiv f.detLineDualMapEquiv
          (g.dualMap.detLineCompEquiv f.dualMap z)) := by
  have : FiniteDimensional K (Dual K M ⧸ range (f.dualMap ∘ₗ g.dualMap)) :=
    Module.Finite.quotient_range_comp g.dualMap f.dualMap
  have c₁ : (Submodule.factor (range_comp_le_range f g)).dualMap ∘ₗ
      g.kerDualMapEquiv.toLinearMap = (kerDualMapCompEquiv f g).toLinearMap ∘ₗ
        Submodule.inclusion (ker_le_ker_comp g.dualMap f.dualMap) := by
    ext φ p
    simp [kerDualMapCompEquiv_apply_mk]
  have c₂ : (f.cokerToCokerComp g).dualMap ∘ₗ (kerDualMapCompEquiv f g).toLinearMap =
      f.kerDualMapEquiv.toLinearMap ∘ₗ g.dualMap.kerCompToKer f.dualMap := by
    ext φ n
    simp [kerDualMapCompEquiv_apply_mk]
  have c₃ : (f.kerToCoker g).dualMap ∘ₗ f.kerDualMapEquiv.toLinearMap =
      g.cokerDualMapEquiv.toLinearMap ∘ₗ g.dualMap.kerToCoker f.dualMap := by
    ext φ u
    simp
  have c₄ : (f.kerCompToKer g).dualMap ∘ₗ g.cokerDualMapEquiv.toLinearMap =
      (cokerDualMapCompEquiv f g).toLinearMap ∘ₗ g.dualMap.cokerToCokerComp f.dualMap := by
    ext θ u
    simp [cokerDualMapCompEquiv_mk_apply]
  have c₅ : (Submodule.inclusion (ker_le_ker_comp f g)).dualMap ∘ₗ
      (cokerDualMapCompEquiv f g).toLinearMap = f.cokerDualMapEquiv.toLinearMap ∘ₗ
        Submodule.factor (range_comp_le_range g.dualMap f.dualMap) := by
    ext θ u
    simp [cokerDualMapCompEquiv_mk_apply]
  have key := @TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv_congr K _ (ker f)
    (ker (g ∘ₗ f)) (ker g) (N ⧸ range f) (P ⧸ range (g ∘ₗ f)) (P ⧸ range g)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Submodule.inclusion_injective (ker_le_ker_comp f g)) (f.exact_inclusion_kerCompToKer g)
    (f.exact_kerCompToKer_kerToCoker g) (f.exact_kerToCoker_cokerToCokerComp g)
    (f.exact_cokerToCokerComp_factor g) (Submodule.factor_surjective _)
    (ker g.dualMap) _ (ker f.dualMap) (Dual K N ⧸ range g.dualMap) _ (Dual K M ⧸ range f.dualMap)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Submodule.inclusion_injective _) (g.dualMap.exact_inclusion_kerCompToKer f.dualMap)
    (g.dualMap.exact_kerCompToKer_kerToCoker f.dualMap)
    (g.dualMap.exact_kerToCoker_cokerToCokerComp f.dualMap)
    (g.dualMap.exact_cokerToCokerComp_factor f.dualMap) (Submodule.factor_surjective _)
    g.kerDualMapEquiv (kerDualMapCompEquiv f g) f.kerDualMapEquiv g.cokerDualMapEquiv
    (cokerDualMapCompEquiv f g) f.cokerDualMapEquiv c₁ c₂ c₃ c₄ c₅ z
  rw [detLineCompEquiv_def, detLineDualMapEquiv_eq_detLineDualTMulDualEquiv,
    detLineCompEquiv_def g.dualMap f.dualMap]
  refine key.trans ?_
  rw [show TensorProduct.congr g.kerDualMapEquiv.detLineCongr
      g.cokerDualMapEquiv.detLineCongr.symm.dualMap ≪≫ₗ
        detLineDualTMulDualEquiv K (ker g) (P ⧸ range g) = g.detLineDualMapEquiv from
      LinearEquiv.ext fun x ↦ (g.detLineDualMapEquiv_eq_detLineDualTMulDualEquiv x).symm,
    show TensorProduct.congr f.kerDualMapEquiv.detLineCongr
      f.cokerDualMapEquiv.detLineCongr.symm.dualMap ≪≫ₗ
        detLineDualTMulDualEquiv K (ker f) (N ⧸ range f) = f.detLineDualMapEquiv from
      LinearEquiv.ext fun x ↦ (f.detLineDualMapEquiv_eq_detLineDualTMulDualEquiv x).symm]
  -- The two sides differ only in how the determinant lines `det f` and `det g` are spelled:
  -- `LinearMap.detLine` is an abbreviation for `det (ker h) ⊗ (det (coker h))^*`.
  rfl

end LinearMap

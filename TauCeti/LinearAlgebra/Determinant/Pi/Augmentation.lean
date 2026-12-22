/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Augmentation
public import TauCeti.LinearAlgebra.Determinant.Pi.Map

/-!
# Augmented maps of a finite family

Let `f i : M i → N i` be a finite family of linear maps, each augmented by finitely many linear
conditions `g i : M i → V i` with values in a finite-dimensional space. The coordinatewise map
`piMap f` is augmented by the coordinatewise conditions `piMap g`, with values in `Πᵢ V i`. The
augmented map `(piMap f).prod (piMap g)` is bijective exactly when every `(f i).prod (g i)` is
(`LinearMap.bijective_prod_piMap_iff`), and then each determinant line `det (f i)` is identified
with `det (V i)`, and `det (piMap f)` with `det (Πᵢ V i)`
(`LinearMap.detLineEquivOfBijectiveProd`).

This file shows that these identifications are compatible with the splittings of both sides over
the index set. For an enumeration `e` of the index set, the ordered splitting
`det (piMap f) ≃ ⨂ᵢ det (f i)` (`LinearMap.detLinePiMapOrderedEquiv`) followed by the
identifications of the factors is the identification of `det (piMap f)` followed by the ordered
splitting `det (Πᵢ V i) ≃ ⨂ᵢ det (V i)` (`TauCeti.detLinePiOrderedEquiv`) for the same `e`
(`LinearMap.detLineEquivOfBijectiveProd_detLinePiMapOrderedEquiv_symm_tprod`). No sign
appears: when the augmented maps are bijective the maps `f i` are onto, and both splittings list
the kernels and the spaces of conditions in the same order. For maps of even index the splitting
needs no order (`LinearMap.detLinePiMapEquiv`); this file does not state that form of the
comparison, which follows from the ordered one by rewriting with
`LinearMap.detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv`.

In Taubes's count of pseudoholomorphic curves through finitely many points, a configuration of
disjoint curves is cut out by the direct sum of the normal operators of its components, each
augmented by the evaluation at the points it carries. This is the linear algebra that splits the
orientation comparison of the configuration into those of its components.

## Main results

* `LinearMap.coe_detLineEquivOfBijectiveProd_eq_map_detLineEquivProdDual`: for one augmented map,
  the identification `det f ≃ det V` read through `det f ≃ det (ker f × (coker f)^*)`.
* `LinearMap.detLineEquivOfBijectiveProd_detLinePiMapOrderedEquiv_symm_tprod`: the identification
  `det (piMap f) ≃ det (Πᵢ V i)` splits as the tensor product of the identifications
  `det (f i) ≃ det (V i)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant line bundles).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential
  Geom. **44** (1996), 818–893 (orientations of curves through fixed points).
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

/-! ### A single augmented map through `ker f × (coker f)^*` -/

section Single

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] {f : M →ₗ[K] N} [FiniteDimensional K (ker f)] [FiniteDimensional K (N ⧸ range f)]

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {g : M →ₗ[K] V}

/-- **`LinearMap.detLineEquivOfBijectiveProd` through `ker f × (coker f)^*`.** For bijective
`f.prod g`, the identification `det f ≃ det V`, read in the exterior algebra of `V`, is the image
under `g` restricted to the kernel of `f` of the identification
`det f ≃ det (ker f × (coker f)^*)` (`LinearMap.detLineEquivProdDual`), read in the first
factor. -/
theorem coe_detLineEquivOfBijectiveProd_eq_map_detLineEquivProdDual
    (h : Function.Bijective (f.prod g)) (x : f.detLine) :
    (f.detLineEquivOfBijectiveProd g h x : ExteriorAlgebra K V) =
      ExteriorAlgebra.map (g.domRestrict (ker f) ∘ₗ fst K (ker f) (Dual K (N ⧸ range f)))
        (f.detLineEquivProdDual x : ExteriorAlgebra K (ker f × Dual K (N ⧸ range f))) := by
  rw [detLineEquivOfBijectiveProd_eq_detLineEquivOfSurjective_trans, LinearEquiv.trans_apply,
    LinearEquiv.coe_detLineCongr, ← map_fst_coe_detLineEquivProdDual (Prod.fst_surjective.comp h.2),
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  -- `LinearEquiv.ofBijective` has the underlying map `g.domRestrict (ker f)`, which `congr` sees.
  congr 2

end Single

/-! ### Coordinatewise augmented maps -/

section Pi

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {M N V : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
  (f : ∀ i, M i →ₗ[K] N i) (g : ∀ i, M i →ₗ[K] V i) [∀ i, FiniteDimensional K (ker (f i))]
  [∀ i, FiniteDimensional K (N i ⧸ range (f i))] {n : ℕ}

/-- **The identification of a coordinatewise augmented map splits.** If every augmented map
`(f i).prod (g i)` is bijective, then for every enumeration `e` of the index set, the ordered
splitting `det (piMap f) ≃ ⨂ᵢ det (f i)` (`LinearMap.detLinePiMapOrderedEquiv`) is carried by the
identifications `det (f i) ≃ det (V i)` and `det (piMap f) ≃ det (Πᵢ V i)`
(`LinearMap.detLineEquivOfBijectiveProd`) to the ordered splitting
`⨂ᵢ det (V i) ≃ det (Πᵢ V i)` (`TauCeti.detLinePiOrderedEquiv`) of the same enumeration. -/
theorem detLineEquivOfBijectiveProd_detLinePiMapOrderedEquiv_symm_tprod
    (hb : ∀ i, Function.Bijective ((f i).prod (g i))) (e : Fin n ≃ ι)
    (x : (i : ι) → (f i).detLine) :
    (piMap f).detLineEquivOfBijectiveProd (piMap g) ((bijective_prod_piMap_iff f g).2 hb)
        ((detLinePiMapOrderedEquiv f e).symm (⨂ₜ[K] i, x i)) =
      TauCeti.detLinePiOrderedEquiv K V e
        (⨂ₜ[K] i, (f i).detLineEquivOfBijectiveProd (g i) (hb i) (x i)) := by
  -- Read both sides in the exterior algebra of `Πᵢ V i`, through the spaces `ker × coker^*`.
  refine Subtype.ext ?_
  rw [coe_detLineEquivOfBijectiveProd_eq_map_detLineEquivProdDual,
    coe_detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod,
    TauCeti.coe_detLinePiOrderedEquiv_tprod]
  simp only [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
  rw [Function.comp_apply, coe_detLineEquivOfBijectiveProd_eq_map_detLineEquivProdDual,
    Function.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
  -- The two composites agree on `ker (f (e k)) × (coker (f (e k)))^*`.
  congr 2
  refine LinearMap.ext fun z ↦ funext fun i ↦ ?_
  rcases eq_or_ne i (e k) with rfl | hi
  · simp
  · simp [hi]

end Pi

end LinearMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Sobolev.GraphStep.Map
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Maps of fibres acting on Banach-valued Sobolev spaces

A continuous linear map `L : X →L[ℝ] Y` of real Banach spaces commutes with weak derivatives, so
applying it pointwise sends `W^{k,p}(Ω; X)` to `W^{k,p}(Ω; Y)` (`TauCeti.MemWkp.clm_comp`). This
file lifts that observation to the graphs `TauCeti.sobolevGraph`, which realize these spaces as
Banach spaces.

* `TauCeti.sobolevGraphMapL μ Ω p L k` is the continuous linear map between the graphs of order `k`
  that applies `L` to the function and to its highest weak derivative. It is determined by its
  effect on the underlying function (`TauCeti.sobolevGraph_value_sobolevGraphMapL`), and it is
  functorial and linear in `L`.
* `TauCeti.sobolevGraphMapEquiv μ Ω p e k` is the induced isomorphism for an isomorphism `e` of
  fibres.
* `TauCeti.sobolevGraphProdEquiv μ Ω p k` identifies the graph with fibre `X × Y` with the
  product of the graphs with fibres `X` and `Y`, by taking components.
* `TauCeti.sobolevGraphEquivRealProd μ Ω p k` identifies the graph of complex-valued functions with
  the product of two copies of the graph of real-valued functions, by taking real and imaginary
  parts. Its inverse sends `(a, b)` to `a + i b`.

Thus a Banach-valued function has weak derivatives in `Lᵖ` up to order `k` exactly when its
components have, and complex-valued Sobolev spaces reduce to real-valued ones. At the level of
functions the corresponding statements are `TauCeti.memWkp_prod_iff` and
`TauCeti.memWkp_complex_iff`.

## Implementation notes

The map of order `k` is obtained from an induction on `k` that applies `TauCeti.WeakDerivStep.mapL`
at each stage, with `L` acting on the highest field of `k`-linear maps by postcomposition. Its
existence is proved first and the map is then chosen; the characteristic lemmas are those of that
inductive construction. Since an element of the graph is determined by its value
(`TauCeti.sobolevGraph_value_injective`), the identities between these maps are proved by comparing
values.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! ### The map induced by a map of fibres -/

/-- Postcomposition with `L` on the order-zero fields: currying commutes with `L`. -/
private theorem curry0_comp (L : X →L[ℝ] Y) :
    ((continuousMultilinearCurryFin0 ℝ E Y).symm.toContinuousLinearEquiv
        : Y →L[ℝ] E [×0]→L[ℝ] Y).comp L =
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 0 => E) X Y L).comp
        ((continuousMultilinearCurryFin0 ℝ E X).symm.toContinuousLinearEquiv
          : X →L[ℝ] E [×0]→L[ℝ] X) := by
  ext x m
  simp

/-- Postcomposition with `L` commutes with uncurrying the first argument of a field of
`(n + 1)`-linear maps. -/
private theorem curryLeft_comp (L : X →L[ℝ] Y) (n : ℕ) :
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) Y).symm
        |>.toContinuousLinearEquiv : (E →L[ℝ] E [×n]→L[ℝ] Y) →L[ℝ] E [×(n + 1)]→L[ℝ] Y).comp
      (ContinuousLinearMap.compL ℝ E _ _
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => E) X Y L)) =
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (n + 1) => E) X Y L).comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X).symm
        |>.toContinuousLinearEquiv : (E →L[ℝ] E [×n]→L[ℝ] X) →L[ℝ] E [×(n + 1)]→L[ℝ] X) := by
  ext T m
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryLeftEquiv_symm_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.compContinuousMultilinearMapL_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

variable [MeasurableSpace E] [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [CompleteSpace X] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- At every order there is a continuous linear map of graphs that applies `L` to the value and,
by postcomposition, to the highest field. -/
private theorem exists_sobolevGraphMapL (L : X →L[ℝ] Y) (k : ℕ) :
    ∃ Φ : (sobolevGraph μ Ω p X k).Carrier →L[ℝ] (sobolevGraph μ Ω p Y k).Carrier,
      (sobolevGraph μ Ω p Y k).value.comp Φ =
          (L.compLpL p (μ.restrict Ω)).comp (sobolevGraph μ Ω p X k).value ∧
        (sobolevGraph μ Ω p Y k).highest.comp Φ =
          ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) X Y
            L).compLpL p (μ.restrict Ω)).comp (sobolevGraph μ Ω p X k).highest := by
  induction k with
  | zero =>
    rw [sobolevGraph_zero, sobolevGraph_zero]
    refine ⟨L.compLpL p (μ.restrict Ω), ContinuousLinearMap.ext fun f => by simp, ?_⟩
    exact ContinuousLinearMap.compLpL_comp_compLpL_eq (curry0_comp L)
  | succ k ih =>
    obtain ⟨Φ, hv, hh⟩ := ih
    rw [sobolevGraph_succ, sobolevGraph_succ]
    refine ⟨WeakDerivStep.mapL _ _ Φ _ hh, ?_, ?_⟩
    · ext1 u
      simp only [ContinuousLinearMap.comp_apply, WeakDerivStep.prevL_apply,
        WeakDerivStep.prev_mapL]
      exact DFunLike.congr_fun hv _
    · ext1 u
      simp only [ContinuousLinearMap.comp_apply, WeakDerivStep.weakFDerivL_apply,
        WeakDerivStep.weakFDeriv_mapL, ContinuousLinearMap.compLpL_compLpL, curryLeft_comp]

/-- **The map of Sobolev graphs induced by a map of fibres.** For `L : X →L[ℝ] Y`, the continuous
linear map from the graph of `W^{k,p}(Ω; X)` to that of `W^{k,p}(Ω; Y)` that applies `L` pointwise
to the function (`TauCeti.sobolevGraph_value_sobolevGraphMapL`) and to its highest weak derivative
(`TauCeti.sobolevGraph_highest_sobolevGraphMapL`). -/
def sobolevGraphMapL (L : X →L[ℝ] Y) (k : ℕ) :
    (sobolevGraph μ Ω p X k).Carrier →L[ℝ] (sobolevGraph μ Ω p Y k).Carrier :=
  (exists_sobolevGraphMapL μ Ω p L k).choose

variable {μ Ω p}

/-- The value of `sobolevGraphMapL μ Ω p L k u` is `L` applied to the value of `u`. -/
@[simp]
theorem sobolevGraph_value_sobolevGraphMapL (L : X →L[ℝ] Y) {k : ℕ}
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    (sobolevGraph μ Ω p Y k).value (sobolevGraphMapL μ Ω p L k u) =
      L.compLpL p (μ.restrict Ω) ((sobolevGraph μ Ω p X k).value u) :=
  DFunLike.congr_fun (exists_sobolevGraphMapL μ Ω p L k).choose_spec.1 u

/-- The highest field of `sobolevGraphMapL μ Ω p L k u` is that of `u` postcomposed with `L`. -/
theorem sobolevGraph_highest_sobolevGraphMapL (L : X →L[ℝ] Y) {k : ℕ}
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    (sobolevGraph μ Ω p Y k).highest (sobolevGraphMapL μ Ω p L k u) =
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) X Y L).compLpL p
        (μ.restrict Ω) ((sobolevGraph μ Ω p X k).highest u) :=
  DFunLike.congr_fun (exists_sobolevGraphMapL μ Ω p L k).choose_spec.2 u

variable [BorelSpace E]

/-- Two elements of a graph are equal when their values are. -/
private theorem sobolevGraph_ext {k : ℕ} {u w : (sobolevGraph μ Ω p X k).Carrier}
    (h : (sobolevGraph μ Ω p X k).value u = (sobolevGraph μ Ω p X k).value w) : u = w :=
  sobolevGraph_value_injective k h

/-- The identity of the fibre induces the identity of the graph. -/
@[simp]
theorem sobolevGraphMapL_id (k : ℕ) :
    sobolevGraphMapL μ Ω p (ContinuousLinearMap.id ℝ X) k = ContinuousLinearMap.id ℝ _ := by
  ext1 u
  exact sobolevGraph_ext (by simp)

/-- The map induced by a composite is the composite of the induced maps. -/
theorem sobolevGraphMapL_comp (L : Y →L[ℝ] Z) (M : X →L[ℝ] Y) (k : ℕ) :
    sobolevGraphMapL μ Ω p (L.comp M) k =
      (sobolevGraphMapL μ Ω p L k).comp (sobolevGraphMapL μ Ω p M k) := by
  ext1 u
  exact sobolevGraph_ext (by simp)

/-- The map induced by `L` followed by the map induced by `M` is the map induced by `L ∘ M`. -/
theorem sobolevGraphMapL_apply_sobolevGraphMapL (L : Y →L[ℝ] Z) (M : X →L[ℝ] Y) {k : ℕ}
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    sobolevGraphMapL μ Ω p L k (sobolevGraphMapL μ Ω p M k u) =
      sobolevGraphMapL μ Ω p (L.comp M) k u := by
  rw [sobolevGraphMapL_comp, ContinuousLinearMap.comp_apply]

/-- The zero map of fibres induces the zero map of graphs. -/
@[simp]
theorem sobolevGraphMapL_zero (k : ℕ) :
    sobolevGraphMapL μ Ω p (0 : X →L[ℝ] Y) k = 0 := by
  ext1 u
  exact sobolevGraph_ext (by simp)

/-- The induced map is additive in the map of fibres. -/
theorem sobolevGraphMapL_add (L M : X →L[ℝ] Y) (k : ℕ) :
    sobolevGraphMapL μ Ω p (L + M) k = sobolevGraphMapL μ Ω p L k + sobolevGraphMapL μ Ω p M k := by
  ext1 u
  exact sobolevGraph_ext (by simp [ContinuousLinearMap.add_compLpL])

/-- The induced map is homogeneous in the map of fibres. -/
theorem sobolevGraphMapL_smul (c : ℝ) (L : X →L[ℝ] Y) (k : ℕ) :
    sobolevGraphMapL μ Ω p (c • L) k = c • sobolevGraphMapL μ Ω p L k := by
  ext1 u
  exact sobolevGraph_ext (by simp [ContinuousLinearMap.smul_compLpL])

/-! ### Isomorphisms of fibres -/

variable (μ Ω p) in
/-- **The isomorphism of Sobolev graphs induced by an isomorphism of fibres.** For
`e : X ≃L[ℝ] Y`, the graphs of `W^{k,p}(Ω; X)` and `W^{k,p}(Ω; Y)` are isomorphic by applying `e`
pointwise. -/
def sobolevGraphMapEquiv (e : X ≃L[ℝ] Y) (k : ℕ) :
    (sobolevGraph μ Ω p X k).Carrier ≃L[ℝ] (sobolevGraph μ Ω p Y k).Carrier :=
  ContinuousLinearEquiv.ofContinuousLinearMap (sobolevGraphMapL μ Ω p (e : X →L[ℝ] Y) k)
    (sobolevGraphMapL μ Ω p (e.symm : Y →L[ℝ] X) k)
    (by rw [← sobolevGraphMapL_comp, e.coe_comp_coe_symm, sobolevGraphMapL_id])
    (by rw [← sobolevGraphMapL_comp, e.coe_symm_comp_coe, sobolevGraphMapL_id])

/-- The isomorphism induced by `e` is the map induced by `e`. -/
@[simp]
theorem sobolevGraphMapEquiv_apply (e : X ≃L[ℝ] Y) {k : ℕ} (u : (sobolevGraph μ Ω p X k).Carrier) :
    sobolevGraphMapEquiv μ Ω p e k u = sobolevGraphMapL μ Ω p (e : X →L[ℝ] Y) k u :=
  (rfl)

/-- The inverse of the isomorphism induced by `e` is induced by `e.symm`. -/
@[simp]
theorem sobolevGraphMapEquiv_symm (e : X ≃L[ℝ] Y) (k : ℕ) :
    (sobolevGraphMapEquiv μ Ω p e k).symm = sobolevGraphMapEquiv μ Ω p e.symm k :=
  (rfl)

/-! ### Products of fibres -/

variable (μ Ω p) in
/-- **The graph of a product fibre is the product of the graphs.** The graph of
`W^{k,p}(Ω; X × Y)` is isomorphic to the product of the graphs of `W^{k,p}(Ω; X)` and
`W^{k,p}(Ω; Y)`, by taking the two components; the inverse sends `(a, b)` to `(a, 0) + (0, b)`. -/
def sobolevGraphProdEquiv (k : ℕ) :
    (sobolevGraph μ Ω p (X × Y) k).Carrier ≃L[ℝ]
      (sobolevGraph μ Ω p X k).Carrier × (sobolevGraph μ Ω p Y k).Carrier :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((sobolevGraphMapL μ Ω p (ContinuousLinearMap.fst ℝ X Y) k).prod
      (sobolevGraphMapL μ Ω p (ContinuousLinearMap.snd ℝ X Y) k))
    ((sobolevGraphMapL μ Ω p (ContinuousLinearMap.inl ℝ X Y) k).coprod
      (sobolevGraphMapL μ Ω p (ContinuousLinearMap.inr ℝ X Y) k))
    (ContinuousLinearMap.ext fun ab => by simp [sobolevGraphMapL_apply_sobolevGraphMapL])
    (by
      have h : (ContinuousLinearMap.inl ℝ X Y).comp (ContinuousLinearMap.fst ℝ X Y) +
          (ContinuousLinearMap.inr ℝ X Y).comp (ContinuousLinearMap.snd ℝ X Y) =
            ContinuousLinearMap.id ℝ (X × Y) := by
        rw [ContinuousLinearMap.comp_fst_add_comp_snd, ContinuousLinearMap.coprod_inl_inr]
      refine ContinuousLinearMap.ext fun u => ?_
      simp [sobolevGraphMapL_apply_sobolevGraphMapL, ← add_apply, ← sobolevGraphMapL_add, h])

/-- The first component of `sobolevGraphProdEquiv μ Ω p k u` is induced by the first
projection. -/
@[simp]
theorem sobolevGraphProdEquiv_apply_fst {k : ℕ} (u : (sobolevGraph μ Ω p (X × Y) k).Carrier) :
    (sobolevGraphProdEquiv μ Ω p k u).1 =
      sobolevGraphMapL μ Ω p (ContinuousLinearMap.fst ℝ X Y) k u :=
  (rfl)

/-- The second component of `sobolevGraphProdEquiv μ Ω p k u` is induced by the second
projection. -/
@[simp]
theorem sobolevGraphProdEquiv_apply_snd {k : ℕ} (u : (sobolevGraph μ Ω p (X × Y) k).Carrier) :
    (sobolevGraphProdEquiv μ Ω p k u).2 =
      sobolevGraphMapL μ Ω p (ContinuousLinearMap.snd ℝ X Y) k u :=
  (rfl)

/-- The inverse of `sobolevGraphProdEquiv μ Ω p k` adds the images of the two components under
the inclusions. -/
@[simp]
theorem sobolevGraphProdEquiv_symm_apply {k : ℕ}
    (ab : (sobolevGraph μ Ω p X k).Carrier × (sobolevGraph μ Ω p Y k).Carrier) :
    (sobolevGraphProdEquiv μ Ω p k).symm ab =
      sobolevGraphMapL μ Ω p (ContinuousLinearMap.inl ℝ X Y) k ab.1 +
        sobolevGraphMapL μ Ω p (ContinuousLinearMap.inr ℝ X Y) k ab.2 :=
  (rfl)

/-! ### Real and imaginary parts -/

variable (μ Ω p) in
/-- **Complex-valued Sobolev functions are pairs of real-valued ones.** The graph of
`W^{k,p}(Ω; ℂ)` is isomorphic to the product of two copies of the graph of `W^{k,p}(Ω; ℝ)`, by
taking real and imaginary parts (`TauCeti.sobolevGraphEquivRealProd_apply_fst`,
`TauCeti.sobolevGraphEquivRealProd_apply_snd`). The inverse sends `(a, b)` to `a + i b`
(`TauCeti.sobolevGraph_value_sobolevGraphEquivRealProd_symm_apply`). -/
def sobolevGraphEquivRealProd (k : ℕ) :
    (sobolevGraph μ Ω p ℂ k).Carrier ≃L[ℝ]
      (sobolevGraph μ Ω p ℝ k).Carrier × (sobolevGraph μ Ω p ℝ k).Carrier :=
  (sobolevGraphMapEquiv μ Ω p Complex.equivRealProdCLM k).trans (sobolevGraphProdEquiv μ Ω p k)

/-- The first component of `sobolevGraphEquivRealProd μ Ω p k u` is induced by the real part. -/
@[simp]
theorem sobolevGraphEquivRealProd_apply_fst {k : ℕ} (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    (sobolevGraphEquivRealProd μ Ω p k u).1 = sobolevGraphMapL μ Ω p Complex.reCLM k u := by
  have h : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) =
      Complex.reCLM :=
    ContinuousLinearMap.ext fun z => by simp
  simp [sobolevGraphEquivRealProd, sobolevGraphMapL_apply_sobolevGraphMapL, h]

/-- The second component of `sobolevGraphEquivRealProd μ Ω p k u` is induced by the imaginary
part. -/
@[simp]
theorem sobolevGraphEquivRealProd_apply_snd {k : ℕ} (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    (sobolevGraphEquivRealProd μ Ω p k u).2 = sobolevGraphMapL μ Ω p Complex.imCLM k u := by
  have h : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) =
      Complex.imCLM :=
    ContinuousLinearMap.ext fun z => by simp
  simp [sobolevGraphEquivRealProd, sobolevGraphMapL_apply_sobolevGraphMapL, h]

/-- The inverse of `sobolevGraphEquivRealProd μ Ω p k` sends `(a, b)` to the sum of the images of
`a` under the inclusion of `ℝ` and of `b` under multiplication by `i`. -/
@[simp]
theorem sobolevGraphEquivRealProd_symm_apply {k : ℕ}
    (ab : (sobolevGraph μ Ω p ℝ k).Carrier × (sobolevGraph μ Ω p ℝ k).Carrier) :
    (sobolevGraphEquivRealProd μ Ω p k).symm ab =
      sobolevGraphMapL μ Ω p Complex.ofRealCLM k ab.1 +
        sobolevGraphMapL μ Ω p (Complex.I • Complex.ofRealCLM) k ab.2 := by
  have h₁ : (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ) = Complex.ofRealCLM :=
    ContinuousLinearMap.ext fun x => by simp [Complex.equivRealProdCLM_symm_apply]
  have h₂ : (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ) = Complex.I • Complex.ofRealCLM :=
    ContinuousLinearMap.ext fun y => by simp [Complex.equivRealProdCLM_symm_apply, mul_comm]
  simp [sobolevGraphEquivRealProd, sobolevGraphMapL_apply_sobolevGraphMapL, h₁, h₂]

/-- The value of `(sobolevGraphEquivRealProd μ Ω p k).symm (a, b)` is `a + i b`, where `a` and `b`
stand for the values of the two real-valued graph elements. -/
theorem sobolevGraph_value_sobolevGraphEquivRealProd_symm_apply {k : ℕ}
    (ab : (sobolevGraph μ Ω p ℝ k).Carrier × (sobolevGraph μ Ω p ℝ k).Carrier) :
    (sobolevGraph μ Ω p ℂ k).value ((sobolevGraphEquivRealProd μ Ω p k).symm ab) =
      Complex.ofRealCLM.compLpL p (μ.restrict Ω) ((sobolevGraph μ Ω p ℝ k).value ab.1) +
        Complex.I • Complex.ofRealCLM.compLpL p (μ.restrict Ω)
          ((sobolevGraph μ Ω p ℝ k).value ab.2) := by
  simp [ContinuousLinearMap.smul_compLpL]

end TauCeti

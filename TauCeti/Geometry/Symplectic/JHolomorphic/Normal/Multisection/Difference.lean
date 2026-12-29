/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.RootMultigraph
import TauCeti.Analysis.Complex.Wirtinger.Root.Difference
import TauCeti.Analysis.MvPolynomial.ContDiff
import TauCeti.Data.Multiset.Bind
import TauCeti.RingTheory.MvPolynomial.Symmetric.Substitution

/-!
# The differences of the points of a normal multisection

Let `V` be a line bundle over a Riemann surface with a real Cauchy–Riemann operator
`D v = ∂bar v + ν v + μ conj v`. The difference of two solutions of `D v = 0` is a solution. This
file proves the same for normal multisections of `V`
(`TauCeti.FiniteBundleAtlas.IsNormalMultisection`), whose points may collide and are not given by
sections: if `R x` are the multisets of points of a normal multisection of degree `m`, the multisets
of the `m²` differences `v - w` of points `v`, `w` of `R x` form a normal multisection of degree
`m²` for the same coefficients.

The multiplicity of `0` in the new multisection is the sum of the squares of the multiplicities of
the points of `R x`: it is `m`, from the differences `v - v`, where the points of `R x` are
distinct, and rises above `m` exactly at the collisions of the points of `R`. So a statement about
the multiplicity of the zero section in normal multisections, applied to the differences, controls
the collisions.

## Main results

* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.map_product_sub`: the differences of the points
  of a normal multisection form a normal multisection.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Filter MvPolynomial Set
open scoped ContDiff Manifold Topology

namespace TauCeti.FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] {A : FiniteBundleAtlas ℂ M ℂ V}
  {ν μ : Fin A.n → ℂ → ℂ} {m : ℕ} {R : ∀ x, Multiset (V x)}

variable (A) in
/-- In a chart of the atlas, the coordinates of the differences of the points of a multisection are
the differences of the coordinates of its points. -/
theorem multisectionCoord_map_product_sub (i : Fin A.n) (R : ∀ x, Multiset (V x)) {z : ℂ}
    (hz : z ∈ A.image i) :
    A.multisectionCoord i (fun x ↦ (R x ×ˢ R x).map fun p ↦ p.1 - p.2) z =
      (A.multisectionCoord i R z ×ˢ A.multisectionCoord i R z).map fun p ↦ p.1 - p.2 := by
  have h := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  simp only [multisectionCoord_def]
  rw [← Multiset.prodMap_map_product, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
  simp only [← (A.triv i).continuousLinearMapAt_apply_of_mem (R := ℝ) h, map_sub]

/-- **The differences of the points of a normal multisection form a normal multisection.** If `R` is
a normal multisection of degree `m` for the coefficients `ν` and `μ`, the multisets of the `m²`
differences of the points of `R x` form a normal multisection of degree `m * m` for `ν` and `μ`. -/
theorem IsNormalMultisection.map_product_sub (hR : A.IsNormalMultisection ν μ m R) :
    A.IsNormalMultisection ν μ (m * m) fun x ↦ (R x ×ˢ R x).map fun p ↦ p.1 - p.2 where
  card_eq x := by simp [hR.card_eq]
  contDiffOn_esymm i j _ := by
    obtain ⟨q, hq⟩ := MvPolynomial.exists_esymm_map_product_eq_aeval_esymm
      (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) m j
    replace hq (s : Multiset ℂ) (hs : Multiset.card s = m) := hq s hs
    simp only [map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    refine (ContDiffOn.aeval_mvPolynomial (f := fun z (k : Fin m) ↦
      (A.multisectionCoord i R z).esymm (k + 1)) (fun k ↦ hR.contDiffOn_esymm i (k + 1)
        (Finset.mem_Icc.2 ⟨by omega, k.isLt⟩)) q).congr fun z hz ↦ ?_
    rw [A.multisectionCoord_map_product_sub i R hz, hq _ (by simp [hR.card_eq])]
  conjWirtingerDeriv_esymm_add_add_eq_zero i z hz j hj := by
    have himg : (A.image i : Set ℂ) ∈ 𝓝 z := (A.image i).isOpen.mem_nhds hz
    have h := conjWirtingerDeriv_esymm_map_product_sub_add_add_eq_zero (m := m)
      (S := A.multisectionCoord i R) (.of_forall fun y ↦ by simp [hR.card_eq])
      (fun k hk ↦ ((hR.contDiffOn_esymm i k hk).contDiffAt himg).differentiableAt one_ne_zero)
      (ν i z • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ))
      (μ i z • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ))
      (fun k hk ↦ hR.conjWirtingerDeriv_esymm_add_smul_add_smul_eq_zero i hz hk)
      (mem_of_superset himg fun y hy ↦ A.multisectionCoord_map_product_sub i R hy)
      (Finset.mem_Icc.1 hj).1
    simpa using DFunLike.congr_fun h 1

end TauCeti.FiniteBundleAtlas

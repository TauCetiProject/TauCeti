/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import TauCeti.Topology.VectorBundle.Complex.Operations

/-!
# The first Chern number of a product on the classes of its factors

Let `σ` and `τ` be fiberwise nondegenerate two-forms on manifolds `P` and `M`, and give `P × M` the
product form `σ × τ = pr₁^*σ + pr₂^*τ` (`TauCeti.SmoothTwoForm.prod`). A sphere in `P` at height
`m ∈ M`, that is the image of a class `a ∈ π₂(P, x)` under `y ↦ (y, m)`, has the first Chern
number of `σ` on `a`:

`c₁(σ × τ)[a × m] = c₁(σ)[a]`

(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const`), and symmetrically
`c₁(σ × τ)[m × b] = c₁(τ)[b]` for `b ∈ π₂(M, z)` and `m ∈ P`
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_const_prodMk`).

Choose almost complex structures `J` and `L` compatible with `σ` and `τ`. Their product `J × L`
(`TauCeti.SmoothAlmostComplexStructure.prod`) is compatible with `σ × τ`, so it computes the first
Chern number of the product. Along the slice `P × {m}` the complex tangent bundle
`(T(P × M), J × L)` is isomorphic to the direct sum of `(TP, J)` with the trivial bundle of fibre
`(T_m M, L_m)`, by the identity of tangent vectors. Naturality of clutching numbers under bundle
isomorphisms (`TauCeti.clutchingNumber_map_of_continuousLinearEquiv`), the Whitney sum formula
(`TauCeti.clutchingNumber_prod`) and the vanishing on trivial bundles
(`TauCeti.clutchingNumber_trivial`) give the formula. The swap of the factors, a symplectomorphism
from `τ × σ` to `σ × τ` (`TauCeti.SmoothTwoForm.mpullback_swap_prod`), turns it into the formula
for spheres of the second factor.

The ruling classes of `S² × S²`, and the class `[S² × pt]` of `S²(a) × T` in Gromov's proof of
the nonsqueezing theorem, are of this form, and the formula computes their first Chern number from
that of the sphere, which is `2`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const`:
  `c₁(σ × τ)[a × m] = c₁(σ)[a]`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_const_prodMk`:
  `c₁(σ × τ)[m × b] = c₁(τ)[b]`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a surface by clutching).
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the Whitney sum formula).
-/

public section

noncomputable section

open Bundle Module Topology
open scoped ContDiff Manifold Topology.Homotopy

namespace TauCeti

variable {E H P F H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I P) (L : SmoothAlmostComplexStructure I' M)

/-- The identity of tangent vectors, as a real-linear isomorphism from the product of the tangent
spaces of `P` at `y` and of `M` at `z`, with the complex structures `J` and `L`, to the tangent
space of `P × M` at `(y, z)` with the product structure `J × L`. -/
private def prodFiberRealEquiv (y : P) (z : M) :
    ((J.toContMDiff ⊤).toContinuousComplexStructure.Fiber y ×
      (L.toContMDiff ⊤).toContinuousComplexStructure.Fiber z) ≃L[ℝ]
    ((prod J L).toContMDiff ⊤).toContinuousComplexStructure.Fiber (y, z) :=
  (((J.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv y).prodCongr
    ((L.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv z)).trans
    ((Manifold.tangentSpaceProdEquiv (I := I) (J := I') (y, z)).symm.trans
      (((prod J L).toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv (y, z)).symm)

/-- The identity of tangent vectors, as a complex-linear isomorphism from the product of the tangent
spaces of `P` at `y` and of `M` at `z`, with the complex structures `J` and `L`, to the tangent
space of `P × M` at `(y, z)` with the product structure `J × L`. -/
private def prodFiberEquiv (y : P) (z : M) :
    ((J.toContMDiff ⊤).toContinuousComplexStructure.Fiber y ×
      (L.toContMDiff ⊤).toContinuousComplexStructure.Fiber z) ≃L[ℂ]
    ((prod J L).toContMDiff ⊤).toContinuousComplexStructure.Fiber (y, z) :=
  let A := prodFiberRealEquiv J L y z
  { toFun := A
    invFun := A.symm
    map_add' := map_add A
    map_smul' := fun c v ↦ by
      apply (((prod J L).toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv (y, z)).injective
      apply (Manifold.tangentSpaceProdEquiv (I := I) (J := I') (y, z)).injective
      simp [A, prodFiberRealEquiv, Bundle.ContinuousComplexStructure.fiberEquiv_smul]
    left_inv := A.left_inv
    right_inv := A.right_inv
    continuous_toFun := A.continuous
    continuous_invFun := A.symm.continuous }

private theorem coe_prodFiberEquiv (y : P) (z : M) :
    ⇑(prodFiberEquiv J L y z) = prodFiberRealEquiv J L y z :=
  rfl

private theorem prodFiberEquiv_apply (y : P) (z : M)
    (v : (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber y ×
      (L.toContMDiff ⊤).toContinuousComplexStructure.Fiber z) :
    prodFiberEquiv J L y z v =
      (((prod J L).toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv (y, z)).symm
        ((J.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv y v.1,
          (L.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv z v.2) := by
  simp only [coe_prodFiberEquiv, prodFiberRealEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply]
  exact congrArg _ (Manifold.tangentSpaceProdEquiv_symm_apply _ _)

variable {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₁)] [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
  [FiniteDimensional ℂ G₂] [Fact (finrank ℝ F = 2 * finrank ℂ G₂)]
  [Fact (finrank ℝ (E × F) = 2 * finrank ℂ (G₁ × G₂))]

/-- On a sphere `p` in `P` at height `m`, the product structure `J × L` has the clutching number of
`J` on `p`. -/
private theorem clutchingNumber_prod_map_prodMk_const {x : P} (m : M) (p : Ω^ (Fin 2) P x) :
    clutchingNumber (G₁ × G₂) ((prod J L).toContMDiff ⊤).toContinuousComplexStructure.Fiber
        (GenLoop.map ⟨(·, m), continuous_id.prodMk continuous_const⟩ rfl p) =
      clutchingNumber G₁ (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber p := by
  set Jc := (J.toContMDiff ⊤).toContinuousComplexStructure
  set Lc := (L.toContMDiff ⊤).toContinuousComplexStructure
  set Pc := ((prod J L).toContMDiff ⊤).toContinuousComplexStructure
  -- A complex frame of the tangent space of `M` at `m`.
  let L₀ : G₂ ≃L[ℂ] Lc.Fiber m :=
    ((trivializationAt G₂ Lc.Fiber m).continuousLinearEquivAt ℂ m
      (mem_baseSet_trivializationAt G₂ Lc.Fiber m)).symm
  -- Along the slice, `(T(P × M), J × L)` is `(TP, J)` plus a trivial bundle.
  let Φ : ∀ y : P, (Jc.Fiber ×ᵇ Bundle.Trivial P G₂) y ≃L[ℂ] Pc.Fiber (y, m) := fun y ↦
    ((ContinuousLinearEquiv.refl ℂ (Jc.Fiber y)).prodCongr L₀).trans (prodFiberEquiv J L y m)
  have hΦ : Continuous fun v : TotalSpace (G₁ × G₂) (Jc.Fiber ×ᵇ Bundle.Trivial P G₂) ↦
      TotalSpace.mk' (G₁ × G₂) (v.proj, m) (Φ v.proj v.snd) := by
    have hdiag :=
      (FiberBundle.Prod.isInducing_diag G₁ Jc.Fiber G₂ (Bundle.Trivial P G₂)).continuous
    have h₁ : Continuous fun v : TotalSpace (G₁ × G₂) (Jc.Fiber ×ᵇ Bundle.Trivial P G₂) ↦
        Jc.totalSpaceHomeomorph G₁ ⟨v.proj, v.snd.1⟩ :=
      (Jc.totalSpaceHomeomorph G₁).continuous.comp hdiag.fst
    have h₂ : Continuous fun v : TotalSpace (G₁ × G₂) (Jc.Fiber ×ᵇ Bundle.Trivial P G₂) ↦
        v.snd.2 :=
      ((Bundle.Trivial.homeomorphProd P G₂).continuous.comp hdiag.snd).snd
    have h₃ : Continuous fun v : TotalSpace (G₁ × G₂) (Jc.Fiber ×ᵇ Bundle.Trivial P G₂) ↦
        Lc.totalSpaceHomeomorph G₂ ⟨m, L₀ v.snd.2⟩ :=
      (Lc.totalSpaceHomeomorph G₂).continuous.comp
        ((FiberBundle.continuous_totalSpaceMk G₂ Lc.Fiber m).comp (L₀.continuous.comp h₂))
    -- Into the tangent bundle of `P × M`, the map is the pair of the two tangent vectors.
    have h₄ : Continuous fun v : TotalSpace (G₁ × G₂) (Jc.Fiber ×ᵇ Bundle.Trivial P G₂) ↦
        (⟨(v.proj, m), (Jc.fiberEquiv v.proj v.snd.1, Lc.fiberEquiv m (L₀ v.snd.2))⟩ :
          TangentBundle (I.prod I') (P × M)) :=
      ((contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        (h₁.prodMk h₃)).congr fun v ↦ by
          simp only [Function.comp_apply,
            Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply]
          -- `equivTangentBundleProd` pairs base points and pairs vectors, by definition; its
          -- `simps` lemmas only describe the two fields separately.
          rfl
    refine ((Pc.totalSpaceHomeomorph (G₁ × G₂)).symm.continuous.comp h₄).congr fun v ↦ ?_
    simp only [Φ, Function.comp_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
      Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply]
    rw [prodFiberEquiv_apply]
  rw [clutchingNumber_map_of_continuousLinearEquiv _ Φ hΦ rfl p, clutchingNumber_prod,
    clutchingNumber_trivial, add_zero]

end SmoothAlmostComplexStructure

namespace SmoothTwoForm.IsNondegenerate

variable [T2Space P] [SigmaCompactSpace P] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I P} {τ : SmoothTwoForm I' M}

/-- **The first Chern number of a product on a sphere of the first factor.** For nondegenerate
two-forms `σ` on `P` and `τ` on `M`, the first Chern number of the product form `σ × τ` on the
image of a class `a ∈ π₂(P, x)` under `y ↦ (y, m)` is the first Chern number of `σ` on `a`. -/
theorem firstChernHom_prod_map_prodMk_const (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (x : P) (m : M) (a : π_ 2 P x) :
    (hσ.prod hτ).firstChernHom (x, m)
        (.ofMul (HomotopyGroup.map ⟨(·, m), continuous_id.prodMk continuous_const⟩ rfl a)) =
      hσ.firstChernHom x (.ofMul a) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hσ x⟩
  have : Fact (finrank ℝ F = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ F / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hτ m⟩
  have : Fact (finrank ℝ (E × F) = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)) ×
      EuclideanSpace ℂ (Fin (finrank ℝ F / 2)))) := ⟨by
    rw [finrank_prod, finrank_prod, mul_add, ← two_mul_finrank_euclideanSpace hσ x,
      ← two_mul_finrank_euclideanSpace hτ m]⟩
  obtain ⟨J, hJ⟩ := exists_compatible hσ
  obtain ⟨L, hL⟩ := exists_compatible hτ
  induction a using Quotient.inductionOn with
  | h p =>
    rw [HomotopyGroup.map_mk, firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)) ×
        EuclideanSpace ℂ (Fin (finrank ℝ F / 2))) (hσ.prod hτ)
        (SmoothAlmostComplexStructure.compatible_prod hJ hL).tames ⊤,
      firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hσ hJ.tames ⊤]
    exact J.clutchingNumber_prod_map_prodMk_const L m p

/-- **The first Chern number of a product on a sphere of the second factor.** For nondegenerate
two-forms `σ` on `P` and `τ` on `M`, the first Chern number of the product form `σ × τ` on the
image of a class `b ∈ π₂(M, x)` under `z ↦ (m, z)` is the first Chern number of `τ` on `b`. -/
theorem firstChernHom_prod_map_const_prodMk (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (m : P) (x : M) (b : π_ 2 M x) :
    (hσ.prod hτ).firstChernHom (m, x)
        (.ofMul (HomotopyGroup.map ⟨(m, ·), continuous_const.prodMk continuous_id⟩ rfl b)) =
      hτ.firstChernHom x (.ofMul b) := by
  -- The swap `M × P → P × M` is a symplectomorphism from `τ × σ` to `σ × τ`, carrying the sphere
  -- `z ↦ (z, m)` of the first factor to `z ↦ (m, z)`.
  rw [← hτ.firstChernHom_prod_map_prodMk_const hσ x m b,
    ← firstChernHom_map_of_mpullback_eq (hτ.prod hσ) (hσ.prod hτ) (Diffeomorph.prodComm I' I M P ∞)
      (mpullback_swap_prod σ τ), HomotopyGroup.map_comp_apply]
  -- `Diffeomorph.prodComm` is `Prod.swap`, so both sides are the class of `z ↦ (m, z)`.
  rfl

end SmoothTwoForm.IsNondegenerate

end TauCeti

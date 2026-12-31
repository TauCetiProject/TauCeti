/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Picard
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Cousin.WholeSpace
import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Descent

/-!
# Holomorphic line bundles on quotients of a complex vector space

Let `V` be a finite-dimensional complex vector space, and let `p : V → X` be a quotient covering for
a group `G` which is a holomorphic local diffeomorphism; for example, `X = V / L` is a complex torus
and `G = L` is its period lattice. This file proves that every holomorphic line bundle on `X` is
isomorphic to the bundle of a holomorphic factor of automorphy for the action of `G` on `V`
(`IsQuotientCoveringMap.exists_nonempty_iso_automorphyContMDiffCore`).

The pull-back of the line bundle to `V` is trivial, by the solution of the multiplicative Cousin
problem on `V` (`TauCeti.exists_differentiableOn_eq_mul_of_cocycle_of_iUnion_eq_univ`), and a
nowhere zero section of the pull-back gives the factor
(`IsQuotientCoveringMap.frameFactorIso`).

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1 and Appendix B.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open CategoryTheory Set
open TauCeti (ContMDiffFiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

variable {V X G : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [Group G] [MulAction G V] {p : V → X} (hp : IsQuotientCoveringMap p G)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℂ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℂ EB HB} [ChartedSpace HB X] {n : ℕ∞ω}

/-- **Holomorphic line bundles on a quotient of a complex vector space come from factors of
automorphy.** Let `V` be a finite-dimensional complex vector space and `p : V → X` a quotient
covering for a group `G` which is a holomorphic local diffeomorphism. Then every holomorphic line
bundle `A` on `X` is isomorphic to the bundle of a holomorphic factor of automorphy for the action
of `G` on `V`. -/
theorem exists_nonempty_iso_automorphyContMDiffCore (hn : n ≠ 0)
    (hp_diff : IsLocalDiffeomorph 𝓘(ℂ, V) IB n p) (A : ContMDiffFiniteRankBundleCore IB n X)
    (hA : A.toCore.rank = 1) :
    ∃ (J : AutomorphyFactor G V ((Fin A.toCore.rank → ℂ) →L[ℂ] Fin A.toCore.rank → ℂ)ˣ)
      (hJ : ∀ g, ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, (Fin A.toCore.rank → ℂ) →L[ℂ] Fin A.toCore.rank → ℂ) n
        fun y ↦ (J g y).val),
      Nonempty (A ≅ hp.automorphyContMDiffCore IB n J hp_diff hJ) := by
  let Z := A.toCore.core
  let k : Fin A.toCore.rank := ⟨0, by lia⟩
  let U (i : X) : Set V := p ⁻¹' Z.baseSet i
  have hU (i : X) : IsOpen (U i) := (Z.isOpen_baseSet i).preimage hp.continuous
  have hcov : ⋃ i, U i = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨p y, A.toCore.mem_baseSet_self _⟩
  -- The transition functions of the pull-back of `A`.
  let g (i j : X) (y : V) : ℂ := Z.coordChange j i (p y) 1 k
  have hT (i j : X) (y : V) : Z.coordChange j i (p y) = g i j y • .id ℂ _ := by
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
      ((Module.finrank_fin_fun ℂ).trans hA) (Z.coordChange j i (p y)).toLinearMap
    have hc' : Z.coordChange j i (p y) = c • .id ℂ _ := ContinuousLinearMap.coe_injective <| by
      rw [hc, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id]
    simp [g, hc']
  have hcomp (i j l : X) (y : V) (hy : y ∈ U i ∩ U j ∩ U l) : g i j y * g j l y = g i l y := by
    have h := Z.coordChange_comp l j i (p y) ⟨⟨hy.2, hy.1.2⟩, hy.1.1⟩ 1
    rw [hT i j, hT j l] at h
    simpa [mul_comm] using congrFun h k
  have hself (i : X) (y : V) (hy : y ∈ U i) : g i i y = 1 := by
    simpa using congrFun (Z.coordChange_self i (p y) hy 1) k
  have hg (i j : X) : DifferentiableOn ℂ (g i j) (U i ∩ U j) := by
    have h₁ : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, (Fin A.toCore.rank → ℂ) →L[ℂ] Fin A.toCore.rank → ℂ) n
        (fun y ↦ Z.coordChange j i (p y)) (U i ∩ U j) :=
      (Z.contMDiffOn_coordChange (n := n) IB j i).comp hp_diff.contMDiff.contMDiffOn
        fun y hy ↦ ⟨hy.2, hy.1⟩
    have h₂ := (contMDiffOn_iff_contDiffOn.1 h₁).differentiableOn hn
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin A.toCore.rank ↦ ℂ)
      k).differentiable.comp_differentiableOn (h₂.clm_apply (differentiableOn_const 1))
  -- A nowhere zero section `f` of the pull-back.
  obtain ⟨f, hf, hf₀, hfg⟩ := TauCeti.exists_differentiableOn_eq_mul_of_cocycle_of_iUnion_eq_univ
    hU hcov hg (fun i j y hy ↦ left_ne_zero_of_mul_eq_one
      ((hcomp i j i y ⟨hy, hy.1⟩).trans (hself i y hy.1))) hcomp
  classical
  let φ (i : X) (y : V) : ((Fin A.toCore.rank → ℂ) →L[ℂ] Fin A.toCore.rank → ℂ)ˣ :=
    if h : f i y = 0 then 1 else Units.map (algebraMap ℂ _).toMonoidHom (.mk0 _ h)
  have hφ (i : X) (y : V) (hy : y ∈ U i) : (φ i y).val = f i y • .id ℂ _ := by
    simp only [φ, hf₀ i y hy, ↓reduceDIte, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, Units.val_mk0, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.one_def]
  have hφA (i j : X) (y : V) (hi : y ∈ U i) (hj : y ∈ U j) :
      (φ j y).val = (Z.coordChange i j (p y)).comp (φ i y).val := by
    rw [hφ i y hi, hφ j y hj, hfg j i y ⟨hj, hi⟩, hT j i y, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul, ContinuousLinearMap.id_comp]
  have hφn (i : X) : ContMDiffOn 𝓘(ℂ, V)
      𝓘(ℂ, (Fin A.toCore.rank → ℂ) →L[ℂ] Fin A.toCore.rank → ℂ) n (fun y ↦ (φ i y).val) (U i) :=
    contMDiffOn_iff_contDiffOn.2 <|
      (((hf i).contDiffOn_of_finiteDimensional (hU i)).smul contDiffOn_const).congr (hφ i)
  exact ⟨hp.frameFactor φ, hp.contMDiff_frameFactor hφA hp_diff hφn,
    ⟨(hp.frameFactorIso hφA hp_diff hφn).symm⟩⟩

end IsQuotientCoveringMap

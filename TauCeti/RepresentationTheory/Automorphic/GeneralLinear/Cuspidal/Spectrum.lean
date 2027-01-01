/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Discrete
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Adelic
import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.ConvolutionBounds
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RapidDecay
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Compact.Powers

/-!
# The cuspidal spectrum of `GLₙ` over the adeles of `ℚ` is discrete

Write `𝔸_f` for the finite adeles of `ℚ` and `𝒢 = GLₙ(ℝ) × GLₙ(𝔸_f)`, and let `Γ = ℝ_{>0} GLₙ(ℚ)`,
with the positive scalars in the real component. This file proves the theorem of Gelfand and
Piatetski-Shapiro for `GLₙ`: for a nonzero finite right invariant measure `ν` on `Γ \ 𝒢`, the
cuspidal subspace of `L²(Γ \ 𝒢, ν)` is a Hilbert direct sum of closed irreducible
subrepresentations, and every irreducible unitary representation of `𝒢` occurs in it with finite
multiplicity. The classes in this space are invariant under the positive real scalars. That
`Γ \ 𝒢` has such a measure is a hypothesis here.

By reduction theory every point of `𝒢` is a translate by `Γ` of a point of a Siegel set, with real
component of determinant `±1` and finite component in `GLₙ(ℤ̂)`. At such a point one of the standard
maximal parabolic subgroups has a unipotent radical that is contracted into a negative power of the
height (`TauCeti.AdelicGL.exists_forall_isContractedAt_unipotentRadical`), so the general criterion
`Subgroup.hasConvolutionBounds_cuspidalLp_of_isContractedAt` applies. For `n ≤ 1` there are no
proper parabolic subgroups, and `Γ \ 𝒢` is compact.

## Main results

* `TauCeti.AdelicGL.hasConvolutionBounds_cuspidalLp`: the convolution bounds.
* `TauCeti.AdelicGL.isDiscretelyDecomposable_cuspidalLpRightTranslation`: the discrete
  decomposition of the cuspidal spectrum.
* `TauCeti.AdelicGL.finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation`: the finite
  multiplicities.

## References

* I. M. Gelfand, M. I. Graev and I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapter 3.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.6.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory Measure MulAction Set
open scoped ContRepresentation Manifold Matrix.Norms.L2Operator

namespace TauCeti.AdelicGL

attribute [local instance] Matrix.l2OpNormedAlgebraReal normedAlgebraRatOfReal

variable {n : ℕ}

/-- **Reduction theory.** Every coset of `ℝ_{>0} GLₙ(ℚ)` is represented by a point with real
component of determinant `±1` in the Siegel domain, and finite component in `GLₙ(ℤ̂)`. -/
private theorem exists_mk_eq (q : orbitRel.Quotient (scaledRationalSubgroup (Fin n))
    (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) :
    ∃ s ∈ {x : GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ] |
        x.1 ∈ RealSiegel.standardDomain n (1 / 2) (√2)⁻¹ ∧
          |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧ x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range},
      Quotient.mk (orbitRel (scaledRationalSubgroup (Fin n)) _) s = q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨γ, hγ, s, hs, rfl⟩ := Set.mem_mul.1
    ((RealSiegel.scaledRationalSubgroup_mul_setOf_mem_standardDomain_and_abs_det_eq_one (n := n)
      le_rfl le_rfl).ge (mem_univ x))
  exact ⟨s, hs, ((scaledRationalSubgroup (Fin n)).orbitRel_mk_mul_of_mem hγ s).symm⟩

/-- For `n ≤ 1` the quotient of `GLₙ(ℝ) × GLₙ(𝔸_f)` by `ℝ_{>0} GLₙ(ℚ)` is compact. -/
private theorem compactSpace_quotient_of_subsingleton [Subsingleton (Fin n)] :
    CompactSpace (orbitRel.Quotient (scaledRationalSubgroup (Fin n))
      (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) := by
  have hK := (GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det (ι := Fin n) 1
    one_pos).prod (isCompact_range_integralGL (R := ℤ) ℚ (Fin n))
  refine ⟨(hK.image continuous_quotient_mk').of_isClosed_subset isClosed_univ fun q _ ↦ ?_⟩
  obtain ⟨s, ⟨-, hdet, hs⟩, rfl⟩ := exists_mk_eq q
  refine ⟨s, ⟨⟨fun i j ↦ ?_, hdet.ge⟩, hs⟩, rfl⟩
  rw [← hdet, det_eq_elem_of_subsingleton _ i, Subsingleton.elim j i]

variable [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
  [MeasurableSpace (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])] [BorelSpace (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])]
  {ν : Measure (orbitRel.Quotient (scaledRationalSubgroup (Fin n))
    (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))} [NeZero ν]
  [SMulInvariantMeasure (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])ᵐᵒᵖ
    (orbitRel.Quotient (scaledRationalSubgroup (Fin n)) (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) ν]

/-- **Convolution bounds on the cuspidal spectrum of `GLₙ`.** Let `Γ = ℝ_{>0} GLₙ(ℚ)` and let `ν` be
a nonzero right invariant measure on `Γ \ (GLₙ(ℝ) × GLₙ(𝔸_f))`, finite on compact sets. The subspace
of `L²` that is cuspidal along the standard maximal parabolic subgroups has convolution bounds. -/
theorem hasConvolutionBounds_cuspidalLp [IsFiniteMeasureOnCompacts ν]
    (μ : Measure (GL (Fin n) ℝ)) [μ.IsHaarMeasure]
    (m : Measure (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) [m.IsHaarMeasure] :
    (scaledRationalSubgroup (Fin n)).HasConvolutionBounds (μ.prod m)
      ((scaledRationalSubgroup (Fin n)).cuspidalLp ℂ 2 ν
        (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) ℂ) := by
  rcases subsingleton_or_nontrivial (Fin n) with hn | hn
  · have := compactSpace_quotient_of_subsingleton (n := n)
    exact Subgroup.hasConvolutionBounds_of_compactSpace ..
  let ρ := Units.coeHom (Matrix (Fin n) (Fin n) ℝ)
  have hρ : Topology.IsInducing ρ := Units.isOpenEmbedding_val.isInducing
  let H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) :=
    (GroupHeight.ofMonoidHom ρ hρ.continuous).comp (.fst _ _) continuous_fst
  have hH : H.restrictFst.HasIntegrableInvPow μ := by
    have h : H.restrictFst = .ofMonoidHom ρ hρ.continuous := GroupHeight.ext fun x ↦
      (H.restrictFst_apply x).trans (GroupHeight.comp_apply _ _ _ _)
    exact h ▸ GroupHeight.hasIntegrableInvPow_ofMonoidHom hρ
  have ht : 0 < (√2)⁻¹ := by positivity
  obtain ⟨ε, hε, h⟩ := exists_forall_isContractedAt_unipotentRadical H (1 / 2) ht
  refine Subgroup.hasConvolutionBounds_cuspidalLp_of_isContractedAt
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
    (S := {x | x.1 ∈ RealSiegel.standardDomain n (1 / 2) (√2)⁻¹ ∧
      |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧ x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range})
    _ hH (isCompact_range_integralGL (R := ℤ) ℚ (Fin n)) (fun x hx ↦ hx.2.2) isCompact_empty
    (fun q _ ↦ exists_mk_eq q) hε fun J hJ ↦ ?_
  obtain ⟨B, hB, hx⟩ := h J hJ
  exact ⟨B, hB, fun x hxS ↦ (hx x hxS.1 hxS.2.1 hxS.2.2).imp fun _ h ↦
    h.mono_left rationalSubgroup_le_scaledRationalSubgroup⟩

variable [IsFiniteMeasure ν]

/-- **The cuspidal spectrum of `GLₙ` over `ℚ` is discrete.** Let `Γ = ℝ_{>0} GLₙ(ℚ)` and let `ν` be
a nonzero finite right invariant measure on `Γ \ (GLₙ(ℝ) × GLₙ(𝔸_f))`. Then the subspace of `L²`
that is cuspidal along the standard maximal parabolic subgroups is a Hilbert direct sum of closed
irreducible subrepresentations. -/
theorem isDiscretelyDecomposable_cuspidalLpRightTranslation :
    ((scaledRationalSubgroup (Fin n)).cuspidalLpRightTranslation ℂ 2 ν
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val))
      ℂ).IsDiscretelyDecomposable :=
  (hasConvolutionBounds_cuspidalLp (n := n)
    haar haar).isDiscretelyDecomposable_cuspidalLpRightTranslation

/-- **Finite multiplicities in the cuspidal spectrum of `GLₙ` over `ℚ`.** Let `Γ = ℝ_{>0} GLₙ(ℚ)`
and let `ν` be a nonzero finite right invariant measure on `Γ \ (GLₙ(ℝ) × GLₙ(𝔸_f))`. Then every
irreducible unitary representation of `GLₙ(ℝ) × GLₙ(𝔸_f)` has finite multiplicity in the subspace of
`L²` that is cuspidal along the standard maximal parabolic subgroups: the space of continuous
intertwining maps is finite dimensional. -/
theorem finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) W} (hσ : σ.IsUnitary)
    (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL (scaledRationalSubgroup (Fin n)).cuspidalLpRightTranslation ℂ 2 ν
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) ℂ) :=
  (hasConvolutionBounds_cuspidalLp (n := n)
    haar haar).finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation hσ hirr

end TauCeti.AdelicGL

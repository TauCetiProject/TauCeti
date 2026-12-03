/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Ample
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# The degree criterion for ampleness on integral projective curves

Let `X` be an integral scheme, projective over a field `k`, of dimension at most one; for
instance an integral projective curve over `k`, singular or not. A line bundle on `X` of positive
Euler-characteristic degree is ample
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_of_eulerDegree_pos`). Together with the
converse `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerDegree_pos`, ampleness of a
line bundle on an integral projective curve is equivalent to positivity of its degree
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_eulerDegree_pos`). Over an arbitrary
field, the degree here is the Euler-characteristic degree `χ(L) - χ(𝒪_X)`, which weights each
point by its residue degree.

The proof does not use Serre duality. Pulling back a high twist `𝒪(m)` along a closed
embedding into projective space gives an ample, globally generated line bundle `B` with
`H¹(X, B) = 0`. If `a` has positive degree, then for large `n` the class `aⁿ ⊗ B⁻²` has positive
Euler characteristic, so it has a nonzero section `s`. The section `s` vanishes at finitely many
points, which lie in a common affine open, so `B ⊗ aⁿ ⊗ B⁻²` is globally generated
(`InvertibleSheaf.isGloballyGenerated_tensorObj_of_subsingleton_cohomology_one`).
Hence `aⁿ` is the product of the ample class `B` and a globally generated class, and is ample.

The argument follows the formalization of the same criterion in QPainleve
(https://github.com/q-painleve-lean/QPainleve, file
`QPainleve/AlgebraicGeometry/Curves/Degree/Criterion.lean`, Apache 2.0), with the lifting step
reproved through the Mayer–Vietoris sequence.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_of_eulerDegree_pos`: a line bundle of
  positive degree on an integral projective curve is ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_eulerDegree_pos`: on an integral
  projective curve with more than one point, a line bundle is ample exactly when its degree is
  positive.

## References

* [The Stacks Project, Lemma 33.44.14](https://stacks.math.columbia.edu/tag/0B5X).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter IV, Corollary 3.3.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [X.IsProjectiveOver k] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

/-- **Positive degree implies ample on an integral projective curve.** Let `X` be an integral
scheme, projective over a field `k`, with fibres of dimension at most one. Every line-bundle class
on `X` of positive Euler-characteristic degree is ample. The curve may be singular, and `k` is
arbitrary. -/
theorem isAmple_of_eulerDegree_pos {a : LineBundleClass X} (ha : 0 < eulerDegree k a) :
    a.IsAmple := by
  have hdim : topologicalKrullDim X ≤ 1 :=
    (relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hdim
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  -- An ample, globally generated `B` with `H¹(X, B) = 0`.
  obtain ⟨B, hBa, hBg, hB₁⟩ :=
    Scheme.IsProjectiveOver.exists_isAmple_isGloballyGenerated_subsingleton_cohomology_one k
      (X := X)
  -- For large `n`, the class `aⁿ ⊗ B⁻²` has positive degree, larger than `dim H¹(X, 𝒪_X)`.
  let h₁ : ℤ := Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1)
  let n : ℕ := (2 * eulerDegree k (mk B) + h₁).toNat + 1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨M, hM⟩ := mk_surjective (a ^ n * (mk B)⁻¹ * (mk B)⁻¹)
  have hdeg : eulerDegree k (mk M) = n * eulerDegree k a - 2 * eulerDegree k (mk B) := by
    rw [hM, eulerDegree_mul_of_isIntegral, eulerDegree_mul_of_isIntegral,
      eulerDegree_pow_of_isIntegral, eulerDegree_inv_of_isIntegral]
    ring
  -- Hence `M` has a nonzero global section `s`.
  obtain ⟨s, hs⟩ := M.exists_ne_zero_of_finrank_lt_eulerDegree k (by
    have h1 : 2 * eulerDegree k (mk B) + h₁ < n := by omega
    rw [← eulerDegree_mk, hdeg]
    nlinarith)
  -- The zeros of `s` are finitely many closed points, so they lie in an affine open `U`.
  set V := M.obj.nonvanishingLocus s
  have hgen : genericPoint X ∈ V := by
    by_contra h
    exact hs ((Scheme.Modules.nonvanishingLocus_eq_bot_iff s).mp
      (Scheme.eq_bot_of_genericPoint_notMem h))
  have hZ : ((V : Set X)ᶜ).Finite :=
    Scheme.finite_of_isClosed_of_genericPoint_notMem hdim V.isOpen.isClosed_compl
      (not_not.mpr hgen)
  obtain ⟨U, hU, hZU, -⟩ :=
    Scheme.exists_isAffineOpen_superset_of_isProjectiveOver k hZ (W := ⊤) (by simp)
  have hUV : U ⊔ V = ⊤ := top_unique fun x _ ↦ by
    by_cases hx : x ∈ V
    · exact Opens.mem_sup.mpr (Or.inr hx)
    · exact Opens.mem_sup.mpr (Or.inl (hZU hx))
  -- So `B ⊗ M` is globally generated, and `aⁿ = B · (B ⊗ M)` is ample.
  have hN :=
    InvertibleSheaf.isGloballyGenerated_tensorObj_of_subsingleton_cohomology_one hBg s hU hUV
  refine IsAmple.of_pow hn ?_
  convert hBa.mul_mk_of_isGloballyGenerated hN using 1
  rw [mk_tensorObj, hM, mul_inv_cancel_comm_assoc, mul_inv_cancel_comm_assoc]

/-- **The degree criterion for ampleness on an integral projective curve.** Let `X` be an
integral scheme with more than one point, projective over a field `k`, with fibres of dimension
at most one. A line-bundle class on `X` is ample exactly when its Euler-characteristic degree is
positive. -/
theorem isAmple_iff_eulerDegree_pos [Nontrivial X] (a : LineBundleClass X) :
    a.IsAmple ↔ 0 < eulerDegree k a :=
  ⟨IsAmple.eulerDegree_pos k, isAmple_of_eulerDegree_pos k⟩

end TauCeti.AlgebraicGeometry.LineBundleClass

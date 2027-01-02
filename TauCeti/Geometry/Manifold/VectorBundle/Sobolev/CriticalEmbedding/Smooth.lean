/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Basic

/-!
# Smooth sections are the Sobolev sections of every order

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
manifold modelled on a real inner product space `E` of finite dimension `n`, and let `V → M` be a
smooth real vector bundle with finite-dimensional model fibre `F`. Every smooth section of `V`
defines an element of each Sobolev space `W^{k,p}(V)` of `TauCeti.SobolevSection`
(`TauCeti.SobolevSection.ofContMDiffSection`). This file proves the converse: an element `w` of
`W^{k,p}(V)` is the class of a smooth section as soon as, for every `d`, some element of
`W^{k+d,q}(V)` has the chart data of `w`, for any exponent `1 ≤ q ≤ ∞`
(`TauCeti.SobolevSection.exists_eq_ofContMDiffSection_of_forall_exists_chartValueL_ae_eq`). With
`q = p` this says that the smooth sections are the elements of `W^{k,p}(V)` that lift to every
higher order: `C^∞(V) = ⋂ₖ W^{k,p}(V)`
(`TauCeti.SobolevSection.exists_eq_ofContMDiffSection_iff_forall_exists_lowerOrdersL_eq`).

This is the last step of a regularity bootstrap: a solution of an elliptic equation, linear or
nonlinear, that is shown to gain one derivative at a time lies in every `W^{k,p}(V)`, hence is
smooth. The exponent `q` of the lifts may differ from that of `w`, as when a solution in `W^{1,3}`
is first improved to `W^{1,6}` and then bootstrapped in `W^{k,6}`.

The proof lowers the exponent of each lift to `1`, which the compactness of `M` allows
(`TauCeti.SectionChartData.ofExponentLEL`), and applies the critical Sobolev embedding: the
continuous representative of an element of `W^{n+j,1}(V)` has `Cʲ` chart expressions
(`TauCeti.SobolevSection.contDiffOn_coord_toSection_of_finrank_le`). All lifts have the chart data
of `w`, so they have the same continuous representative
(`TauCeti.SobolevSection.toSection_eq_of_chartValueL_ae_eq`), whose chart expressions are therefore
`Cʲ` for every `j`. Smooth chart expressions agreeing almost everywhere with the chart data of `w`
glue to a smooth section with Sobolev class `w`
(`TauCeti.SobolevSection.exists_contMDiffSection_of_ae_eq_chartValueL`).

## Main results

* `TauCeti.SobolevSection.exists_eq_ofContMDiffSection_of_forall_exists_chartValueL_ae_eq`: an
  element of `W^{k,p}(V)` whose chart data are those of an element of `W^{k+d,q}(V)` for every `d`
  is the class of a smooth section.
* `TauCeti.SobolevSection.exists_eq_ofContMDiffSection_iff_forall_exists_lowerOrdersL_eq`: an
  element of `W^{k,p}(V)` is the class of a smooth section if and only if it is the image of an
  element of `W^{k+d,p}(V)` under forgetting `d` derivatives, for every `d`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12, Part I, Case A (the critical embedding `W^{n+j,1} → Cʲ`).
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), Theorem 2.21
  (the Sobolev embeddings on compact manifolds).
-/

public section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {A : FiniteBundleAtlas E M F V}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {k : ℕ}

namespace SobolevSection

/-- **Sobolev sections of every order are smooth.** Let `w ∈ W^{k,p}(V)`, and suppose that for
every `d` some element of `W^{k+d,q}(V)` has the chart data of `w`. Then `w` is the Sobolev class of
a smooth section of `V`. The exponents `1 ≤ p, q ≤ ∞` are arbitrary. -/
theorem exists_eq_ofContMDiffSection_of_forall_exists_chartValueL_ae_eq
    {w : SobolevSection A volume p k}
    (hw : ∀ d, ∃ v : SobolevSection A volume q (k + d), ∀ i,
      A.sectionChartData.chartValueL volume q (k + d) i v =ᵐ[volume.restrict (A.image i)]
        A.sectionChartData.chartValueL volume p k i w) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      w = ofContMDiffSection A volume p k ⟨s, s.contMDiff.of_le ENat.LEInfty.out⟩ := by
  -- For every `j`, lowering the exponent of a lift of order `k + n + j` to `1` puts the chart data
  -- of `w` into the critical space `W^{k+n+j,1}(V)`.
  have hv (j : ℕ) : ∃ v : SobolevSection A volume 1 (k + finrank ℝ E + j), ∀ i,
      A.sectionChartData.chartValueL volume 1 (k + finrank ℝ E + j) i v
        =ᵐ[volume.restrict (A.image i)] A.sectionChartData.chartValueL volume p k i w := by
    rw [Nat.add_assoc]
    obtain ⟨v, hv⟩ := hw (finrank ℝ E + j)
    exact ⟨A.sectionChartData.ofExponentLEL volume _ (Fact.out : 1 ≤ q) v,
      fun i ↦ (chartValueL_ofExponentLEL_ae_eq _ v i).trans (hv i)⟩
  choose v hv using hv
  have hc (j : ℕ) : HasContinuousRepresentatives A volume 1 (k + finrank ℝ E + j) :=
    .of_finrank_le (by omega)
  -- All these lifts have the continuous representative of the first one, whose chart expressions
  -- are therefore `Cʲ` for every `j`.
  have hs (i : Fin A.n) : ContDiffOn ℝ ∞ (A.coord i (toSection (v 0))) (A.image i) := by
    refine contDiffOn_infty.2 fun j ↦ ?_
    rw [← toSection_eq_of_chartValueL_ae_eq (hc j) fun i ↦ (hv j i).trans (hv 0 i).symm]
    exact contDiffOn_coord_toSection_of_finrank_le (Nat.le_add_left _ k) j (v j) i
  exact exists_contMDiffSection_of_ae_eq_chartValueL A volume p ENat.LEInfty.out hs fun i ↦
    (hv 0 i).symm.trans (chartValueL_ae_eq_coord_toSection (hc 0) (v 0) i)

/-- **`C^∞(V) = ⋂ₖ W^{k,p}(V)`.** An element `w` of `W^{k,p}(V)` is the Sobolev class of a smooth
section of `V` if and only if, for every `d`, it is the image of an element of `W^{k+d,p}(V)` under
forgetting `d` weak derivatives. -/
theorem exists_eq_ofContMDiffSection_iff_forall_exists_lowerOrdersL_eq
    (w : SobolevSection A volume p k) :
    (∃ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      w = ofContMDiffSection A volume p k ⟨s, s.contMDiff.of_le ENat.LEInfty.out⟩) ↔
      ∀ d, ∃ v : SobolevSection A volume p (k + d),
        A.sectionChartData.lowerOrdersL volume p k d v = w := by
  refine ⟨?_, fun hw ↦ exists_eq_ofContMDiffSection_of_forall_exists_chartValueL_ae_eq (q := p)
    fun d ↦ ?_⟩
  · rintro ⟨s, rfl⟩ d
    exact ⟨ofContMDiffSection A volume p (k + d) ⟨s, s.contMDiff.of_le ENat.LEInfty.out⟩,
      lowerOrdersL_ofContMDiffSection A volume p k d _⟩
  · obtain ⟨v, rfl⟩ := hw d
    exact ⟨v, fun i ↦ by rw [SectionChartData.chartValueL_lowerOrdersL]⟩

end SobolevSection

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.OneJet.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan.Splitting

/-!
# The twisted one-jet model of a connection on a real line bundle

Let `V → M` be a smooth real line bundle, possibly nontrivial, over a smooth boundaryless
finite-dimensional manifold, and let `∇` be a smooth covariant derivative on `V`. On the total
space of the direct sum `V ⊕ Hom(TM, V)`, with tautological fibre coordinates `z` and `p`, the
`V`-valued one-form `θ_∇ = ∇z - p` (`TauCeti.FirstJetBundle.splitCartanForm`) has kernel a
hyperplane field `ξ_∇` (`TauCeti.FirstJetBundle.splitCartanDistribution`). This file shows that
`ξ_∇` is a contact structure
(`TauCeti.FirstJetBundle.isContactDistribution_splitCartanDistribution`). Since `θ_∇` is onto the
fibres of `V` (`TauCeti.FirstJetBundle.splitCartanForm_surjective`), it identifies the contact line
of `ξ_∇` with the pullback of `V`, so there need be no global contact form defining `ξ_∇`.

The connection splitting `Φ_∇ : J¹V ≃ V ⊕ Hom(TM, V)` pulls `θ_∇` back to the Cartan form of
`J¹V`, so its differential carries the Cartan distribution onto `ξ_∇`
(`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`). The Cartan
distribution is a contact structure
(`TauCeti.FirstJetBundle.isContactDistribution_cartanDistribution`), and contact structures
correspond along diffeomorphisms (`TauCeti.isContactDistribution_comap_mfderiv_iff_of_surjective`).

For a second smooth covariant derivative `∇'`, the fibre shift `(v, A) ↦ (v, A - (∇ - ∇') v)`
pulls `θ_∇'` back to `θ_∇`
(`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans`), so the
contact manifolds `(V ⊕ Hom(TM, V), ξ_∇)` and `(V ⊕ Hom(TM, V), ξ_∇')` are contactomorphic by a
diffeomorphism fixing the zero section. The trivial line bundle, where the model forms are
`dz + z a - λ` on `T*M × ℝ`, is treated in coordinates in
`TauCeti.Geometry.Contact.OneJet.TrivialLine`.

## Main results

* `TauCeti.FirstJetBundle.isContactDistribution_splitCartanDistribution`: the kernel of `∇z - p`
  is a contact structure.

## References

* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, course notes,
  Université Grenoble Alpes (2018), Section 3 (the one-jet model of a Legendrian submanifold with
  values in its contact line).
* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §17 (connections and first jets).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.FirstJetBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)}

/-- **The twisted one-jet model is a contact manifold.** For a smooth covariant derivative `∇` on
a smooth real line bundle `V` over a smooth boundaryless finite-dimensional manifold, the kernel of
the `V`-valued one-form `∇z - p` on the total space of `V ⊕ Hom(TM, V)` is a contact structure of
every class `C^n`, `n ≤ ∞`. -/
theorem isContactDistribution_splitCartanDistribution (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V x).baseSet)
    {n : ℕ∞ω} [ENat.LEInfty n] :
    IsContactDistribution (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) n (splitCartanDistribution hcov) := by
  suffices h : IsContactDistribution (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ∞
      (splitCartanDistribution hcov) from h.of_le ENat.LEInfty.out
  have hn : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- The splitting of a smooth connection needs `V` of class `C^(∞ + 1)`, which is `C^∞`.
  have : ContMDiffVectorBundle (∞ + 1) ℝ V I := by rw [ENat.coe_top_add_one]; infer_instance
  have h := isContactDistribution_cartanDistribution (I := I) (V := V) (n := ∞)
  rw [show cartanDistribution I ℝ V = fun j ↦ (splitCartanDistribution hcov
      (connectionDiffeomorph hcov hsm j)).comap
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (connectionDiffeomorph hcov hsm) j).toLinearMap from
    funext (cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph hcov hsm hn)] at h
  exact (isContactDistribution_comap_mfderiv_iff_of_surjective hn
    (connectionDiffeomorph hcov hsm).isLocalDiffeomorph ENat.coe_top_add_one.le
    (connectionDiffeomorph hcov hsm).surjective).1 h

end TauCeti.FirstJetBundle

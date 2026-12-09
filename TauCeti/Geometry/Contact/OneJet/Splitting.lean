/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.OneJet.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan.Splitting
import TauCeti.Geometry.Contact.OneJet.Levi
import TauCeti.Geometry.Manifold.Distribution.Levi
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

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

Since `θ_∇` identifies the contact line with `V`, it reads the Levi form of `ξ_∇` as a `V`-valued
alternating form. Along the zero section this is the **tautological pairing** between `TₓM` and
`Hom(TₓM, Vₓ)`. Write the tangent vectors at the zero vector over `x` in the canonical splitting
`TₓM × (Vₓ × Hom(TₓM, Vₓ))` (`TauCeti.Bundle.zeroSectionTangentEquiv`); there `θ_∇` sends
`(a, (v, B))` to `v` (`TauCeti.FirstJetBundle.splitCartanForm_zeroSection`), so `ξ_∇` consists of
the vectors `(a, (0, B))`. On two of them,

`θ_∇ (L_ξ∇ ((a, (0, B)), (a', (0, B')))) = B' a - B a'`

(`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_splitCartanDistribution_zeroSection`). The
proof transports the same formula for the Cartan distribution of `J¹V`
(`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_cartanDistribution_zeroSection`) along `Φ_∇`,
which fixes the zero section and whose differential there sends `(a, j¹B)` to `(a, (0, B))`
(`TauCeti.FirstJetBundle.zeroSectionTangentEquiv_mfderiv_connectionDiffeomorph`). In particular
the pairing does not depend on the connection.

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
* `TauCeti.FirstJetBundle.liftQ_distributionLeviForm_splitCartanDistribution_zeroSection`: along
  the zero section, its Levi form is the tautological pairing of `TₓM` and `Hom(TₓM, Vₓ)`.

## References

* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, course notes,
  Université Grenoble Alpes (2018), Section 3 (the one-jet model of a Legendrian submanifold with
  values in its contact line).
* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §17 (connections and first jets).
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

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
  rw [funext (cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph hcov hsm hn)] at h
  exact (isContactDistribution_comap_mfderiv_iff_of_surjective hn
    (connectionDiffeomorph hcov hsm).isLocalDiffeomorph ENat.coe_top_add_one.le
    (connectionDiffeomorph hcov hsm).surjective).1 h

section ZeroSection

-- The splitting of a smooth connection needs `V` of class `C^(∞ + 1)`, which is `C^∞` but is not
-- found by instance search; the helpers below take it as an instance argument.

omit [I.Boundaryless] in
/-- Along the zero section, the splitting pulls `∇z - p` at the zero vector back to the Cartan form
at the zero jet. -/
private theorem splitCartanForm_zeroSection_mfderiv_connectionDiffeomorph
    [ContMDiffVectorBundle (∞ + 1) ℝ V I] (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V x).baseSet) (x : M)
    (ζ : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)) :
    splitCartanForm hcov
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x)
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (connectionDiffeomorph hcov hsm)
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) ζ) =
      cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) ζ := by
  have hθ := splitCartanForm_mfderiv_connectionDiffeomorph hcov hsm
    (by exact_mod_cast le_top) _ ζ
  -- The point `Φ_∇ 0ₓ = (z 0ₓ, ∇ 0ₓ)` of `hθ` is the zero vector over `x`.
  have h0 : ((value I ℝ x 0, covariantDerivative hcov x 0) :
      V x × (TangentSpace I x →L[ℝ] V x)) = 0 := by
    rw [map_zero, map_zero]
    rfl
  have key : ∀ y : V x × (TangentSpace I x →L[ℝ] V x), y = 0 →
      splitCartanForm hcov ⟨x, y⟩
          (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
            (connectionDiffeomorph hcov hsm)
            (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) ζ) =
        cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) ζ →
      splitCartanForm hcov
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x)
          (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
            (connectionDiffeomorph hcov hsm)
            (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) ζ) =
        cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) ζ := by
    rintro _ rfl h
    exact h
  exact key _ h0 hθ

/-- The differential of the connection splitting carries the Levi form of the Cartan distribution
at `j` to that of `ker (∇z - p)` at `q = Φ_∇ j`: if `w` represents the Levi form on `u` and `v`,
then `dΦ_∇ w` represents the Levi form on their images `u'` and `v'`. -/
private theorem distributionLeviForm_splitCartanDistribution_of_mfderiv
    [ContMDiffVectorBundle (∞ + 1) ℝ V I] (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V x).baseSet)
    {j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)}
    {q : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x)}
    (hq : connectionDiffeomorph hcov hsm j = q) (u v : cartanDistribution I ℝ V j)
    (u' v' : splitCartanDistribution hcov q)
    (hu : (u' : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) q) =
      mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (connectionDiffeomorph hcov hsm) j u)
    (hv : (v' : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) q) =
      mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (connectionDiffeomorph hcov hsm) j v)
    {w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j}
    (hw : Submodule.Quotient.mk w = distributionLeviForm (cartanDistribution I ℝ V) j u v) :
    distributionLeviForm (splitCartanDistribution hcov) q u' v' =
      Submodule.Quotient.mk (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (connectionDiffeomorph hcov hsm) j w) := by
  subst hq
  have hn : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- `Φ_∇` carries the Cartan distribution onto `ξ_∇`, so its differential carries the Levi form of
  -- the Cartan distribution to that of `ξ_∇` (`TauCeti.distributionLeviForm_mfderivRestrictEquiv`).
  have hloc := (connectionDiffeomorph hcov hsm).isLocalDiffeomorph j
  have hDf : ∀ᶠ z in 𝓝 j, cartanDistribution I ℝ V z =
      (splitCartanDistribution hcov (connectionDiffeomorph hcov hsm z)).comap
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (connectionDiffeomorph hcov hsm) z).toLinearMap :=
    Eventually.of_forall (cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph hcov hsm hn)
  have hnat := distributionLeviForm_mfderivRestrictEquiv
    (isContactDistribution_splitCartanDistribution (n := ∞) hcov hsm).isContMDiffDistribution
    hn hloc (by simp) hDf u v
  rw [← hw, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk] at hnat
  rw [← hnat]
  congr 2
  exacts [Subtype.ext (hu.trans (hloc.coe_mfderivRestrictEquiv_apply _ _ _).symm),
    Subtype.ext (hv.trans (hloc.coe_mfderivRestrictEquiv_apply _ _ _).symm)]

/-- **Along the zero section, the Levi form of `ker (∇z - p)` is the tautological pairing.** For
a smooth covariant derivative `∇` on a smooth real line bundle `V`, possibly nontrivial, write the
tangent vectors of `V ⊕ Hom(TM, V)` at the zero vector over `x` in the canonical splitting
`TₓM × (Vₓ × Hom(TₓM, Vₓ))` along the zero section. The vectors `(a, (0, B))` and `(a', (0, B'))`,
for `a, a' ∈ TₓM` and `B, B' : TₓM →L Vₓ`, lie in `ξ_∇ = ker (∇z - p)`, and `∇z - p` carries the
Levi form of `ξ_∇` on them to `B' a - B a' ∈ Vₓ`. So the Levi form pairs the tangent vector `a` of
the zero section with the vertical vector `B` to `B a`, and it vanishes on pairs of vectors tangent
to the zero section. It does not depend on `∇`. -/
theorem liftQ_distributionLeviForm_splitCartanDistribution_zeroSection
    (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V x).baseSet) (x : M)
    (a a' : TangentSpace I x) (B B' : TangentSpace I x →L[ℝ] V x) :
    (splitCartanDistribution hcov
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x)).liftQ
        (splitCartanForm hcov
            (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x) :
          TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
              (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x) →ₗ[ℝ]
            V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x).proj)
        (splitCartanDistribution_def hcov _).le
        (distributionLeviForm (splitCartanDistribution hcov)
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x)
          ⟨_, (zeroSectionTangentEquiv_symm_mem_splitCartanDistribution_iff hcov x a 0 B).2 rfl⟩
          ⟨_, (zeroSectionTangentEquiv_symm_mem_splitCartanDistribution_iff hcov x a' 0 B').2
            rfl⟩) =
      B' a - B a' := by
  -- The splitting of a smooth connection needs `V` of class `C^(∞ + 1)`, which is `C^∞`.
  have : ContMDiffVectorBundle (∞ + 1) ℝ V I := by rw [ENat.coe_top_add_one]; infer_instance
  -- Represent the Levi form of the Cartan distribution at the zero jet by a tangent vector `w`;
  -- the Levi form of `ξ_∇` is the class of `dΦ_∇ w`, on which `∇z - p` is the Cartan form of `w`.
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _
    (distributionLeviForm (cartanDistribution I ℝ V)
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)
      ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x a B⟩
      ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x a' B'⟩)
  have hn : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- `Φ_∇` fixes the zero section and sends `(a, j¹B)` to `(a, (0, B))`.
  rw [distributionLeviForm_splitCartanDistribution_of_mfderiv hcov hsm
    (connectionDiffeomorph_zeroSection hcov hsm x) _ _ _ _
    (mfderiv_connectionDiffeomorph_zeroSectionTangentEquiv_symm_ofDeriv hcov hsm hn x a B).symm
    (mfderiv_connectionDiffeomorph_zeroSectionTangentEquiv_symm_ofDeriv hcov hsm hn x a' B').symm
    hw]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [ContinuousLinearMap.coe_coe, splitCartanForm_zeroSection_mfderiv_connectionDiffeomorph]
  -- The Levi form of the Cartan distribution there is the tautological pairing.
  have hc := liftQ_distributionLeviForm_cartanDistribution_zeroSection x a a' B B'
  rw [← hw, Submodule.mkQ_apply, Submodule.liftQ_apply, ContinuousLinearMap.coe_coe] at hc
  exact hc

end ZeroSection

end TauCeti.FirstJetBundle

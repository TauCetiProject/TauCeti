/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Integral
public import TauCeti.Geometry.Manifold.Orientation.Prod

/-!
# The fundamental chain of a product manifold

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `m`, with an
adapted pseudo-gradient `X` and orientation data `𝔬` for its integral Morse complex, and likewise
`g`, `Y`, `𝔬'` on `N` of dimension `n`. On `M × N` the separated sum `f ∘ Prod.fst + g ∘ Prod.snd`
carries the product field and the product orientation data `𝔬.prod 𝔬'`
(`TauCeti.MorseOrientation.prod`), which orient the unstable manifold of `(p, q)` by that of `p`
followed by that of `q`. Orientations `oM` of `M` and `oN` of `N` give the product orientation
`oM.prodChartedSpaceProd oN` of `M × N` (`TauCeti.Manifold.Orientation.prodChartedSpaceProd`),
which lists the tangent directions of `M` before those of `N`. This file shows that the integral
Morse fundamental chain (`TauCeti.IsAdaptedPseudoGradient.signedMorseFundamentalChain`) of the
product is the cross product of the fundamental chains of the factors:

`[M × N] = [M] × [N]`

(`TauCeti.IsAdaptedPseudoGradient.signedMorseFundamentalChain_prod`), under the identification of
the Morse chains of the separated sum with the tensor product of the Morse chains of the summands
(`TauCeti.morseChainProdEquiv`). No transversality is assumed.

The critical points of top index `m + n` of the separated sum are the pairs of critical points of
top indices `m` and `n`. At such a pair the unstable frame of the product is the product of the
unstable frames of the factors
(`TauCeti.IsAdaptedPseudoGradient.unstableFrame_prod_prodNegativeEquiv_symm`), so the unstable
orientation of `(p, q)` is the product of the unstable orientations of `p` and `q`
(`TauCeti.IsAdaptedPseudoGradient.unstableOrientation_prod`). It agrees with the product
orientation `oM × oN` exactly when the unstable orientations of `p` and `q` both agree or both
disagree with `oM` and `oN` (`Orientation.prod_eq_prod_iff`), so the fundamental signs multiply:
`σ(p, q) = σ(p) σ(q)` (`TauCeti.IsAdaptedPseudoGradient.fundamentalSign_prod`). At the other
critical points both sides vanish, since one of the factors has less than top index.

In particular, on the two-torus `S¹ × S¹` the cross product `[S¹] × [S¹]` on which the Morse cup
products of `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus` are evaluated is the Morse
fundamental chain of the torus for the product orientation.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `unstableOrientation_prod`: the unstable orientation of a pair of critical points of top index is
  the product of their unstable orientations.
* `fundamentalSign_prod`: the fundamental sign of a pair is the product of the fundamental signs.
* `signedMorseFundamentalChain_prod`: the fundamental chain of the product is the cross product of
  the fundamental chains.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds) and §3,
  Exercise 2 (the Morse complex of a product).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 15 (product
  orientations).
-/

public section

open Function Module Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N]

/-- Let `o` be an orientation of `C` which `L : C ≃ A × B` carries to the product `op × oq`. Then
`o` is carried along `L` followed by `Fp × Fq` to the product of the orientations carried by `Fp`
and `Fq`, up to the recasting of index types. -/
-- This is the computation behind `TauCeti.IsAdaptedPseudoGradient.unstableOrientation_prod`, stated
-- on abstract spaces: on the tangent spaces of the product, whose module structures are those of
-- the model `E × E'`, `rw` and `simp` cannot carry it out, so it is applied there by `exact`.
private theorem map_trans_prodCongr_reindex {C A B V W : Type*} [AddCommGroup C] [Module ℝ C]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Free ℝ A] [Module.Finite ℝ A] [Module.Free ℝ B]
    [Module.Finite ℝ B] [Module.Free ℝ V] [Module.Finite ℝ V] [Module.Free ℝ W] [Module.Finite ℝ W]
    {a b c d d' e : ℕ} (L : C ≃ₗ[ℝ] A × B) (Fp : A ≃ₗ[ℝ] V) (Fq : B ≃ₗ[ℝ] W)
    {o : Orientation ℝ C (Fin c)} {op : Orientation ℝ A (Fin a)} {oq : Orientation ℝ B (Fin b)}
    {hA : finrank ℝ A = a} {hB : finrank ℝ B = b} {hc : c = a + b}
    (ho : Orientation.map (Fin c) L o =
      Orientation.reindex ℝ (A × B) (finCongr hc.symm) (op.prod oq hA hB))
    (hce : c = e) (hp : a = d) (hq : b = d') (he : d + d' = e) (hV : finrank ℝ V = d)
    (hW : finrank ℝ W = d') :
    Orientation.map (Fin e) (L.trans (Fp.prodCongr Fq)) (Orientation.reindex ℝ C (finCongr hce) o) =
      Orientation.reindex ℝ (V × W) (finCongr he)
        ((Orientation.map (Fin d) Fp (Orientation.reindex ℝ A (finCongr hp) op)).prod
          (Orientation.map (Fin d') Fq (Orientation.reindex ℝ B (finCongr hq) oq)) hV hW) := by
  rw [Orientation.map_reindex, Orientation.map_trans, ho]
  subst hc hce hp hq
  simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply, Orientation.map_prod]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y}

/-- **The unstable orientation of a product.** At a pair `(p, q)` of critical points of top indices,
the unstable orientation of `(p, q)` for the product orientation data is the product of the
unstable orientations of `p` and `q`, the tangent directions of `M` first. -/
theorem unstableOrientation_prod (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
    (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y) {p : criticalPoints 𝓘(ℝ, E) f}
    {q : criticalPoints 𝓘(ℝ, E') g} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    (hq : manifoldMorseIndex 𝓘(ℝ, E') g q = finrank ℝ E')
    (hpq : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)
      ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
        (p, q) : M × N) = finrank ℝ (E × E')) :
    (hX.prod hY).unstableOrientation (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable) hpq =
      Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, E) (p : M) × TangentSpace 𝓘(ℝ, E') (q : N))
        (finCongr finrank_prod.symm)
        ((hX.unstableOrientation 𝔬 hp).prod (hY.unstableOrientation 𝔬' hq) rfl rfl) := by
  set Fp := LinearEquiv.ofBijective (hX.unstableFrame (𝔬.chart p) p).toLinearMap
    (bijective_unstableFrame_self 𝔬 hp)
  set Fq := LinearEquiv.ofBijective (hY.unstableFrame (𝔬'.chart q) q).toLinearMap
    (bijective_unstableFrame_self 𝔬' hq)
  -- At `(p, q)` the unstable frame of the product, read in the coordinates of negative weight of
  -- the two charts, is the product of the unstable frames of the factors.
  have hF : LinearEquiv.ofBijective ((hX.prod hY).unstableFrame
        ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q)))
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q) : M × N)).toLinearMap (bijective_unstableFrame_self _ hpq) =
      ((𝔬.chart p).prodNegativeEquiv (𝔬'.chart q)).trans (Fp.prodCongr Fq) := by
    refine LinearEquiv.ext fun v ↦ ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := ((𝔬.chart p).prodNegativeEquiv (𝔬'.chart q)).symm.surjective v
    refine (LinearEquiv.ofBijective_apply _ _).trans ((unstableFrame_prod_prodNegativeEquiv_symm
      (𝔬.coord_mfderiv_chart p) (𝔬'.coord_mfderiv_chart q) hf hg
      (hX.mem_unstableSet_self p.property) (hY.mem_unstableSet_self q.property) a b).trans ?_)
    exact Eq.symm ((LinearEquiv.trans_apply _).trans ((congrArg _
      (LinearEquiv.apply_symm_apply _ _)).trans ((LinearEquiv.prodCongr_apply _ _ _).trans
        (Prod.ext (LinearEquiv.ofBijective_apply _ _) (LinearEquiv.ofBijective_apply _ _)))))
  rw [unstableOrientation_def (hX := hX.prod hY), hF, unstableOrientation_def 𝔬 hp,
    unstableOrientation_def 𝔬' hq]
  exact map_trans_prodCongr_reindex ((𝔬.chart p).prodNegativeEquiv (𝔬'.chart q)) Fp Fq
    (hc := (𝔬.chart p).manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd (𝔬'.chart q))
    MorseChart.map_prodNegativeEquiv_prodOrientation hpq hp hq _ rfl rfl

/-- **The fundamental sign of a product.** For the product orientation data and the product
orientation of `M × N`, the fundamental sign of the critical point `(p, q)` of the separated sum is
the product of the fundamental signs of `p` and `q`. -/
theorem fundamentalSign_prod (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
    (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (oN : Manifold.Orientation 𝓘(ℝ, E') N (Fin (finrank ℝ E'))) (p : criticalPoints 𝓘(ℝ, E) f)
    (q : criticalPoints 𝓘(ℝ, E') g) :
    (hX.prod hY).fundamentalSign (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (oM.prodChartedSpaceProd oN)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q)) =
      hX.fundamentalSign 𝔬 oM p * hY.fundamentalSign 𝔬' oN q := by
  have hind := (𝔬.chart p).manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd (𝔬'.chart q)
  have hp' : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ finrank ℝ E := manifoldMorseIndex_le_finrank
  have hq' : manifoldMorseIndex 𝓘(ℝ, E') g q ≤ finrank ℝ E' := manifoldMorseIndex_le_finrank
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E ∧
    manifoldMorseIndex 𝓘(ℝ, E') g q = finrank ℝ E'
  swap
  · -- Below the top index in a factor, the index of `(p, q)` is below the top index too.
    have hne : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q) : M × N) ≠ finrank ℝ (E × E') := by
      rw [coe_criticalPointsCompFstAddCompSndEquiv_symm, hind, finrank_prod]
      omega
    rw [fundamentalSign_of_morseIndex_ne (hX := hX.prod hY) hne]
    rcases not_and_or.1 hpq with hp | hq
    · rw [fundamentalSign_of_morseIndex_ne (hX := hX) hp, zero_mul]
    · rw [fundamentalSign_of_morseIndex_ne (hX := hY) hq, mul_zero]
  obtain ⟨hp, hq⟩ := hpq
  have hpq : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)
      ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
        (p, q) : M × N) = finrank ℝ (E × E') := by
    rw [coe_criticalPointsCompFstAddCompSndEquiv_symm, hind, hp, hq, finrank_prod]
  -- The unstable orientation of `(p, q)` is that of the product orientation exactly when the
  -- unstable orientations of `p` and `q` agree or disagree with `oM` and `oN` simultaneously.
  have key : (hX.prod hY).unstableOrientation (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        hpq = (oM.prodChartedSpaceProd oN).orientationAt
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q) : M × N) ↔
      (hX.unstableOrientation 𝔬 hp = oM.orientationAt p ↔
        hY.unstableOrientation 𝔬' hq = oN.orientationAt q) := by
    rw [unstableOrientation_prod (hX := hX) (hY := hY) hf hg 𝔬 𝔬' hp hq hpq,
      Manifold.Orientation.orientationAt_prodChartedSpaceProd]
    -- The comparison of products, stated on the model spaces `E` and `E'`, whose instances are
    -- found directly, and applied to the tangent spaces at `p` and `q`, which are these spaces.
    have hiff (a c : Orientation ℝ E (Fin (finrank ℝ E)))
        (b d : Orientation ℝ E' (Fin (finrank ℝ E'))) :
        Orientation.reindex ℝ (E × E') (finCongr finrank_prod.symm) (a.prod b rfl rfl) =
            Orientation.reindex ℝ (E × E') (finCongr finrank_prod.symm) (c.prod d rfl rfl) ↔
          (a = c ↔ b = d) :=
      (Orientation.reindex ℝ (E × E') _).injective.eq_iff.trans (Orientation.prod_eq_prod_iff _ _)
    exact hiff _ _ _ _
  rw [fundamentalSign_of_morseIndex_eq (hX := hX.prod hY) hpq,
    fundamentalSign_of_morseIndex_eq (hX := hX) hp, fundamentalSign_of_morseIndex_eq (hX := hY) hq]
  by_cases h₁ : hX.unstableOrientation 𝔬 hp = oM.orientationAt p <;>
    by_cases h₂ : hY.unstableOrientation 𝔬' hq = oN.orientationAt q <;>
    simp only [key, h₁, h₂] <;> simp

/-- **The fundamental chain of a product is the cross product of the fundamental chains.** For the
product orientation data and the product orientation of `M × N`, the integral Morse fundamental
chain of the separated sum corresponds to `[M] ⊗ [N]` under the identification of the Morse chains
of the separated sum with the tensor product of the Morse chains of the summands. -/
theorem signedMorseFundamentalChain_prod (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
    (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (oN : Manifold.Orientation 𝓘(ℝ, E') N (Fin (finrank ℝ E'))) (R : Type*) [CommRing R] :
    (hX.prod hY).signedMorseFundamentalChain (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (oM.prodChartedSpaceProd oN) (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      (morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).symm
        (hX.signedMorseFundamentalChain 𝔬 oM hf R ⊗ₜ
          hY.signedMorseFundamentalChain 𝔬' oN hg R) := by
  ext P
  obtain ⟨⟨p, q⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable
    hY.mdifferentiable).symm.surjective P
  rw [signedMorseFundamentalChain_apply (hX := hX.prod hY),
    fundamentalSign_prod (hX := hX) (hY := hY) hf hg]
  simp only [Int.cast_mul, morseChainProdEquiv_def, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm, Finsupp.domLCongr_symm, LinearEquiv.trans_apply,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, finsuppTensorFinsupp'_apply_apply, signedMorseFundamentalChain_apply]

end IsAdaptedPseudoGradient

end TauCeti

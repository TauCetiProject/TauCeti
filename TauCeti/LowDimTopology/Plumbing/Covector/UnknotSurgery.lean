/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.Algebra.Homology.SquareZero.SurgeryCone
public import TauCeti.LowDimTopology.Plumbing.Covector.OneVertex

/-!
# The lattice complex of one vertex is the surgery mapping cone of the unknot

The boundary of the one-vertex plumbing with framing `n` (`TauCeti.oneVertexPlumbing n`) is the
`n`-surgery on the unknot. This file identifies, at the chain level, its completed lattice complex
over `𝔽₂[[U]]` (`TauCeti.PlumbingGraph.completedCovectorDifferential`) with the completed integer
surgery mapping cone of the unknot. By the integer surgery formula of Ozsváth and Szabó, in the
completed form of Manolescu and Ozsváth, the homology of this cone is the completed minus Heegaard
Floer homology of the surgery; that formula is not formalized here.

**The surgery cone of the unknot.** The knot complex of the unknot has a single generator `x` in
Alexander grading `0`. Its subcomplex `A_s = C{max(i, j - s) ≤ 0}` is the free module on the cell
`[x, m, m]` with `m = min(0, s)`, the vertical map `v_s` sends this cell to `U ^ (-m) x` and the
horizontal map `h_s` to `U ^ (s - m) x`. For the genus-zero diagram of the unknot this is
`TauCeti.HeegaardRegionSystem.range_knotSurgeryMaps_genusZero`. So, completing over power series,
`A_s` and `B_s` are copies of `R[[U]]` with zero differential, `v_s` is multiplication by
`U ^ max(0, -s)` and `h_s : A_s → B_{s + n}` multiplication by `U ^ max(0, s)`. The map
`𝔻 = ∏ v_s + ∏ h_s` of the surgery mapping cone (`TauCeti.surgeryConeMap`) is then
`TauCeti.unknotSurgeryConeMap R n`, with

`(𝔻 a)_t = U ^ max(0, -t) a_t + U ^ max(0, t - n) a_{t - n}`
(`TauCeti.unknotSurgeryConeMap_apply`),

and the cone is `LinearMap.mappingCone 0 0 𝔻`, the differential `(a, b) ↦ (0, 𝔻 a)` on
`(∏_s A_s) × (∏_s B_s)`.

**The lattice complex of one vertex.** The characteristic covectors of the `n`-framed vertex are
the integers `K_s = 2 s - n` for `s ∈ ℤ` (`TauCeti.oneVertexCovector`), and the generators are
`[K_s, ∅]` and `[K_s, {v}]`. The differential of a one-dimensional generator is

`∂ [K_s, {v}] = U ^ max(0, -s) [K_s, ∅] + U ^ max(0, s) [K_{s + n}, ∅]`

(`TauCeti.covectorDifferentialOnGenerator_oneVertexPlumbing_singleton`).

So sending a completed chain `c` to the families `a_s = c [K_s, {v}]` and `b_s = c [K_s, ∅]`
(`TauCeti.oneVertexCompletedCovectorChainEquiv`) matches `[K_s, {v}]` with the generator of `A_s`
and `[K_s, ∅]` with that of `B_s`, the term `U ^ max(0, -s) [K_s, ∅]` with `v_s` and the term
`U ^ max(0, s) [K_{s + n}, ∅]` with `h_s`. This isomorphism of `𝔽₂[[U]]`-modules is an isomorphism
of complexes onto the surgery mapping cone of the unknot
(`TauCeti.oneVertexCompletedCovectorChainEquiv_completedCovectorDifferential`). The completed chains
are arbitrary functions on the generators, and the cone is built from direct products, so no
support condition is lost on either side. Consequently the completed lattice homology of the
`n`-framed vertex is the homology of the cone, `ker 𝔻 × coker 𝔻`
(`TauCeti.oneVertexCompletedCovectorHomologyEquiv`).

For `n = -1` the boundary is the three-sphere, and the completed lattice homology is a single
`𝔽₂[[U]]`-tower (`TauCeti.powerSeriesEquivOneVertexPlumbingNegOneCompletedCovectorHomology`).

## Main definitions

* `TauCeti.unknotSurgeryConeMap R n`: the map `𝔻 = ∏ v_s + ∏ h_s` of the completed `n`-surgery
  mapping cone of the unknot over `R[[U]]`.
* `TauCeti.oneVertexCompletedCovectorChainEquiv n`: the completed lattice chains of the `n`-framed
  vertex, identified with the chains `(∏_s A_s) × (∏_s B_s)` of the surgery mapping cone.

## Main results

* `TauCeti.oneVertexCompletedCovectorChainEquiv_completedCovectorDifferential`: this
  identification carries the completed lattice differential to the differential of the surgery
  mapping cone of the unknot.
* `TauCeti.oneVertexCompletedCovectorHomologyEquiv`: the completed lattice homology of the
  `n`-framed vertex is the homology `ker 𝔻 × coker 𝔻` of that cone.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) (the complexes `A_s`
  and `B`, the maps `v_s` and `h_s`, and the mapping cone).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the completed mapping cone over power
  series, in the minus convention).
* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962) (the completed lattice complex on the
  generators `[K, E]` over `𝔽[[U]]`, and its comparison with surgery complexes).
-/

public section

open LinearMap PowerSeries

namespace TauCeti

/-! ### The surgery mapping cone of the unknot -/

section Unknot

variable (R : Type*) [CommRing R] (n : ℤ)

/-- The map `𝔻 = ∏ v_s + ∏ h_s : ∏_s A_s → ∏_s B_s` of the completed `n`-surgery mapping cone of
the unknot over `R[[U]]`: every `A_s` and `B_s` is `R[[U]]`, the vertical map `v_s` is
multiplication by `U ^ max(0, -s)` and the horizontal map `h_s : A_s → B_{s + n}` is multiplication
by `U ^ max(0, s)`. -/
noncomputable def unknotSurgeryConeMap :
    (ℤ → PowerSeries R) →ₗ[PowerSeries R] ℤ → PowerSeries R :=
  surgeryConeMap (S := PowerSeries R) (A := fun _ : ℤ => PowerSeries R)
    (B := fun _ : ℤ => PowerSeries R) (n := n)
    (fun s => (X : PowerSeries R) ^ (-s).toNat • LinearMap.id)
    (fun s => (X : PowerSeries R) ^ s.toNat • LinearMap.id)

/-- The component of `𝔻 a` at `t` is `U ^ max(0, -t) a_t + U ^ max(0, t - n) a_{t - n}`: the
vertical map out of `A_t` and the horizontal map out of `A_{t - n}`. -/
@[simp]
theorem unknotSurgeryConeMap_apply (a : ℤ → PowerSeries R) (t : ℤ) :
    unknotSurgeryConeMap R n a t = X ^ (-t).toNat * a t + X ^ (t - n).toNat * a (t - n) := by
  have h := surgeryConeMap_apply_add (S := PowerSeries R) (A := fun _ : ℤ => PowerSeries R)
    (B := fun _ : ℤ => PowerSeries R) (n := n)
    (fun s => (X : PowerSeries R) ^ (-s).toNat • LinearMap.id)
    (fun s => (X : PowerSeries R) ^ s.toNat • LinearMap.id) a (t - n)
  rw [sub_add_cancel] at h
  simpa [unknotSurgeryConeMap] using h

end Unknot

/-! ### The comparison -/

/-- The generators `[K_s, {v}]` of the `n`-framed vertex, labelled `Sum.inl s`, and `[K_s, ∅]`,
labelled `Sum.inr s`. -/
private def oneVertexCubeEquiv (n : ℤ) : ℤ ⊕ ℤ ≃ (oneVertexPlumbing n).CovectorCube where
  toFun := Sum.elim (fun s => ⟨oneVertexCovector n s, {0}⟩) (fun s => ⟨oneVertexCovector n s, ∅⟩)
  invFun C := if C.directions = ∅ then .inr ((C.covector.val 0 + n) / 2)
    else .inl ((C.covector.val 0 + n) / 2)
  left_inv x := by
    rcases x with s | s
    · simp only [Sum.elim_inl, (Finset.singleton_nonempty _).ne_empty, ite_false,
        oneVertexCovector_val]
      congr 1
      omega
    · simp only [Sum.elim_inr, ite_true, oneVertexCovector_val]
      congr 1
      omega
  right_inv C := by
    obtain ⟨s, rfl | rfl⟩ := exists_oneVertexCovector_covectorCube_eq C <;> simp

/-- **The completed lattice chains of the `n`-framed vertex are the chains of the surgery mapping
cone of the unknot.** A completed chain `c` goes to the families `a_s = c [K_s, {v}]`, the
components on `∏_s A_s`, and `b_s = c [K_s, ∅]`, the components on `∏_s B_s`. -/
noncomputable def oneVertexCompletedCovectorChainEquiv (n : ℤ) :
    (oneVertexPlumbing n).CompletedCovectorChain ≃ₗ[PowerSeries (ZMod 2)]
      (ℤ → PowerSeries (ZMod 2)) × (ℤ → PowerSeries (ZMod 2)) :=
  LinearEquiv.funCongrLeft _ _ (oneVertexCubeEquiv n) ≪≫ₗ
    LinearEquiv.sumArrowLequivProdArrow ℤ ℤ _ _

@[simp]
theorem oneVertexCompletedCovectorChainEquiv_apply_fst (n : ℤ)
    (c : (oneVertexPlumbing n).CompletedCovectorChain) (s : ℤ) :
    (oneVertexCompletedCovectorChainEquiv n c).1 s = c ⟨oneVertexCovector n s, {0}⟩ :=
  (rfl)

@[simp]
theorem oneVertexCompletedCovectorChainEquiv_apply_snd (n : ℤ)
    (c : (oneVertexPlumbing n).CompletedCovectorChain) (s : ℤ) :
    (oneVertexCompletedCovectorChainEquiv n c).2 s = c ⟨oneVertexCovector n s, ∅⟩ :=
  (rfl)

@[simp]
theorem oneVertexCompletedCovectorChainEquiv_symm_apply_singleton (n : ℤ)
    (x : (ℤ → PowerSeries (ZMod 2)) × (ℤ → PowerSeries (ZMod 2))) (s : ℤ) :
    (oneVertexCompletedCovectorChainEquiv n).symm x ⟨oneVertexCovector n s, {0}⟩ = x.1 s :=
  congrArg (fun y => y.1 s) ((oneVertexCompletedCovectorChainEquiv n).apply_symm_apply x)

@[simp]
theorem oneVertexCompletedCovectorChainEquiv_symm_apply_empty (n : ℤ)
    (x : (ℤ → PowerSeries (ZMod 2)) × (ℤ → PowerSeries (ZMod 2))) (s : ℤ) :
    (oneVertexCompletedCovectorChainEquiv n).symm x ⟨oneVertexCovector n s, ∅⟩ = x.2 s :=
  congrArg (fun y => y.2 s) ((oneVertexCompletedCovectorChainEquiv n).apply_symm_apply x)

/-- **The completed lattice complex of the `n`-framed vertex is the surgery mapping cone of the
unknot.** Under `TauCeti.oneVertexCompletedCovectorChainEquiv`, the completed lattice differential
becomes the differential `(a, b) ↦ (0, 𝔻 a)` of the mapping cone of
`𝔻 = TauCeti.unknotSurgeryConeMap (ZMod 2) n`. -/
theorem oneVertexCompletedCovectorChainEquiv_completedCovectorDifferential (n : ℤ)
    (c : (oneVertexPlumbing n).CompletedCovectorChain) :
    oneVertexCompletedCovectorChainEquiv n
        ((oneVertexPlumbing n).completedCovectorDifferential c) =
      mappingCone 0 0 (unknotSurgeryConeMap (ZMod 2) n)
        (oneVertexCompletedCovectorChainEquiv n c) := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · simp
  · simp [completedCovectorDifferential_oneVertexPlumbing_apply_empty]

/-- The identification of the completed lattice chains with the chains of the cone intertwines the
two differentials. -/
theorem oneVertexCompletedCovectorChainEquiv_comp_completedCovectorDifferential (n : ℤ) :
    (oneVertexCompletedCovectorChainEquiv n).toLinearMap ∘ₗ
        (oneVertexPlumbing n).completedCovectorDifferential =
      mappingCone 0 0 (unknotSurgeryConeMap (ZMod 2) n) ∘ₗ
        (oneVertexCompletedCovectorChainEquiv n).toLinearMap :=
  LinearMap.ext (oneVertexCompletedCovectorChainEquiv_completedCovectorDifferential n)

/-- **The completed lattice homology of the `n`-framed vertex is the homology of the surgery
mapping cone of the unknot**, `ker 𝔻 × coker 𝔻` for `𝔻 = TauCeti.unknotSurgeryConeMap (ZMod 2) n`:
the class of a completed cycle `c` goes to its components `c [K_s, {v}]`, which lie in `ker 𝔻`, and
to the class of its components `c [K_s, ∅]` (`oneVertexCompletedCovectorHomologyEquiv_mk`). -/
noncomputable def oneVertexCompletedCovectorHomologyEquiv (n : ℤ) :
    (oneVertexPlumbing n).completedCovectorDifferential.homology
        (oneVertexPlumbing n).completedCovectorDifferential_comp_self ≃ₗ[PowerSeries (ZMod 2)]
      ker (unknotSurgeryConeMap (ZMod 2) n) ×
        ((ℤ → PowerSeries (ZMod 2)) ⧸ range (unknotSurgeryConeMap (ZMod 2) n)) :=
  (oneVertexCompletedCovectorChainEquiv n).homologyEquiv _ (mappingCone_zero_zero_comp_self _)
      (oneVertexCompletedCovectorChainEquiv_comp_completedCovectorDifferential n) ≪≫ₗ
    mappingConeZeroZeroHomologyEquiv _

/-- The class of a completed cycle `c` goes to the family of its components `c [K_s, {v}]` in
`ker 𝔻` and to the class of the family of its components `c [K_s, ∅]` in `coker 𝔻`. -/
theorem oneVertexCompletedCovectorHomologyEquiv_mk (n : ℤ)
    (c : ker (oneVertexPlumbing n).completedCovectorDifferential) :
    oneVertexCompletedCovectorHomologyEquiv n (Submodule.Quotient.mk c) =
      (⟨(oneVertexCompletedCovectorChainEquiv n c).1, by
          have := congrArg Prod.snd
            (oneVertexCompletedCovectorChainEquiv_completedCovectorDifferential n c)
          simpa [c.property] using this.symm⟩,
        Submodule.Quotient.mk (oneVertexCompletedCovectorChainEquiv n c).2) := by
  simp [oneVertexCompletedCovectorHomologyEquiv]

end TauCeti

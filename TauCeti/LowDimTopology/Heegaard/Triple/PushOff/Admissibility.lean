/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Basic

/-!
# Periodic domains and weak admissibility of the push-off triple

Let `(Σ, α, β, γ, z)` be the push-off triple `TauCeti.HeegaardRegionSystem.pushOffTriple` of a
pointed Heegaard diagram `H = (Σ, α, β, z)`: every `γⱼ` is a small push-off of `βⱼ` with a finger
back across `βⱼ`. Ozsváth and Szabó use this triple to compare the Floer complexes of `(α, β)` and
`(α, γ)` by the triangle map at the top generator `Θ` of `(β, γ)`, and the count defining that map
is finite when the triple is weakly admissible. This file shows that the triple inherits weak
admissibility from `H`, by describing its periodic domains.

* **The regions of `H`.** Erasing the `γ`-curves merges every region of the triple into a region
  of `H`: the regions of `H` stay as they are, and every piece of the thin region between `βⱼ` and
  `γⱼ` joins the region of `H` across `γⱼ`
  (`TauCeti.HeegaardRegionSystem.pushOffAlphaBetaRegion`). A domain of `H` read through this map
  has no `γ`-boundary, and it is a periodic domain of `(α, β)` in the triple exactly when it is a
  periodic domain of `H`
  (`TauCeti.HeegaardRegionSystem.comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains_iff`).
* **Restriction.** Conversely the restriction of a triply periodic domain to the regions of `H` is
  a periodic domain of `H`
  (`comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple`): its `α`-boundary is
  that of the triply periodic domain, and its `β`-boundary along `βⱼ` collects the multiplicities
  of both `βⱼ` and `γⱼ` in the boundary.
* **Decomposition.** Every triply periodic domain `P` is the periodic domain of `H` it restricts
  to, read in the triple, plus `cⱼ` copies of the thin annulus between `βⱼ` and `γⱼ`, where `cⱼ`
  is the multiplicity of `γⱼ` in `∂P`
  (`TauCeti.HeegaardRegionSystem.eq_comp_add_sum_of_mem_triplyPeriodicDomains_pushOffTriple`). So
  every triply periodic domain is a sum of doubly periodic domains
  (`TauCeti.HeegaardRegionSystem.pushOffTriple_doublyPeriodicDomains_eq_triplyPeriodicDomains`).
* **Triangle domains with two common corners.** Two triangle domains of the push-off triple with
  corners `x`, `y`, `w` and `x`, `y`, `w'` differ by a domain of `(α, γ)` from `w'` to `w` plus a
  periodic domain of `(β, γ)`
  (`exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple`):
  the `β`-boundary of their difference is a sum of whole `β`-curves, which a sum of thin annuli
  removes, since the thin annulus along `βⱼ` has `β`-boundary `-βⱼ`
  (`pushOffTriple_betaBoundary_sum_smul_pushOffStrip_sub_pushOffBigon`).
* **Weak admissibility.** The thin annulus between `βⱼ` and `γⱼ` has multiplicity `-1` on the
  bigon of the finger and `1` on the other pieces, so it has both signs. Hence the push-off triple
  is weakly admissible exactly when `H` is
  (`TauCeti.HeegaardRegionSystem.weaklyAdmissible_pushOffTriple_iff`). Then every coset of the
  triply periodic domains contains only finitely many nonnegative domains
  (`TauCeti.HeegaardTripleRegionSystem.WeaklyAdmissible.finite_setOf_nonneg_sub_mem`), so there
  are only finitely many nonnegative triangle domains with given corners and basepoint
  multiplicities.

## Main definitions

* `TauCeti.HeegaardRegionSystem.pushOffAlphaBetaRegion`: the region of `H` containing a region of
  the push-off triple.

## Main results

* `TauCeti.HeegaardRegionSystem.comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains_iff`:
  the periodic domains of `H` are the periodic domains of `(α, β)` in the triple.
* `comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple`:
  triply periodic domains restrict to periodic domains of `H`.
* `TauCeti.HeegaardRegionSystem.eq_comp_add_sum_of_mem_triplyPeriodicDomains_pushOffTriple`:
  the decomposition of a triply periodic domain into a periodic domain of `H` and thin annuli.
* `TauCeti.HeegaardRegionSystem.pushOffTriple_doublyPeriodicDomains_eq_triplyPeriodicDomains`:
  every triply periodic domain of the push-off triple is a sum of doubly periodic domains.
* `exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple`:
  two triangle domains with the same corners `x` and `y` differ by a domain of `(α, γ)` up to a
  periodic domain of `(β, γ)`.
* `TauCeti.HeegaardRegionSystem.weaklyAdmissible_pushOffTriple_iff`: the push-off triple is weakly
  admissible exactly when `H` is.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Definition 8.8 (weak admissibility of
  a pointed Heegaard triple) and §9 (the triple in which `γ` is a small isotopic translate of `β`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

/-! ### The regions of `H` -/

section Region

variable (H) in
/-- The region of `H` containing a region of the push-off triple once the `γ`-curves are erased:
a region `Sum.inl r` of `H` is `r`, and a piece of the thin region between `βⱼ` and `γⱼ` joins the
region of `H` across `γⱼ`. That is the region to the right of the `β`-arc of `H` starting at the
point where the piece starts, except for the bigon of the finger starting at `θⱼ⁰`, which lies to
the left of `βⱼ` and joins the region to the left of the `β`-arc of `H` starting at `pⱼ`. -/
def pushOffAlphaBetaRegion (p : Fin n → Point) : Region ⊕ (Point ⊕ Fin n × Fin 2) → Region :=
  Sum.elim id (Sum.elim H.betaRight fun x => if x.2 = 0 then H.betaLeft (p x.1) else
    H.betaRight (p x.1))

variable (p : Fin n → Point)

@[simp]
theorem pushOffAlphaBetaRegion_inl (r : Region) : H.pushOffAlphaBetaRegion p (.inl r) = r :=
  (rfl)

@[simp]
theorem pushOffAlphaBetaRegion_inr_inl (q : Point) :
    H.pushOffAlphaBetaRegion p (.inr (.inl q)) = H.betaRight q :=
  (rfl)

/-- The bigon of the finger of `γⱼ` lies in the region of `H` to the left of the `β`-arc starting
at `pⱼ`. -/
@[simp]
theorem pushOffAlphaBetaRegion_inr_inr_zero (j : Fin n) :
    H.pushOffAlphaBetaRegion p (.inr (.inr (j, 0))) = H.betaLeft (p j) :=
  (rfl)

@[simp]
theorem pushOffAlphaBetaRegion_inr_inr_one (j : Fin n) :
    H.pushOffAlphaBetaRegion p (.inr (.inr (j, 1))) = H.betaRight (p j) :=
  (rfl)

/-- Every region of `H` is the region of `H` containing itself. -/
@[simp]
theorem pushOffAlphaBetaRegion_comp_inl : H.pushOffAlphaBetaRegion p ∘ Sum.inl = id :=
  (rfl)

variable {p} {hp : ∀ j, H.beta (p j) = j}

/-- The piece ending at a point `q` of `α ∩ β` lies in the region of `H` to the right of the old
`β`-arc ending at `q`. -/
@[simp]
theorem pushOffAlphaBetaRegion_inr_pushOffBetaNext_symm_inl (q : Point) :
    H.pushOffAlphaBetaRegion p (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) =
      H.betaRight (H.betaNext.symm q) := by
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, hq⟩
  · rw [h, pushOffAlphaBetaRegion_inr_inl]
  · rw [h, pushOffAlphaBetaRegion_inr_inr_one, hq]

/-- A domain of `H` read in the push-off triple has no `γ`-boundary: the two sides of every
`γ`-arc lie in the same region of `H`. -/
@[simp]
theorem gammaBoundary_comp_pushOffAlphaBetaRegion (D : Region → ℤ) :
    (H.pushOffTriple p hp).gammaBoundary (D ∘ H.pushOffAlphaBetaRegion p) = 0 := by
  funext y
  rcases y with ⟨j, k⟩ | q
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp
  · simp

/-- On the short `α`-arc between a positive crossing `q` and its copy `q'`, the `α`-boundary of a
domain of `H` read in the push-off triple is its `α`-boundary on the arc of `H` starting at `q`. -/
private theorem alphaBoundary_comp_pushOffAlphaBetaRegion_pushOffAlphaFirst_of_isPositiveCrossing
    (D : Region → ℤ) {q : Point} (hq : H.IsPositiveCrossing q) :
    (H.pushOffTriple p hp).alphaBoundary (D ∘ H.pushOffAlphaBetaRegion p)
        (H.pushOffAlphaFirst q) = H.alphaBoundary D q := by
  obtain ⟨-, -, h₃, h₄⟩ := H.isPositiveCrossing_iff.1 hq
  simp [pushOffTriple_alphaLeft_pushOffAlphaFirst_of_isPositiveCrossing hq,
    pushOffTriple_alphaRight_pushOffAlphaFirst_of_isPositiveCrossing hq, h₃, h₄]

/-- On the short `α`-arc between the copy `q'` of a negative crossing `q` and `q`, the `α`-boundary
of a domain of `H` read in the push-off triple is its `α`-boundary on the arc of `H` ending at
`q`. -/
private theorem
    alphaBoundary_comp_pushOffAlphaBetaRegion_pushOffAlphaFirst_of_not_isPositiveCrossing
    (D : Region → ℤ) {q : Point} (hq : ¬H.IsPositiveCrossing q) :
    (H.pushOffTriple p hp).alphaBoundary (D ∘ H.pushOffAlphaBetaRegion p)
        (H.pushOffAlphaFirst q) = H.alphaBoundary D (H.alphaNext.symm q) := by
  obtain ⟨h₁, h₂, -, -⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible q)).resolve_left
    fun h => hq (H.isPositiveCrossing_iff.2 h)
  simp [pushOffTriple_alphaLeft_pushOffAlphaFirst_of_not_isPositiveCrossing hq,
    pushOffTriple_alphaRight_pushOffAlphaFirst_of_not_isPositiveCrossing hq, h₁, h₂]

/-- A periodic domain of `H`, read in the push-off triple, is a periodic domain of `(α, β)`. -/
private theorem comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains {D : Region → ℤ}
    (hD : D ∈ H.periodicDomains) :
    D ∘ H.pushOffAlphaBetaRegion p ∈ (H.pushOffTriple p hp).alphaBetaPeriodicDomains := by
  obtain ⟨hz, ⟨a, ha⟩, ⟨b, hb⟩⟩ := H.mem_periodicDomains_iff_exists_curves.1 hD
  refine HeegaardTripleRegionSystem.mem_alphaBetaPeriodicDomains_iff.2
    ⟨fun z => by simpa using hz z, ?_, ?_, gammaBoundary_comp_pushOffAlphaBetaRegion D⟩
  · refine (HeegaardTripleRegionSystem.alphaArcBoundary_eq_zero_iff _ _).2 ⟨a, fun y => ?_⟩
    obtain ⟨q, rfl | rfl⟩ := H.exists_eq_pushOffAlphaFirst_or_eq_pushOffAlphaSecond y
    · by_cases hq : H.IsPositiveCrossing q
      · rw [alphaBoundary_comp_pushOffAlphaBetaRegion_pushOffAlphaFirst_of_isPositiveCrossing D hq,
          alphaBoundary_apply, ha]
        simp [pushOffTriple_alphaBeta, pushOffTriple_alphaGamma]
      · rw [alphaBoundary_comp_pushOffAlphaBetaRegion_pushOffAlphaFirst_of_not_isPositiveCrossing
          D hq, alphaBoundary_apply, ha]
        simp [pushOffTriple_alphaBeta, pushOffTriple_alphaGamma]
    · simpa [pushOffTriple_alphaBeta, pushOffTriple_alphaGamma] using ha q
  · refine (HeegaardTripleRegionSystem.betaArcBoundary_eq_zero_iff _ _).2 ⟨b, fun y => ?_⟩
    rcases y with q | ⟨j, k⟩
    · simp [hb]
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [hb, hp]

end Region

/-! ### The thin annuli -/

section Annulus

variable (c : Fin n → ℤ)

/-- A sum of thin annuli between the `β`- and the `γ`-curves vanishes on the regions of `H`. -/
theorem sum_smul_pushOffStrip_sub_pushOffBigon_inl (r : Region) :
    (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) (.inl r) = 0 := by
  simp

/-- On a piece starting at a point `q` of `α ∩ β`, a sum of thin annuli has the coefficient of the
annulus along the `β`-curve through `q`. -/
theorem sum_smul_pushOffStrip_sub_pushOffBigon_inr_inl (q : Point) :
    (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) (.inr (.inl q)) =
      c (H.beta q) := by
  simp

/-- On the bigon of the finger of `γⱼ`, a sum of thin annuli has minus the coefficient of the
`j`-th annulus. -/
theorem sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_zero (j : Fin n) :
    (∑ i, c i • (H.pushOffStrip i - pushOffBigon Point Region i)) (.inr (.inr (j, 0))) =
      -c j := by
  simp

/-- On the piece starting at `θⱼ¹`, a sum of thin annuli has the coefficient of the `j`-th
annulus. -/
theorem sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_one (j : Fin n) :
    (∑ i, c i • (H.pushOffStrip i - pushOffBigon Point Region i)) (.inr (.inr (j, 1))) =
      c j := by
  simp

/-- The `β`-boundary of the `j`-th thin annulus is `-βⱼ`, so on every `β`-arc of the push-off
triple, along `βⱼ`, a sum of thin annuli has `β`-boundary minus the coefficient of the `j`-th
annulus. -/
theorem pushOffTriple_betaBoundary_sum_smul_pushOffStrip_sub_pushOffBigon {p : Fin n → Point}
    {hp : ∀ j, H.beta (p j) = j} (y : Point ⊕ Fin n × Fin 2) :
    (H.pushOffTriple p hp).betaBoundary
        (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) y =
      -c (Sum.elim H.beta Prod.fst y) := by
  rcases y with q | ⟨j, k⟩
  · simp
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp

end Annulus

/-! ### Triangle domains with two common corners -/

section Domain

variable {p : Fin n → Point} {hp : ∀ j, H.beta (p j) = j}
  {x : (H.pushOffTriple p hp).alphaBeta.Generator}
  {y : (H.pushOffTriple p hp).betaGamma.Generator}
  {w w' : (H.pushOffTriple p hp).alphaGamma.Generator} {E E' : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- **Triangle domains with the same corners `x` and `y`.** If `E` and `E'` are triangle domains of
the push-off triple with corners `x`, `y`, `w` and `x`, `y`, `w'`, then `E - E'` is a domain `D` of
`(α, γ)` from `w'` to `w` plus a periodic domain of `(β, γ)`. -/
theorem exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple
    (hE : (H.pushOffTriple p hp).IsTriangleDomain x y w E)
    (hE' : (H.pushOffTriple p hp).IsTriangleDomain x y w' E') :
    ∃ D, (H.pushOffTriple p hp).IsAlphaGammaDomainBetween w' w D ∧
      E - (E' + D) ∈ (H.pushOffTriple p hp).betaGammaPeriodicDomains := by
  -- The `β`-boundary of `E - E'` is a sum `∑ⱼ bⱼ βⱼ` of whole curves; adding `bⱼ` copies of the
  -- thin annulus along `βⱼ`, whose `β`-boundary is `-βⱼ`, removes it.
  obtain ⟨hEα, hEβ, hEγ⟩ := HeegaardTripleRegionSystem.isTriangleDomain_iff.1 hE
  obtain ⟨hE'α, hE'β, hE'γ⟩ := HeegaardTripleRegionSystem.isTriangleDomain_iff.1 hE'
  obtain ⟨b, hb⟩ := (HeegaardTripleRegionSystem.betaArcBoundary_eq_zero_iff _ _).1
    (show (H.pushOffTriple p hp).betaArcBoundary
        ((H.pushOffTriple p hp).betaBoundary (E - E')) = 0 by
      rw [map_sub, map_sub, hEβ, hE'β, sub_self])
  have hA : ∑ j, b j • (H.pushOffStrip j - pushOffBigon Point Region j) ∈
      (H.pushOffTriple p hp).betaGammaPeriodicDomains :=
    sum_mem fun j _ => zsmul_mem (pushOffStrip_sub_pushOffBigon_mem_betaGammaPeriodicDomains j) _
  obtain ⟨-, hAα, -, hAγ⟩ := HeegaardTripleRegionSystem.mem_betaGammaPeriodicDomains_iff.1 hA
  refine ⟨E - E' + ∑ j, b j • (H.pushOffStrip j - pushOffBigon Point Region j),
    HeegaardTripleRegionSystem.isAlphaGammaDomainBetween_iff.2 ⟨?_, funext fun y => ?_, ?_⟩, ?_⟩
  · rw [map_add, hAα, add_zero, map_sub, map_sub, hEα, hE'α]
    ext (q | q) <;> simp
  · rw [map_add, Pi.add_apply, hb y,
      pushOffTriple_betaBoundary_sum_smul_pushOffStrip_sub_pushOffBigon]
    rcases y with q | q <;> simp
  · rw [map_add, map_add, hAγ, add_zero, map_sub, map_sub, hEγ, hE'γ]
    ext (q | q) <;> simp [neg_add_eq_sub]
  · convert neg_mem hA using 1
    abel

end Domain

/-! ### Restriction of triply periodic domains -/

section Restriction

variable {p : Fin n → Point} {hp : ∀ j, H.beta (p j) = j}
  {P : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- **Restriction to the regions of `H`.** A triply periodic domain of the push-off triple
restricts to a periodic domain of `H`: its `α`-boundary is that of the triply periodic domain, and
its `β`-boundary along `βⱼ` is the sum of the multiplicities of `βⱼ` and `γⱼ` in the boundary of
the triply periodic domain. -/
theorem comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple
    (hP : P ∈ (H.pushOffTriple p hp).triplyPeriodicDomains) :
    P ∘ Sum.inl ∈ H.periodicDomains := by
  obtain ⟨hz, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ :=
    HeegaardTripleRegionSystem.mem_triplyPeriodicDomains_iff_exists_curves.1 hP
  refine H.mem_periodicDomains_iff_exists_curves.2
    ⟨fun z => by simpa using hz z, ⟨a, fun q => ?_⟩, ⟨b + c, fun q => ?_⟩⟩
  · simpa [pushOffTriple_alphaBeta, pushOffTriple_alphaGamma] using ha (H.pushOffAlphaSecond q)
  · have hβ := hb (.inl q)
    have hγ := hc (.inr q)
    simp only [pushOffTriple_betaLeft_inl, pushOffTriple_betaRight_inl,
      pushOffTriple_gammaLeft_inr, pushOffTriple_gammaRight_inr, Sum.elim_inl, Sum.elim_inr,
      pushOffTriple_alphaBeta_beta, pushOffTriple_alphaGamma_beta] at hβ hγ
    simp only [Function.comp_apply, Pi.add_apply]
    linarith

/-- A domain of `H` read in the push-off triple is a periodic domain of `(α, β)` exactly when it
is a periodic domain of `H`. -/
theorem comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains_iff {D : Region → ℤ} :
    D ∘ H.pushOffAlphaBetaRegion p ∈ (H.pushOffTriple p hp).alphaBetaPeriodicDomains ↔
      D ∈ H.periodicDomains := by
  refine ⟨fun h => ?_, comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains⟩
  simpa [Function.comp_assoc] using
    comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple
      (HeegaardTripleRegionSystem.alphaBetaPeriodicDomains_le_triplyPeriodicDomains h)

/-- **The decomposition of a triply periodic domain** `P` of the push-off triple: `P` is the
periodic domain of `H` it restricts to, read in the triple, plus `cⱼ` copies of the thin annulus
between `βⱼ` and `γⱼ` for every `j`, where `cⱼ` is the multiplicity of `γⱼ` in `∂P`, read on the
`γ`-arc starting at `θⱼ¹`. -/
theorem eq_comp_add_sum_of_mem_triplyPeriodicDomains_pushOffTriple
    (hP : P ∈ (H.pushOffTriple p hp).triplyPeriodicDomains) :
    P = (P ∘ Sum.inl) ∘ H.pushOffAlphaBetaRegion p +
      ∑ j, (H.pushOffTriple p hp).gammaBoundary P (.inl (j, 1)) •
        (H.pushOffStrip j - pushOffBigon Point Region j) := by
  obtain ⟨-, -, -, ⟨c, hc⟩⟩ :=
    HeegaardTripleRegionSystem.mem_triplyPeriodicDomains_iff_exists_curves.1 hP
  have hc₀ (j : Fin n) := hc (.inl (j, 0))
  have hc₁ (j : Fin n) := hc (.inl (j, 1))
  simp only [pushOffTriple_gammaLeft_inl_zero, pushOffTriple_gammaRight_inl_zero,
    pushOffTriple_gammaLeft_inl_one, pushOffTriple_gammaRight_inl_one, Sum.elim_inl,
    pushOffTriple_betaGamma_beta] at hc₀ hc₁
  funext x
  rw [Pi.add_apply]
  rcases x with r | q | ⟨j, k⟩
  · rw [sum_smul_pushOffStrip_sub_pushOffBigon_inl]
    simp
  · have hq := hc (.inr q)
    simp only [pushOffTriple_gammaLeft_inr, pushOffTriple_gammaRight_inr, Sum.elim_inr,
      pushOffTriple_alphaGamma_beta] at hq
    rw [sum_smul_pushOffStrip_sub_pushOffBigon_inr_inl]
    simp
    linarith [hc₁ (H.beta q)]
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_zero]
      simp
      linarith [hc₀ j, hc₁ j]
    · rw [sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_one]
      simp

/-- **Every triply periodic domain of the push-off triple is a sum of doubly periodic domains**:
a periodic domain of `(α, β)` plus thin annuli between the `β`- and the `γ`-curves, which are
periodic domains of `(β, γ)`. -/
theorem pushOffTriple_doublyPeriodicDomains_eq_triplyPeriodicDomains :
    (H.pushOffTriple p hp).doublyPeriodicDomains =
      (H.pushOffTriple p hp).triplyPeriodicDomains := by
  refine le_antisymm HeegaardTripleRegionSystem.doublyPeriodicDomains_le_triplyPeriodicDomains
    fun P hP => ?_
  rw [eq_comp_add_sum_of_mem_triplyPeriodicDomains_pushOffTriple hP]
  exact add_mem (HeegaardTripleRegionSystem.alphaBetaPeriodicDomains_le_doublyPeriodicDomains
    (comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains
      (comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple hP)))
    (sum_mem fun j _ => zsmul_mem
      (HeegaardTripleRegionSystem.betaGammaPeriodicDomains_le_doublyPeriodicDomains
        (pushOffStrip_sub_pushOffBigon_mem_betaGammaPeriodicDomains j)) _)

end Restriction

/-! ### Weak admissibility -/

section Admissible

variable {p : Fin n → Point} {hp : ∀ j, H.beta (p j) = j}

/-- **A triply periodic domain of the push-off triple vanishes** when its restriction to the
regions of `H` does and it is nonnegative on the bigons and on the pieces starting at the points
`θⱼ¹`: what is left is a sum of thin annuli, and the coefficient of the `j`-th annulus is the
multiplicity on the piece starting at `θⱼ¹` and minus that on the bigon starting at `θⱼ⁰`. -/
theorem eq_zero_of_mem_triplyPeriodicDomains_pushOffTriple
    {P : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
    (hP : P ∈ (H.pushOffTriple p hp).triplyPeriodicDomains) (hinl : P ∘ Sum.inl = 0)
    (h₀ : ∀ j, 0 ≤ P (.inr (.inr (j, 0)))) (h₁ : ∀ j, 0 ≤ P (.inr (.inr (j, 1)))) : P = 0 := by
  have hdec := eq_comp_add_sum_of_mem_triplyPeriodicDomains_pushOffTriple hP
  rw [hinl] at hdec
  have hc (j : Fin n) : (H.pushOffTriple p hp).gammaBoundary P (.inl (j, 1)) = 0 := by
    have e₀ := congrFun hdec (.inr (.inr (j, 0)))
    have e₁ := congrFun hdec (.inr (.inr (j, 1)))
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply, zero_add,
      sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_zero,
      sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_one] at e₀ e₁
    linarith [h₀ j, h₁ j]
  simpa [hc] using hdec

/-- **The push-off triple is weakly admissible exactly when `H` is.** A nonnegative triply
periodic domain restricts to a nonnegative periodic domain of `H`, which vanishes when `H` is
weakly admissible; what is left is a sum of thin annuli, each with multiplicity `-1` on the bigon
of its finger and `1` on the piece starting at `θⱼ¹`, so it vanishes too. Conversely a
nonnegative periodic domain of `H` reads as a nonnegative periodic domain of `(α, β)` in the
triple. -/
theorem weaklyAdmissible_pushOffTriple_iff :
    (H.pushOffTriple p hp).WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  rw [HeegaardTripleRegionSystem.weaklyAdmissible_iff, weaklyAdmissible_iff]
  constructor
  · intro h D hD hnonneg
    have h₀ := h _ (HeegaardTripleRegionSystem.alphaBetaPeriodicDomains_le_doublyPeriodicDomains
      (comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains (hp := hp) hD))
      fun x => hnonneg _
    simpa [Function.comp_assoc] using congrArg (· ∘ Sum.inl) h₀
  · intro h P hP hnonneg
    rw [pushOffTriple_doublyPeriodicDomains_eq_triplyPeriodicDomains] at hP
    exact eq_zero_of_mem_triplyPeriodicDomains_pushOffTriple hP
      (h _ (comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple hP) fun r =>
        hnonneg (.inl r))
      (fun _ => hnonneg _) fun _ => hnonneg _

end Admissible

end HeegaardRegionSystem

end TauCeti

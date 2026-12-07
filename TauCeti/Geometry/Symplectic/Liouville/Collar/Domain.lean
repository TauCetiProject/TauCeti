/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Flow.Out

/-!
# The boundary collar of a Liouville domain

Let `W ⊆ M` be a Liouville domain (`TauCeti.IsLiouvilleDomain`) in a finite-dimensional manifold
without boundary, for the symplectic form `ω` with primitive `α`, `dα = ω`, whose Liouville field
`Z`, `ι_Z ω = α`, crosses the boundary `∂W` outwards. Let `ι : S → M` parametrize part of the
boundary: a smooth injective immersion into `∂W` of a nonempty compact boundaryless manifold of
one dimension less, such as the inclusion of the regular level `{f = c}` of a defining function
`W = {f ≤ c}` (`TauCeti.IsLiouvilleDomain.exists_isRestrictedContactType`). Then `ι^* α` is a
contact form (`TauCeti.IsLiouvilleDomain.isContactForm_mpullback`), and this file proves that a
neighbourhood of `ι(S)` is a collar in the symplectization of `(S, ι^* α)` that lies on the
correct side of the boundary. For some `ε > 0` the local Liouville flow map `Φ(t, s) = φₜ(ι s)`
is a diffeomorphism from `(-ε, ε) × S` onto an open neighbourhood of `ι(S)` with

* `Φ(0, s) = ι s`, `Φ^* α = eᵗ ι^* α` and `Φ^* ω = d(eᵗ ι^* α)`;
* the trajectory of each `ι s` is defined on `(-ε, ε)`;
* `Φ(t, s) ∈ W` exactly when `t ≤ 0`, and `Φ(t, s)` lies in the interior of `W` exactly when
  `t < 0`

(`TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`). So `Φ`
identifies `(-ε, 0] × S` with the part of `W` near `ι(S)`, and `(0, ε) × S` with the part of the
complement of `W` near `ι(S)`. The Liouville field need not be complete. The sides of the collar
come from the outward crossing alone: a trajectory through a boundary point is in the interior
of `W` at every negative time and outside `W` at every positive time at which it is defined
(`TauCeti.IsLiouvilleDomain.flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain`,
`TauCeti.IsLiouvilleDomain.flowOf_mem_interior_iff_of_mem_frontier_of_mem_flowDomain`).

## Sign conventions

These are the conventions `ω = dα` and `ι_Z ω = α` of Liouville domains in Floer theory, as in
Barraud, Damian, Humilière and Oancea. In the convention `ω = -dλ` of an exact symplectic
manifold, used for the canonical form of a cotangent bundle, the Liouville field satisfies
`ι_Z ω = -λ`. The primitive of the Liouville domain is then `α = -λ`, its boundary contact form is
`-λ|∂W`, with the same Reeb field, since it is the same form, and the collar identity reads
`Φ^* (-λ) = eᵗ (-λ)|∂W`. For the unit codisc bundle `D*Q` of a compact Riemannian manifold `Q`,
which is a Liouville domain for the primitive `-λ`
(`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`), the boundary form is
`α_b = -λ|S*Q`. Its collar is the radial diffeomorphism `(t, z) ↦ eᵗ z`, defined for all `t`,
which pulls `-λ` back to `eᵗ α_b`
(`TauCeti.CotangentBundle.mpullback_cosphereSymplectizationDiffeomorph_neg_liouvilleForm`) and lands
in `D*Q` exactly at the times `t ≤ 0`
(`TauCeti.CotangentBundle.coe_cosphereSymplectizationDiffeomorph_mem_codiscBundle_iff`). The
opposite form `λ|S*Q` is also a contact form, but with the opposite Reeb field
(`TauCeti.CotangentBundle.mfderiv_coe_reebVectorField_neg_cosphereBundle`), and no set is a
Liouville domain for the primitive `λ`
(`TauCeti.CotangentBundle.not_isLiouvilleDomain_liouvilleForm`).

## Main results

* `TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`: the
  boundary collar of a Liouville domain, a diffeomorphism from `(-ε, ε) × S` onto a neighbourhood
  of the boundary pulling the primitive back to the symplectization form, with `(-ε, 0] × S`
  mapped into the domain and `(0, ε) × S` out of it.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains and their collars).
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Liouville domains).
-/

public section

open Function Module Set
open scoped Manifold

namespace TauCeti

namespace IsLiouvilleDomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J (⊤ : ℕ∞) S] {ι : S → M}

/-- **The boundary collar of a Liouville domain.** Let `W` be a Liouville domain for the form `ω`
with primitive `α`, `dα = ω` and Liouville field `Z`, `ι_Z ω = α`, and let `ι : S → M` be a
smooth injective immersion into the boundary of `W` of a nonempty compact boundaryless manifold of
one dimension less. Then for some `ε > 0` the local flow map `Φ(t, s) = φₜ(ι s)` of `Z`, so with
`Φ(0, s) = ι s`, is a diffeomorphism from `(-ε, ε) × S` onto an open subset of `M`, which pulls
`α` back to the symplectization form `eᵗ ι^* α` of the contact form `ι^* α` and `ω` back to
`d(eᵗ ι^* α)`. The trajectory of each `ι s` is defined on `(-ε, ε)`. The point `Φ(t, s)` lies in
`W` exactly when `t ≤ 0`, and in the interior of `W` exactly when `t < 0`.

In the convention `ω = -dλ`, where the Liouville field satisfies `ι_Z ω = -λ`, the primitive is
`α = -λ`, and `Φ` pulls `-λ` back to `eᵗ (-λ)|_S`. -/
theorem exists_pos_partialDiffeomorph_mpullback_eq_symplectization [Nonempty S] [CompactSpace S]
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιi : Injective ι) (hιW : ∀ s, ι s ∈ frontier W)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε > 0, ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M (⊤ : ℕ∞),
      Φ.source = Ioo (-ε) ε ×ˢ univ ∧ (⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) ∧
      (∀ p ∈ Φ.source, (p.1, ι p.2) ∈ flowDomain Z) ∧
      (∀ p ∈ Φ.source, Φ p ∈ W ↔ p.1 ≤ 0) ∧ (∀ p ∈ Φ.source, Φ p ∈ interior W ↔ p.1 < 0) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ α.val p =
        (SmoothForm.mpullback ι hι α).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ ω.val p =
        mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hZα : (mextDeriv α.val).interior Z = α.val := by rw [h.mextDeriv_eq, hZ]
  obtain ⟨ε, hε, hD, hinj, hloc⟩ := exists_pos_injOn_flowOf_comp hZs hι hdim hZα
    (h.isContactForm_mpullback hι hιW hιs hdim) hιi
  obtain ⟨Φ, hs, hΦ, hΦα, hΦdα⟩ := exists_partialDiffeomorph_flowOf_comp_of_injOn hZs hι hZα
    (isOpen_Ioo.prod isOpen_univ) hD hinj hloc
  -- On the collar the trajectory of `ι s` is defined, and it crosses the boundary only at `t = 0`.
  have hDs : ∀ p ∈ Φ.source, (p.1, ι p.2) ∈ flowDomain Z := fun p hp ↦ hD (hs ▸ hp)
  refine ⟨ε, hε, Φ, hs, hΦ, hDs, fun p hp ↦ ?_, fun p hp ↦ ?_, hΦα, ?_⟩
  · rw [hΦ]
    exact h.flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain hZ (hιW p.2) (hDs p hp)
  · rw [hΦ]
    exact h.flowOf_mem_interior_iff_of_mem_frontier_of_mem_flowDomain hZ (hιW p.2) (hDs p hp)
  · rwa [← h.mextDeriv_eq]

end IsLiouvilleDomain

end TauCeti

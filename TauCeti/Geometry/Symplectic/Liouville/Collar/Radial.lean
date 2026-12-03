/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Domain
public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian

/-!
# The radial function on the boundary collar of a Liouville domain

Let `W ⊆ M` be a Liouville domain (`TauCeti.IsLiouvilleDomain`) for the form `ω` with primitive
`α`, `dα = ω`, and Liouville field `Z`, `ι_Z ω = α`, and let `ι : S → M` parametrize part of its
boundary by a compact manifold. The boundary collar
(`TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`) is the
local flow map `Φ(t, s) = φₜ(ι s)` of `Z`, a diffeomorphism from `(-ε, ε) × S` onto an open
neighbourhood `U` of `ι(S)`. Its radial coordinate `ρ = eᵗ ∘ Φ⁻¹` is a radial function of `Z` on
`U` (`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`):

* `ρ` is smooth on `U` and `dρ(Z) = ρ` there, since `ρ(φ_u x) = eᵘ ρ(x)` for small `u`;
* `ρ = 1` on `ι(S)`, and a point of `U` lies in `W` exactly when `ρ ≤ 1`, in the interior of `W`
  exactly when `ρ < 1`;
* `ρ` takes its values in `(e^{-ε}, e^ε)`, and each level `{ρ = c}` of `U` is compact, the image
  of `{log c} × S`.

So the results on radial functions of `TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian`
apply on `U`, on both sides of the boundary. For a Hamiltonian that is a function `φ ∘ ρ` on `U`,
its orbits meeting `U` stay on the compact levels of `ρ`, and an orbit on the level `c` has action
`c φ'(c) - φ(c)`
(`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction_forall_neg_pathIntegral_sub_integral`).
This is the computation behind the Viterbo transfer map `SH_*(W) → SH_*(V)` of a Liouville
subdomain `V ⊆ W`: it is defined through Hamiltonians on the completion of `W` that are functions
of the radial coordinate of a collar of `∂V` inside `W`, rising steeply across the collar, whose
`1`-periodic orbits on the collar are separated by these actions. Unlike the radial coordinate of
the cylindrical end of a completion (`TauCeti.liouvilleRadialCoordinate`), this one is defined
near a boundary that may lie inside a larger symplectic manifold, and the Liouville field need not
be complete.

## Main results

* `TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`: the radial coordinate of the boundary
  collar of a Liouville domain is a radial function of the Liouville field, with compact levels.
* `TauCeti.IsLiouvilleDomain.exists_collarRadialFunction_forall_neg_pathIntegral_sub_integral`:
  the action of an orbit of a Hamiltonian `φ ∘ ρ` on the level `c` of the collar is
  `c φ'(c) - φ(c)`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Sections 3 and 7(7a).
* C. Viterbo, *Functors and computations in Floer homology with applications. I*, Geom. Funct.
  Anal. 9 (1999), 985–1033, Section 1.
-/

public section

open Function Module Set
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleDomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J (⊤ : ℕ∞) S] {ι : S → M}

/-! ### The radial coordinate of a flow collar -/

section FlowCollar

variable {Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M (⊤ : ℕ∞)} {ε : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
/-- The radial coordinate `eᵗ ∘ Φ⁻¹` of a collar takes the value `eᵗ` at `Φ (t, s)`. -/
private theorem collarRadial_apply {p : ℝ × S} (hp : p ∈ Φ.source) :
    Real.exp (Φ.symm (Φ p)).1 = Real.exp p.1 := by
  simp only [PartialDiffeomorph.symm, Φ.left_inv hp]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
/-- The radial coordinate `eᵗ ∘ Φ⁻¹` of a collar is smooth on its image. -/
private theorem contMDiffOn_collarRadial :
    ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ Real.exp (Φ.symm x).1) Φ.target :=
  (Real.contDiff_exp.contMDiff.comp contMDiff_fst).comp_contMDiffOn Φ.symm.contMDiffOn

variable (hε : 0 < ε) (hs : Φ.source = Ioo (-ε) ε ×ˢ univ)
  (hΦ : ⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2))
  (hv : ContMDiff I I.tangent 1 (T% Z))

omit [T2Space M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
include hε hs hΦ hv in
/-- On a collar `Φ(t, s) = φₜ(ι s)` defined on `(-ε, ε) × S`, the trajectory of each `ι s` is
defined on `(-ε, ε)`: otherwise `Φ` would take the same junk value `ι s` at a time `t ≠ 0` as at
time `0`. -/
private theorem mem_flowDomain_of_collar (s : S) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    (t, ι s) ∈ flowDomain Z := by
  by_contra hnot
  have h0 : (0, s) ∈ Φ.source := by simp [hs, hε]
  have heq : Φ (t, s) = Φ (0, s) := by
    simp only [hΦ, flowOf_of_notMem hnot, flowOf_zero]
  obtain rfl : t = 0 := congrArg Prod.fst (Φ.injOn (by simpa [hs] using ht) h0 heq)
  exact hnot (mem_flowDomain_zero (hv (ι s)))

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
include hε hs hΦ hv in
/-- The radial coordinate `ρ = eᵗ ∘ Φ⁻¹` of a collar `Φ(t, s) = φₜ(ι s)` of the field `Z` is a
radial function of `Z`, `dρ(Z) = ρ`, since `ρ(φ_u x) = eᵘ ρ(x)` for small `u`. -/
private theorem mvfderiv_collarRadial_apply :
    ∀ x ∈ Φ.target,
      mvfderiv I (fun x ↦ Real.exp (Φ.symm x).1) x (Z x) = Real.exp (Φ.symm x).1 := by
  intro x hx
  have hpx : Φ.symm x ∈ Φ.source := Φ.map_target hx
  have hΦx : Φ (Φ.symm x) = x := Φ.right_inv hx
  set p := Φ.symm x
  have hp : p.1 ∈ Ioo (-ε) ε := by simpa [hs] using hpx
  refine mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq hv
    ((contMDiffOn_collarRadial x hx).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (Φ.open_target.mem_nhds hx)) ?_
  filter_upwards [(isOpen_Ioo.preimage (continuous_const_add p.1)).mem_nhds
    (show p.1 + 0 ∈ Ioo (-ε) ε by simpa using hp)] with u hu
  have hdom := mem_flowDomain_of_collar hε hs hΦ hv p.2 hp
  have hflow := (flowOf_add hv hdom ((mem_flowDomain_flowOf_iff hv hdom).2
    (mem_flowDomain_of_collar hε hs hΦ hv p.2 hu))).2
  have hx' : flowOf Z p.1 (ι p.2) = x := by
    rw [← hΦx]
    simp [hΦ]
  rw [hx'] at hflow
  have hpu : (p.1 + u, p.2) ∈ Φ.source := by
    rw [hs]
    exact ⟨hu, mem_univ _⟩
  rw [comp_apply, hflow, show flowOf Z (p.1 + u) (ι p.2) = Φ (p.1 + u, p.2) by simp [hΦ],
    collarRadial_apply hpu, ← hΦx, collarRadial_apply hpx, Real.exp_add, mul_comm]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] in
include hs in
/-- The levels of the radial coordinate `eᵗ ∘ Φ⁻¹` of a collar on `(-ε, ε) × S`, for compact `S`,
are compact: the level `c` is the image of `{log c} × S`, or empty. -/
private theorem isCompact_collarRadial_level [CompactSpace S] (c : ℝ) :
    IsCompact {x | x ∈ Φ.target ∧ Real.exp (Φ.symm x).1 = c} := by
  have hmem : ∀ {p : ℝ × S}, p ∈ Φ.source ↔ p.1 ∈ Ioo (-ε) ε := by simp [hs]
  have hcover : ∀ x ∈ Φ.target, Φ.symm x ∈ Φ.source ∧ Φ (Φ.symm x) = x := fun x hx ↦
    ⟨Φ.map_target hx, Φ.right_inv hx⟩
  by_cases hc : Real.log c ∈ Ioo (-ε) ε ∧ 0 < c
  · have hK : IsCompact (Φ '' ({Real.log c} ×ˢ univ)) :=
      (isCompact_singleton.prod isCompact_univ).image_of_continuousOn
        (Φ.contMDiffOn.continuousOn.mono fun p hp ↦ hmem.2 (by
          rw [show p.1 = Real.log c from hp.1]
          exact hc.1))
    convert hK using 1
    ext x
    constructor
    · rintro ⟨hx, hρx⟩
      have hΦx := (hcover x hx).2
      refine ⟨Φ.symm x, ⟨?_, mem_univ _⟩, hΦx⟩
      rw [mem_singleton_iff, ← hρx, Real.log_exp]
    · rintro ⟨p, ⟨hp1, -⟩, rfl⟩
      have hp : p ∈ Φ.source := hmem.2 (by rw [mem_singleton_iff.1 hp1]; exact hc.1)
      exact ⟨Φ.map_source hp, by
        rw [collarRadial_apply hp, mem_singleton_iff.1 hp1, Real.exp_log hc.2]⟩
  · rw [show {x | x ∈ Φ.target ∧ Real.exp (Φ.symm x).1 = c} = ∅ from
      eq_empty_iff_forall_notMem.2 fun x hxc ↦ ?_]
    · exact isCompact_empty
    obtain ⟨hx, hρx⟩ := hxc
    obtain ⟨hpx, -⟩ := hcover x hx
    apply hc
    rw [← hρx, Real.log_exp]
    exact ⟨hmem.1 hpx, Real.exp_pos _⟩

end FlowCollar

/-- **The radial function of the boundary collar of a Liouville domain.** Let `W` be a Liouville
domain for the form `ω` with primitive `α` and Liouville field `Z`, `ι_Z ω = α`, and let
`ι : S → M` be a smooth injective immersion into the boundary of `W` of a nonempty compact
boundaryless manifold of one dimension less. Then for some `ε > 0` there are an open neighbourhood
`U` of `ι(S)` and a function `ρ`, smooth on `U`, such that

* `dρ(Z) = ρ` on `U`, and `ρ = 1` on `ι(S)`;
* a point of `U` lies in `W` exactly when `ρ ≤ 1`, and in the interior of `W` exactly when
  `ρ < 1`;
* `ρ` maps `U` onto `(e^{-ε}, e^ε)`, and the part `{x ∈ U | ρ x = c}` of each of its levels is
  compact.

It is `eᵗ ∘ Φ⁻¹` for the collar `Φ(t, s) = φₜ(ι s)` of
`TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`. -/
theorem exists_collarRadialFunction [Nonempty S] [CompactSpace S]
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιi : Injective ι) (hιW : ∀ s, ι s ∈ frontier W)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε > 0, ∃ U : Set M, ∃ ρ : M → ℝ, IsOpen U ∧ range ι ⊆ U ∧
      ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U ∧ (∀ x ∈ U, mvfderiv I ρ x (Z x) = ρ x) ∧
      (∀ s, ρ (ι s) = 1) ∧ (∀ x ∈ U, x ∈ W ↔ ρ x ≤ 1) ∧ (∀ x ∈ U, x ∈ interior W ↔ ρ x < 1) ∧
      ρ '' U = Ioo (Real.exp (-ε)) (Real.exp ε) ∧
      ∀ c, IsCompact {x | x ∈ U ∧ ρ x = c} := by
  obtain ⟨ε, hε, Φ, hs, hΦ, hW, hint, -, -⟩ :=
    h.exists_pos_partialDiffeomorph_mpullback_eq_symplectization hZ hι hιs hιi hιW hdim
  have hv : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  have hmem : ∀ {p : ℝ × S}, p ∈ Φ.source ↔ p.1 ∈ Ioo (-ε) ε := by simp [hs]
  have h0 : ∀ s, (0, s) ∈ Φ.source := fun s ↦ hmem.2 ⟨by linarith, hε⟩
  have hρΦ : ∀ p ∈ Φ.source, Real.exp (Φ.symm (Φ p)).1 = Real.exp p.1 := fun p hp ↦
    collarRadial_apply hp
  have hcover : ∀ x ∈ Φ.target, Φ.symm x ∈ Φ.source ∧ Φ (Φ.symm x) = x := fun x hx ↦
    ⟨Φ.map_target hx, Φ.right_inv hx⟩
  refine ⟨ε, hε, Φ.target, fun x ↦ Real.exp (Φ.symm x).1, Φ.open_target, ?_,
    contMDiffOn_collarRadial, mvfderiv_collarRadial_apply hε hs hΦ hv, fun s ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, isCompact_collarRadial_level hs⟩
  · rintro _ ⟨s, rfl⟩
    simpa [hΦ, flowOf_zero] using Φ.map_source (h0 s)
  · simpa [hΦ, flowOf_zero] using hρΦ _ (h0 s)
  · obtain ⟨hpx, hΦx⟩ := hcover x hx
    beta_reduce
    rw [← hΦx, hW _ hpx, hρΦ _ hpx, Real.exp_le_one_iff]
  · obtain ⟨hpx, hΦx⟩ := hcover x hx
    beta_reduce
    rw [← hΦx, hint _ hpx, hρΦ _ hpx, Real.exp_lt_one_iff]
  · ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hpx, hΦx⟩ := hcover x hx
      beta_reduce
      rw [← hΦx, hρΦ _ hpx]
      obtain ⟨h1, h2⟩ := hmem.1 hpx
      exact ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩
    · rintro ⟨h1, h2⟩
      have hc : 0 < c := (Real.exp_pos _).trans h1
      obtain ⟨s⟩ := ‹Nonempty S›
      have hp : (Real.log c, s) ∈ Φ.source := hmem.2
        ⟨by rwa [Real.lt_log_iff_exp_lt hc], by rwa [Real.log_lt_iff_lt_exp hc]⟩
      exact ⟨Φ (Real.log c, s), Φ.map_source hp, by beta_reduce; rw [hρΦ _ hp, Real.exp_log hc]⟩

/-- **The action of an orbit on the boundary collar.** Under the hypotheses of
`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`, the radial function `ρ` of the boundary
collar `U` has the following property. Let `F` be a Hamiltonian that agrees with `φ ∘ ρ` on `U`,
with `φ` differentiable on `(e^{-ε}, e^ε)`. Then every integral curve `γ` of `X_F` meeting `U`
stays in `U` on the level `c` of `ρ` it meets it on, and has action
`-∫_γ α - ∫₀¹ F(γ(t)) dt = c φ'(c) - φ(c)`. -/
theorem exists_collarRadialFunction_forall_neg_pathIntegral_sub_integral [Nonempty S]
    [CompactSpace S] (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιi : Injective ι) (hιW : ∀ s, ι s ∈ frontier W)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε > 0, ∃ U : Set M, ∃ ρ : M → ℝ, IsOpen U ∧ range ι ⊆ U ∧
      (∀ x ∈ U, x ∈ W ↔ ρ x ≤ 1) ∧ ρ '' U = Ioo (Real.exp (-ε)) (Real.exp ε) ∧
      ∀ (F : M → ℝ) (φ : ℝ → ℝ), EqOn F (φ ∘ ρ) U →
        DifferentiableOn ℝ φ (Ioo (Real.exp (-ε)) (Real.exp ε)) →
        ∀ γ : ℝ → M, IsMIntegralCurve γ (ω.hamiltonianVectorField F) → ∀ t₀, γ t₀ ∈ U →
          (∀ t, γ t ∈ U ∧ ρ (γ t) = ρ (γ t₀)) ∧
          -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) =
            ρ (γ t₀) * deriv φ (ρ (γ t₀)) - φ (ρ (γ t₀)) := by
  obtain ⟨ε, hε, U, ρ, hU, hιU, hρs, hρZ, -, hW, -, hρU, hK⟩ :=
    h.exists_collarRadialFunction hZ hι hιs hιi hιW hdim
  refine ⟨ε, hε, U, ρ, hU, hιU, hW, hρU, fun F φ hF hφ γ hγ t₀ ht₀ ↦ ?_⟩
  have hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y := fun y hy ↦
    (hρs y hy).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (hU.mem_nhds hy)
  have hφ' : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y) := fun y hy ↦
    hφ.differentiableAt (isOpen_Ioo.mem_nhds (hρU ▸ mem_image_of_mem ρ hy))
  have hKc := (hK (ρ (γ t₀))).isClosed
  exact ⟨h.isNondegenerate.mem_and_apply_eq_of_isMIntegralCurve hU hρ hF hφ' hγ ht₀ hKc,
    h.isNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ hF hφ' hγ
      ht₀ hKc⟩

end IsLiouvilleDomain

end TauCeti

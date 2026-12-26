/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Signature
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Hodge

/-!
# Closed forms with prescribed class and self-dual part

Let `M` be a closed oriented Riemannian manifold of dimension `2p`, let `Q` be the intersection form
on `H^p_dR(M)` and let `c ∈ H^p_dR(M)`. This file studies the self-dual parts
`ψ⁺ = (ψ + ⋆ψ) / 2` of the closed forms `ψ` in the class `c`.

* **Which self-dual parts occur.** For even `p`, a self-dual form `η` is the self-dual part of a
  closed form in the class `c` exactly when `∫_M ⟨η, γ⟩ vol = Q(c, [γ])` for every closed self-dual
  form `γ` (`TauCeti.deRhamCohomology.exists_mk_eq_and_selfDualPart_eq_iff`). The condition says
  that the self-dual harmonic parts of `η` and of `c` agree, so it cuts out an affine subspace of
  codimension `b⁺ = dim H⁺`. For the converse, let `φ` be a closed form in the class `c`. The
  self-dual form `η - φ⁺` is orthogonal to the closed self-dual forms, so it is `(da)⁺` for some `a`
  (`TauCeti.deRhamCohomology.exists_selfDualPart_mextDerivₗ_eq_iff`): it is `Δβ` for a self-dual
  `β`, and `Δβ = 2 (d d* β)⁺`. Hence `ψ = φ + da` has self-dual part `η`. The form `ψ` is unique
  (`TauCeti.deRhamCohomology.eq_of_mk_eq_of_selfDualPart_eq`).
* **The case `b⁺ = 1`.** Every closed self-dual form is then a multiple of any given nonzero one
  (`TauCeti.deRhamCohomology.exists_eq_smul_of_finrank_selfDualClasses_eq_one`).
* **A lower bound for the self-dual energy.** Since `∫_M |ψ|² vol = 2 ∫_M |ψ⁺|² vol - Q(c, c)`, the
  Cauchy–Schwarz inequality gives, for every closed `p`-form `ζ`,
  `Q(c, [ζ])² ≤ (2 ∫_M |ψ⁺|² vol - Q(c, c)) ∫_M |ζ|² vol`
  (`TauCeti.deRhamCohomology.sq_intersectionForm_mk_le`). If `c ≠ 0`, Poincaré duality provides a
  `ζ` with `Q(c, [ζ]) ≠ 0`. So if also `Q(c, c) ≥ 0`, then the self-dual energy `∫_M |ψ⁺|² vol` of
  the closed forms in the class `c` is bounded below by a positive constant
  (`TauCeti.deRhamCohomology.exists_pos_forall_le_integralTopForm_inner_selfDualPart`). The bound
  `Q(c, [ζ])² / (2 ∫_M |ζ|² vol)` depends on the metric only through the energy of the fixed form
  `ζ`.

For the curvature forms of the connections on a line bundle over a four-manifold, `c` is a multiple
of the first Chern class, and these are the statements that decide for which perturbations the
Seiberg–Witten equations have reducible solutions.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press
  (1990), §§1.1 and 4.2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti.deRhamCohomology

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}
  (o : Manifold.Orientation I M (Fin (k + k)))

/-- **A closed form is determined by its de Rham class and its self-dual part**, on a closed
oriented Riemannian manifold in the middle degree. -/
theorem eq_of_mk_eq_of_selfDualPart_eq {φ ψ : closedForms I M k} (h : mk I k φ = mk I k ψ)
    (h' : SmoothForm.selfDualPart o φ.val = SmoothForm.selfDualPart o ψ.val) : φ = ψ :=
  Subtype.ext <| sub_eq_zero.1 <| SmoothForm.eq_zero_of_selfDualPart_eq_zero o
    ((mk_eq_mk_iff I k φ ψ).1 h) (by simp [compactlySupportedForms_eq_top])
    (by rw [map_sub, h', sub_self])

/-- **Closed self-dual forms when `b⁺ = 1`.** On a closed oriented Riemannian manifold, if the
classes of the closed self-dual middle-degree forms span a line, then every closed self-dual form is
a multiple of any given nonzero one. -/
theorem exists_eq_smul_of_finrank_selfDualClasses_eq_one
    (hb : Module.finrank ℝ (selfDualClasses o) = 1) {γ₀ γ : closedForms I M k}
    (hγ₀ : γ₀.val ∈ SmoothForm.selfDualForms o) (hne : γ₀ ≠ 0)
    (hγ : γ.val ∈ SmoothForm.selfDualForms o) : ∃ c : ℝ, γ = c • γ₀ := by
  -- An exact self-dual form vanishes, so the class of `γ₀` is nonzero and spans the line.
  have hv : (⟨mk I k γ₀, mem_selfDualClasses.2 ⟨γ₀, hγ₀, rfl⟩⟩ : selfDualClasses o) ≠ 0 :=
    Subtype.coe_ne_coe.1 fun h ↦ hne <| Subtype.ext <|
      SmoothForm.eq_zero_of_mem_exactForms_of_mem_selfDualForms o ((mk_eq_zero_iff I k γ₀).1 h)
        (by simp [compactlySupportedForms_eq_top]) hγ₀
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).1 hb
    ⟨mk I k γ, mem_selfDualClasses.2 ⟨γ, hγ, rfl⟩⟩
  -- The difference `γ - c • γ₀` is exact and self-dual, so it vanishes too.
  have hmk : mk I k γ = mk I k (c • γ₀) := by simpa using (congrArg Subtype.val hc).symm
  exact ⟨c, Subtype.ext <| sub_eq_zero.1 <|
    SmoothForm.eq_zero_of_mem_exactForms_of_mem_selfDualForms o ((mk_eq_mk_iff I k _ _).1 hmk)
      (by simp [compactlySupportedForms_eq_top]) (sub_mem hγ (Submodule.smul_mem _ c hγ₀))⟩

/-- **The intersection form with a closed self-dual form is the `L²` pairing with the self-dual
part**: `Q([ψ], [γ]) = ∫_M ⟨ψ⁺, γ⟩ vol` for closed `ψ` and closed self-dual `γ`. -/
theorem intersectionForm_mk_eq_integralTopForm_inner_selfDualPart (ψ : closedForms I M k)
    {γ : closedForms I M k} (hγ : γ.val ∈ SmoothForm.selfDualForms o) :
    intersectionForm o (mk I k ψ) (mk I k γ) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.selfDualPart o ψ.val).val x) (γ.val.val x) • riemannianVolumeForm o x) := by
  have hγ' := SmoothForm.coe_mem_selfDualForms_iff.2 hγ
  simp only [SmoothForm.coe_selfDualPart,
    RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms o _ hγ']
  rw [intersectionForm_mk, RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_of_mem_selfDualForms
    o _ hγ']

/-- **The Cauchy–Schwarz bound for the self-dual energy of a closed form.** On a closed oriented
Riemannian manifold, closed middle-degree forms `ψ` and `ζ` satisfy
`Q([ψ], [ζ])² ≤ (2 ∫_M |ψ⁺|² vol - Q([ψ], [ψ])) ∫_M |ζ|² vol`, the first factor on the right being
`∫_M |ψ|² vol`. The left side and the number `Q([ψ], [ψ])` do not depend on the metric. -/
theorem sq_intersectionForm_mk_le (ψ ζ : closedForms I M k) :
    intersectionForm o (mk I k ψ) (mk I k ζ) ^ 2 ≤
      (2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((SmoothForm.selfDualPart o ψ.val).val x) ((SmoothForm.selfDualPart o ψ.val).val x) •
            riemannianVolumeForm o x) - intersectionForm o (mk I k ψ) (mk I k ψ)) *
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          (ζ.val.val x) (ζ.val.val x) • riemannianVolumeForm o x) := by
  have hc (α : SmoothForm I M ℝ k) : α ∈ compactlySupportedForms I M k := by
    simp [compactlySupportedForms_eq_top]
  -- `ψ ∧ ζ = ± ⟨ψ, ⋆ζ⟩ vol`.
  have hw : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      (ψ.val.val x) ((SmoothForm.hodgeStar o rfl ζ.val).val x) • riemannianVolumeForm o x) =
      (-1) ^ (k * k) * intersectionForm o (mk I k ψ) (mk I k ζ) := by
    rw [SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o rfl,
      SmoothForm.hodgeStar_hodgeStar, intersectionForm_mk, map_smul, ← integralTopForm_smul]
    simp
  have hs : ((-1 : ℝ) ^ (k * k)) ^ 2 = 1 := by simp [← pow_mul]
  -- Cauchy–Schwarz for `ψ` and `⋆ζ`, where `∫ |⋆ζ|² vol = ∫ |ζ|² vol`.
  have hCS := SmoothForm.sq_integralTopForm_inner_smul_riemannianVolumeForm_le o (hc ψ.val)
    (hc (SmoothForm.hodgeStar o rfl ζ.val))
  rw [hw, mul_pow, hs, one_mul, SmoothForm.coe_hodgeStar,
    RoughForm.integralTopForm_inner_hodgeStar_smul_riemannianVolumeForm] at hCS
  -- The first factor on the right is `∫ |ψ|² vol`.
  refine hCS.trans_eq ?_
  rw [SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add o (hc ψ.val),
    intersectionForm_mk_self]
  ring

/-- **The self-dual energy of the closed forms in a class with nonnegative square is bounded
below.** On a closed oriented Riemannian manifold, let `c ≠ 0` be a middle-degree de Rham class with
`Q(c, c) ≥ 0`. There is an `ε > 0` with `ε ≤ ∫_M |ψ⁺|² vol` for every closed form `ψ` in the class
`c`. -/
theorem exists_pos_forall_le_integralTopForm_inner_selfDualPart {c : deRhamCohomology I M k}
    (hc : c ≠ 0) (hcc : 0 ≤ intersectionForm o c c) :
    ∃ ε > 0, ∀ ψ : closedForms I M k, mk I k ψ = c →
      ε ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.selfDualPart o ψ.val).val x) ((SmoothForm.selfDualPart o ψ.val).val x) •
          riemannianVolumeForm o x) := by
  -- By Poincaré duality some closed form `ζ` has `Q(c, [ζ]) ≠ 0`.
  obtain ⟨y, hy⟩ : ∃ y, intersectionForm o c y ≠ 0 := by
    by_contra! h
    exact hc ((intersectionForm_nondegenerate o).1 c h)
  obtain ⟨φ, rfl⟩ := mk_surjective I k c
  obtain ⟨ζ, rfl⟩ := mk_surjective I k y
  have hy' := sq_pos_of_ne_zero hy
  set Z := integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
    (ζ.val.val x) (ζ.val.val x) • riemannianVolumeForm o x) with hZ
  have hZ₀ : 0 ≤ Z := SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o
    (by simp [compactlySupportedForms_eq_top])
  have hZpos : 0 < Z := hZ₀.lt_of_ne fun h ↦ by
    have := sq_intersectionForm_mk_le o φ ζ
    rw [← hZ, ← h, mul_zero] at this
    exact this.not_gt hy'
  refine ⟨_, div_pos hy' (mul_pos two_pos hZpos), fun ψ hψ ↦ ?_⟩
  have h := sq_intersectionForm_mk_le o ψ ζ
  rw [hψ, ← hZ] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hcc hZ₀]

end General

section Harmonic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {k : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin ((k + 1) + (k + 1))))

/-- **The image of `d⁺`.** On a closed oriented Riemannian manifold of dimension `2 (k + 1)`, a
self-dual form `δ` is the self-dual part of an exact form `da` exactly when it is `L²`-orthogonal to
the closed self-dual forms. -/
theorem exists_selfDualPart_mextDerivₗ_eq_iff
    {δ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} (hδ : δ ∈ SmoothForm.selfDualForms o) :
    (∃ a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        SmoothForm.selfDualPart o (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k a) = δ) ↔
      ∀ γ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1), γ ∈ SmoothForm.selfDualForms o →
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
          (k + 1) (δ.val x) (γ.val x) • riemannianVolumeForm o x) = 0 := by
  have hcs (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
      α ∈ compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
    simp [compactlySupportedForms_eq_top]
  -- The self-dual part of an exact form is orthogonal to the closed self-dual forms.
  have horth (a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k)
      {γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
      (hγ : γ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1))
      (hγ' : γ ∈ SmoothForm.selfDualForms o) :=
    SmoothForm.integralTopForm_inner_selfDualPart_eq_zero o
      ((exactForms_succ 𝓘(ℝ, CoordinateSpace n) k).ge (LinearMap.mem_range_self _ a))
      ((mem_compactlySupportedClosedForms _).2 ⟨hcs γ, hγ⟩) hγ'
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, rfl⟩ γ hγ hγ'
    exact horth a hγ hγ'
  -- Solve the Poisson equation `δ = Δβ + h₀` with `h₀` harmonic. Here `Δβ = (d (2 d* β))⁺`.
  obtain ⟨β, hβ, hh⟩ := exists_mem_selfDualForms_sub_hodgeLaplacian_mem_harmonicForms o hδ
  have ha : SmoothForm.selfDualPart o (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k
      ((2 : ℝ) • SmoothForm.codifferential o rfl β)) = SmoothForm.hodgeLaplacian o rfl β := by
    rw [map_smul, map_smul, SmoothForm.selfDualPart_mextDeriv_codifferential o hβ, smul_smul]
    norm_num
  refine ⟨_, ha.trans (sub_eq_zero.1 ?_).symm⟩
  -- `h₀` is closed and self-dual, so it is orthogonal to `δ` and to `Δβ`, hence to itself.
  set h₀ := δ - SmoothForm.hodgeLaplacian o rfl β with hh₀
  have hcl := harmonicForms_le_closedForms o rfl hh
  have hsd : h₀ ∈ SmoothForm.selfDualForms o :=
    sub_mem hδ (SmoothForm.hodgeLaplacian_mem_selfDualForms o hβ)
  have : NeZero ((k + 1) + (k + 1)) := ⟨by omega⟩
  have h₁ := horth ((2 : ℝ) • SmoothForm.codifferential o rfl β) hcl hsd
  have h₂ := h h₀ hcl hsd
  rw [ha] at h₁
  rw [← sub_add_cancel δ (SmoothForm.hodgeLaplacian o rfl β), ← hh₀,
    SmoothForm.integralTopForm_inner_add_left o rfl _ _ _ (.inr (hcs _)), h₁, add_zero] at h₂
  exact (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o rfl
    (hcs h₀)).1 h₂

/-- **The self-dual parts of the closed forms in a class.** On a closed oriented Riemannian manifold
of dimension `2 (k + 1)` with `k + 1` even, a self-dual form `η` is the self-dual part of a closed
form in the de Rham class `c` exactly when `∫_M ⟨η, γ⟩ vol = Q(c, [γ])` for every closed self-dual
form `γ`. -/
theorem exists_mk_eq_and_selfDualPart_eq_iff (hk : Even (k + 1))
    (c : deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M (k + 1))
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} (hη : η ∈ SmoothForm.selfDualForms o) :
    (∃ ψ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1),
        mk 𝓘(ℝ, CoordinateSpace n) (k + 1) ψ = c ∧ SmoothForm.selfDualPart o ψ.val = η) ↔
      ∀ γ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1), γ.val ∈ SmoothForm.selfDualForms o →
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
          (k + 1) (η.val x) (γ.val.val x) • riemannianVolumeForm o x) =
        intersectionForm o c (mk 𝓘(ℝ, CoordinateSpace n) (k + 1) γ) := by
  constructor
  · rintro ⟨ψ, rfl, rfl⟩ γ hγ
    exact (intersectionForm_mk_eq_integralTopForm_inner_selfDualPart o ψ hγ).symm
  intro h
  obtain ⟨φ, rfl⟩ := mk_surjective _ _ c
  -- `η - φ⁺` is orthogonal to the closed self-dual forms, so it is `(da)⁺` for some `a`.
  obtain ⟨a, ha⟩ := (exists_selfDualPart_mextDerivₗ_eq_iff o
    (sub_mem hη (SmoothForm.selfDualPart_mem_selfDualForms o hk φ.val))).2 fun γ hγ hγ' ↦ by
      have h₁ := SmoothForm.integralTopForm_inner_add_left o rfl
        (η - SmoothForm.selfDualPart o φ.val) (SmoothForm.selfDualPart o φ.val) γ
        (.inr (by simp [compactlySupportedForms_eq_top]))
      rw [sub_add_cancel, h ⟨γ, hγ⟩ hγ',
        intersectionForm_mk_eq_integralTopForm_inner_selfDualPart o φ hγ'] at h₁
      exact right_eq_add.1 h₁
  refine ⟨φ + ⟨_, (exactForms_le_closedForms _ _) <|
      (exactForms_succ 𝓘(ℝ, CoordinateSpace n) k).ge (LinearMap.mem_range_self _ a)⟩,
    mk_eq_mk_of_eq_add_mextDerivₗ _ a rfl, ?_⟩
  rw [Submodule.coe_add, map_add, ha, add_sub_cancel]

end Harmonic

end TauCeti.deRhamCohomology

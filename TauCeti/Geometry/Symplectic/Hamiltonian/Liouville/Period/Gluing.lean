/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.LagrangianSection
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare

/-!
# Local Lagrangian sections and the gluing criterion for a global one

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`, and fix a smooth section `s` of `π`, with section map
`Φ_s : T*B → M`, `Φ_s(ξ) = (-ξ) • s(b)` (`IsLagrangianTorusFibration.sectionMap`). Duistermaat's
Lagrangian class of `π` is the obstruction to a global Lagrangian section. This file describes it
relative to `s`, through local covector fields on `B` and their differences modulo `Λ`.

Write `ω = -dλ` for the canonical symplectic form of `T*B`. A section `a` of `T*B → B` over an
open set `U` moves `s` to the section `Φ_s ∘ a` of `π` over `U`, and

`(Φ_s ∘ a)^* σ = a^* ω + s^* σ`

(`IsLagrangianTorusFibration.eval₂_mfderiv_of_sectionMap_eventuallyEq`). So `Φ_s ∘ a` is
Lagrangian at `b` exactly when `a^* ω = -s^* σ` at `b`
(`IsLagrangianTorusFibration.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq`). For the graph
of a one-form `α` this condition reads `dα = s^* σ`, since the graph pulls `ω` back to `-dα`.

* **Local Lagrangian sections.** The form `s^* σ` is closed, so by the Poincaré lemma
  (`TauCeti.exists_mextDeriv_eq_nhds`) it has a smooth primitive `α` near every point `b₀`, and the
  smooth section `Φ_s ∘ α` of `π` is Lagrangian near `b₀`
  (`IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`).
* **Gluing.** Let `(U_i)` be an open cover of `B` and `a_i` smooth sections of `T*B` over `U_i`
  with `a_i^* ω = -s^* σ`, the local data of local Lagrangian sections `Φ_s ∘ a_i`. Two such
  sections agree on `U_i ∩ U_j` exactly when `a_i - a_j` takes values in `Λ` there
  (`IsLagrangianTorusFibration.sectionMap_mk_eq_sectionMap_mk_iff`). If they do, the local
  sections `Φ_s ∘ a_i` glue to a global smooth Lagrangian section of `π`
  (`IsLagrangianTorusFibration.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice`).
* **Conversely**, every smooth Lagrangian section `s'` of `π` arises in this way, from the local
  lifts of `s'` through `Φ_s`
  (`IsLagrangianTorusFibration.exists_forall_sub_mem_periodLattice_of_isLagrangianMap`).

Hence `π` has a smooth Lagrangian section if and only if the local primitives `a_i` of `-s^* σ`
can be chosen with differences `a_i - a_j` in the period lattice
(`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice`). In
Duistermaat's terms the differences `a_i - a_j` modulo `Λ` form the torsor cocycle of `π` in the
sheaf `Z¹/Λ` of closed one-forms modulo periods, written through the reference section `s`, and
the criterion says that `π` has a global Lagrangian section exactly when this cocycle is a
coboundary. When `s^* σ` is exact, `s^* σ = dα`, the single global primitive `α` already gives the
Lagrangian section `Φ_s ∘ α` (`IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff`).

## Main results

* `IsLagrangianTorusFibration.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq`: `Φ_s ∘ a` is
  isotropic at `b` exactly when `a^* ω = -s^* σ` at `b`.
* `IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`: local
  Lagrangian sections exist near every point.
* `IsLagrangianTorusFibration.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice`:
  local lifts with differences in the period lattice glue to a smooth Lagrangian section.
* `IsLagrangianTorusFibration.exists_forall_sub_mem_periodLattice_of_isLagrangianMap`: every
  smooth Lagrangian section has such local lifts.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice`:
  the gluing criterion for a global smooth Lagrangian section.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (local Lagrangian sections, the sheaf of closed one-forms modulo the period
  lattice and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3 (the Lagrangian class as
  the obstruction to a global Lagrangian section).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set Module Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

namespace IsLagrangianTorusFibration

variable [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) {s : B → M}
  (hs : ∀ b, π (s b) = b)

/-! ### Lagrangian sections lifted through the section map -/

/-- **A lifted section is isotropic at `b` exactly when `a^* ω = -s^* σ` at `b`.** Let `a` be a
local section of `T*B → B` near `b`, differentiable at `b`, and let `s'` agree with `Φ_s ∘ a` near
`b`. Then `s'` pulls `σ` back to zero at `b` if and only if `a` pulls the canonical symplectic form
`ω` of `T*B` back to `-s^* σ` at `b`. -/
theorem eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq (hsm : ContMDiff J I ∞ s)
    {a : B → CotangentBundle J B} {s' : B → M} {b : B}
    (ha : MDifferentiableAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b)
    (hproj : ∀ᶠ b' in 𝓝 b, (a b').proj = b')
    (heq : h.sectionMap hσc hs ∘ a =ᶠ[𝓝 b] s') :
    (∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ σ (s' b) (mfderiv J I s' b v) (mfderiv J I s' b w) = 0) ↔
      ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B) (a b)
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b v)
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b w) =
          -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) := by
  simp only [h.eval₂_mfderiv_of_sectionMap_eventuallyEq hσc hs hsm ha hproj heq,
    add_eq_zero_iff_eq_neg]

/-- **Local Lagrangian sections exist.** Near every point `b₀` of `B` there is a smooth one-form
`α` on `B` such that the smooth section `Φ_s ∘ α` of `π` (`sectionMapGraph`) pulls `σ` back to zero
on a neighbourhood of `b₀`: by the Poincaré lemma the closed form `s^* σ` is `dα` near `b₀`. -/
theorem exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero (hsm : ContMDiff J I ∞ s)
    (b₀ : B) :
    ∃ α : SmoothForm J B ℝ 1, ∀ᶠ b in 𝓝 b₀, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (h.sectionMapGraph hσc hs α b)
        (mfderiv J I (h.sectionMapGraph hσc hs α) b v)
        (mfderiv J I (h.sectionMapGraph hσc hs α) b w) = 0 := by
  -- A smooth primitive `ψ` of the closed form `s^* σ` near `b₀`.
  obtain ⟨U, hU, ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_nhds (r := ⊤) le_top
    (SmoothForm.mpullback s hsm σ).isSmoothForm
    (Eventually.of_forall fun b ↦ congrFun ((SmoothForm.isClosed_def _).1 (hσc.mpullback s hsm)) b)
  let α : SmoothForm J B ℝ 1 := ⟨ψ, hψ.mem_smoothBundleForms⟩
  refine ⟨α, Filter.mem_of_superset hU fun b hb v w ↦ ?_⟩
  rw [← SmoothForm.eval₂_mpullback _ (h.contMDiff_sectionMapGraph hσc hs hsm α),
    h.mpullback_sectionMapGraph hσc hs hsm α]
  -- `(s^* σ - dα)` vanishes at `b` because `dα = dψ = s^* σ` there.
  rw [SmoothBundleForm.eval₂_sub, sub_eq_zero, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
  exact congrArg (· ![v, w]) (hdψ b hb).symm

/-! ### Gluing local lifts -/

/-- **Local lifts with differences in the period lattice glue to a Lagrangian section.** Let
`(U_i)` be an open cover of `B` and let `a_i` be covector fields on `B`, smooth on `U_i`, which pull
the canonical symplectic form `ω` of `T*B` back to `-s^* σ` on `U_i`, so that each `Φ_s ∘ a_i` is a
Lagrangian section of `π` over `U_i`. If `a_i - a_j` takes values in the period lattice on every
overlap `U_i ∩ U_j`, then there is a smooth Lagrangian section `s'` of `π` with `s' = Φ_s ∘ a_i` on
each `U_i`. -/
theorem exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice
    (hsm : ContMDiff J I ∞ s) {ι : Type*} {U : ι → Set B}
    {a : ι → (b : B) → TangentSpace J b →L[ℝ] ℝ}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ b, ∃ i, b ∈ U i)
    (ha : ∀ i, ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) (U i))
    (hω : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B)
          (TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b))
          (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
            (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) b v)
          (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
            (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) b w) =
        -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w))
    (hΛ : ∀ i j, ∀ b ∈ U i ∩ U j, a i b - a j b ∈ h.periodLattice hσc b) :
    ∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s' ∧
      ∀ i, ∀ b ∈ U i, s' b = h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) := by
  choose idx hidx using hcov
  set s' : B → M := fun b ↦ h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a (idx b) b))
  -- On overlaps the local sections `Φ_s ∘ a_i` agree, since the lifts differ by periods.
  have hs'eq : ∀ i, ∀ b ∈ U i, s' b = h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a i b)) :=
    fun i b hb ↦ (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b _ _).2 (hΛ _ i b ⟨hidx b, hb⟩)
  -- Near each `b`, `s'` is `Φ_s ∘ a_i` for the chosen index `i` of `b`.
  have hloc : ∀ b, h.sectionMap hσc hs ∘ (fun b' ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b' (a (idx b) b'))
      =ᶠ[𝓝 b] s' := fun b ↦
    Filter.mem_of_superset ((hU (idx b)).mem_nhds (hidx b)) fun b' hb' ↦ (hs'eq _ b' hb').symm
  have hsmooth : ContMDiff J I ∞ s' := fun b ↦
    (((h.contMDiff_sectionMap hσc hs hsm) _).comp b
      ((ha (idx b)).contMDiffAt ((hU (idx b)).mem_nhds (hidx b)))).congr_of_eventuallyEq
      (hloc b).symm
  have hsec : ∀ b, π (s' b) = b := fun b ↦ h.proj_sectionMap hσc hs _
  refine ⟨s', hsmooth, hsec, ?_, hs'eq⟩
  rw [h.isLagrangianMap_iff_isIsotropicMap hsec (hsmooth.mdifferentiable (by simp)),
    isIsotropicMap_iff]
  intro b
  exact (h.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq hσc hs hsm
    (((ha (idx b)).contMDiffAt ((hU (idx b)).mem_nhds (hidx b))).mdifferentiableAt (by simp))
    (Eventually.of_forall fun _ ↦ rfl) (hloc b)).2 (hω _ b (hidx b))

/-- **Every smooth Lagrangian section has local lifts with differences in the period lattice.**
If `s'` is a smooth Lagrangian section of `π`, then every point `x` of `B` has an open
neighbourhood `U x` and a covector field `a x`, smooth on `U x`, with `Φ_s ∘ a x = s'` on `U x`;
these lifts pull the canonical symplectic form `ω` of `T*B` back to `-s^* σ`, and on every overlap
their difference takes values in the period lattice. -/
theorem exists_forall_sub_mem_periodLattice_of_isLagrangianMap (hsm : ContMDiff J I ∞ s)
    {s' : B → M} (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b)
    (hL : hσ.IsLagrangianMap J s') :
    ∃ U : B → Set B, ∃ a : B → (b : B) → TangentSpace J b →L[ℝ] ℝ,
      (∀ x, IsOpen (U x) ∧ x ∈ U x) ∧
      (∀ x, ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) (U x)) ∧
      (∀ x, ∀ b ∈ U x, h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) = s' b) ∧
      (∀ x, ∀ b ∈ U x, ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B)
            (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b))
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
              (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b v)
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
              (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b w) =
          -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w)) ∧
      ∀ x y, ∀ b ∈ U x ∩ U y, a x b - a y b ∈ h.periodLattice hσc b := by
  choose U _ hUo hxU a ha hab using fun x : B ↦
    h.exists_contMDiffOn_sectionMap_eq hσc hs hsm isOpen_univ hs'm.contMDiffOn
      (fun b _ ↦ hs' b) (mem_univ x)
  -- On `U x` the lift `a x` is the covector field `b ↦ (a x b).snd` read at `b`.
  have hmk : ∀ x, ∀ b ∈ U x, a x b = TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b).snd :=
    fun x b hb ↦ TotalSpace.ext (hab x b hb).1 HEq.rfl
  have hloc : ∀ x, ∀ b ∈ U x,
      (fun b' ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b' (a x b').snd) =ᶠ[𝓝 b] a x := fun x b hb ↦
    Filter.mem_of_superset ((hUo x).mem_nhds hb) fun b' hb' ↦ (hmk x b' hb').symm
  have hsec : ∀ x, ∀ b ∈ U x,
      h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b).snd) = s' b := fun x b hb ↦ by
    rw [← hmk x b hb]
    exact (hab x b hb).2
  have hiso := (isIsotropicMap_iff (hσ := hσ)).1 hL.isIsotropicMap
  refine ⟨U, fun x b ↦ (a x b).snd, fun x ↦ ⟨hUo x, hxU x⟩,
    fun x ↦ (ha x).congr fun b hb ↦ (hmk x b hb).symm, hsec, fun x b hb ↦ ?_,
    fun x y b hb ↦ ?_⟩
  · exact (h.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq hσc hs hsm
      ((((ha x).contMDiffAt ((hUo x).mem_nhds hb)).congr_of_eventuallyEq (hloc x b hb)
        ).mdifferentiableAt (by simp))
      (Eventually.of_forall fun _ ↦ rfl)
      (Filter.mem_of_superset ((hUo x).mem_nhds hb) fun b' hb' ↦ hsec x b' hb')).1 (hiso b)
  · exact (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b _ _).1
      ((hsec x b hb.1).trans (hsec y b hb.2).symm)

include hs in
/-- **The gluing criterion for a global Lagrangian section.** Relative to a smooth section `s`, the
fibration `π` has a smooth Lagrangian section if and only if every point `x` of `B` has an open
neighbourhood `U x` with a covector field `a x`, smooth on `U x`, pulling the canonical symplectic
form `ω` of `T*B` back to `-s^* σ` on `U x`, such that on every overlap `U x ∩ U y` the difference
`a x - a y` takes values in the period lattice. -/
theorem exists_isLagrangianMap_iff_exists_forall_sub_mem_periodLattice
    (hsm : ContMDiff J I ∞ s) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ U : B → Set B, ∃ a : B → (b : B) → TangentSpace J b →L[ℝ] ℝ,
        (∀ x, IsOpen (U x) ∧ x ∈ U x) ∧
        (∀ x, ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
          (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) (U x)) ∧
        (∀ x, ∀ b ∈ U x, ∀ v w : TangentSpace J b,
          SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B)
              (TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b))
              (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
                (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b v)
              (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
                (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (a x b)) b w) =
            -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w)) ∧
        ∀ x y, ∀ b ∈ U x ∩ U y, a x b - a y b ∈ h.periodLattice hσc b := by
  refine ⟨fun ⟨s', hs'm, hs', hL⟩ ↦ ?_, fun ⟨U, a, hU, ha, hω, hΛ⟩ ↦ ?_⟩
  · obtain ⟨U, a, hU, ha, -, hω, hΛ⟩ :=
      h.exists_forall_sub_mem_periodLattice_of_isLagrangianMap hσc hs hsm hs'm hs' hL
    exact ⟨U, a, hU, ha, hω, hΛ⟩
  · obtain ⟨s', hs'm, hs', hL, -⟩ :=
      h.exists_contMDiff_isLagrangianMap_of_forall_sub_mem_periodLattice hσc hs hsm
        (fun x ↦ (hU x).1) (fun b ↦ ⟨b, (hU b).2⟩) ha hω hΛ
    exact ⟨s', hs'm, hs', hL⟩

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate

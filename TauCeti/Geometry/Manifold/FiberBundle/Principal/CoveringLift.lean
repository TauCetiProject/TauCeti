/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# Lifts of a covering of the base to a principal bundle

Let `P → B` be a smooth principal `G`-bundle, `p : E → B` a surjective map, for instance a covering
projection, and `s : E → P` a lift of `p` to the total space. Every point of `P` is of the form
`s e · g` (`TauCeti.PrincipalBundle.exists_op_smul_lift_eq`). When `p` is a local diffeomorphism and
`s` is smooth, `e` and `g` can be chosen near every point of `P` to depend smoothly on the point,
through a local inverse of `p` (`TauCeti.PrincipalBundle.exists_localInverse_op_smul_eq`).

If `p` is the quotient by a covering action of a group `Γ`, a lift `s` may be equivariant for a map
`ρ : Γ → G`, in the sense that `s (γ • e) = s e · ρ(γ)⁻¹`. Smooth lifts to two principal bundles
with the same equivariance determine a smooth map between the bundles, which carries one lift to the
other (`TauCeti.PrincipalBundle.exists_equivariant_map_of_smul_eq`). A flat connection on `P`
provides such a lift of the universal cover of `B`, with `ρ` its holonomy representation
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`).

## Main results

* `TauCeti.PrincipalBundle.exists_op_smul_lift_eq`: every point of the total space is a right
  translate of a value of the lift.
* `TauCeti.PrincipalBundle.exists_localInverse_op_smul_eq`: near every point of `P`, smooth
  coordinates `x = s (ψ (π x)) · h x` relative to a smooth lift `s` of a local diffeomorphism.
* `TauCeti.PrincipalBundle.exists_equivariant_map_of_smul_eq`: a map of principal bundles from
  equivariant lifts of a covering.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Volume I, Interscience,
  1963, Chapter II, §9 (flat connections and their holonomy representations).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberCoord contMDiffAt_fiberCoord)

namespace TauCeti.PrincipalBundle

variable {𝕜 B G E : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {p : E → B} {s : E → ManifoldTotalSpace G P}

/-- If `s` is a lift of a surjective map `p : E → B` to the total space, then every point of the
total space is `s e · g` for some `e : E` and `g : G`. -/
theorem exists_op_smul_lift_eq (hp : Surjective p)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = p e) (x : ManifoldTotalSpace G P) :
    ∃ (e : E) (g : G), op g • s e = x := by
  obtain ⟨e, he⟩ := hp (ManifoldTotalSpace.proj G P x)
  exact ⟨e, ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G ((hsp e).trans he)⟩

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE]
  {HE : Type*} [TopologicalSpace HE] {IE : ModelWithCorners 𝕜 EE HE}
  [TopologicalSpace E] [ChartedSpace HE E]
  [LieGroup IG n G] [ContMDiffFiberBundle n G P IB IG]

/-- **Local coordinates relative to a lift of a local diffeomorphism.** Let `p : E → B` be a
surjective local diffeomorphism, for instance the projection of a smooth covering, and `s` a smooth
lift of `p` to the total space. Every point `x₁` of the total space has a neighbourhood on which
`x = s (ψ (π x)) · h x`, for a smooth local inverse `ψ` of `p` and a smooth function `h` to the
group. -/
theorem exists_localInverse_op_smul_eq (hp : Surjective p) (hloc : IsLocalDiffeomorph IE IB n p)
    (hs : ContMDiff IE (IB.prod IG) n s) (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = p e)
    (x₁ : ManifoldTotalSpace G P) :
    ∃ (ψ : B → E) (h : ManifoldTotalSpace G P → G), ∀ᶠ x in 𝓝 x₁,
      ContMDiffAt (IB.prod IG) IG n h x ∧
      ContMDiffAt IB IE n ψ (ManifoldTotalSpace.proj G P x) ∧
      (∀ᶠ b in 𝓝 (ManifoldTotalSpace.proj G P x), p (ψ b) = b) ∧
      op (h x) • s (ψ (ManifoldTotalSpace.proj G P x)) = x := by
  obtain ⟨e, he⟩ := hp (ManifoldTotalSpace.proj G P x₁)
  replace hloc := hloc e
  set ψ := hloc.localInverse
  have hU : ψ.source ∈ 𝓝 (ManifoldTotalSpace.proj G P x₁) :=
    he ▸ hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
  have hψp {b : B} (hb : b ∈ ψ.source) : p (ψ b) = b := hloc.localInverse_right_inv hb
  have hπ := ManifoldTotalSpace.contMDiff_proj n G P IB IG
  set t := trivializationAt G P (ManifoldTotalSpace.proj G P x₁)
  have ht : t.baseSet ∈ 𝓝 (ManifoldTotalSpace.proj G P x₁) :=
    t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P _)
  have hψs {b : B} (hb : b ∈ ψ.source) : ContMDiffAt IB IE n ψ b :=
    hloc.contMDiffOn_localInverse.contMDiffAt (hloc.localInverse_open_source.mem_nhds hb)
  refine ⟨ψ, fun x ↦ (fiberCoord G P (ManifoldTotalSpace.proj G P x₁)
    (s (ψ (ManifoldTotalSpace.proj G P x))))⁻¹ * fiberCoord G P (ManifoldTotalSpace.proj G P x₁) x,
    ?_⟩
  filter_upwards [hπ.continuous.continuousAt.preimage_mem_nhds (inter_mem hU ht)] with x hx
  have hx' : ManifoldTotalSpace.proj G P (s (ψ (ManifoldTotalSpace.proj G P x))) =
      ManifoldTotalSpace.proj G P x := (hsp _).trans (hψp hx.1)
  have hs' : ManifoldTotalSpace.proj G P (s (ψ (ManifoldTotalSpace.proj G P x))) ∈ t.baseSet :=
    hx'.symm ▸ hx.2
  exact ⟨(ContMDiffAt.comp x (contMDiffAt_fiberCoord hs')
      ((hs _).comp x ((hψs hx.1).comp x (hπ x)))).inv.mul (contMDiffAt_fiberCoord hx.2),
    hψs hx.1, eventually_of_mem (hloc.localInverse_open_source.mem_nhds hx.1)
      fun _ hb ↦ hψp hb, op_inv_fiberCoord_mul_fiberCoord_smul hx' hs'⟩

/-- **Bundle maps from equivariant lifts.** Let `p : E → B` be a smooth covering which is the
quotient by a group `Γ`, and let `s` and `t` be smooth lifts of `p` to the total spaces of two
principal `G`-bundles, with the same equivariance `s (γ • e) = s e · ρ(γ)⁻¹` and
`t (γ • e) = t e · ρ(γ)⁻¹`. Then there is a smooth map between the total spaces, over the identity
of the base and commuting with the right actions, which carries `s` to `t`. -/
theorem exists_equivariant_map_of_smul_eq {Γ : Type*} [Group Γ] [MulAction Γ E]
    (hp : IsQuotientCoveringMap p Γ) (hloc : IsLocalDiffeomorph IE IB n p)
    {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    [PrincipalBundle G Q] {ρ : Γ → G} {t : E → ManifoldTotalSpace G Q}
    (hs : ContMDiff IE (IB.prod IG) n s) (ht : ContMDiff IE (IB.prod IG) n t)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = p e)
    (htp : ∀ e, ManifoldTotalSpace.proj G Q (t e) = p e)
    (hsρ : ∀ γ e, s (γ • e) = op (ρ γ)⁻¹ • s e) (htρ : ∀ γ e, t (γ • e) = op (ρ γ)⁻¹ • t e) :
    ∃ Ψ : ManifoldTotalSpace G P → ManifoldTotalSpace G Q,
      ContMDiff (IB.prod IG) (IB.prod IG) n Ψ ∧
      (∀ (g : G) x, Ψ (op g • x) = op g • Ψ x) ∧
      (∀ x, ManifoldTotalSpace.proj G Q (Ψ x) = ManifoldTotalSpace.proj G P x) ∧
      ∀ e, Ψ (s e) = t e := by
  choose e g heg using exists_op_smul_lift_eq hp.surjective hsp
  set Ψ : ManifoldTotalSpace G P → ManifoldTotalSpace G Q := fun x ↦ op (g x) • t (e x)
  -- The value of `Ψ` at `s a · k` does not depend on the choices.
  have key (k : G) (a : E) : Ψ (op k • s a) = op k • t a := by
    set x := op k • s a
    have hx : op (g x) • s (e x) = op k • s a := heg x
    have hea : p (e x) = p a := by
      rw [← hsp, ← hsp a, ← ManifoldTotalSpace.proj_smul (op (g x)), hx,
        ManifoldTotalSpace.proj_smul]
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 hea
    replace hγ : γ • a = e x := hγ
    rw [← hγ, hsρ, smul_smul, ← op_mul, op_smul_eq_op_smul_iff] at hx
    simp only [Ψ]
    rw [← hγ, htρ, smul_smul, ← op_mul, hx]
  refine ⟨Ψ, fun x₁ ↦ ?_, fun k x ↦ ?_, fun x ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨ψ, h, hev⟩ := exists_localInverse_op_smul_eq (IG := IG) hp.surjective hloc hs hsp x₁
    obtain ⟨hh, hψ, -, -⟩ := hev.self_of_nhds
    have hsm : ContMDiffAt (IB.prod IG) (IB.prod IG) n
        (fun x ↦ op (h x) • t (ψ (ManifoldTotalSpace.proj G P x))) x₁ :=
      (contMDiff_op_smul (IB := IB) (IG := IG) (P := Q) (n := n) _).comp x₁
        (((ht _).comp x₁ (hψ.comp x₁ (ManifoldTotalSpace.contMDiff_proj n G P IB IG x₁))).prodMk hh)
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    rw [← key, hx.2.2.2]
  · conv_lhs => rw [← heg x, smul_smul, ← op_mul, key, op_mul, mul_smul]
  · simp only [Ψ]
    rw [ManifoldTotalSpace.proj_smul, htp, ← hsp, ← ManifoldTotalSpace.proj_smul (op (g x)), heg]
  · simpa using key 1 a

end TauCeti.PrincipalBundle

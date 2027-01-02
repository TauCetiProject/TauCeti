/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.PrescribedSelfDualPart
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.SelfDual.Projection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# Reducible solutions of the Seiberg–Witten equations and the wall

A solution `(A, ψ)` of the Seiberg–Witten equations is reducible if `ψ = 0`. The Dirac equation then
holds, and the curvature equation with perturbation `η` becomes `F_A⁺ = η`, an equation for the
connection `A` on the determinant line alone. This file determines the perturbations `η` for which
it has a solution. As elsewhere in this directory imaginary forms are indexed by real ones, so `F`
and `η` are real two-forms.

The connections are those of a principal bundle `P` over a closed oriented Riemannian four-manifold
`M`, and `F = c_L(A)` is the central curvature form of a real-valued `Ad`-invariant linear map `L`
on the Lie algebra (`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`). For the
determinant line, `P` is a `Spinᶜ` structure or its determinant circle bundle and `L` the real
weight of the determinant character.

* **The wall.** Let `L ξ = 1` for some `ξ` fixed by the adjoint action, and let `A₀` be a reference
  connection with curvature form `F₀`. There is a connection with `F⁺ = η⁺` exactly when `η` lies on
  the wall of the class `[F₀]` (`TauCeti.deRhamCohomology.selfDualWall`,
  `TauCeti.SeibergWitten.exists_selfDualPart_curvaturePairing_eq_selfDualPart_iff`). For self-dual
  `η` this holds exactly when `∫_M ⟨η - F₀, γ⟩ vol = 0` for every closed self-dual form `γ`
  (`TauCeti.SeibergWitten.exists_selfDualPart_curvaturePairing_eq_iff`). In other words, the
  self-dual harmonic part of `η - F₀` vanishes, and this condition does not depend on `A₀`. When
  `b₂⁺ = 1`, for the same `L` and self-dual `η`, it is the vanishing of the single number
  `w(g, η) = ∫_M ⟨η - F₀, ω_g⟩ vol`, for any nonzero closed self-dual form `ω_g`
  (`TauCeti.SeibergWitten.exists_selfDualPart_curvaturePairing_eq_iff_of_finrank_eq_one`).
* **The zero perturbation.** Suppose that the class `[F₀]` is nonzero with `∫_M F₀ ∧ F₀ ≥ 0`. Then
  the self-dual energy `∫_M |F⁺|² vol` of all connections on `P` is bounded below by a positive
  constant (in the namespace `TauCeti.SeibergWitten`,
  `exists_pos_forall_le_integralTopForm_inner_selfDualPart_curvaturePairing`). So there is an `L²`
  neighbourhood of `η = 0` of perturbations without reducible solutions
  (`TauCeti.SeibergWitten.exists_pos_forall_selfDualPart_curvaturePairing_ne`).

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open Bundle Module MulOpposite
open TauCeti.PrincipalBundle
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

section Neighbourhood

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG]
  {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG} {L : EG →L[ℝ] ℝ}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)
  (o : Manifold.Orientation I M (Fin (2 + 2)))

/-- **The self-dual curvature energy is bounded below off the wall.** Let `P` be a principal bundle
over a closed oriented Riemannian four-manifold and `F₀ = c_L(A)` the real curvature form of a
connection `A` on `P`, with `[F₀] ≠ 0` and `∫_M F₀ ∧ F₀ ≥ 0`. There is an `ε > 0` such that
`ε ≤ ∫_M |F⁺|² vol` for the real curvature form `F` of every connection on `P`. -/
theorem exists_pos_forall_le_integralTopForm_inner_selfDualPart_curvaturePairing
    (hA : IsConnectionForm A) (hF : hA.curvaturePairing hβ hL ∉ exactForms I M 2)
    (hFF : 0 ≤ integralTopForm o (RoughForm.wedge (k := 2) (l := 2)
      (hA.curvaturePairing hβ hL).val (hA.curvaturePairing hβ hL).val)) :
    ∃ ε > 0, ∀ (A' : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1)
      (hA' : IsConnectionForm A'),
      ε ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart o (hA'.curvaturePairing hβ hL)).val x)
        ((SmoothForm.selfDualPart o (hA'.curvaturePairing hβ hL)).val x) •
          riemannianVolumeForm o x) := by
  obtain ⟨ε, hε, h⟩ :=
    deRhamCohomology.exists_pos_forall_le_integralTopForm_inner_selfDualPart o
      (c := deRhamCohomology.mk I 2 ⟨_, hA.isClosed_curvaturePairing.mem_closedForms⟩)
      (mt (deRhamCohomology.mk_eq_zero_iff _ _ _).1 hF)
      (by rwa [deRhamCohomology.intersectionForm_mk])
  exact ⟨ε, hε, fun A' hA' ↦ h ⟨_, hA'.isClosed_curvaturePairing.mem_closedForms⟩
    (IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq hA' hA)⟩

/-- **A neighbourhood of the zero perturbation without reducible solutions.** Let `P` be a principal
bundle over a closed oriented Riemannian four-manifold and `F₀ = c_L(A)` the real curvature form of
a connection `A` on `P`, with `[F₀] ≠ 0` and `∫_M F₀ ∧ F₀ ≥ 0`. There is an `ε > 0` such that for
every two-form `η` with `∫_M |η|² vol < ε` no connection on `P` has `F⁺ = η`. -/
theorem exists_pos_forall_selfDualPart_curvaturePairing_ne
    (hA : IsConnectionForm A) (hF : hA.curvaturePairing hβ hL ∉ exactForms I M 2)
    (hFF : 0 ≤ integralTopForm o (RoughForm.wedge (k := 2) (l := 2)
      (hA.curvaturePairing hβ hL).val (hA.curvaturePairing hβ hL).val)) :
    ∃ ε > 0, ∀ η : SmoothForm I M ℝ 2,
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (η.val x) (η.val x) •
        riemannianVolumeForm o x) < ε →
      ∀ (A' : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1) (hA' : IsConnectionForm A'),
        SmoothForm.selfDualPart o (hA'.curvaturePairing hβ hL) ≠ η := by
  obtain ⟨ε, hε, h⟩ :=
    exists_pos_forall_le_integralTopForm_inner_selfDualPart_curvaturePairing hβ hL o hA hF hFF
  refine ⟨ε, hε, fun η hη A' hA' hA'η ↦ (h A' hA').not_gt ?_⟩
  rwa [hA'η]

end Neighbourhood

section SelfDualWall

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG]
  {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG} {L : EG →L[ℝ] ℝ}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)
  {ξ : EG} (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
  (o : Manifold.Orientation I M (Fin (2 + 2)))

include hξ hLξ in
/-- **The self-dual curvatures of the connections on `P` are the self-dual parts of a wall.** Let
`P` be a principal bundle over an oriented Riemannian four-manifold, and `L` an `Ad`-invariant
real-valued linear map on the Lie algebra with `L ξ = 1` for some `ξ` fixed by the adjoint action.
For a two-form `η`, some connection on `P` has a real curvature form `F` with `F⁺ = η⁺` if and only
if `η` lies on the wall of the class of the real curvature form of a reference connection `A`. -/
theorem exists_selfDualPart_curvaturePairing_eq_selfDualPart_iff (hA : IsConnectionForm A)
    {η : SmoothForm I M ℝ 2} :
    (∃ (A' : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA' : IsConnectionForm A'),
        SmoothForm.selfDualPart o (hA'.curvaturePairing hβ hL) = SmoothForm.selfDualPart o η) ↔
      η ∈ deRhamCohomology.selfDualWall (k := 1) o (deRhamCohomology.mk _ 2
        ⟨hA.curvaturePairing hβ hL, hA.isClosed_curvaturePairing.mem_closedForms⟩) := by
  rw [deRhamCohomology.mem_selfDualWall]
  constructor
  · rintro ⟨A', hA', h⟩
    exact ⟨⟨_, hA'.isClosed_curvaturePairing.mem_closedForms⟩,
      IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq hA' hA, h⟩
  · rintro ⟨ψ, hψ, h⟩
    rw [deRhamCohomology.mk_eq_mk_iff] at hψ
    obtain ⟨A', hA', h'⟩ :=
      (IsConnectionForm.exists_curvaturePairing_eq_add_iff (hβ := hβ) (hL := hL) hξ hLξ hA).2 hψ
    exact ⟨A', hA', by rw [h', ← h]; congr 1; exact add_sub_cancel _ _⟩

end SelfDualWall

section Wall

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]
  {G EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {A : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG} {L : EG →L[ℝ] ℝ}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)
  {ξ : EG} (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

include hξ hLξ

/-- **Reducible solutions exist exactly on the wall.** Let `P` be a principal bundle over a closed
oriented Riemannian four-manifold, and `L` an `Ad`-invariant real-valued linear map on the Lie
algebra with `L ξ = 1` for some `ξ` fixed by the adjoint action. Let `F₀ = c_L(A)` be the real
curvature form of a reference connection `A`, and let `η` be a self-dual two-form. Some connection
on `P` has a real curvature form `F` with `F⁺ = η` if and only if `∫_M ⟨η - F₀, γ⟩ vol = 0` for
every closed self-dual two-form `γ`, that is, if and only if the self-dual harmonic part of `η - F₀`
vanishes. Since the left side does not mention `A`, neither condition depends on it. -/
theorem exists_selfDualPart_curvaturePairing_eq_iff (hA : IsConnectionForm A)
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2} (hη : η ∈ SmoothForm.selfDualForms o) :
    (∃ (A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA' : IsConnectionForm A'),
        SmoothForm.selfDualPart o (hA'.curvaturePairing hβ hL) = η) ↔
      ∀ γ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M 2, γ ∈ SmoothForm.selfDualForms o →
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 2
          ((η - hA.curvaturePairing hβ hL).val x) (γ.val x) • riemannianVolumeForm o x) = 0 := by
  let φ : closedForms 𝓘(ℝ, CoordinateSpace n) M 2 :=
    ⟨_, (hA.isClosed_curvaturePairing (hβ := hβ) (hL := hL)).mem_closedForms⟩
  have key := deRhamCohomology.exists_mk_eq_and_selfDualPart_eq_iff o (k := 1) even_two
    (deRhamCohomology.mk _ 2 φ) hη
  -- The pairing condition is that of the class `[F₀]`, moved to one side.
  have hpair (γ : closedForms 𝓘(ℝ, CoordinateSpace n) M 2)
      (hγ : γ.val ∈ SmoothForm.selfDualForms o) :
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 2
          ((η - φ.val).val x) (γ.val.val x) • riemannianVolumeForm o x) = 0 ↔
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 2
          (η.val x) (γ.val.val x) • riemannianVolumeForm o x) =
        deRhamCohomology.intersectionForm o (deRhamCohomology.mk _ 2 φ)
          (deRhamCohomology.mk _ 2 γ) := by
    have hγc : γ.val ∈ compactlySupportedClosedForms 𝓘(ℝ, CoordinateSpace n) M 2 :=
      (mem_compactlySupportedClosedForms _).2
        ⟨by simp [compactlySupportedForms_eq_top], γ.property⟩
    rw [SmoothForm.integralTopForm_inner_sub_eq_sub_poincarePairing o φ.property hγc hγ η,
      ← deRhamCohomology.intersectionForm_toDeRhamCohomology,
      compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk, sub_eq_zero]
  have hwall := exists_selfDualPart_curvaturePairing_eq_selfDualPart_iff hβ hL hξ hLξ o hA (η := η)
  rw [deRhamCohomology.mem_selfDualWall, SmoothForm.selfDualPart_eq_self_of_mem_selfDualForms o hη]
    at hwall
  exact hwall.trans (key.trans ⟨fun h γ hγ hγ' ↦ (hpair ⟨γ, hγ⟩ hγ').2 (h ⟨γ, hγ⟩ hγ'),
    fun h γ hγ ↦ (hpair γ hγ).1 (h γ.val γ.property hγ)⟩)

/-- **Reducible solutions when `b₂⁺ = 1`.** In the situation of
`TauCeti.SeibergWitten.exists_selfDualPart_curvaturePairing_eq_iff`, let the space `H⁺` of classes
of closed self-dual two-forms be one-dimensional and let `γ₀ ≠ 0` be a closed self-dual two-form.
Some connection on `P` has a real curvature form `F` with `F⁺ = η` if and only if the wall
coordinate `w(g, η) = ∫_M ⟨η - F₀, γ₀⟩ vol` vanishes. -/
theorem exists_selfDualPart_curvaturePairing_eq_iff_of_finrank_eq_one (hA : IsConnectionForm A)
    (hb : finrank ℝ (deRhamCohomology.selfDualClasses o) = 1)
    {γ₀ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2}
    (hγ₀ : γ₀ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M 2) (hγ₀' : γ₀ ∈ SmoothForm.selfDualForms o)
    (hne : γ₀ ≠ 0) {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2}
    (hη : η ∈ SmoothForm.selfDualForms o) :
    (∃ (A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA' : IsConnectionForm A'),
        SmoothForm.selfDualPart o (hA'.curvaturePairing hβ hL) = η) ↔
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 2
        ((η - hA.curvaturePairing hβ hL).val x) (γ₀.val x) • riemannianVolumeForm o x) = 0 := by
  rw [exists_selfDualPart_curvaturePairing_eq_iff hβ hL hξ hLξ o hA hη]
  refine ⟨fun h ↦ h γ₀ hγ₀ hγ₀', fun h γ hγ hγ' ↦ ?_⟩
  obtain ⟨c, hc⟩ := deRhamCohomology.exists_eq_smul_of_finrank_selfDualClasses_eq_one o hb
    (γ₀ := ⟨γ₀, hγ₀⟩) (γ := ⟨γ, hγ⟩) hγ₀' (fun h₀ ↦ hne (congrArg Subtype.val h₀)) hγ'
  have hγγ₀ : γ = c • γ₀ := congrArg Subtype.val hc
  rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm, hγγ₀,
    SmoothForm.integralTopForm_inner_smul_left,
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm, h, mul_zero]

end Wall

end TauCeti.SeibergWitten

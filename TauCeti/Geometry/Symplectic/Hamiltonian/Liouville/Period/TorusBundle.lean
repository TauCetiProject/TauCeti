/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Fibration
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Section
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph

/-!
# A regular Lagrangian torus fibration and its torus bundle `T*B/Λ`

Let `σ` be a symplectic form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
onto a boundaryless Hausdorff manifold `B` of dimension `n`, with period lattices
`Λ_b ⊆ T*_b B` (`IsLagrangianTorusFibration.periodLattice`). This file shows that `Λ` is a closed
lattice family, so that its torus bundle `T*B/Λ` (`IsLagrangianTorusFibration.torusBundle`, an
instance of `TauCeti.CotangentBundle.TorusBundle`) is a symplectic manifold, and identifies `M`
with `T*B/Λ` by any smooth section of `π`. No global frame of `Λ` is assumed: the period lattice
may have nontrivial monodromy, as for the spherical pendulum.

* **The period lattice is a closed lattice family**
  (`IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`). Near every point of `B`
  there are local action coordinates `a : B → ℝⁿ` with `Λ_b = 2π (ℤ da₁ + ⋯ + ℤ daₙ)`
  (`IsLagrangianTorusFibration.exists_periodLattice_eq_closure_mvfderiv`). Extending the germ of
  `a` to a globally smooth map `A`, the exact one-forms `2π dAᵢ` are a lattice frame of `Λ` near the
  point. Their values form a basis of the cotangent spaces there because they span the full lattice
  `Λ_b`, and they are closed since `d ∘ d = 0`.
* **The section map descends to `T*B/Λ`.** For a section `s` of `π`, the section map
  `Φ_s(ξ) = (-ξ) • s(b)` (`IsLagrangianTorusFibration.sectionMap`) has as fibres exactly the cosets
  of the period lattice, which are the classes of `T*B/Λ`. So it descends to a bijection
  `T*B/Λ → M` over `B` (`IsLagrangianTorusFibration.torusBundleSectionMap`). For a smooth section
  it is a local diffeomorphism, since `Φ_s` and the quotient map are, hence a diffeomorphism
  (`IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`), and it pulls `σ` back to the
  symplectic form of `T*B/Λ` descended from the canonical form `ω = -dλ`, plus the pullback of
  `s^* σ` along the projection `T*B/Λ → B`
  (`IsLagrangianTorusFibration.mpullback_torusBundleSectionDiffeomorph`), because
  `Φ_s^* σ = ω + π^* (s^* σ)` (`IsLagrangianTorusFibration.mpullback_sectionMap`).
* **Lagrangian sections.** Hence a regular Lagrangian torus fibration has a smooth Lagrangian
  section exactly when it is symplectomorphic over `B` to its model `T*B/Λ`
  (`IsLagrangianTorusFibration.exists_lagrangian_section_iff_torusBundle`): a Lagrangian section
  gives such a symplectomorphism, and conversely the image of the zero section of `T*B/Λ`, which
  is Lagrangian, is a Lagrangian section of `π`.

When `Λ` is spanned by a global frame of one-forms, the same identification with the orbit space
`TauCeti.CotangentBundle.LatticeQuotient` is
`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionDiffeomorph`.

## Main definitions

* `IsLagrangianTorusFibration.periodLatticeFamily`: the period lattice as a family of subgroups of
  the cotangent spaces `TangentSpace J b →L[ℝ] ℝ`, the type of lattice families of
  `TauCeti.CotangentBundle.TorusBundle`.
* `IsLagrangianTorusFibration.torusBundle`: the torus bundle `T*B/Λ` of the period lattice.
* `IsLagrangianTorusFibration.torusBundleSectionMap`: the map `T*B/Λ → M` induced by the section
  map of a section.
* `IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`: for a smooth section, this map as a
  diffeomorphism.

## Main results

* `IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`: the period lattice is
  locally spanned by closed one-forms.
* `IsLagrangianTorusFibration.mpullback_torusBundleSectionDiffeomorph`: the pullback of `σ` along
  the diffeomorphism of a smooth section.
* `IsLagrangianTorusFibration.exists_lagrangian_section_iff_torusBundle`: `π` has a smooth
  Lagrangian section exactly when it is symplectomorphic over `B` to `T*B/Λ`.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice `Λ ⊂ T*B`, the torus bundle `T*B / Λ`, and the
  identification of a fibration with a Lagrangian section with `T*B / Λ`).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set Module Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

variable (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### The period lattice is a closed lattice family -/

/-- **The period lattice as a family in `T*B`**: the period lattice `Λ_b` at each point `b`, as a
subgroup of the cotangent space `TangentSpace J b →L[ℝ] ℝ`, the form in which the torus bundle
`TauCeti.CotangentBundle.TorusBundle` takes a lattice family. -/
def periodLatticeFamily (b : B) : AddSubgroup (TangentSpace J b →L[ℝ] ℝ) :=
  h.periodLattice hσc b

/-- The period lattice family at `b` is the period lattice at `b`. -/
theorem periodLatticeFamily_apply (b : B) :
    h.periodLatticeFamily hσc b = h.periodLattice hσc b :=
  (rfl)

variable [BoundarylessManifold J B]

/-- **The period lattice is a closed lattice family.** Near every point of the base, the period
lattice of a regular Lagrangian torus fibration is spanned over `ℤ` by a frame of closed one-forms,
the exact forms `2π daᵢ` of local action coordinates `a`. -/
theorem isClosedLatticeFamily_periodLatticeFamily :
    IsClosedLatticeFamily (Fin (finrank ℝ F)) (h.periodLatticeFamily hσc) := by
  refine isClosedLatticeFamily_iff.2 fun b₀ ↦ ?_
  obtain ⟨a, V, hV, hb₀, -, hloc, hΛ⟩ := h.exists_periodLattice_eq_closure_mvfderiv hσc b₀
  -- The action coordinates are smooth on `V`; extend their germ at `b₀` to a smooth map `A`.
  obtain ⟨A, hA⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq
    (fun b hb ↦ (hloc b hb).contMDiffAt.contMDiffWithinAt) (hV.mem_nhds hb₀)
  obtain ⟨U, hUA, hU, hb₀U⟩ := eventually_nhds_iff.1 (hA.and (hV.mem_nhds hb₀))
  -- The frame `2π dAᵢ` of exact one-forms.
  set f : Fin (finrank ℝ F) → SmoothForm J B ℝ 0 := fun i ↦
    SmoothForm.ofFunction ⟨fun b ↦ A b i, contMDiff_pi_module_iff.1 A.contMDiff i⟩
  have hf (i : Fin (finrank ℝ F)) : (fun b ↦ (f i).val b 0) = fun b ↦ A b i :=
    SmoothForm.ofFunction_apply_zero _
  set α : Fin (finrank ℝ F) → SmoothForm J B ℝ 1 := fun i ↦ (2 * Real.pi) • mextDerivₗ J 0 (f i)
  -- On `U` the frame is `2π daᵢ`, since `A` agrees with `a` on the open set `U`.
  have hαU {x : B} (hx : x ∈ U) (i : Fin (finrank ℝ F)) :
      SmoothForm.degreeOneEquiv (α i) x = (2 * Real.pi) • mvfderiv J (fun c ↦ a c i) x := by
    have hAa : (fun b ↦ A b i) =ᶠ[𝓝 x] fun c ↦ a c i := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [(hUA y hy).1]
    simp only [α, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      SmoothForm.degreeOneEquiv_mextDerivₗ, hf, hAa.mvfderiv_eq]
  have hΛU {x : B} (hx : x ∈ U) : h.periodLattice hσc x =
      AddSubgroup.closure (range fun i ↦ (SmoothForm.degreeOneEquiv (α i) x : F →L[ℝ] ℝ)) := by
    simp only [hαU hx]
    exact hΛ x (hUA x hx).2
  -- The values of the frame span `T*_x B`, since they span the full lattice `Λ_x` over `ℤ`.
  have hspan {x : B} (hx : x ∈ U) :
      ⊤ ≤ Submodule.span ℝ (range fun i ↦ (SmoothForm.degreeOneEquiv (α i) x : F →L[ℝ] ℝ)) := by
    have htop := IsZLattice.span_top (K := ℝ) (L := (h.periodLattice hσc x).toIntSubmodule)
    rw [AddSubgroup.coe_toIntSubmodule] at htop
    refine htop.symm.le.trans (Submodule.span_le.2 ?_)
    rw [hΛU hx]
    exact (AddSubgroup.closure_le (K := (Submodule.span ℝ
      (range fun i ↦ (SmoothForm.degreeOneEquiv (α i) x : F →L[ℝ] ℝ))).toAddSubgroup)).2
        Submodule.subset_span
  refine ⟨U, hU, hb₀U, α, ⟨isLocalFrameOn_degreeOneEquiv_iff.2 fun x hx ↦
    ⟨linearIndependent_of_top_le_span_of_card_eq_finrank (hspan hx) ?_, hspan hx⟩,
      fun hx ↦ (h.periodLatticeFamily_apply hσc _).trans (hΛU hx)⟩, fun i y _ ↦ ?_⟩
  · rw [Fintype.card_fin]
    exact Subspace.dual_finrank_eq.symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq
  · -- Each `α i` is exact, hence closed.
    have hdd : mextDerivₗ J 1 (mextDerivₗ J 0 (f i)) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ J 0) (f i)
    simp [α, hdd]

/-- The period lattice is a smooth lattice family, so its torus bundle `T*B/Λ` is defined. -/
theorem isSmoothLatticeFamily_periodLatticeFamily :
    IsSmoothLatticeFamily (Fin (finrank ℝ F)) (h.periodLatticeFamily hσc) :=
  (h.isClosedLatticeFamily_periodLatticeFamily hσc).isSmoothLatticeFamily

/-- **The torus bundle `T*B/Λ` of a regular Lagrangian torus fibration**: the quotient of the
cotangent bundle of the base by the period lattice, a regular Lagrangian torus fibration over `B`
for the symplectic form descended from `T*B`. -/
abbrev torusBundle : Type _ :=
  TorusBundle (h.periodLatticeFamily hσc) (h.isSmoothLatticeFamily_periodLatticeFamily hσc)

/-! ### The section map on `T*B/Λ` -/

variable {s : B → M} (hs : ∀ b, π (s b) = b)

/-- **The section map on `T*B/Λ`.** The section map `Φ_s : T*B → M` of a section `s` is constant
on the classes of the torus bundle `T*B/Λ` of the period lattice, and so descends to it. -/
def torusBundleSectionMap : h.torusBundle hσc → M :=
  TorusBundle.lift _ (h.sectionMap hσc hs) fun z w hzw ↦ by
    obtain ⟨b, ξ⟩ := z
    obtain ⟨b', η⟩ := w
    obtain rfl : b = b' := TorusBundle.proj_eq_of_mk_eq_mk _ hzw
    exact (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b ξ η).2
      ((TorusBundle.mk_mk_eq_mk_mk_iff _).1 hzw)

/-- The map induced on `T*B/Λ` by the section map sends the class of a covector to the image of
that covector under the section map. -/
@[simp]
theorem torusBundleSectionMap_mk (z : CotangentBundle J B) :
    h.torusBundleSectionMap hσc hs (TorusBundle.mk _ z) = h.sectionMap hσc hs z :=
  TorusBundle.lift_mk _ _ _ z

/-- The map induced on `T*B/Λ` by the section map lifts the section map along the quotient
map. -/
theorem torusBundleSectionMap_comp_mk :
    h.torusBundleSectionMap hσc hs ∘ TorusBundle.mk _ = h.sectionMap hσc hs :=
  TorusBundle.lift_comp_mk _ _ _

/-- **The map induced by the section map lies over the base**: its composite with `π` is the
projection `T*B/Λ → B`. -/
theorem proj_torusBundleSectionMap (y : h.torusBundle hσc) :
    π (h.torusBundleSectionMap hσc hs y) = TorusBundle.proj _ y := by
  obtain ⟨z, rfl⟩ := TorusBundle.mk_surjective _ y
  rw [torusBundleSectionMap_mk, h.proj_sectionMap hσc hs, TorusBundle.proj_mk]

/-- The map induced on `T*B/Λ` by the section map is a bijection onto `M`: two covectors have the
same image exactly when they lie over the same point and differ by a period, that is when they
have the same class, and the section map is onto. -/
theorem bijective_torusBundleSectionMap : Bijective (h.torusBundleSectionMap hσc hs) := by
  refine ⟨fun y y' hyy' ↦ ?_, ?_⟩
  · obtain ⟨⟨b, ξ⟩, rfl⟩ := TorusBundle.mk_surjective _ y
    obtain ⟨⟨b', η⟩, rfl⟩ := TorusBundle.mk_surjective _ y'
    rw [torusBundleSectionMap_mk, torusBundleSectionMap_mk] at hyy'
    obtain rfl : b = b' := by
      simpa only [proj_sectionMap] using congrArg π hyy'
    exact (TorusBundle.mk_mk_eq_mk_mk_iff _).2
      ((h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b ξ η).1 hyy')
  · rw [← (TorusBundle.mk_surjective _).of_comp_iff, torusBundleSectionMap_comp_mk]
    exact h.surjective_sectionMap hσc hs

/-- **For a smooth section, the induced map is a local diffeomorphism** `T*B/Λ → M`: its composite
with the quotient map, a local diffeomorphism, is the section map, which is one. -/
theorem isLocalDiffeomorph_torusBundleSectionMap (hsm : ContMDiff J I ∞ s) :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I ∞ (h.torusBundleSectionMap hσc hs) := by
  intro y
  obtain ⟨z, rfl⟩ := TorusBundle.mk_surjective _ y
  refine IsLocalDiffeomorphAt.of_comp_right ?_ (TorusBundle.isLocalDiffeomorph_mk _ z)
  rw [torusBundleSectionMap_comp_mk]
  exact h.isLocalDiffeomorph_sectionMap hσc hs hsm z

/-- **The diffeomorphism `T*B/Λ ≃ M` defined by a smooth section** `s` of a regular Lagrangian
torus fibration, from the torus bundle of its period lattice: the class of a covector `ξ` at `b`
goes to `(-ξ) • s(b)`. It lies over `B` (`proj_torusBundleSectionDiffeomorph`). -/
def torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    h.torusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M :=
  (h.isLocalDiffeomorph_torusBundleSectionMap hσc hs hsm).diffeomorphOfBijective
    (h.bijective_torusBundleSectionMap hσc hs)

/-- The diffeomorphism defined by a smooth section is the map induced by its section map. -/
@[simp]
theorem coe_torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    ⇑(h.torusBundleSectionDiffeomorph hσc hs hsm) = h.torusBundleSectionMap hσc hs :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- **The diffeomorphism defined by a smooth section lies over the base.** -/
theorem proj_torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) (y : h.torusBundle hσc) :
    π (h.torusBundleSectionDiffeomorph hσc hs hsm y) = TorusBundle.proj _ y := by
  rw [coe_torusBundleSectionDiffeomorph, h.proj_torusBundleSectionMap hσc hs]

/-! ### The pullback of the symplectic form and Lagrangian sections -/

/-- **The pullback of the symplectic form along the diffeomorphism of a smooth section** is the
symplectic form of `T*B/Λ` plus the pullback of `s^* σ` along the projection `T*B/Λ → B`. -/
theorem mpullback_torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    SmoothForm.mpullback (h.torusBundleSectionDiffeomorph hσc hs hsm)
        (h.torusBundleSectionDiffeomorph hσc hs hsm).contMDiff σ =
      TorusBundle.symplecticForm _ (h.isClosedLatticeFamily_periodLatticeFamily hσc) +
        SmoothForm.mpullback (TorusBundle.proj _) (TorusBundle.contMDiff_proj _)
          (SmoothForm.mpullback s hsm σ) := by
  refine SmoothForm.mpullback_injective_of_surjective (TorusBundle.contMDiff_mk _)
    (TorusBundle.mk_surjective _) (fun z ↦
      ((TorusBundle.isLocalDiffeomorph_mk _).isInvertible_mfderiv (by simp) z).surjective) ?_
  rw [SmoothForm.mpullback_mpullback, map_add, TorusBundle.mpullback_mk_symplecticForm,
    SmoothForm.mpullback_mpullback]
  simp only [coe_torusBundleSectionDiffeomorph, torusBundleSectionMap_comp_mk,
    TorusBundle.proj_comp_mk]
  exact h.mpullback_sectionMap hσc hs hsm

/-- **A Lagrangian section identifies the fibration with its model.** If `s` is a smooth
Lagrangian section, `s^* σ = 0`, the diffeomorphism `T*B/Λ ≃ M` it defines over `B` pulls `σ`
back to the symplectic form of `T*B/Λ` descended from the canonical form `ω = -dλ`. -/
theorem mpullback_torusBundleSectionDiffeomorph_eq_symplecticForm (hsm : ContMDiff J I ∞ s)
    (hsσ : SmoothForm.mpullback s hsm σ = 0) :
    SmoothForm.mpullback (h.torusBundleSectionDiffeomorph hσc hs hsm)
        (h.torusBundleSectionDiffeomorph hσc hs hsm).contMDiff σ =
      TorusBundle.symplecticForm _ (h.isClosedLatticeFamily_periodLatticeFamily hσc) := by
  rw [mpullback_torusBundleSectionDiffeomorph, hsσ, map_zero, add_zero]

omit hs in
/-- **Lagrangian sections and the model `T*B/Λ`.** A regular Lagrangian torus fibration has a
smooth Lagrangian section exactly when there is a diffeomorphism from the torus bundle `T*B/Λ` of
its period lattice to `M`, over `B`, pulling `σ` back to the symplectic form of `T*B/Λ`. No global
frame of the period lattice is needed. -/
theorem exists_lagrangian_section_iff_torusBundle :
    (∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
        SmoothForm.mpullback s hsm σ = 0) ↔
      ∃ Ψ : h.torusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            TorusBundle.symplecticForm _ (h.isClosedLatticeFamily_periodLatticeFamily hσc) := by
  constructor
  · rintro ⟨s, hsm, hs, hsσ⟩
    exact ⟨h.torusBundleSectionDiffeomorph hσc hs hsm,
      h.proj_torusBundleSectionDiffeomorph hσc hs hsm,
      h.mpullback_torusBundleSectionDiffeomorph_eq_symplecticForm hσc hs hsm hsσ⟩
  · rintro ⟨Ψ, hΨπ, hΨσ⟩
    -- The image under `Ψ` of the zero section of `T*B/Λ` is a Lagrangian section of `π`.
    set z₀ : B → h.torusBundle hσc :=
      fun x ↦ TorusBundle.mk _ (TotalSpace.mk' (F →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv 0 x))
    have hz : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ z₀ :=
      (TorusBundle.contMDiff_mk _).comp
        (SmoothForm.degreeOneEquiv (0 : SmoothForm J B ℝ 1)).contMDiff
    refine ⟨Ψ ∘ z₀, Ψ.contMDiff.comp hz, fun b ↦ by rw [comp_apply, hΨπ, TorusBundle.proj_mk],
      ?_⟩
    rw [← SmoothForm.mpullback_mpullback _ _ hz Ψ.contMDiff, hΨσ,
      mpullback_comp_section_eq_neg_mextDerivₗ (TorusBundle.contMDiff_mk _)
        (TorusBundle.mpullback_mk_symplecticForm _ _), map_zero, neg_zero]

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

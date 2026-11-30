/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Section
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Fibration
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Compact
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization

/-!
# The period torus bundle of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
onto a boundaryless Hausdorff manifold `B` of dimension `n`, with period lattices
`Λ_b ⊆ T*_b B` (`IsLagrangianTorusFibration.periodLattice`). This file constructs the **period
torus bundle** `T*B/Λ` of the fibration and identifies `M` with it when `π` has a Lagrangian
section. No global frame of the period lattice is assumed, so the linear monodromy of `π` may be
nontrivial.

* **The period lattice is a closed lattice family.** Near every point `b₀` of the base there are
  action coordinates `a : B → ℝⁿ` with `Λ_b = 2π (ℤ da₁ + ⋯ + ℤ daₙ)` on a neighbourhood of `b₀`
  (`IsLagrangianTorusFibration.exists_periodLattice_eq_closure_mvfderiv`). Multiplying the `aᵢ` by
  a bump function equal to `1` near `b₀` turns the differentials `2π daᵢ` into global exact
  one-forms which still span `Λ` near `b₀`. So `Λ` is locally spanned by closed one-forms, a
  closed lattice family in the sense of `TauCeti.CotangentBundle.IsClosedLatticeFamily`
  (`IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`). Hence the torus bundle
  `T*B/Λ` (`TauCeti.CotangentBundle.TorusBundle`) of the period lattice is defined. It carries the
  symplectic form descended from the canonical form `ω = -dλ` of `T*B`, and its projection to `B`
  is again a regular Lagrangian torus fibration
  (`TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`): the model fibration of
  `π`.
* **A section identifies `M` with `T*B/Λ`.** The section map `Φ_s : T*B → M`,
  `Φ_s(ξ) = (-ξ) • s(b)`, of a smooth section `s` (`IsLagrangianTorusFibration.sectionMap`) has as
  fibres exactly the cosets of `Λ`, so it descends to a bijection `T*B/Λ → M`
  (`IsLagrangianTorusFibration.torusBundleSectionMap`) over `B`. This is a local diffeomorphism
  because `Φ_s` and the quotient map are, hence a diffeomorphism over `B`
  (`IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`), which pulls `σ` back to the
  symplectic form of `T*B/Λ` plus the pullback of `s^* σ` along the projection.
* **Lagrangian sections and the model.** Consequently `π` has a smooth Lagrangian section exactly
  when there is a symplectomorphism `T*B/Λ ≃ M` over `B`
  (`IsLagrangianTorusFibration.exists_lagrangian_section_iff_torusBundle`): a Lagrangian section
  gives one by the previous point, and conversely the zero section of `T*B/Λ` is Lagrangian. This
  is Duistermaat's identification of a regular Lagrangian torus fibration admitting a Lagrangian
  section with its model `T*B/Λ`. When the period lattice has a global frame, the comparison with
  the orbit space of that frame is `IsLagrangianTorusFibration.exists_lagrangian_section_iff`.

## Main results

* `IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`: the period lattice is
  locally spanned by closed one-forms.
* `IsLagrangianTorusFibration.torusBundleSectionMap`,
  `IsLagrangianTorusFibration.bijective_torusBundleSectionMap`,
  `IsLagrangianTorusFibration.isLocalDiffeomorph_torusBundleSectionMap`: the bijective local
  diffeomorphism `T*B/Λ → M` over `B` induced by the section map of a smooth section.
* `IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`,
  `IsLagrangianTorusFibration.mpullback_torusBundleSectionDiffeomorph`: the resulting
  diffeomorphism, and its pullback of `σ`.
* `IsLagrangianTorusFibration.mpullback_torusBundleSectionDiffeomorph_eq_symplecticForm`: for a
  Lagrangian section, it is a symplectomorphism.
* `IsLagrangianTorusFibration.exists_lagrangian_section_iff_torusBundle`: `π` has a smooth
  Lagrangian section exactly when it is symplectomorphic over `B` to its period torus bundle.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice `Λ ⊂ T*B`, the torus bundle `T*B/Λ`, and the
  identification of a fibration with a Lagrangian section with `T*B/Λ`).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set Filter Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle CotangentBundle.TorusBundle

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

/-- The period lattice `Λ_b = periodLattice b` of the fibration, read as a family of subgroups
`Λ_b ≤ T*_b B` of the cotangent spaces `TangentSpace J b →L[ℝ] ℝ` of the base rather than of the
dual `F →L[ℝ] ℝ` of the model space. This is the form in which lattice families of `T*B` are
stated (`TauCeti.CotangentBundle.IsClosedLatticeFamily`, `TauCeti.CotangentBundle.TorusBundle`). -/
abbrev periodLatticeFamily (b : B) : AddSubgroup (TangentSpace J b →L[ℝ] ℝ) :=
  h.periodLattice hσc b

variable [BoundarylessManifold J B]

/-- **The period lattice is a closed lattice family.** Every point of the base has an open
neighbourhood on which the period lattice is spanned over `ℤ` by a frame of closed one-forms. -/
theorem isClosedLatticeFamily_periodLatticeFamily :
    IsClosedLatticeFamily (Fin (finrank ℝ F)) (h.periodLatticeFamily hσc) := by
  refine isClosedLatticeFamily_iff.2 fun b₀ ↦ ?_
  obtain ⟨a, V, hV, hb₀, -, hloc, hΛ⟩ := h.exists_periodLattice_eq_closure_mvfderiv hσc b₀
  -- Each action coordinate `aᵢ` is smooth on `V`, so near `b₀` it agrees with a global smooth
  -- function `Gᵢ`.
  have hai (i : Fin (finrank ℝ F)) : ContMDiffOn J 𝓘(ℝ) ∞ (fun c ↦ a c i) V := fun b hb ↦
    ((contMDiffAt_pi_module_iff.1 (hloc b hb).contMDiffAt) i).contMDiffWithinAt
  choose G hG using fun i ↦ (hai i).exists_contMDiffMap_eventuallyEq (hV.mem_nhds hb₀)
  obtain ⟨W, hWG, hW, hb₀W⟩ := eventually_nhds_iff.1
    ((eventually_all.2 hG).and (hV.mem_nhds hb₀))
  -- On `W` the differentials of the `Gᵢ` are those of the `aᵢ`.
  have hdG (i : Fin (finrank ℝ F)) {b : B} (hb : b ∈ W) :
      mvfderiv J (G i) b = mvfderiv J (fun c ↦ a c i) b := by
    refine Filter.EventuallyEq.mvfderiv_eq ?_
    filter_upwards [hW.mem_nhds hb] with c hc using (hWG c hc).1 i
  set α : Fin (finrank ℝ F) → SmoothForm J B ℝ 1 := fun i ↦
    (2 * Real.pi) • mextDerivₗ J 0 (SmoothForm.ofFunction (G i))
  have hα (i : Fin (finrank ℝ F)) {b : B} (hb : b ∈ W) :
      (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ) =
        (2 * Real.pi) • mvfderiv J (fun c ↦ a c i) b := by
    rw [← hdG i hb]
    simp only [α, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      SmoothForm.degreeOneEquiv_mextDerivₗ, SmoothForm.ofFunction_apply_zero]
  have hΛW {b : B} (hb : b ∈ W) : h.periodLattice hσc b =
      AddSubgroup.closure (range fun i ↦ (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ)) := by
    rw [hΛ b (hWG b hb).2]
    simp only [hα _ hb]
    -- The two sides differ only by the identification `TangentSpace J b = F`.
    rfl
  refine ⟨W, hW, hb₀W, α, ⟨.of_linearIndependent_of_card_eq_finrank
    (by simp [ContinuousLinearMap.dual_finrank_eq])
    (fun i ↦ (SmoothForm.degreeOneEquiv (α i)).contMDiff.contMDiffOn) fun b hb ↦
      h.linearIndependent_of_periodLattice_le_closure hσc (by simp) (hΛW hb).le,
    fun hb ↦ hΛW hb⟩, fun i b _ ↦ ?_⟩
  simp [α, map_smul,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (SmoothForm.isClosed_mextDerivₗ _)]

/-- The period lattice is a smooth lattice family: it is locally spanned by smooth frames of
one-forms. -/
theorem isSmoothLatticeFamily_periodLatticeFamily :
    IsSmoothLatticeFamily (Fin (finrank ℝ F)) (h.periodLatticeFamily hσc) :=
  (h.isClosedLatticeFamily_periodLatticeFamily hσc).isSmoothLatticeFamily

/-! ### The section map on the period torus bundle -/

variable {s : B → M} (hs : ∀ b, π (s b) = b)

/-- **The section map on the period torus bundle.** The section map `Φ_s : T*B → M` of a section
`s` takes the same value on two covectors with the same class in `T*B/Λ`, so it descends to the
torus bundle of the period lattice. -/
def torusBundleSectionMap :
    TorusBundle _ (h.isSmoothLatticeFamily_periodLatticeFamily hσc) → M :=
  TorusBundle.lift _ (h.sectionMap hσc hs) fun z w hzw ↦ by
    obtain ⟨p, hp, rfl⟩ := (mk_eq_mk_iff _).1 hzw
    exact h.sectionMap_mk_add_of_mem hσc hs w.proj w.snd p hp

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
theorem proj_torusBundleSectionMap
    (y : TorusBundle _ (h.isSmoothLatticeFamily_periodLatticeFamily hσc)) :
    π (h.torusBundleSectionMap hσc hs y) = TorusBundle.proj _ y := by
  obtain ⟨z, rfl⟩ := TorusBundle.mk_surjective _ y
  rw [torusBundleSectionMap_mk, h.proj_sectionMap hσc hs, TorusBundle.proj_mk]

/-- The map induced on `T*B/Λ` by the section map is injective: two covectors with the same image
lie over the same point and differ by a period. -/
theorem injective_torusBundleSectionMap : Injective (h.torusBundleSectionMap hσc hs) := by
  intro y y' hyy'
  obtain ⟨⟨b, ξ⟩, rfl⟩ := TorusBundle.mk_surjective _ y
  obtain ⟨⟨b', η⟩, rfl⟩ := TorusBundle.mk_surjective _ y'
  rw [torusBundleSectionMap_mk, torusBundleSectionMap_mk] at hyy'
  obtain rfl : b = b' := by
    simpa only [proj_sectionMap] using congrArg π hyy'
  exact (mk_mk_eq_mk_mk_iff _).2 ((h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b ξ η).1 hyy')

/-- The map induced on `T*B/Λ` by the section map is surjective, since the section map is. -/
theorem surjective_torusBundleSectionMap : Surjective (h.torusBundleSectionMap hσc hs) := by
  rw [← (TorusBundle.mk_surjective _).of_comp_iff, torusBundleSectionMap_comp_mk]
  exact h.surjective_sectionMap hσc hs

/-- The map induced on `T*B/Λ` by the section map is a bijection onto `M`. -/
theorem bijective_torusBundleSectionMap : Bijective (h.torusBundleSectionMap hσc hs) :=
  ⟨h.injective_torusBundleSectionMap hσc hs, h.surjective_torusBundleSectionMap hσc hs⟩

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
    TorusBundle _ (h.isSmoothLatticeFamily_periodLatticeFamily hσc)
      ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M :=
  (h.isLocalDiffeomorph_torusBundleSectionMap hσc hs hsm).diffeomorphOfBijective
    (h.bijective_torusBundleSectionMap hσc hs)

/-- The diffeomorphism defined by a smooth section is the map induced by its section map. -/
@[simp]
theorem coe_torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    ⇑(h.torusBundleSectionDiffeomorph hσc hs hsm) = h.torusBundleSectionMap hσc hs :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- **The diffeomorphism defined by a smooth section lies over the base.** -/
theorem proj_torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s)
    (y : TorusBundle _ (h.isSmoothLatticeFamily_periodLatticeFamily hσc)) :
    π (h.torusBundleSectionDiffeomorph hσc hs hsm y) = TorusBundle.proj _ y := by
  rw [coe_torusBundleSectionDiffeomorph, h.proj_torusBundleSectionMap hσc hs]

/-! ### The pullback of the symplectic form -/

/-- **The pullback of the symplectic form along the diffeomorphism of a smooth section** is the
symplectic form of the period torus bundle `T*B/Λ` plus the pullback of `s^* σ` along the
projection `T*B/Λ → B`. -/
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

/-- **A Lagrangian section identifies the fibration with its period torus bundle.** If `s` is a
smooth Lagrangian section, `s^* σ = 0`, the diffeomorphism `T*B/Λ ≃ M` it defines over `B` pulls
`σ` back to the symplectic form of `T*B/Λ` descended from the canonical form `ω = -dλ`. -/
theorem mpullback_torusBundleSectionDiffeomorph_eq_symplecticForm (hsm : ContMDiff J I ∞ s)
    (hsσ : SmoothForm.mpullback s hsm σ = 0) :
    SmoothForm.mpullback (h.torusBundleSectionDiffeomorph hσc hs hsm)
        (h.torusBundleSectionDiffeomorph hσc hs hsm).contMDiff σ =
      TorusBundle.symplecticForm _ (h.isClosedLatticeFamily_periodLatticeFamily hσc) := by
  rw [mpullback_torusBundleSectionDiffeomorph, hsσ, map_zero, add_zero]

/-- **Lagrangian sections and the period torus bundle.** A regular Lagrangian torus fibration `π`
has a smooth Lagrangian section exactly when there is a diffeomorphism `T*B/Λ ≃ M` over `B`, from
the torus bundle of its period lattice, pulling `σ` back to the symplectic form of `T*B/Λ`. No
global frame of the period lattice is needed. -/
theorem exists_lagrangian_section_iff_torusBundle :
    (∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
        SmoothForm.mpullback s hsm σ = 0) ↔
      ∃ Ψ : TorusBundle _ (h.isSmoothLatticeFamily_periodLatticeFamily hσc)
          ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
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
    set z₀ : B → TorusBundle _ (h.isSmoothLatticeFamily_periodLatticeFamily hσc) :=
      fun x ↦ TorusBundle.mk _ (TotalSpace.mk' (F →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv 0 x))
    have hz : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ z₀ :=
      (TorusBundle.contMDiff_mk _).comp
        (SmoothForm.degreeOneEquiv (0 : SmoothForm J B ℝ 1)).contMDiff
    refine ⟨Ψ ∘ z₀, Ψ.contMDiff.comp hz, fun b ↦ by rw [comp_apply, hΨπ, TorusBundle.proj_mk],
      ?_⟩
    rw [← SmoothForm.mpullback_mpullback _ _ hz Ψ.contMDiff, hΨσ,
      mpullback_comp_section_eq_neg_mextDerivₗ (TorusBundle.contMDiff_mk _)
        (TorusBundle.mpullback_mk_symplecticForm _
          (h.isClosedLatticeFamily_periodLatticeFamily hσc)),
      map_zero, neg_zero]

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Fibration
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Section
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.DevelopingMap
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Compact

/-!
# The period torus bundle `T*B/Λ` of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on `M` with boundaryless model `I` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
onto a Hausdorff manifold `B` of dimension `n`, with period lattices
`Λ_b ⊆ T*_b B` (`IsLagrangianTorusFibration.periodLattice`). This file constructs the torus bundle
`T*B/Λ` of the fibration and identifies `M` with it as soon as `π` has a Lagrangian section. No
global frame of `Λ` is assumed: the linear monodromy of the fibration may be nontrivial, as it is
for the spherical pendulum.

* **The period lattice is a closed lattice family.** Near every point `b₀` of `B` there are action
  coordinates `a : B → ℝⁿ` with `Λ_b = 2π (ℤ da₁(b) + ⋯ + ℤ daₙ(b))`
  (`IsLagrangianTorusFibration.exists_periodLattice_eq_closure_mvfderiv`). Cutting `a` off by a
  smooth bump function gives a smooth map on all of `B` which agrees with `a` near `b₀`, and the
  exact one-forms `2π dGᵢ` of the cut-off map `G` are a closed lattice frame of `Λ` near `b₀`. So
  `Λ`, read as a family of subgroups of the cotangent spaces
  (`IsLagrangianTorusFibration.periodLatticeFamily`), is a closed lattice family
  (`IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`, in the sense of
  `TauCeti.CotangentBundle.IsClosedLatticeFamily`), and its torus bundle `T*B/Λ`
  (`IsLagrangianTorusFibration.periodTorusBundle`, an instance of
  `TauCeti.CotangentBundle.TorusBundle`) is a symplectic manifold, with the form descended from the
  canonical form `ω = -dλ` of `T*B`, and a regular Lagrangian torus fibration over `B`.
* **The section map descends to `T*B/Λ`.** For a section `s` of `π`, the section map
  `Φ_s : T*B → M`, `Φ_s(ξ) = (-ξ) • s(b)` (`IsLagrangianTorusFibration.sectionMap`), identifies
  exactly the covectors over the same point differing by a period. So it descends to a bijection
  `T*B/Λ → M` over `B` (`IsLagrangianTorusFibration.torusBundleSectionMap`), stated for the torus
  bundle of any smooth lattice family equal to the period lattice. For a smooth section this
  bijection is a local diffeomorphism, hence a diffeomorphism
  (`IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`). Since `Φ_s` pulls `σ` back to
  `ω + π^* (s^* σ)`, this diffeomorphism pulls `σ` back to the descended form plus the pullback of
  `s^* σ` to `T*B/Λ`.
* **Lagrangian sections and the model.** Hence `π` has a smooth Lagrangian section exactly when
  there is a diffeomorphism `T*B/Λ ≃ M` over `B` pulling `σ` back to the symplectic form of
  `T*B/Λ` (`IsLagrangianTorusFibration.exists_lagrangian_section_iff_torusBundle`,
  `IsLagrangianTorusFibration.exists_lagrangian_section_iff_periodTorusBundle`): the zero section of
  `T*B/Λ` is Lagrangian. This is Duistermaat's identification of a regular Lagrangian torus
  fibration having a Lagrangian section with its period torus bundle, in general. When `Λ` has a
  global closed frame, the same comparison with the orbit-space model
  `TauCeti.CotangentBundle.LatticeQuotient`
  (`IsLagrangianTorusFibration.exists_lagrangian_section_iff`) is deduced from it.

## Main definitions

* `IsLagrangianTorusFibration.periodLatticeFamily`: the period lattice as a family of subgroups of
  the cotangent spaces of `B`.
* `IsLagrangianTorusFibration.periodTorusBundle`: the torus bundle `T*B/Λ` of the period lattice.
* `IsLagrangianTorusFibration.torusBundleSectionMap`: the map `T*B/Λ → M` induced by the section
  map of a section.
* `IsLagrangianTorusFibration.torusBundleSectionDiffeomorph`: for a smooth section, this map as a
  diffeomorphism.

## Main results

* `IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`: the period lattice is
  locally spanned by closed one-forms on `B`.
* `IsLagrangianTorusFibration.isClosed_of_mem_periodLattice`: every smooth one-form taking values
  in the period lattice is closed.
* `IsLagrangianTorusFibration.isClosed_of_periodLattice_eq`: a family spanning the period lattice
  consists of closed one-forms, even in the absence of a smooth section.
* `IsLagrangianTorusFibration.isSmoothLatticeFamily_periodLatticeFamily`: in particular it is a
  smooth lattice family.
* `IsLagrangianTorusFibration.bijective_torusBundleSectionMap`,
  `IsLagrangianTorusFibration.isLocalDiffeomorph_torusBundleSectionMap`: the induced map is a
  bijective local diffeomorphism over `B`.
* `IsLagrangianTorusFibration.mpullback_torusBundleSectionDiffeomorph`,
  `IsLagrangianTorusFibration.mpullback_torusBundleSectionDiffeomorph_eq_symplecticForm`: the
  diffeomorphism pulls `σ` back to the model form plus the pullback of `s^* σ`, and to the model
  form for a Lagrangian section.
* `IsLagrangianTorusFibration.exists_lagrangian_section_iff_torusBundle`,
  `IsLagrangianTorusFibration.exists_lagrangian_section_iff_periodTorusBundle`: `π` has a smooth
  Lagrangian section exactly when it is symplectomorphic over `B` to its period torus bundle;
  `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_periodTorusBundle` states this for
  sections which are Lagrangian maps.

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
open Function Set Module Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

variable (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### The period lattice is a closed lattice family -/

/-- **The period lattice as a lattice family**: the period lattice `Λ_b ⊆ T*_b B`
(`IsLagrangianTorusFibration.periodLattice`), as a family of subgroups of the cotangent spaces
`TangentSpace J b →L[ℝ] ℝ` of `B`. This is the form in which lattice families of `T*B` are taken by
`TauCeti.CotangentBundle.IsClosedLatticeFamily` and `TauCeti.CotangentBundle.TorusBundle`. The
period lattice itself is a subgroup of `F →L[ℝ] ℝ`, definitionally the same type, but instance
search does not unfold `TangentSpace`, so it finds the instances of `TorusBundle` only for a family
declared with the cotangent spaces. -/
abbrev periodLatticeFamily (b : B) : AddSubgroup (TangentSpace J b →L[ℝ] ℝ) :=
  h.periodLattice hσc b

/-- **The period lattice is a closed lattice family.** Every point of the base of a regular
Lagrangian torus fibration has an open neighbourhood on which the period lattice is spanned over
`ℤ` by a frame of one-forms on `B` which are closed there. The forms are `2π dGᵢ`, for a smooth map
`G : B → ℝⁿ` agreeing near the point with local action coordinates. -/
theorem isClosedLatticeFamily_periodLatticeFamily :
    IsClosedLatticeFamily (Fin (finrank ℝ F)) (h.periodLatticeFamily hσc) := by
  refine isClosedLatticeFamily_iff.2 fun b₀ ↦ ?_
  obtain ⟨a, V, hV, hb₀, -, hloc, hΛ⟩ := h.exists_periodLattice_eq_closure_mvfderiv hσc b₀
  -- A globally smooth map `G` agreeing with the action coordinates `a` near `b₀`, and an open
  -- neighbourhood `U ⊆ V` of `b₀` on which they agree.
  have ha : ContMDiffOn J 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) ∞ a V := fun b hb ↦
    (hloc b hb).contMDiffAt.contMDiffWithinAt
  obtain ⟨G, hG⟩ := ha.exists_contMDiffMap_eventuallyEq (hV.mem_nhds hb₀)
  obtain ⟨U, hUsub, hU, hb₀U⟩ := mem_nhds_iff.1 (inter_mem hG (hV.mem_nhds hb₀))
  set α := developingForm (2 * Real.pi) G
  -- On `U`, the forms `α i = 2π dGᵢ` are the generators `2π daᵢ` of the period lattice.
  have hα (b : B) (hb : b ∈ U) : (fun i ↦ (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ)) =
      fun i ↦ (2 * Real.pi) • mvfderiv J (fun c ↦ a c i) b := by
    have hGa : (G : B → Fin (finrank ℝ F) → ℝ) =ᶠ[𝓝 b] a :=
      eventually_of_mem (hU.mem_nhds hb) fun c hc ↦ (hUsub hc).1
    have hab := (hloc b (hUsub hb).2).contMDiffAt.mdifferentiableAt (by simp)
    funext i
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [degreeOneEquiv_developingForm_apply, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply,
      hGa.mvfderiv_eq,
      mvfderiv_apply_apply hab v i, smul_apply, smul_eq_mul]
  have hli (b : B) (hb : b ∈ U) :
      LinearIndependent ℝ fun i ↦ (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ) := by
    rw [hα b hb]
    exact h.linearIndependent_of_periodLattice_le_closure hσc (by simp) (hΛ b (hUsub hb).2).le
  refine ⟨U, hU, hb₀U, α, ⟨.of_linearIndependent_of_card_eq_finrank
    (by simp [ContinuousLinearMap.dual_finrank_eq])
    (fun i ↦ (SmoothForm.degreeOneEquiv (α i)).contMDiff.contMDiffOn) hli,
    fun {b} hb ↦ (hΛ b (hUsub hb).2).trans (by rw [hα b hb])⟩, fun i b _ ↦ ?_⟩
  rw [(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (isClosed_developingForm _ G i)]
  simp

/-- **A smooth one-form taking values in the period lattice is closed.** Locally it is an
integer combination of a frame of closed period forms. This needs neither a global frame nor a
section of the fibration. -/
theorem isClosed_of_mem_periodLattice {γ : SmoothForm J B ℝ 1}
    (hγ : ∀ b, (SmoothForm.degreeOneEquiv γ b : F →L[ℝ] ℝ) ∈ h.periodLattice hσc b) :
    γ.IsClosed := by
  refine (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).2 fun b ↦ ?_
  simpa using ((h.isClosedLatticeFamily_periodLatticeFamily hσc).eventually_mextDerivₗ_eq_zero
    (γ := γ) (b := b) (Eventually.of_forall hγ)).self_of_nhds

section Generators

variable {ι : Type*} {α : ι → SmoothForm J B ℝ 1}
  (hΛ : ∀ b, h.periodLattice hσc b =
    AddSubgroup.closure (range fun i ↦ (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ)))

include hΛ

/-- Each covector `α i b` of a generating family is a period. -/
theorem degreeOneEquiv_mem_periodLattice (i : ι) (b : B) :
    (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ) ∈ h.periodLattice hσc b := by
  rw [hΛ]
  exact AddSubgroup.subset_closure ⟨i, rfl⟩

/-- **Forms spanning the period lattice are closed.** The family need not be a frame. -/
theorem isClosed_of_periodLattice_eq (i : ι) : (α i).IsClosed :=
  h.isClosed_of_mem_periodLattice hσc (h.degreeOneEquiv_mem_periodLattice hσc hΛ i)

end Generators

/-- The period lattice is a smooth lattice family: it is locally spanned by smooth frames of
one-forms. -/
theorem isSmoothLatticeFamily_periodLatticeFamily :
    IsSmoothLatticeFamily (Fin (finrank ℝ F)) (h.periodLatticeFamily hσc) :=
  (h.isClosedLatticeFamily_periodLatticeFamily hσc).isSmoothLatticeFamily

/-- **The period torus bundle** `T*B/Λ` of a regular Lagrangian torus fibration: the quotient of
the cotangent bundle of the base identifying two covectors over the same point that differ by a
period. It is a symplectic manifold, with the form `TorusBundle.symplecticForm` descended from the
canonical form of `T*B`, and a regular Lagrangian torus fibration over `B`
(`TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`). -/
abbrev periodTorusBundle : Type _ :=
  TorusBundle (h.periodLatticeFamily hσc) (h.isSmoothLatticeFamily_periodLatticeFamily hσc)

/-! ### The section map on `T*B/Λ` -/

/- The section map is set up for any smooth lattice family `Λ` equal to the period lattice, so that
it applies both to `periodTorusBundle` and to the torus bundle of the lattices spanned by a global
frame, which is identified with the orbit-space model `LatticeQuotient`. -/
variable {ι : Type*} {Λ : ∀ b : B, AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
  (hΛ : IsSmoothLatticeFamily ι Λ) (hΛπ : ∀ b, Λ b = h.periodLattice hσc b)
  {s : B → M} (hs : ∀ b, π (s b) = b)

include hΛπ in
/-- **The section map on `T*B/Λ`.** The section map `Φ_s : T*B → M` of a section `s` identifies
exactly the covectors over the same point differing by a period, so it descends to the torus bundle
`T*B/Λ` of any lattice family `Λ` equal to the period lattice, such as the period torus bundle
`periodTorusBundle`. -/
def torusBundleSectionMap : TorusBundle Λ hΛ → M :=
  TorusBundle.lift _ (h.sectionMap hσc hs) fun z w hzw ↦ by
    obtain ⟨p, hp, rfl⟩ := (TorusBundle.mk_eq_mk_iff _).1 hzw
    exact h.sectionMap_mk_add_of_mem hσc hs w.proj w.snd p (hΛπ w.proj ▸ hp)

/-- The map induced on `T*B/Λ` by the section map sends the class of a covector to the image of
that covector under the section map. -/
@[simp]
theorem torusBundleSectionMap_mk (z : CotangentBundle J B) :
    h.torusBundleSectionMap hσc hΛ hΛπ hs (TorusBundle.mk _ z) = h.sectionMap hσc hs z :=
  TorusBundle.lift_mk _ _ _ z

/-- The map induced on `T*B/Λ` by the section map lifts the section map along the quotient
map. -/
theorem torusBundleSectionMap_comp_mk :
    h.torusBundleSectionMap hσc hΛ hΛπ hs ∘ TorusBundle.mk _ = h.sectionMap hσc hs :=
  TorusBundle.lift_comp_mk _ _ _

/-- **The map induced by the section map lies over the base**: its composite with `π` is the
projection `T*B/Λ → B`. -/
theorem proj_torusBundleSectionMap (y : TorusBundle Λ hΛ) :
    π (h.torusBundleSectionMap hσc hΛ hΛπ hs y) = TorusBundle.proj _ y := by
  induction y using TorusBundle.ind with
  | h z =>
    rw [torusBundleSectionMap_mk, h.proj_sectionMap hσc hs]
    exact (TorusBundle.proj_mk _ z).symm

/-- The map induced on `T*B/Λ` by the section map is injective: two covectors with the same image
lie over the same point and differ by a period. -/
theorem injective_torusBundleSectionMap : Injective (h.torusBundleSectionMap hσc hΛ hΛπ hs) := by
  intro y y' hyy'
  induction y using TorusBundle.ind with | h z => ?_
  induction y' using TorusBundle.ind with | h w => ?_
  obtain ⟨b, ξ⟩ := z
  obtain ⟨b', η⟩ := w
  rw [torusBundleSectionMap_mk, torusBundleSectionMap_mk] at hyy'
  obtain rfl : b = b' := by
    simpa only [proj_sectionMap] using congrArg π hyy'
  refine (TorusBundle.mk_mk_eq_mk_mk_iff _).2 ?_
  rw [hΛπ]
  exact (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b ξ η).1 hyy'

/-- The map induced on `T*B/Λ` by the section map is surjective, since the section map is. -/
theorem surjective_torusBundleSectionMap :
    Surjective (h.torusBundleSectionMap hσc hΛ hΛπ hs) := by
  intro y
  obtain ⟨z, rfl⟩ := h.surjective_sectionMap hσc hs y
  exact ⟨TorusBundle.mk _ z, h.torusBundleSectionMap_mk hσc hΛ hΛπ hs z⟩

/-- The map induced on `T*B/Λ` by the section map is a bijection onto `M`. -/
theorem bijective_torusBundleSectionMap : Bijective (h.torusBundleSectionMap hσc hΛ hΛπ hs) :=
  ⟨h.injective_torusBundleSectionMap hσc hΛ hΛπ hs,
    h.surjective_torusBundleSectionMap hσc hΛ hΛπ hs⟩

variable [Finite ι]

/-- **For a smooth section, the induced map is a local diffeomorphism** `T*B/Λ → M`: its composite
with the quotient map, a local diffeomorphism, is the section map, which is one. -/
theorem isLocalDiffeomorph_torusBundleSectionMap (hsm : ContMDiff J I ∞ s) :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I ∞ (h.torusBundleSectionMap hσc hΛ hΛπ hs) := by
  intro y
  obtain ⟨z, rfl⟩ := TorusBundle.mk_surjective _ y
  refine IsLocalDiffeomorphAt.of_comp_right ?_ (TorusBundle.isLocalDiffeomorph_mk _ z)
  rw [torusBundleSectionMap_comp_mk]
  exact h.isLocalDiffeomorph_sectionMap hσc hs hsm z

/-- **The diffeomorphism `T*B/Λ ≃ M` defined by a smooth section** `s` of a regular Lagrangian
torus fibration: the class of a covector `ξ` at `b` goes to `(-ξ) • s(b)`. It lies over `B`
(`proj_torusBundleSectionDiffeomorph`). -/
def torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    TorusBundle Λ hΛ ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M :=
  (h.isLocalDiffeomorph_torusBundleSectionMap hσc hΛ hΛπ hs hsm).diffeomorphOfBijective
    (h.bijective_torusBundleSectionMap hσc hΛ hΛπ hs)

/-- The diffeomorphism defined by a smooth section is the map induced by its section map. -/
@[simp]
theorem coe_torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) :
    ⇑(h.torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm) =
      h.torusBundleSectionMap hσc hΛ hΛπ hs :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- **The diffeomorphism defined by a smooth section lies over the base.** -/
theorem proj_torusBundleSectionDiffeomorph (hsm : ContMDiff J I ∞ s) (y : TorusBundle Λ hΛ) :
    π (h.torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm y) = TorusBundle.proj _ y := by
  rw [coe_torusBundleSectionDiffeomorph, h.proj_torusBundleSectionMap hσc hΛ hΛπ hs]

/-! ### The pullback of the symplectic form -/

/-- **The pullback of the symplectic form along the diffeomorphism of a smooth section** is the
symplectic form of `T*B/Λ` plus the pullback of `s^* σ` along the projection `T*B/Λ → B`. -/
theorem mpullback_torusBundleSectionDiffeomorph
    (hsm : ContMDiff J I ∞ s) :
    SmoothForm.mpullback (h.torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm)
        (h.torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm).contMDiff σ =
      TorusBundle.symplecticForm hΛ
          ((h.isClosedLatticeFamily_periodLatticeFamily hσc).of_le hΛ (fun b ↦ (hΛπ b).le)) +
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

/-- **A Lagrangian section identifies the fibration with `T*B/Λ`.** If `s` is a smooth Lagrangian
section, `s^* σ = 0`, the diffeomorphism `T*B/Λ ≃ M` it defines over `B` pulls `σ` back to the
symplectic form of `T*B/Λ` descended from the canonical form `ω = -dλ`. -/
theorem mpullback_torusBundleSectionDiffeomorph_eq_symplecticForm
    (hsm : ContMDiff J I ∞ s) (hsσ : SmoothForm.mpullback s hsm σ = 0) :
    SmoothForm.mpullback (h.torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm)
        (h.torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm).contMDiff σ =
      TorusBundle.symplecticForm hΛ
        ((h.isClosedLatticeFamily_periodLatticeFamily hσc).of_le hΛ (fun b ↦ (hΛπ b).le)) := by
  rw [mpullback_torusBundleSectionDiffeomorph, hsσ, map_zero, add_zero]

/-- **Lagrangian sections and `T*B/Λ`.** For a smooth lattice family `Λ` equal to the period
lattice of a regular Lagrangian torus fibration `π : M → B`, `π` has a smooth Lagrangian section
exactly when there is a diffeomorphism `T*B/Λ ≃ M` over `B` pulling `σ` back to the symplectic form
of `T*B/Λ`. -/
theorem exists_lagrangian_section_iff_torusBundle :
    (∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
        SmoothForm.mpullback s hsm σ = 0) ↔
      ∃ Ψ : TorusBundle Λ hΛ ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            TorusBundle.symplecticForm hΛ
              ((h.isClosedLatticeFamily_periodLatticeFamily hσc).of_le hΛ
                (fun b ↦ (hΛπ b).le)) := by
  constructor
  · rintro ⟨s, hsm, hs, hsσ⟩
    exact ⟨h.torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm,
      h.proj_torusBundleSectionDiffeomorph hσc hΛ hΛπ hs hsm,
      h.mpullback_torusBundleSectionDiffeomorph_eq_symplecticForm hσc hΛ hΛπ hs hsm hsσ⟩
  · rintro ⟨Ψ, hΨπ, hΨσ⟩
    -- The image under `Ψ` of the zero section of `T*B/Λ` is a Lagrangian section of `π`.
    set z₀ : B → TorusBundle Λ hΛ := fun x ↦
      TorusBundle.mk _ (TotalSpace.mk' (F →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv 0 x))
    have hz : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ z₀ :=
      (TorusBundle.contMDiff_mk _).comp
        (SmoothForm.degreeOneEquiv (0 : SmoothForm J B ℝ 1)).contMDiff
    refine ⟨Ψ ∘ z₀, Ψ.contMDiff.comp hz, fun b ↦ by rw [comp_apply, hΨπ, TorusBundle.proj_mk],
      ?_⟩
    rw [← SmoothForm.mpullback_mpullback _ _ hz Ψ.contMDiff, hΨσ,
      mpullback_comp_section_eq_neg_mextDerivₗ (TorusBundle.contMDiff_mk _)
        (TorusBundle.mpullback_mk_symplecticForm _ _), map_zero, neg_zero]

/-- **Lagrangian sections and the period torus bundle.** A regular Lagrangian torus fibration
`π : M → B` has a smooth Lagrangian section exactly when there is a diffeomorphism `T*B/Λ ≃ M` over
`B` from its period torus bundle pulling `σ` back to the symplectic form of `T*B/Λ`. No global
frame of the period lattice is needed. -/
theorem exists_lagrangian_section_iff_periodTorusBundle :
    (∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
        SmoothForm.mpullback s hsm σ = 0) ↔
      ∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            TorusBundle.symplecticForm _ (h.isClosedLatticeFamily_periodLatticeFamily hσc) :=
  h.exists_lagrangian_section_iff_torusBundle hσc _ (fun _ ↦ rfl)

/-- **Lagrangian maps and the period torus bundle.** A regular Lagrangian torus fibration
`π : M → B` has a smooth section which is a Lagrangian map exactly when there is a diffeomorphism
`T*B/Λ ≃ M` over `B` from its period torus bundle pulling `σ` back to the symplectic form of
`T*B/Λ`. It follows from `exists_lagrangian_section_iff_periodTorusBundle`, since a smooth
section is a Lagrangian map exactly when it pulls `σ` back to zero. -/
theorem exists_isLagrangianMap_iff_exists_periodTorusBundle :
    (∃ s : B → M, ContMDiff J I ∞ s ∧ (∀ b, π (s b) = b) ∧ hσ.IsLagrangianMap J s) ↔
      ∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            TorusBundle.symplecticForm _ (h.isClosedLatticeFamily_periodLatticeFamily hσc) := by
  rw [← h.exists_lagrangian_section_iff_periodTorusBundle hσc]
  exact exists_congr fun _ ↦ ⟨fun ⟨hsm, hs, hL⟩ ↦
      ⟨hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).1 hL⟩,
    fun ⟨hsm, hs, hL⟩ ↦ ⟨hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).2 hL⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

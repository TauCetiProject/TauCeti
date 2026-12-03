/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Torsor
import TauCeti.Topology.Sets.OpenCover

/-!
# The Lagrangian class of a regular Lagrangian torus fibration in `H¹(B; Z¹/Λ)`

Let `σ` be a symplectic form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`. Local Lagrangian sections `s i` of `π` over the members of an
open cover `(U i)` of `B` have a torsor cocycle `t_ij = s j -ᵥ s i` with values in the sheaf `Z¹/Λ`
of closed one-forms modulo the period lattice (`IsLagrangianTorusFibration.torsorCocycle`), whose
class in the Čech cohomology of the cover does not depend on the sections. This file shows that its
image in the Čech cohomology `H¹(B; Z¹/Λ)` of `B`, the colimit over all open covers, does not
depend on the cover either. No global section of `π` is assumed.

* **Refinement.** Restricted along a refinement of covers, the torsor cocycle of the sections `s i`
  is the torsor cocycle of the restricted sections
  (`IsLagrangianTorusFibration.cochainsMap₁_torsorCochain`).
* **The Lagrangian class.** Local Lagrangian sections exist near every point of `B`, so `B` has an
  open cover carrying them
  (`IsLagrangianTorusFibration.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero`).
  Duistermaat's Lagrangian class `[t] ∈ H¹(B; Z¹/Λ)`
  (`IsLagrangianTorusFibration.lagrangianClass`) is the image of the class of the torsor cocycle
  of any such cover and any choice of local Lagrangian sections on it
  (`IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle`): two covers restrict to
  the cover by their pairwise intersections, on which the two restricted torsor cocycles have the
  same class.
* **The obstruction.** Since `Z¹/Λ` is a sheaf, the class vanishes exactly when the torsor cocycle
  on one, or any, cover is a coboundary
  (`IsLagrangianTorusFibration.lagrangianClass_eq_zero_iff`), hence exactly when `π` has a smooth
  Lagrangian section
  (`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_lagrangianClass_eq_zero`), and exactly
  when `π` is symplectomorphic over `B` to its model, the period torus bundle `T*B/Λ`
  (`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero`).
* **Fibrations with a section.** If `π` has a smooth section `s₀`, the Lagrangian class is the
  class `[s₀^* σ]_Λ` of the closed two-form `s₀^* σ` (`TauCeti.primitiveCechClass`)
  (`IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass`): on a cover carrying local
  primitives `α i` of `s₀^* σ`, the sections `Φ_{s₀} ∘ α i` are local Lagrangian sections whose
  torsor cocycle is the primitive cocycle `[α j - α i]`. In particular `[s₀^* σ]_Λ` does not depend
  on the section `s₀`.

The relation with the Chern class through the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` is not
treated here.

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## Main definitions

* `IsLagrangianTorusFibration.lagrangianClass`: the Lagrangian class of `π` in `H¹(B; Z¹/Λ)`.

## Main results

* `IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle`: every open cover with
  local Lagrangian sections computes the Lagrangian class.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_lagrangianClass_eq_zero`,
  `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero`: the class
  vanishes exactly when `π` has a smooth Lagrangian section, and exactly when `π` is
  symplectomorphic over `B` to `T*B/Λ`.
* `IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass`: for a fibration with a
  smooth section `s₀`, the class is `[s₀^* σ]_Λ`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Lagrangian class in `H¹(B; Z¹/Λ)`).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §12 (degree one Čech cohomology of a sheaf as a colimit over covers).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Function Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### Refining the torsor cocycle -/

section Refinement

variable {ι κ : Type w} {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)}
  {s : ι → B → M} (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i))
  (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)
  (φ : Limits.FormalCoproduct.mk κ V ⟶ Limits.FormalCoproduct.mk ι U)

/-- **The torsor cochain is natural under refinement**: restricted along a refinement `φ`, the
torsor cochain of local Lagrangian sections `s i` over the `U i` is the torsor cochain of the
sections `s (φ k)` over the members `V k` of the refinement. -/
@[simp]
theorem cochainsMap₁_torsorCochain :
    Topology.CechOne.cochainsMap₁ φ (h.torsorCochain hσc hsm hs hL) =
      h.torsorCochain hσc (fun k ↦ (hsm (φ.f k)).mono (leOfHom (φ.φ k)))
        (fun k b hb ↦ hs (φ.f k) b (leOfHom (φ.φ k) hb))
        (fun k b hb ↦ hL (φ.f k) b (leOfHom (φ.φ k) hb)) :=
  funext fun k ↦ funext fun l ↦ closedFormModPresheaf.ext fun y ↦ by
    rw [Topology.CechOne.cochainsMap₁_apply, closedFormModPresheaf_map_apply,
      torsorCochain_apply, torsorCochain_apply]

/-- The torsor cocycle is natural under refinement. -/
@[simp]
theorem cocyclesMap₁_torsorCocycle :
    Topology.CechOne.cocyclesMap₁ φ (h.torsorCocycle hσc hsm hs hL) =
      h.torsorCocycle hσc (fun k ↦ (hsm (φ.f k)).mono (leOfHom (φ.φ k)))
        (fun k b hb ↦ hs (φ.f k) b (leOfHom (φ.φ k) hb))
        (fun k b hb ↦ hL (φ.f k) b (leOfHom (φ.φ k) hb)) :=
  Subtype.ext <| by
    rw [Topology.CechOne.cocyclesMap₁_apply_coe, coe_torsorCocycle, coe_torsorCocycle,
      cochainsMap₁_torsorCochain]

end Refinement

/-! ### The class in the Čech cohomology of `B` -/

section Class

include h hσc in
/-- **Local Lagrangian sections on an open cover.** The base of a regular Lagrangian torus fibration
`π` has an open cover, indexed by its points, carrying smooth sections of `π` which pull `σ` back to
zero. No global section of `π` is needed. -/
theorem exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero :
    ∃ (U : B → Opens (TopCat.of B)) (s : B → B → M), IsOpenCover U ∧
      (∀ b, ContMDiffOn J I ∞ (s b) (U b)) ∧ (∀ b, ∀ y ∈ U b, π (s b y) = y) ∧
        ∀ b, ∀ y ∈ U b, ∀ v w : TangentSpace J y,
          SmoothBundleForm.eval₂ σ (s b y) (mfderiv J I (s b) y v) (mfderiv J I (s b) y w) = 0 := by
  choose W hW hbW s hsm hs hL using h.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  exact ⟨fun b ↦ ⟨W b, hW b⟩, s, IsOpenCover.of_forall_exists_mem fun b ↦ ⟨b, hbW b⟩, hsm, hs, hL⟩

/-- Two open covers with local Lagrangian sections give the same class in `H¹(B; Z¹/Λ)`: both
restrict to the cover by the pairwise intersections, where the restricted torsor cocycles have the
same class. -/
private theorem toCechCohomology_toHomology_torsorCocycle_eq {ι κ : Type u}
    {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)} (hU : IsOpenCover U)
    (hV : IsOpenCover V) {s : ι → B → M} {s' : κ → B → M}
    (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
    (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)
    (hs'm : ∀ k, ContMDiffOn J I ∞ (s' k) (V k)) (hs' : ∀ k, ∀ b ∈ V k, π (s' k b) = b)
    (hL' : ∀ k, ∀ b ∈ V k, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' k b) (mfderiv J I (s' k) b v) (mfderiv J I (s' k) b w) = 0) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (closedFormModPresheaf J (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.torsorCocycle hσc hsm hs hL)) =
      (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 V hV).app
        (closedFormModPresheaf J (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ V (h.torsorCocycle hσc hs'm hs' hL')) := by
  -- the cover by the pairwise intersections refines both covers
  have hW := hU.inf hV
  let φ : Limits.FormalCoproduct.mk _ (fun p : ι × κ ↦ U p.1 ⊓ V p.2) ⟶
      Limits.FormalCoproduct.mk _ U :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let ψ : Limits.FormalCoproduct.mk _ (fun p : ι × κ ↦ U p.1 ⊓ V p.2) ⟶
      Limits.FormalCoproduct.mk _ V :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  rw [← Topology.homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ φ hU hW,
    ← Topology.homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ ψ hV hW,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← Topology.CechOne.toHomology_cocyclesMap₁, ← Topology.CechOne.toHomology_cocyclesMap₁,
    cocyclesMap₁_torsorCocycle, cocyclesMap₁_torsorCocycle]
  -- on the common refinement, the two families of local Lagrangian sections have the same class
  exact congrArg _ (h.toHomology_torsorCocycle_eq hσc _ _ _ _ _ _)

/-- **Duistermaat's Lagrangian class** of a regular Lagrangian torus fibration `π`, in the Čech
cohomology `H¹(B; Z¹/Λ)` of `B` with values in the sheaf of closed one-forms modulo the period
lattice: the image of the class of the torsor cocycle `s j -ᵥ s i` of local Lagrangian sections
`s i` of `π` over the members of an open cover of `B`. Every such cover and every choice of local
Lagrangian sections give this class
(`IsLagrangianTorusFibration.toCechCohomology_toHomology_torsorCocycle`). -/
def lagrangianClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
      (closedFormModPresheaf J (h.periodLatticeFamily hσc)) :=
  have hU := h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 hU.choose
      hU.choose_spec.choose_spec.1).app _
    (Topology.CechOne.toHomology _ _ (h.torsorCocycle hσc hU.choose_spec.choose_spec.2.1
      hU.choose_spec.choose_spec.2.2.1 hU.choose_spec.choose_spec.2.2.2))

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)

/-- **Every cover computes the Lagrangian class.** For local Lagrangian sections `s i` of `π` over
the members of an open cover `(U i)` of `B`, the image of the class of their torsor cocycle in
`H¹(B; Z¹/Λ)` is the Lagrangian class of `π`. -/
theorem toCechCohomology_toHomology_torsorCocycle (hU : IsOpenCover U) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (closedFormModPresheaf J (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.torsorCocycle hσc hsm hs hL)) =
      h.lagrangianClass hσc :=
  h.toCechCohomology_toHomology_torsorCocycle_eq hσc hU _ hsm hs hL _ _ _

/-- **The Lagrangian class vanishes exactly when the torsor cocycle is a coboundary**, on any open
cover carrying local Lagrangian sections: since `Z¹/Λ` is a sheaf, `H¹(U; Z¹/Λ) → H¹(B; Z¹/Λ)` is
injective. -/
theorem lagrangianClass_eq_zero_iff (hU : IsOpenCover U) :
    h.lagrangianClass hσc = 0 ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (h.torsorCocycle hσc hsm hs hL) = 0 := by
  rw [← h.toCechCohomology_toHomology_torsorCocycle hσc hsm hs hL hU,
    Topology.CechOne.toHomology_eq_zero_iff]
  exact Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff
    ⟨closedFormModPresheaf J (h.periodLatticeFamily hσc),
      closedFormModPresheaf.isSheaf J (h.periodLatticeFamily hσc)⟩ hU
    (h.torsorCocycle hσc hsm hs hL)


/-- **The Lagrangian class is the obstruction to a Lagrangian section.** A regular Lagrangian torus
fibration `π` has a smooth Lagrangian section exactly when its Lagrangian class in `H¹(B; Z¹/Λ)`
vanishes. No global section of `π` is assumed. -/
theorem exists_isLagrangianMap_iff_lagrangianClass_eq_zero :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      h.lagrangianClass hσc = 0 := by
  obtain ⟨U, s, hU, hsm, hs, hL⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  exact (h.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero hσc hsm hs hL
    hU.exists_mem).trans (h.lagrangianClass_eq_zero_iff hσc hsm hs hL hU).symm

/-- **The Lagrangian class vanishes exactly when the fibration is its model `T*B/Λ`.** The
Lagrangian class of `π` in `H¹(B; Z¹/Λ)` vanishes if and only if there is a diffeomorphism
`T*B/Λ ≃ M` over `B` from the period torus bundle pulling `σ` back to the symplectic form of
`T*B/Λ`. -/
theorem exists_periodTorusBundle_iff_lagrangianClass_eq_zero :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      h.lagrangianClass hσc = 0 := by
  obtain ⟨U, s, hU, hsm, hs, hL⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  exact (h.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero hσc hsm hs hL
    hU.exists_mem).trans (h.lagrangianClass_eq_zero_iff hσc hsm hs hL hU).symm

/-- **For a fibration with a section, the Lagrangian class is the class of `s₀^* σ`.** If `s₀` is a
smooth section of `π`, the Lagrangian class of `π` is the class `[s₀^* σ]_Λ` of the closed two-form
`s₀^* σ` in `H¹(B; Z¹/Λ)`: on a cover carrying local primitives `α i` of `s₀^* σ`, the local
Lagrangian sections `Φ_{s₀} ∘ α i` have the primitive cocycle `[α j - α i]` as torsor cocycle. In
particular `[s₀^* σ]_Λ` does not depend on the section `s₀`. -/
theorem lagrangianClass_eq_primitiveCechClass {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) :
    h.lagrangianClass hσc =
      primitiveCechClass (h.periodLatticeFamily hσc) (SmoothForm.mpullback s₀ hs₀m σ)
        (hσc.mpullback s₀ hs₀m) := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive (hσc.mpullback s₀ hs₀m)
  rw [← toCechCohomology_toHomology_primitiveCocycle _ hU hα (hσc.mpullback s₀ hs₀m),
    ← h.torsorCocycle_sectionMapGraph_eq_primitiveCocycle hσc hs₀ hs₀m hα,
    h.toCechCohomology_toHomology_torsorCocycle hσc _ _ _ hU]

end Class

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

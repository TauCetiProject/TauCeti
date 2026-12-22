/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle
public import TauCeti.Topology.VectorBundle.Associated.Circle.FirstChernClass
import TauCeti.Topology.VectorBundle.Associated.Circle.Direction
import TauCeti.Topology.VectorBundle.Orientation.Gysin

/-!
# The transition class and the first Chern class of a circle bundle vanish together

A smooth principal circle bundle `P` over a manifold `M` has two integral classes in `H²(M; ℤ)`:
its transition class `TauCeti.circleBundleTransitionClass`, the image of its transition cocycle
under the connecting map of the exponential sequence on a good cover, read in singular cohomology,
which classifies `P` up to smooth equivariant isomorphism; and the first Chern class
`TauCeti.lineFirstChernClass` of its line `L = P ×_{U(1)} ℂ`, the Euler class of the underlying
oriented plane bundle. This file shows that, over a compact manifold, one vanishes exactly when the
other does (`TauCeti.circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero`). So a
principal circle bundle over a compact manifold has a global smooth section exactly when the first
Chern class of its line vanishes (`TauCeti.exists_section_iff_lineFirstChernClass_eq_zero`),
torsion classes included.

**From the transition class to the line.** A global smooth section `s` of `P` gives the
nowhere-vanishing section `x ↦ [s x, 1]` of `L`, which kills its Euler class
(`TauCeti.PrincipalBundle.lineFirstChernClass_eq_zero_of_continuous_section`,
`TauCeti.lineFirstChernClass_eq_zero_of_circleBundleTransitionClass_eq_zero`). This needs no
compactness.

**From the line to the transition class.** The transition class dies on the total space of `P`
(`TauCeti.singularCohomologyMap_proj_circleBundleTransitionClass_eq_zero`). The projection
`π₀ : L₀ → M` of the nonzero vectors of `L` factors through the total space of `P`, by
`[p, w] ↦ p · (w / ‖w‖)` (`TauCeti.PrincipalBundle.lineDirection`), so the transition class also
dies on `L₀`. By the Gysin sequence of `L`,
the kernel of `π₀^* : H²(M; ℤ) ⟶ H²(L₀; ℤ)` consists of the cup products of classes of `H⁰(M; ℤ)`
with the Euler class; when the Euler class vanishes this pullback is injective
(`TauCeti.VectorBundleOrientation.injective_singularCohomologyMap_zeroSectionComplProjHom_of_eulerClass_eq_zero`,
which uses the Thom isomorphism over a compact base), and the transition class is zero
(`TauCeti.circleBundleTransitionClass_eq_zero_of_lineFirstChernClass_eq_zero`).

Only the common vanishing of the two classes is proved here; no sign relating the classes
themselves is fixed. Comparing two principal circle bundles `P` and `Q` through the first Chern
classes of their lines would apply this to `P ⊗ Q⁻¹`, and needs the tensor law of the transition
class, which is not proved here.

## Main results

* `TauCeti.circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero`: over a compact
  manifold, the transition class vanishes exactly when the first Chern class of the line does.
* `TauCeti.exists_section_iff_lineFirstChernClass_eq_zero`: over a compact manifold, a principal
  circle bundle has a global smooth section exactly when the first Chern class of its line
  vanishes.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §6 and
  §11 (the Euler class of a circle bundle and its transition functions).
-/

public section

noncomputable section

open Bundle CategoryTheory Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (P : M → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]

section CircleBundle

variable (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]

/-- **A principal circle bundle whose line has vanishing first Chern class has vanishing
transition class.** Over a compact manifold, if the first Chern class of the line `P ×_{U(1)} ℂ`
vanishes, then so does the transition class of `P`. -/
theorem circleBundleTransitionClass_eq_zero_of_lineFirstChernClass_eq_zero [CompactSpace M]
    (h : lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0) :
    circleBundleTransitionClass P IM = 0 := by
  let : VectorBundle ℝ ℂ (AssociatedBundle Circle P ℂ) :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (AssociatedBundle Circle P ℂ)
  rw [lineFirstChernClass_def, complexEulerClass_def] at h
  -- With a vanishing Euler class, the pullback to the nonzero vectors of the line is injective.
  refine (VectorBundleOrientation.reindex _ (VectorBundleOrientation.complex ℂ _)
    |>.injective_singularCohomologyMap_zeroSectionComplProjHom_of_eulerClass_eq_zero _
      (zero_add 2) h ?_)
  -- The projection of the nonzero vectors of the line factors through `P`.
  have hfac : zeroSectionComplProjHom ℂ (AssociatedBundle Circle P ℂ) =
      TopCat.ofHom (PrincipalBundle.lineDirection P) ≫
        TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj Circle P⟩ := by
    ext v
    rw [zeroSectionComplProjHom_apply, ConcreteCategory.comp_apply]
    exact (PrincipalBundle.proj_lineDirection P v).symm
  rw [map_zero, hfac, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  exact (congrArg (TopCat.singularCohomologyMap (TopCat.ofHom (PrincipalBundle.lineDirection P)) 2)
    (singularCohomologyMap_proj_circleBundleTransitionClass_eq_zero P IM)).trans (map_zero _)

/-- **A principal circle bundle with vanishing transition class has a line with vanishing first
Chern class.** If the transition class of a smooth principal circle bundle `P` vanishes, so does
the first Chern class of its line `P ×_{U(1)} ℂ`. -/
theorem lineFirstChernClass_eq_zero_of_circleBundleTransitionClass_eq_zero
    (h : circleBundleTransitionClass P IM = 0) :
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0 := by
  obtain ⟨s, hs⟩ := (circleBundleTransitionClass_eq_zero_iff_exists_section P IM).1 h
  exact PrincipalBundle.lineFirstChernClass_eq_zero_of_continuous_section
    (((ManifoldTotalSpace.homeomorph Circle P).symm.continuous.comp hs.continuous).congr
      fun x ↦ (ManifoldTotalSpace.homeomorph Circle P).symm_apply_apply _)

/-- **The transition class of a principal circle bundle vanishes exactly when the first Chern
class of its line does.** Over a compact manifold, a smooth principal circle bundle `P` has
transition class zero in `H²(M; ℤ)` if and only if the first Chern class of its line
`P ×_{U(1)} ℂ`, the Euler class of the underlying oriented plane bundle, is zero. Torsion classes
are included. -/
theorem circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero [CompactSpace M] :
    circleBundleTransitionClass P IM = 0 ↔
      lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0 :=
  ⟨lineFirstChernClass_eq_zero_of_circleBundleTransitionClass_eq_zero P IM,
    circleBundleTransitionClass_eq_zero_of_lineFirstChernClass_eq_zero P IM⟩

/-- **A principal circle bundle over a compact manifold is trivial exactly when the first Chern
class of its line vanishes.** A smooth principal circle bundle `P` over a compact manifold has a
global section, smooth for the charts through the fibre, if and only if the first Chern class of
its line `P ×_{U(1)} ℂ` vanishes, torsion classes included. -/
theorem exists_section_iff_lineFirstChernClass_eq_zero [CompactSpace M] :
    (∃ s : ∀ x, P x, ContMDiff IM (IM.prod (𝓡 1)) ∞
        fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, s x⟩) ↔
      lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0 :=
  (circleBundleTransitionClass_eq_zero_iff_exists_section P IM).symm.trans
    (circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero P IM)

end CircleBundle

end TauCeti

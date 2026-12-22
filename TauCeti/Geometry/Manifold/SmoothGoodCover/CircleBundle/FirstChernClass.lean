/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle
public import TauCeti.Topology.VectorBundle.Associated.Circle.FirstChernClass
import TauCeti.Topology.VectorBundle.Associated.Circle.Character
import TauCeti.Topology.VectorBundle.Associated.Circle.Direction
import TauCeti.Topology.VectorBundle.Orientation.Gysin

/-!
# Circle bundles over a compact manifold are classified by the first Chern class of their line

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

**Comparing two bundles.** Both classes are additive: the transition class of `P ⊗ Q⁻¹` is the
difference of those of `P` and `Q` (`TauCeti.circleBundleTransitionClass_tensor`,
`TauCeti.circleBundleTransitionClass_inverse`), and so is the first Chern class of its line
(`TauCeti.PrincipalBundle.lineFirstChernClass_tensor`,
`TauCeti.PrincipalBundle.lineFirstChernClass_inverse`). Applying the common vanishing to `P ⊗ Q⁻¹`,
two smooth principal circle bundles over a compact manifold have the same transition class exactly
when their lines have the same first Chern class
(`TauCeti.circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq`). As the transition class
classifies principal circle bundles, so does the first Chern class: `P` and `Q` are isomorphic, by a
smooth `Circle`-equivariant isomorphism over the base, exactly when `c₁(P) = c₁(Q)`, torsion classes
included (`TauCeti.lineFirstChernClass_eq_iff_exists_equivariant`). No sign relating the two classes
themselves is fixed.

**Pulled-back first Chern classes.** With the naturality `c₁(f^* P) = f^* c₁(P)`
(`TauCeti.PrincipalBundle.lineFirstChernClass_pullback`), this gives the line form of the pullback
criterion `TauCeti.circleBundleTransitionClass_mem_range_iff_exists_equivariant_pullback`. If
`f : M → N` has a smooth section `g`, `f ∘ g = id`, a circle bundle `P` over a compact `M` has
`c₁(P)` in the image of `f^*` exactly when `P` is isomorphic to `f^* (g^* P)`
(`TauCeti.lineFirstChernClass_mem_range_iff_exists_equivariant_pullback`). On a compact product
`S × N`, `c₁(P)` is pulled back from `N` exactly when `P` is isomorphic to the pullback of its
restriction to a slice `{s₀} × N`
(`TauCeti.lineFirstChernClass_mem_range_snd_iff_exists_equivariant_pullback`).

## Main results

* `TauCeti.circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero`: over a compact
  manifold, the transition class vanishes exactly when the first Chern class of the line does.
* `TauCeti.exists_section_iff_lineFirstChernClass_eq_zero`: over a compact manifold, a principal
  circle bundle has a global smooth section exactly when the first Chern class of its line
  vanishes.
* `TauCeti.circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq`: over a compact manifold,
  two principal circle bundles have the same transition class exactly when their lines have the
  same first Chern class.
* `TauCeti.lineFirstChernClass_eq_iff_exists_equivariant`: principal circle bundles over a compact
  manifold are isomorphic exactly when their lines have the same first Chern class.
* `TauCeti.lineFirstChernClass_mem_range_iff_exists_equivariant_pullback`,
  `TauCeti.lineFirstChernClass_mem_range_snd_iff_exists_equivariant_pullback`: the first Chern
  class is pulled back along a retraction, or from a factor of a product, exactly when the bundle
  is the pullback of its restriction.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §6 and
  §11 (the Euler class of a circle bundle and its transition functions).
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (the first Chern class classifies complex line bundles).
-/

public section

noncomputable section

open Bundle CategoryTheory Module TopologicalSpace
open TauCeti.ManifoldTotalSpace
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

section Compare

variable (Q : M → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)]

/-- **Two principal circle bundles have the same transition class exactly when their lines have
the same first Chern class.** Over a compact manifold, smooth principal circle bundles `P` and `Q`
have equal transition classes in `H²(M; ℤ)` if and only if the first Chern classes of their lines
`P ×_{U(1)} ℂ` and `Q ×_{U(1)} ℂ` are equal. Torsion classes are included. -/
theorem circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq [CompactSpace M] :
    circleBundleTransitionClass P IM = circleBundleTransitionClass Q IM ↔
      lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) =
        lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  -- Both classes of `P ⊗ Q⁻¹` are differences, and they vanish together.
  have h := circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero
    (PrincipalBundle.Tensor Circle P (PrincipalBundle.Inverse Circle Q)) IM
  rwa [circleBundleTransitionClass_tensor, circleBundleTransitionClass_inverse,
    PrincipalBundle.lineFirstChernClass_tensor, PrincipalBundle.lineFirstChernClass_inverse,
    ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero, sub_eq_zero] at h

/-- **Principal circle bundles over a compact manifold are classified by the first Chern classes
of their lines.** Two smooth principal circle bundles `P` and `Q` over a compact manifold are
isomorphic, by a `Circle`-equivariant isomorphism over `M` which is smooth for the charts through
the fibre, exactly when their lines `P ×_{U(1)} ℂ` and `Q ×_{U(1)} ℂ` have the same first Chern
class in `H²(M; ℤ)`. Torsion classes are included. -/
theorem lineFirstChernClass_eq_iff_exists_equivariant [CompactSpace M] :
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) =
        lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) ↔
      ∃ φ : ∀ x, P x ≃ Q x, (∀ x (g : Circle) p, φ x (MulOpposite.op g • p) =
          MulOpposite.op g • φ x p) ∧
        ContMDiff (IM.prod (𝓡 1)) (IM.prod (𝓡 1)) ∞
          (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) :=
  (circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq P IM Q).symm.trans
    (circleBundleTransitionClass_eq_iff_exists_equivariant P IM Q)

end Compare

section Pullback

variable {P IM} {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N]

/-- **Circle bundles whose line has a first Chern class pulled back along a retraction.** Let
`f : M → N` be a smooth map with a smooth section `g : N → M`, `f ∘ g = id`, and `M` compact. A
smooth principal circle bundle `P` over `M` has the first Chern class of its line in the image of
`f^* : H²(N; ℤ) → H²(M; ℤ)` exactly when `P` is isomorphic, by a smooth `Circle`-equivariant
isomorphism over `M`, to the pullback along `f` of its restriction `g *ᵖ P` to `N`. Torsion classes
are included. -/
theorem lineFirstChernClass_mem_range_iff_exists_equivariant_pullback [CompactSpace M]
    (f : C^∞⟮IM, M; IN, N⟯) (g : C^∞⟮IN, N; IM, M⟯) (hfg : Function.LeftInverse f g) :
    letI (x : M) := nonempty_fiber_of_nonempty Circle P x
    letI (y : N) := nonempty_fiber_of_nonempty Circle ((g : N → M) *ᵖ P) y
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) ∈ LinearMap.range
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2).hom ↔
      ∃ φ : ∀ x, P x ≃ ((f : M → N) *ᵖ ((g : N → M) *ᵖ P)) x,
        (∀ x (a : Circle) p, φ x (MulOpposite.op a • p) = MulOpposite.op a • φ x p) ∧
          ContMDiff (IM.prod (𝓡 1)) (IM.prod (𝓡 1)) ∞
            (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) := by
  let (x : M) := nonempty_fiber_of_nonempty Circle P x
  let (y : N) := nonempty_fiber_of_nonempty Circle ((g : N → M) *ᵖ P) y
  let f' : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom ⟨f, f.contMDiff.continuous⟩
  let g' : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨g, g.contMDiff.continuous⟩
  -- The line of `f^* (g^* P)` has the first Chern class `f^* g^* c₁(P)`.
  have hc : lineFirstChernClass ℂ
      (AssociatedBundle Circle ((f : M → N) *ᵖ ((g : N → M) *ᵖ P)) ℂ) (finrank_self ℂ) =
      TopCat.singularCohomologyMap f' 2 (TopCat.singularCohomologyMap g' 2
        (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ))) :=
    (PrincipalBundle.lineFirstChernClass_pullback _ ⟨f, f.contMDiff.continuous⟩).trans
      (congrArg _ (PrincipalBundle.lineFirstChernClass_pullback P ⟨g, g.contMDiff.continuous⟩))
  -- Since `f ∘ g = id`, `g^* ∘ f^* = id` on `H²(N; ℤ)`.
  have hgf (c) : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g' 2 (TopCat.singularCohomologyMap f' 2 c) = c := by
    have h : g' ≫ f' = 𝟙 (TopCat.of N) := by
      ext y
      exact hfg y
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, h,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]
  rw [← lineFirstChernClass_eq_iff_exists_equivariant P IM, hc]
  refine ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
  rintro ⟨c, hc'⟩
  rw [← hc']
  exact congrArg (TopCat.singularCohomologyMap f' 2) (hgf c).symm

end Pullback

end CircleBundle

section Product

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type*}
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S]
  [ChartedSpace HS S] [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [T2Space S]
  [SecondCountableTopology S] [IS.Boundaryless]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [IN.Boundaryless]
  {P : S × N → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P (IS.prod IN) (𝓡 1)]

/-- **Circle bundles on a compact product whose line has a first Chern class pulled back from the
second factor.** Let `s₀` be a point of `S`, and `ι : N → S × N`, `y ↦ (s₀, y)`, the inclusion of
the slice `{s₀} × N`. A smooth principal circle bundle `P` over the compact product `S × N` has
the first Chern class of its line in the image of `pr₂^* : H²(N; ℤ) → H²(S × N; ℤ)` exactly when
`P` is isomorphic, by a smooth `Circle`-equivariant isomorphism over `S × N`, to
`pr₂ *ᵖ (ι *ᵖ P)`, the pullback of the restriction of `P` to the slice. Torsion classes are
included. -/
theorem lineFirstChernClass_mem_range_snd_iff_exists_equivariant_pullback
    [CompactSpace (S × N)] (s₀ : S) :
    letI (x : S × N) := nonempty_fiber_of_nonempty Circle P x
    letI ι : C^∞⟮IN, N; IS.prod IN, S × N⟯ := .prodMk (.const s₀) .id
    letI (y : N) := nonempty_fiber_of_nonempty Circle ((ι : N → S × N) *ᵖ P) y
    letI pr₂ : C^∞⟮IS.prod IN, S × N; IN, N⟯ := .snd
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) ∈ LinearMap.range
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom ⟨pr₂, pr₂.contMDiff.continuous⟩)
          2).hom ↔
      ∃ φ : ∀ x, P x ≃ ((pr₂ : S × N → N) *ᵖ ((ι : N → S × N) *ᵖ P)) x,
        (∀ x (a : Circle) p, φ x (MulOpposite.op a • p) = MulOpposite.op a • φ x p) ∧
          ContMDiff ((IS.prod IN).prod (𝓡 1)) ((IS.prod IN).prod (𝓡 1)) ∞
            (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) :=
  lineFirstChernClass_mem_range_iff_exists_equivariant_pullback (P := P)
    (.snd : C^∞⟮IS.prod IN, S × N; IN, N⟯) (.prodMk (.const s₀) .id) fun _ ↦ rfl

end Product

end TauCeti

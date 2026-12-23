/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor

/-!
# `Spinᶜ` structures pulled back along a retraction

Let `f : M → N` be a smooth map of manifolds with a smooth section `g : N → M`, `f ∘ g = id`, such
as the projection of a product to a factor. Then `f^* : H²(N; ℤ) → H²(M; ℤ)` is injective, and this
file reads this injectivity on `Spinᶜ` structures, through the action of `H²(M; ℤ)` on their
isomorphism classes by twisting (`TauCeti.SpinCStructure.isoClassAddAction`).

* **Twists by pulled-back bundles.** The twists of a `Spinᶜ` structure on `M` by the pullbacks
  `f^* Q` and `f^* Q'` of circle bundles over `N` are isomorphic exactly when `Q` and `Q'` are
  (`TauCeti.SpinCStructure.nonempty_twist_pullback_equiv_twist_pullback_iff`). The twist by a circle
  bundle `L` over `M` is isomorphic to the twist by `f^* (g^* L)` exactly when the transition class
  of `L` is pulled back from `N`
  (`TauCeti.SpinCStructure.nonempty_twist_equiv_twist_pullback_iff`).
* **Pulled-back structures.** Let `W` be a vector bundle over `N`. Two `Spinᶜ` structures on `W` are
  isomorphic exactly when their pullbacks to `f^* W` are
  (`TauCeti.SpinCStructure.nonempty_pullback_equiv_pullback_iff`). If `s` is a `Spinᶜ` structure on
  `W`, then a `Spinᶜ` structure on `f^* W` inducing the orientation of `f^* s` is isomorphic to the
  pullback of some `Spinᶜ` structure on `W` exactly when it is isomorphic to the twist of `f^* s` by
  the pullback of a circle bundle over `N`
  (`TauCeti.SpinCStructure.exists_equiv_pullback_iff_exists_twist_pullback_equiv`), since
  `f^* s ⊗ f^* Q ≃ f^* (s ⊗ Q)`.

Torsion classes are included throughout.

## References

* D. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, §5.2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CategoryTheory CliffordAlgebra Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SpinCStructure

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {IM : ModelWithCorners ℝ EM HM} [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  {IN : ModelWithCorners ℝ EN HN} [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [IN.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} [NeZero n]
  (f : C^∞⟮IM, M; IN, N⟯) (g : C^∞⟮IN, N; IM, M⟯) (hfg : Function.LeftInverse f g)

/-! ### Twists by pulled-back circle bundles -/

section Twist

variable {V : M → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (s : SpinCStructure F V n)

include hfg in
/-- **Twists by pulled-back circle bundles.** Let `f : M → N` be a smooth map with a smooth section
`g`, and `Q`, `Q'` smooth principal circle bundles over `N`. The twists of a `Spinᶜ` structure on
`M` by `f^* Q` and `f^* Q'` are isomorphic exactly when `Q` and `Q'` are isomorphic. -/
theorem nonempty_twist_pullback_equiv_twist_pullback_iff
    (Q : N → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ y, TopologicalSpace (Q y)]
    [FiberBundle Circle Q] [∀ y, MulAction Circleᵐᵒᵖ (Q y)] [PrincipalBundle Circle Q]
    [ContMDiffFiberBundle ∞ Circle Q IN (𝓡 1)]
    (Q' : N → Type) [TopologicalSpace (TotalSpace Circle Q')] [∀ y, TopologicalSpace (Q' y)]
    [FiberBundle Circle Q'] [∀ y, MulAction Circleᵐᵒᵖ (Q' y)] [PrincipalBundle Circle Q']
    [ContMDiffFiberBundle ∞ Circle Q' IN (𝓡 1)] :
    letI (y : N) := nonempty_fiber_of_nonempty Circle Q y
    letI (y : N) := nonempty_fiber_of_nonempty Circle Q' y
    Nonempty ((s.twist ((f : M → N) *ᵖ Q)).Equiv (s.twist ((f : M → N) *ᵖ Q'))) ↔
      Nonempty (PrincipalBundle.Equiv Circle Q Q') := by
  let (y : N) := nonempty_fiber_of_nonempty Circle Q y
  let (y : N) := nonempty_fiber_of_nonempty Circle Q' y
  -- Since `f ∘ g = id`, the pullback `f^*` is injective on `H²(N; ℤ)`.
  have h : TopCat.ofHom ⟨g, g.contMDiff.continuous⟩ ≫ TopCat.ofHom ⟨f, f.contMDiff.continuous⟩ =
      𝟙 (TopCat.of N) := by
    ext y
    exact hfg y
  rw [nonempty_twist_equiv_twist_iff IM, circleBundleTransitionClass_pullback f,
    circleBundleTransitionClass_pullback f, ← circleBundleTransitionClass_eq_iff_nonempty_equiv IN]
  exact (Function.LeftInverse.injective (g := TopCat.singularCohomologyMap
    (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom ⟨g, g.contMDiff.continuous⟩) 2) fun c ↦
        TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id h c).eq_iff

include hfg in
/-- **Twists by circle bundles with a pulled-back transition class.** Let `f : M → N` be a smooth
map with a smooth section `g`, and `L` a smooth principal circle bundle over `M`. The twist of a
`Spinᶜ` structure by `L` is isomorphic to its twist by `f^* (g^* L)` exactly when the transition
class of `L` is in the image of `f^* : H²(N; ℤ) → H²(M; ℤ)`. -/
theorem nonempty_twist_equiv_twist_pullback_iff
    (L : M → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
    [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
    [ContMDiffFiberBundle ∞ Circle L IM (𝓡 1)] :
    letI (x : M) := nonempty_fiber_of_nonempty Circle L x
    letI (y : N) := nonempty_fiber_of_nonempty Circle ((g : N → M) *ᵖ L) y
    Nonempty ((s.twist L).Equiv (s.twist ((f : M → N) *ᵖ ((g : N → M) *ᵖ L)))) ↔
      circleBundleTransitionClass L IM ∈ Set.range
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
            (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2)) := by
  let (x : M) := nonempty_fiber_of_nonempty Circle L x
  let (y : N) := nonempty_fiber_of_nonempty Circle ((g : N → M) *ᵖ L) y
  exact (nonempty_twist_equiv_twist_iff IM L _ s).trans
    ((circleBundleTransitionClass_eq_iff_exists_equivariant L IM _).trans
      (circleBundleTransitionClass_mem_range_iff_exists_equivariant_pullback f g hfg).symm)

end Twist

/-! ### Pullbacks of `Spinᶜ` structures -/

section Pullback

variable {W : N → Type} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContinuousFiberNorm F W]

include hfg in
/-- **Pullback along a retraction is injective on isomorphism classes of `Spinᶜ` structures.** Let
`f : M → N` be a smooth map with a smooth section `g`. Two `Spinᶜ` structures on a vector bundle `W`
over `N` are isomorphic exactly when their pullbacks to `f^* W` are. -/
theorem nonempty_pullback_equiv_pullback_iff (s t : SpinCStructure F W n) :
    Nonempty ((s.pullback f).Equiv (t.pullback f)) ↔ Nonempty (s.Equiv t) := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨φ⟩ ↦ ⟨φ.pullback f⟩⟩
  let o := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  -- As `f` is surjective, `s` and `t` induce the same orientation, so `t ≃ s ⊗ Q`.
  have ho (y : N) : s.fiberOrientation o y = t.fiberOrientation o y := by
    rw [← hfg y, ← OrthonormalFrameLift.fiberOrientation_pullback s det_toSpecialOrthogonal_pos f,
      ← OrthonormalFrameLift.fiberOrientation_pullback t det_toSpecialOrthogonal_pos f]
    exact (φ.fiberOrientation_eq det_toSpecialOrthogonal_pos o (g y)).symm
  obtain ⟨Q₀, _, _, _, _, _, ⟨ψ₀⟩⟩ := (exists_twist_equiv_iff_fiberOrientation_eq s t o).2 ho
  obtain ⟨Q, _, _, _, _, _, _, ⟨e⟩⟩ := exists_contMDiffFiberBundle_equiv IN Q₀
  let ψ : (s.twist Q).Equiv t := (twistEquiv (.refl s) e.symm).trans ψ₀
  let (y : N) := nonempty_fiber_of_nonempty Circle Q y
  -- Then `f^* s ⊗ f^* Q ≃ f^* s`, so `Q` is trivial.
  obtain ⟨χ⟩ := (nonempty_twist_pullback_equiv_twist_pullback_iff f g hfg (s.pullback f) Q
    (Bundle.Trivial N Circle)).1
      ⟨(s.twistPullbackEquiv _ _ _ _ _ f).trans <| (ψ.pullback f).trans <| φ.symm.trans <|
        ((twistTrivialEquiv s).symm.pullback f).trans (s.twistPullbackEquiv _ _ _ _ _ f).symm⟩
  exact ⟨((twistTrivialEquiv s).symm.trans (twistEquiv (.refl s) χ.symm)).trans ψ⟩

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M]
  [IM.Boundaryless] in
/-- **`Spinᶜ` structures pulled back from the base are the twists by pulled-back circle bundles.**
Let `f : M → N` be a surjective smooth map, `s` a `Spinᶜ` structure on a vector bundle `W` over `N`,
and `t` a `Spinᶜ` structure on `f^* W` inducing the same orientation as `f^* s`. Then `t` is
isomorphic to the pullback of a `Spinᶜ` structure on `W` exactly when it is isomorphic to the twist
of `f^* s` by the pullback of a smooth principal circle bundle over `N`. -/
theorem exists_equiv_pullback_iff_exists_twist_pullback_equiv (hf : Function.Surjective f)
    (s : SpinCStructure F W n) (t : SpinCStructure F ((f : M → N) *ᵖ W) n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (h : ∀ x, t.fiberOrientation o x = s.fiberOrientation o (f x)) :
    (∃ t' : SpinCStructure F W n, Nonempty (t.Equiv (t'.pullback f))) ↔
      ∃ (Q : N → Type) (_ : TopologicalSpace (TotalSpace Circle Q))
        (_ : ∀ y, TopologicalSpace (Q y)) (_ : FiberBundle Circle Q)
        (_ : ∀ y, MulAction Circleᵐᵒᵖ (Q y)) (_ : PrincipalBundle Circle Q)
        (_ : ContMDiffFiberBundle ∞ Circle Q IN (𝓡 1)) (_ : ∀ y, Nonempty (Q y)),
        Nonempty ((twist ((f : M → N) *ᵖ Q) (s.pullback f)).Equiv t) := by
  constructor
  · rintro ⟨t', ⟨φ⟩⟩
    have ho (y : N) : s.fiberOrientation o y = t'.fiberOrientation o y := by
      obtain ⟨x, rfl⟩ := hf y
      rw [← h x, ← OrthonormalFrameLift.fiberOrientation_pullback t' det_toSpecialOrthogonal_pos f]
      exact (φ.fiberOrientation_eq det_toSpecialOrthogonal_pos o x).symm
    obtain ⟨Q₀, _, _, _, _, _, ⟨ψ₀⟩⟩ := (exists_twist_equiv_iff_fiberOrientation_eq s t' o).2 ho
    obtain ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, ⟨e⟩⟩ := exists_contMDiffFiberBundle_equiv IN Q₀
    have hQ (y : N) := nonempty_fiber_of_nonempty Circle Q y
    let ψ : (s.twist Q).Equiv t' := (twistEquiv (.refl s) e.symm).trans ψ₀
    refine ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, hQ, ⟨?_⟩⟩
    exact ((s.twistPullbackEquiv _ _ _ _ _ f).trans (ψ.pullback f)).trans φ.symm
  · rintro ⟨Q, _, _, _, _, _, _, _, ⟨φ⟩⟩
    exact ⟨s.twist Q, ⟨φ.symm.trans (s.twistPullbackEquiv _ _ _ _ _ f)⟩⟩

end Pullback

end SpinCStructure

end TauCeti

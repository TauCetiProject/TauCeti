/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor

/-!
# Naturality of the action of `H²(M; ℤ)` on `Spinᶜ` structures

The group `H²(M; ℤ)` acts on the isomorphism classes of `Spinᶜ` structures on a vector bundle over a
manifold `M` by twisting with circle bundles (`TauCeti.SpinCStructure.isoClassAddAction`). For a
smooth map `f : N → M` this file proves that pullback of `Spinᶜ` structures is equivariant along
`f^* : H²(M; ℤ) → H²(N; ℤ)`, that is `f^*(a +ᵥ c) = f^* a +ᵥ f^* c`: twisting commutes with
pullback, and the transition class of a pulled-back circle bundle is the pullback of the transition
class. Since the action over `N` is free, if `d = a +ᵥ c` for two classes `c` and `d` of `Spinᶜ`
structures over `M` and `a ∈ H²(M; ℤ)`, then `f^* a = 0` exactly when the pullbacks of `c` and `d`
to `N` are isomorphic. This applies for instance to the inclusion of an open subset.

The action also commutes with the transport of `Spinᶜ` structures along isometries of vector
bundles over `M`.

## Main results

* `TauCeti.SpinCStructure.pullback_vadd`: pullback of `Spinᶜ` structures is equivariant.
* `TauCeti.SpinCStructure.map_vadd`: transport along fibrewise isometries is equivariant.
* `TauCeti.SpinCStructure.singularCohomologyMap_eq_zero_iff_pullback_eq`: for `d = a +ᵥ c`, the
  class `a` pulls back to zero exactly when `c` and `d` become isomorphic.

## References

* D. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, §5.2.
-/

public section

noncomputable section

open Bundle CategoryTheory Module TopologicalSpace
open TauCeti.OrthonormalFrameLift.IsoClass (map_mk mk_eq_mk_iff pullback_mk)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {IM : ModelWithCorners ℝ EM HM} [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  {IN : ModelWithCorners ℝ EN HN} [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [IN.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} [NeZero n]
  {V : M → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- **Pullback of `Spinᶜ` structures is equivariant.** For a smooth map `f : N → M`, a class `c` of
`Spinᶜ` structures over `M` and `a ∈ H²(M; ℤ)`, `f^*(a +ᵥ c) = f^* a +ᵥ f^* c`. -/
@[simp]
theorem pullback_vadd (c : IsoClass F V n) (a : H²(M; ℤ)) (f : C^∞⟮IN, N; IM, M⟯) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    letI := isoClassAddAction IN (F := F) (V := (f : N → M) *ᵖ V) (n := n)
    (a +ᵥ c).pullback f = (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2) a +ᵥ c.pullback f := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨Q, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM a
  let (x : M) := nonempty_fiber_of_nonempty Circle Q x
  rw [circleBundleTransitionClass_vadd_mk, pullback_mk, pullback_mk,
    ← circleBundleTransitionClass_pullback f, circleBundleTransitionClass_vadd_mk]
  exact mk_eq_mk_iff.2 ⟨(s.twistPullbackEquiv _ _ _ _ _ f).symm⟩

/-- **Transport of `Spinᶜ` structures is equivariant.** For fibrewise isometries
`Φ x : V x ≃ₗᵢ[ℝ] V' x` of vector bundles over `M`, a class `c` of `Spinᶜ` structures on `V` and
`a ∈ H²(M; ℤ)`, `Φ_*(a +ᵥ c) = a +ᵥ Φ_* c`. -/
@[simp]
theorem map_vadd {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {V' : M → Type}
    [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace ℝ (V' x)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℝ F' V']
    (c : IsoClass F V n) (a : H²(M; ℤ)) (Φ : ∀ x, V x ≃ₗᵢ[ℝ] V' x)
    (hΦ : Continuous fun v : TotalSpace F V ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' V')) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    letI := isoClassAddAction IM (F := F') (V := V') (n := n)
    (a +ᵥ c).map Φ hΦ = a +ᵥ c.map Φ hΦ := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨Q, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM a
  rw [circleBundleTransitionClass_vadd_mk, map_mk, map_mk, circleBundleTransitionClass_vadd_mk]
  exact congrArg _ (s.twist_map Q _ _ _ _ _).symm

/-- **The difference class of two `Spinᶜ` structures vanishes where they are isomorphic.** Let
`d = a +ᵥ c` with `a ∈ H²(M; ℤ)`, and let `f : N → M` be a smooth map. Then `f^* a = 0` exactly when
`f^* c = f^* d`. Torsion classes are included. -/
theorem singularCohomologyMap_eq_zero_iff_pullback_eq (c : IsoClass F V n) {d : IsoClass F V n}
    {a : H²(M; ℤ)} (f : C^∞⟮IN, N; IM, M⟯) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    a +ᵥ c = d → ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2) a = 0 ↔ c.pullback f = d.pullback f) := by
  let := isoClassAddAction IN (F := F) (V := (f : N → M) *ᵖ V) (n := n)
  rintro rfl
  rw [pullback_vadd, ← (vadd_left_injective IN (c.pullback f)).eq_iff, zero_vadd, eq_comm]

end TauCeti.SpinCStructure

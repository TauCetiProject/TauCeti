/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.Quotient

/-!
# Descending forms to the quotient of a free proper action

Let a finite-dimensional Lie group `G` act smoothly, freely and properly on a boundaryless manifold
`M`. The orbit space `M ⧸ G` is then a manifold, and the orbit projection `π : M → M ⧸ G` is a
surjective smooth submersion whose vertical tangent vectors at `x` are the orbit directions
`𝔤 · x` (`ProperSMul.isSubmersion_quotientMk`, `ProperSMul.ker_mfderiv_quotientMk`).

A smooth form `α` on `M` that is invariant under every element of `G` and that vanishes as soon as
one of its arguments is an orbit direction is the pullback `π^* β` of exactly one smooth form `β`
on `M ⧸ G` (`ProperSMul.existsUnique_mpullback_quotientMk_eq`). At one point, vanishing on the
orbit directions makes `α_x` depend on its arguments only through their images under `dπ_x`;
invariance compares the points of one orbit. This is the general form of the descent of the
restricted symplectic form in symplectic reduction, and of the curvature of a connection to the
base of a principal bundle. For a discrete group the orbit directions are zero, and the descent
of invariant forms is `TauCeti.SmoothForm.descend`.

The proofs use only that `π` is a surjective smooth submersion, constant on the orbits, whose
fibres are orbits and whose vertical tangent vectors are orbit directions, so they are stated for
any such map `π : M → B` first (`Manifold.IsSubmersion.existsUnique_mpullback_eq` and its
companions). This covers models of the orbit space other than `M ⧸ G`, such as the Delzant
quotient of a toric manifold.

## Main results

* `Manifold.IsSubmersion.existsUnique_mpullback_eq`,
  `Manifold.IsSubmersion.existsUnique_mpullback_eq_of_apply_fundamentalVectorField`,
  `Manifold.IsSubmersion.existsUnique_mpullback_eq_mextDerivₗ`,
  `Manifold.IsSubmersion.existsUnique_mpullback_eq_sub`,
  `Manifold.IsSubmersion.exists_mpullback_eq_sub_and_eq_add_mextDerivₗ`: the results below for a
  surjective smooth submersion whose fibres are the orbits and whose vertical tangent vectors are
  orbit directions.

* `ProperSMul.existsUnique_mpullback_quotientMk_eq`: an invariant form vanishing on the orbit
  directions is the pullback of a unique smooth form on the orbit space.
* `ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`,
  `ProperSMul.isClosed_of_mpullback_quotientMk_eq_mextDerivₗ`: the exterior derivative of an
  invariant one-form pairing the fundamental vector fields with constants descends to a unique
  closed two-form on the orbit space.
* `ProperSMul.existsUnique_mpullback_quotientMk_eq_sub`,
  `ProperSMul.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ`: for two such one-forms
  with the same constants, the difference descends to a one-form `γ` on the orbit space, and the
  descended two-forms differ by the exact form `dγ`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotient manifolds) and Chapter 14 (pullbacks of
  differential forms).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

open TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace Manifold.IsSubmersion

/-! ### Descent along a submersion whose fibres are the orbits -/

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H'' B] [IsManifold J ∞ B] {π : M → B}

/-- **Descent of basic forms along a submersion whose fibres are the orbits.** Let
`π : M → B` be a surjective smooth submersion, constant on the orbits of `G`, whose fibres are
orbits and whose vertical tangent vectors are orbit directions. A smooth form `α` on `M` that is
invariant under every element of `G` and that vanishes whenever one of its arguments is an orbit
direction is the pullback along `π` of a unique smooth form on `B`. -/
theorem existsUnique_mpullback_eq (hπ : IsSubmersion I' J ∞ π) (hsurj : Function.Surjective π)
    (hπsmul : ∀ (g : G) x, π (g • x) = π x) (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y)
    (hker : ∀ x, (mfderiv I' J π x).ker ≤ (InfinitesimalAction.fundamental I G I' M).orbitTangent x)
    {α : SmoothForm I' M F k}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hvert : ∀ x (v : Fin k → TangentSpace I' x) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0) :
    ∃! β : SmoothForm J B F k, SmoothForm.mpullback π hπ.contMDiff β = α := by
  -- The form is basic: the elements of `G` are maps over `π`, transitive on its fibres.
  have hbasic : RoughForm.IsBasic (V := F) J π α.val :=
    RoughForm.isBasic_of_mpullback_eq (σ := fun g : G ↦ (g • ·))
      (hπ.contMDiff.mdifferentiable (by simp))
      (fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := ∞)
        g).mdifferentiable (by simp))
      (fun g ↦ funext (hπsmul g)) (fun x y hxy ↦ .inr (hfib x y hxy))
      (fun x v j hj ↦ hvert x v j (hker x hj))
      fun g ↦ by simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val (hinv g)
  exact ⟨SmoothForm.descendedForm hπ hsurj α hbasic,
    SmoothForm.mpullback_descendedForm, fun β hβ ↦ SmoothForm.eq_descendedForm_iff.2 hβ⟩

/-- **Descent of one-forms vanishing on the fundamental vector fields.** Along a surjective smooth
submersion whose fibres are the orbits of `G` and whose vertical tangent vectors are orbit
directions, a `G`-invariant one-form vanishing on every fundamental vector field is the pullback of
a unique one-form on the base. -/
theorem existsUnique_mpullback_eq_of_apply_fundamentalVectorField (hπ : IsSubmersion I' J ∞ π)
    (hsurj : Function.Surjective π) (hπsmul : ∀ (g : G) x, π (g • x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y)
    (hker : ∀ x, (mfderiv I' J π x).ker ≤ (InfinitesimalAction.fundamental I G I' M).orbitTangent x)
    {α : SmoothForm I' M ℝ 1}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ x (ξ : GroupLieAlgebra I G), α.val x ![fundamentalVectorField I' ξ x] = 0) :
    ∃! β : SmoothForm J B ℝ 1, SmoothForm.mpullback π hπ.contMDiff β = α := by
  refine hπ.existsUnique_mpullback_eq hsurj hπsmul hfib hker hinv fun x v j hj ↦ ?_
  -- The only argument `v 0` is a fundamental vector field.
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hj
  rw [InfinitesimalAction.fundamental_apply] at hξ
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hv : v = ![fundamentalVectorField I' ξ x] := by
    ext i
    simp [Subsingleton.elim i 0, ← hξ]
  rw [hv, hα]

/-- **Descent of the exterior derivative of an invariant one-form along a submersion whose fibres
are the orbits.** The exterior derivative of a `G`-invariant one-form `α` pairing every fundamental
vector field with a constant `c(ξ)` is the pullback along `π` of a unique two-form on the base. -/
theorem existsUnique_mpullback_eq_mextDerivₗ [T2Space M] (hπ : IsSubmersion I' J ∞ π)
    (hsurj : Function.Surjective π) (hπsmul : ∀ (g : G) x, π (g • x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y)
    (hker : ∀ x, (mfderiv I' J π x).ker ≤ (InfinitesimalAction.fundamental I G I' M).orbitTangent x)
    {α : SmoothForm I' M ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    ∃! β : SmoothForm J B ℝ 2, SmoothForm.mpullback π hπ.contMDiff β = mextDerivₗ I' 1 α := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine hπ.existsUnique_mpullback_eq hsurj hπsmul hfib hker (fun g ↦ ?_) fun x v j hj ↦ ?_
  · rw [← SmoothForm.mextDerivₗ_mpullback, hαinv]
  -- `dα(ξ_M, w) = 0` by Cartan's formula, since `α(ξ_M)` is constant.
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hj
  rw [InfinitesimalAction.fundamental_apply] at hξ
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ← SmoothBundleForm.eval₂_apply]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [← hξ, SmoothBundleForm.eval₂_apply]
    exact mextDerivₗ_apply_fundamentalVectorField_eq_zero hαinv hα ξ x (v 1)
  · rw [SmoothBundleForm.eval₂_swap, ← hξ, SmoothBundleForm.eval₂_apply,
      mextDerivₗ_apply_fundamentalVectorField_eq_zero hαinv hα ξ x (v 0), neg_zero]

/-- **Descent of the difference of two one-forms along a submersion whose fibres are the orbits.**
If two `G`-invariant one-forms `α` and `α'` pair every fundamental vector field with the same
constant `c(ξ)`, their difference is the pullback along `π` of a unique one-form on the base. -/
theorem existsUnique_mpullback_eq_sub (hπ : IsSubmersion I' J ∞ π)
    (hsurj : Function.Surjective π) (hπsmul : ∀ (g : G) x, π (g • x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y)
    (hker : ∀ x, (mfderiv I' J π x).ker ≤ (InfinitesimalAction.fundamental I G I' M).orbitTangent x)
    {α α' : SmoothForm I' M ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα'inv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α' = α')
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    ∃! γ : SmoothForm J B ℝ 1, SmoothForm.mpullback π hπ.contMDiff γ = α' - α :=
  -- The difference `α' - α` is invariant and annihilates the fundamental vector fields.
  hπ.existsUnique_mpullback_eq_of_apply_fundamentalVectorField hsurj hπsmul hfib hker
    (fun g ↦ by rw [map_sub, hα'inv, hαinv]) fun x ξ ↦ by simp [hα, hα']

/-- **Changing the one-form changes the descended two-form by an exact form.** Along a surjective
smooth submersion `π` whose fibres are the orbits of `G` and whose vertical tangent vectors are
orbit directions, let `α` and `α'` be `G`-invariant one-forms that both pair every fundamental
vector field with the same constant `c(ξ)`, and let `β`, `β'` be two-forms on the base with
`π^* β = dα` and `π^* β' = dα'`. Then `α' - α = π^* γ` for a one-form `γ` on the base, and
`β' = β + dγ`. -/
theorem exists_mpullback_eq_sub_and_eq_add_mextDerivₗ (hπ : IsSubmersion I' J ∞ π)
    (hsurj : Function.Surjective π) (hπsmul : ∀ (g : G) x, π (g • x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y)
    (hker : ∀ x, (mfderiv I' J π x).ker ≤ (InfinitesimalAction.fundamental I G I' M).orbitTangent x)
    {α α' : SmoothForm I' M ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα'inv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α' = α')
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I' ξ x] = c ξ)
    {β β' : SmoothForm J B ℝ 2} (hβ : SmoothForm.mpullback π hπ.contMDiff β = mextDerivₗ I' 1 α)
    (hβ' : SmoothForm.mpullback π hπ.contMDiff β' = mextDerivₗ I' 1 α') :
    ∃ γ : SmoothForm J B ℝ 1,
      SmoothForm.mpullback π hπ.contMDiff γ = α' - α ∧ β' = β + mextDerivₗ J 1 γ := by
  obtain ⟨γ, hγ, -⟩ :=
    hπ.existsUnique_mpullback_eq_sub hsurj hπsmul hfib hker hαinv hα'inv hα hα'
  refine ⟨γ, hγ, hπ.mpullback_injective hsurj ?_⟩
  -- Both sides pull back to `dα'`, since `d` commutes with pullback.
  rw [hβ', map_add, hβ, ← SmoothForm.mextDerivₗ_mpullback, hγ, map_sub, add_sub_cancel]

end Manifold.IsSubmersion

namespace ProperSMul

/-! ### Descent to the orbit space of a free proper action -/

variable [ProperSMul G M] [IsCancelSMul G M]

omit [TopologicalSpace G] [TopologicalSpace M] [ProperSMul G M] [IsCancelSMul G M] in
private theorem quotientMk_smul (g : G) (x : M) :
    (Quotient.mk (MulAction.orbitRel G M) (g • x) : MulAction.orbitRel.Quotient G M) =
      Quotient.mk _ x :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit _ g))

omit [TopologicalSpace G] [TopologicalSpace M] [ProperSMul G M] [IsCancelSMul G M] in
private theorem exists_smul_eq_of_quotientMk_eq (x y : M)
    (h : (Quotient.mk (MulAction.orbitRel G M) x : MulAction.orbitRel.Quotient G M) =
      Quotient.mk _ y) : ∃ g : G, g • x = y :=
  MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h.symm))

/-- **Descent of basic forms to the orbit space.** For a free proper smooth action of a Lie group
`G` on `M`, a smooth form `α` on `M` that is invariant under every element of `G` and that vanishes
whenever one of its arguments is an orbit direction is the pullback of a unique smooth form on the
orbit space `M ⧸ G`. -/
theorem existsUnique_mpullback_quotientMk_eq {α : SmoothForm I' M F k}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hvert : ∀ x (v : Fin k → TangentSpace I' x) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∃! β : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) F k,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) β = α :=
  let _ := orbitRelQuotientChartedSpace I G I' M
  (isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).existsUnique_mpullback_eq
    Quotient.mk_surjective quotientMk_smul exists_smul_eq_of_quotientMk_eq
    (fun x ↦ (ker_mfderiv_quotientMk x).le) hinv hvert

/-- **Descent of the exterior derivative of an invariant one-form.** For a free proper action, the
exterior derivative of a `G`-invariant one-form `α` pairing every fundamental vector field with a
constant `c(ξ)` is the pullback along the orbit projection of a unique two-form on `M ⧸ G`. -/
theorem existsUnique_mpullback_quotientMk_eq_mextDerivₗ {α : SmoothForm I' M ℝ 1}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∃! β : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ℝ 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) β = mextDerivₗ I' 1 α := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact (isSubmersion_quotientMk (I := I) (G := G) (I' := I')
    (M := M)).existsUnique_mpullback_eq_mextDerivₗ Quotient.mk_surjective quotientMk_smul
    exists_smul_eq_of_quotientMk_eq (fun x ↦ (ker_mfderiv_quotientMk x).le) hαinv hα

/-- **The descended exterior derivative is closed.** A two-form on `M ⧸ G` whose pullback along
the orbit projection is the exact form `dα` is closed. -/
theorem isClosed_of_mpullback_quotientMk_eq_mextDerivₗ {α : SmoothForm I' M ℝ 1} :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∀ {β : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) β = mextDerivₗ I' 1 α →
      β.IsClosed :=
  let _ := orbitRelQuotientChartedSpace I G I' M
  (isSubmersion_quotientMk (I := I) (G := G) (I' := I')
    (M := M)).isClosed_of_mpullback_eq_mextDerivₗ Quotient.mk_surjective

/-- **Descent of the difference of two one-forms.** For a free proper action, if two `G`-invariant
one-forms `α` and `α'` pair every fundamental vector field with the same constant `c(ξ)`, their
difference is the pullback along the orbit projection of a unique one-form on `M ⧸ G`. -/
theorem existsUnique_mpullback_quotientMk_eq_sub {α α' : SmoothForm I' M ℝ 1}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα'inv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α' = α')
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∃! γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ℝ 1,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) γ = α' - α :=
  let _ := orbitRelQuotientChartedSpace I G I' M
  (isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).existsUnique_mpullback_eq_sub
    Quotient.mk_surjective quotientMk_smul exists_smul_eq_of_quotientMk_eq
    (fun x ↦ (ker_mfderiv_quotientMk x).le) hαinv hα'inv hα hα'

/-- **Changing the one-form changes the descended two-form by an exact form.** For a free proper
action, let `α` and `α'` be `G`-invariant one-forms that both pair every fundamental vector field
with the same constant `c(ξ)`, and let `β`, `β'` be the two-forms on `M ⧸ G` with `ρ^* β = dα` and
`ρ^* β' = dα'` for the orbit projection `ρ : M → M ⧸ G`. Then `α' - α = ρ^* γ` for a one-form `γ`
on `M ⧸ G`, and `β' = β + dγ`. -/
theorem exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ {α α' : SmoothForm I' M ℝ 1}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα'inv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α' = α')
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∀ {β β' : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) β = mextDerivₗ I' 1 α →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) β' = mextDerivₗ I' 1 α' →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ℝ 1,
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) γ = α' - α ∧
          β' = β + mextDerivₗ _ 1 γ :=
  let _ := orbitRelQuotientChartedSpace I G I' M
  (isSubmersion_quotientMk (I := I) (G := G) (I' := I')
    (M := M)).exists_mpullback_eq_sub_and_eq_add_mextDerivₗ Quotient.mk_surjective quotientMk_smul
    exists_smul_eq_of_quotientMk_eq (fun x ↦ (ker_mfderiv_quotientMk x).le) hαinv hα'inv hα hα'

end ProperSMul

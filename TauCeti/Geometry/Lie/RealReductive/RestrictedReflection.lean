/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.Adjoint.Normalizer
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.LinearAlgebra.BilinearForm.Coroot
import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Reflection

/-!
# Representatives in `K⁰` of the reflections in the restricted roots

Let `(θ, B)` be a reductive Cartan datum of a real Lie group `G`
(`TauCeti.Lie.ReductiveCartanDatum`), `K⁰` the identity component of the fixed subgroup `K` of `θ`,
and `𝔞` a maximal abelian subspace of the `-1`-eigenspace `𝔭` of `dθ`. Let `β` be a restricted root
of `𝔞` with root vector `X`: a nonzero `X ∈ 𝔤` with `⁅H, X⁆ = β(H) X` for `H ∈ 𝔞`. This file shows
that `k = exp (c (X + dθ X))`, for a suitable real `c`, lies in `K⁰`, normalizes `𝔞`, and acts on
`𝔞` through `Ad` as the reflection `s_β H = H - β(H) β^∨` in the hyperplane `β = 0`, orthogonal for
`B`. The group `G` is not assumed connected, and `𝔤` may have a centre.

Put `Z = X + dθ X ∈ 𝔨`, `V = X - dθ X ∈ 𝔭` and `T = -⁅X, dθ X⁆`. Then `T` is an element of `𝔞` with
`B (T, H) = β(H) B_θ (X, X)`, so it is a positive multiple of the coroot `β^∨`, and

`⁅Z, H⁆ = -β(H) V` for `H ∈ 𝔞`,  `⁅Z, V⁆ = 2 T`.

So `ad Z` kills the kernel of `β` and rotates the plane of `T` and `V` with angular velocity
`ω = √(2 β(T))`, and `Ad k = exp (c ad Z)` is `-1` on that plane for `c = π / ω`. The proof applies
`TauCeti.Lie.Ad_lieExp_pi_smul_apply_of_lie_eq_smul` to the root pair `ω⁻¹ Z`, `ω⁻¹ V`.

The matrix form of this result is in
`TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RestrictedReflection`.

## Main results

* `TauCeti.Lie.ReductiveCartanDatum.exists_Ad_lieExp_smul_eq_reflection`: the element
  `exp (c (X + dθ X))` of `N_{K⁰}(𝔞)` acting on `𝔞` as `s_β`.
* `TauCeti.Lie.ReductiveCartanDatum.exists_Ad_eq_reflection`: every reflection in a restricted root
  is the action of an element of `N_{K⁰}(𝔞)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 5.
-/

public section

noncomputable section

open Module

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie.ReductiveCartanDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (D : ReductiveCartanDatum I G) {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
  {β : Dual ℝ 𝔞} {X : LeftInvariantDerivation I G}

/-! ### Brackets of a root vector -/

/-- For a root vector `X` of `β`, `B (⁅dθ X, X⁆, H) = β(H) B_θ (X, X)`. -/
private theorem form_lie_differential_apply (hX : X ∈ 𝔞.restrictedRootSpace β) (H : 𝔞) :
    D.form ⁅D.differential X, X⁆ H = β H * D.innerForm X X :=
  D.innerForm_eq_twistedForm ▸ LieEquiv.bilinForm_lie_apply_self_of_mem_restrictedRootSpace
    D.isSymm_form D.lieInvariant_form hX H

/-- For a root vector `X ≠ 0` of `β ≠ 0`, the value `β(⁅dθ X, X⁆)` is positive. -/
private theorem apply_lie_differential_pos (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞)
    (hβ : β ≠ 0) (hX : X ∈ 𝔞.restrictedRootSpace β) (hX0 : X ≠ 0) :
    0 < β ⟨_, h𝔞.lie_apply_self_mem D.involutive_differential hX⟩ := by
  set T : 𝔞 := ⟨_, h𝔞.lie_apply_self_mem D.involutive_differential hX⟩
  have hn : 0 < D.innerForm X X := D.posDef_innerForm X hX0
  obtain ⟨H, hH⟩ := DFunLike.ne_iff.1 hβ
  have hT0 : (T : LeftInvariantDerivation I G) ≠ 0 := fun h ↦ by
    have h' := D.form_lie_differential_apply hX H
    rw [show ⁅D.differential X, X⁆ = 0 from h, map_zero, LinearMap.zero_apply] at h'
    exact mul_ne_zero hH hn.ne' h'.symm
  have h := D.form_apply_self_pos_of_mem_cartanP (h𝔞.le_cartanP T.property) hT0
  rw [show D.form T T = _ from D.form_lie_differential_apply hX T] at h
  exact pos_of_mul_pos_left h hn.le

/-! ### The reflection -/

-- A subspace `𝔞` of the Lie algebra is finite-dimensional, as the coroots of forms on `𝔞` need.
local instance instFiniteDimensionalLeftInvariantDerivationRestrictedReflection :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

variable [IsTopologicalGroup G]

/-- **Representatives of the reflections in the restricted roots.** Let `𝔞` be a maximal abelian
subspace of `𝔭`, `β ≠ 0` a linear form on `𝔞` and `X ≠ 0` with `⁅H, X⁆ = β(H) X` for `H ∈ 𝔞`. For
some real `c`, the element `k = exp (c (X + dθ X))` lies in the identity component of the fixed
subgroup of the Cartan involution, normalizes `𝔞`, and acts on `𝔞` by `Ad` as the reflection
`H ↦ H - β(H) β^∨`, where `β^∨` is the coroot of `β` for `B`. -/
theorem exists_Ad_lieExp_smul_eq_reflection [T2Space G]
    (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) (hβ : β ≠ 0)
    (hX : X ∈ 𝔞.restrictedRootSpace β) (hX0 : X ≠ 0) :
    ∃ c : ℝ, lieExp (c • (X + D.differential X)) ∈
        D.fixedSubgroup.ambientConnectedComponentOfOne ⊓ adjointNormalizer 𝔞 ∧
      ∀ H : 𝔞, Ad (I := I) (lieExp (c • (X + D.differential X))) H =
        (reflection (LinearMap.BilinForm.apply_coroot
          (hB := (D.posDef_form_restrict h𝔞.le_cartanP).anisotropic) hβ) H : 𝔞) := by
  set T : 𝔞 := ⟨_, h𝔞.lie_apply_self_mem D.involutive_differential hX⟩ with hT
  have hb : 0 < β T := D.apply_lie_differential_pos h𝔞 hβ hX hX0
  have hh := LinearMap.BilinForm.apply_coroot
    (hB := (D.posDef_form_restrict h𝔞.le_cartanP).anisotropic) hβ
  -- The coroot of `β` is a multiple of `T`.
  have hcoroot : D.form.coroot (D.posDef_form_restrict h𝔞.le_cartanP).anisotropic β =
      (2 / β T) • T := by
    refine LinearMap.BilinForm.coroot_eq_of_apply_eq_two
      (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hb.ne']) fun H hH ↦ ?_
    rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, D.form_lie_differential_apply hX H, hH,
      zero_mul, smul_zero]
  set Z := X + D.differential X with hZdef
  have hZ : Z ∈ D.differential.toLieHom.fixedSubalgebra :=
    LieEquiv.add_apply_mem_fixedSubalgebra D.involutive_differential X
  -- After scaling by `r`, `Z` and `X - dθ X` are a normalized root pair of `𝔞`.
  have hZH (H : 𝔞) : ⁅(H : LeftInvariantDerivation I G), Z⁆ = β H • (X - D.differential X) := by
    have h1 := Submodule.mem_restrictedRootSpace.1 hX H
    have h2 := Submodule.mem_restrictedRootSpace.1
      (LieEquiv.apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hX) H
    rw [hZdef, lie_add, h1, h2, LinearMap.neg_apply]
    module
  have hZV : ⁅Z, X - D.differential X⁆ = (2 : ℝ) • (T : LeftInvariantDerivation I G) := by
    rw [hZdef, hT, add_lie, lie_sub, lie_sub, lie_self, lie_self, ← lie_skew X]
    module
  set r := (√(2 * β T))⁻¹
  have hr : r * r * 2 * β T = 1 := by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hx (H : 𝔞) : ⁅(H : LeftInvariantDerivation I G), r • Z⁆ =
      β H • r • (X - D.differential X) := by
    rw [lie_smul, hZH, smul_comm]
  have hxy : ⁅r • Z, r • (X - D.differential X)⁆ =
      (((r * r * 2) • T : 𝔞) : LeftInvariantDerivation I G) := by
    rw [smul_lie, lie_smul, hZV, smul_smul, smul_smul, Submodule.coe_smul]
  have hmem : ⁅r • Z, r • (X - D.differential X)⁆ ∈ 𝔞 := hxy ▸ Subtype.property _
  have hone : β ⟨_, hmem⟩ = 1 := by
    rw [show (⟨_, hmem⟩ : 𝔞) = (r * r * 2) • T from Subtype.ext hxy, map_smul, smul_eq_mul, hr]
  have hact (H : 𝔞) : Ad (I := I) (lieExp ((Real.pi * r) • Z)) H = (reflection hh H : 𝔞) := by
    have h := Ad_lieExp_pi_smul_apply_of_lie_eq_smul hx hmem hone H
    rw [smul_smul, hxy] at h
    rw [h, reflection_apply, hcoroot, eq_div_of_mul_eq hb.ne' hr, Submodule.coe_sub]
    simp only [Submodule.coe_smul]
    module
  exact ⟨Real.pi * r, ⟨D.lieExp_mem_ambientConnectedComponentOfOne (SMulMemClass.smul_mem _ hZ),
    mem_adjointNormalizer_iff_forall_mem.2 fun H hH ↦ hact ⟨H, hH⟩ ▸ Subtype.property _⟩, hact⟩

/-- **Every reflection in a restricted root has a representative in `N_{K⁰}(𝔞)`**: for a maximal
abelian subspace `𝔞` of `𝔭` and a restricted root `β`, some `k` in the identity component of the
fixed subgroup of the Cartan involution normalizes `𝔞` and acts on it by `Ad` as the reflection
`H ↦ H - β(H) β^∨`, where `β^∨` is the coroot of `β` for `B`. -/
theorem exists_Ad_eq_reflection (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞)
    (hβ : β ∈ 𝔞.restrictedRoots) :
    ∃ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne ⊓ adjointNormalizer 𝔞,
      ∀ H : 𝔞, Ad (I := I) k H = (reflection (LinearMap.BilinForm.apply_coroot
        (hB := (D.posDef_form_restrict h𝔞.le_cartanP).anisotropic)
        (Submodule.mem_restrictedRoots.1 hβ).1) H : 𝔞) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).1 (Submodule.mem_restrictedRoots.1 hβ).2
  obtain ⟨c, hc, hact⟩ := D.exists_Ad_lieExp_smul_eq_reflection h𝔞
    (Submodule.mem_restrictedRoots.1 hβ).1 hX hX0
  exact ⟨_, hc, hact⟩

end TauCeti.Lie.ReductiveCartanDatum

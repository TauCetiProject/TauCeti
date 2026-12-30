/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Functions homogeneous at infinity for a Liouville field

Let `Z` be a vector field on a manifold `M` and `α` a real number. A function `F : M → ℝ` is
**homogeneous of degree `α` at infinity** for `Z` (`TauCeti.IsHomogeneousAtInfinity`) when
`Z F = α F` outside a compact set. For the Liouville field `Z` of a Liouville manifold and
`α > 0` the smooth such functions are the functions that Ganatra, Pardon and Shende call `α`-linear
at infinity, the case `α = 1` being "linear": on the cylindrical end, in coordinates `(r, y)` with
`Z = r ∂_r`, the equation `Z F = α F` says `F = r^α h(y)` for a function `h` on the ideal contact
boundary, so the slope `h` may vary along the boundary. The predicate itself asks for no
regularity: `Z F` is `mvfderiv I F x (Z x)`, which is `0` where `F` is not differentiable, so a
function that is not differentiable outside a compact set may satisfy it without being of this
form. Results that need regularity, such as closure under addition, the bracket identity and the
behaviour along the flow, assume it separately. Such functions serve as defining functions of the
boundaries of Liouville sectors and as Hamiltonians of the wrapping in partially wrapped Floer
theory. Tau Ceti's `TauCeti.IsLinearAtInfinity` asks instead for `F = a r + b` with a constant
slope `a`.

The main statement is the commutation of a Liouville field with the Hamiltonian vector fields
of such functions. Let `σ` be a two-form with `L_Z σ = σ`, and `X` a Hamiltonian vector field of
`F` in the convention `ι_X σ = dF`. Where `Z F = α F` near a point,

`ι_{[Z, X]} σ = (α - 1) dF`,

so `[Z, X]` is a Hamiltonian vector field of `(α - 1) F` there
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.eval₂_mlieBracket_eq_sub_one_mul`). When every
flat map of `σ` is invertible, as for a nondegenerate form on a finite-dimensional manifold,
`[Z, X_F] = (α - 1) X_F`
(`TauCeti.SmoothTwoForm.mlieBracket_hamiltonianVectorField_eq_sub_one_smul_of_isInvertible`), and
for `F` homogeneous of degree `α` at infinity this holds outside a compact set, by
`TauCeti.IsHomogeneousAtInfinity.eventually_mlieBracket_hamiltonianVectorField_eq_of_isInvertible`.
The proof evaluates `L_Z σ = σ` on `X` and a vector field `W` by the bracket formula
`L_Z σ (X, W) = Z (σ(X, W)) - σ([Z, X], W) - σ(X, [Z, W])`, in which `σ(X, W) = W F` and
`Z (W F) - [Z, W] F = W (Z F) = α W F`. The identity does not depend on the sign convention for
Hamiltonian vector fields: with `ι_X σ = -dF` the same computation applies to `-F`.

Along the flow `φ_t` of `Z` the equation `Z F = α F` integrates to `F ∘ φ_t = e^(α t) F`, as long
as the trajectory stays where the equation holds
(`TauCeti.IsHomogeneousAtInfinity.exists_isCompact_apply_flowOf_eq`).

## Main definitions

* `TauCeti.IsHomogeneousAtInfinity Z α F`: `Z F = α F` outside a compact set.

## Main results

* `TauCeti.isHomogeneousAtInfinity_iff_exists_isCompact`: the definition in terms of a compact
  set.
* `TauCeti.IsHomogeneousAtInfinity.of_forall`: a function with `Z F = α F` everywhere is
  homogeneous at infinity.
* `TauCeti.IsHomogeneousAtInfinity.congr`: on a Hausdorff manifold, homogeneity at infinity depends
  only on the values of the function outside a compact set.
* `TauCeti.isHomogeneousAtInfinity_const`: a constant is homogeneous of degree `0` at infinity.
* `TauCeti.isHomogeneousAtInfinity_const_iff`: on a noncompact manifold a nonzero constant is
  homogeneous at infinity only of degree `0`.
* `TauCeti.isHomogeneousAtInfinity_zero`, `TauCeti.IsHomogeneousAtInfinity.const_smul`,
  `TauCeti.IsHomogeneousAtInfinity.neg`, `TauCeti.IsHomogeneousAtInfinity.add`,
  `TauCeti.IsHomogeneousAtInfinity.sub`: for a fixed degree, the functions homogeneous at
  infinity that are differentiable outside a compact set form a vector space; `add` and `sub`
  assume this differentiability.
* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.eval₂_mlieBracket_eq_sub_one_mul`:
  `ι_{[Z, X]} σ = (α - 1) dF` where `Z F = α F` and `L_Z σ = σ`.
* `TauCeti.SmoothTwoForm.mlieBracket_hamiltonianVectorField_eq_sub_one_smul_of_isInvertible`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.mlieBracket_hamiltonianVectorField_eq_sub_one_smul`:
  `[Z, X_F] = (α - 1) X_F` for a form whose flat maps are invertible, and for a nondegenerate form
  on a finite-dimensional manifold.
* `TauCeti.IsHomogeneousAtInfinity.eventually_mlieBracket_hamiltonianVectorField_eq_of_isInvertible`
  and `TauCeti.IsHomogeneousAtInfinity.eventually_mlieBracket_hamiltonianVectorField_eq`: the same
  identity outside a compact set, for a Liouville field and `F` homogeneous at infinity.
* `TauCeti.isHomogeneousAtInfinity_iff_exists_isCompact_apply_flowOf_eq`:
  for a field that is C¹ and admits local flows off a compact set, exponential scaling along the
  maximal flow characterizes homogeneity at infinity for functions differentiable off a compact set.
* `TauCeti.IsHomogeneousAtInfinity.exists_isCompact_apply_flowOf_eq`: `F (φ_t x) = e^(α t) F x`
  along trajectories outside a compact set.
* `TauCeti.isHomogeneousAtInfinity_iff_eventually_apply_flowOf_eq`: on a Hausdorff
  manifold, if `F` is differentiable and the flow lines are local integral curves near infinity,
  homogeneity at infinity is equivalent to local scaling `F (φ_t x) = e^(α t) F x` near infinity.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 2.4 and Section 2.3.
-/

public section

noncomputable section

open Set Filter VectorField
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {F G : M → ℝ} {α : ℝ}

/-! ### Functions homogeneous at infinity -/

/-- A function `F` is **homogeneous of degree `α` at infinity** for the vector field `Z` when
`Z F = α F` outside a compact set. For the Liouville field of a Liouville manifold and `α > 0`,
the smooth such functions are the functions `α`-linear at infinity of Ganatra, Pardon and Shende:
on the cylindrical end, with `Z = r ∂_r`, they are the functions `r^α h(y)`. No regularity of `F`
is required: `mvfderiv I F x` is `0` where `F` is not differentiable, so for instance every
function that is nowhere differentiable outside a compact set is homogeneous of degree `0`. -/
def IsHomogeneousAtInfinity (Z : (x : M) → TangentSpace I x) (α : ℝ) (F : M → ℝ) : Prop :=
  ∀ᶠ x in cocompact M, mvfderiv I F x (Z x) = α * F x

/-- The defining property of a function homogeneous at infinity. -/
theorem isHomogeneousAtInfinity_def :
    IsHomogeneousAtInfinity Z α F ↔ ∀ᶠ x in cocompact M, mvfderiv I F x (Z x) = α * F x :=
  Iff.rfl

/-- A function is homogeneous of degree `α` at infinity exactly when `Z F = α F` outside some
compact set. -/
theorem isHomogeneousAtInfinity_iff_exists_isCompact :
    IsHomogeneousAtInfinity Z α F ↔
      ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, mvfderiv I F x (Z x) = α * F x :=
  hasBasis_cocompact.eventually_iff

/-- A function with `Z F = α F` everywhere is homogeneous of degree `α` at infinity. -/
theorem IsHomogeneousAtInfinity.of_forall (h : ∀ x, mvfderiv I F x (Z x) = α * F x) :
    IsHomogeneousAtInfinity Z α F :=
  Eventually.of_forall h

/-- **Homogeneity at infinity depends only on the values outside a compact set**: on a manifold
which is Hausdorff, or only `R₁`, a function which agrees outside a compact set with a function
homogeneous of degree `α` at infinity is homogeneous of degree `α` at infinity. -/
theorem IsHomogeneousAtInfinity.congr [R1Space M] (hF : IsHomogeneousAtInfinity Z α F)
    (hFG : F =ᶠ[cocompact M] G) : IsHomogeneousAtInfinity Z α G := by
  obtain ⟨K, hK, hKFG⟩ := hasBasis_cocompact.eventually_iff.1 hFG
  filter_upwards [hF, hK.closure.compl_mem_cocompact] with x hx hxK
  -- The complement of the closure of `K` is open, so the two functions have the same differential.
  have hxFG : F =ᶠ[𝓝 x] G := mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hxK)
    fun y hy ↦ hKFG fun hyK ↦ hy (subset_closure hyK)
  rwa [← hxFG.mvfderiv_eq, ← hxFG.eq_of_nhds]

/-- A compactly supported function is homogeneous at infinity of every degree. -/
theorem _root_.HasCompactSupport.isHomogeneousAtInfinity (hF : HasCompactSupport F)
    (Z : (x : M) → TangentSpace I x) (α : ℝ) : IsHomogeneousAtInfinity Z α F := by
  refine isHomogeneousAtInfinity_iff_exists_isCompact.mpr ⟨_, hF.isCompact, ?_⟩
  intro x hx
  have h := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [h.mvfderiv_eq, h.eq_of_nhds]
  simp

/-- On a noncompact manifold a nonzero constant is homogeneous at infinity only of degree `0`:
`Z c = 0`, which is `α c` only for `α = 0`. -/
theorem isHomogeneousAtInfinity_const_iff [NoncompactSpace M] {c : ℝ} (hc : c ≠ 0) :
    IsHomogeneousAtInfinity Z α (fun _ ↦ c) ↔ α = 0 := by
  simp [isHomogeneousAtInfinity_def, mvfderiv_const, hc]

/-! ### Operations on functions homogeneous at infinity -/

/-- The zero function is homogeneous at infinity of every degree. -/
@[simp]
theorem isHomogeneousAtInfinity_zero : IsHomogeneousAtInfinity Z α (0 : M → ℝ) :=
  .of_forall fun _ ↦ by simp

/-- A constant function is homogeneous of degree `0` at infinity. -/
@[simp]
theorem isHomogeneousAtInfinity_const (c : ℝ) : IsHomogeneousAtInfinity Z 0 (fun _ : M ↦ c) :=
  .of_forall fun _ ↦ by simp [mvfderiv_const]

/-- A constant multiple of a function homogeneous of degree `α` at infinity is homogeneous of
degree `α` at infinity. -/
theorem IsHomogeneousAtInfinity.const_smul (hF : IsHomogeneousAtInfinity Z α F) (c : ℝ) :
    IsHomogeneousAtInfinity Z α (c • F) :=
  hF.mono fun x hx ↦ by
    simp only [mvfderiv_const_smul_field, smul_apply, Pi.smul_apply, hx, smul_eq_mul,
      mul_left_comm]

/-- The negative of a function homogeneous of degree `α` at infinity is homogeneous of degree `α`
at infinity. -/
theorem IsHomogeneousAtInfinity.neg (hF : IsHomogeneousAtInfinity Z α F) :
    IsHomogeneousAtInfinity Z α (-F) :=
  hF.mono fun x hx ↦ by
    simp only [mvfderiv_neg, neg_apply, Pi.neg_apply, hx, mul_neg]

/-- The sum of two functions homogeneous of degree `α` at infinity, both differentiable outside a
compact set, is homogeneous of degree `α` at infinity. -/
theorem IsHomogeneousAtInfinity.add (hF : IsHomogeneousAtInfinity Z α F)
    (hG : IsHomogeneousAtInfinity Z α G)
    (hF' : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x)
    (hG' : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) G x) :
    IsHomogeneousAtInfinity Z α (F + G) := by
  filter_upwards [hF, hG, hF', hG'] with x hFx hGx hFx' hGx'
  simp only [mvfderiv_add hFx' hGx', add_apply, Pi.add_apply, hFx, hGx, mul_add]

/-- The difference of two functions homogeneous of degree `α` at infinity, both differentiable
outside a compact set, is homogeneous of degree `α` at infinity. -/
theorem IsHomogeneousAtInfinity.sub (hF : IsHomogeneousAtInfinity Z α F)
    (hG : IsHomogeneousAtInfinity Z α G)
    (hF' : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x)
    (hG' : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) G x) :
    IsHomogeneousAtInfinity Z α (F - G) := by
  filter_upwards [hF, hG, hF', hG'] with x hFx hGx hFx' hGx'
  simp only [mvfderiv_sub hFx' hGx', sub_apply, Pi.sub_apply, hFx, hGx, mul_sub]

/-! ### The bracket of a Liouville field with a Hamiltonian vector field -/

namespace SmoothTwoForm

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {X : (x : M) → TangentSpace I x} {x : M}

/-- **The bracket of a Liouville field with a Hamiltonian vector field.** Let `Z` satisfy
`L_Z σ = σ` at `x`, and let `X` be a Hamiltonian vector field of `F`, with `ι_X σ = dF`. If
`Z F = α F` near `x`, then `ι_{[Z, X]} σ = (α - 1) dF` at `x`: the bracket `[Z, X]` is a
Hamiltonian vector field of `(α - 1) F` there. No nondegeneracy is needed. -/
theorem IsHamiltonianVectorField.eval₂_mlieBracket_eq_sub_one_mul [CompleteSpace E]
    (hX : σ.IsHamiltonianVectorField F X) (hZσ : mlieDerivForm Z σ.val x = σ.val x)
    (hZF : ∀ᶠ y in 𝓝 x, mvfderiv I F y (Z y) = α * F y) (hF : ContMDiffAt I 𝓘(ℝ) 2 F x)
    (hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x)
    (hX' : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (mlieBracket I Z X x) v = (α - 1) * mvfderiv I F x v := by
  -- Extend `v` to a vector field `W` and evaluate `L_Z σ = σ` on `(X, W)`.
  set W : (y : M) → TangentSpace I y := FiberBundle.extend E v
  have hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x :=
    FiberBundle.mdifferentiableAt_extend I E v
  have hWx : W x = v := FiberBundle.extend_apply_self E v
  have h2 : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have h := mlieDerivForm_apply_two (V := Z) (σ.mdifferentiableAt x) hX' hW
  -- `σ(X, W) = W F`, and `σ(X, [Z, W]) = [Z, W] F = Z (W F) - W (Z F)`.
  have hXW : (fun y ↦ σ.val y ![X y, W y]) = fun y ↦ mvfderiv I F y (W y) := by
    funext y
    rw [← SmoothBundleForm.eval₂_apply, isHamiltonianVectorField_iff.1 hX y]
  have hXZW : σ.val x ![X x, mlieBracket I Z W x] = mvfderiv I F x (mlieBracket I Z W x) := by
    rw [← SmoothBundleForm.eval₂_apply, isHamiltonianVectorField_iff.1 hX x]
  -- `W (Z F) = W (α F) = α W F`, since `Z F = α F` near `x`.
  have hZFW : mvfderiv I (fun y ↦ mvfderiv I F y (Z y)) x (W x) = α * mvfderiv I F x (W x) := by
    have hev : (fun y ↦ mvfderiv I F y (Z y)) =ᶠ[𝓝 x] α • F :=
      hZF.mono fun y hy ↦ by simpa using hy
    rw [hev.mvfderiv_eq, _root_.mvfderiv_const_smul]
    simp
  rw [hZσ, hXW, hXZW, mvfderiv_mlieBracket hF h2 hZ hW, hZFW] at h
  have hσXW : σ.val x ![X x, W x] = mvfderiv I F x v := by
    rw [← SmoothBundleForm.eval₂_apply, isHamiltonianVectorField_iff.1 hX x, hWx]
  have hσZXW : σ.val x ![mlieBracket I Z X x, W x] =
      SmoothBundleForm.eval₂ σ x (mlieBracket I Z X x) v := by
    rw [SmoothBundleForm.eval₂_apply, hWx]
  rw [hσXW, hσZXW, hWx] at h
  linear_combination h

/-- **The bracket of a Liouville field with a Hamiltonian vector field**, for a two-form whose flat
maps are all invertible, for instance a strongly nondegenerate form on a Banach manifold. If
`L_Z σ = σ` at `x` and `Z F = α F` near `x`, then `[Z, X_F] = (α - 1) X_F` at `x`. -/
theorem mlieBracket_hamiltonianVectorField_eq_sub_one_smul_of_isInvertible [CompleteSpace E]
    (hflat : ∀ y, (σ.flat y).IsInvertible) (hZσ : mlieDerivForm Z σ.val x = σ.val x)
    (hZF : ∀ᶠ y in 𝓝 x, mvfderiv I F y (Z y) = α * F y) (hF : ContMDiffAt I 𝓘(ℝ) 2 F x)
    (hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x)
    (hX : MDifferentiableAt I I.tangent
      (fun y ↦ (σ.hamiltonianVectorField F y : TangentBundle I M)) x) :
    mlieBracket I Z (σ.hamiltonianVectorField F) x =
      (α - 1) • σ.hamiltonianVectorField F x := by
  have hXF := isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hflat F
  refine sub_eq_zero.1 ((map_eq_zero_iff _ (hflat x).injective).1
    (ContinuousLinearMap.ext fun v ↦ ?_))
  rw [zero_apply, flat_apply, SmoothBundleForm.eval₂_sub_left,
    SmoothBundleForm.eval₂_smul_left, hXF.eval₂_mlieBracket_eq_sub_one_mul hZσ hZF hF hZ hX v,
    eval₂_hamiltonianVectorField_of_isInvertible (hflat x), smul_eq_mul, sub_self]

/-- **The bracket of a Liouville field with a Hamiltonian vector field**, for a nondegenerate
form. If `L_Z σ = σ` at `x` and `Z F = α F` near `x`, then `[Z, X_F] = (α - 1) X_F` at `x`. -/
theorem IsNondegenerate.mlieBracket_hamiltonianVectorField_eq_sub_one_smul [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (hZσ : mlieDerivForm Z σ.val x = σ.val x)
    (hZF : ∀ᶠ y in 𝓝 x, mvfderiv I F y (Z y) = α * F y) (hF : ContMDiffAt I 𝓘(ℝ) 2 F x)
    (hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x)
    (hX : MDifferentiableAt I I.tangent
      (fun y ↦ (σ.hamiltonianVectorField F y : TangentBundle I M)) x) :
    mlieBracket I Z (σ.hamiltonianVectorField F) x =
      (α - 1) • σ.hamiltonianVectorField F x :=
  mlieBracket_hamiltonianVectorField_eq_sub_one_smul_of_isInvertible hσ.isInvertible_flat hZσ hZF
    hF hZ hX

end SmoothTwoForm

/-- **Liouville fields and Hamiltonians homogeneous at infinity.** Let `Z` be a Liouville vector
field of a two-form `σ` on a Hausdorff manifold, `L_Z σ = σ`, where every flat map of `σ` is
invertible, and `F` a function homogeneous of degree `α` at infinity for `Z`, with `Z`
differentiable and `F` of class `C²` outside a compact set. Then `[Z, X_F] = (α - 1) X_F` outside
a compact set. -/
theorem IsHomogeneousAtInfinity.eventually_mlieBracket_hamiltonianVectorField_eq_of_isInvertible
    [IsManifold I ∞ M] [CompleteSpace E] [T2Space M] {σ : SmoothTwoForm I M}
    (hflat : ∀ y, (σ.flat y).IsInvertible) (hZσ : IsLiouvilleVectorField σ.val Z)
    (hZ : ∀ᶠ x in cocompact M, MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x)
    (hF : ∀ᶠ x in cocompact M, ContMDiffAt I 𝓘(ℝ) 2 F x) (hFZ : IsHomogeneousAtInfinity Z α F) :
    ∀ᶠ x in cocompact M, mlieBracket I Z (σ.hamiltonianVectorField F) x =
      (α - 1) • σ.hamiltonianVectorField F x := by
  obtain ⟨K, hK, hKF⟩ := isHomogeneousAtInfinity_iff_exists_isCompact.1 hFZ
  filter_upwards [hK.compl_mem_cocompact, hZ, hF] with x hx hZx hFx
  exact SmoothTwoForm.mlieBracket_hamiltonianVectorField_eq_sub_one_smul_of_isInvertible hflat
    (congrFun (isLiouvilleVectorField_iff.1 hZσ) x)
    (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hKF) hFx hZx
    (SmoothTwoForm.mdifferentiableAt_hamiltonianVectorField_of_isInvertible (hflat x) hFx)

/-- **Liouville fields and Hamiltonians homogeneous at infinity**, for a nondegenerate form on a
finite-dimensional Hausdorff manifold. If `L_Z σ = σ` and `F` is homogeneous of degree `α` at
infinity for `Z`, with `Z` differentiable and `F` of class `C²` outside a compact set, then
`[Z, X_F] = (α - 1) X_F` outside a compact set. -/
theorem IsHomogeneousAtInfinity.eventually_mlieBracket_hamiltonianVectorField_eq [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (hZσ : IsLiouvilleVectorField σ.val Z)
    (hZ : ∀ᶠ x in cocompact M, MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x)
    (hF : ∀ᶠ x in cocompact M, ContMDiffAt I 𝓘(ℝ) 2 F x) (hFZ : IsHomogeneousAtInfinity Z α F) :
    ∀ᶠ x in cocompact M, mlieBracket I Z (σ.hamiltonianVectorField F) x =
      (α - 1) • σ.hamiltonianVectorField F x :=
  hFZ.eventually_mlieBracket_hamiltonianVectorField_eq_of_isInvertible hσ.isInvertible_flat hZσ hZ
    hF

/-! ### Homogeneity along the flow -/

/-- On a Hausdorff C¹ manifold, suppose that outside a compact set the field `Z` is C¹,
its flow exists locally and `F` is differentiable.
Then `F` is homogeneous of degree `α` at infinity iff there is a compact set `K` such that
`F (φ_t x) = e^(α t) F x` whenever `t` lies in the maximal interval of existence at `x`
and the trajectory from `x` to `φ_t x` avoids `K`. The field need not be complete. -/
theorem isHomogeneousAtInfinity_iff_exists_isCompact_apply_flowOf_eq
    [T2Space M] [IsManifold I 1 M]
    (hZ : ∀ᶠ x in cocompact M, ContMDiffAt I I.tangent 1 (fun y ↦ (Z y : TangentBundle I M)) x)
    (hdom : ∀ᶠ x in cocompact M, ((0 : ℝ), x) ∈ flowDomain Z)
    (hF : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    IsHomogeneousAtInfinity Z α F ↔
      ∃ K : Set M, IsCompact K ∧ ∀ (x : M) (t : ℝ), (t, x) ∈ flowDomain Z →
        (∀ s ∈ uIcc 0 t, flowOf Z s x ∉ K) → F (flowOf Z t x) = Real.exp (α * t) * F x := by
  constructor
  · intro hFZ
    obtain ⟨K, hK, hKF⟩ := hasBasis_cocompact.eventually_iff.1 (hZ.and (hFZ.and hF))
    have hreg : ContMDiffOn I I.tangent 1 (fun y ↦ (Z y : TangentBundle I M)) Kᶜ :=
      fun _ hy ↦ (hKF hy).1.contMDiffWithinAt
    refine ⟨K, hK, fun x t ht hxt ↦ ?_⟩
    obtain ⟨a, b, h0, ht', -, hγ, hstay⟩ :=
      hreg.exists_Ioo_isMIntegralCurveOn_flowOf hK.isClosed.isOpen_compl ht hxt
    have h := hγ.apply_eq_exp_smul_of_mvfderiv_apply_eq_smul isPreconnected_Ioo
      (fun _ hs ↦ (hKF (hstay hs)).2.2) (fun _ hs ↦ (hKF (hstay hs)).2.1) h0 ht'
    rwa [sub_zero, flowOf_zero, smul_eq_mul] at h
  · rintro ⟨K, hK, hscale⟩
    obtain ⟨L, hL, hZL⟩ := hasBasis_cocompact.eventually_iff.1 (hZ.and hK.compl_mem_cocompact)
    have hreg : ContMDiffOn I I.tangent 1 (fun y ↦ (Z y : TangentBundle I M)) Lᶜ :=
      fun _ hy ↦ (hZL hy).1.contMDiffWithinAt
    filter_upwards [hL.compl_mem_cocompact, hF, hdom] with x hx hFx h0
    obtain ⟨a, b, ha, -, hdom', hcurve, hstay⟩ :=
      hreg.exists_Ioo_isMIntegralCurveOn_flowOf hL.isClosed.isOpen_compl h0
        (by simpa [MapsTo] using hx)
    have hγ := hcurve.isMIntegralCurveAt (isOpen_Ioo.mem_nhds ha)
    have heq : ∀ᶠ t in 𝓝 (0 : ℝ), F (flowOf Z t x) = Real.exp (α * t) * F x := by
      filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
      exact hscale x t (hdom' t ht) fun _ hs ↦
        (hZL (hstay (ordConnected_Ioo.uIcc_subset ha ht hs))).2
    exact hγ.mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq hFx heq

/-- **Homogeneity along the flow.** If `F` is homogeneous of degree `α` at infinity for a complete
vector field `Z` on a Hausdorff manifold, with `Z` of class C¹ and `F` differentiable outside a
compact set, then outside a compact set `K` it scales along the flow `φ_t` of `Z`:
`F (φ_t x) = e^(α t) F x` whenever the trajectory from `x` to `φ_t x` avoids `K`. -/
theorem IsHomogeneousAtInfinity.exists_isCompact_apply_flowOf_eq [T2Space M]
    [IsManifold I 1 M] (hFZ : IsHomogeneousAtInfinity Z α F)
    (hcomplete : IsCompleteVectorField Z)
    (hZ : ∀ᶠ x in cocompact M, ContMDiffAt I I.tangent 1 (fun y ↦ (Z y : TangentBundle I M)) x)
    (hF : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    ∃ K : Set M, IsCompact K ∧ ∀ (x : M) (t : ℝ), (∀ s ∈ uIcc 0 t, flowOf Z s x ∉ K) →
      F (flowOf Z t x) = Real.exp (α * t) * F x := by
  obtain ⟨K, hK, hscale⟩ := (isHomogeneousAtInfinity_iff_exists_isCompact_apply_flowOf_eq hZ
    (Eventually.of_forall (hcomplete.mem_flowDomain 0)) hF).1 hFZ
  exact ⟨K, hK, fun x t ↦ hscale x t (hcomplete.mem_flowDomain t x)⟩

/-- **Local flow criterion for homogeneity at infinity.** Suppose `M` is Hausdorff and,
outside a compact set, `F` is differentiable and `t ↦ φ_t x` is an integral curve of `Z` near
zero. Then `F` is homogeneous of degree `α` at infinity if and only if, outside a compact set,
`F (φ_t x) = e^(α t) F x` for all `t` in a neighbourhood of zero that may depend on `x`. -/
theorem isHomogeneousAtInfinity_iff_eventually_apply_flowOf_eq [T2Space M]
    (hflow : ∀ᶠ x in cocompact M, IsMIntegralCurveAt (fun t ↦ flowOf Z t x) Z 0)
    (hF : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    IsHomogeneousAtInfinity Z α F ↔
      ∀ᶠ x in cocompact M, ∀ᶠ t in 𝓝 (0 : ℝ), F (flowOf Z t x) = Real.exp (α * t) * F x := by
  constructor
  · intro h
    obtain ⟨K, hK, hKF⟩ := hasBasis_cocompact.eventually_iff.1 (h.and hF)
    filter_upwards [hK.compl_mem_cocompact, hflow] with x hx hγ
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), flowOf Z t x ∉ K :=
      hγ.continuousAt.eventually
        (hK.isClosed.isOpen_compl.eventually_mem (by simpa [flowOf_zero] using hx))
    obtain ⟨s, hs, hcurve⟩ := isMIntegralCurveAt_iff.mp hγ
    obtain ⟨a, b, h0, hab⟩ := (hnear.and (eventually_mem_set.mpr hs)).exists_Ioo_subset
    have hseg := hcurve.mono (show Ioo a b ⊆ s from fun _ ht ↦ (hab ht).2)
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
    have heq := hseg.apply_eq_exp_smul_of_mvfderiv_apply_eq_smul isPreconnected_Ioo
      (fun _ hu ↦ (hKF (hab hu).1).2) (fun _ hu ↦ (hKF (hab hu).1).1) h0 ht
    rwa [sub_zero, flowOf_zero, smul_eq_mul] at heq
  · intro h
    filter_upwards [h, hflow, hF] with x hx hγ hFx
    exact hγ.mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq hFx hx

end TauCeti

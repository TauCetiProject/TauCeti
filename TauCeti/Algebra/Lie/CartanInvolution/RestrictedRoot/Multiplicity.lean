/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
import TauCeti.Algebra.Lie.BaseChange.Cartan
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Restricted root multiplicities from the roots of the complexification

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over a field `K`, `H` a
Cartan subalgebra of `L`, and `𝔞 ⊆ H` a subspace. Over a perfect extension field `A` of `K` over
which `H.baseChange A` acts triangularizably on `A ⊗[K] L`, for instance an algebraically closed
one, `A ⊗[K] L` is the direct sum of the root spaces of `H.baseChange A`. In characteristic zero
the root spaces of nonzero roots are lines. Here the zero weight, whose root space is
`H.baseChange A`, counts as a root. Each root `α` restricts to a function on `𝔞`,
`X ↦ α (1 ⊗ X)`. This file compares the restricted root spaces
`𝔤_μ = {x | [X, x] = μ(X) x for X ∈ 𝔞}` with these restrictions:

* `A ⊗ 𝔤_μ` is the sum of the root spaces of the roots restricting to `μ`;
* so `𝔤_μ ≠ 0` exactly when some root restricts to `μ`, and in characteristic zero, for `μ ≠ 0`,
  the multiplicity `m_μ = dim 𝔤_μ` is the number of roots restricting to `μ`;
* if `ad 𝔞` is diagonalizable over `K`, every root restricts to some `μ` with `𝔤_μ ≠ 0`, that is,
  to `0` or to a restricted root.

The main case is a Cartan involution `θ` of a real Lie algebra, a maximal abelian subspace `𝔞` of
its `-1`-eigenspace `𝔭`, and `A = ℂ`. The operators `ad X`, `X ∈ 𝔭`, are diagonalizable over `ℝ`,
so every root of the complexification of a Cartan subalgebra `H ⊇ 𝔞` takes real values on `𝔞`, and
restriction maps the roots that are nonzero on `𝔞` onto the restricted roots `Σ`. The Cartan
subalgebras of `L` containing `𝔞` are exactly the maximally split Cartan subalgebras `𝔞 ⊕ 𝔱`,
for `𝔱` maximal abelian in `𝔪 = 𝔤_0 ∩ 𝔨`
(`LieEquiv.IsMaximalAbelianInM.isCartanSubalgebra_cartanSubalgebra`,
`LieEquiv.IsMaximalAbelianInP.eq_cartanSubalgebra_of_isCartanSubalgebra`), so for `H = 𝔞 ⊕ 𝔱`
the multiplicity `m_λ` of a restricted root `λ` is the number of roots of `ℂ ⊗ H` restricting to
`λ`.

The proof identifies `A ⊗ 𝔤_μ` with the joint eigenspace in `A ⊗[K] L` of the operators
`ad (1 ⊗ X)`, `X ∈ 𝔞`: `𝔤_μ` is the common kernel of the operators `ad X - μ(X)`, and tensoring
with `A` preserves common kernels (`TensorProduct.forall_lTensor_eq_zero_iff_mem_range`). This
joint eigenspace is stable under `H.baseChange A`, which is abelian, so it is the sum of its
intersections with the root spaces. On the root space of `α` the operator `ad (1 ⊗ X)` is
multiplication by `α (1 ⊗ X)` (`LieSubalgebra.lie_one_tmul_eq_smul_of_mem_rootSpace`), so that
intersection is the whole root space or zero according as `α` restricts to `μ` or not. The count
then uses that in characteristic zero the root spaces of nonzero roots are lines
(`LieAlgebra.IsKilling.finrank_rootSpace_eq_one`).

## Main results

* `Submodule.mem_baseChange_restrictedRootSpace_iff`: `A ⊗ 𝔤_μ` is the joint eigenspace of the
  operators `ad (1 ⊗ X)`, `X ∈ 𝔞`, with eigenvalues `μ(X)`.
* `Submodule.baseChange_restrictedRootSpace_eq_iSup_rootSpace`: `A ⊗ 𝔤_μ` is the sum of the root
  spaces of the roots restricting to `μ`.
* `Submodule.finrank_restrictedRootSpace_eq_card`: in characteristic zero, for `μ ≠ 0`, `dim 𝔤_μ`
  is the number of roots restricting to `μ`.
* `Submodule.restrictedRootSpace_ne_bot_iff`: `𝔤_μ ≠ 0` exactly when some root restricts to `μ`.
* `Submodule.exists_restrictedRootSpace_ne_bot_forall_apply_eq`: if the restricted root spaces span
  `L`, every root restricts to some `μ` with `𝔤_μ ≠ 0`.
* `LieEquiv.IsCartanInvolution.exists_eq_zero_or_mem_restrictedRoots_forall_apply_eq`: for a
  Cartan involution, every root of `ℂ ⊗ H` restricts to `0` or to a restricted root of `𝔞`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§4 and 6.
-/

public section

open LieAlgebra LieModule Module TensorProduct

namespace Submodule

section CommRing

variable {R L : Type*} (A : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A]
  [Algebra R A] [Module.Projective R A] {𝔞 : Submodule R L}

/-- **Extension of scalars of a restricted root space.** For a subspace `𝔞` of a Lie algebra `L`
over `R`, an `R`-algebra `A` projective as an `R`-module and `μ ∈ 𝔞*`, the extension of scalars
`A ⊗ 𝔤_μ` of the restricted root space is the joint eigenspace in `A ⊗[R] L` of the operators
`ad (1 ⊗ X)`, `X ∈ 𝔞`, with eigenvalues `μ(X)`. -/
theorem mem_baseChange_restrictedRootSpace_iff {μ : Dual R 𝔞} {z : A ⊗[R] L} :
    z ∈ (𝔞.restrictedRootSpace μ).baseChange A ↔
      ∀ X : 𝔞, ⁅(1 : A) ⊗ₜ[R] (X : L), z⁆ = algebraMap R A (μ X) • z := by
  -- `⁅1 ⊗ X, z⁆ - μ(X) z` is the extension of scalars of `ad X - μ(X)` applied to `z`.
  have key (X : 𝔞) : (ad R L (X : L) - μ X • 1).lTensor A z =
      ⁅(1 : A) ⊗ₜ[R] (X : L), z⁆ - algebraMap R A (μ X) • z := by
    have hX : (ad R L (X : L)).lTensor A z = ⁅(1 : A) ⊗ₜ[R] (X : L), z⁆ := by
      induction z using TensorProduct.inductionOn with
      | tmul a x => simp [LieAlgebra.ExtendScalars.bracket_tmul]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    simp [hX, Module.End.one_eq_id]
  -- `𝔤_μ` is the common kernel of the `ad X - μ(X)`, and `A ⊗ -` preserves common kernels.
  simp_rw [← sub_eq_zero (a := ⁅_, z⁆), ← key]
  simp_rw [forall_lTensor_eq_zero_iff_mem_range, restrictedRootSpace_eq_iInf,
    Module.End.eigenspace_def]
  simp only [baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor]

end CommRing

section Cartan

variable {K L : Type*} (A : Type*) [Field K] [Field A] [Algebra K A] [PerfectField A] [LieRing L]
  [LieAlgebra K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [IsTriangularizable A (H.baseChange A) (A ⊗[K] L)] {𝔞 : Submodule K L}

/-- **`A ⊗ 𝔤_μ` is the sum of the root spaces of the roots restricting to `μ`.** Let `H` be a
Cartan subalgebra of a finite-dimensional Lie algebra `L` with nondegenerate Killing form over a
field `K`, `A` a perfect extension field of `K` over which `H.baseChange A` acts triangularizably
on `A ⊗[K] L`, and `𝔞 ⊆ H` a subspace. For `μ ∈ 𝔞*`, the extension of scalars of the restricted
root space `𝔤_μ` is the sum of the root spaces of the roots `α` of `H.baseChange A` (the zero
weight included) with `α (1 ⊗ X) = μ(X)` for all `X ∈ 𝔞`. -/
theorem baseChange_restrictedRootSpace_eq_iSup_rootSpace (h𝔞 : 𝔞 ≤ H.toSubmodule)
    (μ : Dual K 𝔞) :
    (𝔞.restrictedRootSpace μ).baseChange A =
      ⨆ (α : Weight A (H.baseChange A) (A ⊗[K] L))
        (_ : ∀ X : 𝔞, α (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) = algebraMap K A (μ X)),
        (rootSpace (H.baseChange A) α).toSubmodule := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  have : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).mpr inferInstance
  refine le_antisymm ?_ (iSup₂_le fun α hα x hx ↦
    (mem_baseChange_restrictedRootSpace_iff A).mpr fun X ↦ ?_)
  swap
  · rw [LieSubalgebra.lie_one_tmul_eq_smul_of_mem_rootSpace A H hx ⟨X, h𝔞 X.property⟩, hα X]
  -- `A ⊗ 𝔤_μ` is stable under the abelian `H.baseChange A`, so it is the sum of its intersections
  -- with the root spaces.
  let V : LieSubmodule A (H.baseChange A) (A ⊗[K] L) :=
    { (𝔞.restrictedRootSpace μ).baseChange A with
      lie_mem := fun {h z} hz ↦ by
        refine (mem_baseChange_restrictedRootSpace_iff A).mpr fun X ↦ ?_
        have hXh : ⁅(1 : A) ⊗ₜ[K] (X : L), (h : A ⊗[K] L)⁆ = 0 := by
          simpa using congrArg Subtype.val
            (trivial_lie_zero (H.baseChange A) (H.baseChange A)
              (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) h)
        rw [LieSubalgebra.coe_bracket_of_module, leibniz_lie, hXh, zero_lie, zero_add,
          (mem_baseChange_restrictedRootSpace_iff A).mp hz X, lie_smul] }
  -- By construction the underlying submodule of `V` is `A ⊗ 𝔤_μ`.
  change V.toSubmodule ≤ _
  rw [eq_iSup_inf_genWeightSpace A (H.baseChange A) (A ⊗[K] L) V, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ ↦ ?_
  by_cases hχ : ∀ X : 𝔞, χ (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) = algebraMap K A (μ X)
  · exact le_iSup₂_of_le χ hχ (by rw [LieSubmodule.inf_toSubmodule]; exact inf_le_right)
  -- If `χ` does not restrict to `μ`, some `ad (1 ⊗ X)` acts on `V ⊓ 𝔤_χ` by two distinct scalars.
  simp only [not_forall] at hχ
  obtain ⟨X, hX⟩ := hχ
  intro x hx
  rw [LieSubmodule.inf_toSubmodule, mem_inf] at hx
  obtain ⟨hxV, hxχ⟩ := hx
  have hx0 : x = 0 := by
    by_contra hx0
    refine hX (smul_left_injective A hx0 ?_)
    dsimp only
    rw [← LieSubalgebra.lie_one_tmul_eq_smul_of_mem_rootSpace A H hxχ ⟨X, h𝔞 X.property⟩]
    exact (mem_baseChange_restrictedRootSpace_iff A).mp hxV X
  rw [hx0]
  exact zero_mem _

/-- **`𝔤_μ ≠ 0` exactly when some root restricts to `μ`.** With `H`, `A` and `𝔞 ⊆ H` as in
`Submodule.baseChange_restrictedRootSpace_eq_iSup_rootSpace`, the restricted root space `𝔤_μ` is
nonzero exactly when some root `α` of `H.baseChange A` has `α (1 ⊗ X) = μ(X)` for all `X ∈ 𝔞`. -/
theorem restrictedRootSpace_ne_bot_iff (h𝔞 : 𝔞 ≤ H.toSubmodule) {μ : Dual K 𝔞} :
    𝔞.restrictedRootSpace μ ≠ ⊥ ↔ ∃ α : Weight A (H.baseChange A) (A ⊗[K] L),
      ∀ X : 𝔞, α (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) = algebraMap K A (μ X) := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  rw [ne_eq, ← finrank_eq_zero, ← finrank_baseChange_of_isComplemented (A := A) _
      (exists_isCompl (𝔞.restrictedRootSpace μ)),
    finrank_eq_zero,
    baseChange_restrictedRootSpace_eq_iSup_rootSpace A H h𝔞]
  simp only [iSup_eq_bot, LieSubmodule.toSubmodule_eq_bot, Weight.genWeightSpace_ne_bot,
    imp_false, not_forall, not_exists, not_not]

omit [PerfectField A] in
/-- **The multiplicity of a restricted root counts the roots restricting to it.** With `H`, `A`
and `𝔞 ⊆ H` as in `Submodule.baseChange_restrictedRootSpace_eq_iSup_rootSpace` and `K` of
characteristic zero (so that `A` is automatically perfect), for a nonzero `μ ∈ 𝔞*` the dimension
of the restricted root space `𝔤_μ` is the number of roots `α` of `H.baseChange A` with
`α (1 ⊗ X) = μ(X)` for all `X ∈ 𝔞`. -/
theorem finrank_restrictedRootSpace_eq_card [CharZero K] (h𝔞 : 𝔞 ≤ H.toSubmodule) {μ : Dual K 𝔞}
    (hμ : μ ≠ 0) :
    finrank K (𝔞.restrictedRootSpace μ) = Nat.card {α : Weight A (H.baseChange A) (A ⊗[K] L) //
      ∀ X : 𝔞, α (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) = algebraMap K A (μ X)} := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  have : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).mpr inferInstance
  classical
  have := Fintype.ofFinite {α : Weight A (H.baseChange A) (A ⊗[K] L) //
    ∀ X : 𝔞, α (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) = algebraMap K A (μ X)}
  have hind : iSupIndep fun α : Weight A (H.baseChange A) (A ⊗[K] L) ↦
      (rootSpace (H.baseChange A) α).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' A _ _)
  rw [← finrank_baseChange_of_isComplemented (A := A) _
      (exists_isCompl (𝔞.restrictedRootSpace μ)),
    baseChange_restrictedRootSpace_eq_iSup_rootSpace A H h𝔞, iSup_subtype']
  refine (TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
    (hind.comp Subtype.val_injective)).trans ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  -- A root restricting to `μ ≠ 0` is nonzero, so its root space is a line.
  have hα : α.val.IsNonZero := fun h ↦ hμ <| LinearMap.ext fun X ↦
    (algebraMap K A).injective <| by simpa [← α.property X] using congrFun h.eq _
  rw [Function.comp_apply, LieSubmodule.finrank_toSubmodule,
    IsKilling.finrank_rootSpace_eq_one _ hα]

/-- **Every root restricts to `0` or to a restricted root**, when the restricted root spaces span:
with `H`, `A` and `𝔞 ⊆ H` as in `Submodule.baseChange_restrictedRootSpace_eq_iSup_rootSpace`, if
`L` is the sum of the restricted root spaces of `𝔞`, then every root `α` of `H.baseChange A`
restricts to some `μ ∈ 𝔞*` with `𝔤_μ ≠ 0`: `α (1 ⊗ X) = μ(X)` for all `X ∈ 𝔞`. -/
theorem exists_restrictedRootSpace_ne_bot_forall_apply_eq (h𝔞 : 𝔞 ≤ H.toSubmodule)
    (h : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
    (α : Weight A (H.baseChange A) (A ⊗[K] L)) :
    ∃ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ ≠ ⊥ ∧
      ∀ X : 𝔞, α (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) = algebraMap K A (μ X) := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  suffices ∃ μ : Dual K 𝔞,
      ∀ X : 𝔞, α (H.includeRightBaseChange A ⟨X, h𝔞 X.property⟩) = algebraMap K A (μ X) by
    obtain ⟨μ, hμ⟩ := this
    exact ⟨μ, (restrictedRootSpace_ne_bot_iff A H h𝔞).mpr ⟨α, hμ⟩, hμ⟩
  by_contra hα
  simp only [not_exists, not_forall] at hα
  -- Otherwise the root spaces of the roots other than `α` would span `A ⊗[K] L`.
  have htop : ⊤ ≤ ⨆ β ∈ {β | β ≠ α}, (rootSpace (H.baseChange A) β).toSubmodule := by
    rw [← baseChange_top (R := K) A, ← h, baseChange_iSup]
    refine iSup_le fun μ ↦ ?_
    rw [baseChange_restrictedRootSpace_eq_iSup_rootSpace A H h𝔞]
    refine iSup₂_le fun β hβ ↦ le_iSup₂_of_le β ?_ le_rfl
    rintro rfl
    obtain ⟨X, hX⟩ := hα μ
    exact hX (hβ X)
  have hdisj := (LieSubmodule.iSupIndep_toSubmodule.mpr
    (iSupIndep_genWeightSpace' A (H.baseChange A) (A ⊗[K] L))).disjoint_biSup
      (x := α) (y := {β | β ≠ α}) (by simp)
  exact α.genWeightSpace_ne_bot' ((LieSubmodule.toSubmodule_eq_bot _).mp
    (hdisj.eq_bot_of_le (le_top.trans htop)))

end Cartan

end Submodule

namespace LieEquiv

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- **The roots of a complexified Cartan subalgebra restrict to `0` or to restricted roots.** Let
`θ` be a Cartan involution of a real Lie algebra `L`, `H` a Cartan subalgebra of `L`, and `𝔞 ⊆ H`
a subspace of the `-1`-eigenspace `𝔭` of `θ`. Every root `α` of `ℂ ⊗ H` on `ℂ ⊗[ℝ] L` is real on
`𝔞`: there is `μ ∈ 𝔞*` with `α (1 ⊗ X) = μ(X)` for all `X ∈ 𝔞`, and `μ` is `0` or a restricted
root. -/
theorem IsCartanInvolution.exists_eq_zero_or_mem_restrictedRoots_forall_apply_eq
    (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP) (H : LieSubalgebra ℝ L)
    [H.IsCartanSubalgebra] (h𝔞H : 𝔞 ≤ H.toSubmodule)
    (α : Weight ℂ (H.baseChange ℂ) (ℂ ⊗[ℝ] L)) :
    ∃ μ : Dual ℝ 𝔞, (μ = 0 ∨ μ ∈ 𝔞.restrictedRoots) ∧
      ∀ X : 𝔞, α (H.includeRightBaseChange ℂ ⟨X, h𝔞H X.property⟩) = μ X := by
  have := hθ.finiteDimensional
  have := hθ.isKilling
  -- `𝔞` is abelian, as it lies in the abelian Lie algebra `H`.
  have hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0 := fun x hx y hy ↦ by
    simpa using congrArg Subtype.val (trivial_lie_zero H H ⟨x, h𝔞H hx⟩ ⟨y, h𝔞H hy⟩)
  obtain ⟨μ, hμ, hα⟩ := Submodule.exists_restrictedRootSpace_ne_bot_forall_apply_eq ℂ H h𝔞H
    (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab) α
  refine ⟨μ, ?_, fun X ↦ by simpa using hα X⟩
  by_cases hμ0 : μ = 0
  · exact .inl hμ0
  · exact .inr (Submodule.mem_restrictedRoots.mpr ⟨hμ0, hμ⟩)

end LieEquiv

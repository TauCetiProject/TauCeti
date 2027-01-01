/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Algebra.Lie.Subalgebra.Complement
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.Algebra.Lie.Derivation.Nonsingular
import TauCeti.Algebra.Lie.Solvable.NilpotentAction
import TauCeti.Algebra.Lie.Solvable.Sup
import Mathlib.Algebra.CharZero.Infinite

/-!
# Subalgebras normalized by `𝔞` without zero weight

Let `𝔞` be an abelian subspace of a finite-dimensional Lie algebra `L` over a field of
characteristic zero whose restricted root spaces span `L`, and let `𝔫` be a Lie subalgebra of `L`
normalized by `𝔞` which meets the centralizer `𝔤_0` of `𝔞` trivially. Then

* every `H ∈ 𝔞` on which no restricted root vanishes acts surjectively on `𝔫`
  (`LieSubalgebra.exists_mem_lie_eq_of_disjoint_restrictedRootSpace_zero`);
* `𝔤_0` is orthogonal to `𝔫` for every invariant bilinear form
  (`LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_disjoint_restrictedRootSpace_zero`);
* `𝔫` is a nilpotent Lie algebra
  (`LieSubalgebra.lieRing_isNilpotent_of_disjoint_restrictedRootSpace_zero`);
* `𝔞 + 𝔫` is a solvable Lie subalgebra
  (`LieSubalgebra.isSolvable_supOfLieMem_of_disjoint_restrictedRootSpace_zero`);
* the elements of `𝔫` act nilpotently in every finite-dimensional representation of `L`
  (`LieSubalgebra.isNilpotent_toEnd_of_disjoint_restrictedRootSpace_zero`).

The sum of the restricted root spaces of the positive roots is an example, but `𝔫` need not be of
this form for any choice of positive roots. The hypotheses hold for every complement `𝔫` of
`𝔨 + 𝔞` normalized by `𝔞`, where `𝔨` is the fixed subalgebra of a Cartan involution and `𝔞` is
maximal abelian in `𝔭`
(`LieEquiv.IsMaximalAbelianInP.disjoint_restrictedRootSpace_zero_of_disjoint`). This is the input
to the Iwasawa decomposition `G = KAN` with an arbitrary admissible `N`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
* N. Jacobson, *A note on automorphisms and derivations of Lie algebras*, Proc. Amer. Math. Soc. 6
  (1955), 281–283, for the nilpotence of `𝔫` (`LieDerivation.lieRing_isNilpotent_of_injective`).
-/

public section

open LieAlgebra Module

namespace LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {𝔞 : Submodule K L} {𝔫 : LieSubalgebra K L}
  (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
  (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫) (h0 : Disjoint (𝔞.restrictedRootSpace 0) 𝔫.toSubmodule)

omit [FiniteDimensional K L] in
include hspan h h0 in
/-- If the restricted root spaces of `𝔞` span `L`, `𝔫` is normalized by `𝔞` and meets the
centralizer of `𝔞` trivially, and no restricted root vanishes on `H ∈ 𝔞`, then `ad H` restricts to
an injective endomorphism `f` of `𝔫`. -/
private theorem exists_injective_restrict_ad {H : 𝔞} (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    ∃ f : 𝔫 →ₗ[K] 𝔫, Function.Injective f ∧ ∀ x : 𝔫, (f x : L) = ⁅(H : L), (x : L)⁆ := by
  have hH𝔫 := h H H.property
  refine ⟨(ad K L (H : L)).restrict (p := 𝔫.toSubmodule) (q := 𝔫.toSubmodule) hH𝔫,
    (LinearMap.injective_restrict_iff hH𝔫).2 ?_, fun x ↦
      (LinearMap.coe_restrict_apply hH𝔫 x).trans (ad_apply K L (H : L) (x : L))⟩
  rw [Submodule.ker_ad_eq_restrictedRootSpace_zero hspan hH]
  exact h0.symm

omit [FiniteDimensional K L] in
include hspan h h0 in
/-- **A regular element acts surjectively on a subalgebra without zero weight.** Suppose that the
restricted root spaces of `𝔞` span `L`, and that the finite-dimensional Lie subalgebra `𝔫` is
normalized by `𝔞` and meets the centralizer of `𝔞` trivially. If no restricted root vanishes on
`H ∈ 𝔞`, then every element of `𝔫` is a bracket `⁅H, y⁆` with `y ∈ 𝔫`. -/
theorem exists_mem_lie_eq_of_disjoint_restrictedRootSpace_zero [FiniteDimensional K 𝔫] {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) {x : L} (hx : x ∈ 𝔫) : ∃ y ∈ 𝔫, ⁅(H : L), y⁆ = x := by
  obtain ⟨f, hfinj, hf⟩ := exists_injective_restrict_ad hspan h h0 hH
  obtain ⟨y, hyx⟩ := LinearMap.surjective_of_injective hfinj ⟨x, hx⟩
  exact ⟨y, y.property, (hf y).symm.trans (congrArg Subtype.val hyx)⟩

include hspan h h0 in
/-- **The centralizer of `𝔞` is orthogonal to a subalgebra without zero weight.** Over an infinite
field, if the restricted root spaces of `𝔞` span `L` and the Lie subalgebra `𝔫` is normalized by `𝔞`
and meets the centralizer `𝔤_0` of `𝔞` trivially, then `𝔤_0` is orthogonal to `𝔫` for every
invariant bilinear form. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_disjoint_restrictedRootSpace_zero
    [Infinite K] {B : LinearMap.BilinForm K L} (hB : B.lieInvariant L) {x y : L}
    (hx : x ∈ 𝔞.restrictedRootSpace 0) (hy : y ∈ 𝔫) : B x y = 0 := by
  -- `y` is a bracket with a regular element of `𝔞`, which commutes with `x`.
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  obtain ⟨z, -, rfl⟩ := exists_mem_lie_eq_of_disjoint_restrictedRootSpace_zero hspan h h0 hH hy
  rw [← neg_eq_zero, ← hB, Submodule.mem_restrictedRootSpace_zero.1 hx H, map_zero,
    LinearMap.zero_apply]

variable [CharZero K]

include hspan h h0 in
/-- **A subalgebra normalized by `𝔞` without zero weight is nilpotent**: if the restricted root
spaces of `𝔞` span `L`, a Lie subalgebra `𝔫` normalized by `𝔞` and meeting the centralizer of `𝔞`
trivially is nilpotent. -/
theorem lieRing_isNilpotent_of_disjoint_restrictedRootSpace_zero : LieRing.IsNilpotent 𝔫 := by
  -- any element on which no restricted root vanishes will do
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  obtain ⟨f, hfinj, hf⟩ := exists_injective_restrict_ad hspan h h0 hH
  let D : LieDerivation K 𝔫 𝔫 :=
    { toLinearMap := f
      leibniz' x y := Subtype.ext <| by
        rw [AddSubgroupClass.coe_sub, hf, coe_bracket, coe_bracket, coe_bracket, hf, hf,
          leibniz_lie, ← lie_skew ⁅(H : L), (x : L)⁆ (y : L)]
        abel }
  -- `D` is `f` by definition
  have hD : Function.Injective D := hfinj
  exact D.lieRing_isNilpotent_of_injective hD

include hspan h0 in
/-- **`𝔞 + 𝔫` is solvable** if the restricted root spaces of the abelian subspace `𝔞` span `L` and
`𝔫` is a Lie subalgebra normalized by `𝔞` and meeting the centralizer of `𝔞` trivially. -/
theorem isSolvable_supOfLieMem_of_disjoint_restrictedRootSpace_zero
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) :
    IsSolvable (supOfLieMem 𝔞 𝔫 hab h) :=
  have := lieRing_isNilpotent_of_disjoint_restrictedRootSpace_zero hspan h h0
  isSolvable_supOfLieMem_of_isSolvable hab h

include hspan h h0 in
/-- **A subalgebra normalized by `𝔞` without zero weight acts nilpotently**: if the restricted root
spaces of the abelian subspace `𝔞` span `L`, the elements of a Lie subalgebra `𝔫` normalized by `𝔞`
and meeting the centralizer of `𝔞` trivially act nilpotently in every finite-dimensional
representation of `L`. -/
theorem isNilpotent_toEnd_of_disjoint_restrictedRootSpace_zero
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] {x : L} (hx : x ∈ 𝔫) :
    _root_.IsNilpotent (LieModule.toEnd K L V x) := by
  -- `𝔫` is contained in the derived algebra of the solvable algebra `𝔞 + 𝔫`
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  obtain ⟨y, hy, hyx⟩ := exists_mem_lie_eq_of_disjoint_restrictedRootSpace_zero hspan h h0 hH hx
  set 𝔰 := supOfLieMem 𝔞 𝔫 hab h
  have : IsSolvable 𝔰 :=
    isSolvable_supOfLieMem_of_disjoint_restrictedRootSpace_zero hspan h h0 hab
  let H' : 𝔰 := ⟨H, le_supOfLieMem_left hab h H.property⟩
  let y' : 𝔰 := ⟨y, le_supOfLieMem_right hab h hy⟩
  have hmem : ⁅H', y'⁆ ∈ ⁅(⊤ : LieIdeal K 𝔰), (⊤ : LieIdeal K 𝔰)⁆ :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hnil := LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable ⊤ V hmem
  rwa [LieSubalgebra.toEnd_eq, coe_bracket, hyx] at hnil

end LieSubalgebra

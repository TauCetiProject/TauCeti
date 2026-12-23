/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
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

* some `H ∈ 𝔞` acts injectively on `𝔫` (`Submodule.exists_mem_forall_lie_eq_zero_imp_eq_zero`),
  and `𝔫` is a nilpotent Lie algebra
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

/-- Over an infinite field, if the restricted root spaces of `𝔞` span `L` and the subspace `𝔫` meets
the centralizer of `𝔞` trivially, some element of `𝔞` acts injectively on `𝔫`. -/
theorem Submodule.exists_mem_forall_lie_eq_zero_imp_eq_zero {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {𝔞 𝔫 : Submodule K L}
    (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
    (h0 : Disjoint (𝔞.restrictedRootSpace 0) 𝔫) : ∃ H ∈ 𝔞, ∀ y ∈ 𝔫, ⁅H, y⁆ = 0 → y = 0 := by
  -- any element on which no restricted root vanishes will do
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  refine ⟨H, H.property, fun y hy hHy ↦ Submodule.disjoint_def.1 h0 y ?_ hy⟩
  rwa [← Submodule.ker_ad_eq_restrictedRootSpace_zero hspan hH, LinearMap.mem_ker, ad_apply]

namespace LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {𝔞 : Submodule K L} {𝔫 : LieSubalgebra K L}
  (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
  (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫) (h0 : Disjoint (𝔞.restrictedRootSpace 0) 𝔫.toSubmodule)

include hspan h h0 in
/-- Over an infinite field, if the restricted root spaces of `𝔞` span `L` and `𝔫` is normalized by
`𝔞` and meets the centralizer of `𝔞` trivially, some `ad H` with `H ∈ 𝔞` restricts to an injective
endomorphism `f` of `𝔫`. -/
private theorem exists_mem_injective_restrict_ad [Infinite K] :
    ∃ H ∈ 𝔞, ∃ f : 𝔫 →ₗ[K] 𝔫, Function.Injective f ∧ ∀ x : 𝔫, (f x : L) = ⁅H, (x : L)⁆ := by
  obtain ⟨H, hH, hinj⟩ := Submodule.exists_mem_forall_lie_eq_zero_imp_eq_zero hspan h0
  let f : 𝔫 →ₗ[K] 𝔫 := (ad K L H).restrict (p := 𝔫.toSubmodule) (q := 𝔫.toSubmodule) (h H hH)
  have hf (x : 𝔫) : (f x : L) = ⁅H, (x : L)⁆ :=
    (LinearMap.coe_restrict_apply (h H hH) x).trans (ad_apply K L H (x : L))
  exact ⟨H, hH, f, (injective_iff_map_eq_zero f).2 fun x hx ↦
    Subtype.ext (hinj x x.property (by rw [← hf, hx, ZeroMemClass.coe_zero])), hf⟩

variable [CharZero K]

include hspan h h0 in
/-- **A subalgebra normalized by `𝔞` without zero weight is nilpotent**: if the restricted root
spaces of `𝔞` span `L`, a Lie subalgebra `𝔫` normalized by `𝔞` and meeting the centralizer of `𝔞`
trivially is nilpotent. -/
theorem lieRing_isNilpotent_of_disjoint_restrictedRootSpace_zero : LieRing.IsNilpotent 𝔫 := by
  obtain ⟨H, -, f, hfinj, hf⟩ := exists_mem_injective_restrict_ad hspan h h0
  let D : LieDerivation K 𝔫 𝔫 :=
    { toLinearMap := f
      leibniz' x y := Subtype.ext <| by
        rw [AddSubgroupClass.coe_sub, hf, coe_bracket, coe_bracket, coe_bracket, hf, hf,
          leibniz_lie, ← lie_skew ⁅H, (x : L)⁆ (y : L)]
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
  obtain ⟨H, hH, f, hfinj, hf⟩ := exists_mem_injective_restrict_ad hspan h h0
  -- `ad H` is injective on `𝔫`, hence surjective
  obtain ⟨⟨y, hy⟩, hyx⟩ := LinearMap.surjective_of_injective hfinj ⟨x, hx⟩
  have hyx : ⁅H, y⁆ = x := (hf ⟨y, hy⟩).symm.trans (congrArg Subtype.val hyx)
  set 𝔰 := supOfLieMem 𝔞 𝔫 hab h
  have : IsSolvable 𝔰 :=
    isSolvable_supOfLieMem_of_disjoint_restrictedRootSpace_zero hspan h h0 hab
  let H' : 𝔰 := ⟨H, (mem_supOfLieMem hab h).2 (Submodule.mem_sup_left hH)⟩
  let y' : 𝔰 := ⟨y, (mem_supOfLieMem hab h).2 (Submodule.mem_sup_right hy)⟩
  have hmem : ⁅H', y'⁆ ∈ ⁅(⊤ : LieIdeal K 𝔰), (⊤ : LieIdeal K 𝔰)⁆ :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hnil := LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable ⊤ V hmem
  rwa [LieSubalgebra.toEnd_eq, coe_bracket, hyx] at hnil

end LieSubalgebra

namespace LieEquiv.IsMaximalAbelianInP

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}
  {𝔞 𝔫 : Submodule R L}

/-- **A complement of `𝔨 + 𝔞` has no zero weight.** If `𝔞` is maximal abelian in `𝔭`, a
subspace meeting `𝔨 + 𝔞` trivially meets the centralizer `𝔤_0` of `𝔞` trivially. -/
theorem disjoint_restrictedRootSpace_zero_of_disjoint (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    (h : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫) :
    Disjoint (𝔞.restrictedRootSpace 0) 𝔫 :=
  -- `𝔤_0 = 𝔪 + 𝔞 ⊆ 𝔨 + 𝔞`
  h.mono_left <| (h𝔞.restrictedRootSpace_zero_eq_sup h2 hθ).trans_le <|
    sup_le_sup_right inf_le_right _

end LieEquiv.IsMaximalAbelianInP

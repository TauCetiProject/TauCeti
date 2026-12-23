/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.Algebra.Lie.Derivation.Nonsingular
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Solvable.NilpotentAction
import Mathlib.Algebra.CharZero.Infinite

/-!
# Subalgebras normalized by `𝔞` without zero weight

Let `𝔞` be an abelian subspace of a finite-dimensional Lie algebra `L` over a field of
characteristic zero whose restricted root spaces span `L`, and let `𝔫` be a Lie subalgebra of `L`
normalized by `𝔞` which meets the centralizer `𝔤_0` of `𝔞` trivially. Then

* some `H ∈ 𝔞` acts injectively on `𝔫`, and `𝔫` is a nilpotent Lie algebra
  (`LieSubalgebra.isNilpotent_of_disjoint_restrictedRootSpace_zero`);
* `𝔞 + 𝔫` is a solvable Lie subalgebra
  (`LieSubalgebra.isSolvable_supOfLieMem`);
* the elements of `𝔫` act nilpotently in every finite-dimensional representation of `L`
  (`LieSubalgebra.isNilpotent_toEnd_of_disjoint_restrictedRootSpace_zero`).

The sum of the restricted root spaces of the positive roots is an example, but `𝔫` need not be of
this form for any choice of positive roots. The hypotheses hold for every complement `𝔫` of
`𝔨 + 𝔞` normalized by `𝔞`, where `𝔨` is the fixed subalgebra of a Cartan involution and `𝔞` is
maximal abelian in `𝔭`
(`LieEquiv.IsMaximalAbelianInP.disjoint_restrictedRootSpace_zero_of_disjoint`). This is the input
to the Iwasawa decomposition `G = KAN` with an arbitrary admissible `N`.

## Main definitions

* `LieSubalgebra.supOfLieMem`: the sum of a Lie subalgebra `𝔫` and an abelian subspace `𝔞`
  normalizing it, as a Lie subalgebra.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Module

namespace LieSubalgebra

section Sup

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private theorem lie_mem_of_mem_sup {𝔞 : Submodule R L} {𝔫 : LieSubalgebra R L}
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫) {x y : L}
    (hx : x ∈ 𝔞 ⊔ 𝔫.toSubmodule) (hy : y ∈ 𝔞 ⊔ 𝔫.toSubmodule) : ⁅x, y⁆ ∈ 𝔫 := by
  obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a', ha', n', hn', rfl⟩ := Submodule.mem_sup.1 hy
  rw [add_lie, lie_add, lie_add, hab a ha a' ha', zero_add, ← lie_skew n a']
  exact add_mem (h a ha n' hn') (add_mem (neg_mem (h a' ha' n hn)) (𝔫.lie_mem hn hn'))

/-- The sum `𝔞 + 𝔫` of a Lie subalgebra `𝔫` and an abelian subspace `𝔞` normalizing it, as a Lie
subalgebra. -/
def supOfLieMem (𝔞 : Submodule R L) (𝔫 : LieSubalgebra R L) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0)
    (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫) : LieSubalgebra R L where
  toSubmodule := 𝔞 ⊔ 𝔫.toSubmodule
  lie_mem' hx hy := Submodule.mem_sup_right (lie_mem_of_mem_sup hab h hx hy)

variable {𝔞 : Submodule R L} {𝔫 : LieSubalgebra R L} (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0)
  (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫)

@[simp]
theorem toSubmodule_supOfLieMem : (supOfLieMem 𝔞 𝔫 hab h).toSubmodule = 𝔞 ⊔ 𝔫.toSubmodule :=
  (rfl)

theorem mem_supOfLieMem {x : L} : x ∈ supOfLieMem 𝔞 𝔫 hab h ↔ x ∈ 𝔞 ⊔ 𝔫.toSubmodule := by
  rw [← mem_toSubmodule, toSubmodule_supOfLieMem]

/-- `[𝔞 + 𝔫, 𝔞 + 𝔫] ⊆ 𝔫`. -/
theorem lie_mem_of_mem_supOfLieMem {x y : L} (hx : x ∈ supOfLieMem 𝔞 𝔫 hab h)
    (hy : y ∈ supOfLieMem 𝔞 𝔫 hab h) : ⁅x, y⁆ ∈ 𝔫 :=
  lie_mem_of_mem_sup hab h ((mem_supOfLieMem hab h).1 hx) ((mem_supOfLieMem hab h).1 hy)

/-- The sum of a solvable Lie subalgebra and an abelian subspace normalizing it is solvable. -/
theorem isSolvable_supOfLieMem_of_isSolvable [IsSolvable 𝔫] :
    IsSolvable (supOfLieMem 𝔞 𝔫 hab h) := by
  set 𝔰 := supOfLieMem 𝔞 𝔫 hab h
  have hD : ∀ x ∈ derivedSeries R 𝔰 1, (x : L) ∈ 𝔫 := by
    have := derivedSeries_one_le_ker (R := R) (L := 𝔰)
      (𝔫.toSubmodule.mkQ.comp 𝔰.toSubmodule.subtype)
      fun x y ↦ (Submodule.Quotient.mk_eq_zero _).2
        (lie_mem_of_mem_supOfLieMem hab h x.property y.property)
    exact fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).1 (this hx)
  let f : derivedSeries R 𝔰 1 →ₗ⁅R⁆ 𝔫 :=
    { toFun x := ⟨x, hD x x.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }
  have hf : Function.Injective f := fun x y hxy ↦ by
    have h : ((f x : 𝔫) : L) = f y := congrArg (fun z : 𝔫 ↦ (z : L)) hxy
    exact Subtype.ext (Subtype.ext h)
  have := hf.lieAlgebra_isSolvable
  obtain ⟨k, hk⟩ := IsSolvable.solvable R (derivedSeries R 𝔰 1)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  exact IsSolvable.mk (R := R) (k := k + 1) (by rwa [derivedSeries_def, derivedSeriesOfIdeal_add])

end Sup

section Field

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {𝔞 : Submodule K L} {𝔫 : LieSubalgebra K L}
  (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
  (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫) (h0 : Disjoint (𝔞.restrictedRootSpace 0) 𝔫.toSubmodule)

include hspan h0 in
/-- Some element of `𝔞` acts injectively on a subspace meeting the centralizer of `𝔞`
trivially: any element on which no restricted root vanishes. -/
theorem exists_mem_forall_lie_eq_zero_imp :
    ∃ H ∈ 𝔞, ∀ y ∈ 𝔫, ⁅H, y⁆ = 0 → y = 0 := by
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  refine ⟨H, H.property, fun y hy hHy ↦ Submodule.disjoint_def.1 h0 y ?_ hy⟩
  rw [← Submodule.ker_ad_eq_restrictedRootSpace_zero hspan hH]
  exact hHy

include hspan h h0 in
/-- **A subalgebra normalized by `𝔞` without zero weight is nilpotent.** -/
theorem isNilpotent_of_disjoint_restrictedRootSpace_zero : LieRing.IsNilpotent 𝔫 := by
  obtain ⟨H, hH, hinj⟩ := exists_mem_forall_lie_eq_zero_imp hspan h0
  let D : LieDerivation K 𝔫 𝔫 :=
    { toLinearMap := (ad K L H).restrict (p := 𝔫.toSubmodule) (q := 𝔫.toSubmodule) (h H hH)
      leibniz' x y := Subtype.ext <| by
        -- all three terms are brackets in `L`
        change ⁅H, ⁅(x : L), (y : L)⁆⁆ = ⁅(x : L), ⁅H, (y : L)⁆⁆ - ⁅(y : L), ⁅H, (x : L)⁆⁆
        rw [leibniz_lie, ← lie_skew ⁅H, (x : L)⁆ (y : L)]
        abel }
  exact D.isNilpotent_of_injective <| (injective_iff_map_eq_zero D).2 fun x hx ↦
    Subtype.ext (hinj x x.property (congrArg Subtype.val hx))

include hspan h0 in
/-- **`𝔞 + 𝔫` is solvable** for a subalgebra `𝔫` normalized by the abelian subspace `𝔞` without
zero weight. -/
theorem isSolvable_supOfLieMem (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) :
    IsSolvable (supOfLieMem 𝔞 𝔫 hab h) :=
  have := isNilpotent_of_disjoint_restrictedRootSpace_zero hspan h h0
  isSolvable_supOfLieMem_of_isSolvable hab h

include hspan h h0 in
/-- **A subalgebra normalized by `𝔞` without zero weight acts nilpotently** in every
finite-dimensional representation of `L`: it is contained in the derived algebra of the solvable
algebra `𝔞 + 𝔫`. -/
theorem isNilpotent_toEnd_of_disjoint_restrictedRootSpace_zero
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] {x : L} (hx : x ∈ 𝔫) :
    _root_.IsNilpotent (LieModule.toEnd K L V x) := by
  obtain ⟨H, hH, hinj⟩ := exists_mem_forall_lie_eq_zero_imp hspan h0
  -- `ad H` is injective on `𝔫`, hence surjective
  obtain ⟨⟨y, hy⟩, hyx⟩ := LinearMap.surjective_of_injective
    (f := (ad K L H).restrict (p := 𝔫.toSubmodule) (q := 𝔫.toSubmodule) (h H hH))
    ((injective_iff_map_eq_zero _).2 fun z hz ↦
      Subtype.ext (hinj z z.property (congrArg Subtype.val hz))) ⟨x, hx⟩
  have hyx : ⁅H, y⁆ = x := congrArg Subtype.val hyx
  set 𝔰 := supOfLieMem 𝔞 𝔫 hab h
  have : IsSolvable 𝔰 := isSolvable_supOfLieMem hspan h h0 hab
  let H' : 𝔰 := ⟨H, (mem_supOfLieMem hab h).2 (Submodule.mem_sup_left hH)⟩
  let y' : 𝔰 := ⟨y, (mem_supOfLieMem hab h).2 (Submodule.mem_sup_right hy)⟩
  have hmem : ⁅H', y'⁆ ∈ ⁅(⊤ : LieIdeal K 𝔰), (⊤ : LieIdeal K 𝔰)⁆ :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have := LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable ⊤ V hmem
  rw [← hyx]
  exact this

end Field

end LieSubalgebra

namespace LieEquiv.IsMaximalAbelianInP

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}
  {𝔞 𝔫 : Submodule R L}

/-- **A complement of `𝔨 + 𝔞` has no zero weight.** If `𝔞` is maximal abelian in `𝔭`, then
`𝔤_0 = 𝔪 + 𝔞 ⊆ 𝔨 + 𝔞`, so a subspace meeting `𝔨 + 𝔞` trivially meets `𝔤_0` trivially. -/
theorem disjoint_restrictedRootSpace_zero_of_disjoint (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    (h : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫) :
    Disjoint (𝔞.restrictedRootSpace 0) 𝔫 :=
  h.mono_left <| (h𝔞.restrictedRootSpace_zero_eq_sup h2 hθ).trans_le <|
    sup_le_sup_right inf_le_right _

end LieEquiv.IsMaximalAbelianInP

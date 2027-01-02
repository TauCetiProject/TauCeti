/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Independent families of submodules, traces and kernels

The traces `(I i).comap S.subtype` of an independent family of submodules `I` on a submodule `S`
are independent (`iSupIndep.comap_subtype`). If a linear map carries each member of a spanning
family into the corresponding member of an independent family, then its kernel is spanned by its
intersections with the members of the source family, `LinearMap.ker_eq_iSup_inf_of_map_le`
(for the part of the kernel in the span, `LinearMap.ker_inf_iSup_eq_iSup_inf_of_map_le`).
The images of a family of submodules under a semilinear map are independent exactly when the family
is independent modulo the kernel, `LinearMap.iSupIndep_map_iff`; the family itself need not be
independent. In particular, `iSupIndep.map_of_ker_inf_iSup_le` shows that a semilinear map preserves
independence when the part of its kernel in the span is spanned by its intersections with the
summands.
-/

public section

/-- The traces of an independent family of submodules on a submodule `S` are independent. -/
theorem iSupIndep.comap_subtype {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} {I : ι → Submodule R M} (hI : iSupIndep I) :
    iSupIndep fun i ↦ (I i).comap S.subtype := by
  let e : Submodule R S ≃o Set.Iic S := S.mapIic
  rw [← iSupIndep_map_orderIso_iff e]
  have he : (e ∘ fun i ↦ (I i).comap S.subtype) = fun i ↦
      ⟨I i ⊓ S, Set.mem_Iic.mpr inf_le_right⟩ := by
    funext i
    apply Subtype.ext
    simp only [Function.comp_apply, e, Submodule.coe_mapIic_apply, Submodule.map_comap_subtype]
    rw [inf_comm]
  rw [he]
  exact iSupIndep.of_coe_Iic_comp (hI.mono fun _ ↦ inf_le_left)

namespace LinearMap

variable {R R₂ ι M N : Type*} [Semiring R] [Ring R₂] {σ : R →+* R₂} [RingHomSurjective σ]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R₂ N]

/-- **The part of the kernel of a map compatible with a decomposition lying in the span is spanned
by its homogeneous parts.**
If the submodules `A' i` are independent and `g` carries `A i` into `A' i`, then the intersection of
the kernel of `g` with the span of the `A i` is the supremum of its intersections with the `A i`. -/
theorem ker_inf_iSup_eq_iSup_inf_of_map_le (g : M →ₛₗ[σ] N) {A : ι → Submodule R M}
    {A' : ι → Submodule R₂ N} (hA' : iSupIndep A') (hg : ∀ i, (A i).map g ≤ A' i) :
    ker g ⊓ (⨆ i, A i) = ⨆ i, ker g ⊓ A i := by
  classical
  refine le_antisymm (fun x ⟨hx, hxA⟩ ↦ ?_) (iSup_le fun i ↦ inf_le_inf_left _ (le_iSup A i))
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp A x).1 hxA
  have hsum : ∑ i ∈ c.support, g (c i) = 0 := by
    rw [← map_sum]
    simpa [Finsupp.sum] using hx
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero A').1 hA' c.support
    (fun i ↦ g (c i)) (fun i _ ↦ hg i ⟨c i, hc i, rfl⟩) hsum
  simp only [Finsupp.sum]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.mem_iSup_of_mem i ⟨mem_ker.2 (hzero i hi), hc i⟩

/-- **The kernel of a map compatible with a decomposition is spanned by its homogeneous parts.**
If the submodules `A i` span the source, the submodules `A' i` are independent, and `g` carries
`A i` into `A' i`, then the kernel of `g` is the supremum of its intersections with the `A i`.

The hypothesis on the source is only that its family spans; independence there is not used, and
an internal direct sum supplies it through `DirectSum.IsInternal.submodule_iSup_eq_top`. -/
theorem ker_eq_iSup_inf_of_map_le (g : M →ₛₗ[σ] N) {A : ι → Submodule R M}
    {A' : ι → Submodule R₂ N} (hA : ⨆ i, A i = ⊤) (hA' : iSupIndep A')
    (hg : ∀ i, (A i).map g ≤ A' i) :
    ker g = ⨆ i, ker g ⊓ A i := by
  simpa [hA] using ker_inf_iSup_eq_iSup_inf_of_map_le g hA' hg

/-- **Independence modulo the kernel.** The images of the submodules `A i` under a semilinear map
`g` are independent exactly when the `A i` are independent modulo the kernel of `g`: whenever a
finite sum of elements `x i ∈ A i` lies in the kernel, so does every `x i`. -/
theorem iSupIndep_map_iff (g : M →ₛₗ[σ] N) {A : ι → Submodule R M} :
    (iSupIndep fun i ↦ (A i).map g) ↔ ∀ (s : Finset ι) (x : ι → M), (∀ i ∈ s, x i ∈ A i) →
      ∑ i ∈ s, x i ∈ ker g → ∀ i ∈ s, x i ∈ ker g := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  refine ⟨fun h s x hx h0 i hi ↦ ?_, fun h s v hv h0 i hi ↦ ?_⟩
  · exact h s (fun i ↦ g (x i)) (fun i hi ↦ Submodule.mem_map_of_mem (hx i hi))
      (by rwa [← map_sum]) i hi
  · choose! x hx hxv using hv
    rw [← hxv i hi]
    refine h s x hx ?_ i hi
    rw [mem_ker, map_sum, ← h0]
    exact Finset.sum_congr rfl hxv

end LinearMap

/-- A semilinear map preserves independence of a family of submodules if the part of its kernel
in their span is spanned by its intersections with the family. In particular, a quotient by a
homogeneous submodule preserves independence.

The group hypothesis on the source is essential: for semimodules, even a map with zero kernel can
identify independent summands. -/
theorem iSupIndep.map_of_ker_inf_iSup_le {R R₂ ι M N : Type*} [Ring R] [Ring R₂]
    {σ : R →+* R₂} [RingHomSurjective σ] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R₂ N] {A : ι → Submodule R M} (hA : iSupIndep A) (f : M →ₛₗ[σ] N)
    (hker : LinearMap.ker f ⊓ (⨆ i, A i) ≤ ⨆ i, LinearMap.ker f ⊓ A i) :
    iSupIndep fun i ↦ (A i).map f := by
  classical
  refine (LinearMap.iSupIndep_map_iff f).2 fun s x hx hsum j hj ↦ ?_
  obtain ⟨c, hc, hcx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hker ⟨hsum,
    Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i (hx i hi)⟩)
  -- Extended by zero from `s`, the family `x` has the same sum as `c`, so it agrees with `c`.
  have hxc := (iSupIndep_iff_finsetSum_eq_imp_eq A).1 hA (s ∪ c.support)
    (fun i ↦ if i ∈ s then x i else 0) c
    (fun i _ ↦ ⟨by split_ifs with hi; exacts [hx i hi, zero_mem _], (hc i).2⟩)
    (by
      rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left, ← hcx]
      exact Finset.sum_subset Finset.subset_union_right (by simp))
    j (Finset.mem_union_left _ hj)
  rw [ite_eq_left hj] at hxc
  exact hxc ▸ (hc j).1

/-- Multiplication by an ideal preserves decomposition into homogeneous pieces. -/
theorem Ideal.smul_le_iSup_inf_of_le_iSup_inf {R M ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (I : Ideal R) {L : Submodule R M} {Q : ι → Submodule R M}
    (hL : L ≤ ⨆ i, L ⊓ Q i) : I • L ≤ ⨆ i, I • L ⊓ Q i := by
  refine (Submodule.smul_mono le_rfl hL).trans ?_
  rw [Submodule.smul_iSup]
  exact iSup_mono fun μ => le_inf (Submodule.smul_mono le_rfl inf_le_left)
    (Submodule.smul_le_right.trans inf_le_right)

/-- If `L` is homogeneous, a nonzero class modulo `I • L` has at most one homogeneous degree. -/
theorem iSupIndep.index_eq_of_sub_mem_smul {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {Q : ι → Submodule R M} (hQ : iSupIndep Q) {L : Submodule R M} {I : Ideal R}
    (hL : L ≤ ⨆ i, L ⊓ Q i) {i j : ι} {x y : M} (hx : x ∈ Q i) (hy : y ∈ Q j)
    (hxy : x - y ∈ I • L) (hxL : x ∉ I • L) : i = j := by
  by_contra hne
  have hind := hQ.map_of_ker_inf_iSup_le (I • L).mkQ (by
    rw [Submodule.ker_mkQ]
    exact inf_le_left.trans (Ideal.smul_le_iSup_inf_of_le_iSup_inf I hL))
  have hmk : (I • L).mkQ x = (I • L).mkQ y := by
    simpa only [Submodule.mkQ_apply] using (Submodule.Quotient.eq _).mpr hxy
  have h0 := Submodule.disjoint_def.mp (hind.pairwiseDisjoint hne) _
    (Submodule.mem_map_of_mem hx) (hmk ▸ Submodule.mem_map_of_mem hy)
  exact hxL (by simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h0)

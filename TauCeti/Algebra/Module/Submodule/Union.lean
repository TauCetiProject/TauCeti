/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Nakayama

/-!
# Avoiding finite families of submodules

A vector space over an infinite field is not a finite union of proper subspaces
(`Submodule.exists_forall_notMem_of_forall_ne_top`). This file proves the same for any module
over a local ring whose residue field is infinite, and, over any commutative ring, for proper
submodules each containing `𝔪 M` for a maximal ideal `𝔪` with infinite residue field. This is
the general-position input for choosing elements of a module that avoid finitely many proper
submodules at once, for instance elements whose images form bases of finitely many fibres
simultaneously.

The file also shows, by B. H. Neumann's coset-cover lemma, that finitely many nonzero additive maps
from a group to torsion-free groups are simultaneously nonzero at some element. Hence the range of a
spanning additive map into a characteristic-zero vector space contains a vector outside finitely
many proper subspaces. This supplies directions in an integral lattice transverse to finitely many
cells.

Over an infinite field `k`, finitely many families `a : σ → M` in a `k`-module, with `σ` finite,
are separated by one linear combination `a ↦ ∑ i, c i • a i` of their coordinates: for each pair
`a ≠ b` the coefficient vectors `c` with `∑ i, c i • (a i - b i) = 0` form a proper subspace of
`σ → k`. For points of `K^σ`, with `K` a field extension of `k`, this is the linear form in the
coordinates that separates finitely many points.

Over any commutative ring, one element avoids finitely many proper submodules `pᵢ` each
containing `𝔪ᵢ M` for a maximal ideal `𝔪ᵢ` with infinite residue field. The `pᵢ` with a given
`𝔪ᵢ = 𝔪` become proper subspaces of the vector space `M / 𝔪 M` over `R / 𝔪`, which some element
avoids, and the Chinese remainder theorem glues elements chosen for the finitely many `𝔪` into
one, congruent to each modulo `𝔪 M`.

The local-ring proof reduces to the field case. Pick `yᵢ ∉ pᵢ` and let `L` be the finitely generated
submodule they span. By Nakayama's lemma, each `pᵢ ∩ L + 𝔪 L` is still a proper submodule of `L`,
so its image in the vector space `L / 𝔪 L` over the residue field is a proper subspace. An element
of `L` whose image avoids these finitely many subspaces avoids every `pᵢ`.

## Main results

* `Submodule.exists_forall_notMem_of_forall_ne_top_of_isLocalRing`: over a local ring with
  infinite residue field, a module is not the union of finitely many proper submodules.
* `Submodule.exists_forall_notMem_of_smul_top_le`: an element avoids finitely many proper
  submodules `pᵢ` as soon as each `pᵢ` contains `𝔪ᵢ M` for a maximal ideal `𝔪ᵢ` with infinite
  residue field.
* `AddMonoidHom.exists_forall_apply_ne_zero`: finitely many nonzero additive homomorphisms into
  torsion-free groups are simultaneously nonzero at some element.
* `AddMonoidHom.exists_forall_apply_notMem_of_span_eq_top`: an additive subgroup spanning a
  vector space in characteristic zero contains one vector outside a finite family of proper
  subspaces. This supplies a transverse direction in an integral lattice.
* `Set.Finite.exists_injOn_apply_of_injective` separates finitely many linear forms by
  evaluation when their indexing monoid has injective positive multiples and embeds
  additively into the dual.
* `Set.Finite.exists_injOn_sum_smul`: over an infinite field, a linear combination of the
  coordinates is injective on a given finite set of families `σ → M`.

The specialization `AddMonoidHom.exists_forall_apply_notMem_of_span_eq_top` of B. H. Neumann's
coset-cover lemma is adapted from
`Mei/Algebra/Module/Submodule/Union.lean` in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original author and copyright: Codex and Mei contributors, respectively.
-/

public section

open IsLocalRing

namespace Submodule

variable {ι R M : Type*} [CommRing R] [IsLocalRing R] [Infinite (ResidueField R)]
  [AddCommGroup M] [Module R M] [Finite ι]

/-- **A module over a local ring with infinite residue field is not a finite union of proper
submodules.** If `pᵢ` are finitely many proper submodules of `M`, some element of `M` lies in
none of them. -/
theorem exists_forall_notMem_of_forall_ne_top_of_isLocalRing (p : ι → Submodule R M)
    (h : ∀ i, p i ≠ ⊤) : ∃ x, ∀ i, x ∉ p i := by
  -- the finitely generated submodule `L` spanned by chosen elements `yᵢ ∉ pᵢ`
  choose y hy using fun i ↦ (exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (h i)))
  set L := span R (Set.range y)
  have hL : (⊤ : Submodule R L).FG := by
    have : Module.Finite R L := Module.Finite.span_of_finite R (Set.finite_range y)
    exact Module.finite_def.mp this
  -- the image of `pᵢ ∩ L` in the vector space `L / 𝔪 L` over the residue field
  set I := maximalIdeal R
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  set N := I • (⊤ : Submodule R L)
  have : Infinite (R ⧸ I) := ‹Infinite (ResidueField R)›
  let q (i : ι) : Submodule (R ⧸ I) (L ⧸ N) := span (R ⧸ I) (N.mkQ '' (p i).comap L.subtype)
  have hq (i : ι) : q i ≠ ⊤ := by
    intro hqi
    -- otherwise `pᵢ ∩ L + 𝔪 L = L`, so `yᵢ ∈ pᵢ` by Nakayama's lemma
    have hspan : (q i).restrictScalars R = span R (N.mkQ '' (p i).comap L.subtype) :=
      restrictScalars_span R (R ⧸ I) Ideal.Quotient.mk_surjective _
    rw [hqi, restrictScalars_top, span_image, span_eq] at hspan
    have hle : ⊤ ≤ (p i).comap L.subtype ⊔ I • ⊤ := by
      rw [sup_comm, ← comap_map_mkQ, ← hspan, comap_top]
    have hjac : I ≤ Ring.jacobson R := (ringJacobson_eq_maximalIdeal R).ge
    exact (hy i).2 (Submodule.le_of_le_smul_of_le_jacobson hL hjac hle
      (mem_top : (⟨y i, subset_span ⟨i, rfl⟩⟩ : L) ∈ ⊤))
  obtain ⟨x, hx⟩ := exists_forall_notMem_of_forall_ne_top q hq
  obtain ⟨x, rfl⟩ := N.mkQ_surjective x
  exact ⟨x, fun i hxi ↦ hx i (subset_span ⟨x, hxi, rfl⟩)⟩

end Submodule

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

/-- **Avoiding finitely many submodules containing `𝔪 M`.** Let `pᵢ` be finitely many proper
submodules of `M`, each containing `Iᵢ • M` for a maximal ideal `Iᵢ` with infinite residue field.
Then some element of `M` lies in none of them. No finiteness is asked of `M`, nor of the set of
maximal ideals of `R`. -/
theorem exists_forall_notMem_of_smul_top_le (p : ι → Submodule R M) (I : ι → Ideal R)
    [∀ i, (I i).IsMaximal] [∀ i, Infinite (R ⧸ I i)] (hI : ∀ i, I i • (⊤ : Submodule R M) ≤ p i)
    (hp : ∀ i, p i ≠ ⊤) : ∃ x, ∀ i, x ∉ p i := by
  classical
  -- for each `j`, an element avoiding the `pᵢ` with `Iᵢ = Iⱼ`, from the vector space `M / Iⱼ M`
  have hy (j : ι) : ∃ y : M, ∀ i, I i = I j → y ∉ p i := by
    let _ : Field (R ⧸ I j) := Ideal.Quotient.field (I j)
    set N := I j • (⊤ : Submodule R M)
    let q (i : {i // I i = I j}) : Submodule (R ⧸ I j) (M ⧸ N) := span (R ⧸ I j) (N.mkQ '' p i)
    have hq (i : {i // I i = I j}) : q i ≠ ⊤ := by
      intro hqi
      -- otherwise the image of `pᵢ` in `M / Iⱼ M` is everything, and `pᵢ` contains `Iⱼ M`
      have hspan : (q i).restrictScalars R = span R (N.mkQ '' p i) :=
        restrictScalars_span R (R ⧸ I j) Ideal.Quotient.mk_surjective _
      rw [hqi, restrictScalars_top, span_image, span_eq] at hspan
      have hN : N ≤ p i := by
        have := hI i
        rwa [i.property] at this
      refine hp i (eq_top_iff.2 fun x _ ↦ ?_)
      obtain ⟨y, hy, hyx⟩ := mem_map.1 (hspan ▸ mem_top : N.mkQ x ∈ (p i).map N.mkQ)
      have hxy : y - x ∈ N := (Submodule.Quotient.eq N).1 hyx
      simpa using sub_mem hy (hN hxy)
    obtain ⟨y, hy⟩ := exists_forall_notMem_of_forall_ne_top q hq
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    exact ⟨y, fun i hi hyi ↦ hy ⟨i, hi⟩ (subset_span ⟨y, hyi, rfl⟩)⟩
  choose y hy using hy
  -- glue the `y j` along the distinct ideals of the family by the Chinese remainder theorem
  have hcop : Pairwise (Function.onFun IsCoprime fun J : Set.range I ↦ (J : Ideal R)) := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hij
    exact Ideal.isCoprime_of_isMaximal fun h ↦ hij (Subtype.ext h)
  have : Fintype (Set.range I) := Fintype.ofFinite _
  choose e he using fun J : Set.range I ↦ Ideal.exists_forall_sub_mem_ideal hcop (Pi.single J 1)
  refine ⟨∑ J : Set.range I, e J • y J.property.choose, fun i hi ↦ ?_⟩
  set J : Set.range I := ⟨I i, i, rfl⟩
  -- the glued element is congruent to `y` of a representative of `Iᵢ` modulo `Iᵢ M`
  have hsub : ∑ J' : Set.range I, e J' • y J'.property.choose - y J.property.choose ∈
      I i • (⊤ : Submodule R M) := by
    have hsum : ∑ J' : Set.range I, e J' • y J'.property.choose - y J.property.choose =
        ∑ J' : Set.range I, (e J' - Pi.single (M := fun _ ↦ R) J' 1 J) • y J'.property.choose := by
      simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]
    rw [hsum]
    exact sum_mem fun J' _ ↦ smul_mem_smul (he J' J) mem_top
  refine hy J.property.choose i J.property.choose_spec.symm ?_
  simpa using sub_mem hi (hI i hsub)

end Submodule

noncomputable section

namespace AddMonoidHom

variable {N K V ι : Type*} [AddCommGroup N] [DivisionRing K] [CharZero K]
  [AddCommGroup V] [Module K V]

/-- A finite family of nonzero additive homomorphisms into torsion-free groups has a common point
at which none vanishes. The targets may vary with the index. -/
theorem exists_forall_apply_ne_zero [Finite ι] {A : ι → Type*} [∀ j, AddCommGroup (A j)]
    [∀ j, HasUniqueDiv (A j)] (f : ∀ j, N →+ A j) (hf : ∀ j, f j ≠ 0) :
    ∃ n, ∀ j, f j n ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let q (j : ι) := LinearMap.ker (f j).toIntLinearMap
  by_contra! hcover
  have hq : ⋃ j ∈ Finset.univ, (q j : Set N) = Set.univ := by
    ext n
    simpa [q] using hcover n
  obtain ⟨j, _, hj⟩ := Submodule.exists_finiteIndex_of_cover hq
  refine hf j (AddMonoidHom.ext fun n ↦ ?_)
  obtain ⟨a, ha, _, han⟩ :=
    (q j).toAddSubgroup.exists_nsmul_mem_of_index_ne_zero hj.index_ne_zero n
  have ham : a • f j n = 0 := by
    simpa only [q, AddSubgroup.mem_carrier, Submodule.mem_toAddSubgroup, LinearMap.mem_ker,
      AddMonoidHom.coe_toIntLinearMap, map_nsmul] using han
  exact nsmul_right_injective ha.ne' (ham.trans (nsmul_zero a).symm)

/-- A spanning additive subgroup of a vector space in characteristic zero contains
a vector outside any finite family of proper subspaces. The additive homomorphism
need not be injective, and the vector space need not be finite-dimensional. -/
theorem exists_forall_apply_notMem_of_span_eq_top (i : N →+ V)
    (hi : Submodule.span K (Set.range i) = ⊤) [Finite ι]
    (p : ι → Submodule K V) (hp : ∀ j, p j ≠ ⊤) :
    ∃ n : N, ∀ j, i n ∉ p j := by
  have (j : ι) : HasUniqueDiv (V ⧸ p j) := .of_isTorsionFree K _
  obtain ⟨n, hn⟩ := exists_forall_apply_ne_zero
    (fun j ↦ (p j).mkQ.toAddMonoidHom.comp i) fun j hj ↦ hp j <| top_unique <| by
      rw [← hi, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun hj n)
  exact ⟨n, fun j hj ↦ hn j ((Submodule.Quotient.mk_eq_zero _).mpr hj)⟩

end AddMonoidHom

end

namespace Set.Finite

/-- Suppose the linear form `ev x` depends additively and injectively on the index `x`,
and multiplication by every positive integer is injective on the indexing monoid.
Then a single vector distinguishes the forms in any finite subfamily.
The coefficient ring may have torsion. -/
theorem exists_injOn_apply_of_injective {X V B : Type*} [AddMonoid X] [HasUniqueDiv X]
    [Ring B] [AddCommMonoid V] [Module B V] {s : Set X} (hs : s.Finite)
    (ev : X →+ Module.Dual B V) (he : Function.Injective ev) :
    ∃ v : V, s.InjOn fun x ↦ ev x v := by
  classical
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup B
  let P := {p : s × s // p.1 ≠ p.2}
  let H (p : P) := LinearMap.ker (ev p.val.1 - ev p.val.2)
  let := hs.to_subtype
  let := Fintype.ofFinite P
  by_contra h
  -- If every vector identifies two of the forms, the kernels of the pairwise differences
  -- cover the module. By Neumann's lemma one of these kernels has finite index.
  have hcover : ⋃ p ∈ Finset.univ, SetLike.coe (H p) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro d
    have hd := not_exists.mp h d
    unfold Set.InjOn at hd
    push Not at hd
    obtain ⟨x, hx, y, hy, he, hne⟩ := hd
    let p : P := ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hne (congrArg Subtype.val h)⟩
    refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, LinearMap.mem_ker.mpr ?_⟩
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact he
  obtain ⟨p, -, hp⟩ := Submodule.exists_finiteIndex_of_cover hcover
  -- Its index annihilates the difference, which is impossible by injectivity.
  let L := (H p).toAddSubgroup
  apply p.prop
  apply Subtype.ext
  apply nsmul_right_injective hp.index_ne_zero
  apply he
  rw [map_nsmul, map_nsmul]
  apply LinearMap.ext
  intro d
  have hd : L.index • d ∈ H p := L.nsmul_index_mem d
  dsimp only [H] at hd
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, map_nsmul, map_nsmul] at hd
  simpa only [LinearMap.smul_apply] using hd

variable {σ k M : Type*} [Fintype σ] [Field k] [Infinite k] [AddCommGroup M] [Module k M]

/-- Over an infinite field `k`, finitely many families `a : σ → M` in a `k`-module, with `σ`
finite, are separated by a single linear combination `a ↦ ∑ i, c i • a i` of their
coordinates. -/
theorem exists_injOn_sum_smul {S : Set (σ → M)} (hS : S.Finite) :
    ∃ c : σ → k, S.InjOn fun a ↦ ∑ i, c i • a i := by
  classical
  have : Finite S := hS.to_subtype
  -- The coefficient vectors that fail to separate the pair `p`.
  let L : {p : S × S // p.1 ≠ p.2} → (σ → k) →ₗ[k] M := fun p ↦
    Fintype.linearCombination k (p.val.1 : σ → M) - Fintype.linearCombination k (p.val.2 : σ → M)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p ↦ LinearMap.ker (L p)) fun ⟨⟨a, b⟩, hab⟩ htop ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hab)
      have hmem : Pi.single i 1 ∈ LinearMap.ker (L ⟨⟨a, b⟩, hab⟩) := htop ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, L, LinearMap.sub_apply, sub_eq_zero,
        Fintype.linearCombination_apply_single, one_smul] at hmem
      exact hi hmem
  refine ⟨c, fun a ha b hb hab ↦ by_contra fun hne ↦ hc ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, by simpa⟩ ?_⟩
  simpa only [LinearMap.mem_ker, L, LinearMap.sub_apply, sub_eq_zero,
    Fintype.linearCombination_apply] using hab

end Set.Finite

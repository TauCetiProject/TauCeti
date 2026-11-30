/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.RingTheory.Finiteness.Cardinality
public import TauCeti.RingTheory.Finiteness.LocallyFinite

/-!
# Modules that are unions of finite submodules

A module `M` over a semiring `R` is *locally finite* as a set (`TauCeti.IsLocallyFinite R M`) when
every element generates a cyclic `R`-submodule `R ∙ x` that is finite as a set. Equivalently,
`M` is the supremum (and directed union) of its finite `R`-submodules
(`TauCeti.isLocallyFinite_iff_iSup_eq_top`), or every finitely generated submodule of `M` is finite
(`TauCeti.IsLocallyFinite.finite_of_fg`).

Every finite module and every module over a finite ring is locally finite, as is any
`TauCeti.IsLocallyFiniteModule k R M` over a finite base ring `k`
(`TauCeti.IsLocallyFiniteModule.toIsLocallyFinite`).
The property passes to submodules, quotients, injective preimages, surjective images, products,
direct sums, sums of families of locally finite submodules, and restriction of scalars along any
ring homomorphism.

## Main definitions

* `TauCeti.IsLocallyFinite R M`: every cyclic `R`-submodule of `M` is finite as a set.

## Main results

* `TauCeti.IsLocallyFinite.finite_of_fg`: every finitely generated submodule of a locally finite
  module is finite.
* `TauCeti.isLocallyFinite_iff_iSup_eq_top`: `M` is locally finite iff it is the supremum of its
  finite `R`-submodules.
* `TauCeti.isLocallyFinite_iff_exists_iSup_eq_top`: `M` is locally finite iff it is the supremum of
  some family of finite `R`-submodules.
* `TauCeti.IsLocallyFiniteModule.toIsLocallyFinite`: over a finite base ring `k`, finite-over-`k`
  local finiteness implies set-local finiteness.
-/

public section

namespace TauCeti

open Submodule

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-module `M` is locally finite (as a set) when every cyclic `R`-submodule `R ∙ x` is
finite as a set. Equivalently, `M` is the union of its finite `R`-submodules. -/
@[mk_iff]
class IsLocallyFinite : Prop where
  finite_span_singleton (x : M) : Finite (Submodule.span R {x})

variable {R M}

private lemma finite_sup_submodule {P Q : Submodule R M} [Finite P] [Finite Q] :
    Finite ↥(P ⊔ Q) := by
  let f : P × Q → M := fun pq ↦ pq.1.val + pq.2.val
  have hrange : (P ⊔ Q : Submodule R M).carrier ⊆ Set.range f := by
    intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
  exact Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range f) hrange)

namespace IsLocallyFinite

/-- Every finite module is locally finite. -/
instance of_finite [Finite M] : IsLocallyFinite R M where
  finite_span_singleton _ := inferInstance

/-- Every module over a finite semiring is locally finite. -/
instance of_finite_ring [Finite R] : IsLocallyFinite R M where
  finite_span_singleton x := by
    refine Finite.of_surjective (fun r : R ↦
        (⟨r • x, Submodule.smul_mem _ r (Submodule.mem_span_singleton_self x)⟩ :
          Submodule.span R {x})) fun y ↦ ?_
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp y.property
    exact ⟨r, Subtype.ext hr⟩

/-- Any finite subset of a locally finite module spans a finite submodule. -/
theorem finite_span [IsLocallyFinite R M] (s : Finset M) :
    Finite (Submodule.span R (s : Set M)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Submodule.span_empty]
    infer_instance
  | @insert x s _ ih =>
    have : Finite (Submodule.span R {x}) := finite_span_singleton x
    rw [Finset.coe_insert, Set.insert_eq, Submodule.span_union]
    exact finite_sup_submodule

/-- Every finitely generated submodule of a locally finite module is finite. -/
theorem finite_of_fg [IsLocallyFinite R M] {N : Submodule R M} (hN : N.FG) : Finite N := by
  obtain ⟨s, rfl⟩ := hN
  exact finite_span s

/-- A locally finite module is the supremum of its finite `R`-submodules. -/
theorem iSup_eq_top [IsLocallyFinite R M] :
    ⨆ (N : Submodule R M) (_ : Finite N), N = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have : Finite (Submodule.span R {x}) := finite_span_singleton x
  exact mem_iSup_of_mem (Submodule.span R {x}) <|
    mem_iSup_of_mem this (Submodule.mem_span_singleton_self x)

private lemma finite_biSup_submodule {ι : Type*} (N : ι → Submodule R M) (hN : ∀ i, Finite (N i))
    (s : Finset ι) : Finite ↥(⨆ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    infer_instance
  | @insert i s _ ih =>
    rw [Finset.iSup_insert]
    exact @finite_sup_submodule _ _ _ _ _ _ _ (hN i) ih

/-- A module that is the supremum of a family of finite submodules is locally finite. -/
theorem of_iSup_eq_top {ι : Type*} {N : ι → Submodule R M} (hN : ∀ i, Finite (N i))
    (htop : ⨆ i, N i = ⊤) : IsLocallyFinite R M := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp
    (htop ▸ Submodule.mem_top : x ∈ ⨆ i, N i)
  have hfin : Finite ↥(⨆ i ∈ s, N i) := finite_biSup_submodule N hN s
  have hle : Submodule.span R {x} ≤ ⨆ i ∈ s, N i :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hs
  exact @Finite.of_injective _ _ hfin (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- A module that is the supremum of a family of locally finite submodules is locally finite. -/
theorem of_iSup_isLocallyFinite_eq_top {ι : Type*} {N : ι → Submodule R M}
    (hN : ∀ i, IsLocallyFinite R (N i)) (htop : ⨆ i, N i = ⊤) :
    IsLocallyFinite R M := by
  refine of_iSup_eq_top
    (N := fun p : Σ i, N i ↦ (Submodule.span R {p.2}).map (N p.1).subtype)
    (fun p ↦ ?_) ?_
  · have := (hN p.1).finite_span_singleton p.2
    let f : Submodule.span R {p.2} → M := fun z ↦ (N p.1).subtype z.val
    exact Set.Finite.to_subtype ((Set.finite_range f).subset fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨(⟨z, hz⟩ : Submodule.span R {p.2}), rfl⟩)
  · refine eq_top_iff.mpr ((htop ▸ le_rfl : ⊤ ≤ ⨆ i, N i).trans ?_)
    refine iSup_le fun i x hx ↦ ?_
    exact Submodule.mem_iSup_of_mem ⟨i, ⟨x, hx⟩⟩
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _))

/-- Local finiteness passes along an injective linear map. -/
theorem of_injective {N : Type*} [AddCommMonoid N] [Module R N] [IsLocallyFinite R M]
    (f : N →ₗ[R] M) (hf : Function.Injective f) : IsLocallyFinite R N := by
  refine ⟨fun x ↦ ?_⟩
  have : Finite (Submodule.span R {f x}) := finite_span_singleton (f x)
  have hle : (Submodule.span R {x}).map f ≤ Submodule.span R {f x} := by
    rw [Submodule.map_span, Set.image_singleton]
  exact Finite.of_injective
    (fun y : Submodule.span R {x} ↦
      (⟨f y.val, hle (Submodule.mem_map_of_mem y.property)⟩ : Submodule.span R {f x}))
    fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- A submodule of a locally finite module is locally finite. -/
instance submodule [IsLocallyFinite R M] (N : Submodule R M) : IsLocallyFinite R N :=
  of_injective N.subtype N.injective_subtype

/-- Local finiteness passes along a surjective linear map. -/
theorem of_surjective {N : Type*} [AddCommMonoid N] [Module R N] [IsLocallyFinite R M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsLocallyFinite R N := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  have : Finite (Submodule.span R {x}) := finite_span_singleton x
  have hmap : (Submodule.span R {x}).map f = Submodule.span R {f x} := by
    rw [Submodule.map_span, Set.image_singleton]
  refine Finite.of_surjective (fun z : Submodule.span R {x} ↦
      (⟨f z.val, hmap ▸ Submodule.mem_map_of_mem z.property⟩ : Submodule.span R {f x})) fun w ↦ ?_
  have hw : w.val ∈ (Submodule.span R {x}).map f := hmap.symm ▸ w.property
  obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp hw
  exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩

/-- A quotient of a locally finite module is locally finite. -/
instance quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsLocallyFinite R M]
    (N : Submodule R M) : IsLocallyFinite R (M ⧸ N) :=
  of_surjective N.mkQ N.mkQ_surjective

/-- Local finiteness is invariant under linear equivalence. -/
theorem of_linearEquiv {N : Type*} [AddCommMonoid N] [Module R N] [IsLocallyFinite R M]
    (e : N ≃ₗ[R] M) : IsLocallyFinite R N :=
  of_injective e.toLinearMap e.injective

/-- The product of two locally finite modules is locally finite. -/
instance prod {N : Type*} [AddCommMonoid N] [Module R N]
    [IsLocallyFinite R M] [IsLocallyFinite R N] : IsLocallyFinite R (M × N) := by
  refine ⟨fun p ↦ ?_⟩
  have : Finite (Submodule.span R {p.1}) := finite_span_singleton p.1
  have : Finite (Submodule.span R {p.2}) := finite_span_singleton p.2
  have hle : Submodule.span R {p} ≤ (Submodule.span R {p.1}).prod (Submodule.span R {p.2}) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Submodule.mem_span_singleton_self p.1, Submodule.mem_span_singleton_self p.2⟩
  exact Finite.of_injective
    (fun z : Submodule.span R {p} ↦
      ((⟨z.val.1, (hle z.property).1⟩, ⟨z.val.2, (hle z.property).2⟩) :
        Submodule.span R {p.1} × Submodule.span R {p.2}))
    fun z₁ z₂ h ↦ Subtype.ext <| Prod.ext
      (congrArg (fun u ↦ u.1.val) h) (congrArg (fun u ↦ u.2.val) h)

/-- A direct sum of locally finite modules is locally finite. -/
instance dfinsupp {ι : Type*} (N : ι → Type*) [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    [∀ i, IsLocallyFinite R (N i)] : IsLocallyFinite R (Π₀ i, N i) := by
  classical
  refine of_iSup_eq_top
    (N := fun p : Σ i, N i ↦ (Submodule.span R {p.2}).map (DFinsupp.lsingle p.1))
    (fun p ↦ ?_) ?_
  · have : Finite (Submodule.span R {p.2}) := finite_span_singleton p.2
    exact Finite.of_surjective
      (fun z : Submodule.span R {p.2} ↦
        (⟨DFinsupp.lsingle p.1 z.val, Submodule.mem_map_of_mem z.property⟩ :
          (Submodule.span R {p.2}).map (DFinsupp.lsingle p.1)))
      fun w ↦ by
        obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp w.property
        exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  · refine eq_top_iff.mpr ((DFinsupp.iSup_range_lsingle (R := R) (M := N)).ge.trans ?_)
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_iSup_of_mem ⟨i, y⟩
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self y))

/-- Local finiteness descends along scalar restriction. -/
theorem restrictScalars (A : Type*) [Semiring A] [SMul A R] [Module A M] [IsScalarTower A R M]
    [IsLocallyFinite R M] : IsLocallyFinite A M := by
  refine ⟨fun x ↦ ?_⟩
  have : Finite (Submodule.span R {x}) := finite_span_singleton x
  have hle : Submodule.span A {x} ≤ (Submodule.span R {x}).restrictScalars A :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_span_singleton_self x)
  exact Finite.of_injective
    (fun z : Submodule.span A {x} ↦
      (⟨z.val, hle z.property⟩ : Submodule.span R {x}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- Local finiteness pulls back along a ring homomorphism. -/
theorem compHom {A : Type*} [Semiring A] (f : A →+* R) [IsLocallyFinite R M] :
    @IsLocallyFinite A M _ _ (Module.compHom M f) := by
  refine @IsLocallyFinite.mk A M _ _ (Module.compHom M f) fun x ↦ ?_
  have : Finite (Submodule.span R {x}) := finite_span_singleton x
  let _ : Module A M := Module.compHom M f
  have hle : (Submodule.span A {x} : Set M) ⊆ Submodule.span R {x} := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨f a, rfl⟩
  exact Set.Finite.to_subtype (Set.Finite.subset (Set.toFinite _) hle)

end IsLocallyFinite

/-- A module is locally finite iff it is the supremum of its finite `R`-submodules. -/
theorem isLocallyFinite_iff_iSup_eq_top :
    IsLocallyFinite R M ↔ ⨆ (N : Submodule R M) (_ : Finite N), N = ⊤ :=
  ⟨fun _ ↦ IsLocallyFinite.iSup_eq_top,
    fun h ↦ IsLocallyFinite.of_iSup_eq_top (N := fun p : {N : Submodule R M // Finite N} ↦ p.val)
      (fun p ↦ p.property) (by simpa [iSup_subtype] using h)⟩

/-- A module is locally finite iff it is the supremum of some family of finite `R`-submodules. -/
theorem isLocallyFinite_iff_exists_iSup_eq_top {R : Type*} {M : Type v}
    [Semiring R] [AddCommMonoid M] [Module R M] :
    IsLocallyFinite R M ↔
      ∃ (ι : Type v) (N : ι → Submodule R M), (∀ i, Finite (N i)) ∧ ⨆ i, N i = ⊤ :=
  ⟨fun _ ↦ ⟨M, fun x ↦ Submodule.span R {x}, IsLocallyFinite.finite_span_singleton,
      eq_top_iff.mpr fun x _ ↦ Submodule.mem_iSup_of_mem x (Submodule.mem_span_singleton_self x)⟩,
    fun ⟨_, _, hN, htop⟩ ↦ IsLocallyFinite.of_iSup_eq_top hN htop⟩

/-- Over a finite base ring `k`, every `TauCeti.IsLocallyFiniteModule k A M` is locally finite as
a set. -/
theorem IsLocallyFiniteModule.toIsLocallyFinite {k A M : Type*} [CommRing k] [Finite k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [IsLocallyFiniteModule k A M] : IsLocallyFinite A M where
  finite_span_singleton x := by
    have := IsLocallyFiniteModule.finite_span_singleton (k := k) (A := A) x
    exact Module.finite_of_finite k

end TauCeti

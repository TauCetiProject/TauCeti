/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Finiteness for modules killed by a scalar

If an `S`-module is killed by `f`, its scalar action factors through `S ⧸ (f)`. Thus a finite
`S`-module killed by `f` is finite over a coefficient semiring `A` whenever `S ⧸ (f)` is finite
over `A`. This transfers quotient-finiteness results to modules annihilated by distinguished
power series.

In addition, any finitely generated `S`-torsion module over a commutative semiring is uniformly
annihilated by a single element of `S` (`Module.IsTorsion'.exists_isTorsionBy_of_finite`),
obtained as the product of annihilators of a finite generating set.

Over a ring with finite quotients by nonzero ideals, such as the ring of integers of a number
field, a finitely generated torsion module is killed by a nonzero divisor, hence is a finitely
generated module over a finite ring, so it is a finite set (`Module.IsTorsion.finite`). This
generalizes Mathlib's `Module.finite_of_fg_torsion` over `ℤ`. Conversely, a finite module over an
infinite domain is torsion (`Module.isTorsion_of_finite`), so over an infinite domain with finite
quotients, such as `ℤ` or `𝔽_q⟦X⟧`, a finitely generated module is torsion exactly when it is a
finite set (`Module.isTorsion_iff_finite`).
-/

public section

namespace Module.IsTorsionBy

/-- A finite `S`-module killed by `f` is finite over `S ⧸ (f)`, for the `S ⧸ (f)`-module structure
given by `Module.IsTorsionBySet.module`. -/
theorem finite_quotient {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [Module.Finite S M] {f : S} (h : Module.IsTorsionBy S M f) :
    letI := ((Module.isTorsionBySet_span_singleton_iff f).mpr h).module
    Module.Finite (S ⧸ Ideal.span {f}) M :=
  letI := ((Module.isTorsionBySet_span_singleton_iff f).mpr h).module
  .of_restrictScalars_finite S _ M

/-- A finite `S`-module killed by `f` is finite over `A` if `S ⧸ (f)` is finite over `A`. -/
theorem finite_of_finite_quotient {A S M : Type*} [CommSemiring A] [CommRing S] [Algebra A S]
    [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M] [Module.Finite S M]
    {f : S} (h : Module.IsTorsionBy S M f) [Module.Finite A (S ⧸ Ideal.span {f})] :
    Module.Finite A M := by
  have hM := (Module.isTorsionBySet_span_singleton_iff f).mpr h
  let := hM.module
  have : IsScalarTower A (S ⧸ Ideal.span {f}) M := hM.isScalarTower
  have : Module.Finite (S ⧸ Ideal.span {f}) M := h.finite_quotient
  exact Module.Finite.trans (S ⧸ Ideal.span {f}) M

end Module.IsTorsionBy

namespace Module.IsTorsion'

/-- A finitely generated `S`-torsion module over a commutative semiring is uniformly annihilated by
a single element of `S`, namely the product of annihilators of a finite generating set. -/
theorem exists_isTorsionBy_of_finite {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {S : Submonoid R} [Module.Finite R M] (hM : Module.IsTorsion' M S) :
    ∃ s ∈ S, Module.IsTorsionBy R M s := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := M)
  choose s hs using fun g : G ↦ @hM g.val
  let r : R := ∏ g ∈ G.attach, (s g : R)
  refine ⟨r, S.prod_mem fun g _ ↦ (s g).property, ?_⟩
  rw [Module.isTorsionBy_iff_torsionBy_eq_top, eq_top_iff, ← hG, Submodule.span_le]
  intro x hx
  obtain ⟨c, hc⟩ :=
    Finset.dvd_prod_of_mem (fun g : G ↦ (s g : R)) (Finset.mem_attach G ⟨x, hx⟩)
  have hx0 : (s ⟨x, hx⟩ : R) • x = 0 := hs ⟨x, hx⟩
  have hrx : r • x = 0 := by
    dsimp only [r]
    rw [hc, mul_comm, mul_smul]
    simp [hx0]
  simpa [SetLike.mem_coe, Submodule.mem_torsionBy_iff] using hrx

end Module.IsTorsion'

namespace Module.IsTorsion

/-- **A finitely generated torsion module over a ring with finite quotients is finite.** A nonzero
divisor `d` annihilates the module, which is then a finitely generated module over the finite ring
`R ⧸ (d)`. -/
theorem finite {R M : Type*} [CommRing R] [Ring.HasFiniteQuotients R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hM : Module.IsTorsion R M) : Finite M := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · have := Module.subsingleton R M
    infer_instance
  obtain ⟨d, hd, hd0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  have hdM : Module.IsTorsionBy R M d := fun m => Submodule.mem_annihilator.1 hd m Submodule.mem_top
  have : Finite (R ⧸ Ideal.span {d}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using nonZeroDivisors.ne_zero hd0)
  let := ((Module.isTorsionBySet_span_singleton_iff d).mpr hdM).module
  have : Module.Finite (R ⧸ Ideal.span {d}) M := hdM.finite_quotient
  exact Module.finite_of_finite (R ⧸ Ideal.span {d})

end Module.IsTorsion

namespace Module

/-- **A finite module over an infinite domain is torsion.** For each `m`, the map `r ↦ r • m`
from the infinite ring to the finite module identifies two distinct scalars, and their difference
kills `m`. -/
theorem isTorsion_of_finite {R M : Type*} [CommRing R] [IsDomain R] [Infinite R]
    [AddCommGroup M] [Module R M] [Finite M] : Module.IsTorsion R M := by
  intro m
  obtain ⟨r, s, hrs, h⟩ := Finite.exists_ne_map_eq_of_infinite fun r : R ↦ r • m
  exact ⟨⟨r - s, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hrs)⟩, by
    rw [Submonoid.mk_smul, sub_smul, h, sub_self]⟩

/-- **Finitely generated torsion modules are the finite ones** over an infinite domain with finite
quotients, such as `ℤ` or the power series ring `𝔽_q⟦X⟧` over a finite field. -/
theorem isTorsion_iff_finite {R M : Type*} [CommRing R] [IsDomain R] [Infinite R]
    [Ring.HasFiniteQuotients R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.IsTorsion R M ↔ Finite M :=
  ⟨IsTorsion.finite, fun _ ↦ isTorsion_of_finite⟩

end Module

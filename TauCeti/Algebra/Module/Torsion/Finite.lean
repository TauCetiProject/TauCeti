/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Module.Torsion.ScalarAction
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finiteness for modules killed by a scalar or ideal

If an `S`-module is killed by `f`, its scalar action factors through `S ⧸ (f)`. Thus a finite
`S`-module killed by `f` is finite over a coefficient semiring `A` whenever `S ⧸ (f)` is finite
over `A`. This transfers quotient-finiteness results to modules annihilated by distinguished
power series.

Similarly, if `π : A →+* k` is a surjective ring homomorphism and `M` is an `A`-module annihilated
by `RingHom.ker π`, then `M` is finite over `k` (via `Module.IsTorsionBySet.moduleOfSurjective`)
if and only if it is finite over `A` (`Module.IsTorsionBySet.finite_iff_of_surjective`). When `k`
is a division ring, any such finite `A`-module—and in particular any finitely generated ideal `I`
with `RingHom.ker π * I = ⊥`—admits a finite `k`-basis compatible with the `A`-action
(`Module.IsTorsionBySet.exists_finBasis_of_surjective`, `Ideal.exists_finBasis_of_surjective`).

In addition, any finitely generated `S`-torsion module over a commutative semiring is uniformly
annihilated by a single element of `S` (`Module.IsTorsion'.exists_isTorsionBy_of_finite`),
obtained as the product of annihilators of a finite generating set.

Over a ring with finite quotients by nonzero ideals, such as the ring of integers of a number
field, a finitely generated torsion module is killed by a nonzero divisor, hence is a finitely
generated module over a finite ring, so it is a finite set (`Module.IsTorsion.finite`). This
generalizes Mathlib's `Module.finite_of_fg_torsion` over `ℤ`.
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

namespace Module.IsTorsionBySet

/-- An `A`-module annihilated by `RingHom.ker π` for a surjective ring homomorphism `π : A →+* k`
is finite over `k` if and only if it is finite over `A`. -/
theorem finite_iff_of_surjective {A k M : Type*} [Ring A] [Ring k] [AddCommGroup M]
    [Module A M] {π : A →+* k} (hM : Module.IsTorsionBySet A M (RingHom.ker π))
    (hπ : Function.Surjective π) :
    letI := hM.moduleOfSurjective hπ
    Module.Finite A M ↔ Module.Finite k M :=
  letI := hM.moduleOfSurjective hπ
  have : RingHomSurjective π := ⟨hπ⟩
  (hM.semilinearMapOfSurjective hπ).finite_iff_of_bijective
    (hM.semilinearMapOfSurjective_bijective hπ)

/-- A finite `A`-module annihilated by `RingHom.ker π` for a surjective ring homomorphism
`π : A →+* k` onto a division ring `k` admits a `k`-module structure, a finite `k`-basis, and
scalar compatibility `π a • x = a • x`. -/
theorem exists_finBasis_of_surjective {A k M : Type*} [Ring A] [DivisionRing k] [AddCommGroup M]
    [Module A M] {π : A →+* k} (hM : Module.IsTorsionBySet A M (RingHom.ker π))
    (hπ : Function.Surjective π) [Module.Finite A M] :
    ∃ (_ : Module k M) (n : ℕ) (_ : Module.Basis (Fin n) k M),
      ∀ (a : A) (x : M), π a • x = a • x := by
  let _ := hM.moduleOfSurjective hπ
  have : Module.Finite k M := (hM.finite_iff_of_surjective hπ).mp inferInstance
  exact ⟨inferInstance, _, Module.finBasis k M, hM.moduleOfSurjective_smul hπ⟩

end Module.IsTorsionBySet

namespace Ideal

/-- A finitely generated ideal `I` annihilated on the left by `RingHom.ker π` for a surjective
ring homomorphism `π : A →+* k` onto a division ring `k` admits a `k`-module structure, a finite
`k`-basis, and scalar compatibility `((π a • y : I) : A) = a * y.val`. -/
theorem exists_finBasis_of_surjective {A k : Type*} [Ring A] [DivisionRing k]
    {π : A →+* k} (hπ : Function.Surjective π) {I : Ideal A} (hI : I.FG)
    (hker : RingHom.ker π * I = ⊥) :
    ∃ (_ : Module k I) (n : ℕ) (_ : Module.Basis (Fin n) k I),
      ∀ (a : A) (y : I), ((π a • y : I) : A) = a * y.val := by
  have htor := Ideal.isTorsionBySet_of_mul_eq_bot hker
  have : Module.Finite A I := Module.Finite.iff_fg.mpr hI
  obtain ⟨inst, n, b, hsmul⟩ := htor.exists_finBasis_of_surjective hπ
  exact ⟨inst, n, b, fun a y ↦ congrArg Subtype.val (hsmul a y)⟩

end Ideal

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

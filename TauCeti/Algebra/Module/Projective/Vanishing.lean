/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Projection
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Vanishing of elements of projective modules

An element `s` of a projective `A`-module vanishes if for every nonzero `a : A` there is a prime
`p` avoiding `a` such that `s` vanishes in the localization at `p`
(`Module.Projective.eq_zero_of_forall_ne_zero`). Indeed, a projective module is a direct summand
of a free module, and each coordinate `a` of `s` in that free module is killed by an element
outside every such prime; if `a` were nonzero, choosing the prime to avoid `a` would contradict
primality.

Similarly, base change along a family of `A`-algebras `L i` that jointly detect the vanishing of
elements of `A` jointly detects the vanishing of elements of a projective `A`-module
(`Module.Projective.eq_zero_of_forall_one_tmul_eq_zero`): a nonzero element is nonzero under some
linear form, and the value of that form is the image of the element in `L i ⊗[A] A = L i`. For
instance, specializations at a family of points detect sections of a finite locally free module
as soon as they detect functions.

In the same way, for a family of ideals `S : Set (Ideal R)` of a commutative semiring `R` with
`sInf S = ⊥`, an element of a projective `R`-module vanishes if it lies in `I • ⊤` for every
`I ∈ S`
(`Module.Projective.eq_zero_of_forall_mem_smul_top`), and over a commutative ring a linear map into
a projective `R`-module vanishes if its reduction modulo `I • ⊤` vanishes for every `I ∈ S`
(`Module.Projective.linearMap_eq_zero_of_forall_mkQ_comp_eq_zero`). Katz uses this kind of argument,
for a set of maximal ideals with zero intersection, in the proof of Theorem 5.1 to deduce that a map
vanishes from its vanishing modulo each ideal.

Over a ring `R` with connected spectrum a single base change along a ring map `R → S` to a nonzero
ring suffices to detect the vanishing of a finite projective module, although it need not detect
the vanishing of its elements: such a module has constant rank, so it is faithfully flat unless it
is zero (`Module.FaithfullyFlat.of_preconnectedSpace`). The map can be far from injective, for
instance `ℤ → 𝔽_p`. Consequently base change detects whether an idempotent endomorphism of a finite
projective module vanishes (`LinearMap.IsIdempotentElem.eq_zero_of_baseChange_eq_zero`), and
whether a direct summand is contained in another one that is stable under the projection
(`LinearMap.IsIdempotentElem.range_le_of_baseChange_le`).

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), proof of Theorem 5.1, (5.1.2.1).
-/

public section

/-- An element `s` of a projective `A`-module vanishes if for every nonzero `a : A` there is a
prime `p` with `a ∉ p` such that `s` is killed by some element outside `p`, that is, `s` vanishes
in the localization at `p`. -/
theorem Module.Projective.eq_zero_of_forall_ne_zero {A P : Type*} [CommRing A] [AddCommGroup P]
    [Module A P] [Module.Projective A P] {s : P}
    (h : ∀ a : A, a ≠ 0 → ∃ p : Ideal A, p.IsPrime ∧ a ∉ p ∧ ∃ u ∉ p, u • s = 0) : s = 0 := by
  obtain ⟨f, hf⟩ := Module.projective_def'.mp ‹_›
  suffices hs : f s = 0 by simpa [hs] using (LinearMap.congr_fun hf s).symm
  ext i
  by_contra hi
  obtain ⟨p, hp, hap, u, hu, hus⟩ := h _ hi
  have hui : u * f s i = 0 := by simpa using congr(f $hus i)
  exact (hp.mem_or_mem (hui ▸ p.zero_mem)).elim hu hap

/-- Let `L i` be a family of `A`-algebras whose structure maps jointly detect the vanishing of
elements of `A`. Then an element `s` of a projective `A`-module vanishes as soon as its image
`1 ⊗ s` in every base change `L i ⊗[A] P` vanishes. -/
theorem Module.Projective.eq_zero_of_forall_one_tmul_eq_zero {A P ι : Type*} [CommSemiring A]
    [AddCommMonoid P] [Module A P] [Module.Projective A P] {L : ι → Type*}
    [∀ i, Semiring (L i)] [alg : ∀ i, Algebra A (L i)]
    (hL : ∀ a : A, (∀ i, algebraMap A (L i) a = 0) → a = 0) {s : P}
    (hs : ∀ i, (1 : L i) ⊗ₜ[A] s = 0) : s = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero A hne
  refine hφ (hL _ fun i ↦ ?_)
  -- Apply `φ` to the second factor and identify `L i ⊗[A] A` with `L i`.
  simpa [Algebra.algebraMap_eq_smul_one] using
    congr(TensorProduct.rid A (L i) (φ.lTensor (L i) $(hs i)))

/-- **Vanishing modulo ideals with zero intersection, for elements of a projective module.** If
`S : Set (Ideal R)` satisfies `sInf S = ⊥` and `x ∈ I • ⊤` for all `I ∈ S`, then `x = 0`. -/
theorem Module.Projective.eq_zero_of_forall_mem_smul_top {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.Projective R M] {S : Set (Ideal R)} (hS : sInf S = ⊥)
    {x : M} (hx : ∀ I ∈ S, x ∈ I • (⊤ : Submodule R M)) : x = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R hne
  have hmem : φ x ∈ sInf S :=
    Submodule.mem_sInf.mpr fun I hI ↦ φ.apply_mem_of_mem_smul_top (hx I hI)
  rw [hS, Submodule.mem_bot] at hmem
  exact hφ hmem

/-- **Vanishing modulo ideals with zero intersection, for linear maps into a projective module.** If
`sInf S = ⊥` and a linear map `f : N →ₗ[R] M` into a projective `R`-module vanishes modulo `I • ⊤`
for all `I ∈ S`, then `f = 0`. -/
theorem Module.Projective.linearMap_eq_zero_of_forall_mkQ_comp_eq_zero {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Projective R M] [AddCommMonoid N] [Module R N]
    {S : Set (Ideal R)} (hS : sInf S = ⊥) {f : N →ₗ[R] M}
    (hf : ∀ I ∈ S, (I • (⊤ : Submodule R M)).mkQ.comp f = 0) : f = 0 :=
  LinearMap.ext fun y ↦ eq_zero_of_forall_mem_smul_top hS fun I hI ↦
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun (hf I hI) y)

section ConnectedBase

open scoped TensorProduct

variable {R M : Type*} [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] [AddCommGroup M]
  [Module R M]

/-- **Over a ring with connected spectrum, a nonzero finitely presented flat module is faithfully
flat**: its rank is constant, so none of its fibres vanishes. -/
theorem Module.FaithfullyFlat.of_preconnectedSpace [Module.FinitePresentation R M]
    [Module.Flat R M] [Nontrivial M] : Module.FaithfullyFlat R M where
  submodule_ne_top m _ h := by
    have : Subsingleton ((R ⧸ m) ⊗[R] M) :=
      (TensorProduct.quotTensorEquivQuotSMul M m).toEquiv.subsingleton_congr.mpr
        (Submodule.Quotient.subsingleton_iff.mpr h)
    have : Subsingleton (m.Fiber M) :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ m) (R ⧸ m) m.ResidueField
        M).symm.toEquiv.subsingleton
    exact not_subsingleton M (m.subsingleton_of_subsingleton_fiber this)

/-- Over a ring with connected spectrum, the tensor product of a finitely presented flat module
with a nonzero module vanishes only if the flat module does. -/
theorem Module.subsingleton_tensorProduct_iff_of_preconnectedSpace (N : Type*) [AddCommGroup N]
    [Module R N] [Nontrivial N] [Module.FinitePresentation R M] [Module.Flat R M] :
    Subsingleton (N ⊗[R] M) ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hM
  have := not_subsingleton_iff_nontrivial.mp hM
  have := Module.FaithfullyFlat.of_preconnectedSpace (R := R) (M := M)
  exact not_subsingleton (N ⊗[R] M) h

namespace LinearMap.IsIdempotentElem

variable {S : Type*} [Ring S] [Algebra R S] [Nontrivial S] [Module.Finite R M]
  [Module.Projective R M]

/-- **An idempotent endomorphism of a finite projective module over a ring with connected spectrum
vanishes if its base change to one nonzero ring does.** Idempotence cannot be dropped:
multiplication by `p` on `ℤ` vanishes over `𝔽_p`. -/
theorem eq_zero_of_baseChange_eq_zero {e : M →ₗ[R] M} (he : IsIdempotentElem e)
    (h : e.baseChange S = 0) : e = 0 := by
  have := LinearMap.IsIdempotentElem.projective_range he
  have := Module.finitePresentation_of_projective R (range e)
  rw [← range_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← Module.subsingleton_tensorProduct_iff_of_preconnectedSpace (R := R) S]
  -- `e` factors through its range as a retraction, so the identity of `S ⊗ range e` factors
  -- through the base change of `e`.
  have hretract : e.rangeRestrict ∘ₗ (range e).subtype = LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff he).1 x.property)
  have hrestrict : e.rangeRestrict ∘ₗ e = e.rangeRestrict :=
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun he x)
  have hzero : e.rangeRestrict.baseChange S = 0 := by
    rw [← hrestrict, baseChange_comp, h, comp_zero]
  have hid : (LinearMap.id : S ⊗[R] range e →ₗ[S] S ⊗[R] range e) = 0 := by
    rw [← baseChange_id, ← hretract, baseChange_comp, hzero, zero_comp]
  exact subsingleton_of_forall_eq 0 (LinearMap.congr_fun hid)

/-- **Containment of direct summands can be tested after base change to one nonzero ring.** Let `M`
be a finite projective module over a ring with connected spectrum, `N` a direct summand of `M`, and
`p` an idempotent endomorphism of `M` which preserves `N`. If the scalar extension of the range of
`p` lies in that of `N`, then the range of `p` lies in `N`.

The endomorphism has to preserve `N`: over `ℤ` the line spanned by `(1, p)` is contained in the line
spanned by `(1, 0)` modulo `p`, but not over `ℤ`. -/
theorem range_le_of_baseChange_le {N : Submodule R M} (hN : IsComplemented N) {p : M →ₗ[R] M}
    (hp : IsIdempotentElem p) (hpN : N ≤ N.comap p)
    (h : (range p).baseChange S ≤ N.baseChange S) : range p ≤ N := by
  obtain ⟨N', hN'⟩ := hN
  -- Let `q` be the projection along `N`. As `p` preserves `N = ker q`, the map `q ∘ p` is
  -- idempotent, and its base change vanishes by assumption.
  let q := N'.projection N hN'.symm
  have hq : ker q = N := N'.ker_projection hN'.symm
  have hidem : IsIdempotentElem (q ∘ₗ p) := LinearMap.ext fun x ↦ by
    have hx : q (p (p x - q (p x))) = 0 :=
      mem_ker.mp (hq.ge (hpN (Submodule.sub_projection_mem hN'.symm (p x))))
    have hpp : p (p x) = p x := LinearMap.congr_fun hp x
    rw [map_sub, map_sub, hpp, sub_eq_zero] at hx
    exact hx.symm
  have hker : N.baseChange S ≤ ker (q.baseChange S) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have : q y = 0 := mem_ker.mp (hq.ge hy)
    simp [this]
  have hzero : (q ∘ₗ p).baseChange S = 0 := by
    refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
    simpa using hker (h (Submodule.tmul_mem_baseChange_of_mem s (mem_range_self p x)))
  rw [← hq, range_le_ker_iff]
  exact eq_zero_of_baseChange_eq_zero hidem hzero

end LinearMap.IsIdempotentElem

end ConnectedBase

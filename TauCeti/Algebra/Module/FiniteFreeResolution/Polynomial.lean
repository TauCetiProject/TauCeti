/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Module.FiniteFreeResolution.Ring
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.FiniteFreeResolution.BaseChange
import TauCeti.Algebra.Module.PseudoCoherent.FaithfullyFlat
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.Polynomial.Ideal
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Free resolutions and finite projective dimension over polynomial rings

A ring *has finite free resolutions* when every finitely generated module over it has a finite
free resolution. Such a ring is Noetherian. Principal ideal domains have the property, and by
**Serre's theorem** it passes from a commutative ring `A` to the polynomial ring `A[X]` and to the
Laurent polynomial ring `A[T;T⁻¹]`. In particular every finitely generated projective module over
`ℤ[T₁^±, …, Tₙ^±]` is stably free, and every finitely generated module over it has finite
projective dimension.

The same argument transfers finite projective dimension from a Noetherian coefficient ring.
It uses only invariance under isomorphism, the zero module, extensions, cokernels of injections
and flat base change. In particular it does not require projective modules to be stably free.

The proof for `A[X]` is by Noetherian induction on the contraction to `A` of the annihilator. By
the prime filtration of a finitely generated module it suffices to treat `A[X] ⧸ q` for a prime
`q` with contraction `p`. The module `A[X] ⧸ p A[X]` is the base change of `A ⧸ p`, and up to a
module annihilated by an ideal strictly larger than `p`, the ideal `q` is generated over `p A[X]`
by one polynomial.

## Main results

* `TauCeti.Module.HasFiniteFreeResolutions.polynomial`: Serre's theorem for `A[X]`.
* `TauCeti.Module.HasFiniteFreeResolutions.laurentPolynomial`: the same for `A[T;T⁻¹]`.
* `TauCeti.Module.exists_isFPD_polynomial` and `exists_isFPD_laurentPolynomial` transfer
  finite resolutions by finite projectives to these rings.
* `TauCeti.Module.exists_hasProjectiveDimensionLE_polynomial` and
  `exists_hasProjectiveDimensionLE_laurentPolynomial` give the polynomial and Laurent
  results in terms of the projective dimension in `ModuleCat`.

## References

* S. Lang, *Algebra*, third edition, Graduate Texts in Mathematics 211, Springer (2002),
  Chapter XXI, §2, Theorem 2.8.
-/

namespace TauCeti.Module

open Polynomial TensorProduct
open scoped Pointwise

universe u

variable {A : Type u} [CommRing A]

/-- Closure properties used by the prime filtration and the change of rings. -/
private structure ResolutionProperty where
  holds : (R : Type u) → [CommRing R] → (M : Type u) → [AddCommGroup M] → [Module R M] → Prop
  zero {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Subsingleton M] :
    holds R M
  equiv {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) : holds R M → holds R N
  extension {R U V W : Type u} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {f : U →ₗ[R] V} {g : V →ₗ[R] W} :
    Function.Injective f → Function.Surjective g → Function.Exact f g →
    holds R U → holds R W → holds R V
  cokernel {R U V W : Type u} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {f : U →ₗ[R] V} {g : V →ₗ[R] W} :
    Function.Injective f → Function.Surjective g → Function.Exact f g →
    holds R U → holds R V → holds R W
  baseChange {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (S : Type u)
    [CommRing S] [Algebra R S] [Module.Flat R S] : holds R M → holds S (S ⊗[R] M)

namespace ResolutionProperty

variable (P : ResolutionProperty.{u})
private def AllFinite (R : Type u) [CommRing R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], P.holds R M

private theorem quotient_map_C (hA : P.AllFinite A) (p : Ideal A) :
    P.holds A[X] (A[X] ⧸ p.map (C : A →+* A[X])) := by
  rw [← Polynomial.algebraMap_eq]
  exact P.equiv (Ideal.quotMapEquivTensorQuot A[X] (I := p)).symm
    (P.baseChange A[X] (hA (A ⧸ p)))

private theorem quotient_map_C_sup (hA : P.AllFinite A)
    (p : Ideal A) [p.IsPrime] {g : A[X]} (hg : g ∉ p.map C) :
    P.holds A[X] (A[X] ⧸ (p.map C ⊔ Ideal.span {g})) := by
  have : (p.map (C : A →+* A[X])).IsPrime := Ideal.isPrime_map_C_of_isPrime
  let I := p.map (C : A →+* A[X])
  have hreg : IsSMulRegular (A[X] ⧸ I) g :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem I g).mpr fun _ hy =>
      (this.mem_or_mem hy).resolve_left hg
  have h := P.quotient_map_C hA p
  have hc := P.cokernel (f := LinearMap.lsmul A[X] (A[X] ⧸ I) g)
    (LinearMap.ker_eq_bot.mp ((isSMulRegular_iff_ker_lsmul_eq_bot _ g).mp hreg))
    (Submodule.mkQ_surjective _) (LinearMap.exact_lsmul_mkQ_smul_top (A[X] ⧸ I) g) h h
  have he : (g • ⊤ : Submodule A[X] (A[X] ⧸ I)) = Submodule.map I.mkQ (Ideal.span {g}) := by
    rw [Ideal.Quotient.smul_top, Ideal.span, Submodule.map_span, Set.image_singleton,
      Submodule.mkQ_apply]
  rw [he] at hc
  exact P.equiv (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {g})) hc

variable [IsNoetherianRing A]

private theorem quotient_of_forall_lt
    (hA : P.AllFinite A) (q : Ideal A[X]) [q.IsPrime]
    (ih : ∀ J, q.comap C < J → ∀ (M : Type u) [AddCommGroup M] [Module A[X] M]
      [Module.Finite A[X] M], J.map C ≤ Module.annihilator A[X] M →
        P.holds A[X] M) :
    P.holds A[X] (A[X] ⧸ q) := by
  set p := q.comap (C : A →+* A[X])
  have hpq : p.map C ≤ q := Ideal.map_comap_le
  by_cases hq : q ≤ p.map C
  · exact P.equiv (Submodule.quotEquivOfEq _ _ (le_antisymm hpq hq)) (P.quotient_map_C hA p)
  obtain ⟨g, hgq, hgp, c, hc, hmul⟩ :=
    exists_C_mul_mem_map_sup (IsNoetherian.noetherian q) hq
  set L := p.map C ⊔ Ideal.span {g}
  have hLq : L ≤ q := sup_le hpq (by simpa [Ideal.span_le] using hgq)
  let π := Submodule.factor hLq
  have hπ : Function.Surjective π := Submodule.factor_surjective _
  refine P.cokernel (LinearMap.ker π).injective_subtype hπ π.exact_subtype_ker_map
    (ih (p ⊔ Ideal.span {c}) (left_lt_sup.mpr fun h => hc (h
      (Ideal.mem_span_singleton_self c))) (LinearMap.ker π) ?_) (P.quotient_map_C_sup hA p hgp)
  have ann (r : A[X]) (hr : ∀ y ∈ q, r * y ∈ L) :
      r ∈ Module.annihilator A[X] (LinearMap.ker π) := by
    refine Module.mem_annihilator.mpr fun ⟨z, hz⟩ => Subtype.ext ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker, ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.coe_smul, Submodule.coe_mk, Submodule.coe_zero, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact hr y hz
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_le_iff, Ideal.span_le,
    Set.singleton_subset_iff]
  exact ⟨fun r hr => ann r fun y _ => Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hr),
    ann _ hmul⟩

private theorem polynomial (hA : P.AllFinite A) : P.AllFinite A[X] := by
  suffices ∀ (I : Ideal A) (M : Type u) [AddCommGroup M] [Module A[X] M] [Module.Finite A[X] M],
      I.map C ≤ Module.annihilator A[X] M → P.holds A[X] M from
    fun M _ _ _ => this ⊥ M (by simp)
  intro I
  refine IsNoetherian.induction (P := fun I : Ideal A => ∀ (M : Type u) [AddCommGroup M]
    [Module A[X] M] [Module.Finite A[X] M], I.map C ≤ Module.annihilator A[X] M →
      P.holds A[X] M) (fun I ih M _ _ hM => ?_) I
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A[X] hM
    (motive := fun N _ _ _ => Ideal.map C I ≤ Module.annihilator A[X] N →
      P.holds A[X] N) ?_ ?_ ?_
  · intro N _ _ _ _ _
    exact P.zero
  · intro N _ _ _ q e hI
    have hq : Ideal.map C I ≤ q.asIdeal :=
      hI.trans_eq (by rw [e.annihilator_eq, Ideal.annihilator_quotient])
    refine P.equiv e.symm ?_
    rcases (Ideal.map_le_iff_le_comap.mp hq).eq_or_lt with h | h
    · exact P.quotient_of_forall_lt hA q.asIdeal fun J hJ => ih J (h ▸ hJ)
    · exact ih _ h _ (by rw [Ideal.annihilator_quotient]; exact Ideal.map_comap_le)
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ hI
    exact P.extension hf hg hfg
      (h₁ (hI.trans (f.annihilator_le_of_injective hf)))
      (h₃ (hI.trans (g.annihilator_le_of_surjective hg)))

private theorem laurentPolynomial (hA : P.AllFinite A) : P.AllFinite (LaurentPolynomial A) := by
  intro M _ _ _
  let : Module A[X] M := Module.compHom M (algebraMap A[X] (LaurentPolynomial A))
  have : IsScalarTower A[X] (LaurentPolynomial A) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat A[X] (LaurentPolynomial A) :=
    IsLocalization.flat (LaurentPolynomial A) (Submonoid.powers (X : A[X]))
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := LaurentPolynomial A) (M := M)
  let N := Submodule.span A[X] (s : Set M)
  have : Module.Finite A[X] N := Module.Finite.span_of_finite _ s.finite_toSet
  have hN : Submodule.span (LaurentPolynomial A) (N : Set M) = ⊤ :=
    (Submodule.span_span_of_tower ..).trans hs
  exact P.equiv (N.isBaseChange_subtype_of_span_eq_top (Submonoid.powers (X : A[X])) hN).equiv
    (P.baseChange (LaurentPolynomial A) (P.polynomial hA N))

end ResolutionProperty

private def freeResolutions : ResolutionProperty.{u} where
  holds R _ M _ _ := HasFiniteFreeResolution R M
  zero := hasFiniteFreeResolutionLE_zero.hasFiniteFreeResolution
  equiv e h := h.of_equiv e
  extension hf hg he h₁ h₂ := HasFiniteFreeResolution.extension hf hg he h₁ h₂
  cokernel hf hg he h₁ h₂ := HasFiniteFreeResolution.cokernel hf hg he h₁ h₂
  baseChange S _ _ _ h := h.baseChange S

private def projectiveResolutions : ResolutionProperty.{u} where
  holds R _ M _ _ := ∃ n, IsFPD R M n
  zero := ⟨0, IsFPD.of_projective⟩
  equiv e h := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hn.of_equiv e⟩
  extension hf hg he h₁ h₂ := by
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨max a b, IsFPD.extension hf he hg (ha.mono (le_max_left ..))
      (hb.mono (le_max_right ..))⟩
  cokernel hf hg he h₁ h₂ := by
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨max a b + 1, IsFPD.cokernel hf he hg (ha.mono (le_max_left ..))
      (hb.mono ((le_max_right ..).trans (Nat.le_succ _)))⟩
  baseChange S _ _ _ h := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hn.baseChange S⟩

public section

/-- **Serre's theorem** for finite free resolutions over the polynomial ring. -/
theorem HasFiniteFreeResolutions.polynomial (hA : HasFiniteFreeResolutions A) :
    HasFiniteFreeResolutions A[X] := by
  have := hA.isNoetherianRing
  exact hasFiniteFreeResolutions_iff.mpr
    (freeResolutions.polynomial (A := A) (hasFiniteFreeResolutions_iff.mp hA))

/-- **Serre's theorem** for finite free resolutions over the Laurent polynomial ring. -/
theorem HasFiniteFreeResolutions.laurentPolynomial (hA : HasFiniteFreeResolutions A) :
    HasFiniteFreeResolutions (LaurentPolynomial A) := by
  have := hA.isNoetherianRing
  exact hasFiniteFreeResolutions_iff.mpr
    (freeResolutions.laurentPolynomial (A := A) (hasFiniteFreeResolutions_iff.mp hA))

/-- If each finite module over the ring `A` has a finite resolution by finite
projectives, so does each finite module over `A[X]`. -/
theorem exists_isFPD_polynomial
    (hA : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M], ∃ n, IsFPD A M n)
    (M : Type u) [AddCommGroup M] [Module A[X] M] [Module.Finite A[X] M] :
    ∃ n, IsFPD A[X] M n := by
  have := isNoetherianRing_of_forall_exists_isFPD hA
  exact projectiveResolutions.polynomial hA M

/-- If each finite module over the ring `A` has a finite resolution by finite
projectives, so does each finite module over `A[T;T⁻¹]`. -/
theorem exists_isFPD_laurentPolynomial
    (hA : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M], ∃ n, IsFPD A M n)
    (M : Type u) [AddCommGroup M] [Module (LaurentPolynomial A) M]
    [Module.Finite (LaurentPolynomial A) M] : ∃ n, IsFPD (LaurentPolynomial A) M n := by
  have := isNoetherianRing_of_forall_exists_isFPD hA
  exact projectiveResolutions.laurentPolynomial hA M

variable [IsNoetherianRing A]

/-- Finite projective dimension of all finite modules passes from a Noetherian ring to its
polynomial ring. -/
theorem exists_hasProjectiveDimensionLE_polynomial
    (hA : ∀ M : ModuleCat.{u} A, Module.Finite A M →
      ∃ n, CategoryTheory.HasProjectiveDimensionLE M n)
    (M : ModuleCat.{u} A[X]) (hM : Module.Finite A[X] M) :
    ∃ n, CategoryTheory.HasProjectiveDimensionLE M n := by
  obtain ⟨n, hn⟩ := exists_isFPD_polynomial (exists_isFPD_of_hasProjectiveDimensionLE hA) M
  exact ⟨n, (isFPD_iff_hasProjectiveDimensionLE.mp hn).2⟩

/-- If every finite module over the Noetherian ring `A` has finite projective dimension,
so does every finite module over its Laurent polynomial ring. -/
theorem exists_hasProjectiveDimensionLE_laurentPolynomial
    (hA : ∀ M : ModuleCat.{u} A, Module.Finite A M →
      ∃ n, CategoryTheory.HasProjectiveDimensionLE M n)
    (M : ModuleCat.{u} (LaurentPolynomial A)) (hM : Module.Finite (LaurentPolynomial A) M) :
    ∃ n, CategoryTheory.HasProjectiveDimensionLE M n := by
  obtain ⟨n, hn⟩ := exists_isFPD_laurentPolynomial
    (exists_isFPD_of_hasProjectiveDimensionLE hA) M
  exact ⟨n, (isFPD_iff_hasProjectiveDimensionLE.mp hn).2⟩

end

end TauCeti.Module

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Isomorphisms of endomorphism algebras over a local ring are inner

Over a semifield, every algebra isomorphism `End_K(V) ≃ End_K(W)` of endomorphism algebras of
projective modules is conjugation by a linear isomorphism `V ≃ W`
(`AlgEquiv.eq_linearEquivConjAlgEquiv`). This file proves the same over a commutative local ring
`A`, for arbitrary projective modules. For matrix algebras, this is the Skolem–Noether theorem
for matrix algebras over a local ring (`AlgEquiv.exists_forall_eq_mul_mul_inv`).

The proof follows Mathlib's proof of `AlgEquiv.eq_linearEquivConjAlgEquiv`. Over a field it uses
that a nonzero vector takes the value `1` under some linear form. Over a local ring we use instead
that a nontrivial projective module has an element taking the value `1` under some linear form
(`Module.Projective.exists_dual_apply_eq_one_of_isLocalRing`). This follows from Kaplansky's
theorem that projective modules over a local ring are free, which Mathlib lacks; we prove it
directly by Bass's Nakayama-type argument: otherwise the coordinates of an element of `P` in a
free module containing `P` as a direct summand generate a finitely generated ideal `I` with
`I ≤ 𝔪 • I`, so they vanish.

The locality hypothesis cannot simply be dropped. Over a Dedekind domain `A` with a nonprincipal
ideal `𝔞` whose square is principal, `𝔞 ⊕ 𝔞 ≅ A ⊕ A`, and transporting along this isomorphism the
action of `M_2(A)` on `𝔞 ⊕ 𝔞` gives an automorphism of `M_2(A)` that is not inner.

## Main results

* `Module.Projective.exists_dual_apply_eq_one_of_isLocalRing`: a nontrivial projective module over
  a local ring has an element on which some linear form takes the value `1`.
* `AlgEquiv.eq_linearEquivConjAlgEquiv_of_isLocalRing`: over a local ring, every algebra
  isomorphism of endomorphism algebras of projective modules is conjugation by a linear
  isomorphism.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488.
* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377.
-/

public section

open Module LinearMap IsLocalRing

/-- A nontrivial projective module `M` over a commutative local ring `A` has an element `x` and a
linear form `d` with `d x = 1`. Over a semifield, any nonzero `x` works
(`Module.Projective.exists_dual_eq_one`). -/
theorem Module.Projective.exists_dual_apply_eq_one_of_isLocalRing {A M : Type*} [CommRing A]
    [IsLocalRing A] [AddCommMonoid M] [Module A M] [Projective A M] [Nontrivial M] :
    ∃ (x : M) (d : Dual A M), d x = 1 := by
  by_contra! h
  -- otherwise every value of a linear form lies in the maximal ideal
  have hm (x : M) (d : Dual A M) : d x ∈ maximalIdeal A := by
    by_contra hd
    obtain ⟨u, hu⟩ := notMem_maximalIdeal.1 hd
    exact h x (↑u⁻¹ • d) (by simp [← hu, Units.smul_def])
  obtain ⟨s, hs⟩ := Projective.out (R := A) (P := M)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  refine hx (hs x ▸ ?_)
  set c := s x
  -- the coefficients of `c` generate an ideal `I` with `I ≤ 𝔪 • I`, so `I = ⊥` by Nakayama
  let I : Ideal A := .span (c '' c.support)
  have hc (j : M) : c j ∈ maximalIdeal A • I := by
    have : c = s (Finsupp.linearCombination A _root_.id c) := by rw [hs x]
    rw [this, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    simp only [id_eq, map_smul, smul_apply, smul_eq_mul, mul_comm (c i)]
    exact Submodule.smul_mem_smul (hm i (FunLike.evalLinearMap A (M →₀ A) j ∘ₗ s))
      (Ideal.subset_span ⟨i, hi, rfl⟩)
  have hI : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ I
    (Submodule.fg_span (c.support.finite_toSet.image c))
    (Ideal.span_le.2 fun _ ⟨j, _, hj⟩ ↦ hj ▸ hc j) (ringJacobson_eq_maximalIdeal A).ge
  have : c = 0 := Finsupp.ext fun j ↦ by simpa [hI] using hc j
  simp [this]

/-- **Isomorphisms of endomorphism algebras over a local ring are inner.** Over a commutative
local ring `A`, every `A`-algebra isomorphism `End_A(V) ≃ End_A(W)` of the endomorphism algebras
of projective modules is conjugation by a linear isomorphism `V ≃ W`. For matrix algebras, see
`AlgEquiv.exists_forall_eq_mul_mul_inv`. -/
theorem AlgEquiv.eq_linearEquivConjAlgEquiv_of_isLocalRing {A V W : Type*} [CommRing A]
    [IsLocalRing A] [AddCommMonoid V] [Module A V] [Projective A V]
    [AddCommMonoid W] [Module A W] [Projective A W] (f : End A V ≃ₐ[A] End A W) :
    ∃ T : V ≃ₗ[A] W, f = T.conjAlgEquiv A := by
  by_cases! hV : Subsingleton V
  · nontriviality W
    simpa using congr(f $(Subsingleton.allEq 0 1))
  simp_rw [AlgEquiv.ext_iff, LinearEquiv.conjAlgEquiv_apply, ← comp_assoc,
    LinearEquiv.eq_comp_toLinearMap_symm]
  obtain ⟨u, v, huv⟩ := Projective.exists_dual_apply_eq_one_of_isLocalRing (A := A) (M := V)
  have hu : u ≠ 0 := by
    rintro rfl
    simp at huv
  -- `p := f (smulRight v u)` is a nonzero idempotent, so its range is a nontrivial projective
  -- module, which supplies `z` and `d` with `d (p z) = 1`
  set p := f (smulRight v u)
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem, ← map_mul]
    congr 1
    ext
    simp [huv]
  have hp0 : p ≠ 0 := by
    rw [ne_eq, EmbeddingLike.map_eq_zero_iff, LinearMap.ext_iff, not_forall]
    exact ⟨u, by simpa [huv]⟩
  have := Projective.of_split (range p).subtype p.rangeRestrict <| by
    ext ⟨_, y, rfl⟩
    exact congr($hp.eq y)
  have : Nontrivial (range p) := Submodule.nontrivial_iff_ne_bot.2 (range_eq_bot.not.2 hp0)
  obtain ⟨⟨_, z, rfl⟩, d, hd⟩ := Projective.exists_dual_apply_eq_one_of_isLocalRing
    (A := A) (M := range p)
  -- from here on, the proof of `AlgEquiv.eq_linearEquivConjAlgEquiv` applies
  set T := applyₗ z ∘ₗ f.toLinearMap ∘ₗ smulRightₗ v
  have hT x : T x = f (smulRight v x) z := rfl
  have this B x : T (B x) = f B (T x) := by
    simp only [hT, ← mul_apply_eq_comp, ← map_mul]
    congr; ext; simp
  have surj : Function.Surjective T := fun w ↦ by
    refine ⟨f.symm (smulRight (d ∘ₗ p.rangeRestrict) w) u, ?_⟩
    rw [this, apply_symm_apply, smulRight_apply, comp_apply, hT]
    have hz : p.rangeRestrict (p z) = ⟨p z, z, rfl⟩ := Subtype.ext congr($hp.eq z)
    rw [hz, hd, one_smul]
  have inj : Function.Injective T := fun x y hxy ↦ by
    have h_smul : smulRightₗ v x = smulRightₗ v y := by
      apply f.injective <| LinearMap.ext fun z ↦ ?_
      obtain ⟨w, rfl⟩ := surj z
      simp_rw [← this, smulRightₗ_apply_apply, _root_.map_smul, hxy]
    simpa [huv] using congr($h_smul u)
  exact ⟨.ofBijective T ⟨inj, surj⟩, fun B ↦ (LinearMap.ext <| this B).symm⟩

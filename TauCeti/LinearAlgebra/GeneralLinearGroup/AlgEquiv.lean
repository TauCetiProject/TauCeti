/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.RingTheory.LocalRing.Module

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
(`Module.Projective.exists_dual_apply_eq_one_of_isLocalRing`, in
`TauCeti.RingTheory.LocalRing.Module`). This follows from Kaplansky's theorem that projective
modules over a local ring are free, which Mathlib lacks; it is proved there directly by Bass's
Nakayama-type argument, which also covers noncommutative local rings: otherwise the coordinates of
an element of `P` in a free module containing `P` as a direct summand generate a finitely generated
right ideal `I` with `I ≤ I * J`, for `J` the Jacobson radical, so they vanish.

The locality hypothesis cannot simply be dropped. Over a Dedekind domain `A` with a nonprincipal
ideal `𝔞` whose square is principal, `𝔞 ⊕ 𝔞 ≅ A ⊕ A`, and transporting along this isomorphism the
action of `M_2(A)` on `𝔞 ⊕ 𝔞` gives an automorphism of `M_2(A)` that is not inner.

## Main results

* `AlgEquiv.eq_linearEquivConjAlgEquiv_of_isLocalRing`: over a local ring, every algebra
  isomorphism of endomorphism algebras of projective modules is conjugation by a linear
  isomorphism.
* `AlgEquiv.exists_units_forall_eq_mul_mul_inv`: over a local ring, every automorphism of an
  algebra isomorphic to such an endomorphism algebra is conjugation by a unit.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488.
* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377.
-/

public section

open Module LinearMap IsLocalRing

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
  obtain ⟨u, v, huv⟩ := Projective.exists_dual_apply_eq_one_of_isLocalRing (R := A) (M := V)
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
  have := LinearMap.IsIdempotentElem.projective_range hp
  have : Nontrivial (range p) := Submodule.nontrivial_iff_ne_bot.2 (range_eq_bot.not.2 hp0)
  obtain ⟨⟨_, z, rfl⟩, d, hd⟩ := Projective.exists_dual_apply_eq_one_of_isLocalRing
    (R := A) (M := range p)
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

/-- **Skolem–Noether over a local ring, for an algebra isomorphic to an endomorphism algebra.** If
`φ : A ≃ End_R(V)` with `V` projective over the local ring `R`, every automorphism `σ` of `A` is
conjugation by a unit of `A`. -/
theorem AlgEquiv.exists_units_forall_eq_mul_mul_inv {R A V : Type*} [CommRing R] [IsLocalRing R]
    [Semiring A] [Algebra R A] [AddCommMonoid V] [Module R V] [Projective R V]
    (φ : A ≃ₐ[R] End R V) (σ : A ≃ₐ[R] A) : ∃ u : Aˣ, ∀ x, σ x = u * x * ↑u⁻¹ := by
  obtain ⟨T, hT⟩ := eq_linearEquivConjAlgEquiv_of_isLocalRing ((φ.symm.trans σ).trans φ)
  refine ⟨Units.map (φ.symm : End R V →* A) (GeneralLinearGroup.ofLinearEquiv T), fun x ↦
    φ.injective ?_⟩
  have h := congr($hT (φ x))
  rw [trans_apply, trans_apply, symm_apply_apply] at h
  rw [h, ← map_inv, ← GeneralLinearGroup.ofLinearEquiv_inv]
  ext v
  simp [LinearEquiv.conjAlgEquiv_apply, LinearEquiv.coe_inv]

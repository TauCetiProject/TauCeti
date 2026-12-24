/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Unimodular

/-!
# Algebra automorphisms of matrix algebras over a local ring are inner

Over a semifield, every algebra isomorphism `End_K(V) ≃ End_K(W)` of endomorphism algebras of
projective modules is conjugation by a linear isomorphism `V ≃ W`
(`AlgEquiv.eq_linearEquivConjAlgEquiv`). This file proves the same over a commutative local ring
`A`, for finitely generated projective modules, and deduces that every `A`-algebra automorphism
of the matrix algebra `M_n(A)` is conjugation by an invertible matrix.

The argument is that of Mathlib's `AlgEquiv.eq_linearEquivConjAlgEquiv`, with unimodular elements
(`Module.IsUnimodular`) in place of nonzero vectors. Let `f : End_A(V) ≃ End_A(W)`, let `u ∈ V`
and a linear form `v` on `V` satisfy `v u = 1`, and let `z ∈ W` be such that `f(u ⊗ v) z` is
unimodular, where `u ⊗ v` is the rank-one idempotent `x ↦ v(x) u`. Then `T x = f(x ⊗ v) z`
defines a linear isomorphism `T : V ≃ W` with `f(B) = T B T⁻¹`
(`AlgEquiv.eq_linearEquivConjAlgEquiv_of_isUnimodular`); this part holds over any commutative
semiring. Over a local ring both choices exist: a finitely generated projective module is free, so
a nonzero one has a unimodular basis vector, and the range of the nonzero idempotent `f(u ⊗ v)` is
such a module.

The locality hypothesis cannot simply be dropped. Over a Dedekind domain `A` with a nonprincipal
ideal `𝔞` whose square is principal, `𝔞 ⊕ 𝔞 ≅ A ⊕ A`, and transporting along this isomorphism the
action of `M_2(A)` on `𝔞 ⊕ 𝔞` gives an automorphism of `M_2(A)` that is not inner.

## Main results

* `AlgEquiv.eq_linearEquivConjAlgEquiv_of_isUnimodular`: an algebra isomorphism of endomorphism
  algebras taking a rank-one idempotent `u ⊗ v`, `v u = 1`, to an idempotent with a unimodular
  value is conjugation by a linear isomorphism.
* `AlgEquiv.eq_linearEquivConjAlgEquiv_of_isLocalRing`: over a local ring, every algebra
  isomorphism of endomorphism algebras of finitely generated projective modules is conjugation by
  a linear isomorphism.
* `AlgEquiv.exists_apply_eq_mul_mul_inv_of_isLocalRing`: over a local ring, every algebra
  automorphism of `M_n(A)` is `X ↦ P X P⁻¹` for some `P ∈ GL_n(A)`.

## References

* P. B. Allen, J. Newton, J. A. Thorne, *Automorphy lifting for residually reducible `l`-adic
  Galois representations, II*, arXiv:1912.11269, proof of Theorem 2.4.
-/

public section

open Module LinearMap

section CommSemiring

variable {A V W : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V] [AddCommMonoid W]
  [Module A W]

/-- **Isomorphisms of endomorphism algebras through a unimodular rank-one idempotent are inner.**
Let `f : End_A(V) ≃ₐ End_A(W)`, let `u ∈ V` and a linear form `v` on `V` satisfy `v u = 1`, and
let `z ∈ W` be such that the image under `f` of the rank-one idempotent `x ↦ v(x) u` takes `z` to a
unimodular element. Then `f` is conjugation by a linear isomorphism `T : V ≃ W`, namely
`T x = f(e_x) z`, where `e_x` is the endomorphism `y ↦ v(y) x`. Over a semifield every nonzero
vector of a projective module is unimodular, so this recovers
`AlgEquiv.eq_linearEquivConjAlgEquiv`. -/
theorem AlgEquiv.eq_linearEquivConjAlgEquiv_of_isUnimodular (f : End A V ≃ₐ[A] End A W) {u : V}
    {v : Dual A V} (huv : v u = 1) {z : W} (hz : IsUnimodular A (f (smulRight v u) z)) :
    ∃ T : V ≃ₗ[A] W, f = T.conjAlgEquiv A := by
  simp_rw [AlgEquiv.ext_iff, LinearEquiv.conjAlgEquiv_apply, ← comp_assoc,
    LinearEquiv.eq_comp_toLinearMap_symm]
  set T := applyₗ z ∘ₗ f.toLinearMap ∘ₗ smulRightₗ v
  have hT x : T x = f (smulRight v x) z := rfl
  -- `T` intertwines the action of `B` on `V` with that of `f B` on `W`
  have hTB B x : T (B x) = f B (T x) := by
    simp only [hT, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    ext
    simp
  obtain ⟨d, hd⟩ := isUnimodular_iff.1 hz
  have surj : Function.Surjective T := fun w ↦
    ⟨f.symm (smulRight d w) u, by rw [hTB, AlgEquiv.apply_symm_apply, smulRight_apply, hT, hd,
      one_smul]⟩
  have inj : Function.Injective T := fun x y hxy ↦ by
    have h : smulRightₗ v x = smulRightₗ v y := by
      refine f.injective <| LinearMap.ext fun w ↦ ?_
      obtain ⟨w, rfl⟩ := surj w
      simp_rw [← hTB, smulRightₗ_apply_apply, _root_.map_smul, hxy]
    simpa [huv] using congr($h u)
  exact ⟨.ofBijective T ⟨inj, surj⟩, fun B ↦ (LinearMap.ext <| hTB B).symm⟩

end CommSemiring

section IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A]

variable {V W : Type*} [AddCommGroup V] [Module A V] [Projective A V] [Module.Finite A V]
  [AddCommGroup W] [Module A W] [Projective A W] [Module.Finite A W]

/-- **Isomorphisms of endomorphism algebras over a local ring are inner.** Over a commutative
local ring `A`, every `A`-algebra isomorphism `End_A(V) ≃ End_A(W)` of the endomorphism algebras
of finitely generated projective modules is conjugation by a linear isomorphism `V ≃ W`. -/
theorem AlgEquiv.eq_linearEquivConjAlgEquiv_of_isLocalRing (f : End A V ≃ₐ[A] End A W) :
    ∃ T : V ≃ₗ[A] W, f = T.conjAlgEquiv A := by
  by_cases! hV : Subsingleton V
  · nontriviality W
    simpa using congr(f $(Subsingleton.allEq 0 1))
  -- a finitely generated projective module over a local ring is free
  have := free_of_flat_of_isLocalRing (R := A) (P := V)
  obtain ⟨u, hu⟩ := Free.exists_isUnimodular (R := A) (M := V)
  obtain ⟨v, huv⟩ := isUnimodular_iff.1 hu
  -- `f` takes the idempotent `x ↦ v(x) u` to an idempotent `p`, which is nonzero since `u ≠ 0`
  set p := f (smulRight v u)
  have hp : IsIdempotentElem p := IsIdempotentElem.map (LinearMap.ext fun x ↦ by simp [huv]) f
  have hp0 : p ≠ 0 := by
    refine (map_ne_zero_iff f f.injective).2 fun h ↦ ?_
    have hu : u = 0 := by simpa [huv] using congr($h u)
    simp [hu] at huv
  -- the range of `p` is a nonzero direct summand of `W`, so it has a unimodular element `y`
  have hpr := hp.isProj_range
  have : Projective A (range p) :=
    .of_split (range p).subtype hpr.codRestrict (LinearMap.ext hpr.codRestrict_apply_cod)
  have : Nontrivial (range p) := Submodule.nontrivial_iff_ne_bot.2 (range_eq_bot.not.2 hp0)
  have := free_of_flat_of_isLocalRing (R := A) (P := range p)
  obtain ⟨y, hy⟩ := Free.exists_isUnimodular (R := A) (M := range p)
  obtain ⟨d, hd⟩ := isUnimodular_iff.1 hy
  refine f.eq_linearEquivConjAlgEquiv_of_isUnimodular huv (z := y)
    (isUnimodular_of_apply_eq_one (f := d ∘ₗ hpr.codRestrict) ?_)
  rw [comp_apply, hp.mem_range_iff.1 y.property, hpr.codRestrict_apply_cod, hd]

/-- **Algebra automorphisms of matrix algebras over a local ring are inner.** Over a commutative
local ring `A`, every `A`-algebra automorphism of `M_n(A)` is conjugation `X ↦ P X P⁻¹` by an
invertible matrix `P`. -/
theorem AlgEquiv.exists_apply_eq_mul_mul_inv_of_isLocalRing {n : Type*} [Fintype n]
    [DecidableEq n] (f : Matrix n n A ≃ₐ[A] Matrix n n A) :
    ∃ P : GL n A, ∀ X, f X = (P : Matrix n n A) * X * (P⁻¹ : GL n A) := by
  let g : Matrix n n A ≃ₐ[A] End A (n → A) := Matrix.toLinAlgEquiv'
  obtain ⟨T, hT⟩ := ((g.symm.trans f).trans g).eq_linearEquivConjAlgEquiv_of_isLocalRing
  let U : (End A (n → A))ˣ := GeneralLinearGroup.ofLinearEquiv T
  refine ⟨Units.map g.symm.toMonoidHom U, fun X ↦ g.injective ?_⟩
  have h := congr($hT (g X))
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, LinearEquiv.conjAlgEquiv_apply] at h
  simp only [h, Units.coe_map, Units.coe_map_inv, map_mul]
  ext x
  simp [U, ← GeneralLinearGroup.ofLinearEquiv_inv]

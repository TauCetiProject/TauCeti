/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Products of endomorphisms

This file proves that nilpotence and semisimplicity are preserved by componentwise products of
endomorphisms, identifies the eigenspaces of a product `f.prodMap g`, and describes the
endomorphisms commuting with `f × g` when `f` and `g` have coprime minimal polynomials: they are
themselves componentwise products. Since the minimal polynomial of `f × g` divides the product of
those of `f` and `g`, this coprimality passes to iterated products.

## Main declarations

* `IsNilpotent.prodMap`: a product of nilpotent endomorphisms is nilpotent.
* `Module.End.IsSemisimple.prodMap`: a product of semisimple endomorphisms is semisimple.
* `Module.End.eigenspace_prodMap`: the `μ`-eigenspace of `f.prodMap g` is the product of the
  `μ`-eigenspaces of `f` and `g`.
* `Module.End.commute_prodMap_iff_of_isCoprime`: if `f` and `g` have coprime minimal polynomials,
  the endomorphisms commuting with `f × g` are the products `a × b` with `a` commuting with `f`
  and `b` commuting with `g`.
* `Module.End.isCoprime_minpoly_prodMap`: a polynomial coprime to the minimal polynomials of `f`
  and `g` is coprime to the minimal polynomial of `f × g`.
-/

public section

namespace TauCeti

open LinearMap Polynomial

section

universe u v w

section Semiring

variable {K : Type u} {V : Type v} {W : Type w}
variable [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- A power of a componentwise product of endomorphisms is the componentwise product of the
powers. -/
@[simp]
private theorem _root_.Module.End.prodMap_pow (f : Module.End K V) (g : Module.End K W) (n : ℕ) :
    (f.prodMap g) ^ n = (f ^ n).prodMap (g ^ n) := by
  induction n with
  | zero => exact LinearMap.prodMap_one.symm
  | succ n hn => rw [pow_succ, pow_succ, pow_succ, hn, LinearMap.prodMap_mul]

/-- The componentwise product of two nilpotent endomorphisms is nilpotent. -/
theorem _root_.IsNilpotent.prodMap {f : Module.End K V} {g : Module.End K W}
    (hf : IsNilpotent f) (hg : IsNilpotent g) : IsNilpotent (f.prodMap g) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m + n, ?_⟩
  rw [Module.End.prodMap_pow, pow_add, hm, zero_mul, pow_add, hn, mul_zero,
    LinearMap.prodMap_zero]

end Semiring

section CommSemiring

variable {K : Type u} {V : Type v} {W : Type w}
variable [CommSemiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- Iterating a conjugated product acts componentwise in the product coordinates. -/
theorem _root_.LinearEquiv.pow_apply_conj_prodMap {M : Type*} [AddCommMonoid M] [Module K M]
    (e : (V × W) ≃ₗ[K] M) (f : Module.End K V) (g : Module.End K W) (n : ℕ) (x : V × W) :
    (e.conj (f.prodMap g) ^ n) (e x) = e ((f ^ n) x.1, (g ^ n) x.2) := by
  have hp := (e.conjRingEquiv.map_pow (f.prodMap g) n).symm
  have hc : e.conjRingEquiv (f.prodMap g) = e.conj (f.prodMap g) := by
    ext x
    simp only [LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.conj_apply_apply]
  rw [hc, Module.End.prodMap_pow] at hp
  simpa only [LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.conj_apply_apply,
    e.symm_apply_apply, LinearMap.prodMap_apply] using
    congrArg (fun a : Module.End K M ↦ a (e x)) hp

/-- Evaluating a polynomial at a componentwise product of endomorphisms is the componentwise
product of the evaluations. -/
private theorem _root_.Module.End.aeval_prodMap (f : Module.End K V) (g : Module.End K W)
    (p : K[X]) :
    aeval (f.prodMap g) p = (aeval f p).prodMap (aeval g p) := by
  have h : aeval (f.prodMap g) =
      (LinearMap.prodMapAlgHom K V W).comp ((aeval f).prod (aeval g)) := by
    ext <;> simp
  exact DFunLike.congr_fun h p

end CommSemiring

section CommRing

variable {K : Type u} {V : Type v} {W : Type w}
variable [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The `μ`-eigenspace of a componentwise product of endomorphisms is the product of the
`μ`-eigenspaces of the factors. -/
theorem _root_.Module.End.eigenspace_prodMap (f : Module.End K V) (g : Module.End K W) (μ : K) :
    Module.End.eigenspace (f.prodMap g) μ =
      (Module.End.eigenspace f μ).prod (Module.End.eigenspace g μ) := by
  rw [Module.End.eigenspace_def, Module.End.eigenspace_def, Module.End.eigenspace_def,
    ← LinearMap.ker_prodMap]
  congr 1

/-- The componentwise product of two semisimple endomorphisms is semisimple. -/
theorem _root_.Module.End.IsSemisimple.prodMap {f : Module.End K V} {g : Module.End K W}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    Module.End.IsSemisimple (f.prodMap g) := by
  rw [Module.End.IsSemisimple] at hf hg ⊢
  let _ : IsSemisimpleModule K[X] (Module.AEval' f) := hf
  let _ : IsSemisimpleModule K[X] (Module.AEval' g) := hg
  have hprod : IsSemisimpleModule K[X] (Module.AEval' f × Module.AEval' g) := inferInstance
  let E : Module.AEval' (f.prodMap g) ≃ₗ[K[X]]
      Module.AEval' f × Module.AEval' g := {
    toFun x := (x.1, x.2)
    invFun x := (x.1, x.2)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' p x := by
      -- Unfold the two `AEval` scalar actions to compare their underlying endomorphisms.
      apply Prod.ext
      · change ((aeval (f.prodMap g) p) x).1 = (aeval f p) x.1
        rw [Module.End.aeval_prodMap]
        rfl
      · change ((aeval (f.prodMap g) p) x).2 = (aeval g p) x.2
        rw [Module.End.aeval_prodMap]
        rfl
  }
  let _ := hprod
  exact IsSemisimpleModule.congr E

/-- If `f` and `g` have coprime minimal polynomials, the endomorphisms of `V × W` commuting with
`f × g` are the componentwise products `a × b` with `a` commuting with `f` and `b` commuting with
`g`. -/
theorem _root_.Module.End.commute_prodMap_iff_of_isCoprime {f : Module.End K V}
    {g : Module.End K W} (hc : IsCoprime (minpoly K f) (minpoly K g)) {h : Module.End K (V × W)} :
    Commute h (f.prodMap g) ↔ ∃ a b, Commute a f ∧ Commute b g ∧ h = a.prodMap b := by
  refine ⟨fun hh ↦ ?_, ?_⟩
  · have key : ∀ p : V × W, h (f p.1, g p.2) = (f (h p).1, g (h p).2) := fun p ↦
      LinearMap.congr_fun hh.eq p
    -- The two off-diagonal blocks of `h` intertwine `f` and `g`, so they vanish.
    have h₁ : (snd K V W).comp (h.comp (inl K V W)) = 0 :=
      Module.End.eq_zero_of_comp_eq_of_isCoprime_minpoly (LinearMap.ext fun x ↦ by
        simpa using (congrArg Prod.snd (key (x, 0))).symm) hc
    have h₂ : (fst K V W).comp (h.comp (inr K V W)) = 0 :=
      Module.End.eq_zero_of_comp_eq_of_isCoprime_minpoly (LinearMap.ext fun y ↦ by
        simpa using (congrArg Prod.fst (key (0, y))).symm) hc.symm
    refine ⟨(fst K V W).comp (h.comp (inl K V W)), (snd K V W).comp (h.comp (inr K V W)),
      LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_, LinearMap.prod_ext ?_ ?_⟩
    · simpa using congrArg Prod.fst (key (x, 0))
    · simpa using congrArg Prod.snd (key (0, y))
    · refine LinearMap.ext fun x ↦ Prod.ext (by simp) ?_
      simpa [Prod.mk_zero_zero] using LinearMap.congr_fun h₁ x
    · refine LinearMap.ext fun y ↦ Prod.ext ?_ (by simp)
      simpa [Prod.mk_zero_zero] using LinearMap.congr_fun h₂ y
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [Commute, SemiconjBy, LinearMap.prodMap_mul, LinearMap.prodMap_mul, ha.eq, hb.eq]

end CommRing

section Field

variable {K : Type u} {V : Type v} {W : Type w}
variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If the minimal polynomials of `f` and `g` are both coprime to `p`, so is the minimal polynomial
of `f × g`, since it divides the product of the two. This supplies the coprimality hypothesis of
`Module.End.commute_prodMap_iff_of_isCoprime` for iterated products. -/
theorem _root_.Module.End.isCoprime_minpoly_prodMap {f : Module.End K V} {g : Module.End K W}
    {p : K[X]} (hf : IsCoprime (minpoly K f) p) (hg : IsCoprime (minpoly K g) p) :
    IsCoprime (minpoly K (f.prodMap g)) p :=
  (hf.mul_left hg).of_isCoprime_of_dvd_left <| minpoly.dvd K _ <| by
    simp [Module.End.aeval_prodMap]

end Field

end

end TauCeti

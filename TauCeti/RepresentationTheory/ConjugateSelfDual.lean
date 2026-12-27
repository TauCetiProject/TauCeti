/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.RepresentationTheory.Polarization
import TauCeti.FieldTheory.IsAlgClosed.SquareRoot
import TauCeti.LinearAlgebra.JordanChevalley.AdjointPair

/-!
# Conjugate self-dual representations and their signs

Let `χ : L → {±1}` be a homomorphism with kernel `N`, and let `s ∈ L` with `χ s = -1`. In the
applications `E/F` is a separable quadratic extension of local fields, `L` is the Weil group of `F`,
possibly times copies of `SL₂(ℂ)`, and `N` is the same group for `E`. A representation `ρ` of `N` is
**conjugate self-dual of sign** `b = ±1` if its space carries a nondegenerate bilinear form `Φ` with

* `Φ(ρ(g) u, ρ(s g s⁻¹) v) = Φ(u, v)` for `g ∈ N`, and
* `Φ(v, u) = b Φ(u, ρ(s²) v)`.

The first condition is the case `ψ = 1` of the polarizations of `Representation.IsPolarization`.
The second is the sign condition; as `s²` need not be trivial, `Φ` is in general neither symmetric
nor alternating. The notion does not depend on `s`.

The main theorem compares two such forms. Over an algebraically closed field of characteristic
different from two, two forms of the same sign on a finite-dimensional representation differ by an
automorphism of the representation. The representation need not be semisimple. If `Φ` and `Φ'` are
the forms, then `Φ'(u, v) = Φ(u, f v)` for an automorphism `f` of `ρ`, which the sign condition
makes self-adjoint. A square root of `f` that is a polynomial in `f` is again a self-adjoint
automorphism, and it carries `Φ` to `Φ'`.

Characteristic two is excluded: for `L = {±1}` and `N` trivial the forms are the nondegenerate
symmetric ones, and in characteristic two an alternating form is not equivalent to a form that is
not alternating. Over the real numbers `x y` and `-x y` are not equivalent.

## Main definitions

* `Representation.IsConjugateDualForm ρ s b Φ`: `Φ` satisfies the conditions above.
* `Representation.IsConjugateSelfDual ρ b`: `ρ` is conjugate self-dual of sign `b`.
* `Representation.formAut ρ Φ`: the group of automorphisms of `ρ` that preserve `Φ`.

## Main results

* `Representation.IsConjugateDualForm.changeLift` and
  `Representation.isConjugateSelfDual_iff_exists`: the notion does not depend on `s`.
* `Representation.IsConjugateDualForm.exists_equiv_forall_apply_eq`: two forms of the same sign
  differ by an automorphism of `ρ`.
* `Representation.IsConjugateDualForm.nonempty_formAut_mulEquiv`: up to isomorphism the group
  `formAut ρ Φ` does not depend on `Φ`.
* `Representation.isConjugateSelfDual_ofLinearCharacter_iff`: a character `μ` of `N` is conjugate
  self-dual of sign `b` exactly when `μ(g) μ(s g s⁻¹) = 1` for all `g` and `μ(s²) = b`.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values, and
  restriction problems*, Astérisque 346 (2012), §§3–4.
-/

public section

open LinearMap (BilinForm)

/-- For a homomorphism `χ` to `{±1}`, the square `s * s` as an element of the kernel. -/
def MonoidHom.kerMulSelf {L : Type*} [Group L] (χ : L →* ℤˣ) (s : L) : χ.ker :=
  ⟨s * s, by rw [MonoidHom.mem_ker, map_mul, Int.units_mul_self]⟩

@[simp]
theorem MonoidHom.coe_kerMulSelf {L : Type*} [Group L] (χ : L →* ℤˣ) (s : L) :
    (χ.kerMulSelf s : L) = s * s :=
  (rfl)

namespace Representation

variable {A L V W : Type*} [CommRing A] [Group L] {χ : L →* ℤˣ} [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W]

/-- A bilinear form `Φ` on the space of a representation `ρ` of the kernel of `χ : L →* ℤˣ` is
**conjugate-dual of sign** `b`, relative to `s ∈ L`, if it is nondegenerate and satisfies
`Φ(ρ(g) u, ρ(s g s⁻¹) v) = Φ(u, v)` and `Φ(v, u) = b Φ(u, ρ(s²) v)`. -/
structure IsConjugateDualForm (ρ : Representation A χ.ker V) (s : L) (b : ℤˣ)
    (Φ : BilinForm A V) : Prop extends ρ.IsPolarization s 1 Φ where
  /-- The sign condition `Φ(v, u) = b Φ(u, ρ(s²) v)`. -/
  apply_swap (u v : V) : Φ v u = b • Φ u (ρ (χ.kerMulSelf s) v)

/-- A representation `ρ` of the kernel of `χ : L →* ℤˣ` is **conjugate self-dual of sign** `b` if
it has a conjugate-dual form of sign `b` relative to some `s` with `χ s = -1`. By
`Representation.isConjugateSelfDual_iff_exists` every such `s` can be used. -/
def IsConjugateSelfDual (ρ : Representation A χ.ker V) (b : ℤˣ) : Prop :=
  ∃ s, χ s = -1 ∧ ∃ Φ : BilinForm A V, ρ.IsConjugateDualForm s b Φ

variable {ρ : Representation A χ.ker V} {σ : Representation A χ.ker W} {s t : L} {b : ℤˣ}
  {Φ Φ' : BilinForm A V}

/-- The invariance of a conjugate-dual form, with the group element on both sides. -/
theorem isConjugateDualForm_iff :
    ρ.IsConjugateDualForm s b Φ ↔ Φ.Nondegenerate ∧
      (∀ g u v, Φ (ρ g u) (ρ (MulAut.conjNormal s g) v) = Φ u v) ∧
      ∀ u v, Φ v u = b • Φ u (ρ (χ.kerMulSelf s) v) := by
  refine ⟨fun h ↦ ⟨h.nondegenerate, fun g u v ↦ ?_, h.apply_swap⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2.2⟩⟩
  · simp [h.apply_left]
  · intro g u v
    rw [← h.2.1 g u, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    simp

namespace IsConjugateDualForm

/-- A conjugate-dual form is invariant: `Φ(ρ(g) u, ρ(s g s⁻¹) v) = Φ(u, v)`. -/
theorem apply_apply (h : ρ.IsConjugateDualForm s b Φ) (g : χ.ker) (u v : V) :
    Φ (ρ g u) (ρ (MulAut.conjNormal s g) v) = Φ u v :=
  (isConjugateDualForm_iff.mp h).2.1 g u v

/-- Transport of a conjugate-dual form along an equivalence of representations. -/
theorem congr (h : ρ.IsConjugateDualForm s b Φ) (e : ρ.Equiv σ) :
    σ.IsConjugateDualForm s b (LinearMap.BilinForm.congr e.toLinearEquiv Φ) := by
  refine ⟨h.toIsPolarization.congr e, fun u v ↦ ?_⟩
  have he (g : χ.ker) (x : W) : e.symm (σ g x) = ρ g (e.symm x) :=
    IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g x
  simp only [LinearMap.BilinForm.congr_apply, Equiv.coe_symm, he]
  exact h.apply_swap _ _

/-- **Independence of the lift.** If `Φ` is conjugate-dual of sign `b` relative to `s` and
`χ s = χ t`, then `Φ(u, ρ(s t⁻¹) v)` is conjugate-dual of sign `b` relative to `t`. -/
theorem changeLift (h : ρ.IsConjugateDualForm s b Φ) (hst : s * t⁻¹ ∈ χ.ker) :
    ρ.IsConjugateDualForm t b (Φ.compRight (ρ ⟨s * t⁻¹, hst⟩)) := by
  have key {g g' : χ.ker} (hg : (g : L) = g') (u v : V) : Φ u (ρ g v) = Φ u (ρ g' v) := by
    rw [Subtype.ext hg]
  refine isConjugateDualForm_iff.mpr ⟨⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun g u v ↦ ?_, fun u v ↦ ?_⟩
  · refine h.nondegenerate.1 u fun v ↦ ?_
    obtain ⟨v, rfl⟩ := (ρ.apply_bijective ⟨s * t⁻¹, hst⟩).surjective v
    exact hu v
  · exact (ρ.apply_bijective ⟨s * t⁻¹, hst⟩).injective <|
      (h.nondegenerate.2 _ hv).trans (map_zero _).symm
  · simp only [LinearMap.BilinForm.compRight_apply]
    rw [← h.apply_apply g u (ρ _ v), ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
      ← map_mul]
    exact key (by simp [mul_assoc]) _ _
  · simp only [LinearMap.BilinForm.compRight_apply]
    rw [h.apply_swap, ← h.apply_apply ⟨s * t⁻¹, hst⟩ u, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    exact congrArg (b • ·) (key (by simp [mul_assoc]) _ _)

end IsConjugateDualForm

/-- **The definition does not depend on the lift**: a conjugate self-dual representation has a
conjugate-dual form relative to every `s` with `χ s = -1`. -/
theorem isConjugateSelfDual_iff_exists (hs : χ s = -1) :
    ρ.IsConjugateSelfDual b ↔ ∃ Φ : BilinForm A V, ρ.IsConjugateDualForm s b Φ := by
  refine ⟨fun ⟨t, ht, Φ, h⟩ ↦ ?_, fun h ↦ ⟨s, hs, h⟩⟩
  exact ⟨_, h.changeLift (by rw [MonoidHom.mem_ker, map_mul, map_inv, ht, hs, mul_inv_cancel])⟩

/-- Conjugate self-duality of a given sign is invariant under equivalence. -/
theorem IsConjugateSelfDual.congr (h : ρ.IsConjugateSelfDual b) (e : ρ.Equiv σ) :
    σ.IsConjugateSelfDual b := by
  obtain ⟨s, hs, Φ, hΦ⟩ := h
  exact ⟨s, hs, _, hΦ.congr e⟩

/-- **Characters.** A character `μ` of the kernel of `χ` is conjugate self-dual of sign `b` exactly
when `μ(g) μ(s g s⁻¹) = 1` for all `g` and `μ(s²) = b`. -/
theorem isConjugateSelfDual_ofLinearCharacter_iff (hs : χ s = -1) (μ : χ.ker →* Aˣ) :
    (ofLinearCharacter μ).IsConjugateSelfDual b ↔
      (∀ g, μ g * μ (MulAut.conjNormal s g) = 1) ∧
        μ (χ.kerMulSelf s) = Units.map (Int.castRingHom A) b := by
  rw [isConjugateSelfDual_iff_exists hs]
  constructor
  · rintro ⟨Φ, hΦ⟩
    have hmul (x y : A) : Φ x y = x * y * Φ 1 1 := by
      rw [← mul_one x, ← mul_one y, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul,
        LinearMap.smul_apply]
      simp [mul_assoc, mul_left_comm]
    -- As the form is nondegenerate, its value at `(1, 1)` is not a zero divisor.
    have hreg {x y : A} (h : x * Φ 1 1 = y * Φ 1 1) : x = y :=
      sub_eq_zero.mp <| hΦ.nondegenerate.1 _ fun v ↦ by
        rw [hmul, mul_right_comm, sub_mul, h, sub_self, zero_mul]
    refine ⟨fun g ↦ Units.ext (hreg ?_), Units.ext (hreg ?_)⟩
    · simpa [hmul (μ g : A)] using hΦ.apply_apply g 1 1
    · have h := hΦ.apply_swap 1 1
      rw [ofLinearCharacter_apply, mul_one, hmul 1 (μ _), one_mul] at h
      rcases Int.units_eq_one_or b with rfl | rfl
      · simpa using h.symm
      · simpa using (neg_eq_iff_eq_neg.mpr (h.trans (by simp))).symm
  · rintro ⟨h₁, h₂⟩
    refine ⟨LinearMap.mul A A, isConjugateDualForm_iff.mpr ⟨⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩,
      fun g u v ↦ ?_, fun u v ↦ ?_⟩⟩
    · simpa using hu 1
    · simpa using hv 1
    · have h := congrArg Units.val (h₁ g)
      simp only [Units.val_mul, Units.val_one] at h
      simp only [ofLinearCharacter_apply, LinearMap.mul_apply']
      linear_combination u * v * h
    · rw [ofLinearCharacter_apply, h₂]
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [mul_comm]

/-! ### Comparison of two forms -/

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k χ.ker V} {Φ Φ' : BilinForm k V}

namespace IsConjugateDualForm

/-- Two conjugate-dual forms `Φ` and `Φ'` of the same sign satisfy `Φ'(u, v) = Φ(u, f v)` for an
automorphism `f` of the representation that is self-adjoint for `Φ`. -/
private theorem exists_isUnit_isAdjointPair (h : ρ.IsConjugateDualForm s b Φ)
    (h' : ρ.IsConjugateDualForm s b Φ') :
    ∃ f : Module.End k V, IsUnit f ∧ (∀ g, Commute (ρ g) f) ∧
      LinearMap.IsAdjointPair Φ Φ f f ∧ ∀ u v, Φ' u v = Φ u (f v) := by
  obtain ⟨f, hf⟩ := h.toIsPolarization.exists_intertwiningMap_forall_apply_eq
    (LinearMap.BilinForm.toDual Φ.flip h.nondegenerate.flip).surjective
    h'.toIsPolarization.isIntertwiningMap
  refine ⟨f.toLinearMap, ?_, fun g ↦ (f.isIntertwining' g).symm, fun u v ↦ ?_, hf⟩
  · refine (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot'.mpr fun w hw ↦ ?_)
    refine h'.nondegenerate.2 w fun v ↦ ?_
    rw [hf, ← IntertwiningMap.toLinearMap_apply, hw, map_zero]
  · rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply, h.apply_swap,
      ← IntertwiningMap.isIntertwining, ← hf, ← h'.apply_swap, hf]

variable [IsAlgClosed k]

/-- **Uniqueness of conjugate-dual forms.** Over an algebraically closed field of characteristic
different from two, two conjugate-dual forms of the same sign on a finite-dimensional representation
differ by an automorphism of the representation. -/
theorem exists_equiv_forall_apply_eq (h2 : (2 : k) ≠ 0) (h : ρ.IsConjugateDualForm s b Φ)
    (h' : ρ.IsConjugateDualForm s b Φ') :
    ∃ e : ρ.Equiv ρ, ∀ u v, Φ' u v = Φ (e u) (e v) := by
  obtain ⟨f, hu, hc, had, hf⟩ := h.exists_isUnit_isAdjointPair h'
  obtain ⟨p, hp⟩ := hu.exists_aeval_sq_eq (Algebra.IsIntegral.isIntegral f) h2
  have hd : IsUnit (Polynomial.aeval f p) := (isUnit_pow_iff two_ne_zero).mp (hp.symm ▸ hu)
  let e := LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).mp hd)
  have he (v : V) : e v = Polynomial.aeval f p v := LinearEquiv.ofBijective_apply ..
  refine ⟨Equiv.mk e fun g ↦ LinearMap.ext fun v ↦ ?_, fun u v ↦ ?_⟩
  · have hcomm : Commute (ρ g) (Polynomial.aeval f p) :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute
        (Polynomial.aeval_mem_adjoin_singleton k f) (hc g)
    simpa [he] using LinearMap.congr_fun hcomm.eq.symm v
  · rw [Equiv.mk_apply, Equiv.mk_apply, he, he, had.aeval p, ← mul_apply_eq_comp, ← sq, hp, hf]

end IsConjugateDualForm

end Field

/-! ### The automorphisms preserving a form -/

/-- The group of automorphisms of a representation `ρ` that preserve a bilinear form `Φ`. -/
def formAut {G : Type*} [Monoid G] (ρ : Representation A G V) (Φ : BilinForm A V) :
    Subgroup (V ≃ₗ[A] V) where
  carrier := {e | (∀ g v, e (ρ g v) = ρ g (e v)) ∧ ∀ u v, Φ (e u) (e v) = Φ u v}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' h h' := ⟨fun g v ↦ by simp [h.1, h'.1], fun u v ↦ by simp [h.2, h'.2]⟩
  inv_mem' {e} h := ⟨fun g v ↦ e.injective (by simp [h.1]), fun u v ↦ by rw [← h.2]; simp⟩

@[simp]
theorem mem_formAut_iff {G : Type*} [Monoid G] {ρ : Representation A G V} {Φ : BilinForm A V}
    {e : V ≃ₗ[A] V} :
    e ∈ ρ.formAut Φ ↔ (∀ g v, e (ρ g v) = ρ g (e v)) ∧ ∀ u v, Φ (e u) (e v) = Φ u v :=
  Iff.rfl

section FormAutCongr

variable {G : Type*} [Monoid G] {ρ : Representation A G V} {σ : Representation A G W}
  {Φ : BilinForm A V} {Ψ : BilinForm A W}

private theorem autCongr_mem_formAut (e : ρ.Equiv σ) (he : ∀ u v, Ψ (e u) (e v) = Φ u v)
    {a : V ≃ₗ[A] V} (ha : a ∈ ρ.formAut Φ) :
    LinearEquiv.autCongr e.toLinearEquiv a ∈ σ.formAut Ψ := by
  have hσ (g : G) (w : W) : e.symm (σ g w) = ρ g (e.symm w) :=
    IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g w
  have hρ (g : G) (v : V) : e (ρ g v) = σ g (e v) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  have ha' (w : W) : LinearEquiv.autCongr e.toLinearEquiv a w = e (a (e.symm w)) :=
    LinearEquiv.autCongr_apply_apply ..
  refine ⟨fun g w ↦ ?_, fun u v ↦ ?_⟩
  · rw [ha', ha', hσ, ha.1, hρ]
  · rw [ha', ha', he, ha.2, ← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An equivalence of representations carrying `Φ` to `Ψ` identifies the groups of automorphisms
that preserve these forms, by conjugation. -/
def formAutCongr (e : ρ.Equiv σ) (he : ∀ u v, Ψ (e u) (e v) = Φ u v) :
    ρ.formAut Φ ≃* σ.formAut Ψ :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e.toLinearEquiv) <| by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun a ha ↦ autCongr_mem_formAut e he ha)
      fun b hb ↦ ?_
    refine ⟨_, autCongr_mem_formAut e.symm (fun u v ↦ by simp [← he]) hb, ?_⟩
    exact LinearEquiv.ext fun w ↦ by
      rw [MonoidHom.coe_ofClass, LinearEquiv.autCongr_apply_apply, LinearEquiv.autCongr_apply_apply]
      exact (e.toLinearEquiv.apply_symm_apply _).trans
        (congrArg b (e.toLinearEquiv.apply_symm_apply w))

@[simp]
theorem coe_formAutCongr_apply (e : ρ.Equiv σ) (he : ∀ u v, Ψ (e u) (e v) = Φ u v)
    (a : ρ.formAut Φ) (w : W) :
    (formAutCongr e he a : W ≃ₗ[A] W) w = e ((a : V ≃ₗ[A] V) (e.symm w)) := by
  rw [formAutCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply, LinearEquiv.autCongr_apply_apply]
  exact congrArg (e <| (a : V ≃ₗ[A] V) ·) (congrFun (Equiv.coe_symm e) w)

end FormAutCongr

/-- **The group of automorphisms does not depend on the form.** Over an algebraically closed field
of characteristic different from two, the automorphisms of a finite-dimensional representation that
preserve a conjugate-dual form of sign `b` form a group that does not depend on the form, up to
isomorphism. -/
theorem IsConjugateDualForm.nonempty_formAut_mulEquiv {k V : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k χ.ker V}
    {Φ Φ' : BilinForm k V} (h2 : (2 : k) ≠ 0) (h : ρ.IsConjugateDualForm s b Φ)
    (h' : ρ.IsConjugateDualForm s b Φ') : Nonempty (ρ.formAut Φ' ≃* ρ.formAut Φ) := by
  obtain ⟨e, he⟩ := h.exists_equiv_forall_apply_eq h2 h'
  exact ⟨formAutCongr e fun u v ↦ (he u v).symm⟩

end Representation

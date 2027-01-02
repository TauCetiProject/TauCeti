/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Finsupp.MapRange

/-!
# The graded group underlying the Singer construction

Let `p` be a prime. The mod `p` cohomology of `BC_p`, localized away from its polynomial generator,
is `𝔽₂[x, x⁻¹]` with `|x| = 1` for `p = 2` and `Λ(x) ⊗ 𝔽_p[y, y⁻¹]` with `|x| = 1`, `|y| = 2` for
odd `p`. In both cases there is exactly one monomial `t_r` in each integral degree `r`: it is `x^r`
for `p = 2`, and `t_(2 k) = y^k` and `t_(2 k + 1) = x y^k` for odd `p`.

The Singer construction `R₊(M)` of a module `M` over the mod `p` Steenrod algebra is the suspension
of the tensor product of this ring with `M`. This file defines the underlying group
(`TauCeti.SingerModule`), the finite sums of terms `t_r ⊗ a`, which is thus the same for all primes.
It is functorial and exact in the abelian group `M`, and a grading of `M` induces a grading, in
which `t_r ⊗ a` has degree `r + 1 + |a|`; the summand `1` is the suspension.

The twisted actions of the Steenrod algebras are constructed in
`TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Basic` and
`TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Basic`.

## Main definitions

* `TauCeti.SingerModule`: the group of finite sums of terms `t_r ⊗ a`.
* `TauCeti.SingerModule.single`, `TauCeti.SingerModule.coeff`, `TauCeti.SingerModule.support`: the
  elements `t_r ⊗ a`, the coefficient of `t_r`, and the degrees with nonzero coefficient.
* `TauCeti.SingerModule.shift`: the additive automorphism `t_r ⊗ a ↦ t_(r + t) ⊗ a`.
* `TauCeti.SingerModule.liftAddHom`: the additive maps out of it.
* `TauCeti.SingerModule.directSumEquiv`: the isomorphism with a direct sum `⨁ r, A r` of groups
  which are identified with `M`.
* `TauCeti.SingerModule.mapAddHom`: functoriality for additive maps.
* `TauCeti.SingerModule.grading`: the grading induced by a grading of `M`.
-/

public section

noncomputable section

namespace TauCeti

open Finset

variable {M : Type*} [AddCommGroup M]

/-- The abelian group underlying the Singer construction `R₊(M)`, for every prime: finite sums of
terms `t_r ⊗ a` with `r : ℤ` and `a : M`, where `t_r` is the monomial of degree `r` in the
localized mod `p` cohomology of `BC_p`. For a module `M` over the mod 2 Steenrod algebra, or over
the one at an odd prime, it carries a twisted action of that algebra. -/
def SingerModule (M : Type*) [AddCommGroup M] : Type _ := ℤ →₀ M

namespace SingerModule

/-! ### Elements and coefficients

The declarations of this section are the interface to the underlying type `ℤ →₀ M`. -/

instance : AddCommGroup (SingerModule M) := inferInstanceAs (AddCommGroup (ℤ →₀ M))

/-- The element `t_r ⊗ a`. -/
def single (r : ℤ) : M →+ SingerModule M := Finsupp.singleAddHom r

/-- The coefficient of `t_r`. -/
def coeff (r : ℤ) : SingerModule M →+ M := FunLike.evalAddMonoidHom (ℤ →₀ M) r

/-- The coefficients of `t_r ⊗ a`. -/
theorem coeff_single (r s : ℤ) (a : M) : coeff s (single r a) = if r = s then a else 0 :=
  (Finsupp.single_apply (M := M)).trans (by simp only [eq_comm])

@[simp]
theorem coeff_single_self (r : ℤ) (a : M) : coeff r (single r a) = a := by simp [coeff_single]

@[simp]
theorem coeff_single_of_ne {r s : ℤ} (h : r ≠ s) (a : M) : coeff s (single r a) = 0 := by
  rw [coeff_single, ite_eq_right h]

/-- Elements of the Singer module agree if all their coefficients agree. -/
@[ext]
theorem ext {v w : SingerModule M} (h : ∀ r, coeff r v = coeff r w) : v = w := Finsupp.ext h

/-- Elements of the Singer module agree if their coefficients at all `t_(2 r)` and at all
`t_(2 r + 1)` agree. At an odd prime these are the monomials `y^r` and `x y^r`. -/
theorem ext_two_mul {v w : SingerModule M} (h₀ : ∀ r, coeff (2 * r) v = coeff (2 * r) w)
    (h₁ : ∀ r, coeff (2 * r + 1) v = coeff (2 * r + 1) w) : v = w :=
  ext fun t ↦ by
    obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' t
    exacts [h₀ r, h₁ r]

/-- Additive maps out of the Singer module agree if, for every `r`, their composites with
`a ↦ t_r ⊗ a` agree. -/
@[ext]
theorem addHom_ext {A : Type*} [AddZeroClass A] {f g : SingerModule M →+ A}
    (h : ∀ r, f.comp (single r) = g.comp (single r)) : f = g :=
  Finsupp.addHom_ext' h

/-- To prove a statement for all elements of the Singer module, it suffices to prove it for the
`t_r ⊗ a` and to show that it is closed under addition. -/
@[elab_as_elim]
theorem induction {motive : SingerModule M → Prop} (zero : motive 0)
    (add : ∀ v w, motive v → motive w → motive (v + w)) (single : ∀ r a, motive (single r a))
    (v : SingerModule M) : motive v :=
  Finsupp.induction_linear v zero add single

/-- The finite set of degrees `r` for which the coefficient of `t_r` is nonzero. -/
def support (v : SingerModule M) : Finset ℤ := Finsupp.support v

@[simp]
theorem mem_support_iff {v : SingerModule M} {r : ℤ} : r ∈ support v ↔ coeff r v ≠ 0 :=
  Finsupp.mem_support_iff

/-- An element of the Singer module is the finite sum of its terms `t_r ⊗ v_r`. -/
theorem sum_single_coeff (v : SingerModule M) : ∑ r ∈ support v, single r (coeff r v) = v :=
  Finsupp.sum_single v

/-- The additive automorphism `t_r ⊗ a ↦ t_(r + t) ⊗ a`. For `p = 2`, and for even `t` in general,
it is the multiplication by the monomial `t_t`. -/
def shift (t : ℤ) : SingerModule M ≃+ SingerModule M := Finsupp.domCongr (Equiv.addRight t)

@[simp]
theorem shift_single (t r : ℤ) (a : M) : shift t (single r a) = single (r + t) a :=
  Finsupp.equivMapDomain_single (Equiv.addRight t) r a

@[simp]
theorem coeff_shift (t r : ℤ) (v : SingerModule M) : coeff r (shift t v) = coeff (r - t) v := by
  rw [sub_eq_add_neg]
  exact Finsupp.equivMapDomain_apply (Equiv.addRight t) v r

@[simp]
theorem shift_symm (t : ℤ) : (shift t).symm = shift (M := M) (-t) :=
  AddEquiv.ext fun v ↦ (shift t).symm_apply_eq.2 <| ext fun r ↦ by simp

@[simp]
theorem shift_zero : shift (M := M) 0 = AddEquiv.refl _ :=
  AddEquiv.ext fun v ↦ ext fun r ↦ by simp

@[simp]
theorem shift_shift (s t : ℤ) (v : SingerModule M) : shift s (shift t v) = shift (s + t) v :=
  ext fun r ↦ by simp [sub_sub]

/-- The additive map out of the Singer module given by `t_r ⊗ a ↦ f r a`. -/
def liftAddHom {A : Type*} [AddCommMonoid A] (f : ℤ → M →+ A) : SingerModule M →+ A :=
  Finsupp.liftAddHom f

@[simp]
theorem liftAddHom_single {A : Type*} [AddCommMonoid A] (f : ℤ → M →+ A) (r : ℤ) (a : M) :
    liftAddHom f (single r a) = f r a :=
  Finsupp.liftAddHom_apply_single f r a

/-- Linear maps out of the Singer module, for any module structure on it, agree if they agree on all
`t_r ⊗ a`. The hypothesis is stated on elements because `a ↦ t_r ⊗ a` is not linear over the
Steenrod algebra. -/
@[ext]
theorem linearMap_ext {R A : Type*} [Semiring R] [Module R (SingerModule M)] [AddCommMonoid A]
    [Module R A] {f g : SingerModule M →ₗ[R] A} (h : ∀ r a, f (single r a) = g (single r a)) :
    f = g :=
  LinearMap.toAddMonoidHom_injective <| addHom_ext fun r ↦ AddMonoidHom.ext fun a ↦ by
    simpa using h r a

/-- Coordinates `e r : A r ≃+ M` on a family of groups identify the group underlying the Singer
construction with the direct sum `⨁ r, A r`. The element `t_r ⊗ a` corresponds to the element of
`A r` with coordinate `a`. -/
def directSumEquiv {A : ℤ → Type*} [∀ r, AddCommMonoid (A r)] (e : ∀ r, A r ≃+ M) :
    SingerModule M ≃+ DirectSum ℤ A :=
  (finsuppLEquivDirectSum ℤ M ℤ).toAddEquiv.trans (DirectSum.congrAddEquiv fun r ↦ (e r).symm)

@[simp]
theorem directSumEquiv_single {A : ℤ → Type*} [∀ r, AddCommMonoid (A r)] (e : ∀ r, A r ≃+ M)
    (r : ℤ) (a : M) : directSumEquiv e (single r a) = DirectSum.of A r ((e r).symm a) := by
  -- The element `t_r ⊗ a` is by definition `Finsupp.single r a`.
  change DirectSum.congrAddEquiv (fun r ↦ (e r).symm)
    (finsuppLEquivDirectSum ℤ M ℤ (Finsupp.single r a)) = _
  rw [finsuppLEquivDirectSum_single, DirectSum.lof_eq_of, ← AddEquiv.coe_toAddMonoidHom,
    DirectSum.coe_congrAddEquiv, DirectSum.map_of]
  simp

@[simp]
theorem directSumEquiv_symm_of {A : ℤ → Type*} [∀ r, AddCommMonoid (A r)] (e : ∀ r, A r ≃+ M)
    (r : ℤ) (x : A r) : (directSumEquiv e).symm (DirectSum.of A r x) = single r (e r x) := by
  simp [AddEquiv.symm_apply_eq]

/-! ### Functoriality for additive maps

`mapAddHom` is `Finsupp.mapRange` on the underlying type `ℤ →₀ M`, whose properties are used
here. -/

section MapAddHom

variable {N P : Type*} [AddCommGroup N] [AddCommGroup P]

/-- The additive map between Singer modules induced by an additive map,
`t_r ⊗ a ↦ t_r ⊗ f a`. -/
def mapAddHom (f : M →+ N) : SingerModule M →+ SingerModule N :=
  Finsupp.mapRange.addMonoidHom f

@[simp]
theorem coeff_mapAddHom (f : M →+ N) (r : ℤ) (v : SingerModule M) :
    coeff r (mapAddHom f v) = f (coeff r v) :=
  Finsupp.mapRange_apply (hf := f.map_zero)

@[simp]
theorem mapAddHom_single (f : M →+ N) (r : ℤ) (a : M) :
    mapAddHom f (single r a) = single r (f a) :=
  Finsupp.mapRange_single (hf := f.map_zero)

@[simp]
theorem mapAddHom_id : mapAddHom (.id M) = .id (SingerModule M) :=
  Finsupp.mapRange.addMonoidHom_id

/-- `mapAddHom` is compatible with composition. -/
theorem mapAddHom_comp (g : N →+ P) (f : M →+ N) :
    mapAddHom (g.comp f) = (mapAddHom g).comp (mapAddHom f) :=
  Finsupp.mapRange.addMonoidHom_comp g f

/-- `mapAddHom` commutes with the shifts. -/
@[simp]
theorem mapAddHom_shift (f : M →+ N) (t : ℤ) (v : SingerModule M) :
    mapAddHom f (shift t v) = shift t (mapAddHom f v) :=
  ext fun r ↦ by simp

/-- If `f` annihilates the coefficient of `t_r` in `v`, then `mapAddHom f` removes `r` from the
support of `v`. -/
theorem support_mapAddHom_subset_erase {f : M →+ N} {r : ℤ} {v : SingerModule M}
    (h : f (coeff r v) = 0) : support (mapAddHom f v) ⊆ (support v).erase r := by
  intro s hs
  rw [mem_support_iff, coeff_mapAddHom] at hs
  exact Finset.mem_erase.2 ⟨by rintro rfl; exact hs h, mem_support_iff.2 fun h' ↦ hs (by simp [h'])⟩

/-- `mapAddHom` preserves injective maps. -/
theorem mapAddHom_injective {f : M →+ N} (hf : Function.Injective f) :
    Function.Injective (mapAddHom f) :=
  Finsupp.mapRange_injective f f.map_zero hf

/-- `mapAddHom` preserves surjective maps. -/
theorem mapAddHom_surjective {f : M →+ N} (hf : Function.Surjective f) :
    Function.Surjective (mapAddHom f) :=
  Finsupp.mapRange_surjective f f.map_zero hf

/-- `mapAddHom` preserves exact sequences. -/
theorem mapAddHom_exact {f : M →+ N} {g : N →+ P} (h : Function.Exact f g) :
    Function.Exact (mapAddHom f) (mapAddHom g) :=
  Finsupp.exact_mapRange f.map_zero g.map_zero h

end MapAddHom

/-! ### Grading -/

/-- The grading of the Singer construction induced by a grading `ℳ` of `M`: the element `t_r ⊗ a`
with `a` of degree `e` has degree `r + 1 + e`. -/
def grading (ℳ : ℤ → AddSubgroup M) (d : ℤ) : AddSubgroup (SingerModule M) :=
  ⨅ r, (ℳ (d - 1 - r)).comap (coeff r)

section Grading

variable {ℳ : ℤ → AddSubgroup M} {d : ℤ}

/-- An element has degree `d` if and only if its coefficient of `t_r` has degree `d - 1 - r`. -/
theorem mem_grading_iff {v : SingerModule M} :
    v ∈ grading ℳ d ↔ ∀ r, coeff r v ∈ ℳ (d - 1 - r) := by
  simp [grading, AddSubgroup.mem_iInf]

/-- The element `t_r ⊗ a` has degree `d` if and only if `a` has degree `d - 1 - r`. -/
@[simp]
theorem single_mem_grading_iff {r : ℤ} {a : M} :
    single r a ∈ grading ℳ d ↔ a ∈ ℳ (d - 1 - r) := by
  rw [mem_grading_iff]
  refine ⟨fun h ↦ by simpa using h r, fun h t ↦ ?_⟩
  rw [coeff_single]
  split_ifs with hrt
  · exact hrt ▸ h
  · exact zero_mem _

/-- The map induced by a degree-preserving additive map preserves degrees. -/
theorem mapAddHom_mem_grading {N : Type*} [AddCommGroup N] {𝒩 : ℤ → AddSubgroup N} {f : M →+ N}
    (hf : ∀ e, ∀ a ∈ ℳ e, f a ∈ 𝒩 e) {v : SingerModule M} (hv : v ∈ grading ℳ d) :
    mapAddHom f v ∈ grading 𝒩 d := by
  rw [mem_grading_iff] at hv ⊢
  exact fun r ↦ by simpa using hf _ _ (hv r)

end Grading

section Decomposition

variable (ℳ : ℤ → AddSubgroup M) [DirectSum.Decomposition ℳ]

/-- The elements `t_r ⊗ a` with `a` of degree `e`, as elements of degree `r + 1 + e`. -/
private def singleGrading (r e : ℤ) : ℳ e →+ grading ℳ (r + 1 + e) :=
  ((single r).comp (ℳ e).subtype).codRestrict _ fun a ↦
    single_mem_grading_iff.2 (by simp [show r + 1 + e - 1 - r = e by ring])

/-- The decomposition of an element of the Singer construction into homogeneous components. -/
private def decomposeHom : SingerModule M →+ DirectSum ℤ fun d ↦ grading ℳ d :=
  liftAddHom fun r ↦ (DirectSum.toAddMonoid fun e ↦
    (DirectSum.of (fun d ↦ grading ℳ d) (r + 1 + e)).comp (singleGrading ℳ r e)).comp
      (DirectSum.decomposeAddEquiv ℳ).toAddMonoidHom

private theorem decomposeHom_single (r e d : ℤ) (hd : r + 1 + e = d) (a : M) (ha : a ∈ ℳ e)
    (h : single r a ∈ grading ℳ d) :
    decomposeHom ℳ (single r a) = DirectSum.of (fun d ↦ grading ℳ d) d ⟨single r a, h⟩ := by
  subst hd
  rw [decomposeHom, liftAddHom_single]
  simp [DirectSum.decompose_of_mem ℳ ha, singleGrading]

/-- A grading of `M` induces a grading of the Singer construction. -/
@[no_expose] instance instDecomposition : DirectSum.Decomposition (grading ℳ) :=
  .ofAddHom _ (decomposeHom ℳ)
    (addHom_ext fun r ↦ AddMonoidHom.ext fun a ↦ by
      induction a using DirectSum.Decomposition.inductionOn ℳ with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | @homogeneous e a =>
        have h : single r (a : M) ∈ grading ℳ (r + 1 + e) :=
          single_mem_grading_iff.2 (by simp [show r + 1 + e - 1 - r = e by ring])
        simp [decomposeHom_single ℳ r e _ rfl a a.property h])
    (DirectSum.addHom_ext fun d v ↦ by
      obtain ⟨v, hv⟩ := v
      have h (r : ℤ) : single r (coeff r v) ∈ grading ℳ d :=
        single_mem_grading_iff.2 (mem_grading_iff.1 hv r)
      have hv' : (⟨v, hv⟩ : grading ℳ d) = ∑ r ∈ support v,
          ⟨single r (coeff r v), h r⟩ :=
        Subtype.ext (by simpa using (sum_single_coeff v).symm)
      rw [hv', map_sum, map_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      simp [decomposeHom_single ℳ r _ d (by ring) _ (mem_grading_iff.1 hv r) (h r)])

/-- The coefficient of `t_r` in the component of degree `d` of `v` is the component of degree
`d - 1 - r` of the coefficient of `t_r` in `v`. -/
@[simp]
theorem coeff_decompose (r d : ℤ) (v : SingerModule M) :
    coeff r (DirectSum.decompose (grading ℳ) v d : SingerModule M) =
      DirectSum.decompose ℳ (coeff r v) (d - 1 - r) :=
  DirectSum.map_decompose_shift (grading ℳ) ℳ (coeff r) (fun e ↦ e - 1 - r)
    (fun _ _ h ↦ by lia) (fun _ _ h ↦ mem_grading_iff.1 h r) d v

/-- The component of degree `d` of `t_r ⊗ a` is `t_r ⊗ a'`, where `a'` is the component of degree
`d - 1 - r` of `a`. -/
@[simp]
theorem decompose_single (r d : ℤ) (a : M) :
    (DirectSum.decompose (grading ℳ) (single r a) d : SingerModule M) =
      single r (DirectSum.decompose ℳ a (d - 1 - r) : M) := by
  ext s
  obtain rfl | h := eq_or_ne r s
  · simp
  · simp [h]

variable {ℳ} in
/-- An additive submonoid contains `v` if it contains the terms `t_r ⊗ a` with `a` a homogeneous
component of the coefficient of `t_r` in `v`. -/
theorem mem_of_forall_single_decompose_mem {P : Type*} [SetLike P (SingerModule M)]
    [AddSubmonoidClass P (SingerModule M)] {U : P} {v : SingerModule M}
    (h : ∀ r e, single r (DirectSum.decompose ℳ (coeff r v) e : M) ∈ U) : v ∈ U := by
  classical
  rw [← sum_single_coeff v]
  refine sum_mem fun r _ ↦ ?_
  rw [← DirectSum.sum_support_decompose ℳ (coeff r v), map_sum]
  exact sum_mem fun e _ ↦ h r e

end Decomposition

end SingerModule

end TauCeti

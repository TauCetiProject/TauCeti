/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import TauCeti.Algebra.Coalgebra.Comodule.Antipode
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.RingTheory.RingHom.Pure

/-!
# Quotients of comodule algebras

The quotient by a coaction-stable two-sided ideal inherits a comodule algebra structure, on the
ordinary ideal quotient. Its coaction is characterized on quotient classes by applying
the quotient map to the first tensor factor. The underlying comodule and its laws come
from the quotient by a subcomodule. An equivariant algebra map that vanishes on the ideal descends
to an equivariant map on the quotient (`Ideal.coact_liftₐ`).

Suppose from now on that `H` is flat. The kernel of an equivariant algebra map is a stable ideal
(`AlgHom.coact_mem_map_includeLeft_ker`, in `TauCeti.Algebra.Coalgebra.Comodule.Algebra.Basic`). If
`I` is a stable left ideal and `f` is invariant, the elements `a` with `a * f ∈ I` form a stable
left ideal (`TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_colon_singleton`). For `I = 0` this
is the left annihilator of `f`. If an equivariant map `q : A → C` has this annihilator as its
kernel, then `q a` is invariant if and only if `a * f` is
(`TauCeti.ComoduleAlgebra.map_mem_coinvariants_iff_mul_mem_coinvariants`). For commutative `A` and
`C` and surjective `q`, the invariant multiples of `f` form a finitely generated ideal of the
invariants of `A` if the invariants of `C` are finite over those of `A`
(`TauCeti.ComoduleAlgebra.fg_comap_span_singleton_of_finite`).

If `H` is a commutative Hopf algebra and `A` is commutative, then an idempotent that generates a
stable ideal is invariant (`TauCeti.ComoduleAlgebra.mem_coinvariants_of_isIdempotentElem`). Flatness
of `H` is not needed for this. In particular, if an equivariant map `f` has the kernel `(1 - e)` for
an idempotent `e`, and the inclusion of its range stays injective after the tensor product with `H`,
then `e` is invariant (`AlgHom.mem_coinvariants_of_ker_eq_span`). This holds if the target of `f`
is commutative and faithfully flat over the range
(`AlgHom.mem_coinvariants_of_ker_eq_span_of_faithfullyFlat`).
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

section Quotient

variable {R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The comodule algebra structure on the quotient by a coaction-stable two-sided ideal. -/
@[implicit_reducible]
noncomputable def quotient (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    ComoduleAlgebra R H (A ⧸ I) := by
  let N : Subcomodule R H A := I.toSubcomodule hI
  letI : Comodule R H (A ⧸ I) := Subcomodule.instComoduleQuotient N
  have hcoact (a : A) :
      Comodule.coact (R := R) (C := H) (Ideal.Quotient.mk I a) =
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R H)
          (Comodule.coact (R := R) (C := H) a) := by
    rw [Algebra.TensorProduct.map_apply_eq_map]
    exact N.quotientCoact_mk a
  exact
    { coact_one := by
        rw [← map_one (Ideal.Quotient.mk I), hcoact, coact_one, map_one]
      coact_mul := by
        intro a b
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_mul, hcoact, coact_mul, map_mul, hcoact, hcoact] }

/-- The quotient coaction applies the quotient map to the first tensor factor. -/
@[simp]
theorem quotient_coact_mk (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) (a : A) :
    letI := quotient I hI
    Comodule.coact (R := R) (C := H) (Ideal.Quotient.mk I a) =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a) := by
  rw [Algebra.TensorProduct.map_apply_eq_map]
  exact Subcomodule.quotientCoact_mk _ a

/-- The quotient map intertwines the original and quotient algebra coactions. -/
@[simp]
theorem quotient_coactAlgHom_comp_mk (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    letI := quotient I hI
    (coactAlgHom R H (A ⧸ I)).comp (Ideal.Quotient.mkₐ R I) =
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R H)).comp
        (coactAlgHom R H A) := by
  ext a
  simp only [AlgHom.comp_apply, coactAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    quotient_coact_mk]

/-- An equivariant algebra map that vanishes on a stable ideal `I` descends to an equivariant
algebra map on the quotient by `I`. -/
theorem _root_.Ideal.coact_liftₐ (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H))
    {B : Type*} [Semiring B] [Algebra R B] [Comodule R H B] (f : A →ₐ[R] B)
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (h : ∀ a ∈ I, f a = 0) (x : A ⧸ I) :
    letI := quotient I hI
    Comodule.coact (R := R) (C := H) (Ideal.Quotient.liftₐ I f h x) =
      Algebra.TensorProduct.map (Ideal.Quotient.liftₐ I f h) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) x) := by
  let := quotient I hI
  -- By definition, `A ⧸ I` with the coaction of `quotient I hI` is the comodule quotient of `A` by
  -- `I.toSubcomodule hI`, so the lift to that quotient is a comodule morphism out of `A ⧸ I`.
  let g : Comodule.Hom R H (A ⧸ I) B :=
    (I.toSubcomodule hI).liftQ (f.toComoduleHom hf) fun a ha ↦ by
      rw [LinearMap.mem_ker, AlgHom.toComoduleHom_toLinearMap, AlgHom.toLinearMap_apply]
      rw [Ideal.toSubcomodule_toSubmodule, Submodule.restrictScalars_mem] at ha
      exact h a ha
  refine AlgHom.coact_apply_of_toLinearMap_eq _ (f := g) (LinearMap.ext fun y ↦ ?_) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (Subcomodule.liftQ_apply _ _ _ a).trans <| (f.toComoduleHom_apply hf a).trans
    (Ideal.Quotient.lift_mk I (f : A →+* B) h).symm

end Quotient

section LeftAnnihilator

variable {R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Flat R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] {f : A} (hf : f ∈ coinvariants R H A)
include hf

/-- **The elements that right multiplication by an invariant `f` maps into a stable left ideal form
a stable left ideal**, for a flat bialgebra `H` over a commutative ring. For the zero ideal this is
the left annihilator of `f`. -/
theorem coact_mem_map_includeLeft_colon_singleton {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H))
    {a : A} (ha : a ∈ I.colon {f}) :
    Comodule.coact (R := R) (C := H) a ∈
      (I.colon {f}).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  refine ((I.toSubcomodule hI).comap
    (mulRightHom f hf)).coact_mem_map_includeLeft_of_toSubmodule_eq ?_ ha
  rw [Subcomodule.comap_toSubmodule, Ideal.toSubcomodule_toSubmodule]
  ext b
  simp [Submodule.mem_colon_singleton]

/-- Let `H` be flat, and let `q : A → C` be an equivariant map whose kernel is the left annihilator
of an invariant `f`. Then `q a` is invariant if and only if `a * f` is. -/
theorem map_mem_coinvariants_iff_mul_mem_coinvariants {C : Type*} [Semiring C] [Algebra R C]
    [ComoduleAlgebra R H C] {q : A →ₐ[R] C}
    (hq : ∀ a : A, Comodule.coact (R := R) (C := H) (q a) =
      Algebra.TensorProduct.map q (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (hker : ∀ a, q a = 0 ↔ a * f = 0) {a : A} :
    q a ∈ coinvariants R H C ↔ a * f ∈ coinvariants R H A := by
  let : Ring A := Algebra.semiringToRing R
  let : Ring C := Algebra.semiringToRing R
  have h (a b : A) : q a = q b ↔ a * f = b * f := by
    rw [← sub_eq_zero, ← map_sub, hker, sub_mul, sub_eq_zero]
  let q' := q.toComoduleHom hq
  let m := mulRightHom f hf
  have hqm : Function.FactorsThrough m q' := fun a b ↦ by simpa [q', m] using (h a b).1
  have hmq : Function.FactorsThrough q' m := fun a b ↦ by simpa [q', m] using (h a b).2
  rw [mem_coinvariants_iff_mem_fixedSubcomodule, mem_coinvariants_iff_mem_fixedSubcomodule]
  exact ⟨fun ha ↦ by simpa [m] using
      q'.mem_fixedSubcomodule_of_factorsThrough m hqm (m := a) (by simpa [q'] using ha),
    fun ha ↦ by simpa [q'] using
      m.mem_fixedSubcomodule_of_factorsThrough q' hmq (m := a) (by simpa [m] using ha)⟩

end LeftAnnihilator

section Annihilator

variable {R H A C : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Flat R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [CommRing C] [Algebra R C]
  [ComoduleAlgebra R H C]

/-- Let `H` be flat, and let `q : A → C` be a surjective equivariant map of commutative comodule
algebras whose kernel is the annihilator of an invariant `f`. If the invariants of `C` are finite
over those of `A`, then the ideal of the invariants of `A` that are multiples of `f` is finitely
generated. -/
theorem fg_comap_span_singleton_of_finite {f : A} (hf : f ∈ coinvariants R H A) {q : A →ₐ[R] C}
    (hq : ∀ a : A, Comodule.coact (R := R) (C := H) (q a) =
      Algebra.TensorProduct.map q (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (hs : Function.Surjective q) (hker : ∀ a, q a = 0 ↔ a * f = 0)
    (hfin : (coinvariantsMap q hq).Finite) :
    ((Ideal.span {f}).comap (algebraMap (coinvariants R H A) A)).FG := by
  classical
  -- `AlgHom.Finite` is by definition finiteness of the ring homomorphism.
  have hfin' : (coinvariantsMap q hq).toRingHom.Finite := hfin
  algebraize [(coinvariantsMap q hq).toRingHom]
  have halg (r : coinvariants R H A) :
      (algebraMap (coinvariants R H A) (coinvariants R H C) r : C) = q r := by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_coinvariantsMap]
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := coinvariants R H A) (M := coinvariants R H C)
  -- If `l c` is a preimage of `c`, the elements `l c * f` for `c` in `s` generate the ideal.
  choose l hl using fun c : coinvariants R H C ↦ hs c
  have hl' (c : coinvariants R H C) : l c * f ∈ coinvariants R H A :=
    (map_mem_coinvariants_iff_mul_mem_coinvariants hf hq hker).1 (hl c ▸ c.property)
  refine ⟨s.image fun c ↦ ⟨l c * f, hl' c⟩, le_antisymm (Ideal.span_le.2 ?_) fun y hy ↦ ?_⟩
  · intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hy)
  have hqb : q b ∈ coinvariants R H C :=
    (map_mem_coinvariants_iff_mul_mem_coinvariants hf hq hker).2 (hb ▸ y.property)
  obtain ⟨r, hr⟩ := Submodule.mem_span_finset'.1
    (hs' ▸ Submodule.mem_top : (⟨q b, hqb⟩ : coinvariants R H C) ∈ Submodule.span _ (s : Set _))
  have hy' : y = ∑ c : s, r c * ⟨l c * f, hl' c⟩ := by
    apply Subtype.ext
    have h0 : (b - ∑ c : s, (r c : A) * l c) * f = 0 := (hker _).1 <| by
      rw [map_sub, map_sum, sub_eq_zero]
      simpa [Algebra.smul_def, halg, hl] using
        (congrArg Subtype.val hr).symm
    rw [sub_mul, sub_eq_zero, hb, Finset.sum_mul] at h0
    simpa [mul_assoc] using h0
  rw [hy']
  exact sum_mem fun c _ ↦ Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_image_of_mem _ c.property))

end Annihilator

section Idempotent

/-- **An idempotent that generates a stable ideal is invariant.** Let the affine group scheme
`Spec H` act on `Spec A`, and let `e` be an idempotent of `A` such that the ideal `(e)` is stable
under the coaction. Then `e` is a coinvariant. Geometrically, an open and closed subscheme that the
action maps into itself has an invariant indicator function. -/
theorem mem_coinvariants_of_isIdempotentElem {R H A : Type*} [CommSemiring R] [CommSemiring H]
    [HopfAlgebra R H] [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A] {e : A}
    (he : IsIdempotentElem e)
    (h : Comodule.coact (R := R) (C := H) e ∈
      (Ideal.span {e}).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    e ∈ coinvariants R H A := by
  -- The shear `θ`, `h ⊗ a ↦ (1 ⊗ h) * coact a`, is an algebra isomorphism that takes `1 ⊗ e` to
  -- `coact e`.
  let θ : H ⊗[R] A →ₐ[R] A ⊗[R] H := Algebra.TensorProduct.lift
    Algebra.TensorProduct.includeRight (coactAlgHom R H A) fun _ _ ↦ .all _ _
  have hθ (t : H ⊗[R] A) : θ t = Comodule.mulCoactEquiv R H A t := by
    rw [Comodule.mulCoactEquiv_apply]
    induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul h a =>
      simp only [θ, Algebra.TensorProduct.lift_tmul, coactAlgHom_apply, Comodule.mulCoact_tmul]
      induction Comodule.coact (R := R) (C := H) a with
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
      | tmul b c => simp
  have hx : (e ⊗ₜ 1) * Comodule.coact (R := R) (C := H) e = Comodule.coact e := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    rw [← hc]
    simp only [AlgHom.coe_toRingHom, Algebra.TensorProduct.includeLeft_apply]
    rw [mul_comm c, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, he.eq, one_mul]
  -- `z = ∑ S(e₁) ⊗ e₀` is the preimage of `e ⊗ 1` under `θ`. It is a multiple of `1 ⊗ e`. So
  -- `e ⊗ 1` is a multiple of `coact e`, and conversely by `hx`.
  let z := (Comodule.mulCoactEquiv R H A).symm (e ⊗ₜ 1)
  have hz : (1 ⊗ₜ e) * z = z := by
    have h (t : A ⊗[R] H) : Comodule.antipodeShear R H A (((e ⊗ₜ 1) * t) ⊗ₜ 1) =
        (1 ⊗ₜ e) * Comodule.antipodeShear R H A (t ⊗ₜ 1) := by
      induction t with
      | add t t' ht ht' => simp only [mul_add, map_add, TensorProduct.add_tmul, ht, ht']
      | tmul a c => simp
    simp only [z]
    rw [Comodule.mulCoactEquiv_symm_tmul, ← h, hx]
  have hθz : θ z = e ⊗ₜ 1 := by rw [hθ, LinearEquiv.apply_symm_apply]
  have hθe : θ (1 ⊗ₜ e) = Comodule.coact (R := R) (C := H) e := by
    simp [θ, ← Algebra.TensorProduct.one_def]
  rw [mem_coinvariants, ← hx, mul_comm, ← hθe, ← hθz, ← map_mul, hz]

/-- **An idempotent that cuts out the range of an equivariant map is invariant.** Let `f : A → B` be
an equivariant algebra map such that the inclusion of the range of `f` into `B` stays injective
after the tensor product with `H`, for example with `H` flat. If the kernel of `f` is generated by
`1 - e` for an idempotent `e`, then `e` is a coinvariant. -/
theorem _root_.AlgHom.mem_coinvariants_of_ker_eq_span {R H A B : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [Semiring B] [Algebra R B]
    [Comodule R H B] (f : A →ₐ[R] B)
    (hinj : Function.Injective (f.range.val.toLinearMap.rTensor H))
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    {e : A} (he : IsIdempotentElem e) (hker : RingHom.ker (f : A →+* B) = Ideal.span {1 - e}) :
    e ∈ coinvariants R H A := by
  have h : 1 - e ∈ coinvariants R H A := by
    refine mem_coinvariants_of_isIdempotentElem he.one_sub ?_
    rw [← hker]
    exact f.coact_mem_map_includeLeft_ker_of_injective_rTensor hinj hf
      (hker ▸ Ideal.mem_span_singleton_self _)
  simpa using sub_mem (one_mem _) h

/-- **An idempotent that cuts out the range of an equivariant map is invariant**, if the target is
faithfully flat over the range. Let `f : A → B` be an equivariant map of algebras such that `B` is
commutative and faithfully flat over the range of `f`. If the kernel of `f` is generated by `1 - e`
for an idempotent `e`, then `e` is a coinvariant. Flatness of `H` is not needed. -/
theorem _root_.AlgHom.mem_coinvariants_of_ker_eq_span_of_faithfullyFlat {R H A B : Type*}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
    [CommRing B] [Algebra R B] [Comodule R H B] (f : A →ₐ[R] B) [Module.FaithfullyFlat f.range B]
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    {e : A} (he : IsIdempotentElem e) (hker : RingHom.ker (f : A →+* B) = Ideal.span {1 - e}) :
    e ∈ coinvariants R H A :=
  f.mem_coinvariants_of_ker_eq_span (f.range.isPure_val_of_faithfullyFlat.rTensor_injective H) hf
    he hker

end Idempotent

end TauCeti.ComoduleAlgebra

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Quotients of comodule algebras

The quotient by a coaction-stable two-sided ideal inherits a comodule algebra structure, on the
ordinary ideal quotient. Its coaction is characterized on quotient classes by applying
the quotient map to the first tensor factor. The underlying comodule and its laws come
from the quotient by a subcomodule. An equivariant algebra map that vanishes on the ideal descends
to an equivariant map on the quotient (`Ideal.coact_liftₐ`).

If `H` is flat, the kernel of an equivariant algebra map is such an ideal
(`AlgHom.coact_mem_map_includeLeft_ker`). The left annihilator of an invariant element `f` is a
stable left ideal (`TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_colon_singleton`), which is
two-sided if `A` is commutative. If an equivariant map `q : A → C` has this annihilator as its
kernel, then `q a` is invariant if and only if `a * f` is
(`TauCeti.ComoduleAlgebra.map_mem_coinvariants_iff_mul_mem_coinvariants`). For commutative `A` and
`C` and surjective `q`, the invariant multiples of `f` form a finitely generated ideal of the
invariants of `A` if the invariants of `C` are finite over those of `A`
(`TauCeti.ComoduleAlgebra.fg_comap_span_singleton_of_finite`).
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
  let N : Subcomodule R H A := idealSubcomodule I hI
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
  -- `idealSubcomodule I hI`, so the lift to that quotient is a comodule morphism out of `A ⧸ I`.
  let g : Comodule.Hom R H (A ⧸ I) B :=
    (idealSubcomodule I hI).liftQ (f.toComoduleHom hf) fun a ha ↦ by
      rw [LinearMap.mem_ker, AlgHom.toComoduleHom_toLinearMap, AlgHom.toLinearMap_apply]
      exact h a (mem_idealSubcomodule.1 (Subcomodule.mem_toSubmodule.1 ha))
  refine AlgHom.coact_apply_of_toLinearMap_eq _ (f := g) (LinearMap.ext fun y ↦ ?_) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (Subcomodule.liftQ_apply _ _ _ a).trans <| (f.toComoduleHom_apply hf a).trans
    (Ideal.Quotient.lift_mk I (f : A →+* B) h).symm

end Quotient

section Kernel

variable {R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Flat R H]

/-- **The kernel of an equivariant algebra map is a stable ideal**, for a flat bialgebra `H` over a
commutative ring. The coactions need not be multiplicative. -/
theorem _root_.AlgHom.coact_mem_map_includeLeft_ker [Semiring A] [Algebra R A] [Comodule R H A]
    {B : Type*} [Semiring B] [Algebra R B] [Comodule R H B] (f : A →ₐ[R] B)
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    {a : A} (ha : a ∈ RingHom.ker (f : A →+* B)) :
    Comodule.coact (R := R) (C := H) a ∈
      (RingHom.ker (f : A →+* B)).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  refine (f.toComoduleHom hf).ker.coact_mem_map_includeLeft_of_toSubmodule_eq ?_ ha
  ext b
  simp

variable [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] {f : A} (hf : f ∈ coinvariants R H A)
include hf

/-- **The left annihilator of an invariant element is a stable left ideal**, for a flat bialgebra
`H` over a commutative ring. -/
theorem coact_mem_map_includeLeft_colon_singleton {a : A} (ha : a ∈ (⊥ : Ideal A).colon {f}) :
    Comodule.coact (R := R) (C := H) a ∈
      ((⊥ : Ideal A).colon {f}).map
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  refine (Comodule.Hom.ker (mulRightHom f hf)).coact_mem_map_includeLeft_of_toSubmodule_eq ?_ ha
  ext b
  rw [Subcomodule.mem_toSubmodule, Comodule.Hom.mem_ker, mulRightHom_apply,
    Submodule.restrictScalars_mem, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]

/-- Let `q : A → C` be an equivariant map whose kernel is the left annihilator of an invariant `f`.
Then `q a` is invariant if and only if `a * f` is. -/
theorem map_mem_coinvariants_iff_mul_mem_coinvariants {C : Type*} [Semiring C] [Algebra R C]
    [ComoduleAlgebra R H C] {q : A →ₐ[R] C}
    (hq : ∀ a : A, Comodule.coact (R := R) (C := H) (q a) =
      Algebra.TensorProduct.map q (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (hker : ∀ a, q a = 0 ↔ a * f = 0) {a : A} :
    q a ∈ coinvariants R H C ↔ a * f ∈ coinvariants R H A := by
  let : Ring A := Algebra.semiringToRing R
  let : Ring C := Algebra.semiringToRing R
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup R
  let m := mulRightHom f hf
  -- By flatness, `q ⊗ H` and `(· * f) ⊗ H` have the same kernel.
  have h : LinearMap.ker q.toLinearMap = LinearMap.ker m.toLinearMap := by
    ext b
    simpa [m] using hker b
  have hH : LinearMap.ker (q.toLinearMap.rTensor H) =
      LinearMap.ker (m.toLinearMap.rTensor H) := by
    rw [(Module.Flat.rTensor_exact H (LinearMap.exact_subtype_ker_map _)).linearMap_ker_eq,
      (Module.Flat.rTensor_exact H (LinearMap.exact_subtype_ker_map _)).linearMap_ker_eq, h]
  have key := SetLike.ext_iff.1 hH (Comodule.coact (R := R) (C := H) a - a ⊗ₜ[R] 1)
  -- They send `coact a` to `coact (q a)` and to `coact (a * f)`, since both maps are equivariant.
  have hqa : q.toLinearMap.rTensor H (Comodule.coact a) = Comodule.coact (q a) :=
    (q.rTensor_toLinearMap_apply H _).trans (hq a).symm
  have hma : m.toLinearMap.rTensor H (Comodule.coact a) = Comodule.coact (a * f) := by
    rw [LinearMap.rTensor_def, m.map_coact_apply, mulRightHom_apply]
  simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero, hqa, hma, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, Comodule.Hom.coe_toLinearMap, m, mulRightHom_apply,
    mem_coinvariants] using key

end Kernel

section Annihilator

variable {R H A C : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Flat R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [CommRing C] [Algebra R C]
  [ComoduleAlgebra R H C]

/-- Let `q : A → C` be a surjective equivariant map of commutative comodule algebras whose kernel is
the annihilator of an invariant `f`. If the invariants of `C` are finite over those of `A`, then the
ideal of the invariants of `A` that are multiples of `f` is finitely generated. -/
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

end TauCeti.ComoduleAlgebra

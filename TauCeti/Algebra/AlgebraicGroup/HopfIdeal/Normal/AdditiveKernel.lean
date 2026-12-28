/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Primitive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap

/-!
# The common kernel of the additive characters of a closed subgroup

Let `N` be the closed subgroup of an affine group `G` cut out by a Hopf ideal `I`. This file studies
all homomorphisms `N → 𝔾ₐ` at once, where `TauCeti.HopfIdeal.IsNormal.comapOfSurjective_ofPrimitive`
treats a single one on which `G` acts through a function.

Over a field, if `N` is normal, then `G` acts linearly on the vector space of homomorphisms
`N → 𝔾ₐ`, which may have infinite dimension. The action is algebraic: for every homomorphism
`x : N → 𝔾ₐ` there are finitely many functions `cᵢ` on `G` and homomorphisms `xᵢ : N → 𝔾ₐ` with

```text
x (g n g⁻¹) = ∑ᵢ cᵢ(g) xᵢ(n)
```

for all points `g` of `G` and `n` of `N`. Hence the common kernel of all homomorphisms `N → 𝔾ₐ` is a
normal closed subgroup of `G`.

As in `TauCeti.HopfIdeal.convMul_apply_of_isPrimitiveElem`, a homomorphism `N → 𝔾ₐ` is given by a
function on `G` whose restriction to `N` is primitive.

## Main declarations

In the `TauCeti.HopfIdeal` namespace:

* `IsNormal.exists_conj_apply_eq_sum`: the formula above.
* `additiveKernel`: the Hopf ideal of the common kernel.
* `mem_quotientPointsSubgroup_additiveKernel_iff`: its points.
* `additiveKernel_le_iff`: its universal property.
* `IsNormal.additiveKernel`: the common kernel is normal in `G`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k} {I : HopfIdeal k H}

/-- The function `(g, n) ↦ f (g n g⁻¹)` on `G × N`. -/
private noncomputable def conjFunction (I : HopfIdeal k H) (f : H) :
    H ⊗[k] CommHopfAlgCat.quotient H I :=
  Algebra.TensorProduct.map (AlgHom.id k H) (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom
    (HopfAlgebra.conjugationAlgHom (R := k) f)

/-- The value of `(g, n) ↦ f (g n g⁻¹)` at the pair of points given by a homomorphism `φ` out of the
functions on `G × N`. -/
private theorem apply_conjFunction (f : H) {A : Type w} [CommRing A] [Algebra k A]
    (φ : H ⊗[k] CommHopfAlgCat.quotient H I →ₐ[k] A) :
    φ (conjFunction I f) =
      (toConv (φ.comp Algebra.TensorProduct.includeLeft) *
        BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H I).hom
          (toConv (φ.comp Algebra.TensorProduct.includeRight)) *
        (toConv (φ.comp Algebra.TensorProduct.includeLeft))⁻¹).ofConv f := by
  have h := congr($(HopfAlgebra.comp_conjugationAlgHom (R := k) (H := H)
    (φ.comp (Algebra.TensorProduct.map (AlgHom.id k H)
      (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom))) f)
  rw [AlgHom.comp_assoc φ _ Algebra.TensorProduct.includeLeft,
    AlgHom.comp_assoc φ _ Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id] at h
  rw [BialgHom.mapDomain_apply, ofConv_toConv]
  exact h

/-- The function `(g, n) ↦ f (g n g⁻¹)` on `G × N` is additive in `n` if `f` is additive on `N`. -/
private theorem map_conjFunction_eq_add (hI : I.IsNormal) {f : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f))
    {B : Type v} [CommRing B] [Algebra k B] {ψ ψ₁ ψ₂ : CommHopfAlgCat.quotient H I →ₐ[k] B}
    (h : toConv ψ = toConv ψ₁ * toConv ψ₂) :
    Algebra.TensorProduct.map (AlgHom.id k H) ψ (conjFunction I f) =
      Algebra.TensorProduct.map (AlgHom.id k H) ψ₁ (conjFunction I f) +
        Algebra.TensorProduct.map (AlgHom.id k H) ψ₂ (conjFunction I f) := by
  have hconj (g : WithConv (H →ₐ[k] H ⊗[k] B))
      (n : WithConv (CommHopfAlgCat.quotient H I →ₐ[k] H ⊗[k] B)) :
      g * BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H I).hom n * g⁻¹ ∈
        CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k (H ⊗[k] B)) :=
    (CommHopfAlgCat.quotientPointsSubgroup_normal H I hI _).conj_mem _
      ((_root_.CommHopfAlgCat.range_mapDomain_mkQuotient ..).le ⟨n, rfl⟩) g
  have h' : toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] H ⊗[k] B).comp ψ) =
      toConv (Algebra.TensorProduct.includeRight.comp ψ₁) *
        toConv (Algebra.TensorProduct.includeRight.comp ψ₂) := by
    simpa only [map_mul, AlgHom.mapValue_apply, ofConv_toConv] using
      congrArg (AlgHom.mapValue (Algebra.TensorProduct.includeRight : B →ₐ[k] H ⊗[k] B)) h
  have key (χ : CommHopfAlgCat.quotient H I →ₐ[k] B) :
      Algebra.TensorProduct.map (AlgHom.id k H) χ (conjFunction I f) =
        (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] B) *
          BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H I).hom
            (toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] H ⊗[k] B).comp χ)) *
          (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] B))⁻¹).ofConv f := by
    have h := apply_conjFunction f (Algebra.TensorProduct.map (AlgHom.id k H) χ)
    rwa [Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
      AlgHom.comp_id] at h
  rw [key, key, key, h', map_mul,
    ← convMul_apply_of_isPrimitiveElem hf (hconj _ _) (hconj _ _), conj_mul]

/-- **The action of a group on the additive characters of a normal subgroup is algebraic.** Let `N`
be a normal closed subgroup of `G`, cut out by `I`, and let `f` be a function on `G` whose
restriction to `N` is a homomorphism `N → 𝔾ₐ`. Then `f (g n g⁻¹)` is a finite sum of products
`c(g) x(n)`, where each `c` is a function on `G` and each `x` restricts to a homomorphism
`N → 𝔾ₐ`. -/
theorem IsNormal.exists_conj_apply_eq_sum (hI : I.IsNormal) {f : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f)) :
    ∃ (m : ℕ) (c x : Fin m → H),
      (∀ i, _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom (x i))) ∧
      ∀ {A : Type w} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A))
        {n : WithConv (H →ₐ[k] A)},
        n ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k A) →
          (g * n * g⁻¹).ofConv f = ∑ i, g.ofConv (c i) * n.ofConv (x i) := by
  let Q := CommHopfAlgCat.quotient H I
  let q : H →ₐc[k] Q := (CommHopfAlgCat.mkQuotient H I).hom
  let F : H ⊗[k] Q := conjFunction I f
  classical
  let b := Module.Basis.ofVectorSpace k H
  -- The coefficients of `F` in a basis of the functions on `G` are functions on `N`.
  let z := TensorProduct.equivFinsuppOfBasisLeft (N := Q) b F
  have hcoeff (ψ : Q →ₐ[k] Q ⊗[k] Q) (y : H ⊗[k] Q) (i) :
      TensorProduct.equivFinsuppOfBasisLeft b
        (Algebra.TensorProduct.map (AlgHom.id k H) ψ y) i =
          ψ (TensorProduct.equivFinsuppOfBasisLeft b y i) := by
    induction y with
    | add y y' hy hy' => simp only [map_add, add_apply, hy, hy']
    | tmul a c => simp
  have hcomul : toConv (_root_.Bialgebra.comulAlgHom k Q) =
      toConv Algebra.TensorProduct.includeLeft * toConv Algebra.TensorProduct.includeRight := by
    simpa only [AlgHom.id_comp] using
      AlgHom.toConv_comp_comulAlgHom (AlgHom.id k (Q ⊗[k] Q))
  have hz (i) : _root_.Bialgebra.IsPrimitiveElem k (z i) := by
    rw [_root_.Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
    have h := congr(TensorProduct.equivFinsuppOfBasisLeft b
      $(map_conjFunction_eq_add hI hf hcomul) i)
    simp only [map_add, add_apply, hcoeff] at h
    exact h.trans (add_comm _ _)
  choose x hx using fun i ↦ CommHopfAlgCat.mkQuotient_surjective H I (z i)
  let e := z.support.equivFin
  refine ⟨_, fun i ↦ b (e.symm i), fun i ↦ x (e.symm i), fun i ↦ (hx _).symm ▸ hz _, ?_⟩
  intro A _ _ g n hn
  have hF : F = ∑ i ∈ z.support, b i ⊗ₜ[k] z i := by
    rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply F,
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    rfl
  let n' : Q →ₐ[k] A := (CommHopfAlgCat.liftQuotientPoint H I (CommAlgCat.of k A) n
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I (CommAlgCat.of k A) n).mp hn)).ofConv
  have hn' (y : H) : n' (q y) = n.ofConv y :=
    CommHopfAlgCat.liftQuotientPoint_mk H I (CommAlgCat.of k A) n _ y
  have h : Algebra.TensorProduct.productMap g.ofConv n' F = (g * n * g⁻¹).ofConv f := by
    refine (apply_conjFunction f _).trans ?_
    rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right,
      toConv_ofConv]
    congr 4
    exact WithConv.ofConv_injective (AlgHom.ext fun y ↦
      (BialgHom.mapDomain_apply_apply ..).trans (hn' y))
  rw [← h, hF, map_sum, ← Finset.sum_coe_sort, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, ← hx, hn']

end Field

section Kernel

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- The common kernel of all homomorphisms `N → 𝔾ₐ`, for the closed subgroup `N` of `G` cut out by
`I`, as a closed subgroup of `G`. -/
noncomputable def additiveKernel (I : HopfIdeal R H) : HopfIdeal R H :=
  ⨆ f : {f : H // _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f)},
    (ofPrimitive f.property).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
      (CommHopfAlgCat.mkQuotient_surjective H I)

/-- The points of the common kernel of the homomorphisms `N → 𝔾ₐ` are the points of `N` at which
every function restricting to such a homomorphism vanishes. -/
theorem mem_quotientPointsSubgroup_additiveKernel_iff {I : HopfIdeal R H} (A : CommAlgCat.{w} R)
    (n : HopfAlgebra.points (R := R) (H := H) A) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H I.additiveKernel A ↔
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ∧
        ∀ f : H, _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f) →
          n.ofConv f = 0 := by
  rw [additiveKernel, _root_.CommHopfAlgCat.quotientPointsSubgroup_iSup, Subgroup.mem_iInf]
  have key {f : H} (hf) :=
    mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff (I := I) (f := f) hf A n
  have h0 : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom 0) := by
    rw [map_zero]; exact .zero
  exact ⟨fun h ↦ ⟨((key h0).mp (h ⟨0, h0⟩)).1,
      fun f hf ↦ ((key hf).mp (h ⟨f, hf⟩)).2⟩,
    fun h f ↦ (key f.property).mpr ⟨h.1, h.2 f f.property⟩⟩

/-- A function restricting to a homomorphism `N → 𝔾ₐ` lies in the Hopf ideal of the common
kernel. -/
theorem mem_additiveKernel_of_isPrimitiveElem {I : HopfIdeal R H} {f : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f)) :
    f ∈ I.additiveKernel := by
  rw [← mem_toIdeal, additiveKernel, iSup_toIdeal]
  refine Ideal.mem_iSup_of_mem ⟨f, hf⟩ ?_
  rw [mem_toIdeal]
  exact mem_comapOfSurjective.mpr (self_mem_ofPrimitive hf)

/-- The common kernel of the homomorphisms `N → 𝔾ₐ` is contained in `N`. -/
theorem le_additiveKernel (I : HopfIdeal R H) : I ≤ I.additiveKernel := fun x hx ↦
  mem_additiveKernel_of_isPrimitiveElem (by
    rw [(CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx]; exact .zero)

/-- **Universal property of the common kernel.** The common kernel of the homomorphisms `N → 𝔾ₐ` is
the largest closed subgroup on which every function restricting to such a homomorphism vanishes. -/
theorem additiveKernel_le_iff {I J : HopfIdeal R H} :
    I.additiveKernel ≤ J ↔
      ∀ f : H, _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f) →
        f ∈ J := by
  refine ⟨fun h f hf ↦ h (mem_additiveKernel_of_isPrimitiveElem hf), fun h ↦ ?_⟩
  have hIJ : I ≤ J := fun x hx ↦ h x (by
    rw [(CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx]; exact .zero)
  rw [← toIdeal_le_toIdeal, additiveKernel, iSup_toIdeal, iSup_le_iff]
  rintro ⟨f, hf⟩ x hx
  rw [mem_toIdeal, mem_comapOfSurjective, mem_ofPrimitive, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, ha⟩ := hx
  obtain ⟨a, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H I a
  have hx : x - a * f ∈ I := by
    rw [← CommHopfAlgCat.mkQuotient_eq_zero_iff H I, map_sub, map_mul, ha, sub_self]
  simpa using add_mem (mem_toIdeal.mpr (hIJ hx))
    (J.toIdeal.mul_mem_left a (mem_toIdeal.mpr (h f hf)))

end Kernel

/-- **The common kernel of the additive characters of a normal subgroup is normal** in the ambient
group, over a field. -/
theorem IsNormal.additiveKernel {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}
    {I : HopfIdeal k H} (hI : I.IsNormal) : I.additiveKernel.IsNormal := by
  refine (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H _).mpr fun A ↦
    ⟨fun n hn g ↦ ?_⟩
  rw [mem_quotientPointsSubgroup_additiveKernel_iff] at hn ⊢
  refine ⟨(CommHopfAlgCat.quotientPointsSubgroup_normal H I hI A).conj_mem n hn.1 g,
    fun f hf ↦ ?_⟩
  obtain ⟨m, c, x, hx, h⟩ := hI.exists_conj_apply_eq_sum hf
  rw [h g hn.1]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hn.2 _ (hx i), mul_zero]

end TauCeti.HopfIdeal

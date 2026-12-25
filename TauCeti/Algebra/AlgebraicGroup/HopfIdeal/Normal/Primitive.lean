/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Primitive

/-!
# Additive characters of closed subgroups

Let `N` be the closed subgroup of an affine group `G` cut out by a Hopf ideal `I`. A function `f` on
`G` whose restriction to `N` is a primitive element of the coordinate algebra of `N` is a
homomorphism `N → 𝔾ₐ`. This file gives its values on products, inverses and the identity, and
describes the points of its kernel. If `N` is normal and `G` acts on the homomorphism through a
function, then the kernel is normal in `G`.

## Main declarations

In the `TauCeti.HopfIdeal` namespace:

* `mul_apply_of_isPrimitiveElem`, `one_apply_of_isPrimitiveElem` and `inv_apply_of_isPrimitiveElem`:
  the values of `f` at points of `N`.
* `mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff`: the points of the kernel.
* `IsNormal.comapOfSurjective_ofPrimitive`: the kernel of a homomorphism on which `G` acts through a
  function is normal in `G`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

section Points

variable {I : HopfIdeal R H} {f : H} {A : Type w} [CommRing A] [Algebra R A]
  {m n : WithConv (H →ₐ[R] A)}

/-- A function whose restriction to a closed subgroup is primitive is additive on its points. -/
theorem mul_apply_of_isPrimitiveElem
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f))
    (hm : m ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A))
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    (m * n).ofConv f = m.ofConv f + n.ofConv f := by
  rw [← SetLike.mem_coe, ← _root_.CommHopfAlgCat.range_mapDomain_mkQuotient] at hm hn
  obtain ⟨m, rfl⟩ := hm
  obtain ⟨n, rfl⟩ := hn
  rw [← map_mul, BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, AlgHom.convMul_apply, hf.comul_eq_tmul_add_tmul]
  simp [add_comm]

/-- A function whose restriction to a closed subgroup is primitive vanishes at the identity. -/
theorem one_apply_of_isPrimitiveElem
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f)) :
    (1 : WithConv (H →ₐ[R] A)).ofConv f = 0 := by
  simpa using mul_apply_of_isPrimitiveElem hf (A := A) (one_mem _) (one_mem _)

/-- A function whose restriction to a closed subgroup is primitive takes opposite values at inverse
points. -/
theorem inv_apply_of_isPrimitiveElem
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f))
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    n⁻¹.ofConv f = -n.ofConv f := by
  rw [eq_neg_iff_add_eq_zero, ← mul_apply_of_isPrimitiveElem hf (inv_mem hn) hn, inv_mul_cancel,
    one_apply_of_isPrimitiveElem hf]

end Points

/-- Let `f` restrict to a primitive element on the closed subgroup `N` cut out by `I`, so that it is
a homomorphism `N → 𝔾ₐ`. The points of its kernel are the points of `N` at which `f` vanishes. -/
theorem mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff {I : HopfIdeal R H} {f : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f))
    (A : CommAlgCat.{w} R) (n : HopfAlgebra.points (R := R) (H := H) A) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H ((ofPrimitive hf).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H I).hom (CommHopfAlgCat.mkQuotient_surjective H I)) A ↔
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ∧ n.ofConv f = 0 := by
  constructor
  · intro hn
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hn ⊢
    refine ⟨fun x hx ↦ hn x (mem_comapOfSurjective.mpr ?_),
      hn f (mem_comapOfSurjective.mpr (self_mem_ofPrimitive hf))⟩
    rw [(CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx]
    exact zero_mem _
  · rintro ⟨⟨μ, rfl⟩, hnf⟩
    refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H _ _ _).mpr fun x hx ↦ ?_
    have hv (z : H) := CommHopfAlgCat.quotientPointsHom_apply_apply H I A μ z
    refine (hv x).trans ?_
    exact (ofPrimitive_le_ker_iff hf μ.ofConv).mpr ((hv f).symm.trans hnf)
      (mem_comapOfSurjective.mp hx)

/-- **The kernel of a primitive weight vector is normal.** Let `N` be a normal closed subgroup of
`G`, and let `x : N → 𝔾ₐ` be a homomorphism on which `G` acts through a function `c`, that is
`x (g n g⁻¹) = c(g) x(n)`. Then the kernel of `x` is normal in `G`. -/
theorem IsNormal.comapOfSurjective_ofPrimitive {I : HopfIdeal R H} (hI : I.IsNormal) {f c : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f))
    (hc : ∀ (A : CommAlgCat.{v} R) (g n : HopfAlgebra.points (R := R) (H := H) A),
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
        (g * n * g⁻¹).ofConv f = g.ofConv c * n.ofConv f) :
    ((ofPrimitive hf).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
      (CommHopfAlgCat.mkQuotient_surjective H I)).IsNormal := by
  refine (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H _).mpr fun A ↦
    ⟨fun n hn g ↦ ?_⟩
  rw [mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff] at hn ⊢
  exact ⟨((CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H I).mp hI A).conj_mem n
    hn.1 g, by rw [hc A g n hn.1, hn.2, mul_zero]⟩

end TauCeti.HopfIdeal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Primitive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap

/-!
# Additive characters of closed subgroups

Let `N` be the closed subgroup of an affine group `G` cut out by a Hopf ideal `I`. A function `f` on
`G` whose restriction to `N` is a primitive element of the coordinate algebra of `N` is a
homomorphism `N → 𝔾ₐ`. This file gives its values on products, inverses and the identity, and
describes the points of its kernel. If `N` is normal and `G` acts on the homomorphism through a
function (`HasWeight`), then the kernel is normal in `G`.

## Main declarations

In the `TauCeti.HopfIdeal` namespace:

* `convMul_apply_of_isPrimitiveElem`, `convOne_apply_of_isPrimitiveElem` and
  `convInv_apply_of_isPrimitiveElem`: the values of `f` at points of `N`.
* `HasWeight`: `G` acts on the restriction of `f` to `N` through a function `c`, that is
  `f (g n g⁻¹) = c(g) f(n)`.
* `hasWeight_iff_universal`: it is enough to check this at the universal pair of points, with values
  in the coordinate algebra `H ⊗[R] H ⧸ I` of `G × N`.
* `HasWeight.conj_apply`: the formula at points with values in an algebra in any universe.
* `IsNormal.hasWeight_congr`: for normal `N` this depends only on the restriction of `f` to `N`.
* `HasWeight.zero`, `HasWeight.add` and `HasWeight.smul`: the functions of a given weight form a
  submodule.
* `mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff`: the points of the kernel.
* `IsNormal.comapOfSurjective_ofPrimitive`: the kernel of a homomorphism on which `G` acts through a
  function is normal in `G`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

section Points

variable {I : HopfIdeal R H} {f : H} {A : Type w} [CommRing A] [Algebra R A]
  {m n : WithConv (H →ₐ[R] A)}

/-- A function whose restriction to a closed subgroup is primitive is additive on its points. -/
theorem convMul_apply_of_isPrimitiveElem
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
theorem convOne_apply_of_isPrimitiveElem
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f)) :
    (1 : WithConv (H →ₐ[R] A)).ofConv f = 0 := by
  simpa using convMul_apply_of_isPrimitiveElem hf (A := A) (one_mem _) (one_mem _)

/-- A function whose restriction to a closed subgroup is primitive takes opposite values at inverse
points. -/
theorem convInv_apply_of_isPrimitiveElem
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f))
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    n⁻¹.ofConv f = -n.ofConv f := by
  rw [eq_neg_iff_add_eq_zero, ← convMul_apply_of_isPrimitiveElem hf (inv_mem hn) hn, inv_mul_cancel,
    convOne_apply_of_isPrimitiveElem hf]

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
    exact ⟨fun x hx ↦ hn x (CommHopfAlgCat.le_comapOfSurjective_mkQuotient _ hx),
      hn f (mem_comapOfSurjective.mpr (self_mem_ofPrimitive hf))⟩
  · rintro ⟨⟨μ, rfl⟩, hnf⟩
    refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H _ _ _).mpr fun x hx ↦ ?_
    have hv (z : H) := CommHopfAlgCat.quotientPointsHom_apply_apply H I A μ z
    refine (hv x).trans ?_
    exact (ofPrimitive_le_ker_iff hf μ.ofConv).mpr ((hv f).symm.trans hnf)
      (mem_comapOfSurjective.mp hx)

/-- A function `f` on `G` has weight `c` on the closed subgroup `N` cut out by `I`, for a function
`c` on `G`, if `f (g n g⁻¹) = c(g) f(n)` for all points `g` of `G` and `n` of `N`. If `N` is normal,
this says that `G` acts on the restriction of `f` to `N` through `c`. -/
def HasWeight (I : HopfIdeal R H) (f c : H) : Prop :=
  ∀ (A : CommAlgCat.{v} R) (g n : HopfAlgebra.points (R := R) (H := H) A),
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
      (g * n * g⁻¹).ofConv f = g.ofConv c * n.ofConv f

/-- The defining formula of `HasWeight`. -/
theorem hasWeight_iff {I : HopfIdeal R H} {f c : H} :
    HasWeight I f c ↔ ∀ (A : CommAlgCat.{v} R) (g n : HopfAlgebra.points (R := R) (H := H) A),
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
        (g * n * g⁻¹).ofConv f = g.ofConv c * n.ofConv f :=
  Iff.rfl

/-- The universal point of the closed subgroup `N` cut out by `I`, valued in the coordinate algebra
`H ⊗[R] H ⧸ I` of `G × N`, is a point of `N`. -/
theorem toConv_includeRight_comp_mkQuotient_mem (I : HopfIdeal R H) :
    toConv ((Algebra.TensorProduct.includeRight :
        CommHopfAlgCat.quotient H I →ₐ[R] H ⊗[R] CommHopfAlgCat.quotient H I).comp
          (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom) ∈
      CommHopfAlgCat.quotientPointsSubgroup H I
        (CommAlgCat.of R (H ⊗[R] CommHopfAlgCat.quotient H I)) :=
  (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ _).mpr fun x hx ↦ by
    rw [ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      (CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx, map_zero]

/-- The weight formula at the universal pair of a point of `G` and a point of `N` implies it at
every pair of points, in every universe. -/
private theorem conj_apply_of_universal {I : HopfIdeal R H} {f c : H}
    (h : (toConv (Algebra.TensorProduct.includeLeft :
          H →ₐ[R] H ⊗[R] CommHopfAlgCat.quotient H I) *
        toConv ((Algebra.TensorProduct.includeRight :
          CommHopfAlgCat.quotient H I →ₐ[R] H ⊗[R] CommHopfAlgCat.quotient H I).comp
            (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom) *
        (toConv Algebra.TensorProduct.includeLeft)⁻¹).ofConv f =
      c ⊗ₜ[R] (CommHopfAlgCat.mkQuotient H I).hom f)
    {A : Type w} [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : WithConv (H →ₐ[R] A)}
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    (g * n * g⁻¹).ofConv f = g.ofConv c * n.ofConv f := by
  let n' : CommHopfAlgCat.quotient H I →ₐ[R] A :=
    (CommHopfAlgCat.liftQuotientPoint H I (CommAlgCat.of R A) n
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) n).mp hn)).ofConv
  have hn' (x : H) : n' ((CommHopfAlgCat.mkQuotient H I).hom x) = n.ofConv x :=
    CommHopfAlgCat.liftQuotientPoint_mk H I (CommAlgCat.of R A) n _ x
  -- The pair `(g, n)` is the image of the universal pair under `φ`.
  let φ : H ⊗[R] CommHopfAlgCat.quotient H I →ₐ[R] A :=
    Algebra.TensorProduct.productMap g.ofConv n'
  have hφg : AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeLeft) = g := by
    apply WithConv.ofConv_injective
    ext x
    simp [φ, AlgHom.mapValue_apply]
  have hφn : AlgHom.mapValue φ (toConv ((Algebra.TensorProduct.includeRight :
      CommHopfAlgCat.quotient H I →ₐ[R] H ⊗[R] CommHopfAlgCat.quotient H I).comp
        (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom)) = n := by
    apply WithConv.ofConv_injective
    ext x
    simpa [φ, AlgHom.mapValue_apply] using hn' x
  have hφ := congrArg φ h
  rw [Algebra.TensorProduct.productMap_apply_tmul, hn'] at hφ
  rw [← hφ, ← hφg, ← hφn, ← map_mul, ← map_inv, ← map_mul, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply]

/-- **A weight can be checked at the universal pair of points.** A function `f` has weight `c` on
the closed subgroup `N` cut out by `I` if and only if `f (g n g⁻¹) = c(g) f(n)` for the universal
point `g` of `G` and the universal point `n` of `N`, both valued in the coordinate algebra
`H ⊗[R] H ⧸ I` of `G × N`. There the right-hand side is `c ⊗ₜ f`. -/
theorem hasWeight_iff_universal {I : HopfIdeal R H} {f c : H} :
    HasWeight I f c ↔
      (toConv (Algebra.TensorProduct.includeLeft :
          H →ₐ[R] H ⊗[R] CommHopfAlgCat.quotient H I) *
        toConv ((Algebra.TensorProduct.includeRight :
          CommHopfAlgCat.quotient H I →ₐ[R] H ⊗[R] CommHopfAlgCat.quotient H I).comp
            (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom) *
        (toConv Algebra.TensorProduct.includeLeft)⁻¹).ofConv f =
      c ⊗ₜ[R] (CommHopfAlgCat.mkQuotient H I).hom f := by
  refine ⟨fun h ↦ ?_, fun h A g n hn ↦ conj_apply_of_universal h g hn⟩
  rw [hasWeight_iff.mp h (CommAlgCat.of R (H ⊗[R] CommHopfAlgCat.quotient H I)) _ _
    (toConv_includeRight_comp_mkQuotient_mem I)]
  simp

/-- A function of weight `c` takes the value `c(g) f(n)` at the conjugate `g n g⁻¹`, for points `g`
of `G` and `n` of `N` with values in an algebra in any universe. -/
theorem HasWeight.conj_apply {I : HopfIdeal R H} {f c : H} (h : HasWeight I f c) {A : Type w}
    [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : WithConv (H →ₐ[R] A)}
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    (g * n * g⁻¹).ofConv f = g.ofConv c * n.ofConv f :=
  conj_apply_of_universal (hasWeight_iff_universal.mp h) g hn

/-- For a normal closed subgroup `N`, whether a function has weight `c` on `N` depends only on its
restriction to `N`. -/
theorem IsNormal.hasWeight_congr {I : HopfIdeal R H} (hI : I.IsNormal) {f f' c : H}
    (h : f - f' ∈ I) : HasWeight I f c ↔ HasWeight I f' c := by
  have key {A : CommAlgCat.{v} R} {n : HopfAlgebra.points (R := R) (H := H) A}
      (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) : n.ofConv f = n.ofConv f' := by
    rw [← sub_eq_zero, ← map_sub]
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A n).mp hn _ h
  refine forall_congr' fun A ↦ forall_congr' fun g ↦ forall_congr' fun n ↦
    forall_congr' fun hn ↦ ?_
  rw [key hn, key ((CommHopfAlgCat.quotientPointsSubgroup_normal H I hI A).conj_mem n hn g)]

/-- The zero function has every weight. -/
@[simp]
theorem HasWeight.zero (I : HopfIdeal R H) (c : H) : HasWeight I 0 c := fun _ _ _ _ ↦ by
  rw [map_zero, map_zero, mul_zero]

/-- The sum of two functions of weight `c` has weight `c`. -/
theorem HasWeight.add {I : HopfIdeal R H} {f f' c : H} (h : HasWeight I f c)
    (h' : HasWeight I f' c) : HasWeight I (f + f') c := fun A g n hn ↦ by
  rw [map_add, map_add, h A g n hn, h' A g n hn, mul_add]

/-- A scalar multiple of a function of weight `c` has weight `c`. -/
theorem HasWeight.smul {I : HopfIdeal R H} {f c : H} (h : HasWeight I f c) (r : R) :
    HasWeight I (r • f) c := fun A g n hn ↦ by
  rw [map_smul, map_smul, h A g n hn, mul_smul_comm]

/-- **The kernel of a primitive weight vector is normal.** Let `N` be a normal closed subgroup of
`G`, and let `x : N → 𝔾ₐ` be a homomorphism of weight `c` (`HasWeight`), that is
`x (g n g⁻¹) = c(g) x(n)`. Then the kernel of `x` is normal in `G`. -/
theorem IsNormal.comapOfSurjective_ofPrimitive {I : HopfIdeal R H} (hI : I.IsNormal) {f c : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem R ((CommHopfAlgCat.mkQuotient H I).hom f))
    (hc : HasWeight I f c) :
    ((ofPrimitive hf).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
      (CommHopfAlgCat.mkQuotient_surjective H I)).IsNormal := by
  refine (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H _).mpr fun A ↦
    ⟨fun n hn g ↦ ?_⟩
  rw [mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff] at hn ⊢
  exact ⟨((CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H I).mp hI A).conj_mem n
    hn.1 g, by rw [hc.conj_apply g hn.1, hn.2, mul_zero]⟩

end TauCeti.HopfIdeal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Products of conormal sections of an exceptional curve

Let `E ⊆ X` be an exceptional curve of the first kind, cut out by the ideal sheaf `I`, and write
`ι : E ⟶ X` for its inclusion. The restrictions `ι^* Iⁿ` of the powers of `I` are the powers
`𝒞ⁿ` of the conormal bundle `𝒞 = ι^* I` of `E`, and since `𝒞` is the twisting sheaf `𝒪(1)` on
`E ≅ ℙ¹_κ`, the conormal power `𝒞ⁿ` is `𝒪(n)`. Global sections of `𝒪(n)` are the forms of
degree `n` in two variables, and every form of degree `m + n` is a sum of products of forms of
degrees `m` and `n`. Hence the multiplication

  `Γ(E, ι^* Iᵐ) ⊗ Γ(E, ι^* Iⁿ) → Γ(E, ι^* Iᵐ⁺ⁿ)`,

restricting the multiplication `Iᵐ ⊗ Iⁿ ⟶ Iᵐ⁺ⁿ` of local functions to `E`, is surjective: the
graded ring `⨁ₙ Γ(E, 𝒞ⁿ)` is generated in degree one.

This is the multiplicative input to the computation of the ring of functions on the formal
neighbourhood of `E` in Castelnuovo's contraction theorem: there the functions are filtered by
their order of vanishing along `E`, the graded pieces of this filtration are computed by the
`Γ(E, 𝒞ⁿ)`, and their generation in degree one is what makes the completed local ring at the
contracted point a power series ring in two variables.

## Main results

* `IsEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf`: along a map from `ℙ¹_κ` to the
  divisor identifying its conormal bundle with `𝒪(1)`, the power `ι^* Iⁿ` pulls back to `𝒪(n)`.
* `IsExceptionalCurveOfFirstKind.surjective_sectionsFunctor_μ_pullback_pow`: the tensor map
  `Γ(E, ι^* Iᵐ) ⊗ Γ(E, ι^* Iⁿ) → Γ(E, ι^* Iᵐ ⊗ ι^* Iⁿ)` of sections is surjective.
* `IsExceptionalCurveOfFirstKind.surjective_sectionsFunctor_μ_comp_map_pullback_reesMul`: the
  multiplication `Γ(E, ι^* Iᵐ) ⊗ Γ(E, ι^* Iⁿ) → Γ(E, ι^* Iᵐ⁺ⁿ)` is surjective.

## References

* [The Stacks Project, Lemma 54.16.3 (0C2K)](https://stacks.math.columbia.edu/tag/0C2K), whose
  proof uses that `⨁ₙ Γ(E, 𝒞ⁿ)` is the polynomial ring `κ[T₀, T₁]`.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Conormal.lean`.
-/

public section

open CategoryTheory Functor.LaxMonoidal
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- Let `ι` be the inclusion of an effective Cartier divisor with ideal sheaf `I`.
If the conormal bundle pulls back to `𝒪(1)` along `e : ℙ¹_κ ⟶ E`, then `ι^* Iʲ` pulls back
along `e` to the twisting sheaf `𝒪(j)`. -/
theorem IsEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf
    (hI : I.IsEffectiveCartier) {κ : Type u} [Field κ] (e : projectiveLine κ ⟶ I.subscheme)
    (ha : Nonempty (((InvertibleSheaf.pullback (e ≫ I.subschemeι)).obj
      hI.toInvertibleSheaf).obj ≅ Proj.twistingSheaf
        (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) 1)) (j : ℕ) :
    Nonempty ((pullback e).obj ((pullback I.subschemeι).obj (I ^ j).sheaf) ≅
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) j) := by
  let f := e ≫ I.subschemeι
  let conormal := (InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf
  let L := (InvertibleSheaf.pullback f).obj (isEffectiveCartier_pow hI j).toInvertibleSheaf
  have hdeg : conormal.eulerDegree κ = 1 :=
    (projectiveLine.nonempty_iso_twistingSheaf_iff κ _ 1).mp ha
  have hpow : LineBundleClass.mk L = LineBundleClass.mk conormal ^ j := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_toInvertibleSheaf_pow,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_mk]
  have hd : L.eulerDegree κ = j := by
    rw [← LineBundleClass.eulerDegree_mk, hpow, LineBundleClass.eulerDegree_pow_of_isIntegral,
      LineBundleClass.eulerDegree_mk, hdeg, mul_one]
  obtain ⟨d⟩ := (projectiveLine.nonempty_iso_twistingSheaf_iff κ L j).mpr hd
  have hL : L.obj = (pullback f).obj (I ^ j).sheaf := by
    rw [InvertibleSheaf.pullback_obj_obj, IsEffectiveCartier.toInvertibleSheaf_obj]
  exact ⟨(pullbackComp e I.subschemeι).app (I ^ j).sheaf ≪≫ eqToIso hL.symm ≪≫ d⟩

namespace IsExceptionalCurveOfFirstKind

variable (hE : I.IsExceptionalCurveOfFirstKind)
include hE

/-- **Conormal sections of an exceptional curve generate under products.** For an exceptional
curve of the first kind `E`, cut out by `I`, with inclusion `ι : E ⟶ X`, every global section of
`ι^* Iᵐ ⊗ ι^* Iⁿ` is a sum of tensor products of global sections of the conormal powers
`ι^* Iᵐ` and `ι^* Iⁿ`, which are `𝒪(m)` and `𝒪(n)` on `E ≅ ℙ¹_κ`. -/
theorem surjective_sectionsFunctor_μ_pullback_pow (m n : ℕ) :
    Function.Surjective (μ (sectionsFunctor ⊤) ((pullback I.subschemeι).obj (I ^ m).sheaf)
      ((pullback I.subschemeι).obj (I ^ n).sheaf)) := by
  obtain ⟨κ, _, e, ha⟩ := hE.exists_iso
  -- Transport the question to `ℙ¹_κ` along `e`.
  rw [e.hom.surjective_sectionsFunctor_μ_iff_pullback _ ⊤ e.hom.opensRange_of_isIso.ge]
  obtain ⟨hm⟩ := hE.isEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf e.hom ha m
  obtain ⟨hn⟩ := hE.isEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf e.hom ha n
  exact (surjective_sectionsFunctor_μ_iff_of_iso hm hn).mpr
    (SymmetricAlgebra.surjective_sectionsFunctor_μ_twistingSheaf m n (Pi.basisFun κ (Fin 2)))

/-- **Multiplication of conormal sections of an exceptional curve is surjective.** For an
exceptional curve of the first kind `E`, cut out by `I`, with inclusion `ι : E ⟶ X`, the
multiplication `Γ(E, ι^* Iᵐ) ⊗ Γ(E, ι^* Iⁿ) → Γ(E, ι^* Iᵐ⁺ⁿ)`, the restriction to `E` of the
multiplication `Iᵐ ⊗ Iⁿ ⟶ Iᵐ⁺ⁿ` of local functions, is surjective. Equivalently, the graded ring
`⨁ₙ Γ(E, ι^* Iⁿ)` of the conormal powers is generated by its degree-one part. -/
theorem surjective_sectionsFunctor_μ_comp_map_pullback_reesMul (m n : ℕ) :
    Function.Surjective
      (μ (sectionsFunctor ⊤) ((pullback I.subschemeι).obj (I ^ m).sheaf)
          ((pullback I.subschemeι).obj (I ^ n).sheaf) ≫
        (sectionsFunctor ⊤).map
          (μ (pullback I.subschemeι) (I ^ m).sheaf (I ^ n).sheaf ≫
            (pullback I.subschemeι).map (I.reesMul m n))) := by
  -- The restricted multiplication is an isomorphism, since `Iⁿ` is invertible.
  have := isIso_sheafMul (I ^ m) (isEffectiveCartier_pow hE.isEffectiveCartier n)
  have : IsIso (I.reesMul m n) := by
    rw [reesMul_def]
    infer_instance
  rw [ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).surjective.comp
    (hE.surjective_sectionsFunctor_μ_pullback_pow m n)

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData

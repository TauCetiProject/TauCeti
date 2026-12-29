/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.BaseCircle

/-!
# First homology of a mapping torus with monodromy acting by negation

Let `φ` be a homeomorphism of a path-connected space `F`. The degree-one Wang sequence of its
mapping torus `T_φ` with integral coefficients is

`0 ⟶ H₁(F) ⧸ range (𝟙 - φ_*) ⟶ H₁(T_φ) ⟶ H₀(F) ⟶ 0`

(`TauCeti.MappingTorus.wangCokernelShortComplex_shortExact`). Identifying `H₀(F)` with `ℤ` by
augmentation gives the Wang class `ε ∘ δ` on `H₁(T_φ)`. A lift `x₀` of `1` splits this sequence.

If `e : H₁(F) ≃ ℤ` and `φ_*` acts by negation, the image of `𝟙 - φ_*` corresponds to `2ℤ`.
Then `TauCeti.MappingTorus.homologyOneLinearEquivOfNeg` identifies `H₁(T_φ)` with `ℤ × ℤ/2`.
Its first coordinate is the Wang class. It sends `x₀` to `(1, 0)` and the image of a fibre
class `y` to `(0, e y mod 2)`.

The basic example is the Klein bottle, the mapping torus of complex conjugation of the unit
circle.

## References

* A. Hatcher, *Algebraic Topology*, §2.2, Example 2.48 (the Wang sequence of a mapping torus).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex

namespace TauCeti.MappingTorus

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

/-! ## The cokernel for monodromy acting by negation -/

variable (e : ((singularChains ℤ).obj (TopCat.of F)).homology 1 ≃ₗ[ℤ] ℤ)
  (hφ : homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1 = -𝟙 _)

/-- In the coordinates given by `e`, the cokernel of `𝟙 - φ_*` is `ℤ/2`. -/
private def wangCokernelEquivOfNeg :
    (wangCokernelShortComplex (k := ℤ) φ 0).X₁ ≃ₗ[ℤ] ZMod 2 := by
  refine Submodule.Quotient.equiv _ _ e ?_ ≪≫ₗ
    (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv
  -- Under the chosen identification of the fibre homology with ℤ, the image is 2ℤ.
  rw [hφ]
  ext x
  simp only [ModuleCat.hom_neg, ModuleCat.hom_id, sub_neg_eq_add, Submodule.mem_map,
    LinearMap.mem_range, LinearMap.add_apply, LinearMap.id_apply, Nat.cast_ofNat,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨e y, by simp [two_mul]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨e.symm y, rfl⟩, by simp [two_mul]⟩

/-- On representatives, the cokernel equivalence is reduction modulo two. -/
private theorem wangCokernelEquivOfNeg_mk (y) :
    wangCokernelEquivOfNeg φ e hφ (Submodule.Quotient.mk y) = (e y : ZMod 2) :=
  -- The quotient equivalence sends the class of y to the class of e y by definition.
  DFunLike.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 2) (e y)

/-! ## Splitting the Wang class for any monodromy -/

variable [PathConnectedSpace F]

/-- Sections of the Wang class correspond to splittings with the fibre cokernel first. -/
private def wangSplittingEquiv :=
  have h := wangCokernelShortComplex_shortExact (k := ℤ) φ 0
  have hex : Function.Exact (wangCokernelShortComplex (k := ℤ) φ 0).f.hom
      (wangClass (ModuleCat.of ℤ ℤ) φ).hom := by
    -- Augmenting the connecting map leaves its kernel unchanged.
    have hδ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact
    intro x
    exact (wangClass_hom_eq_zero_iff φ _ x).trans (hδ x)
  hex.splitSurjectiveEquiv h.moduleCat_injective_f

/-- Restricting the inverse of a splitting to its integral summand recovers the section. -/
private theorem wangSplittingEquiv_symm_apply (s) (n : ℤ) :
    ((wangSplittingEquiv φ).symm s).val n = s.val.symm (0, n) := by
  -- The invFun field of Function.Exact.splitSurjectiveEquiv is definitionally the
  -- composite s.val.symm ∘ₗ LinearMap.inr ℤ _ _, which evaluates at n as shown.
  rfl

variable (x₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)))
  (hx₀ : (wangClass (ModuleCat.of ℤ ℤ) φ).hom x₀ = 1)

/-- The section of the Wang class taking `1` to `x₀`. -/
private def wangSection :
    {s // (wangClass (ModuleCat.of ℤ ℤ) φ).hom ∘ₗ s = LinearMap.id} :=
  ⟨LinearMap.toSpanSingleton ℤ _ x₀, LinearMap.ext_ring <| by
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply_one, hx₀, LinearMap.id_apply]⟩

/-- The Wang sequence split along the chosen lift `x₀`. -/
private def wangSplitting := wangSplittingEquiv φ (wangSection φ x₀ hx₀)

/-- The chosen lift has zero cokernel coordinate. -/
private theorem wangSplitting_self : (wangSplitting φ x₀ hx₀).val x₀ = (0, 1) := by
  apply (wangSplitting φ x₀ hx₀).val.eq_symm_apply.mp
  rw [← wangSplittingEquiv_symm_apply, wangSplitting]
  have h := congrArg Subtype.val
    ((wangSplittingEquiv φ).symm_apply_apply (wangSection φ x₀ hx₀))
  -- The section has underlying map n ↦ n • x₀ by definition.
  exact ((LinearMap.congr_fun h 1).trans (LinearMap.toSpanSingleton_apply_one ℤ _ x₀)).symm

/-! ## The two coordinates on first homology -/

/-- If `φ_*` acts by negation on `H₁(F; ℤ) ≃ ℤ`, then `H₁(T_φ; ℤ) ≃ ℤ × ℤ/2`. The first
coordinate is the Wang class. The second vanishes on the chosen lift `x₀` of `1` and sends
the image of a fibre class `y` to `e y mod 2`. -/
def homologyOneLinearEquivOfNeg :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ)) ≃ₗ[ℤ] ℤ × ZMod 2 :=
  (wangSplitting φ x₀ hx₀).val ≪≫ₗ LinearEquiv.prodComm ℤ _ _ ≪≫ₗ
    (LinearEquiv.refl ℤ ℤ).prodCongr (wangCokernelEquivOfNeg φ e hφ)

/-- Express both coordinates in terms of the Wang splitting. -/
private theorem homologyOneLinearEquivOfNeg_apply (x) :
    homologyOneLinearEquivOfNeg φ e hφ x₀ hx₀ x =
      (((wangSplitting φ x₀ hx₀).val x).2,
        wangCokernelEquivOfNeg φ e hφ ((wangSplitting φ x₀ hx₀).val x).1) := by
  -- The middle term of the Wang complex is the homology of the chains in degree 0 + 1,
  -- definitionally the degree-one singular homology in the public statement.
  rfl

/-- The integral coordinate is the Wang class `ε ∘ δ`. -/
@[simp]
theorem homologyOneLinearEquivOfNeg_apply_fst (x) :
    (homologyOneLinearEquivOfNeg φ e hφ x₀ hx₀ x).1 = (wangClass (ModuleCat.of ℤ ℤ) φ).hom x := by
  rw [homologyOneLinearEquivOfNeg_apply]
  exact (LinearMap.congr_fun (wangSplitting φ x₀ hx₀).property.2 x).symm

/-- The chosen lift of `1` generates the free summand. -/
@[simp]
theorem homologyOneLinearEquivOfNeg_self :
    homologyOneLinearEquivOfNeg φ e hφ x₀ hx₀ x₀ = (1, 0) := by
  rw [homologyOneLinearEquivOfNeg_apply, wangSplitting_self]
  simp

/-- The fibre inclusion sends `y ∈ H₁(F; ℤ)` to `(0, e y mod 2)` in the splitting. -/
@[simp]
theorem homologyOneLinearEquivOfNeg_homologyMap_fibreInclusionChainMap (y) :
    homologyOneLinearEquivOfNeg φ e hφ x₀ hx₀
        (homologyMap (fibreInclusionChainMap φ (ModuleCat.of ℤ ℤ)) 1 y) = (0, (e y : ZMod 2)) := by
  -- The first splitting identity uses LinearMap.inl, definitionally a ↦ (a, 0).
  -- On a representative, the fibre map out of the cokernel is the inclusion on homology.
  have h := LinearMap.congr_fun (wangSplitting φ x₀ hx₀).property.1 (Submodule.Quotient.mk y)
  have hincl : (wangSplitting φ x₀ hx₀).val
      (homologyMap (fibreInclusionChainMap φ (ModuleCat.of ℤ ℤ)) 1 y) =
        (Submodule.Quotient.mk y, 0) :=
    (wangSplitting φ x₀ hx₀).val.eq_symm_apply.mp <|
      (wangCokernelShortComplex_f_mk φ 0 y).symm.trans h
  refine (homologyOneLinearEquivOfNeg_apply φ e hφ x₀ hx₀ _).trans ?_
  rw [hincl, wangCokernelEquivOfNeg_mk]

end TauCeti.MappingTorus

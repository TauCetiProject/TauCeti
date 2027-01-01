/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.Differentials
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Effective twists that create no sections

Let `X` be a smooth proper geometrically connected curve of genus `g` over a separably closed
field, and let `L` be a line bundle on `X` without nonzero global sections. If `deg L + n < g`,
then there is an effective divisor `D` of degree `n` such that `L(D)` has no nonzero global
sections (`InvertibleSheaf.exists_isEffectiveCartier_finrank_cohomology_zero_eq_zero`).

It is enough to add one point `p` at a time. By Riemann–Roch, `h⁰(Ω ⊗ L⁻¹) = g - 1 - deg L`, which
is positive. If `p` is not a zero of some nonzero section of `Ω ⊗ L⁻¹`, then
`h⁰(Ω ⊗ L⁻¹(-p)) < h⁰(Ω ⊗ L⁻¹)`, and Riemann–Roch for `L(p)` gives `h⁰(L(p)) = 0`. Such a point
exists because `X` has infinitely many rational points.

## References

* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §5.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

open LineBundleClass hiding mk in
/-- Let `L` be a line bundle of degree less than `g - 1` without nonzero sections. If a rational
point `p` is not a zero of some section of `Ω ⊗ L⁻¹`, then `L(p)` has no nonzero sections. -/
private theorem finrank_cohomology_zero_eq_zero_of_notMem_support (L : InvertibleSheaf X)
    (h₀ : finrank k (Cohomology L.obj 0) = 0) {p : Spec (.of k) ⟶ X}
    (hp : p ≫ X ↘ Spec (.of k) = 𝟙 _) (hI : p.ker.IsEffectiveCartier)
    (s : Γ((tensorProduct (relativeDifferentials k X) L.dual).obj, ⊤))
    (hs : p default ∉ ((tensorProduct (relativeDifferentials k X) L.dual).zeroIdealSheaf s).support)
    {M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M =
      LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) :
    finrank k (Cohomology M.obj 0) = 0 := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have := isClosedImmersion_of_comp_eq_id (X ↘ Spec (.of k)) p hp
  have := Scheme.Hom.isIso_ker_subschemeι_comp p hp
  let T := tensorProduct (relativeDifferentials k X) L.dual
  let T' := tensorProduct (relativeDifferentials k X) M.dual
  -- The dimension of the sections of `T` drops after subtracting `p`.
  let N : SheafOfModules X.ringCatSheaf := T.obj
  have : T.obj.IsLocallyFree := inferInstanceAs N.IsLocallyFree
  have : T.obj.IsFiniteType := inferInstanceAs N.IsFiniteType
  have := finite_cohomology_of_isProper k T.obj 0
  let e₀ : (ihom T.obj).obj (𝟙_ X.Modules) ≅ (InvertibleSheaf.dual T).obj :=
    eqToIso (InvertibleSheaf.dual_obj T).symm
  rw [← imageIdealSheaf_sectionFunctional] at hs
  have hlt := finrank_cohomology_zero_tensorIdeal_lt k T.obj p.ker
    (e₀.hom ≫ T.sectionFunctional s) (p default) (p.range_subset_ker_support ⟨default, rfl⟩)
    ((T.sectionFunctional s).imageIdealSheaf_comp_iso e₀ ▸ hs)
  -- The sheaf `T'` is `T(-p)`.
  have hT' : LineBundleClass.mk T' =
      LineBundleClass.mk T * LineBundleClass.mk hI.toInvertibleSheaf := by
    simp only [T, T', mk_tensorProduct, ← inv_mk, hM]
    rw [mul_inv, inv_inv, _root_.mul_assoc]
  obtain ⟨e₁⟩ := mk_eq_mul_iff.mp hT'
  let e : T'.obj ≅ T.obj ⊗ p.ker.sheaf :=
    e₁.symm ≪≫ whiskerLeftIso T.obj (eqToIso hI.toInvertibleSheaf_obj)
  rw [← finrank_cohomology_congr k e 0] at hlt
  have hdeg : M.eulerDegree k = L.eulerDegree k + 1 := by
    rw [← eulerDegree_mk, hM, eulerDegree_mul_of_smooth, eulerDegree_mk,
      Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso
        k p.ker hI]
  have hRR :=
    finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual_of_smooth
      (k := k) L
  have hRR' :=
    finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual_of_smooth
      (k := k) M
  simp only [T, T'] at hlt
  omega

variable [IsSepClosed k]

open LineBundleClass hiding mk in
/-- Over a separably closed field, a line bundle of degree less than `g - 1` without nonzero
sections has a twist `L(p)` by a rational point without nonzero sections. -/
private theorem exists_isEffectiveCartier_eulerDegree_eq_one (L : InvertibleSheaf X)
    (h₀ : finrank k (Cohomology L.obj 0) = 0) (hdeg : L.eulerDegree k + 1 < X.genus k) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 1 ∧
      ∀ M : InvertibleSheaf X, LineBundleClass.mk M =
        LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ →
          finrank k (Cohomology M.obj 0) = 0 := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  let T := tensorProduct (relativeDifferentials k X) L.dual
  have hRR :=
    finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual_of_smooth
      (k := k) L
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_ne_zero_of_finrank_cohomology_zero_pos k T.obj
    (by simp only [T]; omega)
  -- There are more rational points than zeros of `s`.
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 1)
  obtain ⟨p, hp, hinj⟩ := (X ↘ Spec (.of k)).exists_injective_rationalSections
    (hdim ▸ by norm_num) ((T.eulerDegree k).toNat + 1)
  obtain ⟨i, hi⟩ := T.exists_notMem_support_zeroIdealSheaf_of_eulerDegree_lt k hinj hs (by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega)
  have hI := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (p i)
    (hp i)).isEffectiveCartier
  have := isClosedImmersion_of_comp_eq_id (X ↘ Spec (.of k)) (p i) (hp i)
  have := Scheme.Hom.isIso_ker_subschemeι_comp (p i) (hp i)
  exact ⟨_, hI,
    Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso
      k (p i).ker hI,
    fun M hM ↦ L.finrank_cohomology_zero_eq_zero_of_notMem_support h₀ (hp i) hI s hi hM⟩

open LineBundleClass hiding mk in
/-- **Effective twists that create no sections.** Let `L` be a line bundle without nonzero sections
on a smooth proper geometrically connected curve of genus `g` over a separably closed field. If
`deg L + n < g`, then there is an effective Cartier divisor `D` of degree `n` such that `L(D)` has
no nonzero sections. -/
theorem exists_isEffectiveCartier_finrank_cohomology_zero_eq_zero (L : InvertibleSheaf X)
    (h₀ : finrank k (Cohomology L.obj 0) = 0) (n : ℕ) (hdeg : L.eulerDegree k + n < X.genus k) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = n ∧
      ∀ M : InvertibleSheaf X, LineBundleClass.mk M =
        LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ →
          finrank k (Cohomology M.obj 0) = 0 := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  induction n with
  | zero =>
    refine ⟨⊤, Scheme.IdealSheafData.isEffectiveCartier_top X, ?_, fun M hM ↦ ?_⟩
    · rw [mk_toInvertibleSheaf_top, inv_one, eulerDegree_one, Nat.cast_zero]
    · rw [mk_toInvertibleSheaf_top, inv_one, _root_.mul_one] at hM
      obtain ⟨e⟩ := mk_eq_mk_iff.mp hM
      rw [finrank_cohomology_congr k e 0, h₀]
  | succ n ih =>
    push_cast at hdeg
    obtain ⟨I, hI, hIdeg, hIL⟩ := ih (by omega)
    obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective
      (LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)
    have hMdeg : M.eulerDegree k = L.eulerDegree k + n := by
      rw [← eulerDegree_mk, hM, eulerDegree_mul_of_smooth, eulerDegree_mk, hIdeg]
    obtain ⟨J, hJ, hJdeg, hJM⟩ :=
      M.exists_isEffectiveCartier_eulerDegree_eq_one (hIL M hM) (by omega)
    refine ⟨I * J, isEffectiveCartier_mul hI hJ, ?_, fun N hN ↦ hJM N ?_⟩
    · rw [mk_toInvertibleSheaf_mul hI hJ, mul_inv, eulerDegree_mul_of_smooth, hIdeg, hJdeg,
        Nat.cast_succ]
    · rw [hN, hM, mk_toInvertibleSheaf_mul hI hJ, mul_inv, _root_.mul_assoc]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

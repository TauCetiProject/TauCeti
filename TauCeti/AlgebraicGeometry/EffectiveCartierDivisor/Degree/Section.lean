/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonvanishing
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# Fixed-degree divisors from fibrewise nonzero sections

On a smooth proper family of integral curves, the zero scheme of a line bundle section that is
nonzero on every residue fibre is a finite flat relative Cartier divisor. If the fibre degree of
the line bundle is constant, it is the degree of this relative divisor.
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S)
  {T : (Over S)ᵒᵖ} (L : InvertibleSheaf (pullback T.unop.hom f)) (s : Γ(L.obj, ⊤))

variable [∀ t : T.unop.left, IsIntegral ((pullback.fst T.unop.hom f).fiber t)] (d : ℕ)
  (hs : ∀ t : T.unop.left, ((pullback.fst T.unop.hom f).fiberι t).pullbackSections L.obj ⊤ s ≠ 0)

variable [IsProper f] [SmoothOfRelativeDimension 1 f]
  (hd : ∀ t : T.unop.left, letI := (pullback.fst T.unop.hom f).fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback ((pullback.fst T.unop.hom f).fiberι t)).obj L).eulerDegree
      (T.unop.left.residueField t) = d)

include hd in
private theorem eulerDegree_pullback_dual (t : T.unop.left) :
    letI := (pullback.fst T.unop.hom f).fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback ((pullback.fst T.unop.hom f).fiberι t)).obj L.dual).eulerDegree
      (T.unop.left.residueField t) = -(d : ℤ) := by
  let π := pullback.fst T.unop.hom f
  let := π.fiberOverSpecResidueField t
  let K := T.unop.left.residueField t
  let i := π.fiberι t
  have : IsProper π := inferInstanceAs (IsProper (pullback.fst T.unop.hom f))
  have : SmoothOfRelativeDimension 1 π :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst T.unop.hom f))
  have : IsProper (π.fiber t ↘ Spec (.of K)) := π.isProper_fiberToSpecResidueField t
  have : SmoothOfRelativeDimension 1 (π.fiber t ↘ Spec (.of K)) :=
    π.smoothOfRelativeDimension_fiberToSpecResidueField 1 t
  have (j : ℕ) : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (π.fiber t)).obj j) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth _ j
  rw [InvertibleSheaf.eulerDegree_congr K ((SheafOfModules.isInvertible _).ι.mapIso
    (L.pullbackDualIso i)), InvertibleSheaf.eulerDegree_dual, hd t]

/-- The zeros of a section that is nonzero on every integral residue fibre give a relative
effective Cartier divisor of degree equal to the constant fibre degree of its line bundle. -/
def relativeEffectiveCartierDegreeOfSection :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T :=
  relativeEffectiveCartierDegreeOfFunctional f L.dual (L.sectionFunctional s) d
    (fun t ↦ L.mono_pullback_sectionFunctional _ (hs t)) (eulerDegree_pullback_dual f L d hd)

/-- The underlying ideal is the zero ideal of the given section. -/
@[simp]
theorem relativeEffectiveCartierDegreeOfSection_val :
    (relativeEffectiveCartierDegreeOfSection f L s d hs hd).val.val = L.zeroIdealSheaf s := by
  rw [relativeEffectiveCartierDegreeOfSection, relativeEffectiveCartierDegreeOfFunctional_val,
    L.imageIdealSheaf_sectionFunctional]

/-- The ideal of the divisor cut out by the section has the inverse line-bundle class. -/
theorem mk_toInvertibleSheaf_relativeEffectiveCartierDegreeOfSection :
    let D := relativeEffectiveCartierDegreeOfSection f L s d hs hd
    LineBundleClass.mk (((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
      D.val.property).isEffectiveCartier.toInvertibleSheaf) = (LineBundleClass.mk L)⁻¹ := by
  have := SmoothOfRelativeDimension.smooth 1 f
  let φ := L.sectionFunctional s
  have : Mono φ := L.dual.mono_of_fiber_mono (pullback.fst T.unop.hom f) φ
    (fun t ↦ L.mono_pullback_sectionFunctional _ (hs t))
  let hφ := L.dual.isEffectiveCartier_imageIdealSheaf φ
  refine (LineBundleClass.mk_toInvertibleSheaf_congr _ hφ ?_).trans ?_
  · rw [relativeEffectiveCartierDegreeOfSection_val, L.imageIdealSheaf_sectionFunctional]
  · rw [L.dual.mk_toInvertibleSheaf_imageIdealSheaf φ, LineBundleClass.inv_mk]

/-- Pulling back the divisor of a section to another integral-fibre family gives the divisor
of the pulled-back section. -/
theorem relativeEffectiveCartierDegreeOfSection_map
    {T' : (Over S)ᵒᵖ} [∀ t : T'.unop.left, IsIntegral ((pullback.fst T'.unop.hom f).fiber t)]
    (τ : T ⟶ T') :
    let g := ((Over.pullback f).map τ.unop).left
    let H := Over.isPullback_pullback_map_left f τ.unop
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map τ
      (relativeEffectiveCartierDegreeOfSection f L s d hs hd) =
      relativeEffectiveCartierDegreeOfSection f ((InvertibleSheaf.pullback g).obj L)
        (g.pullbackSections L.obj ⊤ s) d
        (fun t ↦ (InvertibleSheaf.pullbackSections_fiberι_ne_zero_iff_of_isPullback
          L _ H s t).mpr (hs (τ.unop.left t)))
        (fun t ↦ (H.eulerDegree_fiber_pullback L t).trans (hd (τ.unop.left t))) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [Subfunctor.toFunctor_map, baseChangeIdealSheafFunctor_map_apply,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Subtype.coe_mk]
  rw [relativeEffectiveCartierDegreeOfSection_val f L s d hs hd]
  exact (L.zeroIdealSheaf_pullbackSections _ s).symm.trans
    (relativeEffectiveCartierDegreeOfSection_val f _ _ d _ _).symm

end TauCeti.AlgebraicGeometry

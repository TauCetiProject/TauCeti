/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle
public import TauCeti.Topology.VectorBundle.Associated.Circle.FirstChernClass
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Orientation.Gysin

/-!
# The transition class and the first Chern class of a circle bundle vanish together

A smooth principal circle bundle `P` over a manifold `M` has two integral classes in `H²(M; ℤ)`:
its transition class `TauCeti.circleBundleTransitionClass`, the image of its transition cocycle
under the connecting map of the exponential sequence on a good cover, read in singular cohomology,
which classifies `P` up to smooth equivariant isomorphism; and the first Chern class
`TauCeti.lineFirstChernClass` of its line `L = P ×_{U(1)} ℂ`, the Euler class of the underlying
oriented plane bundle. This file shows that, over a compact manifold, one vanishes exactly when the
other does (`TauCeti.circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero`). So a
principal circle bundle over a compact manifold has a global smooth section exactly when the first
Chern class of its line vanishes (`TauCeti.exists_section_iff_lineFirstChernClass_eq_zero`),
torsion classes included.

**From the transition class to the line.** A global smooth section `s` of `P` gives the
nowhere-vanishing section `x ↦ [s x, 1]` of `L`, which kills its Euler class
(`TauCeti.lineFirstChernClass_eq_zero_of_circleBundleTransitionClass_eq_zero`). This needs no
compactness.

**From the line to the transition class.** The pullback of `P` to its own total space has the
tautological section `x ↦ x`, so by naturality the transition class dies on the total space of `P`
(`TauCeti.singularCohomologyMap_proj_circleBundleTransitionClass`). The projection
`π₀ : L₀ → M` of the nonzero vectors of `L` factors through the total space of `P`, by
`[p, w] ↦ p · (w / ‖w‖)`, so the transition class also dies on `L₀`. By the Gysin sequence of `L`,
the kernel of `π₀^* : H²(M; ℤ) ⟶ H²(L₀; ℤ)` consists of the cup products of classes of `H⁰(M; ℤ)`
with the Euler class; when the Euler class vanishes this pullback is injective
(`TauCeti.VectorBundleOrientation.injective_singularCohomologyMap_zeroSectionComplProjHom`, which
uses the
Thom isomorphism over a compact base), and the transition class is zero
(`TauCeti.circleBundleTransitionClass_eq_zero_of_lineFirstChernClass_eq_zero`).

Applied to the bundle `P ⊗ Q⁻¹`, this compares two principal circle bundles through the first
Chern classes of their lines; no sign relating the two classes themselves is fixed here.

## Main results

* `TauCeti.singularCohomologyMap_proj_circleBundleTransitionClass`: the transition class of `P`
  pulls back to zero on the total space of `P`.
* `TauCeti.circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero`: over a compact
  manifold, the transition class vanishes exactly when the first Chern class of the line does.
* `TauCeti.exists_section_iff_lineFirstChernClass_eq_zero`: over a compact manifold, a principal
  circle bundle has a global smooth section exactly when the first Chern class of its line
  vanishes.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §6 and
  §11 (the Euler class of a circle bundle and its transition functions).
-/

public section

noncomputable section

open Bundle CategoryTheory Module MulOpposite TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (P : M → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]

section UnitVector

/-- The unit complex number `w / ‖w‖` of a nonzero `w`. -/
private def circleOfNeZero (w : {w : ℂ // w ≠ 0}) : Circle :=
  ⟨(w : ℂ) / ‖(w : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 w.property)])⟩

private theorem coe_circleOfNeZero (w : {w : ℂ // w ≠ 0}) :
    (circleOfNeZero w : ℂ) = (w : ℂ) / ‖(w : ℂ)‖ :=
  (rfl)

private theorem continuous_circleOfNeZero : Continuous circleOfNeZero :=
  Continuous.subtype_mk (continuous_subtypeVal.div
    (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtypeVal))
    fun w ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.property)) _

/-- Multiplying a nonzero `w` by a unit complex number `g` multiplies `w / ‖w‖` by `g`. -/
private theorem circleOfNeZero_smul (g : Circle) (w : {w : ℂ // w ≠ 0}) (hw : g • (w : ℂ) ≠ 0) :
    circleOfNeZero ⟨g • (w : ℂ), hw⟩ = g * circleOfNeZero w := by
  ext
  simp only [coe_circleOfNeZero, Circle.coe_mul, Circle.smul_def, smul_eq_mul, norm_mul,
    Circle.norm_coe, one_mul]
  ring

end UnitVector

section Retraction

/-- The quotient map `(p, w) ↦ [p, w]` onto the line `P ×_{U(1)} ℂ`. -/
private abbrev lineMk (x : TotalSpace Circle P × ℂ) : TotalSpace ℂ (AssociatedBundle Circle P ℂ) :=
  ⟨x.1.proj, AssociatedBundle.mk Circle x.1.snd x.2⟩

variable {P} in
private theorem ne_zero_of_lineMk_mem {x : TotalSpace Circle P × ℂ}
    (hx : lineMk P x ∈ zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)) : x.2 ≠ 0 := by
  rintro h
  exact mem_zeroSectionCompl.1 hx (by simp [lineMk, h])

/-- The point `p • (w / ‖w‖)` of `P` over a pair `(p, w)` with `[p, w] ≠ 0`. -/
private def unitPointAux :
    C(lineMk P ⁻¹' zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ), TotalSpace Circle P) :=
  ⟨fun x ↦ ⟨x.val.1.proj, op (circleOfNeZero ⟨x.val.2, ne_zero_of_lineMk_mem x.property⟩) •
      x.val.1.snd⟩,
    Continuous.totalSpaceMk_smul (continuous_fst.comp continuous_subtypeVal)
      (continuous_circleOfNeZero.comp ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))⟩

/-- The quotient map `(p, w) ↦ [p, w]` restricted to the pairs with `[p, w] ≠ 0`. -/
private def lineMkRestrict :
    C(lineMk P ⁻¹' zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ),
      zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)) :=
  ⟨(zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)).restrictPreimage (lineMk P),
    (AssociatedBundle.continuous_totalSpaceMk_mk Circle P ℂ).restrictPreimage⟩

private theorem isQuotientMap_lineMkRestrict : Topology.IsQuotientMap (lineMkRestrict P) :=
  ((AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle P ℂ).restrictPreimage _).isQuotientMap

private theorem factorsThrough_unitPointAux :
    Function.FactorsThrough (unitPointAux P) (lineMkRestrict P) := by
  rintro ⟨⟨⟨b, p⟩, v⟩, hx⟩ ⟨⟨⟨b', q⟩, w⟩, hy⟩ h
  obtain ⟨g, hg⟩ := AssociatedBundle.totalSpaceMk_mk_eq_iff.1 (congrArg Subtype.val h)
  simp only [Prod.mk.injEq, TotalSpace.mk.injEq] at hg
  obtain ⟨⟨rfl, hq⟩, rfl⟩ := hg
  obtain rfl := eq_of_heq hq
  simp only [unitPointAux, ContinuousMap.coe_mk]
  rw [circleOfNeZero_smul g⁻¹ ⟨v, ne_zero_of_lineMk_mem hx⟩, smul_smul, ← op_mul,
    mul_inv_cancel_left]

/-- The point `p • (w / ‖w‖)` of `P` over a nonzero vector `[p, w]` of `P ×_{U(1)} ℂ`. -/
private def unitPoint :
    C(zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ), TotalSpace Circle P) :=
  (isQuotientMap_lineMkRestrict P).lift (unitPointAux P) (factorsThrough_unitPointAux P)

private theorem proj_unitPoint (v : zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)) :
    (unitPoint P v).proj = (v : TotalSpace ℂ (AssociatedBundle Circle P ℂ)).proj := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_lineMkRestrict P).surjective v
  have := DFunLike.congr_fun ((isQuotientMap_lineMkRestrict P).lift_comp
    (unitPointAux P) (factorsThrough_unitPointAux P)) x
  simp only [ContinuousMap.comp_apply] at this
  rw [unitPoint, this]
  rfl

end Retraction

section CircleBundle

variable (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]

/-- **The transition class dies on the total space.** The pullback of the transition class of a
smooth principal circle bundle `P` to the total space of `P` vanishes: the pullback of `P` to its
own total space has the tautological global section `x ↦ x`. -/
theorem singularCohomologyMap_proj_circleBundleTransitionClass :
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj Circle P⟩) 2)
      (circleBundleTransitionClass P IM) = 0 := by
  let (x : M) := nonempty_fiber_of_nonempty Circle P x
  -- The total space, charted through the fibre, is a manifold to which the pullback applies.
  have : T2Space (ManifoldTotalSpace Circle P) := inferInstanceAs (T2Space (TotalSpace Circle P))
  have : SecondCountableTopology (ManifoldTotalSpace Circle P) :=
    inferInstanceAs (SecondCountableTopology (TotalSpace Circle P))
  let p : C^∞⟮IM.prod (𝓡 1), ManifoldTotalSpace Circle P; IM, M⟯ :=
    ⟨fun x ↦ ((ManifoldTotalSpace.homeomorph Circle P).symm x).proj,
      ManifoldTotalSpace.contMDiff_proj ∞ Circle P IM (𝓡 1)⟩
  have h := circleBundleTransitionClass_pullback (P := P) (IM := IM) p
  -- The pullback of `P` to its own total space has the tautological section `x ↦ x`.
  have h0 : circleBundleTransitionClass ((p : ManifoldTotalSpace Circle P → M) *ᵖ P)
      (IM.prod (𝓡 1)) = 0 :=
    (circleBundleTransitionClass_eq_zero_iff_exists_section _ _).2
      ⟨fun x ↦ ((ManifoldTotalSpace.homeomorph Circle P).symm x).snd,
        (ManifoldTotalSpace.contMDiff_pullback_iff _ p.contMDiff).2 ⟨contMDiff_id,
          contMDiff_id.congr fun x ↦ (ManifoldTotalSpace.homeomorph Circle P).apply_symm_apply x⟩⟩
  -- The projection of the total space is the projection of its charted copy.
  have hp : TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj Circle P⟩ =
      TopCat.ofHom ⟨_, (ManifoldTotalSpace.homeomorph Circle P).continuous⟩ ≫
        TopCat.ofHom ⟨p, p.contMDiff.continuous⟩ := by
    ext x
    rw [ConcreteCategory.comp_apply]
    exact congrArg TotalSpace.proj
      ((ManifoldTotalSpace.homeomorph Circle P).symm_apply_apply x).symm
  rw [hp, TopCat.singularCohomologyMap_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← h, h0,
    map_zero]

/-- **A principal circle bundle whose line has vanishing first Chern class has vanishing
transition class.** Over a compact manifold, if the first Chern class of the line `P ×_{U(1)} ℂ`
vanishes, then so does the transition class of `P`: the transition class dies on the nonzero
vectors of the line, and with a vanishing Euler class the Gysin sequence makes the pullback to
them injective in degree two. -/
theorem circleBundleTransitionClass_eq_zero_of_lineFirstChernClass_eq_zero [CompactSpace M]
    (h : lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0) :
    circleBundleTransitionClass P IM = 0 := by
  let : VectorBundle ℝ ℂ (AssociatedBundle Circle P ℂ) :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (AssociatedBundle Circle P ℂ)
  rw [lineFirstChernClass_def, complexEulerClass_def] at h
  refine VectorBundleOrientation.injective_singularCohomologyMap_zeroSectionComplProjHom
    _ _ h ?_
  -- The projection of the nonzero vectors of the line factors through `P`.
  have hfac : zeroSectionComplProjHom ℂ (AssociatedBundle Circle P ℂ) =
      TopCat.ofHom (unitPoint P) ≫
        TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj Circle P⟩ := by
    ext v
    rw [zeroSectionComplProjHom_apply, ConcreteCategory.comp_apply]
    exact (proj_unitPoint P v).symm
  rw [map_zero, hfac, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  exact (congrArg (TopCat.singularCohomologyMap (TopCat.ofHom (unitPoint P)) 2)
    (singularCohomologyMap_proj_circleBundleTransitionClass P IM)).trans (map_zero _)

/-- **A principal circle bundle with vanishing transition class has a trivial line.** If the
transition class of `P` vanishes, `P` has a global smooth section `s`, and `x ↦ [s x, 1]` is a
nowhere-vanishing continuous section of the line `P ×_{U(1)} ℂ`, so its first Chern class
vanishes. -/
theorem lineFirstChernClass_eq_zero_of_circleBundleTransitionClass_eq_zero
    (h : circleBundleTransitionClass P IM = 0) :
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0 := by
  obtain ⟨s, hs⟩ := (circleBundleTransitionClass_eq_zero_iff_exists_section P IM).1 h
  have hc : Continuous fun x ↦ TotalSpace.mk' Circle x (s x) :=
    ((ManifoldTotalSpace.homeomorph Circle P).symm.continuous.comp hs.continuous).congr
      fun x ↦ (ManifoldTotalSpace.homeomorph Circle P).symm_apply_apply _
  rw [lineFirstChernClass_def]
  refine complexEulerClass_eq_zero_of_forall_ne_zero ℂ _ (finrank_self ℂ)
    (s := fun x ↦ AssociatedBundle.mk Circle (s x) (1 : ℂ))
    (hc.totalSpaceMk_associatedBundleMk continuous_const) fun x hx ↦ ?_
  exact one_ne_zero ((AssociatedBundle.mk_bijective (s x)).injective
    (hx.trans (AssociatedBundle.mk_zero (s x)).symm))

/-- **The transition class of a principal circle bundle vanishes exactly when the first Chern
class of its line does.** Over a compact manifold, a smooth principal circle bundle `P` has
transition class zero in `H²(M; ℤ)` if and only if the first Chern class of its line
`P ×_{U(1)} ℂ`, the Euler class of the underlying oriented plane bundle, is zero. Torsion classes
are included. -/
theorem circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero [CompactSpace M] :
    circleBundleTransitionClass P IM = 0 ↔
      lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0 :=
  ⟨lineFirstChernClass_eq_zero_of_circleBundleTransitionClass_eq_zero P IM,
    circleBundleTransitionClass_eq_zero_of_lineFirstChernClass_eq_zero P IM⟩

/-- **A principal circle bundle over a compact manifold is trivial exactly when the first Chern
class of its line vanishes.** A smooth principal circle bundle `P` over a compact manifold has a
global section, smooth for the charts through the fibre, if and only if the first Chern class of
its line `P ×_{U(1)} ℂ` vanishes, torsion classes included. -/
theorem exists_section_iff_lineFirstChernClass_eq_zero [CompactSpace M] :
    (∃ s : ∀ x, P x, ContMDiff IM (IM.prod (𝓡 1)) ∞
        fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, s x⟩) ↔
      lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) = 0 :=
  (circleBundleTransitionClass_eq_zero_iff_exists_section P IM).symm.trans
    (circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero P IM)

end CircleBundle

end TauCeti

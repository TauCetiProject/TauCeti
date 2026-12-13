/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ResidueSequence.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Connecting maps for a one-point divisor twist

At a closed codimension-one point `p` with discrete valuation ring, the residue sequence
for adding `p` to a divisor `D` produces a boundary from the zeroth cohomology of the
residue skyscraper to `H¹(X, 𝒪(D))`. The same boundary is defined on the cokernel of
`𝒪(D) ⟶ 𝒪(D + p)` without a choice of parameter. Its kernel consists of principal parts of global
sections of `𝒪(D + p)`, and its image is the kernel of the twist map on first cohomology.
For `D = 0` and a rational point of a proper curve of positive genus, this boundary is
injective.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (cohomologyMapBaseLinear cohomologyMap_id)

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ p : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (p : X))]
  {D : SchemeWeilDivisor X} {p : CodimensionOnePoint X} {g : X.functionFieldˣ}
  (hclosed : IsClosed ({(p : X)} : Set X))
  (hg : X.ord (g : X.functionField) p = WeilDivisor.coeff D p + 1)

include hclosed in
private theorem residueMk_shortExact :
    (ShortComplex.mk (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p))
      (toSkyscraperResidueField g hg) (sheafHomOfLE_toSkyscraperResidueField hg)).ShortExact :=
  (congrArg ShortComplex.ShortExact (residueShortComplex_def hg)).mp
    (residueShortComplex_shortExact hclosed hg)

/-- The cokernel of a point twist is the residue skyscraper in the chosen residue coordinate. -/
noncomputable def pointTwistCokernelIso :
    cokernel (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p)) ≅
      Scheme.skyscraperResidueField (p : X) :=
  colimit.isoColimitCocone ⟨_, (residueMk_shortExact hclosed hg).gIsCokernel⟩

/-- The cokernel identification computes the residue projection. -/
@[reassoc]
theorem cokernel_π_pointTwistCokernelIso_hom :
    cokernel.π (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p)) ≫
      (pointTwistCokernelIso hclosed hg).hom = toSkyscraperResidueField g hg := by
  unfold pointTwistCokernelIso
  exact colimit.isoColimitCocone_ι_hom _ WalkingParallelPair.one

/-- The connecting map of the canonical cokernel sequence for adding a point to a divisor. -/
noncomputable def pointTwistBoundary (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (D : SchemeWeilDivisor X) (p : CodimensionOnePoint X) :
    Cohomology (cokernel (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p))) 0 →ₗ[R]
      Cohomology (sheaf D) 1 :=
  cohomologyδBaseLinear R X
    (TauCeti.cokernelSequence_shortExact (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p))) 0 1 rfl

/-- The boundary vanishes on exactly those principal parts which lift to global sections. -/
theorem exact_cohomologyMap_pointTwistBoundary (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] (D : SchemeWeilDivisor X) (p : CodimensionOnePoint X) :
    Function.Exact
      (cohomologyMapBaseLinear R X (cokernel.π (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p))) 0)
      (pointTwistBoundary R D p) :=
  exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X
    (TauCeti.cokernelSequence_shortExact (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p))) 0

/-- The image of the canonical principal-part boundary is the kernel of the twist map. -/
theorem exact_pointTwistBoundary_cohomologyMap (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] (D : SchemeWeilDivisor X) (p : CodimensionOnePoint X) :
    Function.Exact (pointTwistBoundary R D p)
      (cohomologyMapBaseLinear R X (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p)) 1) := by
  let f := sheafHomOfLE (WeilDivisor.le_add_ofPoint D p)
  let hS := TauCeti.cokernelSequence_shortExact f
  intro x
  have hm := congrFun (coe_cohomologyMapBaseLinear R X f 1) x
  have hex := exact_cohomologyδ_cohomologyMap hS 0 1 rfl x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hex.mp (hm.symm.trans hx)
    exact ⟨y, (cohomologyδBaseLinear_apply R X hS 0 1 rfl y).trans hy⟩
  · rintro ⟨y, hy⟩
    exact hm.trans (hex.mpr ⟨y, (cohomologyδBaseLinear_apply R X hS 0 1 rfl y).symm.trans hy⟩)

/-- The connecting map for the residue sequence at a closed point, linear over the base ring. -/
noncomputable def pointResidueBoundary (R : Type u) [CommRing R] [X.Over (Spec (.of R))] :
    Cohomology (Scheme.skyscraperResidueField (p : X)) 0 →ₗ[R] Cohomology (sheaf D) 1 :=
  cohomologyδBaseLinear R X (residueMk_shortExact hclosed hg) 0 1 rfl

/-- A residue class has zero boundary exactly when it comes from a global section
of the one-point twist. -/
theorem exact_cohomologyMap_pointResidueBoundary
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] :
    Function.Exact (cohomologyMapBaseLinear R X (toSkyscraperResidueField g hg) 0)
      (pointResidueBoundary hclosed hg R) :=
  exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X
    (residueMk_shortExact hclosed hg) 0

/-- A first cohomology class dies after adding the point exactly when it comes from
the residue boundary. -/
theorem exact_pointResidueBoundary_cohomologyMap
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] :
    Function.Exact (pointResidueBoundary hclosed hg R)
      (cohomologyMapBaseLinear R X (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p)) 1) := by
  unfold pointResidueBoundary
  rw [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
  exact exact_cohomologyδ_cohomologyMap (residueMk_shortExact hclosed hg) 0 1 rfl

/-- At a closed point, the canonical boundary agrees with the boundary in residue coordinates. -/
theorem pointTwistBoundary_eq_pointResidueBoundary
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (x : Cohomology (cokernel (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p))) 0) :
    pointTwistBoundary R D p x =
      pointResidueBoundary hclosed hg R
        (cohomologyMap (pointTwistCokernelIso hclosed hg).hom 0 x) := by
  let f := sheafHomOfLE (WeilDivisor.le_add_ofPoint D p)
  let S := ShortComplex.mk f (toSkyscraperResidueField g hg)
    (sheafHomOfLE_toSkyscraperResidueField hg)
  have hS : S.ShortExact := residueMk_shortExact hclosed hg
  let φ : ShortComplex.cokernelSequence f ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := (pointTwistCokernelIso hclosed hg).hom
      comm₁₂ := (Category.id_comp f).trans (Category.comp_id f).symm
      comm₂₃ := (Category.id_comp _).trans
        (cokernel_π_pointTwistCokernelIso_hom hclosed hg).symm }
  let hC := TauCeti.cokernelSequence_shortExact f
  have h := cohomologyδ_naturality hC hS φ 0 1 rfl x
  have hId : cohomologyMap φ.τ₁ 1 = AddMonoidHom.id _ := cohomologyMap_id _ 1
  have he := (DFunLike.congr_fun hId (cohomologyδ hC 0 1 rfl x)).symm.trans h
  exact (cohomologyδBaseLinear_apply R X hC 0 1 rfl x).trans
    (he.trans (cohomologyδBaseLinear_apply R X hS 0 1 rfl
      (cohomologyMap φ.τ₃ 0 x)).symm)

include hclosed in
/-- Adding a closed codimension-one point gives a surjection on first cohomology. -/
theorem cohomologyMap_sheafHomOfLE_add_ofPoint_surjective :
    Function.Surjective (cohomologyMap
      (sheafHomOfLE (WeilDivisor.le_add_ofPoint D p)) 1) := by
  obtain ⟨t, ht⟩ := exists_orderAt_eq p (WeilDivisor.coeff D p + 1)
  rw [orderAt_apply] at ht
  have h₃ : Subsingleton (Cohomology (Scheme.skyscraperResidueField (p : X)) 1) :=
    inferInstance
  intro x
  exact (exact_cohomologyMap_cohomologyMap
    (residueMk_shortExact (g := Additive.toMul t) hclosed ht) 1 x).mp (h₃.elim _ _)

section PositiveGenus

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [Fact (∀ y : X, coheight y ≤ 1)] [IsProper (X ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 1)]

/-- On a proper curve of positive genus, a principal part of order one at a rational
point has zero boundary only if the principal part vanishes. -/
theorem pointTwistBoundary_injective_of_genus_pos
    (hp : (X ↘ Spec (.of k)).residueDegree p = 1) (hgenus : 0 < X.genus k) :
    Function.Injective (pointTwistBoundary k 0 p) := by
  let f := sheafHomOfLE (WeilDivisor.le_add_ofPoint (0 : SchemeWeilDivisor X) p)
  have hS := TauCeti.cokernelSequence_shortExact f
  have hf := (cohomologyMap_sheafHomOfLE_zero_add_ofPoint_bijective_of_genus_pos k hp hgenus).2
  apply (injective_iff_map_eq_zero _).2
  intro t ht
  have hex := exact_cohomologyMap_pointTwistBoundary k 0 p
  rw [coe_cohomologyMapBaseLinear] at hex
  obtain ⟨s, hs⟩ := (hex t).mp ht
  obtain ⟨r, rfl⟩ := hf s
  exact hs.symm.trans ((exact_cohomologyMap_cohomologyMap hS 0).apply_apply_eq_zero r)

end PositiveGenus

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor

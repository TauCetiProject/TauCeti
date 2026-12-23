/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HatDifferential

/-!
# Isomorphisms of Heegaard region systems

The incidence data `TauCeti.HeegaardRegionSystem` of a pointed Heegaard diagram names its
intersection points, its complementary regions and its basepoints by elements of three types. Two
systems with the same curves describe the same diagram when their labels correspond: an
isomorphism (`TauCeti.HeegaardRegionSystem.Iso`) consists of bijections of the intersection points,
of the regions and of the basepoints which keep the curve through each point, the order of the
points along the curves, the regions on the two sides of each arc and the regions of the
basepoints.

Everything the hat complex is built from is read off these data, so an isomorphism identifies the
hat complexes. The generators correspond by moving their points
(`TauCeti.HeegaardRegionSystem.Iso.generatorEquiv`). A domain `D` of the target is read on the
source as `D ∘ e`, where `e` is the bijection of the regions; it connects two generators of the
target exactly when `D ∘ e` connects the corresponding generators of the source
(`TauCeti.HeegaardRegionSystem.Iso.isDomainBetween_generatorEquiv_iff`), and its Maslov index for
region Euler characteristics `χ` is that of `D ∘ e` for `χ ∘ e`
(`TauCeti.HeegaardRegionSystem.Iso.maslovIndex_generatorEquiv`). So the domains counted by the hat
differentials correspond, and the identification of the hat chain groups by the generators
intertwines the two hat differentials
(`TauCeti.HeegaardRegionSystem.Iso.hatDifferential_comp_chainEquiv`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.Iso`: an isomorphism of Heegaard region systems, with its
  identity `TauCeti.HeegaardRegionSystem.Iso.refl`, inverse `TauCeti.HeegaardRegionSystem.Iso.symm`
  and composite `TauCeti.HeegaardRegionSystem.Iso.trans`.
* `TauCeti.HeegaardRegionSystem.Iso.generatorEquiv`: the induced bijection of generators.
* `TauCeti.HeegaardRegionSystem.Iso.chainEquiv`: the induced identification of hat chain groups.

## Main results

* `TauCeti.HeegaardRegionSystem.Iso.isDomainBetween_generatorEquiv_iff`: domains correspond.
* `TauCeti.HeegaardRegionSystem.Iso.maslovIndex_generatorEquiv`: Maslov indices correspond.
* `TauCeti.HeegaardRegionSystem.Iso.hatCoefficient_generatorEquiv`: the hat coefficients agree.
* `TauCeti.HeegaardRegionSystem.Iso.hatDifferential_comp_chainEquiv`: the identification of hat
  chain groups intertwines the hat differentials.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w u' v' w' u'' v'' w''

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {Point' : Type u'} {Region' : Type v'} {Basepoint' : Type w'}
  {Point'' : Type u''} {Region'' : Type v''} {Basepoint'' : Type w''}

variable (H : HeegaardRegionSystem n Point Region Basepoint)
  (H' : HeegaardRegionSystem n Point' Region' Basepoint')

/-- An isomorphism of Heegaard region systems with the same curves: bijections of the intersection
points, of the regions and of the basepoints which keep the `α`- and `β`-curve through each point,
the successors along both families of curves, the regions on the two sides of every arc and the
regions containing the basepoints. -/
@[ext]
structure Iso where
  /-- The bijection of the intersection points. -/
  pointEquiv : Point ≃ Point'
  /-- The bijection of the regions. -/
  regionEquiv : Region ≃ Region'
  /-- The bijection of the basepoints. -/
  basepointEquiv : Basepoint ≃ Basepoint'
  alpha_pointEquiv (p : Point) : H'.alpha (pointEquiv p) = H.alpha p
  beta_pointEquiv (p : Point) : H'.beta (pointEquiv p) = H.beta p
  alphaNext_pointEquiv (p : Point) : H'.alphaNext (pointEquiv p) = pointEquiv (H.alphaNext p)
  betaNext_pointEquiv (p : Point) : H'.betaNext (pointEquiv p) = pointEquiv (H.betaNext p)
  alphaLeft_pointEquiv (p : Point) : H'.alphaLeft (pointEquiv p) = regionEquiv (H.alphaLeft p)
  alphaRight_pointEquiv (p : Point) : H'.alphaRight (pointEquiv p) = regionEquiv (H.alphaRight p)
  betaLeft_pointEquiv (p : Point) : H'.betaLeft (pointEquiv p) = regionEquiv (H.betaLeft p)
  betaRight_pointEquiv (p : Point) : H'.betaRight (pointEquiv p) = regionEquiv (H.betaRight p)
  basepoint_basepointEquiv (z : Basepoint) :
    H'.basepoint (basepointEquiv z) = regionEquiv (H.basepoint z)

namespace Iso

attribute [simp] alpha_pointEquiv beta_pointEquiv alphaNext_pointEquiv betaNext_pointEquiv
  alphaLeft_pointEquiv alphaRight_pointEquiv betaLeft_pointEquiv betaRight_pointEquiv
  basepoint_basepointEquiv

variable {H H'} (e : H.Iso H')

/-- The predecessor along an `α`-curve corresponds as well. -/
@[simp]
theorem alphaNext_symm_pointEquiv (p : Point) :
    H'.alphaNext.symm (e.pointEquiv p) = e.pointEquiv (H.alphaNext.symm p) := by
  rw [Equiv.symm_apply_eq, alphaNext_pointEquiv, Equiv.apply_symm_apply]

/-- The predecessor along a `β`-curve corresponds as well. -/
@[simp]
theorem betaNext_symm_pointEquiv (p : Point) :
    H'.betaNext.symm (e.pointEquiv p) = e.pointEquiv (H.betaNext.symm p) := by
  rw [Equiv.symm_apply_eq, betaNext_pointEquiv, Equiv.apply_symm_apply]

/-- The `α`-curve through a point of the target is that through its preimage. -/
@[simp]
theorem alpha_pointEquiv_symm (p' : Point') :
    H.alpha (e.pointEquiv.symm p') = H'.alpha p' := by
  rw [← e.alpha_pointEquiv, Equiv.apply_symm_apply]

/-- The `β`-curve through a point of the target is that through its preimage. -/
@[simp]
theorem beta_pointEquiv_symm (p' : Point') :
    H.beta (e.pointEquiv.symm p') = H'.beta p' := by
  rw [← e.beta_pointEquiv, Equiv.apply_symm_apply]

/-- The successor along an `α`-curve of the preimage of a point is the preimage of its successor. -/
@[simp]
theorem alphaNext_pointEquiv_symm (p' : Point') :
    H.alphaNext (e.pointEquiv.symm p') = e.pointEquiv.symm (H'.alphaNext p') := by
  rw [Equiv.eq_symm_apply, ← alphaNext_pointEquiv, Equiv.apply_symm_apply]

/-- The successor along a `β`-curve of the preimage of a point is the preimage of its successor. -/
@[simp]
theorem betaNext_pointEquiv_symm (p' : Point') :
    H.betaNext (e.pointEquiv.symm p') = e.pointEquiv.symm (H'.betaNext p') := by
  rw [Equiv.eq_symm_apply, ← betaNext_pointEquiv, Equiv.apply_symm_apply]

/-- The region to the left of the `α`-arc at the preimage of a point is the preimage of the region
to the left of the `α`-arc at the point. -/
@[simp]
theorem alphaLeft_pointEquiv_symm (p' : Point') :
    H.alphaLeft (e.pointEquiv.symm p') = e.regionEquiv.symm (H'.alphaLeft p') := by
  rw [Equiv.eq_symm_apply, ← alphaLeft_pointEquiv, Equiv.apply_symm_apply]

/-- The region to the right of the `α`-arc at the preimage of a point is the preimage of the region
to the right of the `α`-arc at the point. -/
@[simp]
theorem alphaRight_pointEquiv_symm (p' : Point') :
    H.alphaRight (e.pointEquiv.symm p') = e.regionEquiv.symm (H'.alphaRight p') := by
  rw [Equiv.eq_symm_apply, ← alphaRight_pointEquiv, Equiv.apply_symm_apply]

/-- The region to the left of the `β`-arc at the preimage of a point is the preimage of the region
to the left of the `β`-arc at the point. -/
@[simp]
theorem betaLeft_pointEquiv_symm (p' : Point') :
    H.betaLeft (e.pointEquiv.symm p') = e.regionEquiv.symm (H'.betaLeft p') := by
  rw [Equiv.eq_symm_apply, ← betaLeft_pointEquiv, Equiv.apply_symm_apply]

/-- The region to the right of the `β`-arc at the preimage of a point is the preimage of the region
to the right of the `β`-arc at the point. -/
@[simp]
theorem betaRight_pointEquiv_symm (p' : Point') :
    H.betaRight (e.pointEquiv.symm p') = e.regionEquiv.symm (H'.betaRight p') := by
  rw [Equiv.eq_symm_apply, ← betaRight_pointEquiv, Equiv.apply_symm_apply]

/-- The region of the preimage of a basepoint is the preimage of its region. -/
@[simp]
theorem basepoint_basepointEquiv_symm (z' : Basepoint') :
    H.basepoint (e.basepointEquiv.symm z') = e.regionEquiv.symm (H'.basepoint z') := by
  rw [Equiv.eq_symm_apply, ← basepoint_basepointEquiv, Equiv.apply_symm_apply]

section Group

variable (H) in
/-- The identity isomorphism of a region system. -/
def refl : H.Iso H where
  pointEquiv := Equiv.refl Point
  regionEquiv := Equiv.refl Region
  basepointEquiv := Equiv.refl Basepoint
  alpha_pointEquiv _ := rfl
  beta_pointEquiv _ := rfl
  alphaNext_pointEquiv _ := rfl
  betaNext_pointEquiv _ := rfl
  alphaLeft_pointEquiv _ := rfl
  alphaRight_pointEquiv _ := rfl
  betaLeft_pointEquiv _ := rfl
  betaRight_pointEquiv _ := rfl
  basepoint_basepointEquiv _ := rfl

/-- The inverse of an isomorphism. -/
def symm : H'.Iso H where
  pointEquiv := e.pointEquiv.symm
  regionEquiv := e.regionEquiv.symm
  basepointEquiv := e.basepointEquiv.symm
  alpha_pointEquiv := e.alpha_pointEquiv_symm
  beta_pointEquiv := e.beta_pointEquiv_symm
  alphaNext_pointEquiv := e.alphaNext_pointEquiv_symm
  betaNext_pointEquiv := e.betaNext_pointEquiv_symm
  alphaLeft_pointEquiv := e.alphaLeft_pointEquiv_symm
  alphaRight_pointEquiv := e.alphaRight_pointEquiv_symm
  betaLeft_pointEquiv := e.betaLeft_pointEquiv_symm
  betaRight_pointEquiv := e.betaRight_pointEquiv_symm
  basepoint_basepointEquiv := e.basepoint_basepointEquiv_symm

/-- The composite of two isomorphisms. -/
def trans {H'' : HeegaardRegionSystem n Point'' Region'' Basepoint''} (e' : H'.Iso H'') :
    H.Iso H'' where
  pointEquiv := e.pointEquiv.trans e'.pointEquiv
  regionEquiv := e.regionEquiv.trans e'.regionEquiv
  basepointEquiv := e.basepointEquiv.trans e'.basepointEquiv
  alpha_pointEquiv _ := by simp
  beta_pointEquiv _ := by simp
  alphaNext_pointEquiv _ := by simp
  betaNext_pointEquiv _ := by simp
  alphaLeft_pointEquiv _ := by simp
  alphaRight_pointEquiv _ := by simp
  betaLeft_pointEquiv _ := by simp
  betaRight_pointEquiv _ := by simp
  basepoint_basepointEquiv _ := by simp

/-- The bijection of points of the identity isomorphism is the identity. -/
@[simp]
theorem refl_pointEquiv : (refl H).pointEquiv = Equiv.refl Point :=
  (rfl)

/-- The bijection of regions of the identity isomorphism is the identity. -/
@[simp]
theorem refl_regionEquiv : (refl H).regionEquiv = Equiv.refl Region :=
  (rfl)

/-- The bijection of basepoints of the identity isomorphism is the identity. -/
@[simp]
theorem refl_basepointEquiv : (refl H).basepointEquiv = Equiv.refl Basepoint :=
  (rfl)

/-- The bijection of points of the inverse is the inverse bijection. -/
@[simp]
theorem symm_pointEquiv : e.symm.pointEquiv = e.pointEquiv.symm :=
  (rfl)

/-- The bijection of regions of the inverse is the inverse bijection. -/
@[simp]
theorem symm_regionEquiv : e.symm.regionEquiv = e.regionEquiv.symm :=
  (rfl)

/-- The bijection of basepoints of the inverse is the inverse bijection. -/
@[simp]
theorem symm_basepointEquiv : e.symm.basepointEquiv = e.basepointEquiv.symm :=
  (rfl)

/-- The bijection of points of a composite is the composite of the bijections. -/
@[simp]
theorem trans_pointEquiv {H'' : HeegaardRegionSystem n Point'' Region'' Basepoint''}
    (e' : H'.Iso H'') : (e.trans e').pointEquiv = e.pointEquiv.trans e'.pointEquiv :=
  (rfl)

/-- The bijection of regions of a composite is the composite of the bijections. -/
@[simp]
theorem trans_regionEquiv {H'' : HeegaardRegionSystem n Point'' Region'' Basepoint''}
    (e' : H'.Iso H'') : (e.trans e').regionEquiv = e.regionEquiv.trans e'.regionEquiv :=
  (rfl)

/-- The bijection of basepoints of a composite is the composite of the bijections. -/
@[simp]
theorem trans_basepointEquiv {H'' : HeegaardRegionSystem n Point'' Region'' Basepoint''}
    (e' : H'.Iso H'') : (e.trans e').basepointEquiv = e.basepointEquiv.trans e'.basepointEquiv :=
  (rfl)

end Group

section Generator

/-- The bijection of generators induced by an isomorphism: the same matching of the curves, with
the points moved by the bijection of intersection points. -/
def generatorEquiv : H.Generator ≃ H'.Generator where
  toFun x := ⟨x.fst, fun i =>
    ⟨e.pointEquiv (x.snd i), (e.alpha_pointEquiv _).trans (x.snd i).property.left,
      (e.beta_pointEquiv _).trans (x.snd i).property.right⟩⟩
  invFun x := ⟨x.fst, fun i =>
    ⟨e.pointEquiv.symm (x.snd i), (e.alpha_pointEquiv_symm _).trans (x.snd i).property.left,
      (e.beta_pointEquiv_symm _).trans (x.snd i).property.right⟩⟩
  left_inv x := H.point_injective (funext fun i => by simp)
  right_inv x := H'.point_injective (funext fun i => by simp)

/-- The image of a generator has the same matching of the curves. -/
@[simp]
theorem generatorEquiv_fst (x : H.Generator) : (e.generatorEquiv x).fst = x.fst :=
  (rfl)

/-- The point of the image of a generator on the `α`-curve `i` is the image of its point. -/
@[simp]
theorem coe_generatorEquiv_snd (x : H.Generator) (i : Fin n) :
    ((e.generatorEquiv x).snd i : Point') = e.pointEquiv (x.snd i) :=
  (rfl)

/-- The point of the image of a generator on the `α`-curve `i` is the image of its point, in terms
of `TauCeti.HeegaardIntersectionSystem.point`. -/
theorem point_generatorEquiv (x : H.Generator) (i : Fin n) :
    H'.point (e.generatorEquiv x) i = e.pointEquiv (H.point x i) := by
  simp

/-- The `0`-chain of the image of a generator is that of the generator, moved by the bijection of
intersection points. -/
@[simp]
theorem generatorChain_generatorEquiv (x : H.Generator) (p : Point) :
    H'.generatorChain (e.generatorEquiv x) (e.pointEquiv p) = H.generatorChain x p := by
  classical
  simp only [HeegaardIntersectionSystem.generatorChain_apply, alpha_pointEquiv,
    point_generatorEquiv, e.pointEquiv.injective.eq_iff]

variable (H) in
/-- The identity isomorphism induces the identity of the generators. -/
@[simp]
theorem refl_generatorEquiv : (refl H).generatorEquiv = Equiv.refl H.Generator :=
  (rfl)

/-- The inverse isomorphism induces the inverse bijection of generators. -/
@[simp]
theorem symm_generatorEquiv : e.symm.generatorEquiv = e.generatorEquiv.symm :=
  (rfl)

/-- A composite isomorphism induces the composite bijection of generators. -/
@[simp]
theorem trans_generatorEquiv {H'' : HeegaardRegionSystem n Point'' Region'' Basepoint''}
    (e' : H'.Iso H'') : (e.trans e').generatorEquiv = e.generatorEquiv.trans e'.generatorEquiv :=
  (rfl)

end Generator

section Domain

/-- The boundary of the `α`-part of a domain of the target, read on the source. -/
private theorem alphaArcBoundary_alphaBoundary_comp (D : Region' → ℤ) :
    H'.alphaArcBoundary (H'.alphaBoundary D) ∘ e.pointEquiv =
      H.alphaArcBoundary (H.alphaBoundary (D ∘ e.regionEquiv)) := by
  funext p
  simp

/-- The boundary of the `β`-part of a domain of the target, read on the source. -/
private theorem betaArcBoundary_betaBoundary_comp (D : Region' → ℤ) :
    H'.betaArcBoundary (H'.betaBoundary D) ∘ e.pointEquiv =
      H.betaArcBoundary (H.betaBoundary (D ∘ e.regionEquiv)) := by
  funext p
  simp

/-- A domain of the target connects the images of two generators exactly when the domain read on
the source connects them. -/
theorem isDomainBetween_generatorEquiv_iff {x y : H.Generator} {D : Region' → ℤ} :
    H'.IsDomainBetween (e.generatorEquiv x) (e.generatorEquiv y) D ↔
      H.IsDomainBetween x y (D ∘ e.regionEquiv) := by
  have hinj := e.pointEquiv.surjective.injective_comp_right (γ := ℤ)
  have hchain (z : H.Generator) :
      H'.generatorChain (e.generatorEquiv z) ∘ e.pointEquiv = H.generatorChain z :=
    funext fun p => e.generatorChain_generatorEquiv z p
  rw [isDomainBetween_iff, isDomainBetween_iff, ← hinj.eq_iff,
    ← hinj.eq_iff (a := H'.betaArcBoundary _)]
  simp only [Pi.sub_comp, alphaArcBoundary_alphaBoundary_comp, betaArcBoundary_betaBoundary_comp,
    hchain]

/-- The point measure of a domain of the target at the image of a point is that of the domain
read on the source. -/
theorem pointMeasure_pointEquiv (D : Region' → ℤ) (p : Point) :
    H'.pointMeasure D (e.pointEquiv p) = H.pointMeasure (D ∘ e.regionEquiv) p := by
  simp

/-- The point measure of a domain of the target at the image of a generator is that of the domain
read on the source. -/
theorem generatorPointMeasure_generatorEquiv (x : H.Generator) (D : Region' → ℤ) :
    H'.generatorPointMeasure (e.generatorEquiv x) D =
      H.generatorPointMeasure x (D ∘ e.regionEquiv) := by
  simp only [generatorPointMeasure_apply, point_generatorEquiv, pointMeasure_pointEquiv]

/-- The corners at the image of a point lie in the images of the corners at the point. -/
@[simp]
theorem cornerRegion_pointEquiv (p : Point) (k : Fin 4) :
    H'.cornerRegion (e.pointEquiv p) k = e.regionEquiv (H.cornerRegion p k) := by
  fin_cases k <;> simp [cornerRegion_eq]

/-- The image of a region has as many corners as the region. -/
@[simp]
theorem cornerCount_regionEquiv [Fintype Point] [Fintype Point'] [DecidableEq Region]
    [DecidableEq Region'] (r : Region) :
    H'.cornerCount (e.regionEquiv r) = H.cornerCount r := by
  rw [cornerCount_eq_card, cornerCount_eq_card]
  refine Finset.card_equiv (e.pointEquiv.prodCongr (Equiv.refl (Fin 4))).symm fun c => ?_
  rcases c with ⟨p', k⟩
  obtain ⟨p, rfl⟩ := e.pointEquiv.surjective p'
  simp

/-- The Euler measure of a domain of the target, for Euler characteristics `χ'` of its regions,
is that of the domain read on the source, for the Euler characteristics `χ' ∘ e`. -/
theorem eulerMeasure_eq [Fintype Point] [Fintype Point'] [DecidableEq Region]
    [DecidableEq Region'] [Fintype Region] [Fintype Region'] (χ' : Region' → ℤ)
    (D : Region' → ℤ) :
    H'.eulerMeasure χ' D = H.eulerMeasure (χ' ∘ e.regionEquiv) (D ∘ e.regionEquiv) := by
  simp only [eulerMeasure_apply, Function.comp_apply]
  exact (Fintype.sum_equiv e.regionEquiv _ _ fun r => by simp).symm

/-- The Maslov index of a domain of the target between the images of two generators is that of
the domain read on the source. -/
theorem maslovIndex_generatorEquiv [Fintype Point] [Fintype Point'] [DecidableEq Region]
    [DecidableEq Region'] [Fintype Region] [Fintype Region'] (χ' : Region' → ℤ)
    (x y : H.Generator) (D : Region' → ℤ) :
    H'.maslovIndex χ' (e.generatorEquiv x) (e.generatorEquiv y) D =
      H.maslovIndex (χ' ∘ e.regionEquiv) x y (D ∘ e.regionEquiv) := by
  simp only [maslovIndex_apply, e.eulerMeasure_eq, generatorPointMeasure_generatorEquiv]

end Domain

section Chain

/-- The identification of the hat chain groups, with any coefficients, induced by the bijection
of generators. -/
noncomputable def chainEquiv (R : Type*) [Semiring R] :
    (H.Generator →₀ R) ≃ₗ[R] (H'.Generator →₀ R) :=
  Finsupp.domLCongr e.generatorEquiv

/-- The identification of the hat chain groups sends each generator to its image. -/
@[simp]
theorem chainEquiv_single {R : Type*} [Semiring R] (x : H.Generator) (a : R) :
    e.chainEquiv R (Finsupp.single x a) = Finsupp.single (e.generatorEquiv x) a :=
  Finsupp.domLCongr_single _ _ _

/-- The coefficient of the image of a generator in the image of a chain is the coefficient of the
generator in the chain. -/
@[simp]
theorem chainEquiv_apply_generatorEquiv {R : Type*} [Semiring R] (c : H.Generator →₀ R)
    (x : H.Generator) : e.chainEquiv R c (e.generatorEquiv x) = c x := by
  simp [chainEquiv, Finsupp.domLCongr_apply]

variable (H) in
/-- The identity isomorphism induces the identity of the hat chain groups. -/
@[simp]
theorem refl_chainEquiv (R : Type*) [Semiring R] :
    (refl H).chainEquiv R = LinearEquiv.refl R (H.Generator →₀ R) :=
  Finsupp.domLCongr_refl

/-- The inverse isomorphism induces the inverse identification of the hat chain groups. -/
@[simp]
theorem symm_chainEquiv (R : Type*) [Semiring R] :
    e.symm.chainEquiv R = (e.chainEquiv R).symm :=
  (Finsupp.domLCongr_symm e.generatorEquiv).symm

/-- A composite isomorphism induces the composite identification of the hat chain groups. -/
@[simp]
theorem trans_chainEquiv {H'' : HeegaardRegionSystem n Point'' Region'' Basepoint''}
    (e' : H'.Iso H'') (R : Type*) [Semiring R] :
    (e.trans e').chainEquiv R = e.chainEquiv R ≪≫ₗ e'.chainEquiv R :=
  (Finsupp.domLCongr_trans e.generatorEquiv e'.generatorEquiv).symm

end Chain

section Hat

variable [Fintype Point] [Fintype Point'] [DecidableEq Region] [DecidableEq Region']
  [Fintype Region] [Fintype Region']

/-- A domain of the target is counted by its hat differential between the images of two
generators exactly when the domain read on the source is counted between them. -/
theorem mem_hatDomains_generatorEquiv_iff {χ' : Region' → ℤ} {x y : H.Generator}
    {D : Region' → ℤ} :
    D ∈ H'.hatDomains χ' (e.generatorEquiv x) (e.generatorEquiv y) ↔
      D ∘ e.regionEquiv ∈ H.hatDomains (χ' ∘ e.regionEquiv) x y := by
  simp only [mem_hatDomains_iff, e.isDomainBetween_generatorEquiv_iff,
    e.maslovIndex_generatorEquiv, ← e.basepointEquiv.forall_congr_right (q := fun z' =>
      D (H'.basepoint z') = 0), basepoint_basepointEquiv, Function.comp_apply, Pi.le_def,
    Pi.zero_apply, ← e.regionEquiv.forall_congr_right (q := fun r' => 0 ≤ D r')]

/-- The hat coefficient between the images of two generators is that between the generators, for
the Euler characteristics read on the source. -/
@[simp]
theorem hatCoefficient_generatorEquiv (χ' : Region' → ℤ) (x y : H.Generator) :
    H'.hatCoefficient χ' (e.generatorEquiv x) (e.generatorEquiv y) =
      H.hatCoefficient (χ' ∘ e.regionEquiv) x y := by
  have hinj : Function.Injective fun D : Region' → ℤ => D ∘ e.regionEquiv :=
    e.regionEquiv.surjective.injective_comp_right
  have hpre : H'.hatDomains χ' (e.generatorEquiv x) (e.generatorEquiv y) =
      (fun D : Region' → ℤ => D ∘ e.regionEquiv) ⁻¹' H.hatDomains (χ' ∘ e.regionEquiv) x y :=
    Set.ext fun _ => e.mem_hatDomains_generatorEquiv_iff
  rw [hatCoefficient_def, hatCoefficient_def, hpre,
    Set.ncard_preimage_of_injective_subset_range hinj fun D _ =>
      ⟨D ∘ e.regionEquiv.symm, by simp [Function.comp_assoc]⟩]

/-- The identification of the hat chain groups intertwines the hat differential of the target,
for Euler characteristics `χ'` of its regions, with that of the source, for the Euler
characteristics `χ' ∘ e`. -/
theorem hatDifferential_comp_chainEquiv (χ' : Region' → ℤ) :
    H'.hatDifferential χ' ∘ₗ (e.chainEquiv (ZMod 2)).toLinearMap =
      (e.chainEquiv (ZMod 2)).toLinearMap ∘ₗ H.hatDifferential (χ' ∘ e.regionEquiv) := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y' => ?_
  obtain ⟨y, rfl⟩ := e.generatorEquiv.surjective y'
  simp [hatDifferential_single_apply]

end Hat

end Iso

end HeegaardRegionSystem

end TauCeti

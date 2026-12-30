/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The gauge group of a commutative structure group

Let `P → B` be a smooth principal `G`-bundle whose structure group `G` is commutative, such as a
circle or a torus. A gauge function `u : P → G` satisfies `u (x · g) = g⁻¹ u(x) g = u(x)`, so it
is constant along the fibres, and it descends along the bundle projection `π` to a smooth map
`B → G` (`TauCeti.ManifoldTotalSpace.existsUnique_contMDiff_comp_proj_eq`). Conversely every
smooth map `f : B → G` gives the gauge function `f ∘ π`. Thus the gauge group is the group of smooth
maps from the base to the structure group,

`𝒢 ≃* C^∞(B, G)`

(`TauCeti.PrincipalBundle.gaugeGroupEquivContMDiffMap`), whatever the topology of `P`. In
particular the gauge group of a principal circle bundle is the group of smooth circle-valued maps
on the base. For the equivalence, transitivity on each fibre suffices in place of principality.
For a noncommutative group, a gauge function need not be constant on fibres. On the trivial
bundle, `u(b, g) = g⁻¹ f(b) g` still identifies gauge functions with smooth maps from the base
(`TauCeti.PrincipalBundle.trivialGaugeEquiv`).

For a principal bundle with commutative group, the gauge action on connection forms is a
translation by a form from the base: for the left action `u • A = (Φ_{u⁻¹})^* A` of
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action` and the map `ū : B → G` of `u`,

`u • A = A + π^* ((ū⁻¹)^* θ)`

(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeGroup_smul_eq_add_mpullback_proj`), where `θ` is
the left Maurer–Cartan form of `G`. For the circle, `(ū⁻¹)^* θ` is minus the logarithmic
derivative of `ū`, which identifies the gauge action on the connections of a principal circle
bundle with the gauge action on the connections of the trivial bundle.

## Main definitions

* `TauCeti.PrincipalBundle.gaugeGroupEquivContMDiffMap`: for a commutative structure group, the
  gauge group is the group of smooth maps from the base to the structure group.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeGroup_smul_eq_add_mpullback_proj`: the gauge
  action on connection forms is the translation by the pullback of `(ū⁻¹)^* θ`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the gauge group of a principal bundle with
  abelian structure group as the maps from the base to the group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (homeomorph proj proj_homeomorph)

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LieGroup IG ∞ G] [IsMulCommutative G]

/-- A smooth map `f : B → G`, composed with the bundle projection, is a gauge function of a
commutative structure group. -/
private theorem comp_proj_mem_gaugeGroup_of_isMulCommutative (f : C^∞⟮IB, B; IG, G⟯) :
    f ∘ proj G P ∈ gaugeGroup G P IB IG :=
  comp_proj_mem_gaugeGroup f.contMDiff fun b ↦ Subgroup.mem_center_iff.2 fun g ↦ mul_comm' g (f b)

variable (G P IB IG) in
/-- Composition with the bundle projection, as a homomorphism from the smooth maps on the base to
the gauge group of a commutative structure group. -/
private def compProjMonoidHom : C^∞⟮IB, B; IG, G⟯ →* gaugeGroup G P IB IG where
  toFun f := ⟨f ∘ proj G P, comp_proj_mem_gaugeGroup_of_isMulCommutative f⟩
  map_one' := (rfl)
  map_mul' _ _ := (rfl)

private theorem compProjMonoidHom_apply (f : C^∞⟮IB, B; IG, G⟯) (x : ManifoldTotalSpace G P) :
    (compProjMonoidHom G P IB IG f : ManifoldTotalSpace G P → G) x = f (proj G P x) :=
  (rfl)

private theorem compProjMonoidHom_injective :
    Injective (compProjMonoidHom G P IB IG) := fun f f' h ↦
  ContMDiffMap.ext fun b ↦ by
    obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    simpa only [compProjMonoidHom_apply] using congrFun (congrArg Subtype.val h) x

section

variable [∀ b, MulAction.IsPretransitive Gᵐᵒᵖ (P b)]

/-- A gauge function of a commutative structure group is the composition of a smooth map on the
base with the bundle projection: it is constant along the fibres, which are the orbits of the
right action, and smooth maps constant on the fibres of the projection `π` descend. -/
private theorem compProjMonoidHom_surjective :
    Surjective (compProjMonoidHom G P IB IG) := by
  rintro ⟨u, hu⟩
  have hfac : FactorsThrough u (proj G P) := fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G hxy
    exact (apply_op_smul_of_mem_gaugeGroup_of_isMulCommutative hu g x).symm
  obtain ⟨f, ⟨hf, hfu⟩, -⟩ := ManifoldTotalSpace.existsUnique_contMDiff_comp_proj_eq
    (contMDiff_of_mem_gaugeGroup hu) fun x y hxy ↦ hfac (by rwa [proj_homeomorph, proj_homeomorph])
  let f' : C^∞⟮IB, B; IG, G⟯ := ⟨f, hf⟩
  refine ⟨f', Subtype.ext (funext fun x ↦ ?_)⟩
  obtain ⟨x, rfl⟩ := (homeomorph G P).surjective x
  rw [compProjMonoidHom_apply, proj_homeomorph]
  simpa only [f', ContMDiffMap.coeFn_mk, Subtype.coe_mk] using hfu x

variable (G P IB IG) in
/-- **The gauge group of a commutative structure group is the group of smooth maps from the base
to the structure group.** A gauge function `u` is constant along the fibres, since
`u (x · g) = g⁻¹ u(x) g = u(x)`, so it is `ū ∘ π` for a unique smooth `ū : B → G`; conversely every
such composition is a gauge function. The action need only be transitive on each fibre. -/
def gaugeGroupEquivContMDiffMap : gaugeGroup G P IB IG ≃* C^∞⟮IB, B; IG, G⟯ :=
  (MulEquiv.ofBijective (compProjMonoidHom G P IB IG)
    ⟨compProjMonoidHom_injective, compProjMonoidHom_surjective⟩).symm

/-- The gauge function of a smooth map `f : B → G` is `f ∘ π`. -/
@[simp]
theorem coe_gaugeGroupEquivContMDiffMap_symm (f : C^∞⟮IB, B; IG, G⟯) :
    (((gaugeGroupEquivContMDiffMap G P IB IG).symm f : gaugeGroup G P IB IG) :
        ManifoldTotalSpace G P → G) =
      f ∘ proj G P :=
  (rfl)

/-- The smooth map on the base of a gauge function `u` takes the value `u(x)` at the projection of
`x`. -/
@[simp]
theorem gaugeGroupEquivContMDiffMap_apply_proj (u : gaugeGroup G P IB IG)
    (x : ManifoldTotalSpace G P) :
    gaugeGroupEquivContMDiffMap G P IB IG u (proj G P x) = (u : ManifoldTotalSpace G P → G) x := by
  conv_rhs => rw [← (gaugeGroupEquivContMDiffMap G P IB IG).symm_apply_apply u,
    coe_gaugeGroupEquivContMDiffMap_symm]
  rfl

/-- A gauge function is the composition of its smooth map on the base with the bundle
projection. -/
theorem gaugeGroupEquivContMDiffMap_comp_proj (u : gaugeGroup G P IB IG) :
    gaugeGroupEquivContMDiffMap G P IB IG u ∘ proj G P = (u : ManifoldTotalSpace G P → G) :=
  funext (gaugeGroupEquivContMDiffMap_apply_proj u)

end

namespace IsConnectionForm

variable [PrincipalBundle G P] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The gauge action of a commutative structure group is a translation by a form from the
base.** For a connection form `A` and a gauge function `u` with smooth map `ū : B → G` on the base,
`u • A = A + π^* ((ū⁻¹)^* θ)`, where `θ` is the left Maurer–Cartan form of `G`. -/
theorem gaugeGroup_smul_eq_add_mpullback_proj (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) :
    u • A = A + SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
      (SmoothForm.mpullback (gaugeGroupEquivContMDiffMap G P IB IG u⁻¹)
        (gaugeGroupEquivContMDiffMap G P IB IG u⁻¹).contMDiff (leftMaurerCartanForm IG G)) := by
  rw [gaugeGroup_smul_def,
    hA.mpullback_gaugeMap_of_isMulCommutative (contMDiff_of_mem_gaugeGroup u⁻¹.property),
    SmoothForm.mpullback_mpullback]
  congr 1
  exact SmoothForm.mpullback_congr _ _ (gaugeGroupEquivContMDiffMap_comp_proj u⁻¹).symm _

end IsConnectionForm

end TauCeti.PrincipalBundle

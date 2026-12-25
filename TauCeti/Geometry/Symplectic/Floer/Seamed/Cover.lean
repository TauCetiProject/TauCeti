/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.PathComponent
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.AdditiveKer
public import TauCeti.AlgebraicTopology.UniversalCover.Map

/-!
# The reference-cylinder cover of a space of seamed paths

The Floer theory of a symplectomorphism `φ` of a closed symplectic manifold `F` is built on the
space of `φ`-seamed paths, the paths `γ` with `γ 1 = φ (γ 0)` (`TauCeti.SeamedPath`), whose constant
paths are the fixed points of `φ`. The generators of the Floer complex, the fixed points, lie in
path components of this space; in each such component `C` one fixes a reference seamed path `γ₀`. A
generator `γ` of `C` is then lifted to a homotopy class of paths from `γ₀` to `γ` in `C`, a
*reference cylinder*, modulo the loops at `γ₀` that are invisible to the action and the index. This
file constructs that covering space of `C`.

A loop of seamed paths at `γ₀` sweeps out a torus in the mapping torus `Y_φ`, with class
`TauCeti.SeamedPath.torusClassHom` in `H₂(Y_φ; ℤ)`. Let `Iω : H₂(Y_φ; ℤ) → ℝ` and
`Ic : H₂(Y_φ; ℤ) → ℤ` be homomorphisms: in the application, the periods of the closed vertical
two-form induced by the symplectic form, and the first Chern number of the vertical tangent bundle.
They are the two transgressions of loops of seamed paths. Together they define the **period
homomorphism** `π₁(C, γ₀) → ℝ × ℤ` (`TauCeti.Floer.seamedPeriodHom`), whose image is the
**period group** `Γ` (`TauCeti.Floer.seamedPeriodGroup`); the **period class** of a loop is its
image in `Γ` (`TauCeti.Floer.seamedPeriodClass`). The two transgressions need not vanish when `ω`
and `c₁` vanish on spheres of `F`: for `φ = id` on a torus `F = ℝ² / ℤ²`, the loop `s ↦ γ_s` of
seamed paths `γ_s t = (t, s)` sweeps out a torus covering `F` once, of nonzero area.

The **reference-cylinder cover** `TauCeti.Floer.ReferenceCylinderCover γ₀ Iω Ic` is the connected
covering space of `C` attached to the joint kernel of the two transgressions
(`TauCeti.Floer.referenceCylinderCoverSubgroup`), the quotient of the universal cover of `C` by
it. When `C` is locally path-connected and semilocally simply connected, for instance when the
space of seamed paths is, the projection is a covering map
(`TauCeti.Floer.isCoveringMap_referenceCylinderCoverProj`), so paths and their homotopies in `C`
lift to it. The cover is regular with deck group `Γ`
(`TauCeti.Floer.referenceCylinderCoverDeckEquiv`): the period class of a loop acts by transport
around that loop (`TauCeti.Floer.seamedPeriodClass_vadd_mk`), and every fibre is a
torsor under `Γ` (`TauCeti.Floer.instAddTorsorReferenceCylinderCoverFiber`), the difference of two
points of a fibre being the period class of the loop relating them
(`TauCeti.Floer.ReferenceCylinderCover.vsub_mk`).

**Transport.** A homeomorphism `e` from the `φ`-seamed paths to the `ψ`-seamed paths maps the
path component `C` of `γ₀` homeomorphically onto the path component `C'` of `e γ₀`
(`TauCeti.Floer.seamedPathComponentCongr`), bijectively on fundamental groups
(`TauCeti.Floer.map_seamedPathComponentCongr_bijective`), and the torus class of a transported
loop is the torus class of the image of the loop under `e`
(`TauCeti.Floer.seamedTorusClassHom_ofMul_map_seamedPathComponentCongr`). Suppose transport
multiplies the period class of every loop by a sign `ε`, from transgressions `Iω`, `Ic` of `φ` to
transgressions `Iω'`, `Ic'` of `ψ`. Then the period groups of `C` and `C'` agree
(`TauCeti.Floer.seamedPeriodGroup_homeomorph`), transport carries the subgroup of the
reference-cylinder cover of `γ₀` onto that of `e γ₀`
(`TauCeti.Floer.mapOfEq_seamedPathComponentCongr_mem_referenceCylinderCoverSubgroup_iff`), and it
lifts to a homeomorphism of the reference-cylinder covers themselves
(`TauCeti.Floer.referenceCylinderCoverCongr`): a reference cylinder from `γ₀` to `γ`, a path of
seamed paths, goes to its image under `e`, a reference cylinder from `e γ₀` to `e γ`. It lies over
transport (`TauCeti.Floer.referenceCylinderCoverProj_referenceCylinderCoverCongr`), keeps the
reference point (`TauCeti.Floer.referenceCylinderCoverCongr_basepoint`), and intertwines the deck
actions of the common period group `Γ` by the sign
(`TauCeti.Floer.referenceCylinderCoverCongr_vadd`).

**Reversal.** Reversing time turns `φ`-seamed paths into `φ⁻¹`-seamed paths
(`TauCeti.SeamedPath.symmHomeomorph`). The torus swept out by a reversed loop is, through the
homeomorphism `Y_φ ≃ₜ Y_{φ⁻¹}`, `[x, t] ↦ [x, 1 - t]` (`TauCeti.MappingTorus.symmHomeomorph`), the
torus swept out by the loop with the opposite orientation
(`TauCeti.Floer.seamedTorusClassHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph`). So for
transgressions `Iω'`, `Ic'` on `H₂(Y_{φ⁻¹}; ℤ)` that read through this homeomorphism as `Iω`, `Ic`,
the period class of a reversed loop is the negative of the period class of the loop
(`TauCeti.Floer.seamedPeriodHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph`): transport
along reversal has the sign `-1`. The period groups of `γ₀` and of the reversed path `γ₀⁻` agree
(`TauCeti.Floer.seamedPeriodGroup_symmHomeomorph`), and reversal of reference cylinders
(`TauCeti.Floer.referenceCylinderCoverSymm`) reverses a reference cylinder from `γ₀` to `γ` into
one from `γ₀⁻` to `γ⁻`. It intertwines the deck actions of `Γ` by negation
(`TauCeti.Floer.referenceCylinderCoverSymm_vadd`): transporting a reference cylinder around a
loop of period class `g` and reversing gives the reversed cylinder transported by `-g`.

This is the analogue, for seamed paths, of the cap cover of the contractible free loops
(`TauCeti.Floer.CapCover`): for `φ = id` the seamed paths are the free loops, and the reference
cylinder replaces the cap. Both are covers attached to the kernel of an onto homomorphism
`π₁ → Γ`, and their deck groups, actions and fibre torsors come from that generic construction
(`TauCeti.UniversalCover.deckAdditiveKerEquiv`).

## Main definitions

* `TauCeti.Floer.seamedTorusClassHom γ₀`: the torus class `π₁(C, γ₀) → H₂(Y_φ; ℤ)`.
* `TauCeti.Floer.seamedPeriodHom γ₀ Iω Ic`: the period homomorphism `π₁(C, γ₀) → ℝ × ℤ`.
* `TauCeti.Floer.seamedPeriodGroup γ₀ Iω Ic`: its image, the period group `Γ`.
* `TauCeti.Floer.seamedPeriodClass γ₀ Iω Ic`: the period homomorphism onto `Γ`.
* `TauCeti.Floer.referenceCylinderCoverSubgroup γ₀ Iω Ic`: its kernel, read in the fundamental group
  of `C`.
* `TauCeti.Floer.ReferenceCylinderCover`, `TauCeti.Floer.referenceCylinderCoverProj`: the
  reference-cylinder cover and its projection to `C`.
* `TauCeti.Floer.referenceCylinderCoverDeckEquiv`: the deck group of the cover is `Γ`.
* `TauCeti.Floer.referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot`: when `Γ = 0`, the
  cover is the path component itself.
* `TauCeti.Floer.seamedPathComponentCongr γ₀ e`: transport along a homeomorphism `e` of seamed
  paths, a homeomorphism from the path component of `γ₀` to that of `e γ₀`.
* `TauCeti.Floer.referenceCylinderCoverCongr`: transport of reference cylinders, a homeomorphism
  from the reference-cylinder cover of `γ₀` to that of `e γ₀`, when transport multiplies period
  classes by a sign.
* `TauCeti.Floer.referenceCylinderCoverSymm`: reversal of reference cylinders, a homeomorphism
  from the reference-cylinder cover of `γ₀` to that of the reversed path.

## Main results

* `TauCeti.Floer.seamedPeriodHom_eq_zero_iff`: a loop of seamed paths has trivial period class
  exactly when both transgressions vanish on the torus it sweeps out.
* `TauCeti.Floer.referenceCylinderCoverSubgroup_eq_top_iff`: every loop of seamed paths at `γ₀`
  has zero period class exactly when `Γ = 0`.
* `TauCeti.Floer.isCoveringMap_referenceCylinderCoverProj`,
  `TauCeti.Floer.isRegular_referenceCylinderCoverProj`: the cover is a regular covering space.
* `TauCeti.Floer.mem_range_mapOfEq_referenceCylinderCoverProj_iff`: a loop of seamed paths lifts
  to a loop of the cover exactly when both transgressions vanish on the torus it sweeps out.
* `TauCeti.Floer.seamedPeriodClass_vadd_mk`: the period class of a loop acts on the
  cover as the loop acts on the universal cover.
* `TauCeti.Floer.ReferenceCylinderCover.vsub_mk`: the difference of two points of a fibre is the
  period class of the loop relating them.
* `TauCeti.Floer.map_seamedPathComponentCongr_bijective`: transport is bijective on fundamental
  groups of the path components.
* `TauCeti.Floer.seamedPeriodGroup_homeomorph`, `TauCeti.Floer.referenceCylinderCoverCongr_vadd`:
  when transport multiplies period classes by a sign, the period group does not change, and
  transport of reference cylinders intertwines the deck actions by the sign.
* `TauCeti.Floer.seamedPeriodHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph`: for
  transgressions on `H₂(Y_{φ⁻¹})` that read through `TauCeti.MappingTorus.symmHomeomorph` as `Iω`,
  `Ic`, reversing a loop of seamed paths negates its period class.
* `TauCeti.Floer.seamedPeriodGroup_symmHomeomorph`: for transgressions on `H₂(Y_{φ⁻¹})` that read
  through `TauCeti.MappingTorus.symmHomeomorph` as `Iω`, `Ic`, the period group does not change
  under reversal.
* `TauCeti.Floer.referenceCylinderCoverProj_referenceCylinderCoverSymm`,
  `TauCeti.Floer.referenceCylinderCoverSymm_basepoint`: reversal of reference cylinders lies over
  reversal of seamed paths and keeps the reference point.
* `TauCeti.Floer.referenceCylinderCoverSymm_vadd`: reversal of reference cylinders intertwines the
  actions of the period group by negation.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the covering space of capped loops.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
* A. Hatcher, *Algebraic Topology*, Section 1.3, on the covering space attached to a subgroup of
  the fundamental group and its deck group.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti.UniversalCover

namespace TauCeti.Floer

variable {F : Type} [TopologicalSpace F] {φ : F ≃ₜ F} (γ₀ : SeamedPath φ)
  {Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℝ}
  {Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℤ}

/-! ### The period homomorphism and the period group -/

/-- **The torus class of a loop of seamed paths in the path component `C` of `γ₀`**
`π₁(C, γ₀) → H₂(Y_φ; ℤ)`: the class of the torus that the loop sweeps out in the mapping torus,
`TauCeti.SeamedPath.torusClassHom` read through the inclusion of `C` into the space of seamed
paths. -/
def seamedTorusClassHom :
    Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀)) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (MappingTorus φ)) :=
  (SeamedPath.torusClassHom φ γ₀).comp
    (HomotopyGroup.mapHom (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(pathComponent γ₀, SeamedPath φ)) rfl).toAdditive

/-- The torus class of a loop in the path component of `γ₀` is the torus class of the same loop
of seamed paths. -/
theorem seamedTorusClassHom_apply
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedTorusClassHom γ₀ a =
      SeamedPath.torusClassHom φ γ₀ (Additive.ofMul (HomotopyGroup.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ)) rfl
          a.toMul)) :=
  (rfl)

variable (Iω Ic) in
/-- **The period homomorphism of a loop of seamed paths** `π₁(C, γ₀) → ℝ × ℤ`, on the path
component `C` of `γ₀`: a loop of `φ`-seamed paths at `γ₀` goes to the values of the two
transgressions `Iω` and `Ic` on the class of the torus it sweeps out in the mapping torus. -/
def seamedPeriodHom :
    Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀)) →+ ℝ × ℤ :=
  (Iω.prod Ic).comp (seamedTorusClassHom γ₀)

/-- The period homomorphism is the torus class followed by the pair of transgressions. -/
theorem seamedPeriodHom_eq_comp :
    seamedPeriodHom γ₀ Iω Ic = (Iω.prod Ic).comp (seamedTorusClassHom γ₀) :=
  (rfl)

/-- The first coordinate of the period class of a loop of seamed paths is the value of `Iω` on
the torus it sweeps out. -/
@[simp]
theorem fst_seamedPeriodHom
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    (seamedPeriodHom γ₀ Iω Ic a).1 =
      Iω (SeamedPath.torusClassHom φ γ₀ (Additive.ofMul (HomotopyGroup.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ)) rfl
          a.toMul))) :=
  (rfl)

/-- The second coordinate of the period class of a loop of seamed paths is the value of `Ic` on
the torus it sweeps out. -/
@[simp]
theorem snd_seamedPeriodHom
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    (seamedPeriodHom γ₀ Iω Ic a).2 =
      Ic (SeamedPath.torusClassHom φ γ₀ (Additive.ofMul (HomotopyGroup.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ)) rfl
          a.toMul))) :=
  (rfl)

/-- **The kernel of the period homomorphism**: a loop of seamed paths has trivial period class
exactly when both transgressions vanish on the torus it sweeps out. -/
theorem seamedPeriodHom_eq_zero_iff
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedPeriodHom γ₀ Iω Ic a = 0 ↔
      Iω (SeamedPath.torusClassHom φ γ₀ (Additive.ofMul (HomotopyGroup.map
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ)) rfl
            a.toMul))) = 0 ∧
        Ic (SeamedPath.torusClassHom φ γ₀ (Additive.ofMul (HomotopyGroup.map
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ)) rfl
            a.toMul))) = 0 := by
  rw [Prod.ext_iff, fst_seamedPeriodHom, snd_seamedPeriodHom, Prod.fst_zero, Prod.snd_zero]

variable (Iω Ic) in
/-- **The period group** `Γ ⊆ ℝ × ℤ` of the path component of `γ₀`: the values of the two
transgressions on the tori swept out by loops of seamed paths at `γ₀`, the image of the period
homomorphism. -/
def seamedPeriodGroup : AddSubgroup (ℝ × ℤ) :=
  (seamedPeriodHom γ₀ Iω Ic).range

/-- A pair lies in the period group exactly when it is the period class of a loop of seamed
paths at `γ₀`. -/
theorem mem_seamedPeriodGroup_iff {p : ℝ × ℤ} :
    p ∈ seamedPeriodGroup γ₀ Iω Ic ↔ ∃ a, seamedPeriodHom γ₀ Iω Ic a = p :=
  AddMonoidHom.mem_range

variable (Iω Ic) in
/-- **The period class** of a loop of seamed paths at `γ₀`, as an element of the period group:
the period homomorphism with its codomain restricted to its image. -/
def seamedPeriodClass :
    Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀)) →+
      seamedPeriodGroup γ₀ Iω Ic :=
  (seamedPeriodHom γ₀ Iω Ic).rangeRestrict

/-- The period class of a loop of seamed paths, as a pair, is its image under the period
homomorphism. -/
@[simp]
theorem coe_seamedPeriodClass
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    (seamedPeriodClass γ₀ Iω Ic a : ℝ × ℤ) = seamedPeriodHom γ₀ Iω Ic a :=
  (rfl)

/-- Every element of the period group is the period class of a loop of seamed paths at `γ₀`. -/
theorem seamedPeriodClass_surjective : Function.Surjective (seamedPeriodClass γ₀ Iω Ic) :=
  AddMonoidHom.rangeRestrict_surjective _

/-! ### The reference-cylinder cover -/

variable (Iω Ic) in
/-- **The subgroup of the reference-cylinder cover**: the classes in the fundamental group of the
path component of `γ₀` of the loops of seamed paths on whose swept-out torus both transgressions
vanish, the kernel of the period homomorphism. -/
def referenceCylinderCoverSubgroup :
    Subgroup (FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :=
  additiveKerSubgroup (pathComponentSelf γ₀) (seamedPeriodClass γ₀ Iω Ic)

/-- A class of the fundamental group of the path component of `γ₀` lies in the subgroup of the
reference-cylinder cover exactly when its period class vanishes. -/
@[simp]
theorem mem_referenceCylinderCoverSubgroup_iff
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    g ∈ referenceCylinderCoverSubgroup γ₀ Iω Ic ↔
      seamedPeriodHom γ₀ Iω Ic
        (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)) = 0 := by
  rw [referenceCylinderCoverSubgroup, mem_additiveKerSubgroup_iff, ← ZeroMemClass.coe_eq_zero,
    coe_seamedPeriodClass]

/-- The subgroup of the reference-cylinder cover is normal, being the kernel of a
homomorphism. -/
instance referenceCylinderCoverSubgroup_normal : (referenceCylinderCoverSubgroup γ₀ Iω Ic).Normal :=
  additiveKerSubgroup_normal _ _

/-- **Every loop has zero period exactly when the period group vanishes**: the subgroup of the
reference-cylinder cover is the whole fundamental group of the path component of `γ₀` exactly
when the period group is zero. -/
theorem referenceCylinderCoverSubgroup_eq_top_iff :
    referenceCylinderCoverSubgroup γ₀ Iω Ic = ⊤ ↔ seamedPeriodGroup γ₀ Iω Ic = ⊥ := by
  rw [Subgroup.eq_top_iff', AddSubgroup.eq_bot_iff_forall]
  refine ⟨fun h p ⟨a, ha⟩ ↦ ?_, fun h g ↦ (mem_referenceCylinderCoverSubgroup_iff _ g).2
    (h _ ⟨_, rfl⟩)⟩
  rw [← ha]
  simpa using (mem_referenceCylinderCoverSubgroup_iff γ₀
    (HomotopyGroup.pi1MulEquivFundamentalGroup a.toMul)).1 (h _)

variable (Iω Ic) in
/-- **The reference-cylinder cover** of the path component `C` of a seamed path `γ₀`: the
connected covering space of `C` attached to the subgroup
`referenceCylinderCoverSubgroup γ₀ Iω Ic` of `π₁(C, γ₀)`. A point over `γ` is a homotopy class
of paths in `C` from `γ₀` to `γ`, a reference cylinder, modulo the loops of seamed paths on whose
swept-out torus both transgressions vanish. -/
abbrev ReferenceCylinderCover : Type :=
  SubgroupQuotient (pathComponentSelf γ₀) (referenceCylinderCoverSubgroup γ₀ Iω Ic)

variable (Iω Ic) in
/-- The projection of the reference-cylinder cover to the path component of `γ₀`. -/
abbrev referenceCylinderCoverProj : ReferenceCylinderCover γ₀ Iω Ic → pathComponent γ₀ :=
  subgroupQuotientProj (pathComponentSelf γ₀) (referenceCylinderCoverSubgroup γ₀ Iω Ic)

/-- **The reference-cylinder cover is the path component** when the period group vanishes: its
projection is bijective. -/
theorem referenceCylinderCoverProj_bijective_of_seamedPeriodGroup_eq_bot
    (h : seamedPeriodGroup γ₀ Iω Ic = ⊥) :
    Function.Bijective (referenceCylinderCoverProj γ₀ Iω Ic) :=
  subgroupQuotientProj_bijective_of_eq_top _ ((referenceCylinderCoverSubgroup_eq_top_iff _).2 h)

variable (Iω Ic) in
/-- **The image of a point of a fibre of the universal cover**: a point of the universal cover of
the path component of `γ₀` over `γ` goes to its class, a point of the fibre over `γ` of the
reference-cylinder cover. -/
def ReferenceCylinderCover.fiberMk {γ : pathComponent γ₀}
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {γ}) :
    referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ} :=
  ⟨Quotient.mk'' (e : UniversalCover (pathComponentSelf γ₀)),
    Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr ((subgroupQuotientProj_mk _ _ _).trans
      (Set.mem_singleton_iff.mp (Set.mem_preimage.mp e.property))))⟩

/-- The image of a point of a fibre of the universal cover is its class in the reference-cylinder
cover. -/
@[simp]
theorem ReferenceCylinderCover.coe_fiberMk {γ : pathComponent γ₀}
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {γ}) :
    (ReferenceCylinderCover.fiberMk γ₀ Iω Ic e : ReferenceCylinderCover γ₀ Iω Ic) =
      Quotient.mk'' (e : UniversalCover (pathComponentSelf γ₀)) :=
  (rfl)

section Covering

variable [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- **The reference-cylinder cover is a covering space** of the path component of `γ₀`, when that
component is locally path-connected and semilocally simply connected, for instance when the space
of seamed paths is. -/
theorem isCoveringMap_referenceCylinderCoverProj :
    IsCoveringMap (referenceCylinderCoverProj γ₀ Iω Ic) :=
  isCoveringMap_subgroupQuotientProj _ _

/-- **The reference-cylinder cover is the path component**, as a space, when the period group
vanishes: the projection of the cover is a homeomorphism. It is
`TauCeti.UniversalCover.subgroupQuotientHomeomorphOfEqTop` for the subgroup of the cover, which is
then the whole fundamental group. -/
def referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot
    (h : seamedPeriodGroup γ₀ Iω Ic = ⊥) : ReferenceCylinderCover γ₀ Iω Ic ≃ₜ pathComponent γ₀ :=
  subgroupQuotientHomeomorphOfEqTop _ ((referenceCylinderCoverSubgroup_eq_top_iff _).2 h)

/-- The homeomorphism is the projection of the reference-cylinder cover. -/
@[simp]
theorem coe_referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot
    (h : seamedPeriodGroup γ₀ Iω Ic = ⊥) :
    ⇑(referenceCylinderCoverHomeomorphOfSeamedPeriodGroupEqBot γ₀ h) =
      referenceCylinderCoverProj γ₀ Iω Ic :=
  coe_subgroupQuotientHomeomorphOfEqTop _ _

/-- **A loop of seamed paths lifts to a loop of the reference-cylinder cover**, at its base point,
exactly when both transgressions vanish on the torus it sweeps out: the subgroup of `π₁(C, γ₀)`
recovered by the reference-cylinder cover is `TauCeti.Floer.referenceCylinderCoverSubgroup`. -/
theorem mem_range_mapOfEq_referenceCylinderCoverProj_iff
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    g ∈ (FundamentalGroup.mapOfEq
        ⟨referenceCylinderCoverProj γ₀ Iω Ic, continuous_subgroupQuotientProj _ _⟩
        (subgroupQuotientProj_basepoint _ _)).range ↔
      Iω (SeamedPath.torusClassHom φ γ₀ (Additive.ofMul (HomotopyGroup.map
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ)) rfl
            (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)))) = 0 ∧
        Ic (SeamedPath.torusClassHom φ γ₀ (Additive.ofMul (HomotopyGroup.map
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ)) rfl
            (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)))) = 0 := by
  rw [range_mapOfEq_subgroupQuotientProj, mem_referenceCylinderCoverSubgroup_iff,
    seamedPeriodHom_eq_zero_iff, toMul_ofMul]

/-- The reference-cylinder cover is a regular covering of the path component of `γ₀`. -/
theorem isRegular_referenceCylinderCoverProj :
    Deck.IsRegular (referenceCylinderCoverProj γ₀ Iω Ic) :=
  (isRegular_subgroupQuotientProj_iff_normal _ _).mpr inferInstance

variable (Iω Ic) in
/-- **The deck group of the reference-cylinder cover is the period group** `Γ`: the period
homomorphism maps `π₁(C, γ₀)` onto `Γ` with kernel `referenceCylinderCoverSubgroup γ₀ Iω Ic`, and
the deck group of the cover attached to the kernel of a surjective homomorphism is its
target. -/
def referenceCylinderCoverDeckEquiv :
    Multiplicative (seamedPeriodGroup γ₀ Iω Ic) ≃* deck (referenceCylinderCoverProj γ₀ Iω Ic) :=
  deckAdditiveKerEquiv _ (seamedPeriodClass γ₀ Iω Ic) (seamedPeriodClass_surjective γ₀)

/-- The deck transformation of the period class of a loop `a` of seamed paths acts on the
reference-cylinder cover through the action of `a` on the universal cover of the path component
of `γ₀`. -/
@[simp]
theorem referenceCylinderCoverDeckEquiv_seamedPeriodClass_apply_mk
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : UniversalCover (pathComponentSelf γ₀)) :
    (referenceCylinderCoverDeckEquiv γ₀ Iω Ic (Multiplicative.ofAdd
        (seamedPeriodClass γ₀ Iω Ic (Additive.ofMul a)))).val
        (Quotient.mk'' e) =
      Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup a • e) :=
  deckAdditiveKerEquiv_apply_mk _ _ (seamedPeriodClass_surjective γ₀) a e

/-- The inverse of the deck transformation of the period class of a loop `a` of seamed paths acts
on the reference-cylinder cover through the action of `a⁻¹` on the universal cover of the path
component of `γ₀`. -/
@[simp]
theorem referenceCylinderCoverDeckEquiv_seamedPeriodClass_symm_apply_mk
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : UniversalCover (pathComponentSelf γ₀)) :
    (referenceCylinderCoverDeckEquiv γ₀ Iω Ic (Multiplicative.ofAdd
        (seamedPeriodClass γ₀ Iω Ic (Additive.ofMul a)))).val.symm
        (Quotient.mk'' e) =
      Quotient.mk'' ((HomotopyGroup.pi1MulEquivFundamentalGroup a)⁻¹ • e) := by
  rw [Homeomorph.symm_apply_eq, referenceCylinderCoverDeckEquiv_seamedPeriodClass_apply_mk,
    smul_inv_smul]

/-- The period group acts on the reference-cylinder cover through its deck group. -/
noncomputable instance instAddActionReferenceCylinderCover :
    AddAction (seamedPeriodGroup γ₀ Iω Ic) (ReferenceCylinderCover γ₀ Iω Ic) :=
  Deck.addActionOfMulEquiv (referenceCylinderCoverDeckEquiv γ₀ Iω Ic)

namespace ReferenceCylinderCover

/-- The period group acts on the reference-cylinder cover by the deck transformations of
`referenceCylinderCoverDeckEquiv`. -/
theorem vadd_def (g : seamedPeriodGroup γ₀ Iω Ic) (e : ReferenceCylinderCover γ₀ Iω Ic) :
    g +ᵥ e = (referenceCylinderCoverDeckEquiv γ₀ Iω Ic (Multiplicative.ofAdd g)).val e :=
  Deck.addActionOfMulEquiv_vadd (referenceCylinderCoverDeckEquiv γ₀ Iω Ic) g e

end ReferenceCylinderCover

open ReferenceCylinderCover

/-- The action of the period group preserves the projection of the reference-cylinder cover. -/
@[simp]
theorem referenceCylinderCoverProj_vadd (g : seamedPeriodGroup γ₀ Iω Ic)
    (e : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverProj γ₀ Iω Ic (g +ᵥ e) = referenceCylinderCoverProj γ₀ Iω Ic e :=
  Deck.proj_addActionOfMulEquiv_vadd (referenceCylinderCoverDeckEquiv γ₀ Iω Ic) g e

/-- **Transporting a reference cylinder around a loop of seamed paths adds the period class of
the torus it sweeps out**: the period class of `a ∈ π₁(C, γ₀)` acts on the reference-cylinder cover
as `a` acts on the universal cover of `C`. -/
@[simp]
theorem seamedPeriodClass_vadd_mk
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : UniversalCover (pathComponentSelf γ₀)) :
    seamedPeriodClass γ₀ Iω Ic (Additive.ofMul a) +ᵥ
        (Quotient.mk'' e : ReferenceCylinderCover γ₀ Iω Ic) =
      Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup a • e) :=
  deckAdditiveKerEquiv_vadd_mk _ _ (seamedPeriodClass_surjective γ₀) a e

/-- **Each fibre of the reference-cylinder cover is a torsor under the period group** `Γ`: the
deck group `Γ` of the regular cover acts simply transitively on every fibre. -/
noncomputable instance instAddTorsorReferenceCylinderCoverFiber (γ : pathComponent γ₀) :
    AddTorsor (seamedPeriodGroup γ₀ Iω Ic) (referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) :=
  Deck.fiberAddTorsorOfMulEquiv (isCoveringMap_referenceCylinderCoverProj γ₀)
    (isRegular_referenceCylinderCoverProj γ₀) (referenceCylinderCoverDeckEquiv γ₀ Iω Ic) γ

/-- The action of the period group on a fibre of the reference-cylinder cover is its action on
the cover. -/
@[simp]
theorem ReferenceCylinderCover.coe_vadd_fiber {γ : pathComponent γ₀}
    (g : seamedPeriodGroup γ₀ Iω Ic) (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) :
    ((g +ᵥ e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) : ReferenceCylinderCover γ₀ Iω Ic) =
      g +ᵥ (e : ReferenceCylinderCover γ₀ Iω Ic) :=
  Deck.coe_fiberAddTorsorOfMulEquiv_vadd _ _ (referenceCylinderCoverDeckEquiv γ₀ Iω Ic) g e

/-- The difference of two points of a fibre of the reference-cylinder cover carries the second to
the first on the cover. -/
@[simp]
theorem ReferenceCylinderCover.vsub_vadd_coe {γ : pathComponent γ₀}
    (e₁ e₂ : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) :
    (e₁ -ᵥ e₂) +ᵥ (e₂ : ReferenceCylinderCover γ₀ Iω Ic) = e₁ := by
  rw [← coe_vadd_fiber, vsub_vadd]

/-- **The difference of two points of a fibre of the reference-cylinder cover is the period class
of the loop relating them**: transporting `e` around a loop `a` of seamed paths gives the point
whose difference from `e` is the period class of `a`. -/
@[simp]
theorem ReferenceCylinderCover.vsub_mk {γ : pathComponent γ₀}
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : UniversalCover (pathComponentSelf γ₀))
    (h₁ : (Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup a • e) :
      ReferenceCylinderCover γ₀ Iω Ic) ∈ referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ})
    (h₂ : (Quotient.mk'' e : ReferenceCylinderCover γ₀ Iω Ic) ∈
      referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) :
    (⟨_, h₁⟩ : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) -ᵥ ⟨_, h₂⟩ =
      seamedPeriodClass γ₀ Iω Ic (Additive.ofMul a) :=
  deckAdditiveKerEquiv_vsub_mk _ _ (seamedPeriodClass_surjective γ₀) a e h₁ h₂

/-- The difference of two points of a fibre of the reference-cylinder cover is the period class of a
loop `a` as soon as the point of the universal cover over the first is the translate by `a` of the
point over the second. -/
theorem ReferenceCylinderCover.vsub_mk_of_eq_smul {γ : pathComponent γ₀}
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    {e e' : UniversalCover (pathComponentSelf γ₀)}
    (he : e' = HomotopyGroup.pi1MulEquivFundamentalGroup a • e)
    (h₁ : (Quotient.mk'' e' : ReferenceCylinderCover γ₀ Iω Ic) ∈
      referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ})
    (h₂ : (Quotient.mk'' e : ReferenceCylinderCover γ₀ Iω Ic) ∈
      referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) :
    (⟨_, h₁⟩ : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {γ}) -ᵥ ⟨_, h₂⟩ =
      seamedPeriodClass γ₀ Iω Ic (Additive.ofMul a) :=
  deckAdditiveKerEquiv_vsub_mk_of_eq_smul _ _ (seamedPeriodClass_surjective γ₀) a he h₁ h₂

/-- The images of two points of a fibre of the universal cover differ by the period class of a loop
`a` as soon as the first is the translate by `a` of the second. -/
theorem ReferenceCylinderCover.fiberMk_vsub_fiberMk_of_eq_smul {γ : pathComponent γ₀}
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    {e e' : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {γ}}
    (he : (e' : UniversalCover (pathComponentSelf γ₀)) =
      HomotopyGroup.pi1MulEquivFundamentalGroup a • (e : UniversalCover (pathComponentSelf γ₀))) :
    fiberMk γ₀ Iω Ic e' -ᵥ fiberMk γ₀ Iω Ic e = seamedPeriodClass γ₀ Iω Ic (Additive.ofMul a) :=
  vsub_mk_of_eq_smul γ₀ a he _ _

end Covering

/-! ### Transport along a homeomorphism of seamed paths -/

section Congr

variable {F' : Type} [TopologicalSpace F'] {ψ : F' ≃ₜ F'} (e : SeamedPath φ ≃ₜ SeamedPath ψ)

/-- **Transport on the path component of `γ₀`**: a homeomorphism `e` from the `φ`-seamed paths to
the `ψ`-seamed paths maps the path component of `γ₀` homeomorphically onto the path component of
`e γ₀`. Reversal of seamed paths (`TauCeti.SeamedPath.symmHomeomorph`) is an instance. -/
def seamedPathComponentCongr : pathComponent γ₀ ≃ₜ pathComponent (e γ₀) :=
  e.pathComponent rfl

/-- Transport on the path component of `γ₀` applies `e` to each seamed path. -/
@[simp]
theorem coe_seamedPathComponentCongr_apply (γ : pathComponent γ₀) :
    (seamedPathComponentCongr γ₀ e γ : SeamedPath ψ) = e γ :=
  Homeomorph.coe_pathComponent_apply _ _ γ

/-- Transport on the path component of `γ₀` sends `γ₀` to `e γ₀`. -/
@[simp]
theorem seamedPathComponentCongr_self :
    seamedPathComponentCongr γ₀ e (pathComponentSelf γ₀) = pathComponentSelf (e γ₀) :=
  Homeomorph.pathComponent_apply_self _ _

/-- The inverse of transport on the path component of `γ₀` applies `e.symm` to each `ψ`-seamed
path. -/
@[simp]
theorem coe_seamedPathComponentCongr_symm_apply (γ : pathComponent (e γ₀)) :
    ((seamedPathComponentCongr γ₀ e).symm γ : SeamedPath φ) = e.symm γ :=
  Homeomorph.coe_pathComponent_symm_apply _ _ γ

/-- The inverse of transport on the path component of `γ₀` sends `e γ₀` back to `γ₀`. -/
@[simp]
theorem seamedPathComponentCongr_symm_self :
    (seamedPathComponentCongr γ₀ e).symm (pathComponentSelf (e γ₀)) = pathComponentSelf γ₀ :=
  Homeomorph.pathComponent_symm_apply_self _ _

/-- Transport on the path component of `γ₀`, read as a continuous map, sends `γ₀` to `e γ₀`: the
basepoint equation of the maps that it induces on homotopy groups. -/
theorem seamedPathComponentCongr_toContinuousMap_self :
    (seamedPathComponentCongr γ₀ e).toContinuousMap (pathComponentSelf γ₀) =
      pathComponentSelf (e γ₀) :=
  seamedPathComponentCongr_self γ₀ e

/-- **Transport is bijective on fundamental groups of path components**: loops of `ψ`-seamed
paths at `e γ₀` correspond, up to homotopy, to loops of `φ`-seamed paths at `γ₀`. -/
theorem map_seamedPathComponentCongr_bijective :
    Function.Bijective (HomotopyGroup.map (N := Fin 1)
      (seamedPathComponentCongr γ₀ e).toContinuousMap
      (seamedPathComponentCongr_toContinuousMap_self γ₀ e)) :=
  (HomotopyGroup.homeomorphEquivOfEq _ (seamedPathComponentCongr_self γ₀ e)).bijective

/-- **The torus class of a transported loop of seamed paths**, in the path component of `γ₀`: the
torus class of the transport of a loop at `γ₀` is the torus class
(`TauCeti.SeamedPath.torusClassHom`) of the image under `e` of the loop of seamed paths. -/
theorem seamedTorusClassHom_ofMul_map_seamedPathComponentCongr
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedTorusClassHom (e γ₀) (Additive.ofMul (HomotopyGroup.map
        (seamedPathComponentCongr γ₀ e).toContinuousMap
        (seamedPathComponentCongr_toContinuousMap_self γ₀ e) a.toMul)) =
      SeamedPath.torusClassHom ψ (e γ₀) (Additive.ofMul (HomotopyGroup.map e.toContinuousMap rfl
        (HomotopyGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(pathComponent γ₀, SeamedPath φ)) rfl a.toMul))) := by
  rw [seamedTorusClassHom_apply, toMul_ofMul]
  exact congrArg (fun b ↦ SeamedPath.torusClassHom ψ (e γ₀) (Additive.ofMul b))
    (HomotopyGroup.map_subtypeVal_map_pathComponent e rfl _ a.toMul)

variable {Iω' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℝ}
  {Ic' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℤ} {ε : ℤˣ}
  (hper : ∀ a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀)),
    seamedPeriodHom (e γ₀) Iω' Ic' (Additive.ofMul (HomotopyGroup.map
      (seamedPathComponentCongr γ₀ e).toContinuousMap
      (seamedPathComponentCongr_toContinuousMap_self γ₀ e) a.toMul)) =
      ε • seamedPeriodHom γ₀ Iω Ic a)

include hper in
/-- **Transport with a sign law preserves the period group.** If transport along `e` multiplies
the period class of every loop at `γ₀` by a sign `ε`, from the transgressions `Iω`, `Ic` of `φ`
to the transgressions `Iω'`, `Ic'` of `ψ`, then the period group of the path component of `e γ₀`
with `Iω'` and `Ic'` is the period group of the path component of `γ₀` with `Iω` and `Ic`, so the
reference-cylinder covers of `γ₀` and of `e γ₀` have the same deck group `Γ`. -/
theorem seamedPeriodGroup_homeomorph :
    seamedPeriodGroup (e γ₀) Iω' Ic' = seamedPeriodGroup γ₀ Iω Ic := by
  ext p
  simp only [mem_seamedPeriodGroup_iff]
  constructor
  · rintro ⟨b, rfl⟩
    induction b using Additive.rec with | ofMul b =>
    obtain ⟨a, rfl⟩ := (map_seamedPathComponentCongr_bijective γ₀ e).2 b
    refine ⟨(ε : ℤ) • Additive.ofMul a, ?_⟩
    rw [map_zsmul, ← Units.smul_def]
    exact (hper (Additive.ofMul a)).symm
  · rintro ⟨a, rfl⟩
    refine ⟨((ε⁻¹ : ℤˣ) : ℤ) • Additive.ofMul (HomotopyGroup.map
      (seamedPathComponentCongr γ₀ e).toContinuousMap
      (seamedPathComponentCongr_toContinuousMap_self γ₀ e) a.toMul), ?_⟩
    rw [map_zsmul, ← Units.smul_def, hper, inv_smul_smul]

include hper in
/-- **Transport with a sign law matches the subgroups of the reference-cylinder covers.** If
transport along `e` multiplies the period class of every loop at `γ₀` by a sign `ε`, a loop of
`φ`-seamed paths at `γ₀` lies in the subgroup of the reference-cylinder cover of `γ₀` exactly when
its transport lies in the subgroup of the reference-cylinder cover of `e γ₀`. -/
theorem mapOfEq_seamedPathComponentCongr_mem_referenceCylinderCoverSubgroup_iff
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    FundamentalGroup.mapOfEq (seamedPathComponentCongr γ₀ e).toContinuousMap
        (seamedPathComponentCongr_toContinuousMap_self γ₀ e) g ∈
      referenceCylinderCoverSubgroup (e γ₀) Iω' Ic' ↔
      g ∈ referenceCylinderCoverSubgroup γ₀ Iω Ic := by
  obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective g
  have h := hper (Additive.ofMul a)
  rw [toMul_ofMul] at h
  rw [← HomotopyGroup.pi1MulEquivFundamentalGroup_map, mem_referenceCylinderCoverSubgroup_iff,
    mem_referenceCylinderCoverSubgroup_iff, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    h, smul_eq_zero_iff_eq]

/-- **Transport of reference cylinders.** If transport along `e` multiplies the period class of
every loop at `γ₀` by a sign `ε`, from the transgressions `Iω`, `Ic` of `φ` to the transgressions
`Iω'`, `Ic'` of `ψ`, it is a homeomorphism from the reference-cylinder cover of the path component
of `γ₀` to that of `e γ₀`: the class of a path of `φ`-seamed paths from `γ₀` to `γ` goes to the
class of its image under `e`. It is induced by transport on the path components
(`TauCeti.Floer.seamedPathComponentCongr`), which carries the subgroup of the first cover onto
that of the second. -/
def referenceCylinderCoverCongr :
    ReferenceCylinderCover γ₀ Iω Ic ≃ₜ ReferenceCylinderCover (e γ₀) Iω' Ic' :=
  SubgroupQuotient.congr (seamedPathComponentCongr γ₀ e) (seamedPathComponentCongr_self γ₀ e)
    (mapOfEq_seamedPathComponentCongr_mem_referenceCylinderCoverSubgroup_iff γ₀ e hper)

/-- Transport of reference cylinders sends the class of a point of the universal cover of the path
component of `γ₀` to the class of its image under transport. -/
@[simp]
theorem referenceCylinderCoverCongr_mk (u : UniversalCover (pathComponentSelf γ₀)) :
    referenceCylinderCoverCongr γ₀ e hper (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map (seamedPathComponentCongr γ₀ e).toContinuousMap
        (seamedPathComponentCongr_self γ₀ e) u) :=
  SubgroupQuotient.congr_mk _ _ _ u

/-- The inverse of transport of reference cylinders is induced by the inverse transport of seamed
paths: it sends the class of a point of the universal cover of the path component of `e γ₀` to the
class of its image under `(seamedPathComponentCongr γ₀ e).symm`. -/
@[simp]
theorem referenceCylinderCoverCongr_symm_mk (u : UniversalCover (pathComponentSelf (e γ₀))) :
    (referenceCylinderCoverCongr γ₀ e hper).symm (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map (seamedPathComponentCongr γ₀ e).symm.toContinuousMap
        ((seamedPathComponentCongr γ₀ e).symm_apply_eq.mpr
          (seamedPathComponentCongr_self γ₀ e).symm) u) :=
  SubgroupQuotient.congr_symm_mk _ _ _ u

/-- **Transport of reference cylinders lies over transport of seamed paths.** -/
@[simp]
theorem referenceCylinderCoverProj_referenceCylinderCoverCongr
    (x : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverProj (e γ₀) Iω' Ic' (referenceCylinderCoverCongr γ₀ e hper x) =
      seamedPathComponentCongr γ₀ e (referenceCylinderCoverProj γ₀ Iω Ic x) :=
  subgroupQuotientProj_congr _ _ _ x

/-- Transport of reference cylinders sends the constant cylinder at `γ₀` to the constant cylinder
at `e γ₀`. -/
theorem referenceCylinderCoverCongr_basepoint :
    referenceCylinderCoverCongr γ₀ e hper (SubgroupQuotient.basepoint _ _) =
      SubgroupQuotient.basepoint _ _ :=
  SubgroupQuotient.congr_basepoint _ _ _

/-- **Transport of reference cylinders intertwines the deck actions by the sign.** If transport
along `e` multiplies period classes by `ε`, transporting a reference cylinder moved by `g` in the
period group `Γ` gives the transported cylinder moved by `ε • g`: for `g'` in the period group of
`e γ₀` with the same value as `ε • g`, `T (g +ᵥ x) = g' +ᵥ T x`. -/
theorem referenceCylinderCoverCongr_vadd [LocallyPathConnectedSpace (pathComponent γ₀)]
    [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
    [LocallyPathConnectedSpace (pathComponent (e γ₀))]
    [SemilocallySimplyConnectedSpace (pathComponent (e γ₀))]
    (g : seamedPeriodGroup γ₀ Iω Ic) (g' : seamedPeriodGroup (e γ₀) Iω' Ic')
    (hg : (g' : ℝ × ℤ) = ε • (g : ℝ × ℤ)) (x : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverCongr γ₀ e hper (g +ᵥ x) =
      g' +ᵥ referenceCylinderCoverCongr γ₀ e hper x := by
  obtain ⟨a, rfl⟩ := seamedPeriodClass_surjective γ₀ g
  induction a using Additive.rec with | ofMul a =>
  induction x using Quotient.ind with | _ u =>
  -- `g'` is the period class of the transport of a loop of period class `g`.
  obtain rfl : g' = seamedPeriodClass (e γ₀) Iω' Ic'
      (Additive.ofMul (HomotopyGroup.map (seamedPathComponentCongr γ₀ e).toContinuousMap
        (seamedPathComponentCongr_toContinuousMap_self γ₀ e) a)) := by
    refine Subtype.ext ?_
    rw [hg, coe_seamedPeriodClass, coe_seamedPeriodClass, ← hper (Additive.ofMul a), toMul_ofMul]
  rw [← Quotient.mk''_eq_mk, seamedPeriodClass_vadd_mk, referenceCylinderCoverCongr_mk,
    referenceCylinderCoverCongr_mk, seamedPeriodClass_vadd_mk]
  -- The basepoint proofs differ from the lemmas' only up to proof irrelevance.
  erw [UniversalCover.map_smul, HomotopyGroup.pi1MulEquivFundamentalGroup_map]

end Congr

/-! ### Reversal of seamed paths -/

section Symm

/-- **The torus class of a reversed loop of seamed paths**, in the path component of `γ₀`: the
torus class of the reversal of a loop of `φ`-seamed paths at `γ₀` is the negative of the image of
its torus class under `Y_φ ≃ₜ Y_{φ⁻¹}` (`TauCeti.MappingTorus.symmHomeomorph`). -/
theorem seamedTorusClassHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedTorusClassHom (SeamedPath.symmHomeomorph φ γ₀) (Additive.ofMul (HomotopyGroup.map
        (seamedPathComponentCongr γ₀ (SeamedPath.symmHomeomorph φ)).toContinuousMap
        (seamedPathComponentCongr_toContinuousMap_self γ₀ _) a.toMul)) =
      -ContinuousMap.singularHomologyMap ℤ 2
        (MappingTorus.symmHomeomorph φ).toContinuousMap
        (seamedTorusClassHom γ₀ a) := by
  rw [seamedTorusClassHom_ofMul_map_seamedPathComponentCongr, seamedTorusClassHom_apply]
  exact SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph φ γ₀ _

variable {Iω' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.symm)) →+ ℝ}
  {Ic' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.symm)) →+ ℤ}

/-- **Period-sign transport.** Let `Iω'` and `Ic'` be transgressions on `H₂(Y_{φ⁻¹}; ℤ)` that read,
through `Y_φ ≃ₜ Y_{φ⁻¹}` (`TauCeti.MappingTorus.symmHomeomorph`), as the transgressions `Iω` and
`Ic` on `H₂(Y_φ; ℤ)`. Then the period class of the reversal of a loop of `φ`-seamed paths at `γ₀`
is the negative of the period class of the loop: reversing time reverses the orientation of the
swept torus. -/
theorem seamedPeriodHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph
    (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.symmHomeomorph φ).toContinuousMap A) = Iω A)
    (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.symmHomeomorph φ).toContinuousMap A) = Ic A)
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedPeriodHom (SeamedPath.symmHomeomorph φ γ₀) Iω' Ic' (Additive.ofMul (HomotopyGroup.map
        (seamedPathComponentCongr γ₀ (SeamedPath.symmHomeomorph φ)).toContinuousMap
        (seamedPathComponentCongr_toContinuousMap_self γ₀ _) a.toMul)) =
      -seamedPeriodHom γ₀ Iω Ic a := by
  rw [seamedPeriodHom_eq_comp, AddMonoidHom.comp_apply,
    seamedTorusClassHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph]
  -- `map_neg` is applied as a term: the negated class lives in singular homology, presented as
  -- the homology of the singular chains rather than as the domain of the transgressions.
  exact (map_neg (Iω'.prod Ic') _).trans (congrArg Neg.neg (Prod.ext (hω _) (hc _)))

/-- **Reversal preserves the period group.** Let `Iω'` and `Ic'` be transgressions on
`H₂(Y_{φ⁻¹}; ℤ)` that read, through `Y_φ ≃ₜ Y_{φ⁻¹}` (`TauCeti.MappingTorus.symmHomeomorph`), as
`Iω` and `Ic`. Then the period group of the path component of the reversed path `γ₀⁻` with `Iω'`
and `Ic'` is the period group of the path component of `γ₀` with `Iω` and `Ic`, so the
reference-cylinder covers of `γ₀` and of `γ₀⁻` have the same deck group `Γ`. -/
theorem seamedPeriodGroup_symmHomeomorph
    (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.symmHomeomorph φ).toContinuousMap A) = Iω A)
    (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.symmHomeomorph φ).toContinuousMap A) = Ic A) :
    seamedPeriodGroup (SeamedPath.symmHomeomorph φ γ₀) Iω' Ic' = seamedPeriodGroup γ₀ Iω Ic :=
  seamedPeriodGroup_homeomorph γ₀ _ (ε := -1) fun a ↦
    (seamedPeriodHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph γ₀ hω hc a).trans
      (neg_one_smul ℤ _).symm

variable (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.symmHomeomorph φ).toContinuousMap A) = Iω A)
  (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.symmHomeomorph φ).toContinuousMap A) = Ic A)

/-- **Reversal of reference cylinders.** Let `Iω'` and `Ic'` be transgressions on
`H₂(Y_{φ⁻¹}; ℤ)` that read, through `Y_φ ≃ₜ Y_{φ⁻¹}` (`TauCeti.MappingTorus.symmHomeomorph`), as
`Iω` and `Ic`. Reversing time is a homeomorphism from the reference-cylinder cover of the path
component of `γ₀` to that of the reversed path `γ₀⁻`: the class of a path of `φ`-seamed paths from
`γ₀` to `γ` goes to the class of the reversed path of `φ⁻¹`-seamed paths from `γ₀⁻` to `γ⁻`. It is
transport of reference cylinders (`TauCeti.Floer.referenceCylinderCoverCongr`) along reversal,
which negates period classes. -/
def referenceCylinderCoverSymm :
    ReferenceCylinderCover γ₀ Iω Ic ≃ₜ
      ReferenceCylinderCover (SeamedPath.symmHomeomorph φ γ₀) Iω' Ic' :=
  referenceCylinderCoverCongr γ₀ _ (ε := -1) fun a ↦
    (seamedPeriodHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph γ₀ hω hc a).trans
      (neg_one_smul ℤ _).symm

/-- Reversal of reference cylinders sends the class of a point of the universal cover of the path
component of `γ₀` to the class of its image under reversal. -/
@[simp]
theorem referenceCylinderCoverSymm_mk (u : UniversalCover (pathComponentSelf γ₀)) :
    referenceCylinderCoverSymm γ₀ hω hc (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map
        (seamedPathComponentCongr γ₀ (SeamedPath.symmHomeomorph φ)).toContinuousMap
        (seamedPathComponentCongr_self γ₀ _) u) :=
  referenceCylinderCoverCongr_mk γ₀ _ _ u

/-- The inverse of reversal of reference cylinders is induced by the inverse reversal of seamed
paths: it sends the class of a point of the universal cover of the path component of `γ₀⁻` to the
class of its image under the inverse of reversal on path components. -/
@[simp]
theorem referenceCylinderCoverSymm_symm_mk
    (u : UniversalCover (pathComponentSelf (SeamedPath.symmHomeomorph φ γ₀))) :
    (referenceCylinderCoverSymm γ₀ hω hc).symm (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map
        (seamedPathComponentCongr γ₀ (SeamedPath.symmHomeomorph φ)).symm.toContinuousMap
        ((seamedPathComponentCongr γ₀ _).symm_apply_eq.mpr
          (seamedPathComponentCongr_self γ₀ _).symm) u) :=
  referenceCylinderCoverCongr_symm_mk γ₀ _ _ u

/-- **Reversal of reference cylinders lies over reversal of seamed paths.** -/
@[simp]
theorem referenceCylinderCoverProj_referenceCylinderCoverSymm
    (x : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverProj (SeamedPath.symmHomeomorph φ γ₀) Iω' Ic'
        (referenceCylinderCoverSymm γ₀ hω hc x) =
      seamedPathComponentCongr γ₀ (SeamedPath.symmHomeomorph φ)
        (referenceCylinderCoverProj γ₀ Iω Ic x) :=
  referenceCylinderCoverProj_referenceCylinderCoverCongr γ₀ _ _ x

/-- Reversal of reference cylinders sends the constant cylinder at `γ₀` to the constant cylinder
at the reversed path. -/
theorem referenceCylinderCoverSymm_basepoint :
    referenceCylinderCoverSymm γ₀ hω hc (SubgroupQuotient.basepoint _ _) =
      SubgroupQuotient.basepoint _ _ :=
  referenceCylinderCoverCongr_basepoint γ₀ _ _

/-- **Reversal of reference cylinders intertwines the deck actions by negation.** The period
groups of `γ₀` and of the reversed path are the same subgroup `Γ` of `ℝ × ℤ`
(`TauCeti.Floer.seamedPeriodGroup_symmHomeomorph`), and reversing a reference cylinder transported
by `g ∈ Γ` gives the reversed cylinder transported by `-g`: for `g'` in the period group of the
reversed path with the same value as `-g`, `R (g +ᵥ x) = g' +ᵥ R x`. -/
theorem referenceCylinderCoverSymm_vadd [LocallyPathConnectedSpace (pathComponent γ₀)]
    [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
    [LocallyPathConnectedSpace (pathComponent (SeamedPath.symmHomeomorph φ γ₀))]
    [SemilocallySimplyConnectedSpace (pathComponent (SeamedPath.symmHomeomorph φ γ₀))]
    (g : seamedPeriodGroup γ₀ Iω Ic)
    (g' : seamedPeriodGroup (SeamedPath.symmHomeomorph φ γ₀) Iω' Ic')
    (hg : (g' : ℝ × ℤ) = -g) (x : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverSymm γ₀ hω hc (g +ᵥ x) = g' +ᵥ referenceCylinderCoverSymm γ₀ hω hc x :=
  referenceCylinderCoverCongr_vadd γ₀ _ _ g g' (hg.trans (neg_one_smul ℤ _).symm) x

end Symm

end TauCeti.Floer

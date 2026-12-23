/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Topology.FiberBundle.Principal.Basic
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Smooth principal bundles

Let `P` be a principal `G`-bundle (`TauCeti.PrincipalBundle G P`) over a manifold `B` modelled on
`IB`, whose structure group `G` is a manifold modelled on `IG`. Its total space is charted through
the fibre by the type copy `TauCeti.ManifoldTotalSpace G P`, which is a `C^n` manifold modelled on
`IB.prod IG` as soon as `P` is a `C^n` fibre bundle (`TauCeti.ContMDiffFiberBundle n G P IB IG`).

Since the coordinate changes of a principal bundle are left multiplications,
`e.coordChange e' b g = e.coordChange e' b 1 * g`, smoothness of the bundle only has to be checked
on its `G`-valued transition functions `b ↦ e.coordChange e' b 1`: when multiplication of `G` is
`C^n`, the bundle is a `C^n` fibre bundle exactly when these functions are `C^n` on the overlaps
of the base sets (`TauCeti.PrincipalBundle.contMDiffFiberBundle_iff`).

Two points of the total space over the same base point differ by the right action
(`TauCeti.PrincipalBundle.exists_op_smul_eq_of_proj_eq`).

For the charts through the fibre, the right action and the division map are smooth. The action
is `C^n` when multiplication of `G` is (`ContMDiff.totalSpaceMk_smul`), and the division map
`TauCeti.PrincipalBundle.division G p q`, the unique `g` with `p • g = q`, is `C^n` on pairs of
points over a common base point when `G` is a `C^n` Lie group (`ContMDiff.division`), and
differentiable when the families of points are (`MDifferentiableAt.division`); so two
differentiable maps into the total space over the same base points differ by a differentiable
family of elements of `G`
(`TauCeti.PrincipalBundle.exists_mdifferentiableOn_eqOn_op_smul_of_proj_eq`). As for
continuity in `TauCeti.Topology.FiberBundle.Principal.Basic`, both are stated for families of points
`⟨f x, p x⟩` of the total space over a varying base point `f x`, so that no cast between fibres is
needed; none of them uses smoothness of the coordinate changes. Directly on
`ManifoldTotalSpace G P`, the fibrewise right action `(x, g) ↦ op g • x` is jointly `C^n`
(`TauCeti.PrincipalBundle.contMDiff_op_smul`), providing a
`ContMDiffConstSMul (IB.prod IG) n Gᵐᵒᵖ (ManifoldTotalSpace G P)` instance
(`TauCeti.PrincipalBundle.instContMDiffConstSMul`) and `C^n` orbit maps `g ↦ op g • x`
(`TauCeti.PrincipalBundle.contMDiff_orbit`). Consequently the equivariant
trivialization `TauCeti.PrincipalBundle.trivializationOfSection` determined by a `C^n` local
section is `C^n` with `C^n` inverse (`TauCeti.PrincipalBundle.contMDiffOn_trivializationOfSection`
and `TauCeti.PrincipalBundle.contMDiffOn_trivializationOfSection_symm`); its fibre coordinate is the
division map `x ↦ division G (σ (π x)) x` from the section, which is `C^n`
(`TauCeti.PrincipalBundle.contMDiffOn_division_section`).

Over the base set of the trivialization of the atlas at `b₀`, the fibre coordinate
`TauCeti.ManifoldTotalSpace.fiberCoord G P b₀` in it turns the right action into right
multiplication, `g_e(x · g) = g_e(x) g` (`TauCeti.PrincipalBundle.fiberCoord_op_smul`), also on
tangent vectors (`TauCeti.PrincipalBundle.mfderiv_fiberCoord_mfderiv_op_smul`). The same holds on
tangent vectors for every map to the group with this property near a point
(`TauCeti.PrincipalBundle.mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul`), and the derivative
of the projection is invariant under the right action
(`TauCeti.PrincipalBundle.mfderiv_proj_mfderiv_op_smul`). The point over `y`
with coordinate `1` in that trivialization is the preferred local section
`TauCeti.PrincipalBundle.preferredSection G P b₀`, which is `C^n` at `b₀` for every `n`
(`TauCeti.PrincipalBundle.contMDiffAt_preferredSection`), lies over its argument with fibre
coordinate `1` (`TauCeti.PrincipalBundle.proj_preferredSection`,
`TauCeti.PrincipalBundle.fiberCoord_preferredSection`), so that every point over the base set is
its right translate by its fibre coordinate
(`TauCeti.PrincipalBundle.op_fiberCoord_smul_preferredSection`), and is `C^n` over the whole base
set of that trivialization when `P` is a `C^n` bundle
(`TauCeti.PrincipalBundle.contMDiffOn_preferredSection`), where it is a section of the projection
also on tangent vectors (`TauCeti.PrincipalBundle.mfderiv_proj_mfderiv_preferredSection`) and the
derivative of the fibre coordinate vanishes on its tangent vectors
(`TauCeti.PrincipalBundle.mfderiv_fiberCoord_mfderiv_preferredSection`);
near `b₀` every local section `s` is the preferred section acted on by the fibre coordinate of `s`
(`TauCeti.PrincipalBundle.eventuallyEq_op_smul_preferredSection`).

The vertical tangent space at a point `p` of the total space, the kernel of the derivative of the
projection, is the image of the derivative at the identity of the orbit map `g ↦ p • g`
(`TauCeti.PrincipalBundle.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul_one`), and this
derivative is injective (`TauCeti.PrincipalBundle.mfderiv_totalSpaceMk_smul_injective`). So the
vertical tangent vectors at `p` correspond bijectively to the tangent vectors of `G` at the
identity, and the vertical tangent space has the same `Module.finrank` as the model space of `G`,
which is its dimension when that model space is finite-dimensional
(`TauCeti.PrincipalBundle.finrank_ker_mfderiv_proj`). These statements need `C^n` multiplication on
`G` and a `C^n` fibre bundle for some `n ≠ 0`.

## Main results

* `TauCeti.PrincipalBundle.contMDiffFiberBundle_iff`: a principal bundle is a `C^n` fibre bundle
  if and only if its transition functions `b ↦ e.coordChange e' b 1` are `C^n`.
* `ContMDiff.totalSpaceMk_smul`, `TauCeti.PrincipalBundle.contMDiff_op_smul`,
  `TauCeti.PrincipalBundle.instContMDiffConstSMul`: joint and pointwise `C^n` smoothness of the
  right action of a principal bundle.
* `TauCeti.PrincipalBundle.instContinuousSMul`: the right action on the charted total space is
  jointly continuous when multiplication of `G` is.
* `ContMDiff.division`: the division map of a principal bundle is `C^n`.
* `TauCeti.PrincipalBundle.fiberCoord_op_smul`: over its base set, the fibre coordinate of a
  trivialization turns the right action into right multiplication, so two points `x`, `y` of one
  fibre satisfy `y = x · (fiberCoord x)⁻¹ (fiberCoord y)`
  (`TauCeti.PrincipalBundle.op_inv_fiberCoord_mul_fiberCoord_smul`).
* `TauCeti.PrincipalBundle.contMDiffOn_trivializationOfSection` and
  `TauCeti.PrincipalBundle.contMDiffOn_trivializationOfSection_symm`: a `C^n` local section
  determines a `C^n` equivariant trivialization with `C^n` inverse.
* `TauCeti.PrincipalBundle.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul`: the kernel of the
  derivative of the projection at `p • g₀` is the image of the derivative at `g₀` of the orbit map
  of `p`.
* `TauCeti.PrincipalBundle.mfderiv_totalSpaceMk_smul_injective`: the orbit maps have injective
  derivative.
* `TauCeti.PrincipalBundle.finrank_ker_mfderiv_proj`: the vertical tangent space has the same
  `Module.finrank` as the model space of `G`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.1–§10.3 (principal fibre bundles, their transition functions and the division map).
* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter I, §5, and Chapter II, §1 (the vertical subspace is the image of the Lie algebra under
  the derivative of the orbit map).
-/

public section

open Bundle Filter MulOpposite Set TauCeti TauCeti.PrincipalBundle
open scoped Manifold Topology ContDiff

variable {n : ℕ∞ω} {𝕜 B G M : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-! ### Smoothness from the transition functions -/

variable (n G P IB IG) in
/-- **Smooth principal bundles from their transition functions.** When multiplication of `G` is
`C^n`, a principal `G`-bundle is a `C^n` fibre bundle if and only if, for any two trivializations
`e` and `e'` of its atlas, the transition function `b ↦ e.coordChange e' b 1`, which is the fibre
coordinate `(e' (e⁻¹ (b, 1))).2`, is `C^n` on the overlap of their base sets. -/
theorem TauCeti.PrincipalBundle.contMDiffFiberBundle_iff [ContMDiffMul IG n G] :
    ContMDiffFiberBundle n G P IB IG ↔
      ∀ (e e' : Trivialization G (π G P)) [MemTrivializationAtlas e] [MemTrivializationAtlas e'],
        ContMDiffOn IB IG n (fun b ↦ e.coordChange e' b 1) (e.baseSet ∩ e'.baseSet) := by
  refine ⟨fun h e e' _ _ ↦ ?_, fun h ↦ ⟨fun e e' _ _ ↦ ?_⟩⟩
  · exact ContMDiffFiberBundle.contMDiffOn_coordChange_apply e e' 1
  · -- The coordinate change is left multiplication by the transition function.
    refine (((h e e').comp (s := (e.baseSet ∩ e'.baseSet) ×ˢ univ) contMDiffOn_fst
      fun _ hp ↦ hp.1).mul contMDiffOn_snd).congr ?_
    rintro ⟨b, g⟩ ⟨hb, -⟩
    exact e.coordChange_eq_mul e' hb.1 hb.2 g

/-! ### Smoothness of the action and of the division map -/

variable {f : M → B} {p q : ∀ x, P (f x)} {g : M → G} {s : Set M} {x₀ : M}

/-- **The right action of a principal bundle is `C^n`**, for the charts through the fibre: for a
`C^n` family of points `⟨f x, p x⟩` of the total space and a `C^n` family `g x` of group elements,
the family `⟨f x, p x • g x⟩` is `C^n`. -/
theorem ContMDiffWithinAt.totalSpaceMk_smul [ContMDiffMul IG n G]
    (hp : ContMDiffWithinAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩) s x₀)
    (hg : ContMDiffWithinAt IM IG n g s x₀) :
    ContMDiffWithinAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, op (g x) • p x⟩) s x₀ := by
  rw [ManifoldTotalSpace.contMDiffWithinAt_iff] at hp ⊢
  obtain ⟨hf, hp⟩ := hp
  refine ⟨hf, ?_⟩
  let e := trivializationAt G P (f x₀)
  have hx₀ : f x₀ ∈ e.baseSet := mem_baseSet_trivializationAt G P (f x₀)
  -- Over the base set of `e`, the fibre coordinate of `p x • g x` is that of `p x` times `g x`.
  refine (hp.mul hg).congr_of_eventuallyEq ?_ (e.snd_apply_smul hx₀ _ _)
  filter_upwards [hf.continuousWithinAt (e.open_baseSet.mem_nhds hx₀)] with x hx
  exact e.snd_apply_smul hx _ _

/-- The right action of a principal bundle is `C^n` at a point, for the charts through the fibre:
`x ↦ ⟨f x, p x • g x⟩` is `C^n` at `x₀` when `x ↦ ⟨f x, p x⟩` and `g` are. -/
theorem ContMDiffAt.totalSpaceMk_smul [ContMDiffMul IG n G]
    (hp : ContMDiffAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩) x₀)
    (hg : ContMDiffAt IM IG n g x₀) :
    ContMDiffAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, op (g x) • p x⟩) x₀ :=
  ContMDiffWithinAt.totalSpaceMk_smul hp hg

/-- The right action of a principal bundle is `C^n` on a set, for the charts through the fibre:
`x ↦ ⟨f x, p x • g x⟩` is `C^n` on `s` when `x ↦ ⟨f x, p x⟩` and `g` are. -/
theorem ContMDiffOn.totalSpaceMk_smul [ContMDiffMul IG n G]
    (hp : ContMDiffOn IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩) s)
    (hg : ContMDiffOn IM IG n g s) :
    ContMDiffOn IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, op (g x) • p x⟩) s :=
  fun x hx ↦ (hp x hx).totalSpaceMk_smul (hg x hx)

/-- The right action of a principal bundle is `C^n`, for the charts through the fibre:
`x ↦ ⟨f x, p x • g x⟩` is `C^n` when `x ↦ ⟨f x, p x⟩` and `g` are. -/
theorem ContMDiff.totalSpaceMk_smul [ContMDiffMul IG n G]
    (hp : ContMDiff IM (IB.prod IG) n fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩)
    (hg : ContMDiff IM IG n g) :
    ContMDiff IM (IB.prod IG) n fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, op (g x) • p x⟩ :=
  fun x ↦ (hp x).totalSpaceMk_smul (hg x)

namespace TauCeti.PrincipalBundle

/-- Points of the charted total space of a principal bundle over the same base point differ by the
right action of an element of the structure group. -/
theorem exists_op_smul_eq_of_proj_eq {x y : ManifoldTotalSpace G P}
    (h : ManifoldTotalSpace.proj G P x = ManifoldTotalSpace.proj G P y) :
    ∃ g : G, op g • x = y := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
  simp only [ManifoldTotalSpace.proj_homeomorph] at h
  subst h
  exact ⟨division G p q, by rw [ManifoldTotalSpace.smul_homeomorph, smul_division]⟩

/-- **The right action on the charted total space of a principal bundle is free.** -/
@[simp]
theorem op_smul_eq_op_smul_iff {x : ManifoldTotalSpace G P} {g h : G} :
    op g • x = op h • x ↔ g = h := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.smul_homeomorph,
    (ManifoldTotalSpace.homeomorph G P).injective.eq_iff, TotalSpace.mk_inj, smul_eq_smul_iff]

/-- **The right action on the charted total space is jointly continuous** whenever multiplication
of `G` is: it is the right action on the total space
(`TauCeti.PrincipalBundle.continuousSMul_totalSpace`), read through the identity homeomorphism
`TauCeti.ManifoldTotalSpace.homeomorph`. This is the topological counterpart of
`TauCeti.PrincipalBundle.contMDiff_op_smul`. -/
instance instContinuousSMul [ContinuousMul G] : ContinuousSMul Gᵐᵒᵖ (ManifoldTotalSpace G P) where
  continuous_smul := by
    have h : Continuous fun q : Gᵐᵒᵖ × ManifoldTotalSpace G P ↦
        ManifoldTotalSpace.homeomorph G P (q.1 • (ManifoldTotalSpace.homeomorph G P).symm q.2) :=
      (ManifoldTotalSpace.homeomorph G P).continuous.comp (continuous_fst.smul
        ((ManifoldTotalSpace.homeomorph G P).symm.continuous.comp continuous_snd))
    refine h.congr fun ⟨g, x⟩ ↦ ?_
    rw [← ManifoldTotalSpace.smul_homeomorph_eq, Homeomorph.apply_symm_apply]

section SmoothAction

variable [ContMDiffMul IG n G]

/-- **The right action on the charted total space of a principal bundle is jointly `C^n` whenever
group multiplication is `C^n`.** -/
theorem contMDiff_op_smul :
    ContMDiff ((IB.prod IG).prod IG) (IB.prod IG) n
      (fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) := by
  have hp : ContMDiff ((IB.prod IG).prod IG) (IB.prod IG) n
      (fun p : ManifoldTotalSpace G P × G ↦
        ManifoldTotalSpace.homeomorph G P
          ⟨((ManifoldTotalSpace.homeomorph G P).symm p.1).proj,
            ((ManifoldTotalSpace.homeomorph G P).symm p.1).snd⟩) :=
    contMDiff_fst.congr fun p ↦ by simp only [TotalSpace.eta, Homeomorph.apply_symm_apply]
  exact (hp.totalSpaceMk_smul contMDiff_snd).congr fun ⟨x, g⟩ ↦ by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    rw [ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply]

/-- Each element of `Gᵐᵒᵖ` acts on `ManifoldTotalSpace G P` by a `C^n` map (`ContMDiffConstSMul`),
so right translation by any `g : G` is `C^n` (packaged as a diffeomorphism by
`Diffeomorph.constSmul` in `TauCeti.Geometry.Manifold.Algebra.SMul.Basic`). -/
instance instContMDiffConstSMul :
    ContMDiffConstSMul (IB.prod IG) n Gᵐᵒᵖ (ManifoldTotalSpace G P) :=
  contMDiff_op_smul.contMDiffConstSMul_op

/-- Every right orbit map `g ↦ op g • x` on `ManifoldTotalSpace G P` is `C^n`. -/
theorem contMDiff_orbit (x : ManifoldTotalSpace G P) :
    ContMDiff IG (IB.prod IG) n (fun g : G ↦ op g • x) :=
  contMDiff_op_smul.comp (contMDiff_const.prodMk contMDiff_id)

/-- When `n ≠ 0`, every right orbit map `g ↦ op g • x` on `ManifoldTotalSpace G P` is differentiable
at every `g : G`. -/
theorem mdifferentiableAt_orbit (hn : n ≠ 0) (x : ManifoldTotalSpace G P) (g : G) :
    MDifferentiableAt IG (IB.prod IG) (fun h : G ↦ op h • x) g :=
  ((contMDiff_orbit (n := n) x) g).mdifferentiableAt hn

end SmoothAction

/-! ### Fibre coordinates of trivializations -/

section FiberCoord

open TauCeti.ManifoldTotalSpace (fiberCoord fiberCoord_homeomorph
  eventually_mem_baseSet_trivializationAt contMDiffAt_fiberCoord)

/-- Over the base set, the fibre coordinate of `x · g` is the fibre coordinate of `x` times `g`. -/
theorem fiberCoord_op_smul {b₀ : B} {x : ManifoldTotalSpace G P}
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet)
    (g : G) : fiberCoord G P b₀ (op g • x) = fiberCoord G P b₀ x * g := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [Homeomorph.symm_apply_apply] at hx
  rw [ManifoldTotalSpace.smul_homeomorph, fiberCoord_homeomorph, fiberCoord_homeomorph]
  exact (trivializationAt G P b₀).snd_apply_smul hx p g

/-- Over the base set, two points `x` and `y` of one fibre differ by the quotient of their fibre
coordinates: `y = x · (fiberCoord x)⁻¹ (fiberCoord y)`. -/
theorem op_inv_fiberCoord_mul_fiberCoord_smul {b₀ : B} {x y : ManifoldTotalSpace G P}
    (hxy : ManifoldTotalSpace.proj G P x = ManifoldTotalSpace.proj G P y)
    (hx : ManifoldTotalSpace.proj G P x ∈ (trivializationAt G P b₀).baseSet) :
    op ((fiberCoord G P b₀ x)⁻¹ * fiberCoord G P b₀ y) • x = y := by
  obtain ⟨m, rfl⟩ := exists_op_smul_eq_of_proj_eq hxy
  rw [fiberCoord_op_smul hx, inv_mul_cancel_left]

/-- A map `f` from the total space to the group which turns the right action by `g` into right
multiplication by `g` near `x`, `f (y · g) = f y * g`, does so on tangent vectors at `x`. -/
theorem mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul [ContMDiffMul IG 1 G]
    {f : ManifoldTotalSpace G P → G}
    {x : ManifoldTotalSpace G P} (g : G) (hf : MDifferentiableAt (IB.prod IG) IG f x)
    (hf' : MDifferentiableAt (IB.prod IG) IG f (op g • x))
    (hfg : ∀ᶠ y in 𝓝 x, f (op g • y) = f y * g) (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IG) IG f (op g • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v) =
      mfderiv IG IG (· * g) (f x) (mfderiv (IB.prod IG) IG f x v) := by
  have hcomp : HasMFDerivAt (IB.prod IG) IG (f ∘ fun y ↦ op g • y) x
      ((mfderiv IG IG (· * g) (f x)).comp (mfderiv (IB.prod IG) IG f x)) :=
    ((mdifferentiableAt_mul_right (I := IG)).hasMFDerivAt.comp x hf.hasMFDerivAt
      ).congr_of_eventuallyEq hfg
  rw [← mfderiv_comp_apply_of_eq x hf'
      ((contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero)
      rfl, hcomp.mfderiv]
  -- Elaborated before unifying with the goal, whose tangent space is indexed by the equal point
  -- `f (op g • x)` rather than `f x * g`.
  exact (ContinuousLinearMap.comp_apply (mfderiv IG IG (· * g) (f x))
    (mfderiv (IB.prod IG) IG f x) v :)

/-- Over the base set, the fibre coordinate intertwines the right action by `g` with right
multiplication by `g`, also on tangent vectors. -/
theorem mfderiv_fiberCoord_mfderiv_op_smul [ContMDiffMul IG 1 G]
    [ContMDiffFiberBundle 1 G P IB IG] {b₀ : B} {x : ManifoldTotalSpace G P}
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet)
    (g : G) (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IG) IG (fiberCoord G P b₀) (op g • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v) =
      mfderiv IG IG (· * g) (fiberCoord G P b₀ x)
        (mfderiv (IB.prod IG) IG (fiberCoord G P b₀) x v) := by
  have hx' : ((ManifoldTotalSpace.homeomorph G P).symm (op g • x)).proj ∈
      (trivializationAt G P b₀).baseSet := by
    rwa [ManifoldTotalSpace.homeomorph_symm_smul]
  exact mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul g
    ((contMDiffAt_fiberCoord hx).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_fiberCoord hx').mdifferentiableAt one_ne_zero)
    ((eventually_mem_baseSet_trivializationAt hx).mono fun y hy ↦ fiberCoord_op_smul hy g) v

/-- The bundle projection is invariant under the right action, also on tangent vectors:
`dπ (dR_g v) = dπ v`. -/
theorem mfderiv_proj_mfderiv_op_smul [ContMDiffMul IG 1 G] (g : G) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) (op g • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v) =
      mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) x v := by
  have h := mfderiv_comp_apply x (ManifoldTotalSpace.mdifferentiableAt_proj (op g • x))
    ((contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero) v
  rw [show ManifoldTotalSpace.proj G P ∘ (fun y ↦ op g • y) = ManifoldTotalSpace.proj G P from
    funext (ManifoldTotalSpace.proj_smul (op g))] at h
  exact h.symm

end FiberCoord

/-! ### The preferred local section -/

section PreferredSection

variable (G P) in
/-- The **preferred local section** of `P` at `x`: the point over `y` with coordinate `1` in the
preferred trivialization of `P` at `x`, as a map into the charted total space. It is a section over
the base set of that trivialization. -/
noncomputable def preferredSection (x y : B) : ManifoldTotalSpace G P :=
  letI := fun b ↦ nonempty_fiber_of_nonempty G P b
  ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The preferred section at `x` takes `y` to the point with coordinate `1` in the preferred
trivialization of `P` at `x`. -/
theorem preferredSection_def [∀ b, Nonempty (P b)] (x : B) :
    preferredSection G P x =
      fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩ :=
  (rfl)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Over the base set of the preferred trivialization at `x`, the preferred section at `x` is the
inverse of that trivialization at `(y, 1)`. -/
theorem homeomorph_symm_preferredSection {x y : B} (hy : y ∈ (trivializationAt G P x).baseSet) :
    (ManifoldTotalSpace.homeomorph G P).symm (preferredSection G P x y) =
      (trivializationAt G P x).toOpenPartialHomeomorph.symm (y, 1) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  rw [preferredSection, Homeomorph.symm_apply_apply]
  exact (trivializationAt G P x).mk_symm hy 1

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Over the base set of the preferred trivialization at `x`, the preferred section at `x` has
coordinates `(y, 1)` in that trivialization. -/
@[simp]
theorem trivializationAt_homeomorph_symm_preferredSection {x y : B}
    (hy : y ∈ (trivializationAt G P x).baseSet) :
    trivializationAt G P x ((ManifoldTotalSpace.homeomorph G P).symm (preferredSection G P x y)) =
      (y, 1) := by
  rw [homeomorph_symm_preferredSection hy]
  exact (trivializationAt G P x).apply_symm_apply' hy

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Over the base set of the preferred trivialization at `x`, the preferred section at `x` lies over
its argument. -/
@[simp]
theorem proj_preferredSection {x y : B} (hy : y ∈ (trivializationAt G P x).baseSet) :
    ManifoldTotalSpace.proj G P (preferredSection G P x y) = y := by
  rw [ManifoldTotalSpace.proj, homeomorph_symm_preferredSection hy]
  exact (trivializationAt G P x).proj_symm_apply' hy

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Over the base set of the preferred trivialization at `x`, the preferred section at `x` has
fibre coordinate `1` in that trivialization. -/
@[simp]
theorem fiberCoord_preferredSection {x y : B} (hy : y ∈ (trivializationAt G P x).baseSet) :
    ManifoldTotalSpace.fiberCoord G P x (preferredSection G P x y) = 1 := by
  have h := ManifoldTotalSpace.fiberCoord_homeomorph (b₀ := x)
    (p := (ManifoldTotalSpace.homeomorph G P).symm (preferredSection G P x y))
  rwa [Homeomorph.apply_symm_apply, trivializationAt_homeomorph_symm_preferredSection hy] at h

/-- Over the base set of the preferred trivialization at `b₀`, a point is the right translate of
the preferred section at `b₀` by its fibre coordinate. -/
theorem op_fiberCoord_smul_preferredSection {b₀ : B} {x : ManifoldTotalSpace G P}
    (hx : ManifoldTotalSpace.proj G P x ∈ (trivializationAt G P b₀).baseSet) :
    op (ManifoldTotalSpace.fiberCoord G P b₀ x) •
      preferredSection G P b₀ (ManifoldTotalSpace.proj G P x) = x := by
  have h := op_inv_fiberCoord_mul_fiberCoord_smul (y := x) (proj_preferredSection hx)
    ((proj_preferredSection hx).symm ▸ hx)
  rwa [fiberCoord_preferredSection hx, inv_one, one_mul] at h

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The preferred section at `x` is `C^n` at `x`, for every `n`. -/
theorem contMDiffAt_preferredSection (x : B) :
    ContMDiffAt IB (IB.prod IG) n (preferredSection G P x) x :=
  letI := fun b ↦ nonempty_fiber_of_nonempty G P b
  ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm x (1 : G)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The preferred section at `x` is differentiable at `x`. -/
theorem mdifferentiableAt_preferredSection (x : B) :
    MDifferentiableAt IB (IB.prod IG) (preferredSection G P x) x :=
  (contMDiffAt_preferredSection (n := 1) x).mdifferentiableAt one_ne_zero

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The preferred section at `x` is `C^n` on the base set of the preferred trivialization at `x`,
for a `C^n` principal bundle. -/
theorem contMDiffOn_preferredSection [ContMDiffFiberBundle n G P IB IG] (x : B) :
    ContMDiffOn IB (IB.prod IG) n (preferredSection G P x) (trivializationAt G P x).baseSet := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  refine ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (trivializationAt G P x)).comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := (1 : G)))) fun y hy ↦
      (trivializationAt G P x).mem_target.2 hy).congr fun y hy ↦ ?_
  rw [Function.comp_apply, id, ← homeomorph_symm_preferredSection hy, Homeomorph.apply_symm_apply]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Over the base set of the preferred trivialization at `x`, the preferred section at `x` is a
section of the projection also on tangent vectors: `dπ (ds u) = u`. -/
theorem mfderiv_proj_mfderiv_preferredSection [ContMDiffFiberBundle 1 G P IB IG] {x y : B}
    (hy : y ∈ (trivializationAt G P x).baseSet) (u : TangentSpace IB y) :
    mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) (preferredSection G P x y)
        (mfderiv IB (IB.prod IG) (preferredSection G P x) y u) = u := by
  have hev : ManifoldTotalSpace.proj G P ∘ preferredSection G P x =ᶠ[𝓝 y] id := by
    filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds hy] with z hz
    exact proj_preferredSection hz
  have hs : MDifferentiableAt IB (IB.prod IG) (preferredSection G P x) y :=
    ((contMDiffOn_preferredSection (n := 1) x).contMDiffAt
      ((trivializationAt G P x).open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp_apply y (ManifoldTotalSpace.mdifferentiableAt_proj _) hs u
  rw [hev.mfderiv_eq, mfderiv_id] at h
  exact h.symm

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The fibre coordinate in the preferred trivialization at `x` is constant along the preferred
section at `x`, so its derivative vanishes on the vectors tangent to that section: `dg (ds u) = 0`.
-/
theorem mfderiv_fiberCoord_mfderiv_preferredSection [ContMDiffFiberBundle 1 G P IB IG] {x y : B}
    (hy : y ∈ (trivializationAt G P x).baseSet) (u : TangentSpace IB y) :
    mfderiv (IB.prod IG) IG (ManifoldTotalSpace.fiberCoord G P x) (preferredSection G P x y)
        (mfderiv IB (IB.prod IG) (preferredSection G P x) y u) = 0 := by
  have hev : ManifoldTotalSpace.fiberCoord G P x ∘ preferredSection G P x =ᶠ[𝓝 y] fun _ ↦ 1 := by
    filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds hy] with z hz
    exact fiberCoord_preferredSection hz
  have hs : MDifferentiableAt IB (IB.prod IG) (preferredSection G P x) y :=
    ((contMDiffOn_preferredSection (n := 1) x).contMDiffAt
      ((trivializationAt G P x).open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hy' : ManifoldTotalSpace.proj G P (preferredSection G P x y) ∈
      (trivializationAt G P x).baseSet := by
    rwa [proj_preferredSection hy]
  have hg : MDifferentiableAt (IB.prod IG) IG (ManifoldTotalSpace.fiberCoord G P x)
      (preferredSection G P x y) :=
    (ManifoldTotalSpace.contMDiffAt_fiberCoord (n := 1) hy').mdifferentiableAt one_ne_zero
  have h := mfderiv_comp_apply y hg hs u
  rw [hev.mfderiv_eq, mfderiv_const] at h
  exact h.symm

/-- The preferred sections of the trivial principal bundle `B × G` are its unit section. -/
@[simp]
theorem preferredSection_trivial (x : B) :
    preferredSection G (Bundle.Trivial B G) x = ManifoldTotalSpace.unitSection B G := by
  funext y
  apply (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm.injective
  have he := Bundle.Trivial.eq_trivialization B G (trivializationAt G (Bundle.Trivial B G) x)
  rw [homeomorph_symm_preferredSection (he ▸ mem_univ y), he,
    Bundle.Trivial.toOpenPartialHomeomorph_trivialization_symm_apply,
    ManifoldTotalSpace.unitSection_def, Homeomorph.symm_apply_apply]

/-- Near `x`, a local section `s` of `P` is the preferred section at `x` acted on by the coordinate
of `s` in the preferred trivialization at `x`. -/
theorem eventuallyEq_op_smul_preferredSection (s : ∀ y, P y) (x : B) :
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) =ᶠ[𝓝 x]
      fun y ↦ op (trivializationAt G P x ⟨y, s y⟩).2 • preferredSection G P x y := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt G P x)] with y hy
  rw [preferredSection, ManifoldTotalSpace.smul_homeomorph]
  congr 2
  rw [← (trivializationAt G P x).symm_apply_mul hy, one_mul,
    (trivializationAt G P x).symm_apply_apply_mk hy]

end PreferredSection

end TauCeti.PrincipalBundle

/-- **The division map of a principal bundle is `C^n`**, for the charts through the fibre: for two
`C^n` families of points `⟨f x, p x⟩` and `⟨f x, q x⟩` of the total space over a common base
point, the family `division G (p x) (q x)` of elements of the Lie group `G` is `C^n`. -/
theorem ContMDiffWithinAt.division [LieGroup IG n G]
    (hp : ContMDiffWithinAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩) s x₀)
    (hq : ContMDiffWithinAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, q x⟩) s x₀) :
    ContMDiffWithinAt IM IG n (fun x ↦ division G (p x) (q x)) s x₀ := by
  rw [ManifoldTotalSpace.contMDiffWithinAt_iff] at hp hq
  let e := trivializationAt G P (f x₀)
  have hx₀ : f x₀ ∈ e.baseSet := mem_baseSet_trivializationAt G P (f x₀)
  -- Over the base set of `e`, the division map is read in the fibre coordinates of `e`.
  refine (hp.2.inv.mul hq.2).congr_of_eventuallyEq ?_ (division_eq_of_mem_baseSet hx₀ _ _)
  filter_upwards [hp.1.continuousWithinAt (e.open_baseSet.mem_nhds hx₀)] with x hx
  exact division_eq_of_mem_baseSet hx _ _

/-- The division map of a principal bundle is `C^n` at a point, for the charts through the fibre:
`x ↦ division G (p x) (q x)` is `C^n` at `x₀` when `x ↦ ⟨f x, p x⟩` and `x ↦ ⟨f x, q x⟩` are. -/
theorem ContMDiffAt.division [LieGroup IG n G]
    (hp : ContMDiffAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩) x₀)
    (hq : ContMDiffAt IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, q x⟩) x₀) :
    ContMDiffAt IM IG n (fun x ↦ division G (p x) (q x)) x₀ :=
  ContMDiffWithinAt.division hp hq

/-- The division map of a principal bundle is `C^n` on a set, for the charts through the fibre:
`x ↦ division G (p x) (q x)` is `C^n` on `s` when `x ↦ ⟨f x, p x⟩` and `x ↦ ⟨f x, q x⟩` are. -/
theorem ContMDiffOn.division [LieGroup IG n G]
    (hp : ContMDiffOn IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩) s)
    (hq : ContMDiffOn IM (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, q x⟩) s) :
    ContMDiffOn IM IG n (fun x ↦ division G (p x) (q x)) s :=
  fun x hx ↦ (hp x hx).division (hq x hx)

/-- The division map of a principal bundle is `C^n`, for the charts through the fibre:
`x ↦ division G (p x) (q x)` is `C^n` when `x ↦ ⟨f x, p x⟩` and `x ↦ ⟨f x, q x⟩` are. -/
theorem ContMDiff.division [LieGroup IG n G]
    (hp : ContMDiff IM (IB.prod IG) n fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩)
    (hq : ContMDiff IM (IB.prod IG) n fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, q x⟩) :
    ContMDiff IM IG n fun x ↦ division G (p x) (q x) :=
  fun x ↦ (hp x).division (hq x)

/-- The division map of a principal bundle is differentiable at a point, for the charts through
the fibre: `x ↦ division G (p x) (q x)` is differentiable at `x₀` when `x ↦ ⟨f x, p x⟩` and
`x ↦ ⟨f x, q x⟩` are. -/
theorem MDifferentiableAt.division [LieGroup IG 1 G] [ContMDiffFiberBundle 1 G P IB IG]
    (hp : MDifferentiableAt IM (IB.prod IG)
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, p x⟩) x₀)
    (hq : MDifferentiableAt IM (IB.prod IG)
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, q x⟩) x₀) :
    MDifferentiableAt IM IG (fun x ↦ division G (p x) (q x)) x₀ := by
  let e := trivializationAt G P (f x₀)
  have hx₀ : f x₀ ∈ e.baseSet := mem_baseSet_trivializationAt G P (f x₀)
  -- The fibre coordinates in `e` of both families are differentiable at `x₀`.
  have hcoord {r : ∀ x, P (f x)} (hr : MDifferentiableAt IM (IB.prod IG)
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨f x, r x⟩) x₀) :
      MDifferentiableAt IM IG (fun x ↦ (e ⟨f x, r x⟩).2) x₀ := by
    simpa [Function.comp_def] using ((ManifoldTotalSpace.contMDiffAt_fiberCoord (n := 1)
      (IB := IB) (IF := IG) (by simpa using hx₀)).mdifferentiableAt one_ne_zero).comp x₀ hr
  -- Over the base set of `e`, the division map is read in the fibre coordinates of `e`.
  refine (((contMDiff_mul IG 1).mdifferentiableAt one_ne_zero).comp x₀
    ((((contMDiff_inv IG 1).mdifferentiableAt one_ne_zero).comp x₀ (hcoord hp)).prodMk
      (hcoord hq))).congr_of_eventuallyEq ?_
  filter_upwards [hp.continuousAt.eventually
    (ManifoldTotalSpace.eventually_mem_baseSet_trivializationAt (by simpa using hx₀))] with x hx
  rw [Homeomorph.symm_apply_apply] at hx
  exact division_eq_of_mem_baseSet hx _ _

namespace TauCeti.PrincipalBundle

/-- **Maps over the same base points differ by a differentiable family.** Let `p` and `q` be maps
into the charted total space, differentiable on an open set `s` and lying over the same points of
the base there. Then `q x = p x · k x` on `s` for a family `k : M → G` differentiable on `s`,
namely the division map from `p x` to `q x`. -/
theorem exists_mdifferentiableOn_eqOn_op_smul_of_proj_eq [LieGroup IG 1 G]
    [ContMDiffFiberBundle 1 G P IB IG] {p q : M → ManifoldTotalSpace G P} (hs : IsOpen s)
    (hp : MDifferentiableOn IM (IB.prod IG) p s) (hq : MDifferentiableOn IM (IB.prod IG) q s)
    (hpq : ∀ x ∈ s, ManifoldTotalSpace.proj G P (p x) = ManifoldTotalSpace.proj G P (q x)) :
    ∃ k : M → G, MDifferentiableOn IM IG k s ∧ EqOn q (fun x ↦ op (k x) • p x) s := by
  -- Read `p x` and, on `s`, `q x` as points `p' x` and `q' x` of the fibre over `f x`.
  let f : M → B := fun x ↦ ManifoldTotalSpace.proj G P (p x)
  let p' (x : M) : P (f x) := ((ManifoldTotalSpace.homeomorph G P).symm (p x)).snd
  have hp' (x : M) : ManifoldTotalSpace.homeomorph G P ⟨f x, p' x⟩ = p x :=
    Homeomorph.apply_symm_apply _ _
  have := fun x ↦ Nonempty.intro (p' x)
  obtain ⟨q', hq'⟩ := ManifoldTotalSpace.exists_eqOn_homeomorph_mk (f := f)
    fun x hx ↦ (hpq x hx).symm
  refine ⟨fun x ↦ division G (p' x) (q' x), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (MDifferentiableAt.division
      (by simpa only [hp'] using (hp x hx).mdifferentiableAt (hs.mem_nhds hx))
      (((hq x hx).mdifferentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq
        (eventually_of_mem (hs.mem_nhds hx) hq'))).mdifferentiableWithinAt
  · beta_reduce
    rw [← hp', ← hq' hx, ManifoldTotalSpace.smul_homeomorph, smul_division]

end TauCeti.PrincipalBundle

/-! ### Trivializations from smooth local sections -/

namespace TauCeti.PrincipalBundle

variable [IsTopologicalGroup G] {σ : ∀ b, P b} {U : Set B} {hU : IsOpen U}
  {hσ : ContinuousOn (fun b ↦ TotalSpace.mk' G b (σ b)) U}

omit [IsTopologicalGroup G] in
/-- Over an open set `U` on which a section `σ` is `C^n`, the division map from `σ` at the base
point to the point itself, `x ↦ division G (σ (π x)) x`, is `C^n` on the total space, charted
through the fibre. -/
theorem contMDiffOn_division_section [LieGroup IG n G]
    (hσ' : ContMDiffOn IB (IB.prod IG) n (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U) :
    ContMDiffOn (IB.prod IG) IG n
      (fun x ↦ division G (σ (ManifoldTotalSpace.proj G P x))
        ((ManifoldTotalSpace.homeomorph G P).symm x).snd)
      ((ManifoldTotalSpace.homeomorph G P).symm ⁻¹' (π G P ⁻¹' U)) :=
  ContMDiffOn.division
    (hσ'.comp (ManifoldTotalSpace.contMDiff_proj n G P IB IG).contMDiffOn fun _ hx ↦ hx)
    (contMDiffOn_id.congr fun x _ ↦ by rw [TotalSpace.eta, Homeomorph.apply_symm_apply, id_eq])

/-- The equivariant trivialization determined by a section `σ` that is `C^n` on an open set `U` is
`C^n` on its source, as a map from the total space, charted through the fibre, to `B × G`. -/
theorem contMDiffOn_trivializationOfSection [LieGroup IG n G]
    (hσ' : ContMDiffOn IB (IB.prod IG) n (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U) :
    ContMDiffOn (IB.prod IG) (IB.prod IG) n
      (fun x ↦ trivializationOfSection σ hU hσ ((ManifoldTotalSpace.homeomorph G P).symm x))
      ((ManifoldTotalSpace.homeomorph G P).symm ⁻¹' (π G P ⁻¹' U)) := by
  have hproj := (ManifoldTotalSpace.contMDiff_proj n G P IB IG).contMDiffOn (s :=
    (ManifoldTotalSpace.homeomorph G P).symm ⁻¹' (π G P ⁻¹' U))
  -- The fibre coordinate is the division map of `σ` at the base point and the point itself.
  simpa only [trivializationOfSection_apply] using
    hproj.prodMk (contMDiffOn_division_section hσ')

/-- The inverse of the equivariant trivialization determined by a section `σ` that is `C^n` on an
open set `U` is `C^n` on its target `U ×ˢ univ`, as a map from `B × G` to the total space, charted
through the fibre. -/
theorem contMDiffOn_trivializationOfSection_symm [ContMDiffMul IG n G]
    (hσ' : ContMDiffOn IB (IB.prod IG) n (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U) :
    ContMDiffOn (IB.prod IG) (IB.prod IG) n
      (fun y ↦ ManifoldTotalSpace.homeomorph G P
        ((trivializationOfSection σ hU hσ).toOpenPartialHomeomorph.symm y)) (U ×ˢ univ) := by
  simp only [trivializationOfSection_symm_apply]
  exact ContMDiffOn.totalSpaceMk_smul (f := Prod.fst) (p := fun y ↦ σ y.1)
    (hσ'.comp contMDiffOn_fst fun _ hy ↦ hy.1) contMDiffOn_snd

end TauCeti.PrincipalBundle

/-! ### The vertical tangent space -/

namespace TauCeti.PrincipalBundle

variable [ContMDiffFiberBundle n G P IB IG] [ContMDiffMul IG n G] {b : B}

omit [Group G] [ContMDiffMul IG n G] [(b : B) → MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The tangent-level computation behind `mfderiv_smul_aux`, for abstract maps. Let `O : G → T`
have the left inverse `ψ`, let `O ∘ ψ = F ∘ (b, s)` and `F ∘ (proj, s) = id` near `x₀ = O g₀`, and
let `proj ∘ O` be constant. Then the derivative of `ψ` at `x₀` is a left inverse of the derivative
of `O` at `g₀`, and a right inverse on the kernel of the derivative of `proj` at `x₀`. -/
private theorem mfderiv_vertical_aux {proj : ManifoldTotalSpace G P → B}
    {s ψ : ManifoldTotalSpace G P → G} {F : B × G → ManifoldTotalSpace G P}
    {O : G → ManifoldTotalSpace G P} {x₀ : ManifoldTotalSpace G P} {g₀ : G}
    (hprojO : proj ∘ O = fun _ ↦ b) (hψO' : ∀ g, ψ (O g) = g)
    (hOψ : O ∘ ψ = F ∘ fun x ↦ (b, s x))
    (hFid : F ∘ (fun x ↦ (proj x, s x)) =ᶠ[𝓝 x₀] id) (hxO : O g₀ = x₀)
    (hproj : MDifferentiableAt (IB.prod IG) IB proj x₀)
    (hsD : MDifferentiableAt (IB.prod IG) IG s x₀) (hψ : MDifferentiableAt (IB.prod IG) IG ψ x₀)
    (hO : MDifferentiableAt IG (IB.prod IG) O g₀)
    (hF : MDifferentiableAt (IB.prod IG) (IB.prod IG) F (b, s x₀)) :
    (∀ ξ, mfderiv (IB.prod IG) IB proj x₀ (mfderiv IG (IB.prod IG) O g₀ ξ) = 0) ∧
    ∃ L : TangentSpace (IB.prod IG) x₀ →L[𝕜] TangentSpace IG g₀,
      (∀ ξ, L (mfderiv IG (IB.prod IG) O g₀ ξ) = ξ) ∧
      ∀ w, mfderiv (IB.prod IG) IB proj x₀ w = 0 → mfderiv IG (IB.prod IG) O g₀ (L w) = w := by
  refine ⟨fun ξ ↦ ?_, mfderiv (IB.prod IG) IG ψ x₀, fun ξ ↦ ?_, fun w hw ↦ ?_⟩
  · have := mfderiv_comp_apply_of_eq g₀ hproj hO hxO ξ
    rw [hprojO, mfderiv_const] at this
    exact this.symm
  · have := mfderiv_comp_apply_of_eq g₀ hψ hO hxO ξ
    rw [show ψ ∘ O = id from funext hψO', mfderiv_id] at this
    exact this.symm
  · -- Differentiate `O ∘ ψ = F ∘ (b, s)` and `F ∘ (π, s) = id` at `x₀`.
    have hproj₀ : proj x₀ = b := hxO ▸ congrFun hprojO g₀
    have h₁ := mfderiv_comp_apply_of_eq x₀ hO hψ (hxO ▸ hψO' g₀) w
    rw [hOψ, mfderiv_comp_apply_of_eq (f := fun x ↦ (b, s x)) x₀ hF
      (mdifferentiableAt_const.prodMk hsD) rfl, mfderiv_prodMk mdifferentiableAt_const hsD,
      mfderiv_const] at h₁
    have h₂ := mfderiv_comp_apply_of_eq (f := fun x ↦ (proj x, s x)) x₀ hF
      (hproj.prodMk hsD) (by rw [hproj₀]) w
    rw [hFid.mfderiv_eq, mfderiv_id, ContinuousLinearMap.comp_id, mfderiv_prodMk hproj hsD] at h₂
    -- `tangentSpaceCast` identifies the tangent spaces at the equal points `x₀` and
    -- `F (proj x₀, s x₀)`, and is the identity on vectors.
    change w = _ at h₂
    -- The two expressions differ only in the base component, which vanishes for vertical `w`.
    have h₃ : (ContinuousLinearMap.prod 0 (mfderiv (IB.prod IG) IG s x₀)) w =
        ((mfderiv (IB.prod IG) IB proj x₀).prod (mfderiv (IB.prod IG) IG s x₀)) w :=
      Prod.ext hw.symm rfl
    exact h₁.symm.trans
      ((congrArg (mfderiv (IB.prod IG) (IB.prod IG) F (b, s x₀)) h₃).trans h₂.symm)

/-- Tangent-level properties of the orbit map `g ↦ p • g` through a point `p` of the fibre over
`b`, at `g₀`. Its derivative is killed by the derivative of the projection, and it has a
continuous linear left inverse that is also a right inverse on the kernel of the derivative of the
projection at `p • g₀`. -/
private theorem mfderiv_smul_aux (hn : n ≠ 0) (p : P b) (g₀ : G) :
    (∀ ξ, mfderiv (IB.prod IG) IB
        (fun x : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm x).proj)
        (ManifoldTotalSpace.homeomorph G P ⟨b, op g₀ • p⟩)
        (mfderiv IG (IB.prod IG)
          (fun g : G ↦ ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) g₀ ξ) = 0) ∧
    ∃ L : TangentSpace (IB.prod IG) (ManifoldTotalSpace.homeomorph G P ⟨b, op g₀ • p⟩) →L[𝕜]
        TangentSpace IG g₀,
      (∀ ξ, L (mfderiv IG (IB.prod IG)
        (fun g : G ↦ ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) g₀ ξ) = ξ) ∧
      ∀ w, mfderiv (IB.prod IG) IB
          (fun x : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm x).proj)
          (ManifoldTotalSpace.homeomorph G P ⟨b, op g₀ • p⟩) w = 0 →
        mfderiv IG (IB.prod IG)
          (fun g : G ↦ ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) g₀ (L w) = w := by
  -- Read everything through the trivialization `e` at `b`. With `h = (e p).2`, the map
  -- `ψ x = h⁻¹ * (e x).2` inverts the orbit map `O`, and `O ∘ ψ` is `x ↦ e⁻¹ (b, (e x).2)`, which
  -- differs from `x = e⁻¹ (π x, (e x).2)` only in the base coordinate. The derivative of `ψ` is
  -- the required left inverse.
  let Φ := ManifoldTotalSpace.homeomorph G P
  let e := trivializationAt G P b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt G P b
  let x₀ := Φ ⟨b, op g₀ • p⟩
  let O : G → ManifoldTotalSpace G P := fun g ↦ Φ ⟨b, op g • p⟩
  let proj : ManifoldTotalSpace G P → B := fun x ↦ (Φ.symm x).proj
  let s : ManifoldTotalSpace G P → G := fun x ↦ (e (Φ.symm x)).2
  let F : B × G → ManifoldTotalSpace G P := fun y ↦ Φ (e.toOpenPartialHomeomorph.symm y)
  let ψ : ManifoldTotalSpace G P → G := fun x ↦ (e ⟨b, p⟩).2⁻¹ * s x
  -- The identities relating the orbit map, the projection, the trivialization and `ψ`.
  have hprojO : proj ∘ O = fun _ ↦ b := funext fun g ↦ by
    simp only [Function.comp_apply, proj, O, Φ, Homeomorph.symm_apply_apply]
  have hFO (g : G) : F (b, (e ⟨b, p⟩).2 * g) = O g := by
    simp only [F, O, ← e.apply_smul hb p g,
      e.symm_apply_apply (x := ⟨b, op g • p⟩) (e.mem_source.2 hb)]
  have hψO' (g : G) : ψ (O g) = g := by
    simp only [ψ, s, O, Φ, Homeomorph.symm_apply_apply, e.snd_apply_smul hb p g,
      inv_mul_cancel_left]
  have hOψ : O ∘ ψ = F ∘ fun x ↦ (b, s x) := funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← hFO, mul_inv_cancel_left]
  have hFid : F ∘ (fun x ↦ (proj x, s x)) =ᶠ[𝓝 x₀] id := by
    have hx₀ : x₀ ∈ Φ.symm ⁻¹' e.source := by
      simpa only [mem_preimage, x₀, Φ, Homeomorph.symm_apply_apply] using e.mem_source.2 hb
    filter_upwards [(e.open_source.preimage Φ.symm.continuous).mem_nhds hx₀] with x hx
    simp only [Function.comp_apply, F, proj, s, id, e.symm_apply_mk_proj hx,
      Homeomorph.apply_symm_apply]
  -- The differentiability of the maps involved.
  have hproj : MDifferentiableAt (IB.prod IG) IB proj x₀ :=
    (ManifoldTotalSpace.contMDiff_proj n G P IB IG x₀).mdifferentiableAt hn
  have hsC : ContMDiffAt (IB.prod IG) IG n s x₀ := by
    have := ManifoldTotalSpace.contMDiffAt_trivializationAt_snd n IB IG x₀
    simpa only [x₀, Φ, Homeomorph.symm_apply_apply] using this
  have hsD : MDifferentiableAt (IB.prod IG) IG s x₀ := hsC.mdifferentiableAt hn
  have hψ : MDifferentiableAt (IB.prod IG) IG ψ x₀ :=
    (contMDiffAt_const.mul hsC).mdifferentiableAt hn
  have hO : MDifferentiableAt IG (IB.prod IG) O g₀ :=
    (ContMDiff.totalSpaceMk_smul (f := fun _ : G ↦ b) (p := fun _ ↦ p) contMDiff_const
      contMDiff_id g₀).mdifferentiableAt hn
  have hF : MDifferentiableAt (IB.prod IG) (IB.prod IG) F (b, s x₀) :=
    (((ManifoldTotalSpace.contMDiffOn_trivialization_symm e).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.2 hb))).mdifferentiableAt hn)
  exact mfderiv_vertical_aux hprojO hψO' hOψ hFid rfl hproj hsD hψ hO hF

variable (IB IG) in
/-- **The orbit maps of a principal bundle have injective derivative.** For a point `p` of the
fibre over `b`, the derivative at every `g₀` of the orbit map `g ↦ p • g` is injective. -/
theorem mfderiv_totalSpaceMk_smul_injective (hn : n ≠ 0) (p : P b) (g₀ : G) :
    Function.Injective (mfderiv IG (IB.prod IG)
      (fun g : G ↦ ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) g₀) := by
  obtain ⟨-, L, hL, -⟩ := mfderiv_smul_aux (IB := IB) (IG := IG) hn p g₀
  exact Function.LeftInverse.injective hL

variable (IB IG) in
/-- **The vertical tangent space of a principal bundle.** At the point `p • g₀` of the fibre over
`b`, the kernel of the derivative of the projection is the image of the derivative at `g₀` of the
orbit map `g ↦ p • g`. For `g₀ = 1` this describes the vertical vectors at `p` as the
derivatives at the identity of `g ↦ p • g`
(`TauCeti.PrincipalBundle.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul_one`). -/
theorem ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul (hn : n ≠ 0) (p : P b) (g₀ : G) :
    (mfderiv (IB.prod IG) IB
      (fun x : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm x).proj)
      (ManifoldTotalSpace.homeomorph G P ⟨b, op g₀ • p⟩)).ker =
    (mfderiv IG (IB.prod IG)
      (fun g : G ↦ ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) g₀).range := by
  obtain ⟨h, L, -, hL⟩ := mfderiv_smul_aux (IB := IB) (IG := IG) hn p g₀
  refine le_antisymm (fun w hw ↦ ⟨L w, hL w hw⟩) ?_
  rintro _ ⟨ξ, rfl⟩
  exact h ξ

variable (G IB IG) in
/-- **The vertical tangent space of a principal bundle at a point.** At a point `p` of the fibre
over `b`, the kernel of the derivative of the projection is the image of the derivative at the
identity of the orbit map `g ↦ p • g`. -/
theorem ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul_one (hn : n ≠ 0) (p : P b) :
    (mfderiv (IB.prod IG) IB
      (fun x : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm x).proj)
      (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)).ker =
    (mfderiv IG (IB.prod IG)
      (fun g : G ↦ ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) 1).range := by
  have := ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul IB IG hn p (1 : G)
  rwa [op_one, one_smul] at this

variable (IB IG) in
/-- **The vertical tangent space has the dimension of the structure group.** At every point of the
total space, the kernel of the derivative of the projection has the same `Module.finrank` as the
model space `EG` of `G`. When `EG` is finite-dimensional this is the dimension of `G`; otherwise
both sides are `0`. -/
theorem finrank_ker_mfderiv_proj (hn : n ≠ 0) (x : ManifoldTotalSpace G P) :
    Module.finrank 𝕜 (mfderiv (IB.prod IG) IB
      (fun x : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm x).proj) x).ker =
      Module.finrank 𝕜 EG := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul_one G IB IG hn p]
  -- Elaborated before unifying with the goal, whose tangent-space instances are indexed by the
  -- equal point `p` rather than `p • 1`.
  exact (LinearMap.finrank_range_of_inj (R := 𝕜)
    (mfderiv_totalSpaceMk_smul_injective IB IG hn p (1 : G)) :)

end TauCeti.PrincipalBundle

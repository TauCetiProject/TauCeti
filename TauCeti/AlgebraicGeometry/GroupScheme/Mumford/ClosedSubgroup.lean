/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.ClosedSubscheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Points
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The kernel of the Mumford map as a closed subgroup scheme

Let `G` be a proper flat group scheme with geometrically integral fibres over a locally Noetherian
scheme `S`, for instance an abelian scheme, and let `c` be the class of a line bundle on `G`. The
points `a : T ⟶ G` with `t_a^*c = c` on `T ×_S G`, up to classes pulled back from `T`, form the
subgroups `K(c)(T)` (`TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernel`). This file proves
that they are the points of a closed subgroup scheme `K(c)` of `G`
(`TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme`).

A `T`-point `a` lies in `K(c)(T)` exactly when the pullback along `a × id : T ×_S G ⟶ G ×_S G` of
the Mumford class `m^*c · p₁^*c⁻¹ · p₂^*c⁻¹ · 1^*c` is trivial. The Mumford class is trivial along
the section `x ↦ (x, 1)` of the first projection `p₁ : G ×_S G ⟶ G`, so its triviality locus
(`TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus`) with respect to `p₁` is a closed
subscheme of `G` through which `a` factors exactly when `a ∈ K(c)(T)`. As its `T`-points form a
subgroup for every `T`, nonreduced ones included, it is a subgroup scheme.

For a line bundle `L` with trivial cube class, `K(L)` is the kernel of the Mumford map `φ_L` to the
dual, when the latter exists as a separated scheme
(`TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Kernel`). The construction here does not
use the dual or its existence: for `L` ample on an abelian variety `A`, the scheme `K(L)` is what
one divides `A` by in order to construct the dual.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelIdeal c`: the ideal sheaf of `K(c)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme c`: the closed subgroup scheme
  `K(c)` of `G`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelIdeal_le_ker_iff` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.exists_comp_pairingKernelScheme_arrow_iff`: a
  `T`-point of `G` factors through `K(c)` exactly when it lies in `K(c)(T)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.le_pairingKernelScheme_iff`: `K(c)` is the largest
  closed subgroup scheme whose inclusion lies in the kernel of the pairing of `c`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelIdeal_eq_bot_iff` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme_eq_mk_id_iff`: `K(c)` is all of `G`
  exactly when the Mumford class of `c` is trivial.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme_one` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme_pullback_hom`: `K(c)` is all of
  `G` for the trivial class and for classes pulled back from `S`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.exists_comp_pairingKernelScheme_arrow_eq_torsionι`:
  for commutative `G` and `c` with trivial cube class, `G[n]` is contained in `K(cⁿ)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelIdeal_pullback_fst`: the formation of the
  ideal sheaf of `K(c)` commutes with arbitrary base change.
* `TauCeti.AlgebraicGeometry.LineBundleClass.exists_comp_baseChange_pairingKernelScheme_arrow_iff`:
  the base change of `K(c)` along an arbitrary morphism `S' ⟶ S` represents the kernel of the
  pairing of the pullback of `c`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.baseChange_pairingKernelScheme`: over a locally
  Noetherian `S'`, the base change of `K(c)` is `K` of the pullback of `c`.

## References

* D. Mumford, *Abelian Varieties*, §13: `K(L)` as the maximal closed subscheme over which
  `m^*L ⊗ p₁^*L⁻¹ ⊗ p₂^*L⁻¹` is trivial, and the dual abelian variety as `A / K(L)`.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, Chapter II.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti.GroupScheme
open scoped MonObj

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- The ideal sheaf on `G` of the kernel `K(c)` of the pairing of `c`: the triviality locus of the
Mumford class of `c` on `G ×_S G`, regarded as a family of line-bundle classes on `G` parametrized
by the first factor. -/
noncomputable def pairingKernelIdeal (c : LineBundleClass G.left) : G.left.IdealSheafData :=
  (mumfordClass G c).trivialLocus (Limits.pullback.fst G.hom G.hom)

/-- The ideal sheaf of `K(c)` is that of the triviality locus of the Mumford class of `c` with
respect to the first projection. -/
theorem pairingKernelIdeal_def (c : LineBundleClass G.left) :
    c.pairingKernelIdeal = (mumfordClass G c).trivialLocus (Limits.pullback.fst G.hom G.hom) :=
  (rfl)

/-- The morphism `x ↦ (x, 1)` is a section of the first projection of `G ×_S G`. -/
private theorem lift_id_unit_left_comp_fst (G : Over S) [GrpObj G] :
    (CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ η[G])).left ≫
      Limits.pullback.fst G.hom G.hom = 𝟙 G.left := by
  simp

variable [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom]
  {T : Over S}

/-- **The kernel of the pairing is represented by a closed subscheme.** A `T`-point `a` of `G`
factors through the closed subscheme of `pairingKernelIdeal c` if and only if it lies in the
kernel of the pairing of `c`. -/
theorem pairingKernelIdeal_le_ker_iff {c : LineBundleClass G.left} {a : T ⟶ G} :
    c.pairingKernelIdeal ≤ a.left.ker ↔ a ∈ pairingKernel c T := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  rw [pairingKernelIdeal_def, trivialLocus_le_ker_iff_of_isPullback (lift_id_unit_left_comp_fst G) _
    (pullback_lift_id_unit_mumfordClass G c) (Over.isPullback_whiskerRight a G).flip,
    mem_pairingKernel_iff_pullback_mumfordClass]

/-- The kernel of the pairing of `c` is all of `G` exactly when the Mumford class of `c` is
trivial. -/
@[simp]
theorem pairingKernelIdeal_eq_bot_iff {c : LineBundleClass G.left} :
    c.pairingKernelIdeal = ⊥ ↔ mumfordClass G c = 1 := by
  rw [← le_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 G : G ⟶ G).left,
    pairingKernelIdeal_le_ker_iff, mem_pairingKernel_iff_pullback_mumfordClass, id_whiskerRight,
    Over.id_left, pullback_id]

open scoped CategoryTheory.Obj in
/-- **The kernel of the pairing commutes with base change.** For an arbitrary morphism
`s : S' ⟶ S`, the ideal sheaf of the kernel of the pairing of the pullback of `c` to `G ×_S S'` is
the inverse image of that of `c`. -/
theorem pairingKernelIdeal_pullback_fst {S' : Scheme.{u}} (s : S' ⟶ S)
    (c : LineBundleClass G.left) :
    pairingKernelIdeal (G := (Over.pullback s).obj G)
        (pullback (Limits.pullback.fst G.hom s) c) =
      c.pairingKernelIdeal.comap (Limits.pullback.fst G.hom s) := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have hp := Limits.pullback.condition (f := G.hom) (g := s)
  -- Let `G' = G ×_S S'`. The projection `G' ×_{S'} G' ⟶ G ×_S G`, along which the Mumford class of
  -- `c` pulls back to that of its pullback, is the base change of `G' ⟶ G` along the first
  -- projection.
  have hm := pullback_map_mumfordClass (H := (Over.pullback s).obj G) s _ hp.symm
    (pullback_mapGrp_one_left_fst s (Grp.mk G) (𝟙_ (Over S'))) (pullback_mul_left_fst s) c
  rw [pairingKernelIdeal_def, pairingKernelIdeal_def, ← hm]
  exact (comap_trivialLocus (lift_id_unit_left_comp_fst G) _
    (pullback_lift_id_unit_mumfordClass G c)
    (IsPullback.pullback_map_fst hp.symm (IsPullback.of_hasPullback G.hom s).flip)).symm

variable (c : LineBundleClass G.left)

/-- The closed subscheme of `G` representing the kernel of the pairing of `c`. -/
private noncomputable abbrev pairingKernelOver : Over S :=
  Over.mk (c.pairingKernelIdeal.subschemeι ≫ G.hom)

/-- The inclusion of the closed subscheme representing the kernel of the pairing of `c`. -/
private noncomputable abbrev pairingKernelInclusion : pairingKernelOver c ⟶ G :=
  Over.homMk c.pairingKernelIdeal.subschemeι

private instance : IsClosedImmersion (pairingKernelInclusion c).left :=
  inferInstanceAs (IsClosedImmersion c.pairingKernelIdeal.subschemeι)

/-- The inclusion is itself a point of the kernel of the pairing. -/
private theorem pairingKernelInclusion_mem :
    pairingKernelInclusion c ∈ pairingKernel c (pairingKernelOver c) :=
  pairingKernelIdeal_le_ker_iff.1 c.pairingKernelIdeal.ker_subschemeι.ge

/-- The closed subscheme of the kernel of the pairing is a subgroup scheme, since its points form
subgroups. -/
private theorem exists_grpObj_isMonHom_pairingKernelInclusion :
    ∃ _ : GrpObj (pairingKernelOver c), IsMonHom (pairingKernelInclusion c) := by
  have hi := pairingKernelInclusion_mem c
  -- `pairingKernelInclusion c` is by definition the inclusion of the closed subscheme.
  rw [GroupScheme.exists_grpObj_isMonHom_iff_ker_le,
    show (pairingKernelInclusion c).left.ker = _ from c.pairingKernelIdeal.ker_subschemeι,
    pairingKernelIdeal_le_ker_iff, pairingKernelIdeal_le_ker_iff, pairingKernelIdeal_le_ker_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [MonObj.one_eq_one]
    exact one_mem _
  · rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
    exact mul_mem (comp_mem_pairingKernel hi _) (comp_mem_pairingKernel hi _)
  · rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
    exact inv_mem hi

/-- **The kernel `K(c)` of the pairing of `c` as a closed subgroup scheme** of a proper flat group
scheme `G` with geometrically integral fibres over a locally Noetherian base. Its `T`-points are
the subgroup `pairingKernel c T` (`exists_comp_pairingKernelScheme_arrow_iff`). For the class of a
line bundle `L` on an abelian scheme it is the kernel `K(L)` of the Mumford map `φ_L`. -/
noncomputable def pairingKernelScheme : ClosedSubgroupScheme (Grp.mk G) :=
  letI := (exists_grpObj_isMonHom_pairingKernelInclusion c).choose
  haveI := (exists_grpObj_isMonHom_pairingKernelInclusion c).choose_spec
  haveI : IsClosedImmersion (Grp.ofHom (pairingKernelInclusion c)).hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (pairingKernelInclusion c).left)
  .mk (Grp.ofHom (pairingKernelInclusion c))

/-- The ideal sheaf of the closed subgroup scheme `K(c)` is `pairingKernelIdeal c`. -/
@[simp]
theorem ker_pairingKernelScheme_arrow :
    c.pairingKernelScheme.val.arrow.hom.hom.left.ker = c.pairingKernelIdeal := by
  rw [pairingKernelScheme, ClosedSubgroupScheme.ker_mk_arrow]
  exact c.pairingKernelIdeal.ker_subschemeι

variable {c}

/-- **The points of `K(c)`.** A `T`-point `a` of `G` factors through the closed subgroup scheme
`K(c)` if and only if it lies in the kernel of the pairing of `c`. -/
theorem exists_comp_pairingKernelScheme_arrow_iff {a : T ⟶ G} :
    (∃ b, b ≫ c.pairingKernelScheme.val.arrow.hom.hom = a) ↔ a ∈ pairingKernel c T := by
  rw [← pairingKernelIdeal_le_ker_iff, ← ker_pairingKernelScheme_arrow]
  exact c.pairingKernelScheme.exists_comp_arrow_iff

/-- **`K(c)` is the largest closed subgroup scheme in the kernel of the pairing**: a closed subgroup
scheme `P` of `G` is contained in `K(c)` if and only if its inclusion, as a `P`-point of `G`, lies
in the kernel of the pairing of `c`. -/
theorem le_pairingKernelScheme_iff {P : ClosedSubgroupScheme (Grp.mk G)} :
    P ≤ c.pairingKernelScheme ↔ P.val.arrow.hom.hom ∈ pairingKernel c _ := by
  rw [ClosedSubgroupScheme.le_iff_ker_le, ker_pairingKernelScheme_arrow]
  exact pairingKernelIdeal_le_ker_iff

variable (c)

/-- The inclusion of `K(c)` lies in the kernel of the pairing of `c`. -/
theorem pairingKernelScheme_arrow_mem_pairingKernel :
    c.pairingKernelScheme.val.arrow.hom.hom ∈ pairingKernel c _ :=
  le_pairingKernelScheme_iff.1 le_rfl

/-- `K(c)` is contained in `K(cⁿ)` for every integer `n`. -/
theorem pairingKernelScheme_le_pairingKernelScheme_zpow (n : ℤ) :
    c.pairingKernelScheme ≤ (c ^ n).pairingKernelScheme :=
  le_pairingKernelScheme_iff.2 (pairingKernel_le_pairingKernel_zpow c _ n
    (pairingKernelScheme_arrow_mem_pairingKernel c))

/-- A closed subgroup scheme contained in `K(c)` and in `K(d)` is contained in `K(c * d)`. -/
theorem le_pairingKernelScheme_mul {c d : LineBundleClass G.left}
    {P : ClosedSubgroupScheme (Grp.mk G)} (hc : P ≤ c.pairingKernelScheme)
    (hd : P ≤ d.pairingKernelScheme) : P ≤ (c * d).pairingKernelScheme :=
  le_pairingKernelScheme_iff.2 (inf_le_pairingKernel_mul c d _
    ⟨le_pairingKernelScheme_iff.1 hc, le_pairingKernelScheme_iff.1 hd⟩)

/-- **`K(c)` is all of `G` exactly when the Mumford class of `c` is trivial.** -/
@[simp]
theorem pairingKernelScheme_eq_mk_id_iff {c : LineBundleClass G.left} :
    c.pairingKernelScheme = ClosedSubgroupScheme.mk (𝟙 (Grp.mk G)) ↔ mumfordClass G c = 1 := by
  rw [ClosedSubgroupScheme.eq_iff_ker_eq, ker_pairingKernelScheme_arrow,
    ClosedSubgroupScheme.ker_mk_arrow, ← pairingKernelIdeal_eq_bot_iff]
  exact iff_of_eq (congrArg _ (Scheme.Hom.ker_eq_bot_of_isIso (𝟙 G : G ⟶ G).left))

/-- For the trivial class, `K(c)` is all of `G`. -/
@[simp]
theorem pairingKernelScheme_one :
    (1 : LineBundleClass G.left).pairingKernelScheme = ClosedSubgroupScheme.mk (𝟙 (Grp.mk G)) :=
  pairingKernelScheme_eq_mk_id_iff.2 (map_one _)

/-- For a class pulled back from the base, `K(c)` is all of `G`. -/
@[simp]
theorem pairingKernelScheme_pullback_hom (d : LineBundleClass S) :
    (pullback G.hom d).pairingKernelScheme = ClosedSubgroupScheme.mk (𝟙 (Grp.mk G)) :=
  pairingKernelScheme_eq_mk_id_iff.2 (mumfordClass_pullback_hom G d)

/-- **`G[n]` is contained in `K(cⁿ)`.** For a commutative group scheme `G` and a class `c` with
trivial cube class, the inclusion of the `n`-torsion of `G` factors through `K(cⁿ)`, by a
homomorphism of group schemes. The factorization is unique, the inclusion of `K(cⁿ)` being a
monomorphism. -/
theorem exists_comp_pairingKernelScheme_arrow_eq_torsionι [IsCommMonObj G]
    {c : LineBundleClass G.left} (hc : cubeClass c = 1) (n : ℤ) :
    ∃ j : (torsion (CommGrp.mk G) n).X ⟶ ((c ^ n).pairingKernelScheme.val : Grp (Over S)).X,
      IsMonHom j ∧ j ≫ (c ^ n).pairingKernelScheme.val.arrow.hom.hom =
        torsionι (CommGrp.mk G) n := by
  obtain ⟨j, hj⟩ := exists_comp_pairingKernelScheme_arrow_iff.2
    (mem_pairingKernel_zpow_of_zpow_eq_one hc (torsionι_zpow (CommGrp.mk G) n))
  have : Mono (c ^ n).pairingKernelScheme.val.arrow.hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (j ≫ (c ^ n).pairingKernelScheme.val.arrow.hom.hom) := by
    rw [hj]
    infer_instance
  exact ⟨j, isMonHom_of_comp_mono j (c ^ n).pairingKernelScheme.val.arrow.hom.hom, hj⟩

/-- A class and its inverse have the same `K(c)`. -/
@[simp]
theorem pairingKernelScheme_inv : c⁻¹.pairingKernelScheme = c.pairingKernelScheme :=
  le_antisymm
    (le_pairingKernelScheme_iff.2
      (pairingKernel_inv c _ ▸ pairingKernelScheme_arrow_mem_pairingKernel c⁻¹))
    (le_pairingKernelScheme_iff.2
      ((pairingKernel_inv c _).symm ▸ pairingKernelScheme_arrow_mem_pairingKernel c))

/-- Tensoring with a class pulled back from the base does not change `K(c)`. -/
@[simp]
theorem pairingKernelScheme_mul_pullback_hom (d : LineBundleClass S) :
    (c * pullback G.hom d).pairingKernelScheme = c.pairingKernelScheme :=
  le_antisymm
    (le_pairingKernelScheme_iff.2 (pairingKernel_mul_pullback_hom c d _ ▸
      pairingKernelScheme_arrow_mem_pairingKernel (c * pullback G.hom d)))
    (le_pairingKernelScheme_iff.2 ((pairingKernel_mul_pullback_hom c d _).symm ▸
      pairingKernelScheme_arrow_mem_pairingKernel c))

open scoped CategoryTheory.Obj in
/-- **The points of the base change of `K(c)`.** For an arbitrary morphism `s : S' ⟶ S`, the base
change of `K(c)` represents the kernel of the pairing of the pullback of `c` to `G ×_S S'`: a
`T`-point of `G ×_S S'` factors through it if and only if it lies in that kernel. No finiteness
condition on `S'` is needed; for locally Noetherian `S'` the base change of `K(c)` is the closed
subgroup scheme `K` of the pullback of `c` (`baseChange_pairingKernelScheme`). -/
theorem exists_comp_baseChange_pairingKernelScheme_arrow_iff {S' : Scheme.{u}} (s : S' ⟶ S)
    {T : Over S'} {a : T ⟶ (Over.pullback s).obj G} :
    (∃ b, b ≫ (c.pairingKernelScheme.baseChange s).val.arrow.hom.hom = a) ↔
      a ∈ pairingKernel (pullback (Limits.pullback.fst G.hom s) c) T := by
  have h := (ClosedSubgroupScheme.ker_baseChange_arrow s c.pairingKernelScheme).trans
    (congrArg (Scheme.IdealSheafData.comap · _) (ker_pairingKernelScheme_arrow c))
  refine ((c.pairingKernelScheme.baseChange s).exists_comp_arrow_iff.trans
    (iff_of_eq (congrArg (· ≤ a.left.ker) h))).trans ?_
  rw [mem_pairingKernel_pullback_fst_iff, ← pairingKernelIdeal_le_ker_iff,
    Over.mapPullbackAdj_homEquiv_symm_left, ← Scheme.IdealSheafData.map_ker]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.symm

open scoped CategoryTheory.Obj in
/-- **The closed subgroup scheme `K(c)` commutes with base change** along a morphism `s : S' ⟶ S`
from a locally Noetherian scheme. Over an arbitrary `S'` the ideal sheaf and the points of the base
change are given by `pairingKernelIdeal_pullback_fst` and
`exists_comp_baseChange_pairingKernelScheme_arrow_iff`. -/
theorem baseChange_pairingKernelScheme {S' : Scheme.{u}} [IsLocallyNoetherian S'] (s : S' ⟶ S) :
    c.pairingKernelScheme.baseChange s =
      pairingKernelScheme (G := (Over.pullback s).obj G)
        (pullback (Limits.pullback.fst G.hom s) c) :=
  ClosedSubgroupScheme.eq_iff_ker_eq.2 <|
    (ClosedSubgroupScheme.ker_baseChange_arrow s c.pairingKernelScheme).trans <|
      (congrArg (Scheme.IdealSheafData.comap · _) (ker_pairingKernelScheme_arrow c)).trans <|
        (pairingKernelIdeal_pullback_fst s c).symm.trans (ker_pairingKernelScheme_arrow _).symm

end TauCeti.AlgebraicGeometry.LineBundleClass

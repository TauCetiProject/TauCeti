/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The common kernel of a family of homomorphisms of group schemes

Let `G` be a group scheme over an arbitrary base `S` and let `fᵢ : G ⟶ Hᵢ` be a family of
homomorphisms of group schemes, indexed by an arbitrary type, whose kernel inclusions are closed
immersions. This holds when every `Hᵢ` is separated over `S`, since `ker fᵢ` is then the base
change of the closed unit section of `Hᵢ`
(`TauCeti.GroupScheme.isClosedImmersion_kernel_ι_hom_hom_left` of
`TauCeti/AlgebraicGeometry/GroupScheme/Kernel/Basic.lean`). The intersection of the kernels is the
closed subscheme of `G` cut out by the supremum of the ideal sheaves of the kernels, and it is a
closed subgroup scheme of `G` (`TauCeti.GroupScheme.commonKernel`). Its points with values in any
`Z` over `S` are the points of `G` killed by every `fᵢ`
(`TauCeti.GroupScheme.exists_comp_commonKernelι_iff`), as a group
(`TauCeti.GroupScheme.commonKernelPointsMulEquiv`). This generalizes, from one homomorphism to a
family, the description of the points of a single kernel in `Kernel/Basic.lean`
(`TauCeti.GroupScheme.kernelPointsMulEquiv`, `TauCeti.GroupScheme.kernelLift` and
`TauCeti.GroupScheme.exists_comp_kernel_ι_hom_iff`); for a family with exactly one member the
common kernel is the kernel of that member (`TauCeti.GroupScheme.commonKernelIsoKernel`).

Formation of the common kernel commutes with every base change `T ⟶ S`
(`TauCeti.GroupScheme.commonKernelBaseChangeIso`), as that of a single kernel does
(`TauCeti.GroupScheme.kernelBaseChangeIso`). The common kernel is not constructed as a limit, so
the comparison is obtained from the description of its points instead, by transposing points
along the adjunction `Over.map b ⊣ Over.pullback b`.

For finitely many homomorphisms the common kernel is also the kernel of the homomorphism to the
product, but an infinite intersection of closed subschemes is not a finite limit, and infinite
products of schemes over `S` need not exist. Cutting the subscheme out by the supremum of the
ideal sheaves avoids both: the defining ideal vanishes on a morphism exactly when each of the
ideals does. The group law comes from the closed-subgroup criterion
(`TauCeti.GroupScheme.grpObjOfClosedImmersion`).

The main application is the kernel `A[𝔞]` of a left ideal `𝔞` of a ring acting on a commutative
group scheme `A`, which is the common kernel of the actions of the elements of `𝔞`.

## Main declarations

* `TauCeti.GroupScheme.commonKernel`: the common kernel of a family of homomorphisms, a group
  object of `Over S`, with its inclusion `TauCeti.GroupScheme.commonKernelι` into `G`.
* `TauCeti.GroupScheme.commonKernelLift`: the universal property of the common kernel.
* `TauCeti.GroupScheme.commonKernelPointsMulEquiv`: the points of the common kernel form the
  intersection of the kernels of the induced homomorphisms of point groups.
* `TauCeti.GroupScheme.commonKernelIsoKernel`: the common kernel of a one-member family is the
  kernel of its member.
* `TauCeti.GroupScheme.commonKernelBaseChangeIso`: the base change of the common kernel is the
  common kernel of the base-changed family.

## References

* The group law is the closed-subgroup criterion `TauCeti.GroupScheme.grpObjOfClosedImmersion`
  of `TauCeti/AlgebraicGeometry/GroupScheme/ClosedSubgroup/Criterion.lean`, which applies to any
  closed subscheme and cites its sources; no Cartier, smoothness or finiteness hypothesis is used.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u v

variable {S : Scheme.{u}} {G : Grp (Over S)} {I : Type v} {H : I → Grp (Over S)}

variable (f : ∀ i, G ⟶ H i)

/-- The ideal sheaf of the common kernel of the family `f`: the supremum of the ideal sheaves of
the scheme-theoretic images of the kernel inclusions of its members. When these inclusions are
closed immersions, for instance when every target is separated, it cuts out the common kernel
`TauCeti.GroupScheme.commonKernel` (`TauCeti.GroupScheme.ker_commonKernelι_left`). -/
noncomputable def commonKernelIdeal : G.X.left.IdealSheafData :=
  ⨆ i, (kernel.ι (f i)).hom.hom.left.ker

/-- The ideal of the common kernel is the supremum of the ideal sheaves of the kernel
inclusions. -/
theorem commonKernelIdeal_def :
    commonKernelIdeal f = ⨆ i, (kernel.ι (f i)).hom.hom.left.ker :=
  (rfl)

/-- A point of `G` lies in the intersection of the kernels of the homomorphisms induced by the
members of `f` on points exactly when every member of `f` kills it. -/
theorem mem_iInf_ker_monoidHom_iff {Z : Over S} (x : Z ⟶ G.X) :
    x ∈ ⨅ i, (IsMonHom.monoidHom (f i).hom.hom Z).ker ↔ ∀ i, x ≫ (f i).hom.hom = 1 := by
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, IsMonHom.monoidHom_apply]

variable [∀ i, IsClosedImmersion (kernel.ι (f i)).hom.hom.left]

/-- **The ideal of the common kernel vanishes on a point exactly when every member of the family
kills the point.** -/
theorem commonKernelIdeal_le_ker_iff {Z : Over S} (x : Z ⟶ G.X) :
    commonKernelIdeal f ≤ x.left.ker ↔ ∀ i, x ≫ (f i).hom.hom = 1 := by
  refine iSup_le_iff.trans (forall_congr' fun i ↦ ?_)
  rw [← exists_comp_kernel_ι_hom_iff]
  refine ⟨fun h ↦ ⟨closedImmersionOverLift _ x h, closedImmersionOverLift_comp _ x h⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact Scheme.Hom.le_ker_comp y.left _

/-- The closed subscheme of `G` cut out by the ideal of the common kernel, as an object of
`Over S`. -/
private noncomputable abbrev commonKernelCarrier : Over S :=
  Over.mk ((commonKernelIdeal f).subschemeι ≫ G.X.hom)

/-- The inclusion of the closed subscheme cut out by the ideal of the common kernel. -/
private noncomputable abbrev commonKernelCarrierι : commonKernelCarrier f ⟶ G.X :=
  Over.homMk (commonKernelIdeal f).subschemeι

private instance : IsClosedImmersion (commonKernelCarrierι f).left :=
  inferInstanceAs (IsClosedImmersion (commonKernelIdeal f).subschemeι)

/-- Every member of the family kills the closed subscheme cut out by the ideal of the common
kernel. -/
@[reassoc]
private theorem commonKernelCarrierι_comp (i : I) :
    commonKernelCarrierι f ≫ (f i).hom.hom = 1 :=
  (commonKernelIdeal_le_ker_iff f _).1
    (by simp [Scheme.IdealSheafData.ker_subschemeι]) i

/-- The group law of the common kernel, from the closed-subgroup criterion: every member of the
family kills the unit, products of two points of the common kernel, and inverses of points of the
common kernel. -/
@[instance_reducible]
private noncomputable def commonKernelGrpObj : GrpObj (commonKernelCarrier f) := by
  have hker : (commonKernelCarrierι f).left.ker = commonKernelIdeal f :=
    Scheme.IdealSheafData.ker_subschemeι _
  refine grpObjOfClosedImmersion (commonKernelCarrierι f) ?_ ?_ ?_ <;>
    rw [hker, commonKernelIdeal_le_ker_iff] <;> intro i
  · exact IsMonHom.one_hom (f i).hom.hom
  · -- the product of two points of the carrier is the pointwise product of their images
    rw [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.mul_comp]
    simp [commonKernelCarrierι_comp]
  · rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, GrpObj.inv_comp]
    simp [commonKernelCarrierι_comp]

/-- **The common kernel of a family of homomorphisms of group schemes** `fᵢ : G ⟶ Hᵢ` whose kernel
inclusions are closed immersions, for instance homomorphisms into separated group schemes: the
closed subgroup scheme of `G` cut out by the supremum of the ideal sheaves of the kernels
`ker fᵢ`. -/
noncomputable def commonKernel : Grp (Over S) :=
  letI := commonKernelGrpObj f
  ⟨commonKernelCarrier f⟩

/-- The inclusion of the common kernel of the family `f` into `G`, a morphism of `Over S`. -/
noncomputable def commonKernelι : (commonKernel f).X ⟶ G.X :=
  commonKernelCarrierι f

/-- The inclusion of the common kernel is a closed immersion. -/
instance isClosedImmersion_commonKernelι_left : IsClosedImmersion (commonKernelι f).left :=
  inferInstanceAs (IsClosedImmersion (commonKernelCarrierι f).left)

/-- The inclusion of the common kernel is a homomorphism of group schemes over `S`. -/
instance isMonHom_commonKernelι : IsMonHom (commonKernelι f) :=
  isMonHom_grpObjOfClosedImmersion (commonKernelCarrierι f) _ _ _

/-- The ideal sheaf of the closed immersion of the common kernel is the ideal of the common
kernel. -/
@[simp]
theorem ker_commonKernelι_left : (commonKernelι f).left.ker = commonKernelIdeal f :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- The inclusion of the common kernel is a monomorphism of `Over S`. -/
instance mono_commonKernelι : Mono (commonKernelι f) :=
  Over.mono_of_mono_left _

/-- Every member of the family kills the common kernel. -/
@[reassoc (attr := simp)]
theorem commonKernelι_comp (i : I) : commonKernelι f ≫ (f i).hom.hom = 1 :=
  commonKernelCarrierι_comp f i

variable {f} {Z : Over S}

/-- The point of the common kernel of `f` given by a point `x` of `G` with values in `Z` which is
killed by every member of `f`. -/
noncomputable def commonKernelLift (x : Z ⟶ G.X) (hx : ∀ i, x ≫ (f i).hom.hom = 1) :
    Z ⟶ (commonKernel f).X :=
  closedImmersionOverLift (commonKernelι f) x <| by
    rw [ker_commonKernelι_left]
    exact (commonKernelIdeal_le_ker_iff f x).2 hx

/-- The point `commonKernelLift x hx` of the common kernel maps to `x` in `G`. -/
@[reassoc (attr := simp)]
theorem commonKernelLift_ι (x : Z ⟶ G.X) (hx : ∀ i, x ≫ (f i).hom.hom = 1) :
    commonKernelLift x hx ≫ commonKernelι f = x :=
  closedImmersionOverLift_comp _ _ _

/-- **The points of the common kernel.** A point `x` of `G` with values in `Z` factors through the
common kernel of `f` if and only if every member of `f` kills it. -/
theorem exists_comp_commonKernelι_iff (x : Z ⟶ G.X) :
    (∃ y, y ≫ commonKernelι f = x) ↔ ∀ i, x ≫ (f i).hom.hom = 1 := by
  refine ⟨?_, fun hx ↦ ⟨commonKernelLift x hx, commonKernelLift_ι x hx⟩⟩
  rintro ⟨y, rfl⟩ i
  rw [Category.assoc, commonKernelι_comp, MonObj.comp_one]

/-- A homomorphism into `G` killed by every member of `f` factors through the common kernel as a
homomorphism. -/
instance isMonHom_commonKernelLift [MonObj Z] (x : Z ⟶ G.X) [IsMonHom x]
    (hx : ∀ i, x ≫ (f i).hom.hom = 1) : IsMonHom (commonKernelLift x hx) where
  one_hom := (cancel_mono (commonKernelι f)).1 (by simp)
  mul_hom := (cancel_mono (commonKernelι f)).1 (by simp [IsMonHom.mul_hom])

variable (f Z)

/-- **The points of the common kernel.** The points of the common kernel of `f` with values in
`Z` form the intersection of the kernels of the homomorphisms induced by the members of `f` on the
points with values in `Z`. -/
noncomputable def commonKernelPointsMulEquiv :
    (Z ⟶ (commonKernel f).X) ≃* ↥(⨅ i, (IsMonHom.monoidHom (f i).hom.hom Z).ker) where
  toFun y := ⟨y ≫ commonKernelι f, (mem_iInf_ker_monoidHom_iff f _).2 fun i ↦ by simp⟩
  invFun x := commonKernelLift x.val ((mem_iInf_ker_monoidHom_iff f x.val).1 x.property)
  left_inv y := (cancel_mono (commonKernelι f)).1 (commonKernelLift_ι _ _)
  right_inv x := Subtype.ext (commonKernelLift_ι _ _)
  map_mul' y y' := Subtype.ext (MonObj.mul_comp _ _ _)

/-- A point of the common kernel corresponds to its image in `G`. -/
@[simp]
theorem coe_commonKernelPointsMulEquiv_apply (y : Z ⟶ (commonKernel f).X) :
    (commonKernelPointsMulEquiv f Z y : Z ⟶ G.X) = y ≫ commonKernelι f :=
  (rfl)

/-- The point of the common kernel corresponding to a point `x` of `G` killed by every member of
`f` maps to `x` in `G`. -/
@[simp]
theorem commonKernelPointsMulEquiv_symm_apply_ι
    (x : ↥(⨅ i, (IsMonHom.monoidHom (f i).hom.hom Z).ker)) :
    (commonKernelPointsMulEquiv f Z).symm x ≫ commonKernelι f = x :=
  commonKernelLift_ι x.val ((mem_iInf_ker_monoidHom_iff f x.val).1 x.property)

/-- **The common kernel of homomorphisms out of a commutative group scheme is commutative**: its
group law is the restriction of that of the source. -/
instance isCommMonObj_commonKernel [IsCommMonObj G.X] : IsCommMonObj (commonKernel f).X :=
  isCommMonObj_of_mono (commonKernelι f)

/-! ### Families with one member -/

section Unique

variable [Unique I]

/-- The inclusion of the common kernel of a one-member family, as a homomorphism of group schemes,
is killed by the member of the family. -/
private theorem homMk_commonKernelι_comp_default :
    Grp.homMk (commonKernelι f) ≫ f default = 0 := Grp.hom_ext _ _ <| by
  rw [Grp.comp_hom_hom, Grp.homMk_hom_hom, commonKernelι_comp, Grp.zero_hom, Mon.zero_hom,
    Hom.one_def]

/-- The lift of the common kernel of a one-member family to the kernel of its member commutes with
the inclusions into `G`. -/
@[reassoc]
private theorem kernel_lift_hom_hom_ι :
    (kernel.lift _ _ (homMk_commonKernelι_comp_default f)).hom.hom ≫
      (kernel.ι (f default)).hom.hom = commonKernelι f := by
  rw [← Grp.comp_hom_hom, kernel.lift_ι, Grp.homMk_hom_hom]

omit [∀ i, IsClosedImmersion (kernel.ι (f i)).hom.hom.left] in
/-- The kernel of the member of a one-member family is killed by every member of the family. -/
private theorem kernel_ι_hom_hom_comp (i : I) :
    (kernel.ι (f default)).hom.hom ≫ (f i).hom.hom = 1 := by
  rw [Subsingleton.elim i default]
  exact kernel_ι_comp_hom _

/-- **The common kernel of a one-member family is the kernel of its member**, as group schemes
over `S`. -/
noncomputable def commonKernelIsoKernel : commonKernel f ≅ kernel (f default) where
  hom := kernel.lift _ _ (homMk_commonKernelι_comp_default f)
  inv := Grp.homMk (commonKernelLift _ (kernel_ι_hom_hom_comp f))
  hom_inv_id := Grp.hom_ext _ _ <| (cancel_mono (commonKernelι f)).1 <| by
    simpa [Grp.comp_hom_hom] using kernel_lift_hom_hom_ι f
  inv_hom_id := Grp.hom_ext _ _ <| (cancel_mono (kernel.ι (f default)).hom.hom).1 <| by
    simp [kernel_lift_hom_hom_ι]

/-- The comparison of the common kernel of a one-member family with the kernel of its member
commutes with the inclusions into `G`. -/
@[reassoc (attr := simp)]
theorem commonKernelIsoKernel_hom_hom_hom_ι :
    (commonKernelIsoKernel f).hom.hom.hom ≫ (kernel.ι (f default)).hom.hom = commonKernelι f :=
  kernel_lift_hom_hom_ι f

/-- The inverse comparison of the kernel of the member of a one-member family with the common
kernel commutes with the inclusions into `G`. -/
@[reassoc (attr := simp)]
theorem commonKernelIsoKernel_inv_hom_hom_ι :
    (commonKernelIsoKernel f).inv.hom.hom ≫ commonKernelι f = (kernel.ι (f default)).hom.hom :=
  commonKernelLift_ι _ (kernel_ι_hom_hom_comp f)

end Unique

/-! ### Base change -/

section BaseChange

open scoped CategoryTheory.Obj

variable {T : Scheme.{u}} (b : T ⟶ S)

variable {f} {g : ∀ i, (Over.pullback b).mapGrp.obj G ⟶ (Over.pullback b).mapGrp.obj (H i)}
  (hg : ∀ i, (g i).hom.hom = (Over.pullback b).map (f i).hom.hom)
include hg

/-- The base change of the inclusion of the common kernel of `f` is killed by every member of a
family `g` whose members are the base changes of the members of `f`. -/
private theorem pullback_map_commonKernelι_comp (i : I) :
    (Over.pullback b).map (commonKernelι f) ≫ (g i).hom.hom = 1 := by
  rw [hg]
  -- the composite is not type-correct for `rw [← Functor.map_comp]`: the target
  -- `((Over.pullback b).mapGrp.obj G).X` of the first map is `(Over.pullback b).obj G.X` only by
  -- unfolding `Functor.mapGrp`, so `map_comp` and `map_one` are applied as terms
  refine ((Over.pullback b).map_comp _ _).symm.trans ?_
  rw [commonKernelι_comp]
  exact Functor.map_one _

variable [∀ i, IsClosedImmersion (kernel.ι (g i)).hom.hom.left]

omit [∀ i, IsClosedImmersion (kernel.ι (f i)).hom.hom.left] in
/-- The transpose of the inclusion of the common kernel of a family `g` of base changes of the
members of `f` is killed by every member of `f`. -/
private theorem homEquiv_symm_commonKernelι_comp (i : I) :
    ((Over.mapPullbackAdj b).homEquiv _ G.X).symm (commonKernelι g) ≫ (f i).hom.hom = 1 := by
  refine (Over.comp_pullback_map_eq_one_iff b (f i).hom.hom (commonKernelι g)).1 ?_
  rw [← hg]
  exact commonKernelι_comp g i

/-- The comparison map from the base change of the common kernel of `f` to the common kernel of
the base-changed family `g`. -/
private noncomputable def commonKernelBaseChangeHom :
    (Over.pullback b).obj (commonKernel f).X ⟶ (commonKernel g).X :=
  commonKernelLift _ (pullback_map_commonKernelι_comp b hg)

private theorem commonKernelBaseChangeHom_ι :
    commonKernelBaseChangeHom b hg ≫ commonKernelι g = (Over.pullback b).map (commonKernelι f) :=
  commonKernelLift_ι _ _

/-- The comparison map from the common kernel of `g` to the base change of the common kernel of
`f`: the transpose of the lift of the transpose of the inclusion of the common kernel of `g`. -/
private noncomputable def commonKernelBaseChangeInv :
    (commonKernel g).X ⟶ (Over.pullback b).obj (commonKernel f).X :=
  (Over.mapPullbackAdj b).homEquiv _ _
    (commonKernelLift _ (homEquiv_symm_commonKernelι_comp b hg))

private theorem commonKernelBaseChangeInv_map_ι :
    commonKernelBaseChangeInv b hg ≫ (Over.pullback b).map (commonKernelι f) =
      commonKernelι g := by
  -- as above, `(commonKernel g).X ⟶ (Over.pullback b).obj G.X` and the type of `commonKernelι g`
  -- agree only up to unfolding `Functor.mapGrp`, so `rw [← homEquiv_naturality_right]` and
  -- `rw [Equiv.apply_symm_apply]` find no instance; both are applied as terms
  refine ((Over.mapPullbackAdj b).homEquiv_naturality_right _ _).symm.trans ?_
  rw [commonKernelLift_ι]
  exact Equiv.apply_symm_apply _ _

/-- The comparison of the base change of the common kernel of `f` with the common kernel of the
base-changed family, on underlying objects of `Over T`. -/
private noncomputable def commonKernelBaseChangeCarrierIso :
    (Over.pullback b).obj (commonKernel f).X ≅ (commonKernel g).X where
  hom := commonKernelBaseChangeHom b hg
  inv := commonKernelBaseChangeInv b hg
  -- cancel the inclusions; the target `((Over.pullback b).mapGrp.obj G).X` of `commonKernelι g`
  -- is `(Over.pullback b).obj G.X` only by unfolding `Functor.mapGrp`, which `rw` does not see
  -- through, so the last step of each proof is closed by `exact`
  hom_inv_id := by
    rw [← cancel_mono ((Over.pullback b).map (commonKernelι f)), Category.assoc,
      commonKernelBaseChangeInv_map_ι, Category.id_comp]
    exact commonKernelBaseChangeHom_ι b hg
  inv_hom_id := by
    rw [← cancel_mono (commonKernelι g), Category.assoc, commonKernelBaseChangeHom_ι,
      Category.id_comp]
    exact commonKernelBaseChangeInv_map_ι b hg

private instance : IsMonHom (commonKernelBaseChangeCarrierIso b hg).hom :=
  -- the base change of a homomorphism is a homomorphism for the base-changed group laws
  have : IsMonHom (N := ((Over.pullback b).mapGrp.obj G).X)
      ((Over.pullback b).map (commonKernelι f)) :=
    Functor.map.instIsMonHom (F := Over.pullback b) (f := commonKernelι f)
  isMonHom_commonKernelLift _ (pullback_map_commonKernelι_comp b hg)

/-- **Formation of the common kernel commutes with base change.** For `b : T ⟶ S` and a family
`g` whose members are the base changes of the members of `f`, the canonical isomorphism from the
base change of the common kernel of `f` to the common kernel of `g`. -/
noncomputable def commonKernelBaseChangeIso :
    (Over.pullback b).mapGrp.obj (commonKernel f) ≅ commonKernel g :=
  Grp.mkIso' (commonKernelBaseChangeCarrierIso b hg)

/-- The base-change comparison for common kernels carries the inclusion of the common kernel of
`g` to the base change of the inclusion of the common kernel of `f`. -/
@[reassoc (attr := simp)]
theorem commonKernelBaseChangeIso_hom_hom_hom_ι :
    (commonKernelBaseChangeIso b hg).hom.hom.hom ≫ commonKernelι g =
      (Over.pullback b).map (commonKernelι f) :=
  commonKernelBaseChangeHom_ι b hg

/-- The inverse base-change comparison for common kernels carries the base change of the inclusion
of the common kernel of `f` to the inclusion of the common kernel of `g`. -/
-- the `_assoc` form is not tagged `simp`: `simp` already proves it from this lemma, which the
-- `simpNF` linter checks
@[simp, reassoc]
theorem commonKernelBaseChangeIso_inv_hom_hom_ι :
    (commonKernelBaseChangeIso b hg).inv.hom.hom ≫ (Over.pullback b).map (commonKernelι f) =
      commonKernelι g :=
  commonKernelBaseChangeInv_map_ι b hg

end BaseChange

end TauCeti.GroupScheme

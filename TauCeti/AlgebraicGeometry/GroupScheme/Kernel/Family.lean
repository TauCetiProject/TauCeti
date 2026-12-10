/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic

/-!
# The common kernel of a family of homomorphisms of group schemes

Let `G` be a group scheme over an arbitrary base `S` and let `fᵢ : G ⟶ Hᵢ` be a family of
homomorphisms into separated group schemes, indexed by an arbitrary type. Each kernel `ker fᵢ` is
then a closed subscheme of `G`, being the base change of the closed unit section of `Hᵢ`. Their
intersection is the closed subscheme of `G` cut out by the supremum of the ideal sheaves of the
kernels, and it is a closed subgroup scheme of `G` (`TauCeti.GroupScheme.commonKernel`). Its
points with values in any `Z` over `S` are the points of `G` killed by every `fᵢ`
(`TauCeti.GroupScheme.exists_comp_commonKernelι_iff`), as a group
(`TauCeti.GroupScheme.commonKernelPointsMulEquiv`).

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

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.3, for closed subgroup
  schemes cut out by equations.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u v

variable {S : Scheme.{u}} {G : Grp (Over S)} {I : Type v} {H : I → Grp (Over S)}

variable (f : ∀ i, G ⟶ H i)

/-- The ideal sheaf of the common kernel of the family `f`: the supremum of the ideal sheaves of
the kernels of its members. -/
noncomputable def commonKernelIdeal : G.X.left.IdealSheafData :=
  ⨆ i, (kernel.ι (f i)).hom.hom.left.ker

variable [∀ i, IsSeparated (H i).X.hom]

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
    rw [← CartesianMonoidalCategory.lift_fst_comp_snd_comp, ← Hom.mul_def, MonObj.mul_comp]
    simp only [Category.assoc, commonKernelCarrierι_comp, MonObj.comp_one, mul_one]
  · rw [Category.assoc, GrpObj.inv_hom, commonKernelCarrierι_comp_assoc, ← Hom.inv_def, inv_one]

/-- **The common kernel of a family of homomorphisms of group schemes** `fᵢ : G ⟶ Hᵢ` into
separated group schemes: the closed subgroup scheme of `G` cut out by the supremum of the ideal
sheaves of the kernels `ker fᵢ`. -/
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

/-- Two points of the common kernel agree if their images in `G` do. -/
theorem commonKernel_hom_ext {Z : Over S} {y y' : Z ⟶ (commonKernel f).X}
    (h : y ≫ commonKernelι f = y' ≫ commonKernelι f) : y = y' :=
  (cancel_mono _).1 h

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
  one_hom := commonKernel_hom_ext f (by simp)
  mul_hom := commonKernel_hom_ext f (by simp [IsMonHom.mul_hom])

variable (f Z)

/-- **The points of the common kernel.** The points of the common kernel of `f` with values in
`Z` form the intersection of the kernels of the homomorphisms induced by the members of `f` on the
points with values in `Z`. -/
noncomputable def commonKernelPointsMulEquiv :
    (Z ⟶ (commonKernel f).X) ≃* ↥(⨅ i, (IsMonHom.monoidHom (f i).hom.hom Z).ker) where
  toFun y := ⟨y ≫ commonKernelι f, Subgroup.mem_iInf.2 fun i ↦ by simp⟩
  invFun x := commonKernelLift x.val fun i ↦
    (MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 x.property i) :)
  left_inv y := commonKernel_hom_ext f (commonKernelLift_ι _ _)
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
  commonKernelLift_ι x.val fun i ↦ (MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 x.property i) :)

/-- **The common kernel of homomorphisms out of a commutative group scheme is commutative**: its
group law is the restriction of that of the source. -/
instance isCommMonObj_commonKernel [IsCommMonObj G.X] : IsCommMonObj (commonKernel f).X :=
  (isCommMonObj_iff_isMulCommutative _).2 fun _ ↦ ⟨⟨fun y y' ↦ commonKernel_hom_ext f (by
    simp only [MonObj.mul_comp, mul_comm])⟩⟩

end TauCeti.GroupScheme

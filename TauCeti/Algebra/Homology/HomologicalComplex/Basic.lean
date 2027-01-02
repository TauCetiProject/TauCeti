/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Images

import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Module
import TauCeti.Algebra.Homology.Opposite
import TauCeti.CategoryTheory.Abelian.Images

/-!
# Additional API for homological complexes

This file records additivity of the cycles functor and of opcycles maps
(`HomologicalComplex.opcyclesMap_add`), that components and homology maps of a
finite sum of morphisms of complexes are the sums of those of the summands
(`HomologicalComplex.sum_f`, `HomologicalComplex.homologyMap_sum`), that a cocycle pulls back to a
cocycle along a morphism of complexes (`HomologicalComplex.d_comp_f_comp_eq_zero`), degreewise
recursion for
powers of a complex endomorphism, that the components of an isomorphism of complexes are
mutually inverse in each degree (`HomologicalComplex.hom_inv_id_f`,
`HomologicalComplex.inv_hom_id_f`), more generally that a one-sided inverse of a morphism of
complexes is one in each degree (`HomologicalComplex.f_comp_f_of_comp_eq_id`), that for an
endomorphism `T` of a complex the maps `1 + a T` commute with the differential
(`HomologicalComplex.id_add_zsmul_f_comp_d`) and that, when `T` is an involution, `1 + (-1)^k T` and
`1 + (-1)^l T` compose to zero for `k` and `l` of different parity
(`HomologicalComplex.id_add_neg_one_pow_smul_f_comp_eq_zero`), that families of
morphisms out of or into the terms of a complex absorb the transports between equal degrees
(`HomologicalComplex.XIsoOfEq_hom_comp_family`, `HomologicalComplex.family_comp_XIsoOfEq_hom`),
vanishing of the abelian image of a differential between
unrelated degrees (`HomologicalComplex.isZero_abelianImage_d_of_not_rel`), and the existence of
coproducts of complexes, computed degreewise. It also records the basic properties of the maps
`K.toCycles i j : K.X i ⟶ K.cycles j` induced by the differentials: they kill the cycles in degree
`i`, commute with morphisms of complexes, vanish after a morphism from a complex concentrated in
degree `i`, and are epimorphisms when `i = c.prev j` and the complex is exact in degree `j`;
consequently, a morphism of complexes which is an epimorphism in degree `i = c.prev j` induces an
epimorphism on cycles in degree `j` when its target is exact at `j`
(`HomologicalComplex.epi_cyclesMap_of_exactAt`). In a degree with no
nonzero differential into it, the identification of the homology with the cycles is natural
(`HomologicalComplex.isoHomologyπ_inv_naturality`). A morphism out of `K.X j` killing the
boundaries from degree `c.prev j` descends to the homology in degree `j`
(`HomologicalComplex.descHomology`, `HomologicalComplex.homologyπ_descHomology`). The sequence
`Zᵢ ⟶ Kᵢ ⟶ Zⱼ` of cycles is exact when `j = c.next i`
(`HomologicalComplex.cyclesShortComplex_exact`). A morphism of complexes induces a morphism of these
sequences (`HomologicalComplex.cyclesShortComplexMap`). A functor preserving the left homology in a
degree preserves the cokernel of the boundaries
(`HomologicalComplex.preservesColimit_parallelPair_toCycles`). For adjacent `i` and `j`, the
cycles of a complex exact in degree `j` fit into a short exact sequence `0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Zⱼ ⟶ 0`
(`HomologicalComplex.cyclesShortComplex_shortExact`, written out as
`HomologicalComplex.shortExact_mk_iCycles_toCycles`), which stays short exact when its outer terms
are replaced by isomorphic objects
(`HomologicalComplex.cyclesShortComplex_shortExact_of_iso`), and whose second map `Kᵢ ⟶ Zⱼ` is, in a
balanced category, an isomorphism
when the differential is a monomorphism (`HomologicalComplex.isIso_toCycles_of_mono_d`)
or when `Zᵢ` vanishes (`HomologicalComplex.isIso_toCycles_of_isZero_cycles`). In
particular `K⁰ ⟶ Z¹` is an isomorphism for a cochain complex exact in degrees `0` and `1`
(`CochainComplex.isIso_toCycles_zero_of_exactAt`). A morphism of nonnegative cochain complexes
that is an isomorphism on zero cochains and a monomorphism on one-cochains induces an isomorphism
on zero cohomology (`CochainComplex.isIso_homologyMap_zero_of_mono`). Likewise, when
`i = c.prev j` and `K` is exact in degree `j`, a
monomorphism `A ⟶ Kᵢ` onto the kernel of the differential `Kᵢ ⟶ Kⱼ` gives a short exact sequence
`0 ⟶ A ⟶ Kᵢ ⟶ Zⱼ ⟶ 0` (`HomologicalComplex.shortExact_toCycles`). A morphism of complexes
vanishing in some degree induces zero on homology there
(`HomologicalComplex.homologyMap_eq_zero_of_f_eq_zero`), and two morphisms of complexes agreeing on
the cycles in some degree induce the same map on homology there
(`HomologicalComplex.homologyMap_eq_of_iCycles_comp`), and so do two morphisms of complexes whose
composites with a quasi-isomorphism in that degree do
(`HomologicalComplex.homologyMap_eq_of_homologyMap_comp_eq`). The map `K.opcyclesToCycles i j`
from the opcycles in degree `i` to the cycles in degree `j` vanishes with the differential `K.d i j`
(`HomologicalComplex.opcyclesToCycles_eq_zero_of_d_eq_zero`). Constructing the bundled cycle
sequence requires homology only in the two selected degrees.
The exactness results additionally require homology of the cycle sequence itself.
Dually, the map `K.fromOpcycles i j` from the opcycles in degree `i` to `K.X j` is killed by the
projection onto the opcycles in degree `j` (`HomologicalComplex.fromOpcycles_pOpcycles`), and
when `c.Rel i j`, that is, when the complex shape permits a differential from `i` to `j`, and `K`
is exact in degree `i`, the sequence `0 ⟶ K.opcycles i ⟶ K.X j ⟶ K.opcycles j ⟶ 0` is short exact
(`HomologicalComplex.shortExact_mk_fromOpcycles_pOpcycles`).
In a balanced preadditive category with homology, for instance an abelian category, the map from
the opcycles in degree `i` to the cycles in degree `j` is an isomorphism when `c.Rel i j` and the
complex is exact in both degrees (`HomologicalComplex.isIso_opcyclesToCycles`).
For chain complexes indexed by the natural numbers, the identification of zero chains with
cycles is natural (`ChainComplex.cycles₀Iso_inv_naturality`), and so is the passage from zero
chains to zeroth homology (`ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap`);
the class of a zero cycle is its image in the opcycles
(`ChainComplex.homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv`).
Their homology in degree zero is the cokernel of the first differential
(`ChainComplex.homologyZeroIsoCokernel`).
The isomorphisms `homologyIsoSc'`
are natural (`HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom`), and exactness in a degree
is the vanishing of the homology of the short complex `sc'` there
(`HomologicalComplex.exactAt_iff_isZero_homology_sc'`), so that a morphism of complexes which is an
isomorphism in the degrees around `j` identifies exactness at `j` of its source and target
(`HomologicalComplex.exactAt_iff_of_isIso_f`).
Homology of complexes commutes with a functor preserving zero morphisms and homology
(`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`), the complex-level form of
Mathlib's `CategoryTheory.ShortComplex.homologyFunctorIso`, and natural in the functor
(`CategoryTheory.NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app`).
Stated for the mapped complex, whose
short complex in degree `i` is `(K.sc i).map F` only up to unfolding, it carries the class map of
the mapped complex to the image of the class map
(`CategoryTheory.Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`,
`CategoryTheory.Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app`),
and `ShortComplex.mapCyclesIso` carries the image of the inclusion of cycles to the inclusion of
cycles of the mapped complex (`CategoryTheory.Functor.mapCyclesIso_hom_comp_map_iCycles`,
`CategoryTheory.Functor.mapCyclesIso_inv_comp_iCycles`); so a morphism from a complex mapped along
`F` to one mapped along another such functor acts on cycles as on chains
(`CategoryTheory.Functor.mapCyclesIso_inv_comp_cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles`).
Exactness of a mapped complex in degree `i` reduces to exactness of the mapped short complex
`(K.sc i).map F` (`CategoryTheory.Functor.mapHomologicalComplex_obj_exactAt_iff`).
A faithful functor which preserves homology preserves and reflects acyclicity
(`CategoryTheory.Functor.mapHomologicalComplex_obj_acyclic_iff`).
A functor preserving zero morphisms sends cocycles to cocycles
(`CategoryTheory.Functor.map_comp_mapHomologicalComplex_d`).
A functor preserving zero morphisms and the left homology of the relevant short complexes, whose
images have homology, sends an augmented cochain complex `F ⟶ K⁰ ⟶ K¹ ⟶ ⋯`, exact at `K⁰` and in
positive degrees, to one with the same properties
(`CochainComplex.map_augmentation_comp_d`, `CochainComplex.map_augmentation_exact` and
`CochainComplex.map_exactAt_succ`).
Every morphism between acyclic complexes is a quasi-isomorphism
(`HomologicalComplex.quasiIso_of_acyclic`). A morphism of complexes that is an epimorphism in
degree `c.prev i`, an isomorphism in degree `i` and a monomorphism in degree `c.next i` is a
quasi-isomorphism in degree `i` (`HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono`); for
`ℤ`-indexed cochain complexes, it suffices that the morphism be an isomorphism in degrees `i - 1`,
`i` and `i + 1` (`CochainComplex.quasiIsoAt_of_isIso_f`).

Morphisms out of the homology in a degree are determined by their values on the classes
`K.liftCycles z j _ _ ≫ K.homologyπ i` of cycles
(`HomologicalComplex.homology_hom_ext_liftCycles`), and two cycles which differ by a boundary have
the same class (`HomologicalComplex.liftCycles_homologyπ_eq_of_eq_add`).

The native functorial cycles comparisons commute with cycle inclusions and homology projections.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HomologicalComplex

/-- A nonzero morphism of complexes is nonzero in some degree. -/
lemma exists_f_ne_zero_of_ne_zero {C : Type*} [Category* C] [HasZeroMorphisms C]
    {I : Type*} {c : ComplexShape I} {A B : HomologicalComplex C c} {u : A ⟶ B}
    (hu : u ≠ 0) : ∃ i, u.f i ≠ 0 := by
  by_contra! he
  exact hu (hom_ext _ _ he)

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c} {s : K ⟶ K}

/-- A chain map of complexes in a concrete category with zero morphisms commutes with the
differentials, on elements. -/
theorem Hom.comm_apply {FC : C → C → Type*} {CC : C → Type w}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j : ι) (x : ToType (K.X i)) :
    L.d i j (φ.f i x) = φ.f j (K.d i j x) := by
  rw [← ConcreteCategory.comp_apply, φ.comm, ConcreteCategory.comp_apply]

/-- A cocycle pulls back to a cocycle along a chain map: if `φ ∘ ∂ = 0`, then `φ ∘ f ∘ ∂ = 0`. -/
lemma d_comp_f_comp_eq_zero {K L : HomologicalComplex C c} (f : K ⟶ L) {M : C} {i j : ι}
    {φ : L.X j ⟶ M} (hφ : L.d i j ≫ φ = 0) : K.d i j ≫ f.f j ≫ φ = 0 := by
  rw [← f.comm_assoc, hφ, comp_zero]

/-- Degreewise recursion for the powers of a chain endomorphism. -/
lemma pow_f_succ (m : ℕ) (i : ι) :
    (End.of s ^ (m + 1)).asHom.f i = (End.of s ^ m).asHom.f i ≫ s.f i := by
  rw [pow_succ', End.mul_asHom, comp_f]

/-- A family of morphisms `K.X i ⟶ Z` absorbs a transport between equal degrees of `K`. -/
@[reassoc]
lemma XIsoOfEq_hom_comp_family (K : HomologicalComplex C c) {Z : C} (u : ∀ i, K.X i ⟶ Z)
    {i j : ι} (h : i = j) : (K.XIsoOfEq h).hom ≫ u j = u i := by
  subst h; simp

/-- A family of morphisms `Z ⟶ K.X i` absorbs a transport between equal degrees of `K`. -/
@[reassoc]
lemma family_comp_XIsoOfEq_hom (K : HomologicalComplex C c) {Z : C} (u : ∀ i, Z ⟶ K.X i)
    {i j : ι} (h : i = j) : u i ≫ (K.XIsoOfEq h).hom = u j := by
  subst h; simp

/-- If a composite of morphisms of complexes is the identity, then so is the composite of their
components in every degree. -/
@[reassoc]
lemma f_comp_f_of_comp_eq_id {K L : HomologicalComplex C c} {f : K ⟶ L} {g : L ⟶ K}
    (h : f ≫ g = 𝟙 K) (i : ι) : f.f i ≫ g.f i = 𝟙 _ := by
  rw [← comp_f, h, id_f]

/-- The components in one degree of the hom and the inverse of an isomorphism of complexes
compose to the identity. -/
@[reassoc (attr := simp)]
lemma hom_inv_id_f {K L : HomologicalComplex C c} (e : K ≅ L) (i : ι) :
    e.hom.f i ≫ e.inv.f i = 𝟙 _ :=
  f_comp_f_of_comp_eq_id e.hom_inv_id i

/-- The components in one degree of the inverse and the hom of an isomorphism of complexes
compose to the identity. -/
@[reassoc (attr := simp)]
lemma inv_hom_id_f {K L : HomologicalComplex C c} (e : K ≅ L) (i : ι) :
    e.inv.f i ≫ e.hom.f i = 𝟙 _ :=
  f_comp_f_of_comp_eq_id e.inv_hom_id i

/-- Homological complexes have the coproducts that the underlying category has. They are
computed degreewise. -/
instance hasCoproducts [HasCoproducts.{w} C] : HasCoproducts.{w} (HomologicalComplex C c) :=
  .mk fun _ ↦ inferInstance

/-! ### The maps onto the cycles -/

section Cycles

variable (K) {L : HomologicalComplex C c}

/-- The map from the cycles in degree `i` to the cycles in degree `j` induced by the differential
vanishes. -/
@[reassoc]
lemma iCycles_toCycles (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    K.iCycles i ≫ K.toCycles i j = 0 := by
  rw [← cancel_mono (K.iCycles j), Category.assoc, toCycles_i, iCycles_d, zero_comp]

/-- Lifting the inclusion of the cycles to the cycles gives the identity. This specialises a
statement about the class `K.liftCycles z j _ _ ≫ K.homologyπ i` of a cycle `z` to the universal
cycle `z = K.iCycles i`. -/
@[simp]
lemma liftCycles_iCycles (i j : ι) [K.HasHomology i] (hj : c.next i = j) :
    K.liftCycles (K.iCycles i) j hj (by simp) = 𝟙 _ := by
  rw [← cancel_mono (K.iCycles i)]
  simp

variable {K} in
/-- The lift of a morphism to the cycles does not depend on how the next degree is written. -/
lemma liftCycles_eq_liftCycles {i j j' : ι} [K.HasHomology i] {A : C} {z z' : A ⟶ K.X i}
    (hz : z = z') (hj : c.next i = j) (hj' : c.next i = j') (h : z ≫ K.d i j = 0) :
    K.liftCycles z j hj h = K.liftCycles z' j' hj' (by rwa [← hz, ← hj', hj]) := by
  simp [← cancel_mono (K.iCycles i), hz]

variable {K} in
/-- Morphisms out of the homology in degree `i` agree if they agree on the class of every cycle. -/
lemma homology_hom_ext_liftCycles {i j : ι} [K.HasHomology i] (hj : c.next i = j) {A : C}
    {f g : K.homology i ⟶ A}
    (h : ∀ (z : K.cycles i ⟶ K.X i) (hz : z ≫ K.d i j = 0),
      K.liftCycles z j hj hz ≫ K.homologyπ i ≫ f = K.liftCycles z j hj hz ≫ K.homologyπ i ≫ g) :
    f = g := by
  rw [← cancel_epi (K.homologyπ i)]
  simpa using h (K.iCycles i) (by simp)

/-- The kernel of the corestricted differential `Kᵢ ⟶ Zⱼ` is the cycles in degree `i`,
when `j` is the next degree. -/
noncomputable def kernelToCyclesIso (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [HasKernel (K.toCycles i j)] (hij : c.next i = j) :
    kernel (K.toCycles i j) ≅ K.cycles i :=
  (kernelIsKernel _).conePointUniqueUpToIso
    (isKernelOfComp (K.iCycles j) (K.d i j) (K.cyclesIsKernel i j hij)
      (K.iCycles_toCycles i j) (K.toCycles_i i j))

/-- The identification of the kernel of the corestricted differential with cycles respects the
inclusion into the term of the complex. -/
@[reassoc (attr := simp)]
lemma kernelToCyclesIso_hom_iCycles (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [HasKernel (K.toCycles i j)] (hij : c.next i = j) :
    (K.kernelToCyclesIso i j hij).hom ≫ K.iCycles i = kernel.ι (K.toCycles i j) := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The map from the opcycles in degree `i` to `K.X j`, followed by the projection onto the
opcycles in degree `j`, vanishes. -/
@[reassoc (attr := simp)]
lemma fromOpcycles_pOpcycles (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    K.fromOpcycles i j ≫ K.pOpcycles j = 0 := by
  rw [← cancel_epi (K.pOpcycles i), K.p_fromOpcycles_assoc, K.d_pOpcycles, comp_zero]

/-- The short complex `Zᵢ(K) ⟶ Kᵢ ⟶ Zⱼ(K)` cut out of a homological complex. Its
second map is the differential with codomain restricted to the cycles in degree `j`. -/
noncomputable def cyclesShortComplex (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (K.toCycles i j) (K.iCycles_toCycles i j)

/-- The cycle sequence is formed by the inclusion of cycles and the corestricted differential. -/
lemma cyclesShortComplex_def (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    K.cyclesShortComplex i j =
      ShortComplex.mk (K.iCycles i) (K.toCycles i j) (K.iCycles_toCycles i j) := (rfl)

@[simp]
lemma cyclesShortComplex_X₁ (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).X₁ = K.cycles i := (rfl)

@[simp]
lemma cyclesShortComplex_X₂ (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).X₂ = K.X i := (rfl)

@[simp]
lemma cyclesShortComplex_X₃ (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).X₃ = K.cycles j := (rfl)

/-- The first map of the cycle sequence is the inclusion of cycles, transported along the
object equalities `cyclesShortComplex_X₁` and `cyclesShortComplex_X₂`. -/
@[simp]
lemma cyclesShortComplex_f (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).f = eqToHom (K.cyclesShortComplex_X₁ i j) ≫ K.iCycles i ≫
      eqToHom (K.cyclesShortComplex_X₂ i j).symm :=
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- The second map of the cycle sequence is the corestricted differential, transported along the
object equalities `cyclesShortComplex_X₂` and `cyclesShortComplex_X₃`. -/
@[simp]
lemma cyclesShortComplex_g (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    (K.cyclesShortComplex i j).g = eqToHom (K.cyclesShortComplex_X₂ i j) ≫ K.toCycles i j ≫
      eqToHom (K.cyclesShortComplex_X₃ i j).symm :=
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- A morphism out of `K.X j` that kills the boundaries from degree `i = c.prev j` descends to the
homology in degree `j`. This is the analogue for complexes of `ShortComplex.descHomology`. -/
noncomputable def descHomology {M : C} {j : ι} [K.HasHomology j] (f : K.X j ⟶ M) (i : ι)
    (hi : c.prev j = i) (hf : K.d i j ≫ f = 0) : K.homology j ⟶ M :=
  K.homologyι j ≫ K.descOpcycles f i hi hf

/-- The morphism induced on homology by `f` sends the class of a cycle to its image under `f`. -/
@[reassoc (attr := simp)]
lemma homologyπ_descHomology {M : C} {j : ι} [K.HasHomology j] (f : K.X j ⟶ M) (i : ι)
    (hi : c.prev j = i) (hf : K.d i j ≫ f = 0) :
    K.homologyπ j ≫ K.descHomology f i hi hf = K.iCycles j ≫ f := by
  simp [descHomology]

variable {K}

/-- The maps to the cycles induced by the differentials commute with morphisms of complexes. -/
@[reassoc]
lemma toCycles_cyclesMap (φ : K ⟶ L) (i j : ι) [K.HasHomology j] [L.HasHomology j] :
    K.toCycles i j ≫ cyclesMap φ j = φ.f i ≫ L.toCycles i j :=
  (cancel_mono (L.iCycles j)).1 <| by simp

/-- In a degree `j` with no nonzero differential into it, the identifications
`K.isoHomologyπ i j` of the homology with the cycles commute with the maps induced by a morphism of
complexes. -/
@[reassoc]
lemma isoHomologyπ_inv_naturality (φ : K ⟶ L) (i j : ι) (hi : c.prev j = i) (hK : K.d i j = 0)
    (hL : L.d i j = 0) [K.HasHomology j] [L.HasHomology j] :
    homologyMap φ j ≫ (L.isoHomologyπ i j hi hL).inv =
      (K.isoHomologyπ i j hi hK).inv ≫ cyclesMap φ j := by
  rw [← cancel_epi (K.isoHomologyπ i j hi hK).hom]
  simp

variable [HasZeroObject C] [DecidableEq ι] {i : ι} {X : C}

/-- A morphism from a complex concentrated in degree `i` vanishes after the differential out of
degree `i`. -/
@[reassoc]
lemma single_f_d (g : (single C c i).obj X ⟶ L) (j : ι) : g.f i ≫ L.d i j = 0 := by
  rw [g.comm i j, single_obj_d, zero_comp]

/-- A morphism from a complex concentrated in degree `i` vanishes after the map to the cycles in
degree `j`. -/
@[reassoc]
lemma single_f_toCycles (g : (single C c i).obj X ⟶ L) (j : ι) [L.HasHomology j] :
    g.f i ≫ L.toCycles i j = 0 := by
  rw [← cancel_mono (L.iCycles j), Category.assoc, toCycles_i, single_f_d, zero_comp]

end Cycles

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c}

section Map

variable {L M : HomologicalComplex C c} (φ : K ⟶ L) (ψ : L ⟶ M) (i j : ι)
  [K.HasHomology i] [K.HasHomology j] [L.HasHomology i] [L.HasHomology j]
  [M.HasHomology i] [M.HasHomology j]

/-- The morphism from `Zᵢ(K) ⟶ Kᵢ ⟶ Zⱼ(K)` to `Zᵢ(L) ⟶ Lᵢ ⟶ Zⱼ(L)` induced by a morphism of
complexes `φ : K ⟶ L`: it is `φ` in degree `i` on the middle terms, and the maps induced by `φ` on
cycles on the outer terms.

By `HomologicalComplex.cyclesShortComplex_def`, the two short complexes are
`K.cyclesShortComplex i j` and `L.cyclesShortComplex i j`. They are written out here, as in
`HomologicalComplex.shortExact_mk_iCycles_toCycles`, so that their terms are the cycles and the
terms of `K` and `L` themselves. -/
noncomputable def cyclesShortComplexMap :
    ShortComplex.mk (K.iCycles i) (K.toCycles i j) (K.iCycles_toCycles i j) ⟶
      ShortComplex.mk (L.iCycles i) (L.toCycles i j) (L.iCycles_toCycles i j) where
  τ₁ := cyclesMap φ i
  τ₂ := φ.f i
  τ₃ := cyclesMap φ j
  comm₁₂ := cyclesMap_i φ i
  comm₂₃ := (toCycles_cyclesMap φ i j).symm

/-- On the first terms, the induced morphism is the map on the cycles in degree `i`. -/
@[simp]
lemma cyclesShortComplexMap_τ₁ : (cyclesShortComplexMap φ i j).τ₁ = cyclesMap φ i := (rfl)

/-- On the middle terms, the induced morphism is the given morphism in degree `i`. -/
@[simp]
lemma cyclesShortComplexMap_τ₂ : (cyclesShortComplexMap φ i j).τ₂ = φ.f i := (rfl)

/-- On the last terms, the induced morphism is the map on the cycles in degree `j`. -/
@[simp]
lemma cyclesShortComplexMap_τ₃ : (cyclesShortComplexMap φ i j).τ₃ = cyclesMap φ j := (rfl)

variable (K) in
/-- The identity induces the identity. -/
@[simp]
lemma cyclesShortComplexMap_id : cyclesShortComplexMap (𝟙 K) i j = 𝟙 _ := by
  ext <;> simp

/-- A composite induces the composite of the induced morphisms. -/
@[simp, reassoc]
lemma cyclesShortComplexMap_comp :
    cyclesShortComplexMap (φ ≫ ψ) i j =
      cyclesShortComplexMap φ i j ≫ cyclesShortComplexMap ψ i j := by
  ext <;> simp [cyclesMap_comp]

end Map

variable (K) in
/-- The sequence `Zᵢ ⟶ Kᵢ ⟶ Zⱼ` of the cycles of a complex `K` is exact when `j` is the degree
following `i`: the cycles in degree `i` are the kernel of the differential. -/
lemma cyclesShortComplex_exact (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [hH : (K.cyclesShortComplex i j).HasHomology] (hij : c.next i = j) :
    (K.cyclesShortComplex i j).Exact := by
  rw [cyclesShortComplex_def] at hH ⊢
  let S := ShortComplex.mk _ _ (K.iCycles_toCycles i j)
  have hS := isKernelOfComp (K.iCycles j) (K.d i j) (K.cyclesIsKernel i j hij)
    (K.iCycles_toCycles i j) (K.toCycles_i i j)
  rw [S.exact_iff_iCycles_pOpcycles_zero]
  have h : hS.lift (KernelFork.ofι S.iCycles S.iCycles_g) ≫ S.f = S.iCycles :=
    Fork.IsLimit.lift_ι _
  rw [← h, Category.assoc, S.f_pOpcycles, comp_zero]

/-- A morphism killed by the differential `Kᵢ ⟶ Kⱼ` is killed by its corestriction to the
cycles in degree `j`. -/
lemma comp_toCycles_eq_zero {A : C} {i : ι} (j : ι) [K.HasHomology j] (a : A ⟶ K.X i)
    (ha : a ≫ K.d i j = 0) : a ≫ K.toCycles i j = 0 := by
  rw [← cancel_mono (K.iCycles j), Category.assoc, K.toCycles_i, ha, zero_comp]

/-- The corestriction `Kᵢ ⟶ Zⱼ` of the differential has the same kernel as the differential
`Kᵢ ⟶ Kⱼ`: if `A ⟶ Kᵢ ⟶ Kⱼ` is exact, then so is `A ⟶ Kᵢ ⟶ Zⱼ`. -/
lemma exact_toCycles {A : C} {i : ι} (j : ι) [K.HasHomology j] (a : A ⟶ K.X i)
    (ha : a ≫ K.d i j = 0) (hex : (ShortComplex.mk a (K.d i j) ha).Exact) :
    (ShortComplex.mk a (K.toCycles i j) (comp_toCycles_eq_zero j a ha)).Exact :=
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk a (K.toCycles i j) (comp_toCycles_eq_zero j a ha))
    (S₂ := ShortComplex.mk a (K.d i j) ha)
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := K.iCycles j }).2 hex

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c}

/-- Cycles that differ by a boundary have the same class, whichever way the next degree is
written. -/
@[reassoc]
lemma liftCycles_homologyπ_eq_of_eq_add {i j j' l : ι} [K.HasHomology i] {A : C}
    {z z' : A ⟶ K.X i} (x : A ⟶ K.X l) (hx : z = z' + x ≫ K.d l i) (hj : c.next i = j)
    (hj' : c.next i = j') (h : z ≫ K.d i j = 0) (h' : z' ≫ K.d i j' = 0) :
    K.liftCycles z j hj h ≫ K.homologyπ i = K.liftCycles z' j' hj' h' ≫ K.homologyπ i := by
  have hz : K.liftCycles z j hj h =
      K.liftCycles z' j' hj' h' + K.liftCycles (x ≫ K.d l i) j hj (by simp) := by
    simp [← cancel_mono (K.iCycles i), hx]
  rw [hz, Preadditive.add_comp, K.liftCycles_homologyπ_eq_zero_of_boundary _ j hj x rfl, add_zero]

/-- For an endomorphism `T` of a complex and an integer `a`, the endomorphisms `1 + a T` of its
terms commute with the differential. -/
@[reassoc]
lemma id_add_zsmul_f_comp_d (T : K ⟶ K) (a : ℤ) (i j : ι) :
    (𝟙 _ + a • T.f i) ≫ K.d i j = K.d i j ≫ (𝟙 _ + a • T.f j) := by
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- For an involution `T` of a complex and exponents `k` and `l` of different parity, `1 + (-1)^k T`
and `1 + (-1)^l T` compose to `1 - T² = 0`. For `k` and `l` consecutive, these are consecutive
differentials of the standard free resolution of `ℤ` over `ℤ[C₂]`, acting on the complex. -/
@[reassoc]
lemma id_add_neg_one_pow_smul_f_comp_eq_zero {T : K ⟶ K} (hT : T ≫ T = 𝟙 K) {k l : ℕ}
    (h : Odd (k + l)) (i : ι) :
    (𝟙 _ + (-1 : ℤ) ^ k • T.f i) ≫ (𝟙 _ + (-1 : ℤ) ^ l • T.f i) = 0 := by
  have hkl : (-1 : ℤ) ^ k * (-1) ^ l = -1 := by rw [← pow_add, h.neg_one_pow]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.comp_id, Category.id_comp,
    Linear.smul_comp, Linear.comp_smul, f_comp_f_of_comp_eq_id hT i]
  match_scalars <;> rcases neg_one_pow_eq_or ℤ k with h | h <;> simp_all

/-- In a complex exact in degree `j`, the map onto the cycles in degree `j` from the preceding
degree is an epimorphism. -/
lemma epi_toCycles_of_exactAt {i j : ι} [K.HasHomology j]
    (h : K.ExactAt j) (hij : c.prev j = i) :
    Epi (K.toCycles i j) := by
  rw [exactAt_iff' _ i j (c.next j) hij rfl] at h
  have := h.hasHomology
  rw [← epi_comp_iff_of_isIso _ (K.cyclesIsoSc' i j (c.next j) hij rfl).hom,
    K.toCycles_cyclesIsoSc'_hom]
  exact h.epi_toCycles

/-- A morphism of complexes which is an epimorphism in degree `i = c.prev j` induces an
epimorphism on the cycles in degree `j` when its target is exact at `j`. -/
lemma epi_cyclesMap_of_exactAt {L : HomologicalComplex C c} (φ : K ⟶ L) {i j : ι}
    [K.HasHomology j] [L.HasHomology j] (hij : c.prev j = i) [Epi (φ.f i)] (hL : L.ExactAt j) :
    Epi (cyclesMap φ j) := by
  have := epi_toCycles_of_exactAt hL hij
  refine epi_of_epi_fac (f := K.toCycles i j) (h := φ.f i ≫ L.toCycles i j) ?_
  simp [← cancel_mono (L.iCycles j)]

/-- The cycle sequence `Zᵢ(K) ⟶ Kᵢ ⟶ Zⱼ(K)` is short exact when `i` and `j` are adjacent
and `K` is exact in degree `j`. -/
lemma cyclesShortComplex_shortExact (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [(K.cyclesShortComplex i j).HasHomology]
    (hij : c.Rel i j) (hK : K.ExactAt j) : (K.cyclesShortComplex i j).ShortExact := by
  have hE := K.cyclesShortComplex_exact i j (c.next_eq' hij)
  rw [cyclesShortComplex_def] at hE ⊢
  exact ShortComplex.ShortExact.mk' hE
    inferInstance (epi_toCycles_of_exactAt hK (c.prev_eq' hij))

/-- `HomologicalComplex.cyclesShortComplex_shortExact` with the short complex written out as
`ShortComplex.mk (K.iCycles i) (K.toCycles i j) _`, so that its terms are the cycles and the term
of `K` themselves. -/
lemma shortExact_mk_iCycles_toCycles (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [(K.cyclesShortComplex i j).HasHomology] (hij : c.Rel i j) (hK : K.ExactAt j) :
    (ShortComplex.mk (K.iCycles i) (K.toCycles i j) (K.iCycles_toCycles i j)).ShortExact := by
  have := K.cyclesShortComplex_shortExact i j hij hK
  rwa [cyclesShortComplex_def] at this

/-- Let `c.Rel i j`, that is, let the complex shape permit a differential from `i` to `j`. If `K`
is exact in degree `i`, its opcycles fit into a short exact sequence
`0 ⟶ K.opcycles i ⟶ K.X j ⟶ K.opcycles j ⟶ 0`. This is the dual of
`HomologicalComplex.shortExact_mk_iCycles_toCycles`. -/
lemma shortExact_mk_fromOpcycles_pOpcycles (i j : ι) [K.HasHomology i] [K.HasHomology j]
    [(ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j)
      (K.fromOpcycles_pOpcycles i j)).HasHomology] (hij : c.Rel i j) (hK : K.ExactAt i) :
    (ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j)
      (K.fromOpcycles_pOpcycles i j)).ShortExact := by
  let S := ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j) (K.fromOpcycles_pOpcycles i j)
  let e : S.op ≅ K.op.cyclesShortComplex j i :=
    ShortComplex.isoMk (K.cyclesOpIso j).symm (Iso.refl _) (K.cyclesOpIso i).symm
      ((K.cyclesOpIso_inv_op_iCycles j).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (K.fromOpcycles_op_cyclesOpIso_inv i j).symm)
  have := ShortComplex.hasHomology_of_iso e
  exact (ShortComplex.shortExact_of_iso e.symm
    (K.op.cyclesShortComplex_shortExact j i hij hK.op)).unop

/-- Let `K` be a complex exact in degree `j`, and let `i` be the preceding degree. If the
differential `Kᵢ ⟶ Kⱼ` is a monomorphism, the map `Kᵢ ⟶ Zⱼ` it induces is an isomorphism. -/
lemma isIso_toCycles_of_mono_d [Balanced C] {i j : ι}
    [K.HasHomology j] (hK : K.ExactAt j) (hij : c.prev j = i) [Mono (K.d i j)] :
    IsIso (K.toCycles i j) :=
  have := epi_toCycles_of_exactAt hK hij
  have := mono_of_mono_fac (K.toCycles_i i j)
  isIso_of_mono_of_epi _

/-- The map `Kᵢ ⟶ Zⱼ(K)` onto the cycles is an isomorphism when `i` and `j` are adjacent, `K` is
exact in degree `j` and the cycles of `K` in degree `i` vanish. -/
lemma isIso_toCycles_of_isZero_cycles [Balanced C] {i j : ι} [K.HasHomology i] [K.HasHomology j]
    (hij : c.Rel i j) (hK : K.ExactAt j) (hZ : IsZero (K.cycles i)) :
    IsIso (K.toCycles i j) := by
  have := Preadditive.mono_of_isZero_kernel' _ (K.cyclesIsKernel i j (c.next_eq' hij)) hZ
  exact isIso_toCycles_of_mono_d hK (c.prev_eq' hij)

/-- The cycle sequence `Zᵢ(K) ⟶ Kᵢ ⟶ Zⱼ(K)`, with its outer terms replaced along isomorphisms
`X ≅ Zᵢ(K)` and `Zⱼ(K) ≅ Y`, is short exact when `i` and `j` are adjacent and `K` is exact in
degree `j`. -/
lemma cyclesShortComplex_shortExact_of_iso {i j : ι} [K.HasHomology i] [K.HasHomology j]
    [(K.cyclesShortComplex i j).HasHomology] (hij : c.Rel i j) (hK : K.ExactAt j) {X Y : C}
    (e : X ≅ K.cycles i) (e' : K.cycles j ≅ Y) :
    (ShortComplex.mk (e.hom ≫ K.iCycles i) (K.toCycles i j ≫ e'.hom)
      (by simp [iCycles_toCycles_assoc])).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.isoMk e.symm (Iso.refl (K.X i)) e') <|
    K.cyclesShortComplex_def i j ▸ K.cyclesShortComplex_shortExact i j hij hK

/-- A monomorphism `A ⟶ Kᵢ` onto the kernel of the differential `Kᵢ ⟶ Kⱼ` fits into a short exact
sequence `0 ⟶ A ⟶ Kᵢ ⟶ Zⱼ ⟶ 0` when `i` precedes `j` and `K` is exact in degree `j`. -/
lemma shortExact_toCycles {A : C} {i j : ι} [K.HasHomology j] (a : A ⟶ K.X i) [Mono a]
    (ha : a ≫ K.d i j = 0) (hex : (ShortComplex.mk a (K.d i j) ha).Exact)
    (hij : c.prev j = i) (hK : K.ExactAt j) :
    (ShortComplex.mk a (K.toCycles i j) (comp_toCycles_eq_zero j a ha)).ShortExact :=
  have := epi_toCycles_of_exactAt hK hij
  { exact := exact_toCycles j a ha hex }

end HomologicalComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Balanced C] (K : CochainComplex C ℕ)
  [K.HasHomology 0] [K.HasHomology 1]

/-- The map `K⁰ ⟶ Z¹(K)` onto the cycles in degree `1` is an isomorphism when `K` is exact in
degrees `0` and `1`, since the cycles `Z⁰(K) ≅ H⁰(K)` then vanish. -/
lemma isIso_toCycles_zero_of_exactAt (h₀ : K.ExactAt 0) (h₁ : K.ExactAt 1) :
    IsIso (K.toCycles 0 1) :=
  K.isIso_toCycles_of_isZero_cycles (by simp) h₁
    (((K.exactAt_iff_isZero_homology 0).1 h₀).of_iso K.isoHomologyπ₀)

/-- A morphism of nonnegative cochain complexes that is an isomorphism in degree zero and a
monomorphism in degree one induces an isomorphism on zeroth cohomology. -/
lemma isIso_homologyMap_zero_of_mono {D : Type*} [Category* D] [HasZeroMorphisms D]
    {K L : CochainComplex D ℕ} (f : K ⟶ L) [K.HasHomology 0] [L.HasHomology 0] [IsIso (f.f 0)]
    [Mono (f.f 1)] :
    IsIso (HomologicalComplex.homologyMap f 0) := by
  -- Complex homology is defined as homology of the three-term short complex at this degree.
  change IsIso (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor _ _ 0).map f))
  apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
  · -- The first component is evaluated at `prev 0`, which is zero for the nonnegative shape.
    change Epi (f.f ((ComplexShape.up ℕ).prev 0))
    have hp : (ComplexShape.up ℕ).prev 0 = 0 :=
      (ComplexShape.up ℕ).prev_eq_self' 0 (by simp)
    rw [hp]
    infer_instance
  · -- The middle short-complex component is the map on zero cochains by definition.
    change IsIso (f.f 0)
    infer_instance
  · -- The last component is evaluated at `next 0`, which is one for the nonnegative shape.
    change Mono (f.f ((ComplexShape.up ℕ).next 0))
    rw [CochainComplex.next]
    infer_instance

end CochainComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A morphism of complexes that vanishes in degree `i` induces zero on homology in degree `i`. -/
lemma homologyMap_eq_zero_of_f_eq_zero (φ : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i]
    (h : φ.f i = 0) : homologyMap φ i = 0 := by
  have hc : cyclesMap φ i = 0 := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i, h, comp_zero, zero_comp]
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, hc, zero_comp, comp_zero]

/-- Two morphisms of complexes that agree on the cycles in degree `i` induce the same map on
homology in degree `i`. -/
lemma homologyMap_eq_of_iCycles_comp {f g : K ⟶ L} {i : ι} [K.HasHomology i] [L.HasHomology i]
    (h : K.iCycles i ≫ f.f i = K.iCycles i ≫ g.f i) : homologyMap f i = homologyMap g i := by
  have hc : cyclesMap f i = cyclesMap g i := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i, cyclesMap_i, h]
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, homologyπ_naturality, hc]

/-- Two morphisms of complexes induce the same map on homology in degree `i` once they do after
composition with a morphism of complexes that is a quasi-isomorphism in degree `i`. -/
lemma homologyMap_eq_of_homologyMap_comp_eq {M : HomologicalComplex C c} {f f' : K ⟶ L}
    (e : L ⟶ M) {i : ι} [K.HasHomology i] [L.HasHomology i] [M.HasHomology i] [he : QuasiIsoAt e i]
    (h : homologyMap (f ≫ e) i = homologyMap (f' ≫ e) i) : homologyMap f i = homologyMap f' i := by
  simpa only [homologyMap_comp, cancel_mono] using h

/-- If the differential `K.d i j` vanishes, so does the map `K.opcyclesToCycles i j` it induces
from the opcycles in degree `i` to the cycles in degree `j`. -/
lemma opcyclesToCycles_eq_zero_of_d_eq_zero (K : HomologicalComplex C c) {i j : ι}
    [K.HasHomology i] [K.HasHomology j] (h : K.d i j = 0) : K.opcyclesToCycles i j = 0 := by
  rw [← cancel_epi (K.pOpcycles i), ← cancel_mono (K.iCycles j), Category.assoc,
    pOpcycles_opcyclesToCycles_iCycles, h, comp_zero, zero_comp]

/-- The abelian image of a differential between unrelated degrees is a zero object. -/
lemma isZero_abelianImage_d_of_not_rel (K : HomologicalComplex C c) {i j : ι}
    [HasCokernel (K.d i j)] [HasKernel (cokernel.π (K.d i j))]
    (h : ¬ c.Rel i j) : IsZero (Abelian.image (K.d i j)) :=
  TauCeti.Abelian.isZero_abelianImage_of_eq_zero (K.shape _ _ h)

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C] [Balanced C]
  {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- If a complex is exact in degrees `i` and `j`, with `c.Rel i j`, the map from the opcycles in
degree `i` to the cycles in degree `j` is an isomorphism, by the exact sequence
`Hⁱ ⟶ opcyclesⁱ ⟶ Zʲ ⟶ Hʲ`. -/
lemma isIso_opcyclesToCycles {i j : ι} (hij : c.Rel i j) (hi : K.ExactAt i) (hj : K.ExactAt j) :
    IsIso (K.opcyclesToCycles i j) := by
  have h := HomologySequence.composableArrows₃_exact K i j hij
  have : Mono (K.opcyclesToCycles i j) :=
    (h.exact 0).mono_g (hi.isZero_homology.eq_of_src _ _)
  have : Epi (K.opcyclesToCycles i j) :=
    (h.exact 1).epi_f (hj.isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- Taking cycles is additive on morphisms of complexes. -/
@[simp]
lemma cyclesMap_add (f g : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    cyclesMap (f + g) i = cyclesMap f i + cyclesMap g i := by
  apply (cancel_mono (L.iCycles i)).1
  simp only [Preadditive.add_comp, cyclesMap_i, add_f_apply, Preadditive.comp_add]

/-- Taking opcycles is additive on morphisms of complexes. -/
@[simp]
lemma opcyclesMap_add (f g : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    opcyclesMap (f + g) i = opcyclesMap f i + opcyclesMap g i := by
  simp [← cancel_epi (K.pOpcycles i)]

instance cyclesFunctor_additive [CategoryWithHomology C] (i : ι) :
    (cyclesFunctor C c i).Additive where
  map_add := by
    intro X Y f g
    -- `cyclesFunctor` is opaque, so expose its defining map before applying the map-level API.
    change cyclesMap (f + g) i = cyclesMap f i + cyclesMap g i
    exact cyclesMap_add f g i

/-- The components of a finite sum of morphisms of complexes are the sums of the components. -/
@[simp]
lemma sum_f {κ : Type*} (s : Finset κ) (φ : κ → (K ⟶ L)) (i : ι) :
    (∑ a ∈ s, φ a).f i = ∑ a ∈ s, (φ a).f i :=
  map_sum (Hom.fAddMonoidHom i) φ s

/-- Taking homology commutes with finite sums of morphisms of complexes. -/
@[simp]
lemma homologyMap_sum {κ : Type*} (s : Finset κ) (φ : κ → (K ⟶ L)) (i : ι) [K.HasHomology i]
    [L.HasHomology i] :
    homologyMap (∑ a ∈ s, φ a) i = ∑ a ∈ s, homologyMap (φ a) i :=
  map_sum (AddMonoidHom.mk' (fun ψ : K ⟶ L ↦ homologyMap ψ i) fun ψ ψ' ↦ homologyMap_add ψ ψ' i)
    φ s

section HomologyIsoSc'

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K L : HomologicalComplex C c} (f : K ⟶ L) (i j k : ι)
  (hi : c.prev j = i) (hk : c.next j = k) [K.HasHomology j] [L.HasHomology j]
  [(K.sc' i j k).HasHomology] [(L.sc' i j k).HasHomology]

/-- The isomorphisms `homologyIsoSc'` are natural (this is the naturality of Mathlib's
`homologyFunctorIso'`, for complexes which only individually have homology). -/
@[reassoc]
lemma homologyMap_comp_homologyIsoSc'_hom :
    homologyMap f j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' C c i j k).map f) := by
  rw [homologyIsoSc', homologyIsoSc', ShortComplex.homologyMapIso_hom,
    ShortComplex.homologyMapIso_hom, homologyMap]
  -- the source of `homologyMap f j` is `K.homology j`, which is `(K.sc j).homology` only up to
  -- unfolding `HomologicalComplex.homology`, so the generic `homologyMap_comp` needs `erw`
  erw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  congr 1
  exact (natIsoSc' C c i j k hi hk).hom.naturality f

end HomologyIsoSc'

/-- A homological complex is exact at `j` exactly when the homology of its short complex at `j`,
with explicit neighbouring indices, is zero. -/
lemma exactAt_iff_isZero_homology_sc' {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} (L : HomologicalComplex C c) (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k) [(L.sc' i j k).HasHomology] :
    L.ExactAt j ↔ IsZero (L.sc' i j k).homology :=
  (exactAt_iff' L i j k hi hk).trans (ShortComplex.exact_iff_isZero_homology _)

/-- A morphism of homological complexes which is an isomorphism in the degrees `i`, `j` and `k`,
where `i` and `k` are the degrees before and after `j`, identifies exactness at `j` of its source
and of its target. -/
lemma exactAt_iff_of_isIso_f {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) [IsIso (φ.f i)] [IsIso (φ.f j)] [IsIso (φ.f k)] :
    K.ExactAt j ↔ L.ExactAt j := by
  -- the components of the morphism of short complexes are `φ.f i`, `φ.f j` and `φ.f k`
  have : IsIso ((shortComplexFunctor' C c i j k).map φ).τ₁ := inferInstanceAs (IsIso (φ.f i))
  have : IsIso ((shortComplexFunctor' C c i j k).map φ).τ₂ := inferInstanceAs (IsIso (φ.f j))
  have : IsIso ((shortComplexFunctor' C c i j k).map φ).τ₃ := inferInstanceAs (IsIso (φ.f k))
  have : IsIso ((shortComplexFunctor' C c i j k).map φ) := ShortComplex.isIso_of_isIso _
  rw [exactAt_iff' K i j k hi hk, exactAt_iff' L i j k hi hk]
  exact ShortComplex.exact_iff_of_iso (asIso ((shortComplexFunctor' C c i j k).map φ))

end HomologicalComplex

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {K L : ChainComplex C ℕ} [K.HasHomology 0] [L.HasHomology 0]

/-- The identification of degree-zero chains with degree-zero cycles is natural. -/
@[reassoc]
lemma cycles₀Iso_inv_naturality (φ : K ⟶ L) :
    K.cycles₀Iso.inv ≫ HomologicalComplex.cyclesMap φ 0 =
      φ.f 0 ≫ L.cycles₀Iso.inv := by
  apply (cancel_mono (L.iCycles 0)).1
  simp

/-- The passage from degree-zero chains to degree-zero homology, through the identification of
the homology with the opcycles, is natural. -/
@[reassoc]
lemma pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap (φ : K ⟶ L) :
    K.pOpcycles 0 ≫ K.isoHomologyι₀.inv ≫ HomologicalComplex.homologyMap φ 0 =
      φ.f 0 ≫ L.pOpcycles 0 ≫ L.isoHomologyι₀.inv := by
  rw [ChainComplex.isoHomologyι₀_inv_naturality, HomologicalComplex.p_opcyclesMap_assoc]

variable (K) in
/-- The class of a degree-zero cycle is its image in the opcycles, read through the
identification of the homology in degree zero with the opcycles. -/
lemma homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv :
    K.homologyπ 0 = K.iCycles 0 ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by
  rw [← Category.assoc, ← HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.isoHomologyι_hom_inv_id, Category.comp_id]

variable (K) in
/-- The homology in degree zero of a chain complex indexed by `ℕ` is the cokernel of its first
differential `K.d 1 0`. The hypothesis `K.HasHomology 1` is inherited from Mathlib's
`HomologicalComplex.opcyclesIsCokernel`; it holds in any category with homology. -/
noncomputable def homologyZeroIsoCokernel [K.HasHomology 1] [HasCokernel (K.d 1 0)] :
    K.homology 0 ≅ cokernel (K.d 1 0) :=
  -- The comparison is stated with source `cokernelIsCokernel` rather than with target `cokernel`,
  -- whose cocone is the colimit cocone only up to unfolding.
  K.isoHomologyι₀ ≪≫
    ((cokernelIsCokernel (K.d 1 0)).coconePointUniqueUpToIso
      (K.opcyclesIsCokernel 1 0 (by simp))).symm

/-- Under `ChainComplex.homologyZeroIsoCokernel`, the projection of the cycles onto the homology
in degree zero is the projection of the chains onto the cokernel of `K.d 1 0`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_homologyZeroIsoCokernel_hom [K.HasHomology 1] [HasCokernel (K.d 1 0)] :
    K.homologyπ 0 ≫ K.homologyZeroIsoCokernel.hom = K.iCycles 0 ≫ cokernel.π (K.d 1 0) := by
  simp only [homologyZeroIsoCokernel, Iso.trans_hom, HomologicalComplex.isoHomologyι_hom,
    HomologicalComplex.homology_π_ι_assoc]
  exact congrArg (K.iCycles 0 ≫ ·) ((cokernelIsCokernel (K.d 1 0)
    ).comp_coconePointUniqueUpToIso_inv (K.opcyclesIsCokernel 1 0 (by simp))
      WalkingParallelPair.one)

end ChainComplex

namespace HomologicalComplex

section HomologyTransport

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {ι : Type*} {c : ComplexShape ι} {L L' M M' : HomologicalComplex C c}

/-- A morphism transported along equalities of complexes induces the corresponding transport
of the homology map. -/
lemma homologyMap_comp_eqToHom (ψ : L ⟶ L') (hM : M = L) (hM' : M' = L')
    (τ : M ⟶ M') (hτ : τ = eqToHom hM ≫ ψ ≫ eqToHom hM'.symm) (q : ι) [L.HasHomology q]
    [L'.HasHomology q] [M.HasHomology q] [M'.HasHomology q] :
    homologyMap τ q ≫ eqToHom (show M'.homology q = L'.homology q by subst hM'; rfl) =
      eqToHom (show M.homology q = L.homology q by subst hM; rfl) ≫ homologyMap ψ q := by
  subst hM hM' hτ
  simp

end HomologyTransport

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- The differential `dFrom i` vanishes if and only if every differential leaving `i` vanishes. -/
lemma dFrom_eq_zero_iff (K : HomologicalComplex C c) (i : ι) :
    K.dFrom i = 0 ↔ ∀ j : ι, K.d i j = 0 :=
  ⟨fun h j ↦ by
      by_cases hrel : c.Rel i j
      · obtain rfl := c.next_eq' hrel; exact h
      · exact K.shape i j hrel,
   fun h ↦ h (c.next i)⟩

/-- The differential `dTo i` vanishes if and only if every differential entering `i` vanishes. -/
lemma dTo_eq_zero_iff (K : HomologicalComplex C c) (i : ι) :
    K.dTo i = 0 ↔ ∀ j : ι, K.d j i = 0 :=
  ⟨fun h j ↦ by
      by_cases hrel : c.Rel j i
      · obtain rfl := c.prev_eq' hrel; exact h
      · exact K.shape j i hrel,
   fun h ↦ h (c.prev i)⟩

/-- A morphism between acyclic homological complexes is a quasi-isomorphism. -/
lemma quasiIso_of_acyclic {K L : HomologicalComplex C c} (f : K ⟶ L) [∀ i, K.HasHomology i]
    [∀ i, L.HasHomology i] (hK : K.Acyclic) (hL : L.Acyclic) : QuasiIso f :=
  (quasiIso_iff f).2 fun i ↦ (quasiIsoAt_iff_exactAt f i (hK i)).2 (hL i)

/-- A functor preserving zero morphisms and the left homology of the short complex of a
homological complex in degree `i` preserves exactness of the complex in degree `i`, provided the
mapped complex has homology there. This is `ShortComplex.Exact.map_of_preservesLeftHomologyOf`
stated for the mapped complex. -/
theorem ExactAt.map {D : Type*} [Category* D] [HasZeroMorphisms D]
    {K : HomologicalComplex C c} {i : ι} (hK : K.ExactAt i)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesLeftHomologyOf (K.sc i)]
    [((F.mapHomologicalComplex c).obj K).HasHomology i] :
    ((F.mapHomologicalComplex c).obj K).ExactAt i := by
  rw [exactAt_iff] at hK ⊢
  -- The short complex of the mapped complex is `(K.sc i).map F` up to unfolding.
  have : ((K.sc i).map F).HasHomology := ‹_›
  exact hK.map_of_preservesLeftHomologyOf F

/-- A functor preserving zero morphisms and the left homology of the short complexes of a
homological complex preserves acyclicity of the complex, provided the mapped complex has
homology. -/
theorem Acyclic.map {D : Type*} [Category* D] [HasZeroMorphisms D]
    {K : HomologicalComplex C c} (hK : K.Acyclic)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [∀ i, F.PreservesLeftHomologyOf (K.sc i)]
    [∀ i, ((F.mapHomologicalComplex c).obj K).HasHomology i] :
    ((F.mapHomologicalComplex c).obj K).Acyclic :=
  fun i ↦ (hK i).map F

/-- A functor that preserves the left homology of `K` in degree `i` preserves the cokernel of the
boundaries `K.toCycles (c.prev i) i`. -/
-- Not an instance: for `F = tensorRight M` on modules it sends the instance search, which finds the
-- colimits preserved by a left adjoint, into the homology API until the search times out.
theorem preservesColimit_parallelPair_toCycles {D : Type*} [Category* D] [HasZeroMorphisms D]
    (K : HomologicalComplex C c) (i : ι) [K.HasHomology i] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [F.PreservesLeftHomologyOf (K.sc i)] :
    PreservesColimit (parallelPair (K.toCycles (c.prev i) i) 0) F :=
  -- `K.toCycles (c.prev i) i` is the map `f'` of the chosen left homology data of `K.sc i`
  ShortComplex.LeftHomologyData.IsPreservedBy.f' (h := (K.sc i).leftHomologyData) (F := F)

end HomologicalComplex

namespace CategoryTheory.Functor

/-- A functor `F` preserving zero morphisms maps a homological complex `K` to one exact in degree
`i` if and only if the mapped short complex `(K.sc i).map F` is exact. -/
theorem mapHomologicalComplex_obj_exactAt_iff {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {c : ComplexShape ι} (F : C ⥤ D)
    [F.PreservesZeroMorphisms] (K : HomologicalComplex C c) (i : ι) :
    ((F.mapHomologicalComplex c).obj K).ExactAt i ↔ ((K.sc i).map F).Exact :=
  Iff.rfl

/-- A faithful functor which preserves homology preserves and reflects acyclicity of complexes. -/
@[simp]
theorem mapHomologicalComplex_obj_acyclic_iff {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {c : ComplexShape ι} (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesHomology] [F.Faithful] {K : HomologicalComplex C c}
    [∀ i, K.HasHomology i] : ((F.mapHomologicalComplex c).obj K).Acyclic ↔ K.Acyclic :=
  forall_congr' fun i ↦
    (F.mapHomologicalComplex_obj_exactAt_iff K i).trans ((K.sc i).exact_map_iff_of_faithful F)

section HomologyFunctorIso

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology] {ι : Type*} (c : ComplexShape ι)
  (i : ι)

/-- Homology of homological complexes commutes with a functor preserving homology. -/
noncomputable def mapHomologicalComplexCompHomologyFunctorIso :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ≅
      HomologicalComplex.homologyFunctor C c i ⋙ F :=
  -- the short complex of `F` applied to `K` in degree `i` is `F` applied to that of `K`
  isoWhiskerLeft (HomologicalComplex.shortComplexFunctor C c i) (ShortComplex.homologyFunctorIso F)

@[simp]
lemma mapHomologicalComplexCompHomologyFunctorIso_hom_app (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app K =
      ((K.sc i).mapHomologyIso F).hom :=
  (rfl)

@[simp]
lemma mapHomologicalComplexCompHomologyFunctorIso_inv_app (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K =
      ((K.sc i).mapHomologyIso F).inv :=
  (rfl)

/-- Under `mapHomologicalComplexCompHomologyFunctorIso`, the class map of `F` applied to `K` is
`F` applied to the class map of `K`, up to the identification `ShortComplex.mapCyclesIso` of the
cycles. This is `ShortComplex.homologyπ_comp_mapHomologyIso_hom` stated for the mapped complex,
whose short complex in degree `i` is `(K.sc i).map F` only up to unfolding, so that it can be
rewritten with directly. -/
@[reassoc, elementwise nosimp]
lemma homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
    (K : HomologicalComplex C c) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app K =
      ((K.sc i).mapCyclesIso F).hom ≫ F.map (K.homologyπ i) :=
  (K.sc i).homologyπ_comp_mapHomologyIso_hom F

/-- The inverse of `mapHomologicalComplexCompHomologyFunctorIso` sends `F` applied to the class
map of `K` to the class map of `F` applied to `K`, up to the identification
`ShortComplex.mapCyclesIso` of the cycles. This is
`ShortComplex.map_homologyπ_comp_mapHomologyIso_inv` stated for the mapped complex. -/
@[reassoc, elementwise nosimp]
lemma map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app
    (K : HomologicalComplex C c) :
    F.map (K.homologyπ i) ≫ (F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K =
      ((K.sc i).mapCyclesIso F).inv ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i :=
  (K.sc i).map_homologyπ_comp_mapHomologyIso_inv F

end HomologyFunctorIso

section Cycles

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {ι : Type*} (c : ComplexShape ι) (i : ι)

/-- For a chain map into the mapped complex, the map on homology classes followed by the
homology comparison is induced by the corresponding map on cycles. -/
@[reassoc]
lemma homologyπ_comp_homologyMap_comp_mapHomologyIso_hom
    {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    [K.HasHomology i] [L.HasHomology i] [((F.mapHomologicalComplex c).obj K).HasHomology i]
    [F.PreservesLeftHomologyOf (K.sc i)] (φ : L ⟶ (F.mapHomologicalComplex c).obj K) :
    letI : ((K.sc i).map F).HasHomology := ‹((F.mapHomologicalComplex c).obj K).HasHomology i›
    L.homologyπ i ≫ HomologicalComplex.homologyMap φ i ≫ ((K.sc i).mapHomologyIso F).hom =
      HomologicalComplex.cyclesMap φ i ≫ ((K.sc i).mapCyclesIso F).hom ≫ F.map (K.homologyπ i) := by
  let : ((K.sc i).map F).HasHomology := ‹((F.mapHomologicalComplex c).obj K).HasHomology i›
  exact (HomologicalComplex.homologyπ_naturality_assoc φ i _).trans
    (congrArg (HomologicalComplex.cyclesMap φ i ≫ ·) ((K.sc i).homologyπ_comp_mapHomologyIso_hom F))

/-- Under the identification `ShortComplex.mapCyclesIso` of the cycles, `F` applied to the
inclusion of the cycles of `K` is the inclusion of the cycles of `F` applied to `K`. This is
`ShortComplex.mapCyclesIso_hom_iCycles` stated for the mapped complex. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma mapCyclesIso_hom_comp_map_iCycles (K : HomologicalComplex C c) [K.HasHomology i]
    [((F.mapHomologicalComplex c).obj K).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)] :
    ((K.sc i).mapCyclesIso F).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles F

/-- The inverse form of `mapCyclesIso_hom_comp_map_iCycles`: under the identification
`ShortComplex.mapCyclesIso` of the cycles, the inclusion of the cycles of `F` applied to `K` is `F`
applied to the inclusion of the cycles of `K`. This is `ShortComplex.mapCyclesIso_inv_comp_iCycles`
stated for the mapped complex. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma mapCyclesIso_inv_comp_iCycles (K : HomologicalComplex C c) [K.HasHomology i]
    [((F.mapHomologicalComplex c).obj K).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)] :
    ((K.sc i).mapCyclesIso F).inv ≫ ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (K.iCycles i) :=
  (K.sc i).mapCyclesIso_inv_comp_iCycles F

variable {E : Type*} [Category* E] [HasZeroMorphisms E] (G : E ⥤ D) [G.PreservesZeroMorphisms]

/-- A morphism `Φ` from `F` applied to `K` to `G` applied to `L` acts on cycles as it acts on the
underlying chains: carried along the identifications `ShortComplex.mapCyclesIso` of the cycles,
its map of cycles followed by `G` applied to the inclusion of the cycles of `L` is `F` applied to
the inclusion of the cycles of `K` followed by `Φ`. -/
@[reassoc, elementwise nosimp]
lemma mapCyclesIso_inv_comp_cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles
    (K : HomologicalComplex C c) (L : HomologicalComplex E c)
    (Φ : (F.mapHomologicalComplex c).obj K ⟶ (G.mapHomologicalComplex c).obj L)
    [K.HasHomology i] [L.HasHomology i] [((F.mapHomologicalComplex c).obj K).HasHomology i]
    [((G.mapHomologicalComplex c).obj L).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)]
    [G.PreservesLeftHomologyOf (L.sc i)] :
    ((K.sc i).mapCyclesIso F).inv ≫ HomologicalComplex.cyclesMap Φ i ≫
        ((L.sc i).mapCyclesIso G).hom ≫ G.map (L.iCycles i) =
      F.map (K.iCycles i) ≫ Φ.f i := by
  rw [mapCyclesIso_hom_comp_map_iCycles, HomologicalComplex.cyclesMap_i,
    mapCyclesIso_inv_comp_iCycles_assoc]

end Cycles

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C] [CategoryWithHomology D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [G.PreservesZeroMorphisms] [G.PreservesHomology] {ι : Type*} (c : ComplexShape ι) (i : ι)

/-- `Functor.mapHomologicalComplexCompHomologyFunctorIso` is natural in the functor: under it, the
component of `τ : F ⟶ G` at the homology of `K` is the map induced on homology by `τ` applied to
`K` degreewise. This is `ShortComplex.homologyMap_mapNatTrans` stated for complexes. -/
@[reassoc]
theorem app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    τ.app (K.homology i) ≫ (G.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K =
      (F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i := by
  rw [Functor.mapHomologicalComplexCompHomologyFunctorIso_inv_app,
    Functor.mapHomologicalComplexCompHomologyFunctorIso_inv_app]
  -- The homology map of the complexes is that of the short complexes in degree `i`.
  exact ((Iso.inv_comp_eq _).2 ((K.sc i).homologyMap_mapNatTrans τ)).symm

end CategoryTheory.NatTrans

/-! ### Cocycles and augmented cochain complexes under functors -/

namespace CategoryTheory.Functor

/-- A functor preserving zero morphisms sends a morphism `x : P ⟶ Kᵢ` composing to zero with the
differential `Kᵢ ⟶ Kⱼ` to one composing to zero with the differential of the mapped complex. -/
@[reassoc]
lemma map_comp_mapHomologicalComplex_d {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms]
    {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex C c} {P : C} {i j : ι}
    {x : P ⟶ K.X i} (hx : x ≫ K.d i j = 0) :
    G.map x ≫ ((G.mapHomologicalComplex c).obj K).d i j = 0 := by
  rw [mapHomologicalComplex_obj_d, ← G.map_comp, hx, G.map_zero]

end CategoryTheory.Functor

namespace CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (G : C ⥤ D) [G.PreservesZeroMorphisms] {F : C} {K : CochainComplex C ℕ} {ι : F ⟶ K.X 0}

/-- A functor preserving zero morphisms keeps an augmentation `ι : F ⟶ K⁰` with `ι ≫ d⁰ = 0`
composing to zero with the first differential of the mapped complex. -/
lemma map_augmentation_comp_d (hι : ι ≫ K.d 0 1 = 0) :
    G.map ι ≫ ((G.mapHomologicalComplex (.up ℕ)).obj K).d 0 1 = 0 :=
  G.map_comp_mapHomologicalComplex_d hι

/-- A functor preserving the left homology of `F ⟶ K⁰ ⟶ K¹` keeps it exact, provided its image
has homology. -/
lemma map_augmentation_exact {hι : ι ≫ K.d 0 1 = 0}
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact)
    [G.PreservesLeftHomologyOf (ShortComplex.mk ι (K.d 0 1) hι)]
    [(ShortComplex.mk _ _ (map_augmentation_comp_d G hι)).HasHomology] :
    (ShortComplex.mk _ _ (map_augmentation_comp_d G hι)).Exact := by
  -- The mapped short complex is `ShortComplex.mk ι (K.d 0 1) hι` mapped along `G`, up to unfolding.
  have : ((ShortComplex.mk ι (K.d 0 1) hι).map G).HasHomology := ‹_›
  exact hι'.map_of_preservesLeftHomologyOf G

/-- A functor preserving the left homology of the short complexes of a cochain complex in positive
degrees keeps the complex exact in every positive degree, provided the mapped complex has homology
there. -/
lemma map_exactAt_succ [∀ j, G.PreservesLeftHomologyOf (K.sc (j + 1))]
    [∀ j, ((G.mapHomologicalComplex (.up ℕ)).obj K).HasHomology (j + 1)]
    (hK : ∀ j, K.ExactAt (j + 1)) (j : ℕ) :
    ((G.mapHomologicalComplex (.up ℕ)).obj K).ExactAt (j + 1) :=
  (hK j).map G

end CochainComplex

/-! ### Cycles and homology under exact functors -/

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]
/-- For the identity functor, the homology comparison is the canonical identity map. -/
theorem mapHomologicalComplexCompHomologyFunctorIso_id_inv_app {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (n : ι) :
    ((𝟭 C).mapHomologicalComplexCompHomologyFunctorIso c n).inv.app K =
      HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexIdIso C c).inv.app K) n := by
  let S := K.sc n
  let φ := (HomologicalComplex.shortComplexFunctor C c n).map
    ((Functor.mapHomologicalComplexIdIso C c).inv.app K)
  let γ : ShortComplex.LeftHomologyMapData φ S.homologyData.left
      (S.homologyData.left.map (𝟭 C)) :=
    { φK := 𝟙 _, φH := 𝟙 _
      commi := by simp [φ, S]
      commf' := by simp [φ, S]
      commπ := by simp [S] }
  have hh : S.homologyData.left.homologyIso = Iso.refl S.homology := by
    apply Iso.ext
    -- The left-homology model compares with itself by inverse cancellation.
    change S.leftHomologyIso.inv ≫ S.leftHomologyIso.hom = 𝟙 _
    exact S.leftHomologyIso.inv_hom_id
  have h := γ.homologyMap_eq
  rw [hh] at h
  -- Both functor presentations induce the short-complex map of the identity chain comparison.
  change ((S.homologyData.left.map (𝟭 C)).homologyIso).inv =
    ShortComplex.homologyMap φ
  dsimp only [Iso.refl_hom, γ] at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h.symm

end CategoryTheory.Functor

namespace HomologicalComplex
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms]
  {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι)

variable {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E]
  (H : E ⥤ D) [H.PreservesZeroMorphisms] (L : HomologicalComplex E c)
  (φ : (G.mapHomologicalComplex c).obj K ⟶ (H.mapHomologicalComplex c).obj L)

section

variable [K.HasHomology i] [L.HasHomology i] [((G.mapHomologicalComplex c).obj K).HasHomology i]
  [((H.mapHomologicalComplex c).obj L).HasHomology i] [G.PreservesLeftHomologyOf (K.sc i)]
  [H.PreservesLeftHomologyOf (L.sc i)]

/-- The cycle map induced by a map between complexes after applying two functors. -/
noncomputable def cyclesComparison : G.obj (K.cycles i) ⟶ H.obj (L.cycles i) :=
  ((K.sc i).mapCyclesIso G).inv ≫ HomologicalComplex.cyclesMap φ i ≫
    ((L.sc i).mapCyclesIso H).hom

/-- The induced comparison of cycles commutes with their inclusions. -/
lemma cyclesComparison_iCycles :
    cyclesComparison G K i H L φ ≫ H.map (L.iCycles i) =
      G.map (K.iCycles i) ≫ φ.f i := by
  simpa only [cyclesComparison, Category.assoc] using
    G.mapCyclesIso_inv_comp_cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles c i H K L φ

end

/-- The induced comparison of cycles commutes with passage to homology classes. -/
lemma cyclesComparison_homologyπ [CategoryWithHomology C] [CategoryWithHomology D]
    [CategoryWithHomology E] [G.PreservesHomology] [H.PreservesHomology] :
    G.map (K.homologyπ i) ≫
      ((G.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K ≫
        HomologicalComplex.homologyMap φ i ≫
          (H.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app L) =
      cyclesComparison G K i H L φ ≫ H.map (L.homologyπ i) := by
  dsimp only [cyclesComparison]
  rw [← Category.assoc,
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc]
  simp only [Category.assoc]
  rw [Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
  exact congrArg (fun f ↦ ((K.sc i).mapCyclesIso G).inv ≫
    HomologicalComplex.cyclesMap φ i ≫ f)
    ((L.sc i).homologyπ_comp_mapHomologyIso_hom H)
end HomologicalComplex

namespace HomologicalComplex

/-- A functor preserving zero morphisms and the left homology of the short complexes in degree `i`
of two homological complexes sends a map between them which is a quasi-isomorphism in degree `i` to
a quasi-isomorphism in degree `i`, provided the mapped complexes have homology there. -/
lemma quasiIsoAt_map_of_preservesLeftHomologyOf {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {c : ComplexShape ι} (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι) [K.HasHomology i]
    [L.HasHomology i] [((F.mapHomologicalComplex c).obj K).HasHomology i]
    [((F.mapHomologicalComplex c).obj L).HasHomology i] [F.PreservesLeftHomologyOf (K.sc i)]
    [F.PreservesLeftHomologyOf (L.sc i)] [QuasiIsoAt f i] :
    QuasiIsoAt ((F.mapHomologicalComplex c).map f) i := by
  rw [quasiIsoAt_iff] at *
  -- Evaluating the mapped complex at its three adjacent degrees gives the same short complex
  -- as mapping `K.sc i`: both constructions apply F to the same objects and differentials.
  have : (F.mapShortComplex.obj ((shortComplexFunctor C c i).obj K)).HasHomology :=
    ‹((F.mapHomologicalComplex c).obj K).HasHomology i›
  have : (F.mapShortComplex.obj ((shortComplexFunctor C c i).obj L)).HasHomology :=
    ‹((F.mapHomologicalComplex c).obj L).HasHomology i›
  exact ShortComplex.quasiIso_map_of_preservesLeftHomology F ((shortComplexFunctor C c i).map f)

/-- A morphism of homological complexes that is an epimorphism in degree `c.prev i`, an
isomorphism in degree `i` and a monomorphism in degree `c.next i` is a quasi-isomorphism in
degree `i`. -/
lemma quasiIsoAt_of_epi_of_isIso_of_mono {C ι : Type*} [Category* C] [HasZeroMorphisms C]
    {c : ComplexShape ι} {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι) [K.HasHomology i]
    [L.HasHomology i] [Epi (f.f (c.prev i))] [IsIso (f.f i)] [Mono (f.f (c.next i))] :
    QuasiIsoAt f i := by
  rw [quasiIsoAt_iff]
  -- The three maps of `K.sc i ⟶ L.sc i` are `f.f (c.prev i)`, `f.f i` and `f.f (c.next i)`.
  let φ := (shortComplexFunctor C c i).map f
  have : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

end HomologicalComplex

namespace CochainComplex

/-- A chain map of `ℤ`-indexed cochain complexes that is an isomorphism in degrees `i - 1`, `i`
and `i + 1` is a quasi-isomorphism in degree `i`. -/
lemma quasiIsoAt_of_isIso_f {C : Type*} [Category* C] [HasZeroMorphisms C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ) [K.HasHomology i] [L.HasHomology i]
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → IsIso (f.f j)) : QuasiIsoAt f i := by
  have : IsIso (f.f ((ComplexShape.up ℤ).prev i)) := by
    rw [CochainComplex.prev]; exact h _ le_rfl (by lia)
  have := h i (by lia) (by lia)
  have : IsIso (f.f ((ComplexShape.up ℤ).next i)) := by
    rw [CochainComplex.next]; exact h _ (by lia) le_rfl
  exact HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono _ i

end CochainComplex

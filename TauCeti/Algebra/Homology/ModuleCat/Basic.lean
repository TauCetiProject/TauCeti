/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Cycles and homology of homological complexes of modules

For a homological complex `K` of modules over a ring, the inclusion of the degree-`n` cycles into
`K.X n` is injective and the class map from the cycles onto the degree-`n` homology is surjective.
These are the elementwise forms of the facts that `K.iCycles n` is a monomorphism and
`K.homologyπ n` is an epimorphism.  Additive maps out of the homology are therefore determined by
their values on classes of cycles (`HomologicalComplex.moduleCat_addMonoidHom_ext_homologyπ`,
`HomologicalComplex.moduleCat_linearMap_ext_homologyπ`).  Dually, the inclusion of the homology
into the opcycles is injective and the projection of `K.X n` onto the opcycles is surjective
(`HomologicalComplex.moduleCat_homologyι_injective`,
`HomologicalComplex.moduleCat_pOpcycles_surjective`).  Chain maps commute with the differentials
and the square of the differential vanishes, on elements (`HomologicalComplex.Hom.comm_apply`,
`HomologicalComplex.d_comp_d_apply`) and as linear maps (`HomologicalComplex.hom_d_comp_hom_d`),
cycles have zero boundary, on elements (`HomologicalComplex.moduleCat_d_iCycles_apply`), and an
element killed by the differential to degree `c.next i` is killed by every differential out of
degree `i` (`HomologicalComplex.d_apply_eq_zero_of_d_next_apply_eq_zero`). Conversely, an element of
`K.X n` killed by the differential is a cycle, `HomologicalComplex.moduleCatCyclesMk`.  This
constructor directly returns an element of `K.cycles n` for modules over a ring in any universe,
whereas Mathlib's `HomologicalComplex.cyclesMk` returns an element of
`(forget₂ C Ab).obj (K.cycles n)`. In degree zero of a chain complex, every element is a cycle
through `ChainComplex.cycles₀Iso` (`ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply`).
A chain map that is a monomorphism in degree `j` reflects the vanishing of the differential into
degree `j` (`HomologicalComplex.d_apply_eq_zero_of_d_f_apply_eq_zero`).
A linear map into `K.X n` whose values are cycles induces a class map into the homology,
`HomologicalComplex.moduleCatHomologyClass`; it is surjective when every cycle is a value, its
kernel consists of the elements sent to boundaries, and chain maps act on it compatibly.
Consequently, when `K` is the union of subcomplexes `L i`, every homology class of `K` comes from
some `L i` (`HomologicalComplex.exists_homologyMap_eq_of_injective`), and a class of `L i` that
vanishes in `K` already vanishes in a larger subcomplex containing every boundary it needs
(`HomologicalComplex.exists_homologyMap_eq_zero_of_injective`).  Two cycles whose difference
is a boundary have the same homology class
(`HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d`); conversely, cycles with the same
class differ by the boundary of an element of degree `c.prev n`
(`HomologicalComplex.moduleCat_homologyπ_eq_iff`), and a cycle has zero homology class exactly
when it is a boundary (`HomologicalComplex.moduleCat_homologyπ_eq_zero_iff`); a scalar kills the
homology exactly when it carries cycles to boundaries
(`HomologicalComplex.forall_smul_homology_eq_zero_iff`); where no
differential enters, such as in degree zero of a cochain complex, a cycle with zero class is zero
(`HomologicalComplex.moduleCat_eq_zero_of_homologyπ_eq_zero`).
In the explicit homology `ker d ⧸ range d` of the short complex `K.sc' i n k`, the class of a
cycle is the quotient class of its underlying element
(`HomologicalComplex.moduleCatHomologyIso_homologyIsoSc'_homologyπ`).
When the homology is finitely generated, finitely many cycles generate all cycles modulo
boundaries (`HomologicalComplex.exists_fin_moduleCat_cycles_generating`).
Cycles are elements of the kernel of the outgoing differential
(`HomologicalComplex.moduleCatCyclesToKer`), that kernel has a homology class map
(`HomologicalComplex.moduleCatKerHomologyClass`), surjective and compatible with chain maps
(`HomologicalComplex.homologyMap_moduleCatKerHomologyClass`) and equal on two elements exactly when
they differ by a boundary (`HomologicalComplex.moduleCatKerHomologyClass_eq_iff`), and the image of
the incoming differential, the kernel and the homology form an exact sequence
(`HomologicalComplex.exact_inclusion_moduleCatKerHomologyClass`). If the homology and the next term
are torsion-free, then the cokernel of the incoming differential is torsion-free
(`HomologicalComplex.isTorsionFree_quotient_range_d`). The homology vanishes where
the outgoing differential is injective (`HomologicalComplex.isZero_homology_of_injective_d`), and
it is linearly equivalent to the target of any surjective linear map on that kernel which vanishes
exactly on the image of the incoming differential
(`HomologicalComplex.homologyLinearEquivOfSurjective`). For instance, when no differential enters
and the outgoing one vanishes exactly on the antidiagonal `{(a, -a)}` of a term `M × M`, the
homology is `M` (`HomologicalComplex.homologyLinearEquivOfAddEqZero`).
Given concrete cocycle and coboundary submodules identified with the terms of a cochain complex,
`HomologicalComplex.moduleCatCohomologyClassOfIso` specializes this class map to the cocycles,
with its surjectivity and its kernel described by the coboundaries.  When the differential is a
linear map `δ` under these identifications, the kernels of `δ` and the coboundaries `0, im δ, …`
satisfy the hypotheses of this construction (`HomologicalComplex.moduleCat_d_inv_eq_zero_iff`,
`HomologicalComplex.moduleCat_mem_iff_exists_d_eq_inv`).  Dually, for a chain complex indexed by
`ℕ` whose terms are identified with submodules `D q` of a module `M` and whose differential is
the restriction of an endomorphism `δ` of `M`, the cycles `D q ⊓ ker δ` have a class map
(`HomologicalComplex.moduleCatHomologyClassOfSubmodule`) whose kernel is `δ (D (q + 1))`, onto
when `δ` kills `D 0`, and the homology is the target of any surjective linear map on these cycles
with the same kernel (`HomologicalComplex.homologyLinearEquivOfSubmodule`).  A complex of
modules is exact in a degree exactly when the image of the incoming differential is the kernel of
the outgoing one (`HomologicalComplex.exactAt_iff_range_eq_ker`). At a degree where the complex is
exact, the image of the incoming differential, the term and the image of the outgoing differential
form a short exact sequence (`HomologicalComplex.exact_subtype_rangeRestrict`). Linear equivalences
intertwining two differentials up to a unit identify their images and kernels
(`HomologicalComplex.range_d_eq_map_of_linearEquiv`,
`HomologicalComplex.ker_d_eq_map_of_linearEquiv`), restrict to an equivalence of the images
(`HomologicalComplex.boundaryEquivOfLinearEquiv`), and transfer exactness
(`HomologicalComplex.exactAt_iff_of_linearEquiv`).
A chain map restricts to a map between the images of the differentials
(`HomologicalComplex.Hom.boundaryMap`), functorially in the chain map
(`HomologicalComplex.Hom.boundaryMap_comp`), zero on the image of a zero differential
(`HomologicalComplex.Hom.boundaryMap_eq_zero`), injective where the chain map is, and surjective
where the chain map is surjective in the source degree
(`HomologicalComplex.Hom.boundaryMap_surjective`); for a degreewise short exact sequence of
complexes whose third term is exact, these maps form a sequence exact in the middle
(`HomologicalComplex.Hom.exact_boundaryMap`). More generally, without exactness of the third term,
a chain map restricts from the preimage of the target boundaries
(`HomologicalComplex.Hom.comapBoundaryMap`), and at a degree where `K ⟶ L ⟶ M` is exact,
`HomologicalComplex.Hom.comapBoundaryMap` and `HomologicalComplex.Hom.boundaryMap` form an exact
pair (`HomologicalComplex.Hom.exact_comapBoundaryMap_boundaryMap`).  A chain map of complexes of
modules that acts by a scalar on the degree-`n` term acts by the same scalar on the degree-`n`
homology (`HomologicalComplex.homologyMap_apply_eq_smul`).  Powers of a chain endomorphism act
degreewise and on homology as the powers of its components (`HomologicalComplex.moduleCat_pow_f`,
`HomologicalComplex.moduleCat_homologyMap_pow`).  Cycles and homology in a degree
whose term is finite are finite (`HomologicalComplex.finite_cycles`,
`HomologicalComplex.finite_homology`). For a retract `L` of `K`, the inclusion `L ⟶ K` induces an
injection on homology and the retraction `K ⟶ L` a surjection
(`CategoryTheory.Retract.homologyMap_i_injective`,
`CategoryTheory.Retract.homologyMap_r_surjective`), and the inclusion and the idempotent
`K ⟶ L ⟶ K` induce maps on homology with the same image
(`CategoryTheory.Retract.range_homologyMap_i_eq_range_homologyMap_comp`).  More generally, if
`v : L ⟶ K` is a left inverse of `u : K ⟶ L` on homology up to a scalar `r`, then `r` kills the
kernel of the map induced by `u`
(`HomologicalComplex.smul_eq_zero_of_homologyMap_comp_eq_smul_id`).  A family of chain
endomorphisms that is locally nilpotent on the degree-`n` term is locally nilpotent on the
degree-`n` homology
(`HomologicalComplex.iSup_wordKer_homologyMap_eq_top`), since the homology is a quotient of the
cycles, a submodule of the term.
For a chain map `φ : L ⟶ K` injective in degree `c.next n`, the class of a cycle `z` of `K`
comes from `L` exactly when `z` differs from an element of the image of `φ` by a boundary
(`HomologicalComplex.moduleCat_homologyπ_mem_range_homologyMap_iff`).

For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes of modules, the maps are degreewise
injective, exact and surjective (`CategoryTheory.ShortComplex.ShortExact.moduleCat_injective_f_f`,
`CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_f_f`,
`CategoryTheory.ShortComplex.ShortExact.moduleCat_surjective_g_f`), and the connecting map
sends the class of a cycle of `X₃` with lift `x₂` to the class of the cycle of `X₁` mapping to
`d x₂` (`CategoryTheory.ShortComplex.ShortExact.moduleCat_δ_homologyπ`). Conversely, if a cycle
`z₁` of `X₁` represents the image of a class `x₃` under the connecting map, then `x₃` is
represented by the image of an element `x₂` of `X₂` whose differential is exactly the image of
`z₁` (`CategoryTheory.ShortComplex.ShortExact.moduleCat_exists_d_eq_of_δ_eq`), and such `x₂` is
unique up to boundaries and images of cycles of `X₁`
(`CategoryTheory.ShortComplex.ShortExact.moduleCat_exists_sub_eq_d_add`). For the chains of a
pair of spaces, this produces chains relative to a subspace with a prescribed boundary in the
subspace, such as fundamental chains of a manifold with boundary.

An ideal `I` kills the homology in one degree iff it multiplies the cycles into the boundaries
(`HomologicalComplex.le_annihilator_homology_iff`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

/-- Homology maps commute with the class map from cycles, on elements of complexes of modules.

Not `@[simp]`: it would make the existing simp lemmas
`ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply` and
`TopCat.singularCohomologyMap_homologyπ_constSingularCocycle` fail `simpNF`. -/
theorem moduleCat_homologyMap_homologyπ {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L) (i : ι) (x : K.cycles i) :
    homologyMap φ i (K.homologyπ i x) = L.homologyπ i (cyclesMap φ i x) := by
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]

/-- A chain map of complexes of modules sends cycles to cycles, on elements. -/
theorem Hom.d_apply_eq_zero_of_d_apply_eq_zero {R : Type*} [Ring R] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L) (i j : ι)
    (x : K.X i) (hx : (K.d i j).hom x = 0) : (L.d i j).hom ((φ.f i).hom x) = 0 :=
  (Hom.comm_apply φ i j x).trans ((congrArg _ hx).trans (map_zero _))

/-- In a complex of modules the differential of a differential vanishes, on elements. -/
theorem d_comp_d_apply {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat R) c) (i j l : ι) (x : K.X i) :
    K.d j l (K.d i j x) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  rfl

/-- In a complex of modules the composite of two consecutive differentials vanishes, as linear
maps. -/
theorem hom_d_comp_hom_d {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat R) c) {i j k : ι} :
    (K.d j k).hom ∘ₗ (K.d i j).hom = 0 := by
  rw [← ModuleCat.hom_comp, K.d_comp_d, ModuleCat.hom_zero]

/-- In a complex of modules, an element killed by the differential to degree `c.next i` is killed
by every differential out of degree `i`. -/
theorem d_apply_eq_zero_of_d_next_apply_eq_zero {R : Type*} [Ring R] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat R) c) {i j : ι} (hj : c.next i = j)
    {x : K.X i} (hx : K.d i j x = 0) (l : ι) : K.d i l x = 0 := by
  by_cases hl : c.Rel i l
  · obtain rfl := hj.symm.trans (c.next_eq' hl)
    exact hx
  · simp [K.shape i l hl]

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat R) c) (n : ι)

/-- A complex of modules is exact in degree `j` exactly when the image of the incoming
differential `K.X i ⟶ K.X j` is the kernel of the outgoing differential `K.X j ⟶ K.X k`. -/
theorem exactAt_iff_range_eq_ker {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k) :
    K.ExactAt j ↔ LinearMap.range (K.d i j).hom = LinearMap.ker (K.d j k).hom :=
  (K.exactAt_iff' i j k hi hk).trans (ShortComplex.moduleCat_exact_iff_range_eq_ker _)

/-- At a degree `j` where a complex of modules is exact, the incoming and outgoing
differentials form an exact pair of functions. -/
theorem ExactAt.function_exact {K : HomologicalComplex (ModuleCat R) c} {i j k : ι}
    (hi : c.prev j = i) (hk : c.next j = k) (h : K.ExactAt j) :
    Function.Exact (K.d i j).hom (K.d j k).hom :=
  LinearMap.exact_iff.2 ((K.exactAt_iff_range_eq_ker hi hk).1 h).symm

variable {K} in
/-- At a degree `j` where a complex of modules is exact, the inclusion of the image of the incoming
differential `K.X i ⟶ K.X j` and the corestriction of the outgoing differential `K.X j ⟶ K.X k` to
its image form a short exact sequence. -/
theorem exact_subtype_rangeRestrict {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (h : K.ExactAt j) :
    Function.Exact (LinearMap.range (K.d i j).hom).subtype (K.d j k).hom.rangeRestrict := by
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  exact ((K.exactAt_iff_range_eq_ker hi hk).1 h).symm

section BoundaryMap

variable {K L M : HomologicalComplex (ModuleCat R) c}

/-- A chain map of complexes of modules sends the image of the differential `K.X i ⟶ K.X j` into
the image of the differential `L.X i ⟶ L.X j`. -/
def Hom.boundaryMap (φ : K ⟶ L) (i j : ι) :
    LinearMap.range (K.d i j).hom →ₗ[R] LinearMap.range (L.d i j).hom :=
  (φ.f j).hom.restrict fun _ ⟨y, hy⟩ ↦ ⟨(φ.f i).hom y, by rw [Hom.comm_apply, hy]⟩

/-- The map on boundaries induced by a chain map is the restriction of the chain map. -/
@[simp]
theorem Hom.coe_boundaryMap (φ : K ⟶ L) (i j : ι) (x : LinearMap.range (K.d i j).hom) :
    (φ.boundaryMap i j x : L.X j) = (φ.f j).hom x :=
  (rfl)

/-- The identity chain map induces the identity on boundaries. -/
@[simp]
theorem Hom.boundaryMap_id (i j : ι) : (𝟙 K : K ⟶ K).boundaryMap i j = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- The map on boundaries induced by a composite of chain maps is the composite of the induced
maps. -/
@[simp]
theorem Hom.boundaryMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) (i j : ι) :
    (φ ≫ ψ).boundaryMap i j = ψ.boundaryMap i j ∘ₗ φ.boundaryMap i j :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- If the differential `K.X i ⟶ K.X j` vanishes, the map on its image induced by a chain map is
zero. -/
@[simp]
theorem Hom.boundaryMap_eq_zero (φ : K ⟶ L) {i j : ι} (h : K.d i j = 0) :
    φ.boundaryMap i j = 0 :=
  LinearMap.ext fun ⟨_, x, hx⟩ ↦ Subtype.ext <| by simp [← hx, h]

/-- A chain map that is injective in degree `j` is injective on the boundaries of degree `j`. -/
theorem Hom.boundaryMap_injective (φ : K ⟶ L) (i : ι) {j : ι}
    (hφ : Function.Injective (φ.f j).hom) : Function.Injective (φ.boundaryMap i j) :=
  fun _ _ hxy ↦ Subtype.ext (hφ (congrArg Subtype.val hxy))

/-- A chain map that is surjective in degree `i` is surjective on the images of the differentials
`L.X i ⟶ L.X j` and `M.X i ⟶ M.X j`. -/
theorem Hom.boundaryMap_surjective (ψ : L ⟶ M) {i : ι} (j : ι)
    (hψ : Function.Surjective (ψ.f i).hom) : Function.Surjective (ψ.boundaryMap i j) := by
  rintro ⟨_, y, rfl⟩
  obtain ⟨x, rfl⟩ := hψ y
  refine ⟨⟨(L.d i j).hom x, x, rfl⟩, Subtype.ext ?_⟩
  rw [ψ.coe_boundaryMap]
  simpa using (ψ.comm_apply i j x).symm

/-- Let `K ⟶ L ⟶ M` be chain maps of complexes of modules, let `h = c.prev i` and
`j = c.next i`. If the sequence `K ⟶ L ⟶ M` is exact in degree `i`, `L ⟶ M` is
surjective in degree `h` and `M` is exact in degree `i`, then the induced maps on the images of
the differentials `K.X i ⟶ K.X j`, `L.X i ⟶ L.X j` and `M.X i ⟶ M.X j` form a sequence that is
exact in the middle. -/
theorem Hom.exact_boundaryMap {φ : K ⟶ L} {ψ : L ⟶ M} {h i j : ι} (hh : c.prev i = h)
    (hj : c.next i = j) (hi : Function.Exact (φ.f i).hom (ψ.f i).hom)
    (hψ : Function.Surjective (ψ.f h).hom) (hM : M.ExactAt i) :
    Function.Exact (φ.boundaryMap i j) (ψ.boundaryMap i j) := by
  rintro ⟨_, x, rfl⟩
  constructor
  · intro hx
    have hx' : (M.d i j).hom ((ψ.f i).hom x) = 0 := by
      rw [Hom.comm_apply]
      exact congrArg Subtype.val hx
    -- The image of `x` in `M.X i` is a cycle, hence the boundary of some `ψ w`; then
    -- `x - d w` comes from `K.X i` and has the same boundary as `x`.
    obtain ⟨⟨_, z, rfl⟩, hz⟩ := ((exact_subtype_rangeRestrict hh hj hM) _).1 (Subtype.ext hx')
    obtain ⟨w, rfl⟩ := hψ z
    obtain ⟨x', hx''⟩ := (hi (x - (L.d h i).hom w)).1 (by
      rw [map_sub, ← Hom.comm_apply, sub_eq_zero]
      exact hz.symm)
    refine ⟨⟨(K.d i j).hom x', x', rfl⟩, Subtype.ext ?_⟩
    rw [coe_boundaryMap, ← Hom.comm_apply, hx'', map_sub, d_comp_d_apply, sub_zero]
  · rintro ⟨⟨_, y, rfl⟩, hx'⟩
    rw [← hx']
    refine Subtype.ext ?_
    simp only [coe_boundaryMap, ← Hom.comm_apply, hi.apply_apply_eq_zero, map_zero]
    rfl

/-- A chain map sends boundaries into the preimage of the target boundaries. -/
theorem Hom.range_d_le_comap_range_d (φ : K ⟶ L) (i j : ι) :
    LinearMap.range (K.d i j).hom ≤ (LinearMap.range (L.d i j).hom).comap (φ.f j).hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(φ.f i).hom x, φ.comm_apply i j x⟩

/-- A chain map `φ : K ⟶ L` restricts to a linear map from the preimage in `K.X j` of the
boundaries `LinearMap.range (L.d i j).hom` into `LinearMap.range (L.d i j).hom`. -/
def Hom.comapBoundaryMap (φ : K ⟶ L) (i j : ι) :
    (LinearMap.range (L.d i j).hom).comap (φ.f j).hom →ₗ[R] LinearMap.range (L.d i j).hom :=
  (φ.f j).hom.restrict fun _ h ↦ h

/-- `Hom.comapBoundaryMap` acts as the chain map on underlying elements. -/
@[simp]
theorem Hom.coe_comapBoundaryMap (φ : K ⟶ L) (i j : ι)
    (x : (LinearMap.range (L.d i j).hom).comap (φ.f j).hom) :
    (φ.comapBoundaryMap i j x : L.X j) = (φ.f j).hom x :=
  (rfl)

/-- If `φ` is injective in degree `j`, then `φ.comapBoundaryMap i j` is injective. -/
theorem Hom.comapBoundaryMap_injective (φ : K ⟶ L) (i : ι) {j : ι}
    (hφ : Function.Injective (φ.f j).hom) : Function.Injective (φ.comapBoundaryMap i j) :=
  fun _ _ hxy ↦ Subtype.ext (hφ (congrArg Subtype.val hxy))

/-- If `K ⟶ L ⟶ M` is exact in degree `j`, then `φ.comapBoundaryMap i j` and `ψ.boundaryMap i j`
form an exact pair at `LinearMap.range (L.d i j).hom`. -/
theorem Hom.exact_comapBoundaryMap_boundaryMap {φ : K ⟶ L} {ψ : L ⟶ M} (i : ι) {j : ι}
    (hj : Function.Exact (φ.f j).hom (ψ.f j).hom) :
    Function.Exact (φ.comapBoundaryMap i j) (ψ.boundaryMap i j) := by
  intro b
  constructor
  · intro hb
    have hb' : (ψ.f j).hom b.val = 0 := by simpa [ψ.coe_boundaryMap] using congrArg Subtype.val hb
    obtain ⟨a, ha⟩ := (hj b.val).1 hb'
    exact ⟨⟨a, by simpa only [Submodule.mem_comap, ha] using b.property⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    refine Subtype.ext ?_
    rw [ψ.coe_boundaryMap, φ.coe_comapBoundaryMap]
    exact hj.apply_apply_eq_zero a.val

end BoundaryMap

/-- The inclusion of the degree-`n` cycles of a homological complex of modules into its degree-`n`
term is injective. -/
lemma moduleCat_iCycles_injective : Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The class map from the degree-`n` cycles of a homological complex of modules onto its
degree-`n` homology is surjective. -/
lemma moduleCat_homologyπ_surjective : Function.Surjective (K.homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

variable {K n} in
/-- Two additive homomorphisms out of the degree-`n` homology of a complex of modules agree once
they agree on the classes of cycles. -/
lemma moduleCat_addMonoidHom_ext_homologyπ {G : Type*} [AddZeroClass G] {f g : K.homology n →+ G}
    (h : ∀ z, f (K.homologyπ n z) = g (K.homologyπ n z)) : f = g := by
  ext x
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  exact h z

variable {K n} in
/-- Two linear maps out of the degree-`n` homology of a complex of modules agree once they agree
on the classes of cycles. -/
lemma moduleCat_linearMap_ext_homologyπ {G : Type*} [AddCommMonoid G] [Module R G]
    {f g : K.homology n →ₗ[R] G} (h : ∀ z, f (K.homologyπ n z) = g (K.homologyπ n z)) : f = g :=
  LinearMap.toAddMonoidHom_injective (moduleCat_addMonoidHom_ext_homologyπ h)

/-- The inclusion of the degree-`n` homology of a homological complex of modules into its
degree-`n` opcycles is injective. -/
lemma moduleCat_homologyι_injective : Function.Injective (K.homologyι n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The projection of the degree-`n` term of a homological complex of modules onto its degree-`n`
opcycles is surjective. -/
lemma moduleCat_pOpcycles_surjective : Function.Surjective (K.pOpcycles n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The differential out of degree `n` of a complex of modules kills every cycle of degree `n`, on
elements. -/
@[simp]
lemma moduleCat_d_iCycles_apply (m : ι) (z : K.cycles n) : K.d n m (K.iCycles n z) = 0 := by
  rw [← ModuleCat.comp_apply, K.iCycles_d]
  rfl

/-- The underlying element of the cycle `K.toCycles m n y` is the image `K.d m n y`, on
elements of complexes of modules. -/
@[simp]
lemma moduleCat_iCycles_toCycles_apply (m : ι) (y : K.X m) :
    K.iCycles n (K.toCycles m n y) = K.d m n y := by
  rw [← ModuleCat.comp_apply, toCycles_i]

/-- A chain map of complexes of modules acts on cycles as it does on the underlying elements. -/
@[simp]
lemma moduleCat_iCycles_cyclesMap_apply {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (z : K.cycles n) : L.iCycles n (cyclesMap φ n z) = φ.f n (K.iCycles n z) := by
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]

/-- A chain map of complexes of modules sends the boundary `K.toCycles m n y` to the boundary of
the image of `y`, on elements: the element form of `HomologicalComplex.toCycles_cyclesMap`. -/
lemma moduleCat_cyclesMap_toCycles_apply {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (m : ι) (y : K.X m) : cyclesMap φ n (K.toCycles m n y) = L.toCycles m n (φ.f m y) :=
  ConcreteCategory.congr_hom (toCycles_cyclesMap φ m n) y

/-- A chain endomorphism acting by a scalar on the degree-`n` term acts by that scalar on the
degree-`n` homology. No condition in other degrees is needed. -/
lemma homologyMap_apply_eq_smul (φ : K ⟶ K) (r : R)
    (hφ : ∀ x : K.X n, φ.f n x = r • x) (x : K.homology n) :
    homologyMap φ n x = r • x := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  have hc : cyclesMap φ n z = r • z := K.moduleCat_iCycles_injective n <| by
    rw [moduleCat_iCycles_cyclesMap_apply, hφ, map_smul]
  rw [moduleCat_homologyMap_homologyπ, hc, map_smul]

variable {K} in
/-- The degree-`n` component of a power of a chain endomorphism of a complex of modules is the
power of its degree-`n` component. -/
lemma moduleCat_pow_f (φ : K ⟶ K) (k : ℕ) :
    ((End.of φ ^ k).asHom.f n).hom = (φ.f n).hom ^ k := by
  simpa only [eval_map] using (eval _ c n).hom_map_asHom_pow (End.of φ) k

variable {K} in
/-- The map induced on degree-`n` homology by a power of a chain endomorphism of a complex of
modules is the power of the map it induces. -/
lemma moduleCat_homologyMap_pow (φ : K ⟶ K) (k : ℕ) :
    (homologyMap (End.of φ ^ k).asHom n).hom = (homologyMap φ n).hom ^ k := by
  simpa only [homologyFunctor_map] using (homologyFunctor _ c n).hom_map_asHom_pow (End.of φ) k

/-- The degree-`n` cycles of a complex of modules whose degree-`n` term is finite form a finite
set. -/
instance finite_cycles [Finite (K.X n)] : Finite (K.cycles n) :=
  .of_injective _ (K.moduleCat_iCycles_injective n)

/-- The degree-`n` homology of a complex of modules whose degree-`n` term is finite is a finite
set. -/
instance finite_homology [Finite (K.X n)] : Finite (K.homology n) :=
  .of_surjective _ (K.moduleCat_homologyπ_surjective n)

variable {K} in
/-- For a retract `h` of a complex of modules `K`, the map induced on degree-`n` homology by the
inclusion `h.i` is injective, with left inverse the map induced by `h.r`. -/
lemma _root_.CategoryTheory.Retract.homologyMap_i_injective
    {L : HomologicalComplex (ModuleCat R) c} (h : Retract L K) :
    Function.Injective (homologyMap h.i n) :=
  Function.LeftInverse.injective (g := homologyMap h.r n) fun x ↦ by
    rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, h.retract, homologyMap_id,
      ConcreteCategory.id_apply]

variable {K} in
/-- For a retract `h` of a complex of modules `K`, the map induced on degree-`n` homology by the
retraction `h.r` is surjective, with right inverse the map induced by `h.i`. -/
lemma _root_.CategoryTheory.Retract.homologyMap_r_surjective
    {L : HomologicalComplex (ModuleCat R) c} (h : Retract L K) :
    Function.Surjective (homologyMap h.r n) :=
  Function.RightInverse.surjective (g := homologyMap h.i n) fun x ↦ by
    rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, h.retract, homologyMap_id,
      ConcreteCategory.id_apply]

variable {K} in
/-- For a retract `h` of a complex of modules `K`, the map induced on degree-`n` homology by the
inclusion `h.i` has the same image as the map induced by the idempotent `h.r ≫ h.i`. -/
lemma _root_.CategoryTheory.Retract.range_homologyMap_i_eq_range_homologyMap_comp
    {L : HomologicalComplex (ModuleCat R) c} (h : Retract L K) :
    LinearMap.range (homologyMap h.i n).hom = LinearMap.range (homologyMap (h.r ≫ h.i) n).hom := by
  rw [homologyMap_comp, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (h.homologyMap_r_surjective n))]

/-- If `homologyMap (u ≫ v) n = r • 𝟙 _`, then `r` kills every class that `homologyMap u n`
kills. -/
theorem smul_eq_zero_of_homologyMap_comp_eq_smul_id {R : Type*} [CommRing R]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat R) c}
    (u : K ⟶ L) (v : L ⟶ K) (r : R) (n : ι) (huv : homologyMap (u ≫ v) n = r • 𝟙 _)
    {z : K.homology n} (hz : (homologyMap u n).hom z = 0) : r • z = 0 := by
  have h := congrArg (fun w ↦ w.hom z) huv
  simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero,
    ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply] at h
  exact h.symm

variable {n} in
/-- A degree-`n` cycle of a homological complex of modules has zero homology class exactly when it
is a boundary, the image of an element of the term of degree `c.prev n`. -/
lemma moduleCat_homologyπ_eq_zero_iff {m : ι} (hm : c.prev n = m) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ y : K.X m, K.toCycles m n y = z := by
  refine ⟨(ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles m n) (K.homologyπ n) (K.toCycles_comp_homologyπ m n))
    (K.homologyIsCokernel m n hm)) z, ?_⟩
  rintro ⟨y, rfl⟩
  rw [← ModuleCat.comp_apply, toCycles_comp_homologyπ]
  rfl

variable {n} in
/-- A degree-`n` cycle of a homological complex of modules with zero homology class vanishes when
no differential enters degree `n`, for instance in degree zero of an `ℕ`-indexed cochain complex:
there are no boundaries. -/
lemma moduleCat_eq_zero_of_homologyπ_eq_zero (hn : ¬ c.Rel (c.prev n) n) (z : K.cycles n)
    (hz : K.homologyπ n z = 0) : z = 0 := by
  have := K.isIso_homologyπ (c.prev n) n rfl (K.shape _ _ hn)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance (hz.trans (map_zero _).symm)

variable {n} in
/-- Two degree-`n` cycles of a complex of modules have the same homology class exactly when the
difference of their underlying elements is a boundary, the image of an element of the term of
degree `c.prev n`. -/
lemma moduleCat_homologyπ_eq_iff {m : ι} (hm : c.prev n = m) (z w : K.cycles n) :
    K.homologyπ n z = K.homologyπ n w ↔ ∃ y : K.X m, K.d m n y = K.iCycles n z - K.iCycles n w := by
  rw [← sub_eq_zero, ← map_sub, K.moduleCat_homologyπ_eq_zero_iff hm]
  refine exists_congr fun y ↦ ?_
  rw [← (K.moduleCat_iCycles_injective n).eq_iff, map_sub, moduleCat_iCycles_toCycles_apply]

variable {n} in
/-- A degree-`n` cycle of a homological complex of modules has zero homology class exactly when its
underlying element is the image of the differential from the term of degree `c.prev n`. -/
lemma moduleCat_homologyπ_eq_zero_iff_exists_d_eq {m : ι} (hm : c.prev n = m) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ y : K.X m, K.d m n y = K.iCycles n z := by
  rw [K.moduleCat_homologyπ_eq_zero_iff hm]
  refine exists_congr fun y ↦ ?_
  rw [← (K.moduleCat_iCycles_injective n).eq_iff, moduleCat_iCycles_toCycles_apply]

variable {n} in
/-- The class of a degree-`n` cycle `z` of a complex of modules, read in the explicit homology
`ker d ⧸ range d` of the short complex `K.sc' i n k`, is the quotient class of the underlying
element of `z`. -/
lemma moduleCatHomologyIso_homologyIsoSc'_homologyπ {i k : ι} (hi : c.prev n = i)
    (hk : c.next n = k) (z : K.cycles n) :
    (K.sc' i n k).moduleCatHomologyIso.hom ((K.homologyIsoSc' i n k hi hk).hom (K.homologyπ n z)) =
      Submodule.Quotient.mk ⟨K.iCycles n z, K.moduleCat_d_iCycles_apply n k z⟩ := by
  have hπ := ConcreteCategory.congr_hom
    (K.π_homologyIsoSc'_hom_assoc i n k hi hk (K.sc' i n k).moduleCatHomologyIso.hom) z
  have hz := ConcreteCategory.congr_hom (K.cyclesIsoSc'_hom_iCycles i n k hi hk) z
  simp only [ShortComplex.π_moduleCatCyclesIso_hom, ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
  simp only [← ShortComplex.moduleCatCyclesIso_hom_i, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hz
  rw [hπ, ShortComplex.moduleCatLeftHomologyData_π_hom, Submodule.mkQ_apply]
  congr 1
  exact Subtype.ext hz

variable {n} in
/-- An element `x` of `K.X n` killed by the differential `K.d n m` out of degree `n`, as a cycle
of degree `n`. -/
noncomputable def moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨x, by subst hm; exact hx⟩

/-- The cycle `K.moduleCatCyclesMk x m hm hx` has underlying element `x`. -/
@[simp]
lemma iCycles_moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.iCycles n (K.moduleCatCyclesMk x m hm hx) = x :=
  (K.sc n).moduleCatCyclesIso_inv_iCycles_apply _

variable {n} in
/-- A scalar kills the degree-`n` homology of a complex of modules exactly when it carries the
elements of `K.X n` killed by the differential to boundaries. -/
lemma forall_smul_homology_eq_zero_iff {l m : ι} (hl : c.prev n = l) (hm : c.next n = m) (r : R) :
    (∀ x : K.homology n, r • x = 0) ↔
      ∀ z : K.X n, K.d n m z = 0 → ∃ w : K.X l, K.d l n w = r • z := by
  refine ⟨fun h z hz ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq hl
      (r • K.moduleCatCyclesMk z m hm hz)).mp (by rw [map_smul, h])
    exact ⟨w, by rw [hw, map_smul, iCycles_moduleCatCyclesMk]⟩
  · obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
    rw [← map_smul, K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq hl, map_smul]
    exact h _ (K.moduleCat_d_iCycles_apply n m z)

section HomologyClass

variable {n} {m : ι} (hm : c.next n = m) {Z : Type*} [AddCommGroup Z] [Module R Z]
  (j : Z →ₗ[R] K.X n) (hj : ∀ z, K.d n m (j z) = 0)

/-- The homology class map of a linear map `j` into the degree-`n` term of a complex of modules
whose values are cycles. The source of `j` need not be a submodule of a module identified with the
term, so subcomplexes are covered. -/
noncomputable def moduleCatHomologyClass : Z →ₗ[R] K.homology n :=
  (K.homologyπ n).hom ∘ₗ (K.sc n).moduleCatCyclesIso.inv.hom ∘ₗ
    j.codRestrict _ fun z ↦ by subst hm; exact hj z

/-- The class of `z` is the homology class of the cycle `j z`. -/
lemma moduleCatHomologyClass_apply (z : Z) :
    K.moduleCatHomologyClass hm j hj z =
      K.homologyπ n (K.moduleCatCyclesMk (j z) m hm (hj z)) :=
  (rfl)

/-- If every degree-`n` cycle is a value of `j`, then every homology class is the class of an
element. -/
lemma moduleCatHomologyClass_surjective (h : ∀ x : K.X n, K.d n m x = 0 → ∃ z, j z = x) :
    Function.Surjective (K.moduleCatHomologyClass hm j hj) := by
  intro x
  obtain ⟨y, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  obtain ⟨z, hz⟩ := h (K.iCycles n y) <| by
    subst hm
    exact K.moduleCat_d_iCycles_apply n _ y
  refine ⟨z, ?_⟩
  rw [moduleCatHomologyClass_apply]
  congr 1
  apply K.moduleCat_iCycles_injective n
  rw [iCycles_moduleCatCyclesMk, hz]

/-- The class of `z` vanishes exactly when `j z` is a boundary, the image of an element of the
term of degree `c.prev n`. -/
lemma moduleCatHomologyClass_eq_zero_iff {p : ι} (hp : c.prev n = p) (z : Z) :
    K.moduleCatHomologyClass hm j hj z = 0 ↔ ∃ y : K.X p, K.d p n y = j z := by
  rw [moduleCatHomologyClass_apply, ← map_zero (K.homologyπ n).hom,
    K.moduleCat_homologyπ_eq_iff hp, iCycles_moduleCatCyclesMk, map_zero, sub_zero]

variable {K} in
/-- A chain map `φ` sends the class of `z` to the class of `g z` when it carries `j z` to
`j' (g z)`. -/
lemma homologyMap_moduleCatHomologyClass {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    {Z' : Type*} [AddCommGroup Z'] [Module R Z'] (j' : Z' →ₗ[R] L.X n)
    (hj' : ∀ z, L.d n m (j' z) = 0) (g : Z →ₗ[R] Z') (h : ∀ z, φ.f n (j z) = j' (g z)) (z : Z) :
    homologyMap φ n (K.moduleCatHomologyClass hm j hj z) =
      L.moduleCatHomologyClass hm j' hj' (g z) := by
  rw [moduleCatHomologyClass_apply, moduleCatHomologyClass_apply, ← ModuleCat.comp_apply,
    homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply L.moduleCat_iCycles_injective n
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk,
    iCycles_moduleCatCyclesMk, h]

end HomologyClass

section KerHomologyClass

/-- In a complex of modules the image of the incoming differential `K.d p n` is contained in the
kernel of the outgoing differential `K.d n m`. -/
theorem range_d_le_ker_d (p m : ι) :
    LinearMap.range (K.d p n).hom ≤ LinearMap.ker (K.d n m).hom := by
  rintro _ ⟨x, rfl⟩
  exact K.d_comp_d_apply _ _ _ x

/-- A degree-`n` cycle of a complex of modules, as an element of the kernel of the differential
`K.d n m`. -/
noncomputable def moduleCatCyclesToKer (m : ι) : K.cycles n →ₗ[R] LinearMap.ker (K.d n m).hom :=
  (K.iCycles n).hom.codRestrict _ fun y ↦ by
    exact K.moduleCat_d_iCycles_apply n m y

/-- The element of the kernel of `K.d n m` given by a cycle `y` is `K.iCycles n y`. -/
@[simp]
lemma coe_moduleCatCyclesToKer (m : ι) (y : K.cycles n) :
    (K.moduleCatCyclesToKer n m y : K.X n) = K.iCycles n y :=
  (rfl)

variable {n} {m : ι} (hm : c.next n = m)

/-- The homology class of an element of the kernel of the outgoing differential `K.d n m`. -/
noncomputable def moduleCatKerHomologyClass : LinearMap.ker (K.d n m).hom →ₗ[R] K.homology n :=
  K.moduleCatHomologyClass hm (Submodule.subtype _) fun z ↦ LinearMap.mem_ker.1 z.property

/-- The kernel class map is the homology class map of the kernel's inclusion into the term. -/
lemma moduleCatKerHomologyClass_eq_moduleCatHomologyClass :
    K.moduleCatKerHomologyClass hm =
      K.moduleCatHomologyClass hm (Submodule.subtype _) (fun z ↦ z.property) :=
  (rfl)

/-- The kernel class of `z` is the homology class of `z` as a cycle. -/
lemma moduleCatKerHomologyClass_apply (z : LinearMap.ker (K.d n m).hom) :
    K.moduleCatKerHomologyClass hm z =
      K.homologyπ n (K.moduleCatCyclesMk z m hm (LinearMap.mem_ker.1 z.property)) :=
  (rfl)

/-- The homology class of the kernel element given by a cycle `y` is the class of `y`. -/
@[simp]
lemma moduleCatKerHomologyClass_moduleCatCyclesToKer (y : K.cycles n) :
    K.moduleCatKerHomologyClass hm (K.moduleCatCyclesToKer n m y) = K.homologyπ n y := by
  rw [moduleCatKerHomologyClass, moduleCatHomologyClass_apply]
  congr 1
  exact K.moduleCat_iCycles_injective _
    ((K.iCycles_moduleCatCyclesMk _ _ _ _ _).trans (K.coe_moduleCatCyclesToKer n m y))

/-- Every homology class is the class of an element of the kernel of the outgoing differential. -/
lemma moduleCatKerHomologyClass_surjective :
    Function.Surjective (K.moduleCatKerHomologyClass hm) := by
  rw [moduleCatKerHomologyClass]
  exact K.moduleCatHomologyClass_surjective hm _ _ fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩

include hm in
/-- If the outgoing differential `K.d n m` is injective, the homology in degree `n` vanishes: the
only cycle is zero. -/
theorem isZero_homology_of_injective_d (h : Function.Injective (K.d n m).hom) :
    IsZero (K.homology n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := K.moduleCatKerHomologyClass_surjective hm a
  obtain ⟨b, rfl⟩ := K.moduleCatKerHomologyClass_surjective hm b
  congr 1
  exact Subtype.ext <| h <|
    (LinearMap.mem_ker.1 a.property).trans (LinearMap.mem_ker.1 b.property).symm

variable {K} in
/-- A chain map `φ` sends the homology class of an element `z` of the kernel of `K.d n m` to the
homology class of `φ z`. -/
@[simp]
lemma homologyMap_moduleCatKerHomologyClass {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (z : LinearMap.ker (K.d n m).hom) :
    homologyMap φ n (K.moduleCatKerHomologyClass hm z) =
      L.moduleCatKerHomologyClass hm
        ⟨φ.f n z, φ.d_apply_eq_zero_of_d_apply_eq_zero n m z z.property⟩ := by
  rw [moduleCatKerHomologyClass, moduleCatKerHomologyClass]
  exact homologyMap_moduleCatHomologyClass hm _ _ φ _ _
    ((φ.f n).hom.restrict (φ.d_apply_eq_zero_of_d_apply_eq_zero n m)) (fun _ ↦ rfl) z

/-- The homology class of an element of the kernel of `K.d n m` vanishes if and only if the element
is a boundary. -/
lemma moduleCatKerHomologyClass_eq_zero_iff {p : ι} (hp : c.prev n = p)
    (z : LinearMap.ker (K.d n m).hom) :
    K.moduleCatKerHomologyClass hm z = 0 ↔ ∃ y : K.X p, K.d p n y = z := by
  rw [moduleCatKerHomologyClass, K.moduleCatHomologyClass_eq_zero_iff _ _ _ hp,
    Submodule.subtype_apply]

/-- Two cycles have the same homology class if and only if their difference is a boundary. -/
lemma moduleCatKerHomologyClass_eq_iff {p : ι} (hp : c.prev n = p)
    (z z' : LinearMap.ker (K.d n m).hom) :
    K.moduleCatKerHomologyClass hm z = K.moduleCatKerHomologyClass hm z' ↔
      ∃ y : K.X p, K.d p n y = (z : K.X n) - z' := by
  rw [← sub_eq_zero, ← map_sub, K.moduleCatKerHomologyClass_eq_zero_iff hm hp, Submodule.coe_sub]

/-- Changing a cycle by a boundary does not change its homology class. -/
lemma moduleCatKerHomologyClass_sub_d {p : ι} (hp : c.prev n = p) (x : K.X n) (y : K.X p)
    (h₁ : K.d n m (x - K.d p n y) = 0) (h₂ : K.d n m x = 0) :
    K.moduleCatKerHomologyClass hm ⟨x - K.d p n y, h₁⟩ = K.moduleCatKerHomologyClass hm ⟨x, h₂⟩ :=
  (K.moduleCatKerHomologyClass_eq_iff hm hp _ _).2 ⟨-y, by rw [map_neg, sub_sub_cancel_left]⟩

/-- The boundaries, the cycles and the homology in degree `n` form an exact sequence: the kernel
of the homology class map on the kernel of `K.d n m` is the image of the incoming differential. -/
theorem exact_inclusion_moduleCatKerHomologyClass {p : ι} (hp : c.prev n = p) :
    Function.Exact (Submodule.inclusion (K.range_d_le_ker_d n p m))
      (K.moduleCatKerHomologyClass hm) := by
  intro z
  rw [K.moduleCatKerHomologyClass_eq_zero_iff hm hp]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨_, y, rfl⟩, Subtype.ext hy⟩
  · rintro ⟨⟨_, y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩

include hm in
/-- If the homology in degree `n` and the next term `K.X m` of a complex of modules are
torsion-free, then the cokernel of the incoming differential `K.d p n` is torsion-free. -/
theorem isTorsionFree_quotient_range_d {p : ι} (hp : c.prev n = p)
    [hX : Module.IsTorsionFree R (K.X m)] [Module.IsTorsionFree R (K.homology n)] :
    Module.IsTorsionFree R (K.X n ⧸ LinearMap.range (K.d p n).hom) := by
  refine Submodule.isTorsionFree_quotient_iff.mpr fun r y hr hy ↦ ?_
  have : Module.IsTorsionFree R (K.sc' p n m).X₃ := hX
  -- The differential of `y` is killed by `r`, so `y` is a cycle.
  let z : LinearMap.ker (K.d n m).hom :=
    ⟨y, ShortComplex.mem_ker_g_of_smul_mem_range_f (S := K.sc' p n m) hr hy⟩
  -- The class of `y` is killed by `r`, so it is zero and `y` is a boundary.
  have hz : r • K.moduleCatKerHomologyClass hm z = 0 := by
    rw [← map_smul]
    exact (K.exact_inclusion_moduleCatKerHomologyClass hm hp (r • z)).mpr ⟨⟨r • y, hy⟩, rfl⟩
  obtain ⟨w, hw⟩ := (K.exact_inclusion_moduleCatKerHomologyClass hm hp z).mp
    (hr.smul_eq_zero_iff_right.mp hz)
  obtain ⟨x, hx⟩ := w.property
  exact ⟨x, hx.trans (congrArg Subtype.val hw)⟩

/-- If every element of the term of degree `p` vanishes, the image of the differential `K.d p n`
is zero. -/
theorem range_d_eq_bot_of_forall_eq_zero {p : ι} (h : ∀ y : K.X p, y = 0) :
    LinearMap.range (K.d p n).hom = ⊥ :=
  LinearMap.range_eq_bot.2 (LinearMap.ext fun y ↦ by rw [h y, map_zero, LinearMap.zero_apply])

variable {p : ι} (hp : c.prev n = p) {N : Type*} [AddCommGroup N] [Module R N]
  (ψ : LinearMap.ker (K.d n m).hom →ₗ[R] N) (hψ : Function.Surjective ψ)
  (hker : ∀ z, ψ z = 0 ↔ (z : K.X n) ∈ LinearMap.range (K.d p n).hom)

/-- **Homology from a presentation of the cycles.** If a surjective linear map `ψ` on the kernel
of the outgoing differential `K.d n m` vanishes exactly on the image of the incoming differential
`K.d p n`, then the homology in degree `n` is linearly equivalent to the target of `ψ`, by the
equivalence sending the class of `z` to `ψ z`
(`HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass`). -/
noncomputable def homologyLinearEquivOfSurjective : K.homology n ≃ₗ[R] N :=
  ((K.moduleCatKerHomologyClass hm).quotKerEquivOfSurjective
    (K.moduleCatKerHomologyClass_surjective hm)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      ext z
      rw [LinearMap.mem_ker, LinearMap.mem_ker,
        K.exact_inclusion_moduleCatKerHomologyClass hm hp z, hker]
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩) ≪≫ₗ
    ψ.quotKerEquivOfSurjective hψ

/-- The equivalence `HomologicalComplex.homologyLinearEquivOfSurjective` sends the homology class
of `z` to `ψ z`. -/
@[simp]
theorem homologyLinearEquivOfSurjective_moduleCatKerHomologyClass
    (z : LinearMap.ker (K.d n m).hom) :
    K.homologyLinearEquivOfSurjective hm hp ψ hψ hker (K.moduleCatKerHomologyClass hm z) =
      ψ z := by
  have h : ((K.moduleCatKerHomologyClass hm).quotKerEquivOfSurjective
      (K.moduleCatKerHomologyClass_surjective hm)).symm (K.moduleCatKerHomologyClass hm z) =
      Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [homologyLinearEquivOfSurjective, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

variable {M : Type*} [AddCommGroup M] [Module R M] (e : K.X n ≃ₗ[R] M × M)
  (he : ∀ x, K.d n m x = 0 ↔ (e x).1 + (e x).2 = 0) (h₀ : K.d p n = 0)

/-- **Homology of an antidiagonal.** If the linear equivalence `e : K.X n ≃ₗ[R] M × M` carries the
kernel of the outgoing differential `K.d n m` onto the antidiagonal `{(a, -a)}` and the incoming
differential `K.d p n` vanishes, then the homology in degree `n` is `M`, by the equivalence
sending the class of `z` to the first coordinate of `e z`
(`HomologicalComplex.homologyLinearEquivOfAddEqZero_moduleCatKerHomologyClass`). -/
noncomputable def homologyLinearEquivOfAddEqZero : K.homology n ≃ₗ[R] M :=
  K.homologyLinearEquivOfSurjective hm hp
    (LinearMap.fst R M M ∘ₗ e.toLinearMap ∘ₗ Submodule.subtype _)
    (fun a ↦ ⟨⟨e.symm (a, -a), LinearMap.mem_ker.2 ((he _).2 (by simp))⟩, by simp⟩)
    (fun z ↦ by
      rw [h₀, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot]
      have hz := (he z).1 (LinearMap.mem_ker.1 z.property)
      refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        LinearMap.fst_apply] at h
      rw [← e.map_eq_zero_iff]
      exact Prod.ext h (by simpa [h] using hz))

/-- The equivalence `HomologicalComplex.homologyLinearEquivOfAddEqZero` sends the homology class
of `z` to the first coordinate of `e z`. -/
@[simp]
theorem homologyLinearEquivOfAddEqZero_moduleCatKerHomologyClass
    (z : LinearMap.ker (K.d n m).hom) :
    K.homologyLinearEquivOfAddEqZero hm hp e he h₀ (K.moduleCatKerHomologyClass hm z) =
      (e z).1 :=
  K.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass hm hp _ _ _ z

end KerHomologyClass

section CochainPresentation

variable (K : CochainComplex (ModuleCat R) ℕ)
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
variable (Z B : ∀ n, Submodule R (V n))
variable (e : ∀ n, K.X n ≅ ModuleCat.of R (V n))
variable (hZ : ∀ (n : ℕ) (z : V n),
  z ∈ Z n ↔ K.d n (n + 1) ((e n).inv z) = 0)
variable (hB : ∀ (n : ℕ) (z : V n),
  z ∈ B n ↔ ∃ y : K.X ((ComplexShape.up ℕ).prev n),
    K.d ((ComplexShape.up ℕ).prev n) n y = (e n).inv z)

section Differential

variable {V e} (δ : ∀ n, V n →ₗ[R] V (n + 1))
  (hδ : ∀ n, K.d n (n + 1) ≫ (e (n + 1)).hom = (e n).hom ≫ ModuleCat.ofHom (δ n))
include hδ

/-- If the differential is `δ` under the identifications `e` of the terms, then an element of
`V n` is killed by `δ n` exactly when the differential kills its transport into the complex. -/
lemma moduleCat_d_inv_eq_zero_iff {n : ℕ} (z : V n) :
    K.d n (n + 1) ((e n).inv z) = 0 ↔ δ n z = 0 := by
  have h := ConcreteCategory.congr_hom (hδ n) ((e n).inv z)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.ofHom_apply] at h
  rw [← h]
  exact ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ by
    rw [← Iso.hom_inv_id_apply (e (n + 1)) (K.d n (n + 1) _), h0, map_zero]⟩

/-- If the differential is `δ` under the identifications `e` of the terms, and `B` consists of
`0` in degree zero and of the image of `δ n` in degree `n + 1`, then `B` consists exactly of the
elements whose transport into the complex is in the image of the incoming differential. -/
lemma moduleCat_mem_iff_exists_d_eq_inv (hB₀ : B 0 = ⊥)
    (hB_succ : ∀ n, B (n + 1) = LinearMap.range (δ n)) (n : ℕ) (z : V n) :
    z ∈ B n ↔ ∃ y : K.X ((ComplexShape.up ℕ).prev n),
      K.d ((ComplexShape.up ℕ).prev n) n y = (e n).inv z := by
  cases n with
  | zero =>
    rw [hB₀, Submodule.mem_bot, CochainComplex.prev_nat_zero, K.shape 0 0 (by simp)]
    refine ⟨fun hz ↦ ⟨0, by rw [hz, map_zero, map_zero]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    rw [← Iso.inv_hom_id_apply (e 0) z, ← hy]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  | succ n =>
    have h (y : K.X n) : (e (n + 1)).hom (K.d n (n + 1) y) = δ n ((e n).hom y) := by
      rw [← ModuleCat.comp_apply, hδ n, ModuleCat.comp_apply, ModuleCat.ofHom_apply]
    rw [hB_succ, LinearMap.mem_range, CochainComplex.prev_nat_succ]
    constructor
    · rintro ⟨ψ, rfl⟩
      refine ⟨(e n).inv ψ, ?_⟩
      rw [← Iso.hom_inv_id_apply (e (n + 1)) (K.d n (n + 1) _), h, Iso.inv_hom_id_apply]
    · rintro ⟨y, hy⟩
      exact ⟨(e n).hom y, by rw [← h, hy, Iso.inv_hom_id_apply]⟩

end Differential

/-- The linear map sending a cocycle of a cochain complex of modules to its cohomology class, the
homology class map of the cocycles transported through the chosen identifications of the terms. -/
noncomputable def moduleCatCohomologyClassOfIso (n : ℕ) : Z n →ₗ[R] K.homology n :=
  K.moduleCatHomologyClass (CochainComplex.next ℕ n) ((e n).inv.hom ∘ₗ (Z n).subtype)
    fun z ↦ (hZ n z.val).1 z.property

/-- The class of a cocycle is the homology class of the cocycle transported into the complex. -/
lemma moduleCatCohomologyClassOfIso_apply (n : ℕ) (z : Z n) :
    K.moduleCatCohomologyClassOfIso V Z e hZ n z =
      K.homologyπ n (K.moduleCatCyclesMk ((e n).inv z.val) (n + 1) (CochainComplex.next ℕ n)
        ((hZ n z.val).1 z.property)) :=
  (rfl)

/-- The class of a cocycle `z` is the homology class of any cycle whose underlying element
corresponds to `z` under the identification of the term. -/
lemma moduleCatCohomologyClassOfIso_eq_homologyπ {n : ℕ} (z : Z n) (y : K.cycles n)
    (hy : (e n).hom (K.iCycles n y) = z.val) :
    K.moduleCatCohomologyClassOfIso V Z e hZ n z = K.homologyπ n y := by
  rw [moduleCatCohomologyClassOfIso_apply]
  congr 1
  apply K.moduleCat_iCycles_injective n
  rw [iCycles_moduleCatCyclesMk, ← hy, Iso.hom_inv_id_apply]

/-- Every cohomology class of a cochain complex of modules is represented by a cocycle. -/
lemma moduleCatCohomologyClassOfIso_surjective (n : ℕ) :
    Function.Surjective (K.moduleCatCohomologyClassOfIso V Z e hZ n) :=
  K.moduleCatHomologyClass_surjective _ _ _ fun x hx ↦
    ⟨⟨(e n).hom x, (hZ n _).2 (by rwa [Iso.hom_inv_id_apply])⟩, Iso.hom_inv_id_apply (e n) x⟩

/-- A cocycle has zero class exactly when its underlying element is in the image of the incoming
differential from the degree preceding it. -/
lemma moduleCatCohomologyClassOfIso_eq_zero_iff_exists {n m : ℕ}
    (hm : (ComplexShape.up ℕ).prev n = m) (z : Z n) :
    K.moduleCatCohomologyClassOfIso V Z e hZ n z = 0 ↔
      ∃ y, K.d m n y = (e n).inv z.val :=
  K.moduleCatHomologyClass_eq_zero_iff _ _ _ hm z

include hB

/-- The class of a cocycle is zero exactly when its underlying element is a coboundary. -/
lemma moduleCatCohomologyClassOfIso_eq_zero_iff (n : ℕ) (z : Z n) :
    K.moduleCatCohomologyClassOfIso V Z e hZ n z = 0 ↔ z.val ∈ B n := by
  rw [K.moduleCatCohomologyClassOfIso_eq_zero_iff_exists V Z e hZ rfl]
  exact (hB n z.val).symm

/-- Two cocycles represent the same cohomology class exactly when their difference is a
coboundary. -/
lemma moduleCatCohomologyClassOfIso_eq_iff (n : ℕ) (z w : Z n) :
    K.moduleCatCohomologyClassOfIso V Z e hZ n z =
        K.moduleCatCohomologyClassOfIso V Z e hZ n w ↔ (z - w).val ∈ B n := by
  rw [← sub_eq_zero, ← map_sub, moduleCatCohomologyClassOfIso_eq_zero_iff K V Z B e hZ hB]

end CochainPresentation

section ChainPresentation

variable (K : ChainComplex (ModuleCat R) ℕ) {M : Type*} [AddCommGroup M] [Module R M]
  {D : ℕ → Submodule R M} (e : ∀ q, K.X q ≃ₗ[R] D q) (δ : M →ₗ[R] M)
  (hd : ∀ (q : ℕ) (x : K.X (q + 1)), (e q (K.d (q + 1) q x) : M) = δ (e (q + 1) x))
include hd

/-- If the terms of a chain complex of modules are identified by `e` with submodules `D q` of a
module `M` and the differential is the restriction of an endomorphism `δ` of `M`, then an element
of `D q` killed by `δ` is, transported into the complex, killed by every differential out of
degree `q`. -/
lemma moduleCat_d_symm_eq_zero_of_mem_ker {q : ℕ} (l : ℕ) (z : D q) (hz : δ z = 0) :
    K.d q l ((e q).symm z) = 0 := by
  by_cases hl : (ComplexShape.down ℕ).Rel q l
  · obtain rfl : l + 1 = q := hl
    refine (e l).injective (Subtype.ext ?_)
    rw [hd, LinearEquiv.apply_symm_apply, hz, map_zero, ZeroMemClass.coe_zero]
  · simp [K.shape _ _ hl]

/-- The homology class map of the cycles `D q ⊓ ker δ` of a chain complex of modules whose terms
are identified by `e` with submodules `D q` of a module `M` and whose differential is the
restriction of an endomorphism `δ` of `M`. -/
noncomputable def moduleCatHomologyClassOfSubmodule (q : ℕ) :
    ↥(D q ⊓ LinearMap.ker δ) →ₗ[R] K.homology q :=
  K.moduleCatHomologyClass rfl
    ((e q).symm.toLinearMap ∘ₗ Submodule.inclusion inf_le_left) fun z ↦
      K.moduleCat_d_symm_eq_zero_of_mem_ker e δ hd _ _ z.property.2

/-- The class map of the cycles `D q ⊓ ker δ` is the homology class map of their transport into
the complex. -/
lemma moduleCatHomologyClassOfSubmodule_eq_moduleCatHomologyClass (q : ℕ) :
    K.moduleCatHomologyClassOfSubmodule e δ hd q =
      K.moduleCatHomologyClass rfl
        ((e q).symm.toLinearMap ∘ₗ Submodule.inclusion inf_le_left) fun z ↦
          K.moduleCat_d_symm_eq_zero_of_mem_ker e δ hd _ _ z.property.2 :=
  (rfl)

/-- The class of `z` vanishes exactly when `z` is the image under `δ` of an element of
`D (q + 1)`. -/
lemma moduleCatHomologyClassOfSubmodule_eq_zero_iff {q : ℕ} (z : ↥(D q ⊓ LinearMap.ker δ)) :
    K.moduleCatHomologyClassOfSubmodule e δ hd q z = 0 ↔ ∃ b ∈ D (q + 1), δ b = z := by
  rw [moduleCatHomologyClassOfSubmodule_eq_moduleCatHomologyClass]
  refine (K.moduleCatHomologyClass_eq_zero_iff _ _ _ (ChainComplex.prev ℕ q) z).trans ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e (q + 1) y, (e (q + 1) y).property, ?_⟩
    rw [← hd, hy]
    simp
  · rintro ⟨b, hb, hbz⟩
    refine ⟨(e (q + 1)).symm ⟨b, hb⟩, (e q).injective (Subtype.ext ?_)⟩
    rw [hd, LinearEquiv.apply_symm_apply, hbz]
    simp

variable (h₀ : ∀ x ∈ D 0, δ x = 0)
include h₀

/-- If moreover `δ` kills `D 0`, an element of the term of degree `q` killed by the outgoing
differential is a cycle `D q ⊓ ker δ` through the identification `e`. -/
lemma coe_linearEquiv_mem_inf_ker {q : ℕ} (x : K.X q)
    (hx : K.d q ((ComplexShape.down ℕ).next q) x = 0) : (e q x : M) ∈ D q ⊓ LinearMap.ker δ := by
  refine Submodule.mem_inf.2 ⟨(e q x).property, ?_⟩
  cases q with
  | zero => exact h₀ _ (e 0 x).property
  | succ q =>
    rw [LinearMap.mem_ker, ← hd, K.d_apply_eq_zero_of_d_next_apply_eq_zero rfl hx q, map_zero,
      ZeroMemClass.coe_zero]

/-- If moreover `δ` kills `D 0`, every homology class is the class of a cycle `D q ⊓ ker δ`. -/
lemma moduleCatHomologyClassOfSubmodule_surjective (q : ℕ) :
    Function.Surjective (K.moduleCatHomologyClassOfSubmodule e δ hd q) := by
  rw [moduleCatHomologyClassOfSubmodule_eq_moduleCatHomologyClass]
  exact K.moduleCatHomologyClass_surjective _ _ _ fun x hx ↦
    ⟨⟨e q x, K.coe_linearEquiv_mem_inf_ker e δ hd h₀ x hx⟩, (e q).symm_apply_eq.2 (Subtype.ext rfl)⟩

/-- An element of the kernel of the outgoing differential, as a cycle `D q ⊓ ker δ` through the
identification `e`. -/
noncomputable def moduleCatKerToSubmodule (q : ℕ) :
    LinearMap.ker (K.d q ((ComplexShape.down ℕ).next q)).hom →ₗ[R] ↥(D q ⊓ LinearMap.ker δ) :=
  (Submodule.subtype _ ∘ₗ (e q).toLinearMap ∘ₗ Submodule.subtype _).codRestrict _ fun x ↦
    K.coe_linearEquiv_mem_inf_ker e δ hd h₀ (q := q) x.val (LinearMap.mem_ker.1 x.property)

/-- The cycle given by an element `x` of the kernel of the outgoing differential is `e x`. -/
@[simp]
lemma coe_moduleCatKerToSubmodule (q : ℕ)
    (x : LinearMap.ker (K.d q ((ComplexShape.down ℕ).next q)).hom) :
    (K.moduleCatKerToSubmodule e δ hd h₀ q x : M) = e q x :=
  (rfl)

/-- Every cycle `D q ⊓ ker δ` comes from the kernel of the outgoing differential. -/
lemma moduleCatKerToSubmodule_surjective (q : ℕ) :
    Function.Surjective (K.moduleCatKerToSubmodule e δ hd h₀ q) := fun z ↦
  ⟨⟨(e q).symm ⟨z, z.property.1⟩, K.moduleCat_d_symm_eq_zero_of_mem_ker e δ hd _ _ z.property.2⟩,
    Subtype.ext (by simp)⟩

/-- The class of the cycle given by an element `x` of the kernel of the outgoing differential is
the homology class of `x`. -/
@[simp]
lemma moduleCatHomologyClassOfSubmodule_moduleCatKerToSubmodule (q : ℕ)
    (x : LinearMap.ker (K.d q ((ComplexShape.down ℕ).next q)).hom) :
    K.moduleCatHomologyClassOfSubmodule e δ hd q (K.moduleCatKerToSubmodule e δ hd h₀ q x) =
      K.moduleCatKerHomologyClass rfl x := by
  rw [moduleCatHomologyClassOfSubmodule, moduleCatKerHomologyClass, moduleCatHomologyClass_apply,
    moduleCatHomologyClass_apply]
  congr 1
  apply K.moduleCat_iCycles_injective q
  rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  exact (e q).symm_apply_eq.2 (Subtype.ext rfl)

variable {q : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
  (ψ : ↥(D q ⊓ LinearMap.ker δ) →ₗ[R] N) (hψ : Function.Surjective ψ)
  (hker : ∀ z, ψ z = 0 ↔ ∃ b ∈ D (q + 1), δ b = z)

/-- **Homology from a presentation of the cycles by submodules.** If a surjective linear map `ψ`
on the cycles `D q ⊓ ker δ` vanishes exactly on `δ (D (q + 1))`, then the homology in degree `q`
is linearly equivalent to the target of `ψ`, by the equivalence sending the class of `z` to `ψ z`
(`HomologicalComplex.homologyLinearEquivOfSubmodule_moduleCatHomologyClassOfSubmodule`). -/
noncomputable def homologyLinearEquivOfSubmodule : K.homology q ≃ₗ[R] N :=
  K.homologyLinearEquivOfSurjective rfl (ChainComplex.prev ℕ q)
    (ψ ∘ₗ K.moduleCatKerToSubmodule e δ hd h₀ q)
    (hψ.comp (K.moduleCatKerToSubmodule_surjective e δ hd h₀ q)) fun x ↦ by
      rw [LinearMap.comp_apply, hker, ← K.moduleCatHomologyClassOfSubmodule_eq_zero_iff e δ hd,
        moduleCatHomologyClassOfSubmodule_moduleCatKerToSubmodule,
        moduleCatKerHomologyClass,
        moduleCatHomologyClass_eq_zero_iff _ _ _ _ (ChainComplex.prev ℕ q), LinearMap.mem_range]
      simp only [Submodule.subtype_apply]

/-- The equivalence `HomologicalComplex.homologyLinearEquivOfSubmodule` sends the class of a
cycle `z` to `ψ z`. -/
@[simp]
theorem homologyLinearEquivOfSubmodule_moduleCatHomologyClassOfSubmodule
    (z : ↥(D q ⊓ LinearMap.ker δ)) :
    K.homologyLinearEquivOfSubmodule e δ hd h₀ ψ hψ hker
        (K.moduleCatHomologyClassOfSubmodule e δ hd q z) = ψ z := by
  obtain ⟨x, rfl⟩ := K.moduleCatKerToSubmodule_surjective e δ hd h₀ q z
  rw [moduleCatHomologyClassOfSubmodule_moduleCatKerToSubmodule, homologyLinearEquivOfSubmodule,
    homologyLinearEquivOfSurjective_moduleCatKerHomologyClass, LinearMap.comp_apply]

end ChainPresentation

variable {n} in
/-- Every degree-`n` homology class of a complex of modules is the class of an element killed by
the differential out of degree `n`. -/
lemma exists_homologyπ_moduleCatCyclesMk_eq (m : ι) (hm : c.next n = m) (z : K.homology n) :
    ∃ (x : K.X n) (hx : K.d n m x = 0), K.homologyπ n (K.moduleCatCyclesMk x m hm hx) = z := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n z
  have hz : K.d n m (K.iCycles n z) = 0 := K.moduleCat_d_iCycles_apply n m z
  exact ⟨_, hz,
    congrArg _ (K.moduleCat_iCycles_injective n (iCycles_moduleCatCyclesMk _ _ _ _ _ _))⟩

variable {n} in
/-- If the degree-`n` homology of a complex of modules is finitely generated, there are finitely
many cycles `v i` of degree `n` such that every cycle of degree `n` is a linear combination of
them up to a boundary, the image of an element of the term of degree `p = c.prev n`. -/
lemma exists_fin_moduleCat_cycles_generating (hK : Module.Finite R (K.homology n)) {p : ι}
    (hp : c.prev n = p) :
    ∃ (m : ℕ) (v : Fin m → K.X n), (∀ i l, K.d n l (v i) = 0) ∧
      ∀ x : K.X n, (∀ l, K.d n l x = 0) →
        ∃ (r : Fin m → R) (y : K.X p), ∑ i, r i • v i + K.d p n y = x := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := K.homology n)
  choose w hw using fun i ↦ K.moduleCat_homologyπ_surjective n (s i)
  refine ⟨m, fun i ↦ K.iCycles n (w i), fun i l ↦ ?_, fun x hx ↦ ?_⟩
  · exact K.moduleCat_d_iCycles_apply n l (w i)
  · set x' := K.moduleCatCyclesMk x _ rfl (hx _)
    have hmem : K.homologyπ n x' ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1 hmem
    have h0 : K.homologyπ n (x' - ∑ i, r i • w i) = 0 := by
      simp [map_sub, map_sum, map_smul, hw, hr]
    obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_zero_iff hp _).1 h0
    refine ⟨r, y, ?_⟩
    have hy' := congrArg (K.iCycles n) hy
    rw [moduleCat_iCycles_toCycles_apply] at hy'
    rw [hy', map_sub, map_sum, HomologicalComplex.iCycles_moduleCatCyclesMk]
    simp

variable {n} in
/-- A finite sum of cycles built by `moduleCatCyclesMk` is the cycle built from the sum. -/
lemma sum_moduleCatCyclesMk {κ : Type*} (s : Finset κ) (x : κ → K.X n) (m : ι)
    (hm : c.next n = m) (hx : ∀ i, K.d n m (x i) = 0) :
    ∑ i ∈ s, K.moduleCatCyclesMk (x i) m hm (hx i) =
      K.moduleCatCyclesMk (∑ i ∈ s, x i) m hm
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ hx i) :=
  K.moduleCat_iCycles_injective n (by simp only [map_sum, iCycles_moduleCatCyclesMk])

variable {n} in
/-- Two degree-`n` cycles of a complex of modules whose difference is a boundary have the same
homology class. -/
lemma moduleCat_homologyπ_eq_of_iCycles_sub_eq_d {z w : K.cycles n} {m : ι} (b : K.X m)
    (h : K.iCycles n z - K.iCycles n w = K.d m n b) : K.homologyπ n z = K.homologyπ n w := by
  have hb : z - w = K.toCycles m n b := K.moduleCat_iCycles_injective n <| by
    rw [map_sub, h, moduleCat_iCycles_toCycles_apply]
  rw [← sub_eq_zero, ← map_sub, hb, ← ModuleCat.comp_apply, toCycles_comp_homologyπ]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

variable {K} in
/-- **Homology classes of a union of subcomplexes.** Let `φ i : L i ⟶ K` be chain maps of
complexes of modules that are injective in degree `c.next n`, and suppose every element of `K.X n`
comes from some `L i`. Then every degree-`n` homology class of `K` comes from some `L i`. -/
theorem exists_homologyMap_eq_of_injective {κ : Type*}
    {L : κ → HomologicalComplex (ModuleCat R) c} (φ : ∀ i, L i ⟶ K)
    (hφ : ∀ i, Function.Injective ((φ i).f (c.next n)))
    (h : ∀ x : K.X n, ∃ i y, (φ i).f n y = x) (z : K.homology n) :
    ∃ i y, homologyMap (φ i) n y = z := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n z
  obtain ⟨i, y, hy⟩ := h (K.iCycles n z)
  -- the lift `y` of the cycle is again a cycle, since its differential maps to zero injectively
  have hdy : (L i).d n (c.next n) y = 0 := hφ i <| by
    rw [← Hom.comm_apply, hy, map_zero, K.moduleCat_d_iCycles_apply]
  refine ⟨i, (L i).homologyπ n ((L i).moduleCatCyclesMk y _ rfl hdy), ?_⟩
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply K.moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, hy]

variable {K} in
/-- **Vanishing of homology classes in a union of subcomplexes.** Let `φ j : L j ⟶ K` be chain maps
of complexes of modules that are injective in degree `n`, and let `ψ j : L i ⟶ L j` be chain maps
compatible with them, defined for the indices `j` satisfying `P j`. Suppose every element of the
term of degree `c.prev n` of `K` comes from some `L j` with `P j`. Then a degree-`n` homology class
of `L i` that vanishes in `K` already vanishes in some `L j` with `P j`. -/
theorem exists_homologyMap_eq_zero_of_injective {κ : Type*}
    {L : κ → HomologicalComplex (ModuleCat R) c} (φ : ∀ j, L j ⟶ K)
    (hφ : ∀ j, Function.Injective ((φ j).f n)) {m : ι} (hm : c.prev n = m) {i : κ}
    {P : κ → Prop} (ψ : ∀ j, P j → (L i ⟶ L j)) (hψ : ∀ j hj, ψ j hj ≫ φ j = φ i)
    (h : ∀ x : K.X m, ∃ j, ∃ _ : P j, ∃ y, (φ j).f m y = x) (y : (L i).homology n)
    (hy : homologyMap (φ i) n y = 0) : ∃ j, ∃ hj : P j, homologyMap (ψ j hj) n y = 0 := by
  obtain ⟨z, rfl⟩ := (L i).moduleCat_homologyπ_surjective n y
  -- the image of the cycle `z` in `K` is the boundary of some `w`
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply,
    K.moduleCat_homologyπ_eq_zero_iff hm] at hy
  obtain ⟨w, hw⟩ := hy
  -- `w` comes from some `L j`, where its lift bounds the image of `z`
  obtain ⟨j, hj, w', rfl⟩ := h w
  refine ⟨j, hj, ?_⟩
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply,
    (L j).moduleCat_homologyπ_eq_zero_iff hm]
  refine ⟨w', (L j).moduleCat_iCycles_injective n (hφ j ?_)⟩
  -- push both cycles into `K`: naturality of the differential, then `hw` and compatibility `hψ`
  calc (φ j).f n ((L j).iCycles n ((L j).toCycles m n w'))
      = (φ j).f n ((L j).d m n w') := by
        rw [moduleCat_iCycles_toCycles_apply]
    _ = K.d m n ((φ j).f m w') := (Hom.comm_apply _ _ _ _).symm
    _ = K.iCycles n (K.toCycles m n ((φ j).f m w')) :=
      (moduleCat_iCycles_toCycles_apply _ _ _ _).symm
    _ = (φ i).f n ((L i).iCycles n z) := by
        rw [hw, moduleCat_iCycles_cyclesMap_apply]
    _ = (φ j).f n ((L j).iCycles n (cyclesMap (ψ j hj) n z)) := by
      rw [moduleCat_iCycles_cyclesMap_apply, ← ModuleCat.comp_apply ((ψ j hj).f n), ← comp_f, hψ]

variable {K n} in
/-- **Homology classes coming from a subcomplex.** Let `φ : L ⟶ K` be a chain map of complexes of
modules that is injective in degree `c.next n`. The class of a degree-`n` cycle `z` of `K` comes
from `L` exactly when `z` differs by a boundary `K.d m n v`, with `m = c.prev n`, from an element
of the image of `φ`. -/
theorem moduleCat_homologyπ_mem_range_homologyMap_iff {L : HomologicalComplex (ModuleCat R) c}
    (φ : L ⟶ K) (hφ : Function.Injective (φ.f (c.next n))) {m : ι} (hm : c.prev n = m)
    (z : K.cycles n) :
    K.homologyπ n z ∈ LinearMap.range (homologyMap φ n).hom ↔
      ∃ v : K.X m, K.iCycles n z - K.d m n v ∈ LinearMap.range (φ.f n).hom := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨v, x, hx⟩ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := L.moduleCat_homologyπ_surjective n y
    rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply, eq_comm,
      K.moduleCat_homologyπ_eq_iff hm] at hy
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, L.iCycles n y, by rw [hv, sub_sub_cancel, moduleCat_iCycles_cyclesMap_apply]⟩
  · -- The preimage `x` is a cycle, since its image is one and `φ` is injective in degree
    -- `c.next n`.
    have hdx : L.d n (c.next n) x = 0 := hφ <| by
      rw [map_zero, ← Hom.comm_apply, hx, map_sub, moduleCat_d_iCycles_apply, d_comp_d_apply,
        sub_zero]
    refine ⟨L.homologyπ n (L.moduleCatCyclesMk x _ rfl hdx), ?_⟩
    rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply]
    refine moduleCat_homologyπ_eq_of_iCycles_sub_eq_d K (-v) ?_
    rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, hx, map_neg]
    abel

variable {K} in
/-- A chain map of complexes of modules sends the class of a cycle to the class of its image. -/
lemma homologyMap_homologyπ_moduleCatCyclesMk {L : HomologicalComplex (ModuleCat R) c}
    (φ : K ⟶ L) {n : ι} (x : K.X n) (m : ι) (hm : c.next n = m) (hx : K.d n m x = 0) :
    (homologyMap φ n).hom ((K.homologyπ n).hom (K.moduleCatCyclesMk x m hm hx)) =
      (L.homologyπ n).hom (L.moduleCatCyclesMk ((φ.f n).hom x) m hm
        (by rw [Hom.comm_apply, hx, map_zero])) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homologyπ_naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  congr 1
  apply L.moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]

variable {K} in
/-- A chain map of complexes of modules that is a monomorphism in degree `j` reflects the vanishing
of the differential `K.X i ⟶ K.X j`: `x` is killed by it as soon as its image is. -/
lemma d_apply_eq_zero_of_d_f_apply_eq_zero {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    {i j : ι} [Mono (φ.f j)] {x : K.X i} (hx : L.d i j ((φ.f i).hom x) = 0) : K.d i j x = 0 :=
  (ModuleCat.mono_iff_injective (φ.f j)).1 inferInstance (by rw [map_zero, ← Hom.comm_apply, hx])

/-- **Local nilpotence passes to homology.** Let `φ` be a family of chain endomorphisms of a
complex of modules. If every element of the degree-`n` term is killed by all sufficiently long
composites of the maps `(φ i).f n`, then every degree-`n` homology class is killed by all
sufficiently long composites of the induced maps `homologyMap (φ i) n`. -/
theorem iSup_wordKer_homologyMap_eq_top {κ : Type*} (φ : κ → (K ⟶ K))
    (h : ⨆ d, Module.End.wordKer (fun i ↦ ((φ i).f n).hom) d = ⊤) :
    ⨆ d, Module.End.wordKer (fun i ↦ (homologyMap (φ i) n).hom) d = ⊤ := by
  -- The cycles form a submodule of `K.X n` on which the maps `(φ i).f n` restrict to
  -- `cyclesMap (φ i) n`, and the homology is a quotient of the cycles.
  refine Module.End.iSup_wordKer_eq_top_of_surjective (f := fun i ↦ (cyclesMap (φ i) n).hom)
    (fun i ↦ by rw [← ModuleCat.hom_comp, ← homologyπ_naturality, ModuleCat.hom_comp])
    (K.moduleCat_homologyπ_surjective n) ?_
  exact Module.End.iSup_wordKer_eq_top_of_injective
    (fun i ↦ by rw [← ModuleCat.hom_comp, cyclesMap_i, ModuleCat.hom_comp])
    (K.moduleCat_iCycles_injective n) h

/-- Components of a biproduct cochain lift have the prescribed coboundaries and difference. -/
lemma moduleCat_exists_components_of_biprod_lift {R : Type*} [Ring R]
    {A B C D : CochainComplex (ModuleCat R) ℕ}
    (r : A ⟶ C) (b : A ⟶ D) (t : C ⟶ B) (l : D ⟶ B)
    (p : ℕ) (x : (C ⊞ D).X p) (z : A.X (p + 1)) (a : B.X p)
    (hx : ((C ⊞ D).d p (p + 1)).hom x = ((biprod.lift r b).f (p + 1)).hom z)
    (ha : ((biprod.desc t (-l)).f p).hom x = a) :
    ∃ (u : C.X p) (v : D.X p),
      (C.d p (p + 1)).hom u = (r.f (p + 1)).hom z ∧
      (D.d p (p + 1)).hom v = (b.f (p + 1)).hom z ∧
      (t.f p).hom u - (l.f p).hom v = a := by
  refine ⟨((biprod.fst : C ⊞ D ⟶ C).f p).hom x,
    ((biprod.snd : C ⊞ D ⟶ D).f p).hom x, ?_, ?_, ?_⟩
  · have h := congrArg (((biprod.fst : C ⊞ D ⟶ C).f (p + 1)).hom) hx
    simpa only [← ConcreteCategory.comp_apply, ← HomologicalComplex.Hom.comm,
      ← HomologicalComplex.comp_f, biprod.lift_fst] using h
  · have h := congrArg (((biprod.snd : C ⊞ D ⟶ D).f (p + 1)).hom) hx
    simpa only [← ConcreteCategory.comp_apply, ← HomologicalComplex.Hom.comm,
      ← HomologicalComplex.comp_f, biprod.lift_snd] using h
  · simpa only [biprod.desc_eq, Preadditive.comp_neg, ← sub_eq_add_neg,
      HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using ha


end HomologicalComplex

namespace HomologicalComplex

/-! ### Linear equivalences intertwining the differentials up to a unit -/

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {C D : HomologicalComplex (ModuleCat R) c}

/-- If `D.d k' j' ∘ e_k = u • (e_j ∘ C.d k j)` for linear equivalences `e_j`, `e_k` and a unit `u`,
the boundaries of `D` in degree `j'` are the image under `e_j` of those of `C` in degree `j`. -/
theorem range_d_eq_map_of_linearEquiv {j k j' k' : ι} (eⱼ : C.X j ≃ₗ[R] D.X j')
    (eₖ : C.X k ≃ₗ[R] D.X k') {u : R} (hu : IsUnit u)
    (h : ∀ x, (D.d k' j').hom (eₖ x) = u • eⱼ ((C.d k j).hom x)) :
    LinearMap.range (D.d k' j').hom =
      (LinearMap.range (C.d k j).hom).map (eⱼ : C.X j →ₗ[R] D.X j') := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, exists_exists_eq_and,
      LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := eₖ.surjective z
    exact ⟨u • x, by rw [h, map_smul, map_smul]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨eₖ (hu.unit⁻¹.val • x), by rw [h, map_smul, map_smul, smul_smul, hu.mul_val_inv,
      one_smul]⟩

/-- The linear equivalence between the boundaries of `C` in degree `j` and those of `D` in degree
`j'` induced by linear equivalences `e_j`, `e_k` intertwining the differentials up to a unit; it is
the restriction of `e_j` (`HomologicalComplex.range_d_eq_map_of_linearEquiv`). -/
def boundaryEquivOfLinearEquiv {j k j' k' : ι} (eⱼ : C.X j ≃ₗ[R] D.X j')
    (eₖ : C.X k ≃ₗ[R] D.X k') {u : R} (hu : IsUnit u)
    (h : ∀ x, (D.d k' j').hom (eₖ x) = u • eⱼ ((C.d k j).hom x)) :
    LinearMap.range (C.d k j).hom ≃ₗ[R] LinearMap.range (D.d k' j').hom :=
  (eⱼ.submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (range_d_eq_map_of_linearEquiv eⱼ eₖ hu h).symm)

/-- The isomorphism `boundaryEquivOfLinearEquiv` is the restriction of `e_j`. -/
@[simp]
theorem coe_boundaryEquivOfLinearEquiv {j k j' k' : ι} (eⱼ : C.X j ≃ₗ[R] D.X j')
    (eₖ : C.X k ≃ₗ[R] D.X k') {u : R} (hu : IsUnit u)
    (h : ∀ x, (D.d k' j').hom (eₖ x) = u • eⱼ ((C.d k j).hom x))
    (x : LinearMap.range (C.d k j).hom) :
    (boundaryEquivOfLinearEquiv eⱼ eₖ hu h x : D.X j') = eⱼ x :=
  (rfl)

/-- If `D.d j' k' ∘ e_j = u • (e_k ∘ C.d j k)` for linear equivalences `e_j`, `e_k` and a unit `u`,
the cycles of `D` in degree `j'` are the image under `e_j` of those of `C` in degree `j`. -/
theorem ker_d_eq_map_of_linearEquiv {j k j' k' : ι} (eⱼ : C.X j ≃ₗ[R] D.X j')
    (eₖ : C.X k ≃ₗ[R] D.X k') {u : R} (hu : IsUnit u)
    (h : ∀ x, (D.d j' k').hom (eⱼ x) = u • eₖ ((C.d j k).hom x)) :
    LinearMap.ker (D.d j' k').hom =
      (LinearMap.ker (C.d j k).hom).map (eⱼ : C.X j →ₗ[R] D.X j') := by
  ext y
  obtain ⟨x, rfl⟩ := eⱼ.surjective y
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearMap.mem_ker,
    LinearMap.mem_ker, h, hu.smul_eq_zero, LinearEquiv.coe_toLinearMap, eⱼ.symm_apply_apply,
    eₖ.map_eq_zero_iff]

/-- Linear equivalences `e_i`, `e_j`, `e_k` intertwining, up to units, the differentials of `C`
into and out of degree `j` with those of `D` into and out of degree `j'` make `D` exact in degree
`j'` exactly when `C` is exact in degree `j`. -/
theorem exactAt_iff_of_linearEquiv {i j k i' j' k' : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : c.prev j' = i') (hk' : c.next j' = k') (eᵢ : C.X i ≃ₗ[R] D.X i')
    (eⱼ : C.X j ≃ₗ[R] D.X j') (eₖ : C.X k ≃ₗ[R] D.X k') {u v : R} (hu : IsUnit u)
    (hv : IsUnit v) (hij : ∀ x, (D.d i' j').hom (eᵢ x) = u • eⱼ ((C.d i j).hom x))
    (hjk : ∀ x, (D.d j' k').hom (eⱼ x) = v • eₖ ((C.d j k).hom x)) :
    D.ExactAt j' ↔ C.ExactAt j := by
  rw [D.exactAt_iff_range_eq_ker hi' hk', C.exactAt_iff_range_eq_ker hi hk,
    range_d_eq_map_of_linearEquiv eⱼ eᵢ hu hij, ker_d_eq_map_of_linearEquiv eⱼ eₖ hv hjk]
  exact (Submodule.map_injective_of_injective eⱼ.injective).eq_iff

end HomologicalComplex

namespace HomologicalComplex

/-- An ideal `I` kills the homology in degree `i` of a complex of modules iff it multiplies the
cycles into the boundaries. -/
theorem le_annihilator_homology_iff {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat R) c) (I : Ideal R) (i : ι) :
    I ≤ Module.annihilator R (K.homology i) ↔
      I • LinearMap.ker (K.d i (c.next i)).hom ≤ LinearMap.range (K.d (c.prev i) i).hom :=
  (K.sc i).le_annihilator_homology_iff I

end HomologicalComplex

namespace ChainComplex

/-- The identification `cycles₀Iso` of the degree-zero cycles of a chain complex of modules with
its degree-zero term is inverse to the inclusion of the cycles, on elements. -/
@[simp]
lemma moduleCat_iCycles_cycles₀Iso_inv_apply {R : Type*} [Ring R]
    (K : ChainComplex (ModuleCat R) ℕ) (a : K.X 0) : (K.iCycles 0).hom (K.cycles₀Iso.inv a) = a :=
  ConcreteCategory.congr_hom (K.iCyclesIso_inv_hom_id 0 0 (by simp) (by simp)) a

end ChainComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat R) c)} (hS : S.ShortExact)

include hS in
/-- In a short exact sequence of complexes of modules, the first map is injective in each
degree. -/
theorem moduleCat_injective_f_f (i : ι) : Function.Injective (S.f.f i).hom :=
  ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i).moduleCat_injective_f

include hS in
/-- In a short exact sequence of complexes of modules, the two maps form an exact pair of linear
maps in each degree. -/
theorem moduleCat_exact_f_f (i : ι) : Function.Exact (S.f.f i).hom (S.g.f i).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i).exact

include hS in
/-- In a short exact sequence of complexes of modules, the second map is surjective in each
degree. -/
theorem moduleCat_surjective_g_f (i : ι) : Function.Surjective (S.g.f i).hom :=
  ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i).moduleCat_surjective_g

/-- **The connecting map of a short exact sequence of complexes of modules, on classes.** Let `z₃`
be a cycle of `S.X₃` in degree `i`, `x₂` an element of `S.X₂` in degree `i` lifting it, and `z₁` a
cycle of `S.X₁` in degree `j` whose image in `S.X₂` is the differential of `x₂`.  Then the
connecting map sends the class of `z₃` to the class of `z₁`. -/
theorem moduleCat_δ_homologyπ (i j : ι) (hij : c.Rel i j) (z₃ : S.X₃.cycles i) (x₂ : S.X₂.X i)
    (hx₂ : (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃) (z₁ : S.X₁.cycles j)
    (hz₁ : (S.f.f j).hom ((S.X₁.iCycles j).hom z₁) = (S.X₂.d i j).hom x₂) :
    (hS.δ i j hij).hom ((S.X₃.homologyπ i).hom z₃) = (S.X₁.homologyπ j).hom z₁ := by
  have hd₃ : (S.X₃.d i j).hom ((S.X₃.iCycles i).hom z₃) = 0 := by
    exact S.X₃.moduleCat_d_iCycles_apply i j z₃
  -- Mathlib's computation of the connecting map, for the cycle `iCycles z₃` and the lift `x₂`.
  have key := hS.δ_apply i j hij ((S.X₃.iCycles i).hom z₃) hd₃ x₂ hx₂
    ((S.X₁.iCycles j).hom z₁) hz₁ (c.next j) rfl
  -- The cycles built by `cyclesMk` from `iCycles z₃` and `iCycles z₁` are `z₃` and `z₁`.
  have h₃ : S.X₃.cyclesMk ((S.X₃.iCycles i).hom z₃) j (c.next_eq' hij) hd₃ = z₃ :=
    S.X₃.moduleCat_iCycles_injective i
      (HomologicalComplex.i_cyclesMk (C := ModuleCat R) S.X₃ _ j (c.next_eq' hij) hd₃)
  have h₁ : S.X₁.cyclesMk ((S.X₁.iCycles j).hom z₁) (c.next j) rfl
      (hS.d_eq_zero_of_f_eq_d_apply i j x₂ _ hz₁ _) = z₁ :=
    S.X₁.moduleCat_iCycles_injective j
      (HomologicalComplex.i_cyclesMk (C := ModuleCat R) S.X₁ _ (c.next j) rfl _)
  rw [h₃, h₁] at key
  exact key

/-- **Lifting a class along a prescribed boundary.** Let `x₃` be a degree-`i` homology class of
`S.X₃` and `z₁` a degree-`j` cycle of `S.X₁` whose class is the image of `x₃` under the connecting
map. Then some element `x₂` of `S.X₂` in degree `i` has differential the image of `z₁`, and maps
onto a cycle of `S.X₃` representing `x₃`. This is the converse of `moduleCat_δ_homologyπ`: the
boundary of the lift is prescribed on the nose, not only up to a boundary. -/
theorem moduleCat_exists_d_eq_of_δ_eq (i j : ι) (hij : c.Rel i j) (x₃ : S.X₃.homology i)
    (z₁ : S.X₁.cycles j) (h : (hS.δ i j hij).hom x₃ = (S.X₁.homologyπ j).hom z₁) :
    ∃ (x₂ : S.X₂.X i) (z₃ : S.X₃.cycles i),
      (S.X₂.d i j).hom x₂ = (S.f.f j).hom ((S.X₁.iCycles j).hom z₁) ∧
        (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃ ∧ (S.X₃.homologyπ i).hom z₃ = x₃ := by
  have hSi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  have hSj := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS j
  have : Epi (S.g.f i) := hSi.epi_g
  have : Mono (S.f.f j) := hSj.mono_f
  -- Represent `x₃` by a cycle `z₃` and lift it to `y₂` in `S.X₂`.
  obtain ⟨z₃, rfl⟩ := S.X₃.moduleCat_homologyπ_surjective i x₃
  obtain ⟨y₂, hy₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f i)).1 inferInstance
    ((S.X₃.iCycles i).hom z₃)
  -- The differential of `y₂` dies in `S.X₃`, so it comes from an element `y₁` of `S.X₁`.
  have hdy₂ : (S.g.f j).hom ((S.X₂.d i j).hom y₂) = 0 := by
    rw [← HomologicalComplex.Hom.comm_apply, hy₂, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    simp
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : S.X₁.X j, (S.f.f j).hom y₁ = (S.X₂.d i j).hom y₂ :=
    (ShortComplex.moduleCat_exact_iff _).1 hSj.exact _ hdy₂
  have hdy₁ : (S.X₁.d j (c.next j)).hom y₁ = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply i j y₂ y₁ hy₁ _
  -- By `moduleCat_δ_homologyπ`, `z₁` and `y₁` are homologous: `z₁ - y₁ = d b`.
  have hδ := hS.moduleCat_δ_homologyπ i j hij z₃ y₂ hy₂
    (S.X₁.moduleCatCyclesMk y₁ (c.next j) rfl hdy₁)
    (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; exact hy₁)
  rw [h] at hδ
  obtain ⟨b, hb'⟩ := (S.X₁.moduleCat_homologyπ_eq_iff (c.prev_eq' hij) _ _).1 hδ
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk] at hb'
  -- Correct the lift by the image of `b`.
  refine ⟨y₂ + (S.f.f i).hom b, z₃, ?_, ?_, rfl⟩
  · rw [map_add, ← hy₁, HomologicalComplex.Hom.comm_apply, hb', map_sub, add_sub_cancel]
  · rw [map_add, hy₂, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, S.zero]
    simp

include hS in
/-- **Lifts along a prescribed boundary are unique up to boundaries and cycles of `S.X₁`.** Let
`x₂, x₂'` be elements of `S.X₂` in degree `i` with the same differential, whose images in `S.X₃`
are homologous cycles. Then `x₂ - x₂'` is the sum of a boundary and the image of an element `a`
of `S.X₁` killed by the differential to degree `j` (so a cycle when `c.Rel i j`). -/
theorem moduleCat_exists_sub_eq_d_add (i j p : ι) (hp : c.prev i = p)
    (x₂ x₂' : S.X₂.X i) (hd : (S.X₂.d i j).hom x₂ = (S.X₂.d i j).hom x₂')
    (z₃ z₃' : S.X₃.cycles i) (hx₂ : (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃)
    (hx₂' : (S.g.f i).hom x₂' = (S.X₃.iCycles i).hom z₃')
    (hz : (S.X₃.homologyπ i).hom z₃ = (S.X₃.homologyπ i).hom z₃') :
    ∃ (b : S.X₂.X p) (a : S.X₁.X i), (S.X₁.d i j).hom a = 0 ∧
      x₂ - x₂' = (S.X₂.d p i).hom b + (S.f.f i).hom a := by
  have hSi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  have hSj := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS j
  have hSp := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS p
  have : Epi (S.g.f p) := hSp.epi_g
  have : Mono (S.f.f j) := hSj.mono_f
  -- The cycles `z₃` and `z₃'` differ by the boundary of some `b₃`, which lifts to `b`.
  obtain ⟨b₃, hdb⟩ := (S.X₃.moduleCat_homologyπ_eq_iff hp _ _).1 hz
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (S.g.f p)).1 inferInstance b₃
  -- Then `x₂ - x₂' - d b` dies in `S.X₃`, so it is the image of some `a`.
  have hker : (S.g.f i).hom (x₂ - x₂' - (S.X₂.d p i).hom b) = 0 := by
    rw [map_sub, map_sub, hx₂, hx₂', ← HomologicalComplex.Hom.comm_apply, hdb, sub_self]
  obtain ⟨a, ha⟩ : ∃ a : S.X₁.X i, (S.f.f i).hom a = x₂ - x₂' - (S.X₂.d p i).hom b :=
    (ShortComplex.moduleCat_exact_iff _).1 hSi.exact _ hker
  refine ⟨b, a, ?_, ?_⟩
  · -- The image of `d a` is `d (x₂ - x₂' - d b) = 0`, and `S.f` is injective.
    apply (ModuleCat.mono_iff_injective (S.f.f j)).1 inferInstance
    rw [← HomologicalComplex.Hom.comm_apply, ha, map_sub, map_sub, hd, sub_self,
      HomologicalComplex.d_comp_d_apply, sub_zero, map_zero]
  · rw [ha]
    abel

end CategoryTheory.ShortComplex.ShortExact

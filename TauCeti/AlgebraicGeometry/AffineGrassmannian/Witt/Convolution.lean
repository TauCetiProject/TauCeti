/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.BoundedChain
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
public import TauCeti.Algebra.Order.BigOperators.Dominance
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Descent
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.RingTheory.AffineGrassmannian.Lattice.FieldOfDefinition

/-!
# The convolution map of the Witt vector affine Grassmannian

Let `k` be a commutative ring, `p` a prime, and `μ₀, …, μ_{d-1} : Fin n → ℤ`. Let `Gr` be the Witt
vector affine Grassmannian of `GL_n` on perfect `k`-algebras of characteristic `p`. The *bounded
convolution Grassmannian* parametrizes the chains `Λ₀, Λ₁, …, Λ_d` of lattices which start with the
standard lattice `Λ₀`, such that the relative position of `Λ_i` and `Λ_{i+1}` is at most `μ_i` at
every perfect field point. Such a chain is determined by the lattices `Λ₁, …, Λ_d`, so without the
bounds one obtains the product `Gr^d`, and the bounds define a closed subfunctor. We use this
description by successive lattices instead of a twisted product. The *convolution map* sends the
chain to its last lattice `Λ_d`.

Equations between the lattices of a chain can involve `Λ₀`. For them we also describe the bounded
convolution Grassmannian as a closed subfunctor of `Gr^(d+1)`, the *based* bounded chains
`Λ₀, Λ₁, …, Λ_d`, which include the standard lattice `Λ₀`.

For antitone `μ_i`, the image of the convolution map on points over perfect fields consists of the
lattices in relative position at most `∑ i, μ_i` to the standard lattice. The main result is that
the convolution map is *stratified semismall*: its fibre over a lattice in relative position `l` has
dimension at most `⟨ρ, ∑ i, μ_i - l⟩`. We state this without the factor `1/2` of `ρ`, as

`2 · dim (fibre) ≤ ⟨2ρ, ∑ i, μ_i - l⟩`.

The dimension of a functor is the supremum of the transcendence degrees of its points, so the bound
follows from the bound on the field of definition of a chain with given ends in
`TauCeti.ProjectiveLattice.exists_intermediateField_forall_awayNatCastBaseChange_eq_of_chain`.
In particular, no geometric property of the fibres is used, such as being representable.
For `l = ∑ i, μ_i` the bound is zero, and over a perfect field such a chain is even unique, by
`TauCeti.ProjectiveLattice.eq_of_hasRelativePosition_sum`.

## Main definitions

* `TauCeti.AffineGrassmannian.wittConsStandard`: the map `Gr^d ⟶ Gr^(d+1)` which puts the standard
  lattice in front of a tuple of lattices.
* `TauCeti.AffineGrassmannian.wittBoundedConvolutionGrassmannian`: the bounded convolution
  Grassmannian, as a subfunctor of `Gr^d`.
* `TauCeti.AffineGrassmannian.wittConvolutionMap`: the convolution map to `Gr`.
* `TauCeti.AffineGrassmannian.wittBasedBoundedChains`: the bounded chains which begin with the
  standard lattice, as a subfunctor of `Gr^(d+1)`.
* `TauCeti.AffineGrassmannian.wittBasedBoundedChainsIso`: they are isomorphic to the bounded
  convolution Grassmannian.

## Main results

* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittBoundedConvolutionGrassmannian_iff`: the
  bounded convolution Grassmannian is closed in `Gr^d`.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittBasedBoundedChains_iff`: the based bounded
  chains are closed in `Gr^(d+1)`.
* `TauCeti.AffineGrassmannian.hasWittRelativePositionLE_standard_wittConvolutionMap`: the
  convolution map takes values in the locus of relative position at most `∑ i, μ_i`.
* `TauCeti.AffineGrassmannian.mem_range_wittConvolutionMap_iff`: over perfect fields its image is
  this locus.
* `TauCeti.AffineGrassmannian.dimension_fiber_wittConvolutionMap_le` and
  `TauCeti.AffineGrassmannian.two_mul_dimension_fiber_wittConvolutionMap_le`: the convolution map is
  stratified semismall.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), 403–492, §2.1.2, Propositions 2.2 and 2.3, and Remark 2.4.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n d : ℕ}
  {S : PerfectFpAlgCat.{w} p k}

local notation "𝕎" => WittVector p

variable (p n d k) in
/-- The map `Gr^d ⟶ Gr^(d+1)` which puts the standard lattice in front of a tuple of lattices. -/
noncomputable def wittConsStandard :
    (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k) ⟶
      FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k :=
  FunctorToTypes.pi.lift <| Fin.cons
    ({ app _ := ↾fun _ ↦ PUnit.unit } ≫ (perfectForgetToRing p k).whiskerLeft
      ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).whiskerLeft
        (wittLatticeFunctorStandard p n)))
    (FunctorToTypes.pi.π _)

/-- The first lattice of `wittConsStandard p k n d Λ` is the standard lattice. -/
@[simp]
theorem wittConsStandard_app_apply_zero
    (Λ : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S) :
    (wittConsStandard p k n d).app S Λ 0 =
      standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) := by
  rw [wittConsStandard, FunctorToTypes.pi.lift_app_apply, Fin.cons_zero,
    NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    Functor.whiskerLeft_app]
  exact wittLatticeFunctorStandard_app p n _ _

/-- The remaining lattices of `wittConsStandard p k n d Λ` are those of `Λ`. -/
@[simp]
theorem wittConsStandard_app_apply_succ
    (Λ : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S)
    (i : Fin d) : (wittConsStandard p k n d).app S Λ i.succ = Λ i := by
  rw [wittConsStandard, FunctorToTypes.pi.lift_app_apply, Fin.cons_succ,
    FunctorToTypes.pi.π_app_apply]

/-- `wittConsStandard p k n d Λ` is the tuple `Λ` with the standard lattice in front. -/
theorem wittConsStandard_app_apply
    (Λ : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S) :
    (wittConsStandard p k n d).app S Λ =
      Fin.cons (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n)) Λ :=
  funext <| Fin.cases (wittConsStandard_app_apply_zero Λ) (wittConsStandard_app_apply_succ Λ)

/-- A tuple of lattices starts with the standard lattice exactly when it is of the form
`wittConsStandard p k n d Λ`. -/
theorem mem_range_wittConsStandard_iff
    {Γ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S} :
    Γ ∈ Set.range ((wittConsStandard p k n d).app S) ↔
      Γ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ wittConsStandard_app_apply_zero _, fun h ↦
    ⟨Fin.tail Γ, (wittConsStandard_app_apply _).trans (h ▸ Fin.cons_self_tail Γ)⟩⟩

/-- A tuple of lattices can be recovered after putting the standard lattice in front of it. -/
theorem wittConsStandard_app_injective :
    Function.Injective ((wittConsStandard p k n d).app S) :=
  fun _ _ h ↦ Fin.cons_right_injective _ <|
    (wittConsStandard_app_apply _).symm.trans <| h.trans <| wittConsStandard_app_apply _

/-- Putting the standard lattice in front of a tuple of lattices is a monomorphism. -/
instance mono_wittConsStandard : Mono (wittConsStandard.{w} p k n d) :=
  have (S : PerfectFpAlgCat.{w} p k) : Mono ((wittConsStandard p k n d).app S) :=
    (mono_iff_injective _).2 wittConsStandard_app_injective
  NatTrans.mono_of_mono_app _

variable (k) in
/-- The *bounded convolution Grassmannian*: the tuples `Λ₁, …, Λ_d` of lattices such that, for the
standard lattice `Λ₀`, the relative position of `Λ_i` and `Λ_{i+1}` is at most `μ i` at every
perfect field point. -/
noncomputable def wittBoundedConvolutionGrassmannian (μ : Fin d → Fin n → ℤ) :
    Subfunctor (FunctorToTypes.pi fun _ : Fin d ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  (wittBoundedChains k μ).preimage (wittConsStandard p k n d)

variable {μ μ' : Fin d → Fin n → ℤ}
  {Λ : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S}

/-- A tuple of lattices lies in the bounded convolution Grassmannian exactly when it is a bounded
chain after putting the standard lattice in front of it. -/
theorem mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem :
    Λ ∈ (wittBoundedConvolutionGrassmannian k μ).obj S ↔
      (wittConsStandard p k n d).app S Λ ∈ (wittBoundedChains k μ).obj S :=
  Iff.rfl

/-- Unfolds `TauCeti.AffineGrassmannian.wittBoundedConvolutionGrassmannian`. -/
@[simp↓]
theorem mem_wittBoundedConvolutionGrassmannian :
    Λ ∈ (wittBoundedConvolutionGrassmannian k μ).obj S ↔
      ∀ i : Fin d, HasWittRelativePositionLE (μ i)
        ((wittConsStandard p k n d).app S Λ i.castSucc) (Λ i) := by
  simp only [mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem, mem_wittBoundedChains,
    wittConsStandard_app_apply_succ]

/-- Larger bounds give a larger convolution Grassmannian. -/
theorem wittBoundedConvolutionGrassmannian_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittBoundedConvolutionGrassmannian.{w} (p := p) k μ ≤ wittBoundedConvolutionGrassmannian k μ' :=
  fun _ _ hΛ ↦ mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem.2 <|
    wittBoundedChains_mono h _ <|
      mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem.1 hΛ

/-- The bounded convolution Grassmannian is closed in the product of affine Grassmannians: for each
tuple `Λ` over `S` there is an ideal `I` of `S` such that the image of `Λ` along `f : S → T`
satisfies the bounds if and only if `f` kills `I`. -/
theorem exists_ideal_map_mem_wittBoundedConvolutionGrassmannian_iff (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
        (wittBoundedConvolutionGrassmannian k μ).obj T ↔
          I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I, hI⟩ :=
    exists_ideal_map_mem_wittBoundedChains_iff μ ((wittConsStandard p k n d).app S Λ)
  refine ⟨I, fun f ↦ ?_⟩
  rw [mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem, NatTrans.naturality_apply,
    hI]

/-- Whether a tuple of lattices over a perfect field lies in the bounded convolution Grassmannian
can be tested over an extension field. -/
theorem isFieldwiseEmbedding_wittBoundedConvolutionGrassmannian_ι (μ : Fin d → Fin n → ℤ) :
    IsFieldwiseEmbedding (wittBoundedConvolutionGrassmannian.{w} (p := p) k μ).ι :=
  (isFieldwiseEmbedding_wittBoundedChains_ι μ).preimage _

variable (k) in
/-- The *convolution map* from the bounded convolution Grassmannian to the affine Grassmannian,
which sends a chain of lattices to its last lattice. For `d = 0` this is the standard lattice. -/
noncomputable def wittConvolutionMap (μ : Fin d → Fin n → ℤ) :
    (wittBoundedConvolutionGrassmannian k μ).toFunctor ⟶
      perfectAlgebraWittLatticeFunctor.{u, w} p n k :=
  (wittBoundedConvolutionGrassmannian k μ).ι ≫ wittConsStandard p k n d ≫
    FunctorToTypes.pi.π _ (Fin.last d)

/-- The convolution map sends a chain, with the standard lattice in front, to its last lattice. -/
theorem wittConvolutionMap_app_apply
    (x : (wittBoundedConvolutionGrassmannian k μ).toFunctor.obj S) :
    (wittConvolutionMap k μ).app S x = (wittConsStandard p k n d).app S x.val (Fin.last d) :=
  (rfl)

/-- For `d + 1` steps, the convolution map sends `(Λ₁, …, Λ_{d+1})` to `Λ_{d+1}`. -/
@[simp↓]
theorem wittConvolutionMap_app_apply_last {μ : Fin (d + 1) → Fin n → ℤ}
    (x : (wittBoundedConvolutionGrassmannian k μ).toFunctor.obj S) :
    (wittConvolutionMap k μ).app S x = x.val (Fin.last d) :=
  (wittConvolutionMap_app_apply x).trans (wittConsStandard_app_apply_succ x.val (Fin.last d))

/-- The convolution map takes values in the locus of relative position at most `∑ i, μ i` to the
standard lattice, for bounds `μ i` which are ordered the same way, for example antitone. -/
theorem hasWittRelativePositionLE_standard_wittConvolutionMap
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j))
    (x : (wittBoundedConvolutionGrassmannian k μ).toFunctor.obj S) :
    HasWittRelativePositionLE (∑ i, μ i)
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))
      ((wittConvolutionMap k μ).app S x) := by
  have h := hasWittRelativePositionLE_of_chain (Λ := (wittConsStandard p k n d).app S x.val)
    (mem_wittBoundedChains.1
      (mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem.1 x.property)) hμ
  rwa [wittConsStandard_app_apply_zero, ← wittConvolutionMap_app_apply] at h

/-- **The image of the convolution map.** Over a perfect field, a lattice is the last lattice of a
chain with the bounds `μ i` exactly when its relative position to the standard lattice is at most
`∑ i, μ i`. The bounds have to be ordered the same way, for example antitone. -/
theorem mem_range_wittConvolutionMap_iff (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j))
    (hS : IsField S.obj)
    {Λ : (perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S} :
    Λ ∈ Set.range ((wittConvolutionMap k μ).app S) ↔
      HasWittRelativePositionLE (∑ i, μ i)
        (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n)) Λ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact hasWittRelativePositionLE_standard_wittConvolutionMap hμ x
  obtain ⟨K, _, _, _, _, hK, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hS
  obtain ⟨Γ, h₀, hΓ', hΓ⟩ :=
    ((hasWittRelativePositionLE_iff_hasRelativePositionLE (K := K)).1 h).exists_chain
  obtain ⟨Λ, rfl⟩ := mem_range_wittConsStandard_iff (k := k) (S := ⟨.of k K, hK⟩).2 h₀
  exact ⟨⟨Λ, mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem.2 <|
    mem_wittBoundedChains_iff_hasRelativePositionLE.2 hΓ⟩,
    (wittConvolutionMap_app_apply _).trans hΓ'⟩

/-! ### Chains which include the standard lattice -/

variable (k) in
/-- The *based bounded chains*: the chains `Λ₀, …, Λ_d` of lattices such that `Λ₀` is the standard
lattice, and the relative position of `Λ_i` and `Λ_{i+1}` is at most `μ i` at every perfect field
point. They are the image of the bounded convolution Grassmannian under the map which puts the
standard lattice in front. -/
noncomputable def wittBasedBoundedChains (μ : Fin d → Fin n → ℤ) :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  (wittBoundedConvolutionGrassmannian k μ).image (wittConsStandard p k n d)

/-- The based bounded chains are the image of the bounded convolution Grassmannian. -/
theorem wittBasedBoundedChains_eq_image (μ : Fin d → Fin n → ℤ) :
    wittBasedBoundedChains.{w} (p := p) k μ =
      (wittBoundedConvolutionGrassmannian k μ).image (wittConsStandard p k n d) :=
  (rfl)

/-- The based bounded chains are the bounded chains which begin with the standard lattice. -/
theorem wittBasedBoundedChains_eq_range_inf (μ : Fin d → Fin n → ℤ) :
    wittBasedBoundedChains.{w} (p := p) k μ =
      Subfunctor.range (wittConsStandard p k n d) ⊓ wittBoundedChains k μ := by
  rw [wittBasedBoundedChains_eq_image, wittBoundedConvolutionGrassmannian,
    Subfunctor.image_preimage_eq_range_inf]

/-- Unfolds `TauCeti.AffineGrassmannian.wittBasedBoundedChains`. -/
@[simp↓]
theorem mem_wittBasedBoundedChains {Λ : Fin (d + 1) → ProjectiveLattice (𝕎 S.obj)
    (Localization.Away (p : 𝕎 S.obj)) (Fin n → Localization.Away (p : 𝕎 S.obj))} :
    Λ ∈ (wittBasedBoundedChains k μ).obj S ↔
      Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) ∧
        ∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ) := by
  rw [wittBasedBoundedChains_eq_range_inf, Subfunctor.min_obj, Subfunctor.range_obj]
  exact (Set.mem_inter_iff _ _ _).trans <|
    and_congr mem_range_wittConsStandard_iff mem_wittBoundedChains

/-- Larger bounds allow more based chains. -/
theorem wittBasedBoundedChains_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittBasedBoundedChains.{w} (p := p) k μ ≤ wittBasedBoundedChains k μ' := by
  simpa only [wittBasedBoundedChains_eq_range_inf] using
    inf_le_inf_left _ (wittBoundedChains_mono h)

/-- **The based bounded chains are closed** in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittBasedBoundedChains_iff (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
          (wittBasedBoundedChains k μ).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  rw [wittBasedBoundedChains_eq_range_inf]
  refine FunctorOfPoints.exists_ideal_map_mem_inf_iff ?_
    (exists_ideal_map_mem_wittBoundedChains_iff μ Λ)
  simpa only [Subfunctor.range_obj, mem_range_wittConsStandard_iff, FunctorToTypes.pi_map_apply]
    using exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_standard_iff (Λ 0)

variable (p k) in
/-- The based bounded chains are the points of the bounded convolution Grassmannian: the isomorphism
removes the first lattice, and its inverse puts the standard lattice in front. -/
noncomputable def wittBasedBoundedChainsIso (μ : Fin d → Fin n → ℤ) :
    (wittBasedBoundedChains.{w} (p := p) k μ).toFunctor ≅
      (wittBoundedConvolutionGrassmannian k μ).toFunctor :=
  (Subfunctor.isoOfRangeEq ((wittBoundedConvolutionGrassmannian k μ).ι ≫ wittConsStandard p k n d)
    (by rw [Subfunctor.range_comp, Subfunctor.range_ι, wittBasedBoundedChains_eq_image])).symm

/-- The inverse of `TauCeti.AffineGrassmannian.wittBasedBoundedChainsIso` puts the standard lattice
in front of a tuple. -/
@[simp↓]
theorem wittBasedBoundedChainsIso_inv_app_val
    (x : (wittBoundedConvolutionGrassmannian k μ).toFunctor.obj S) :
    ((wittBasedBoundedChainsIso p k μ).inv.app S x).val =
      (wittConsStandard p k n d).app S x.val := by
  have h : (wittBasedBoundedChainsIso p k μ).inv ≫ (wittBasedBoundedChains k μ).ι =
      (wittBoundedConvolutionGrassmannian k μ).ι ≫ wittConsStandard p k n d := by
    rw [wittBasedBoundedChainsIso, Iso.symm_inv, Subfunctor.isoOfRangeEq_hom_ι]
  have h := ConcreteCategory.congr_hom (congr_app h S) x
  rwa [NatTrans.comp_app_apply, NatTrans.comp_app_apply, Subfunctor.ι_app, Subfunctor.ι_app,
    TypeCat.ofHom_apply, TypeCat.ofHom_apply] at h

/-- The isomorphism `TauCeti.AffineGrassmannian.wittBasedBoundedChainsIso` removes the first lattice
of a chain. -/
@[simp↓]
theorem wittBasedBoundedChainsIso_hom_app_val
    (x : (wittBasedBoundedChains k μ).toFunctor.obj S) :
    ((wittBasedBoundedChainsIso p k μ).hom.app S x).val = Fin.tail x.val := by
  have h := wittBasedBoundedChainsIso_inv_app_val ((wittBasedBoundedChainsIso p k μ).hom.app S x)
  rw [Iso.hom_inv_id_app_apply, wittConsStandard_app_apply] at h
  exact ((congrArg Fin.tail h).trans (Fin.tail_cons _ _)).symm

/-- On chains which include the standard lattice, the convolution map is the last lattice. -/
@[simp↓]
theorem wittConvolutionMap_app_wittBasedBoundedChainsIso_hom
    (x : (wittBasedBoundedChains k μ).toFunctor.obj S) :
    (wittConvolutionMap k μ).app S ((wittBasedBoundedChainsIso p k μ).hom.app S x) =
      x.val (Fin.last d) := by
  rw [wittConvolutionMap_app_apply, ← wittBasedBoundedChainsIso_inv_app_val,
    Iso.hom_inv_id_app_apply]

section Fiber

variable {K : Type w} [Field K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}

/-- Let `Λ` be a lattice over a perfect field `K` in relative position `l` to the standard lattice.
Every point of the fibre of the convolution map over `Λ` comes from a point over a perfect field `E`
with `2 trdeg_K E ≤ ⟨2ρ, ∑ i, μ i - l⟩`. -/
private theorem exists_map_eq_of_mem_fiber_wittConvolutionMap (hμ : ∀ i, Antitone (μ i))
    {l : Fin n → ℤ}
    {Λ : (perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj ⟨.of k K, hK⟩}
    (hΛ : HasWittRelativePosition l (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)) Λ)
    {T : PerfectFpAlgCat.{w} p K} (hT : IsField T.obj)
    (z : (fiber (wittConvolutionMap k μ) Λ).toFunctor.obj T) :
    ∃ (E : PerfectFpAlgCat.{w} p K) (_ : IsField E.obj) (φ : E ⟶ T)
      (y : (fiber (wittConvolutionMap k μ) Λ).toFunctor.obj E),
      (fiber (wittConvolutionMap k μ) Λ).toFunctor.map φ y = z ∧
      ∃ r : ℕ, Algebra.trdeg K E.obj ≤ r ∧ 2 * (r : ℤ) ≤ twoRhoPairing (∑ i, μ i - l) := by
  obtain ⟨M, _, _, _, _, hM, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
  have : CharP K p := (algebraMap K M).charP_iff_charP p |>.2 ‹_›
  have : PerfectRing K p := (CommAlgCat.isPerfectFpAlgebra_iff.1 hK).1
  let Γ : Fin (d + 1) → ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
    (Fin n → Localization.Away (p : 𝕎 M)) := (wittConsStandard p k n d).app _ z.val.val
  have h₀ : Γ 0 = (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)).awayNatCastBaseChange
      (WittVector.map (algebraMap K M)) :=
    (wittConsStandard_app_apply_zero _).trans (awayNatCastBaseChange_standard _).symm
  have h₁ : Γ (Fin.last d) = ProjectiveLattice.awayNatCastBaseChange
      (WittVector.map (algebraMap K M)) Λ :=
    (wittConvolutionMap_app_apply z.val).symm.trans <| (mem_fiber.1 z.property).trans <|
      perfectAlgebraWittLatticeFunctor_map_perfectStructureMap (S := ⟨.of k K, hK⟩) _ Λ
  have h₂ (j : Fin d) : HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 M))
      (μ j) (Γ j.castSucc) (Γ j.succ) :=
    (hasWittRelativePositionLE_iff_hasRelativePositionLE (K := M)).1 <| mem_wittBoundedChains.1
      (mem_wittBoundedConvolutionGrassmannian_iff_wittConsStandard_mem.1 z.val.property) j
  obtain ⟨E, hE, hr, hΓ⟩ := exists_intermediateField_forall_awayNatCastBaseChange_eq_of_chain hμ
    ((hasWittRelativePosition_iff_hasRelativePosition (K := K)).1 hΛ) h₂ h₀ h₁
  have : CharP E p := (algebraMap E M).charP_iff_charP p |>.2 ‹_›
  let E' : PerfectFpAlgCat.{w} p K :=
    ⟨.of K E, CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨hE, CharP.cast_eq_zero E p⟩⟩
  let φ : E' ⟶ ⟨.of K M, hM⟩ := ObjectProperty.homMk (CommAlgCat.ofHom E.val)
  let ψ := (perfectRestrictScalars (algebraMap k K)).map φ
  -- The rings underlying the restrictions of scalars to `k` are `E` and `M` by definition.
  have hψ₀ : ⇑ψ.hom.hom = algebraMap E M := funext fun x ↦
    (CommAlgCat.restrictScalarsMap_hom_apply (algebraMap k K) φ.hom x).trans <|
      (congrFun E.coe_val x).trans (IntermediateField.algebraMap_apply E x).symm
  have hψ : Function.Injective ((perfectAlgebraWittLatticeFunctor p n k).map ψ) :=
    perfectWittLatticeFunctor_map_injective _ (hψ₀ ▸ (algebraMap E M).injective)
  have hψ' (Λ₁ : ProjectiveLattice (𝕎 E) (Localization.Away (p : 𝕎 E))
      (Fin n → Localization.Away (p : 𝕎 E))) : (perfectAlgebraWittLatticeFunctor p n k).map ψ Λ₁ =
        Λ₁.awayNatCastBaseChange (WittVector.map (algebraMap E M)) :=
    (perfectAlgebraWittLatticeFunctor_map_apply ψ Λ₁).trans <|
      congrArg (fun f : E →+* M ↦ Λ₁.awayNatCastBaseChange (WittVector.map f))
        (RingHom.ext (congrFun hψ₀))
  choose Γ₁ hΓ₁ using hΓ
  obtain ⟨Λ₁, rfl⟩ := mem_range_wittConsStandard_iff (k := k) (Γ := Γ₁)
    (S := (perfectRestrictScalars (algebraMap k K)).obj E').2 <| hψ <|
      (hψ' _).trans <| (hΓ₁ 0).trans <| (wittConsStandard_app_apply_zero _).trans
        (awayNatCastBaseChange_standard _).symm
  have hz : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor p n k).map ψ Λ₁ =
      z.val.val := wittConsStandard_app_injective <|
    (NatTrans.naturality_apply (wittConsStandard p k n d) ψ Λ₁).trans <| funext fun j ↦
      (FunctorToTypes.pi_map_apply ..).trans <| (hψ' _).trans (hΓ₁ j)
  have hE' : IsField ((perfectRestrictScalars (algebraMap k K)).obj E').obj := Field.toIsField E
  have hΛ₁ := isFieldwiseEmbedding_ι_iff.1
    (isFieldwiseEmbedding_wittBoundedConvolutionGrassmannian_ι μ) hE' hT ψ Λ₁ (hz ▸ z.val.property)
  obtain ⟨y, hy⟩ := (isFiber_fiber_ι (wittConvolutionMap k μ) Λ).exists_map_eq φ hψ
    (y := ⟨Λ₁, hΛ₁⟩) (z := z) (Subtype.ext hz)
  exact ⟨E', Field.toIsField E, φ, y, hy, hr⟩

/-- Let the bounds `μ i` be antitone, and let `Λ` be a lattice over a perfect field `K` in relative
position `l` to the standard lattice. Then the dimension of the fibre of the convolution map over
`Λ` is at most the integer part of `⟨2ρ, ∑ i, μ i - l⟩ / 2`, or `0` if this is negative. -/
theorem dimension_fiber_wittConvolutionMap_le (hμ : ∀ i, Antitone (μ i)) {l : Fin n → ℤ}
    {Λ : (perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj ⟨.of k K, hK⟩}
    (hΛ : HasWittRelativePosition l (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)) Λ) :
    dimension (fiber (wittConvolutionMap k μ) Λ).toFunctor ≤
      (((twoRhoPairing (∑ i, μ i - l)).toNat / 2 : ℕ) : WithBot ℕ∞) := by
  refine dimension_le_iff.2 fun x ↦ ?_
  induction x with | mk T hT z =>
  obtain ⟨E, hE, φ, y, rfl, r, hr, hr'⟩ :=
    exists_map_eq_of_mem_fiber_wittConvolutionMap hμ hΛ hT z
  rw [pointSet.mk_map hE]
  refine WithBot.coe_le_coe.2 ((pointSet.trdeg_mk_le hE y).trans ?_)
  refine (Cardinal.toENat_le_natCast.2 (hr.trans ?_))
  exact_mod_cast (by omega : r ≤ (twoRhoPairing (∑ i, μ i - l)).toNat / 2)

/-- **The convolution map is stratified semismall.** Let the bounds `μ i` be antitone, and let `Λ`
be a lattice over a perfect field `K` in relative position `l` to the standard lattice. Then the
fibre of the convolution map over `Λ` satisfies `2 · dim (fibre) ≤ ⟨2ρ, ∑ i, μ i - l⟩`, where the
right-hand side is replaced by `0` if it is negative.

This loses nothing: by
`TauCeti.AffineGrassmannian.hasWittRelativePositionLE_standard_wittConvolutionMap`, the fibre is
empty unless `l` is majorized by `∑ i, μ i`, and then `⟨2ρ, ∑ i, μ i - l⟩` is not negative. The
vector `l` is only determined up to its order. The bound is best for antitone `l`, for which
`⟨2ρ, l⟩` is largest. -/
theorem two_mul_dimension_fiber_wittConvolutionMap_le (hμ : ∀ i, Antitone (μ i)) {l : Fin n → ℤ}
    {Λ : (perfectAlgebraWittLatticeFunctor.{u, w} p n k).obj ⟨.of k K, hK⟩}
    (hΛ : HasWittRelativePosition l (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)) Λ) :
    2 * dimension (fiber (wittConvolutionMap k μ) Λ).toFunctor ≤
      ((twoRhoPairing (∑ i, μ i - l)).toNat : WithBot ℕ∞) := by
  have h := dimension_fiber_wittConvolutionMap_le hμ hΛ
  rw [two_mul]
  refine (add_le_add h h).trans ?_
  exact_mod_cast (by omega)

end Fiber

end TauCeti.AffineGrassmannian

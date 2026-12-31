/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge
public import TauCeti.Topology.VectorBundle.Complex.Structure.Tube
public import TauCeti.Topology.VectorBundle.Contractible
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
public import TauCeti.Topology.VectorBundle.Thom.Tube.DiscBundle
import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint
import TauCeti.Data.Set.Lattice
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.LocallyFinite.Basic
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import TauCeti.Topology.VectorBundle.Orientation.ComplexFiber

/-!
# Relative classes on the core of a tube are determined by their charges

Let `N → S` be a real plane bundle with model fibre `ℂ` and `Φ : N → Y` a tube around `f : S → Y`:
an open embedding of the total space restricting to `f` on the zero section, with closed core
`f(S)`. Unlike a framed tube (`TauCeti.IsFramedTube`), the bundle `N` need not be trivial: the
normal bundle of an embedded surface of nonzero self-intersection, such as an exceptional sphere,
has no global frame, and its tubular neighbourhood is a tube in this sense. For `x ∈ S` and a frame
`φ : ℂ ≃ N_x` of the fibre, the **normal disc** `z ↦ Φ (φ z)` (`ContinuousMap.tubeNormalDisc`)
meets the core exactly at its centre (`TauCeti.preimage_tubeNormalDisc_range`), so every class
`a ∈ H²(Y, Y ∖ f(S); ℤ)` has a charge on it (`TauCeti.relativeCharge`). This file shows that these
charges determine `a`, and computes `a` from them, as
`TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FramedTube` does for framed tubes.

* **The charge of a normal disc is read on the fibre**: it is the pairing of the restriction of `a`
  to the fibre pair over `x`, read in `(ℂ, ℂ ∖ {0})` through `φ`, with the local orientation of `ℂ`
  (`TauCeti.relativeCharge_tubeNormalDisc_eq_singularKronecker`). By excision along the tube,
  `H²(Y, Y ∖ f(S))` is the second cohomology of the Thom pair of `N`, whose classes are determined
  on the fibres, so `a` is determined by its charges on one normal disc at each point
  (`TauCeti.singularCohomology_ext_relativeCharge_tubeNormalDisc`).
* **Frames.** The charge depends on the frame only through the orientation of `N_x` that `φ`
  transports from the complex orientation of `ℂ`
  (`TauCeti.relativeCharge_tubeNormalDisc_eq_of_map_eq`), and it is constant along continuous
  families of frames over paths in `S` (`TauCeti.relativeCharge_tubeNormalDisc_eq_of_continuous`),
  which exist since the interval is contractible. So a normal disc at `x` can be moved along a path
  to a normal disc at its end with the same charges
  (`TauCeti.exists_forall_relativeCharge_tubeNormalDisc_eq_of_joined`), and if `S` is path-connected
  a class is determined by its charge on a single normal disc
  (`TauCeti.singularCohomology_ext_relativeCharge_tubeNormalDisc_of_pathConnectedSpace`).
* **The Thom class.** When `N` is oriented, its Thom class read through the tube has charge `1` on
  the normal discs of positively oriented frames and `-1` on the others
  (`TauCeti.relativeCharge_tubeNormalDisc_thomClass_eq_one`,
  `TauCeti.relativeCharge_tubeNormalDisc_thomClass_eq_neg_one`), so it detects the orientation of a
  frame (`TauCeti.relativeCharge_tubeNormalDisc_thomClass_eq_one_iff`). Along a path a continuous
  frame starting positively oriented therefore ends positively oriented, and the charges of a class
  on positively oriented normal discs are constant along paths in `S`
  (`TauCeti.relativeCharge_tubeNormalDisc_eq_of_joined`). Every fibre has positively oriented
  frames (`TauCeti.VectorBundleOrientation.exists_isOpen_map_orientation`). On a complex line
  bundle, every neighbourhood of a point of the core contains a normal disc in a complex-linear
  frame (`TauCeti.exists_forall_eq_smul_and_range_tubeNormalDisc_subset`). A tube on a plane bundle
  with a continuous complex structure `K` is a tube on the complex line bundle `K.Fiber`
  (`TauCeti.Bundle.ContinuousComplexStructure.complexTube`), with the same normal discs
  (`TauCeti.Bundle.ContinuousComplexStructure.tubeNormalDisc_complexTube`).

Consequently, for a path-connected `S`, every class `a ∈ H²(Y, Y ∖ f(S); ℤ)` is its charge on any
positively oriented normal disc times the Thom class of `N` read through the tube
(`TauCeti.eq_relativeCharge_tubeNormalDisc_smul`).

**Finitely many tubes.** Let `Φ i` be tubes with closed path-connected cores on oriented plane
bundles `N i`, the image of each tube missing the cores of the others. A class `c` supported on the
union of the cores splits into classes supported on the separate cores, so its image in `H²(Y; ℤ)`
is `∑ i, mᵢ • i_!(U_(N i))`, where `mᵢ` is the charge of `c` on a positively oriented normal disc of
`Φ i` and `i_!(U_(N i))` the tubular extension of the Thom class of `N i` (`TauCeti.tubeExtension`)
(`TauCeti.singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul`). Applied to the
relative Euler class of a section of a complex line, this computes the first Chern class of the line
from the winding numbers of the section around the cores
(`TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FirstChernClass`).

This only needs disjoint cores. If the images of the tubes overlap, choose for each `i` a positively
oriented normal disc of `Φ i` missing the other cores
(`TauCeti.exists_map_orientation_eq_and_disjoint_range_tubeNormalDisc`). Already in
`H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)`, the class `c` is the sum of the Thom classes of the tubes weighted
by its charges on these discs (`TauCeti.eq_sum_relativeCharge_tubeNormalDisc_smul`), and its image
in `H²(Y; ℤ)` is again `∑ i, mᵢ • i_!(U_(N i))`
(`TauCeti.singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_disjoint`). Even if the
plane bundles are not oriented, `c` is determined by its charges on one normal disc of each tube
missing the other cores
(`TauCeti.singularCohomology_iUnion_range_ext_relativeCharge_tubeNormalDisc`), and if moreover the
cores are not path-connected, by its charges on all discs
(`TauCeti.singularCohomology_iUnion_range_ext_relativeCharge`). Both reduce to a single core
(`TauCeti.singularCohomology_iUnion_ext_relativeCharge`).

**Closed disc bundles.** Let `ρ i` be fibre gauges on the `N i` (`TauCeti.IsFiberGauge`), whose
closed disc bundles `Φ i {ρ i ≤ 1}` are closed, the image of each tube missing the closed disc
bundles of the others. A normal disc in a frame carrying `{ρ i ≤ 1}` into the open unit disc meets
their union in a compact set
(`TauCeti.isCompact_preimage_tubeNormalDisc_iUnion_image_gaugeDiscBundle`), so a class `c`
supported on the union of the closed disc bundles has charges on these discs. It is the restriction
of a class supported on the cores, with the same charges
(`TauCeti.exists_singularCohomologyComplRestrict_iUnion_image_gaugeDiscBundle_eq`), so its image in
`H²(Y; ℤ)` is again `∑ i, mᵢ • i_!(U_(N i))`
(`TauCeti.singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_gaugeDiscBundle`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (Thom classes of tubular neighbourhoods, and the Euler class through
  the zeros of a section).
-/

public section

noncomputable section

open Bundle CategoryTheory Function Set Topology AlgebraicTopology Module
open scoped Complex.UnitDisc

namespace TauCeti

section Tube

variable {S : Type} [TopologicalSpace S] {N : S → Type} [∀ x, AddCommGroup (N x)]
  [∀ x, Module ℝ (N x)] [∀ x, TopologicalSpace (N x)] [TopologicalSpace (TotalSpace ℂ N)]
  [FiberBundle ℂ N] {Y : Type} [TopologicalSpace Y] {f : C(S, Y)} {Φ : C(TotalSpace ℂ N, Y)}

/-! ### Normal discs -/

/-- The **normal disc** of a map `Φ : N → Y` of the total space of a real plane bundle at `x ∈ S`,
in the frame `φ : ℂ ≃ N_x` of the fibre: the unit disc `z ↦ Φ (φ z)` of the fibre over `x`. For a
tube around `f`, it meets the core `f(S)` only at its centre
(`TauCeti.preimage_tubeNormalDisc_range`). -/
def _root_.ContinuousMap.tubeNormalDisc (Φ : C(TotalSpace ℂ N, Y)) (x : S) (φ : ℂ ≃L[ℝ] N x) :
    C(𝔻, Y) :=
  Φ.comp ⟨fun z ↦ TotalSpace.mk' ℂ x (φ z), (FiberBundle.continuous_totalSpaceMk ℂ N x).comp
    (φ.continuous.comp Complex.UnitDisc.continuous_coe)⟩

@[simp]
theorem _root_.ContinuousMap.tubeNormalDisc_apply (x : S) (φ : ℂ ≃L[ℝ] N x) (z : 𝔻) :
    Φ.tubeNormalDisc x φ z = Φ (TotalSpace.mk' ℂ x (φ z)) :=
  (rfl)

/-- The normal discs of a map `Φ : N → Y` lie in its image. -/
theorem range_tubeNormalDisc_subset (x : S) (φ : ℂ ≃L[ℝ] N x) :
    range (Φ.tubeNormalDisc x φ) ⊆ range Φ :=
  range_comp_subset_range _ Φ

/-- A normal disc of a tube meets the core exactly at its centre. -/
theorem preimage_tubeNormalDisc_range (hΦ : Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (x : S) (φ : ℂ ≃L[ℝ] N x) :
    Φ.tubeNormalDisc x φ ⁻¹' range f = {0} := by
  ext z
  rw [mem_preimage, ContinuousMap.tubeNormalDisc_apply, mem_singleton_iff]
  refine ⟨fun hz ↦ by_contra fun hz0 ↦ ?_, fun hz ↦ ?_⟩
  · refine mapsTo_zeroSectionCompl_compl_range hΦ hΦf (mem_zeroSectionCompl.2 ?_) hz
    exact φ.map_ne_zero_iff.2 fun h ↦ hz0 (Complex.UnitDisc.coe_eq_zero.1 h)
  · subst hz
    exact ⟨x, by rw [← hΦf]; simp [zeroSection]⟩

/-- A normal disc of a tube meets the core in a compact set. -/
theorem isCompact_preimage_tubeNormalDisc_range (hΦ : Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (x : S) (φ : ℂ ≃L[ℝ] N x) :
    IsCompact (Φ.tubeNormalDisc x φ ⁻¹' range f) := by
  rw [preimage_tubeNormalDisc_range hΦ hΦf]
  exact isCompact_singleton

/-- In a frame `φ : ℂ ≃ N_x` of a fibre, the points where a continuous function `ρ` on the total
space is at most `1` form a closed set. For a fibre gauge `ρ`, they are the points of the frame
in the disc bundle `{ρ ≤ 1}`. -/
theorem isClosed_setOf_apply_mk'_le_one {ρ : TotalSpace ℂ N → ℝ} (hρ : Continuous ρ) (x : S)
    (φ : ℂ ≃L[ℝ] N x) : IsClosed {z : ℂ | ρ (TotalSpace.mk' ℂ x (φ z)) ≤ 1} :=
  isClosed_le (hρ.comp ((FiberBundle.continuous_totalSpaceMk ℂ N x).comp φ.continuous))
    continuous_const

/-! ### The charge of a normal disc -/

variable (a : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
  (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)

/-- **The charge of a normal disc is read on the fibre.** For a tube `Φ` around `f`, the charge of a
class `a ∈ H²(Y, Y ∖ f(S); ℤ)` on the normal disc at `x` in the frame `φ` is the pairing of the
restriction of `a` to the fibre pair over `x`, read in `(ℂ, ℂ ∖ {0})` through `φ`, with the local
orientation of `ℂ`. -/
theorem relativeCharge_tubeNormalDisc_eq_singularKronecker (hΦ : Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (x : S) (φ : ℂ ≃L[ℝ] N x) :
    relativeCharge a (Φ.tubeNormalDisc x φ) (isCompact_preimage_tubeNormalDisc_range hΦ hΦf x φ) =
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (φ.complZeroPairIso.hom ≫ fiberThomPairMap ℂ N x ≫
          tubePairMap ℂ N Φ hΦ hΦf) 2 a)).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val).down := by
  -- The normal disc is the restriction to the unit disc of `g : v ↦ Φ (φ v)`, which meets the core
  -- only at the origin, and the composite map of pairs is `g`.
  let g : C(ℂ, Y) := Φ.comp ⟨fun v ↦ TotalSpace.mk' ℂ x (φ v),
    (FiberBundle.continuous_totalSpaceMk ℂ N x).comp φ.continuous⟩
  have hg : MapsTo g {0}ᶜ (range f)ᶜ := fun v hv ↦
    mapsTo_zeroSectionCompl_compl_range hΦ hΦf (mem_zeroSectionCompl.2 (φ.map_ne_zero_iff.2 hv))
  have hpair : φ.complZeroPairIso.hom ≫ fiberThomPairMap ℂ N x ≫ tubePairMap ℂ N Φ hΦ hΦf =
      TopPair.ofSubsetMap (TopCat.ofHom g) hg :=
    TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun v ↦ by
      simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, fiberThomPairMap_fst_apply,
        tubePairMap_fst, TopPair.ofSubsetMap_fst_apply]
      simp [g, tubeHom_apply (B := S) ℂ N (X := Y) (Φ := Φ)])
  rw [hpair]
  exact relativeCharge_comp_coe_eq_singularKronecker a g hg
    ⟨x, by simp [g, ← hΦf, zeroSection]⟩ _

/-! ### The Thom class of a tube -/

variable [VectorBundle ℝ ℂ N] (oN : VectorBundleOrientation ℂ N (Fin 2))

/-- **The charge of the Thom class of a tube on a normal disc.** Let `Φ` be a tube around `f` with
closed core on an oriented plane bundle `N`, and read the Thom class of `N` as a class of
`H²(Y, Y ∖ f(S); ℤ)` through the tube. Its charge on the normal disc at `x` in the frame `φ` is the
pairing of the local generator selected by `ω` with the local orientation of `ℂ`, for the
orientation `ω` of `ℂ` that `φ` carries to the orientation of `N_x`. -/
theorem relativeCharge_tubeNormalDisc_thomClass (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f)) (x : S)
    (φ : ℂ ≃L[ℝ] N x) {ω : Orientation ℝ ℂ (Fin 2)} (hω : ω.map (Fin 2) φ.toLinearEquiv = oN x) :
    relativeCharge ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ N hΦ hΦf hf 2).inv
        (oN.thomClass Complex.finrank_real_complex))
      (Φ.tubeNormalDisc x φ) (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ) =
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2
        (ω.localCohomologyClass Complex.finrank_real_complex)).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val).down := by
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := ℂ) (E := N) x
  set eb := (trivializationAt ℂ N x).continuousLinearEquivAt ℝ x hb
  -- The trivialization at `x` reads the orientation of `N_x` as `ω` carried by `φ` and `eb`.
  have hmap : (trivializationAt ℂ N x).mapOrientation (Fin 2) hb (oN x) =
      ω.map (Fin 2) (φ.trans eb).toLinearEquiv := by
    rw [Trivialization.mapOrientation_apply, ← hω]
    exact (Orientation.map_trans _ _ _).symm
  rw [relativeCharge_tubeNormalDisc_eq_singularKronecker _ hΦ.injective hΦf,
    TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply,
    ← tubeCohomologyIso_hom (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ N hΦ
      hΦf hf 2, Iso.inv_hom_id_apply,
    oN.singularCohomologyMap_fiberThomPairMap_thomClass _ _ hb, hmap,
    ← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
    ← ContinuousLinearEquiv.complZeroPairIso_trans,
    Orientation.singularCohomologyMap_localCohomologyClass]

/-- **The Thom class of a tube has charge one on positively oriented normal discs.** Under the
hypotheses of `TauCeti.relativeCharge_tubeNormalDisc_thomClass`, if the frame `φ` carries the
complex orientation of `ℂ` to the orientation of `N_x`, the charge is `1`. -/
theorem relativeCharge_tubeNormalDisc_thomClass_eq_one (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f)) (x : S)
    (φ : ℂ ≃L[ℝ] N x) (hφ : Complex.orientation.map (Fin 2) φ.toLinearEquiv = oN x) :
    relativeCharge ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ N hΦ hΦf hf 2).inv
        (oN.thomClass Complex.finrank_real_complex))
      (Φ.tubeNormalDisc x φ) (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ) =
      1 := by
  rw [relativeCharge_tubeNormalDisc_thomClass oN hΦ hΦf hf x φ hφ,
    Orientation.kronecker_localCohomologyClass, ULift.one_down]

/-- **The Thom class of a tube has charge `-1` on negatively oriented normal discs.** Under the
hypotheses of `TauCeti.relativeCharge_tubeNormalDisc_thomClass`, if the frame `φ` carries the
complex orientation of `ℂ` to the opposite of the orientation of `N_x`, the charge is `-1`. -/
theorem relativeCharge_tubeNormalDisc_thomClass_eq_neg_one (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f)) (x : S)
    (φ : ℂ ≃L[ℝ] N x) (hφ : Complex.orientation.map (Fin 2) φ.toLinearEquiv = -oN x) :
    relativeCharge ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ N hΦ hΦf hf 2).inv
        (oN.thomClass Complex.finrank_real_complex))
      (Φ.tubeNormalDisc x φ) (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ) =
      -1 := by
  rw [relativeCharge_tubeNormalDisc_thomClass oN hΦ hΦf hf x φ (ω := -Complex.orientation)
    (by rw [Orientation.map_neg, hφ]; exact neg_neg (oN x)),
    Orientation.localCohomologyClass_neg, map_neg, ModuleCat.hom_neg, LinearMap.neg_apply,
    Orientation.kronecker_localCohomologyClass, ULift.neg_down, ULift.one_down]

/-! ### Classes are determined by their charges -/

/-- **Classes on the core of a tube are determined by their charges.** Let `Φ` be a tube around `f`
with closed core on a real plane bundle `N`, and choose a frame `φ x` of every fibre. Two classes of
`H²(Y, Y ∖ f(S); ℤ)` with the same charge on the normal disc at every `x` in the frame `φ x` are
equal. -/
theorem singularCohomology_ext_relativeCharge_tubeNormalDisc (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f))
    {a₁ a₂ : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (φ : ∀ x, ℂ ≃L[ℝ] N x)
    (ha : ∀ x, relativeCharge a₁ (Φ.tubeNormalDisc x (φ x))
        (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x (φ x)) =
      relativeCharge a₂ (Φ.tubeNormalDisc x (φ x))
        (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x (φ x))) :
    a₁ = a₂ := by
  -- By excision along the open tube, it suffices to compare the classes on the Thom pair.
  refine (ConcreteCategory.bijective_of_isIso (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ N hΦ hΦf hf 2).hom).1 ?_
  rw [tubeCohomologyIso_hom]
  -- Classes of the Thom pair in the top degree are determined on the fibres.
  have hext {n : ℕ} (hn : finrank ℝ ℂ = n)
      {u v : (thomPair ℂ N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
      (h : ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap ℂ N b) n u =
        TopPair.singularCohomologyMap (fiberThomPairMap ℂ N b) n v) : u = v := by
    subst hn
    exact singularCohomology_thomPair_ext h
  refine hext Complex.finrank_real_complex fun x ↦ ?_
  -- On the fibre over `x`, read the classes in `(ℂ, ℂ ∖ {0})` through the frame `φ x`, where they
  -- are determined by their pairing with the local orientation, that is by their charges.
  refine (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMapIso
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (φ x).complZeroPairIso 2).hom).1
    (Complex.orientation.localCohomology_ext Complex.finrank_real_complex (ULift.ext ?_))
  rw [TopPair.singularCohomologyMapIso_hom]
  have hx := ha x
  rwa [relativeCharge_tubeNormalDisc_eq_singularKronecker _ hΦ.injective hΦf,
    relativeCharge_tubeNormalDisc_eq_singularKronecker _ hΦ.injective hΦf,
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply] at hx

/-! ### Frames and charges along the core -/

omit [VectorBundle ℝ ℂ N] in
/-- **The charge of a normal disc depends only on the orientation of the frame.** Two frames of the
fibre over `x` carrying the complex orientation of `ℂ` to the same orientation of `N_x` give normal
discs with the same charge for every class: the change of frame is an orientation-preserving
automorphism of `ℂ`, which fixes the local orientation of `ℂ`. -/
theorem relativeCharge_tubeNormalDisc_eq_of_map_eq (hΦ : Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (x : S) {φ φ' : ℂ ≃L[ℝ] N x}
    (h : Complex.orientation.map (Fin 2) φ.toLinearEquiv =
      Complex.orientation.map (Fin 2) φ'.toLinearEquiv) :
    relativeCharge a (Φ.tubeNormalDisc x φ) (isCompact_preimage_tubeNormalDisc_range hΦ hΦf x φ) =
      relativeCharge a (Φ.tubeNormalDisc x φ')
        (isCompact_preimage_tubeNormalDisc_range hΦ hΦf x φ') := by
  -- `φ'` is an automorphism `k` of `ℂ` followed by `φ`, and `k` preserves the orientation of `ℂ`.
  obtain ⟨k, rfl⟩ : ∃ k : ℂ ≃L[ℝ] ℂ, φ' = k.trans φ := ⟨φ'.trans φ.symm, by ext; simp⟩
  have hko : Complex.orientation.map (Fin 2) k.toLinearEquiv = Complex.orientation := by
    refine (Orientation.map (Fin 2) φ.toLinearEquiv).injective ?_
    rw [h, ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans]
  -- Pulling back along `k` fixes the pairing with the local orientation, which `k` preserves.
  rw [relativeCharge_tubeNormalDisc_eq_singularKronecker _ hΦ hΦf,
    relativeCharge_tubeNormalDisc_eq_singularKronecker _ hΦ hΦf,
    ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom, Category.assoc,
    TopPair.singularCohomologyMap_comp_apply k.complZeroPairIso.hom]
  conv_rhs => rw [TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← LocalOrientation.coe_map, ← Orientation.localOrientation_map k _ Complex.finrank_real_complex
      Complex.finrank_real_complex, hko]

omit [VectorBundle ℝ ℂ N] in
/-- **Charges are constant along a continuous family of frames.** Let `p` be a path in `S` and
`ψ t` a frame of the fibre over `p t`, depending continuously on `t`. The normal discs at the ends
of the path, in the frames `ψ 0` and `ψ 1`, have the same charge for every class: the family moves
one disc to the other through normal discs, which meet the core only at their centres. -/
theorem relativeCharge_tubeNormalDisc_eq_of_continuous (hΦ : Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (p : C(unitInterval, S))
    (ψ : ∀ t, ℂ ≃L[ℝ] N (p t))
    (hψ : Continuous fun q : unitInterval × ℂ ↦ TotalSpace.mk' ℂ (p q.1) (ψ q.1 q.2)) :
    relativeCharge a (Φ.tubeNormalDisc (p 0) (ψ 0))
        (isCompact_preimage_tubeNormalDisc_range hΦ hΦf _ _) =
      relativeCharge a (Φ.tubeNormalDisc (p 1) (ψ 1))
        (isCompact_preimage_tubeNormalDisc_range hΦ hΦf _ _) := by
  let F : (Φ.tubeNormalDisc (p 0) (ψ 0)).Homotopy (Φ.tubeNormalDisc (p 1) (ψ 1)) :=
    { toFun := fun q ↦ Φ (TotalSpace.mk' ℂ (p q.1) (ψ q.1 q.2))
      continuous_toFun := Φ.continuous.comp
        (hψ.comp (continuous_fst.prodMk (Complex.UnitDisc.continuous_coe.comp continuous_snd)))
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  -- The homotopy at time `t` is a normal disc at `p t`, which meets the core at its centre.
  refine relativeCharge_eq_of_homotopy_of_mem_iff a F (fun t z ↦ ?_) _ _
  rw [show F (t, z) = Φ.tubeNormalDisc (p t) (ψ t) z from
      (ContinuousMap.tubeNormalDisc_apply _ _ _).symm, ← mem_preimage,
    preimage_tubeNormalDisc_range hΦ hΦf, mem_singleton_iff]

/-- **The Thom class detects the orientation of a frame.** A frame of the fibre over `x` carries the
complex orientation of `ℂ` to the orientation of `N_x` exactly when the Thom class of the tube has
charge `1` on the normal disc at `x` in that frame. -/
theorem relativeCharge_tubeNormalDisc_thomClass_eq_one_iff (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f)) (x : S)
    (φ : ℂ ≃L[ℝ] N x) :
    relativeCharge ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ N hΦ hΦf hf 2).inv
        (oN.thomClass Complex.finrank_real_complex))
      (Φ.tubeNormalDisc x φ) (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ) = 1 ↔
      Complex.orientation.map (Fin 2) φ.toLinearEquiv = oN x := by
  -- The fibre is a plane, so `φ` carries the complex orientation to `oN x` or to `-oN x`.
  have := Module.Finite.equiv φ.toLinearEquiv
  have := Module.Free.of_equiv φ.toLinearEquiv
  refine ⟨fun h ↦ (Orientation.eq_or_eq_neg _ (oN x) (by rw [Nat.card_fin,
      ← φ.toLinearEquiv.finrank_eq, Complex.finrank_real_complex])).resolve_right fun hφ ↦ ?_,
    relativeCharge_tubeNormalDisc_thomClass_eq_one oN hΦ hΦf hf x φ⟩
  rw [relativeCharge_tubeNormalDisc_thomClass_eq_neg_one oN hΦ hΦf hf x φ hφ] at h
  exact absurd h (by decide)

/-- **Transport of normal discs along paths in the core.** Let `x` and `y` be points of `S` joined
by a path. For every frame `φ` of the fibre over `x` there is a frame of the fibre over `y` whose
normal disc has the same charge as that of `φ` for every class: the end of a continuous frame along
the path starting at `φ`. -/
theorem exists_forall_relativeCharge_tubeNormalDisc_eq_of_joined
    [∀ x, IsTopologicalAddGroup (N x)] [∀ x, ContinuousSMul ℝ (N x)] (hΦ : Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) {x y : S} (hxy : Joined x y) (φ : ℂ ≃L[ℝ] N x) :
    ∃ φ' : ℂ ≃L[ℝ] N y,
      ∀ a : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      relativeCharge a (Φ.tubeNormalDisc x φ)
          (isCompact_preimage_tubeNormalDisc_range hΦ hΦf x φ) =
        relativeCharge a (Φ.tubeNormalDisc y φ')
          (isCompact_preimage_tubeNormalDisc_range hΦ hΦf y φ') := by
  obtain ⟨p, rfl, rfl⟩ : ∃ p : C(unitInterval, S), p 0 = x ∧ p 1 = y :=
    ⟨hxy.somePath.toContinuousMap, hxy.somePath.source, hxy.somePath.target⟩
  -- A continuous frame along the path, starting at `φ`.
  obtain ⟨ψ, hψ⟩ := exists_continuous_frame (𝕜 := ℝ) (F := ℂ) (E := N) (f := p) p.continuous
  let ψ' : ∀ t, ℂ ≃L[ℝ] N (p t) := fun t ↦ (φ.trans (ψ 0).symm).trans (ψ t)
  have hψ' : Continuous fun q : unitInterval × ℂ ↦ TotalSpace.mk' ℂ (p q.1) (ψ' q.1 q.2) :=
    hψ.comp (continuous_fst.prodMk ((φ.trans (ψ 0).symm).continuous.comp continuous_snd))
  have h0 : ψ' 0 = φ := by
    ext v
    simp [ψ']
  refine ⟨ψ' 1, fun a ↦ ?_⟩
  have h := relativeCharge_tubeNormalDisc_eq_of_continuous a hΦ hΦf p ψ' hψ'
  rwa [h0] at h

/-- **Charges are constant along paths in the core.** Normal discs at points `x` and `y` of `S`
joined by a path, in frames carrying the complex orientation of `ℂ` to the orientations of `N_x` and
`N_y`, have the same charge for every class. -/
theorem relativeCharge_tubeNormalDisc_eq_of_joined [∀ x, IsTopologicalAddGroup (N x)]
    [∀ x, ContinuousSMul ℝ (N x)] (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f)) {x y : S}
    (hxy : Joined x y) {φ : ℂ ≃L[ℝ] N x}
    (hφ : Complex.orientation.map (Fin 2) φ.toLinearEquiv = oN x) {φ' : ℂ ≃L[ℝ] N y}
    (hφ' : Complex.orientation.map (Fin 2) φ'.toLinearEquiv = oN y) :
    relativeCharge a (Φ.tubeNormalDisc x φ)
        (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ) =
      relativeCharge a (Φ.tubeNormalDisc y φ')
        (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf y φ') := by
  -- Transport `φ` to a frame `ψ` over `y`. It is again positively oriented, since the Thom class
  -- has the same charge along `ψ` as along `φ`, and this charge detects the orientation.
  obtain ⟨ψ, hψ⟩ :=
    exists_forall_relativeCharge_tubeNormalDisc_eq_of_joined hΦ.injective hΦf hxy φ
  have hψo : Complex.orientation.map (Fin 2) ψ.toLinearEquiv = oN y :=
    (relativeCharge_tubeNormalDisc_thomClass_eq_one_iff oN hΦ hΦf hf y ψ).1 <|
      (hψ _).symm.trans (relativeCharge_tubeNormalDisc_thomClass_eq_one oN hΦ hΦf hf x φ hφ)
  exact (hψ a).trans
    (relativeCharge_tubeNormalDisc_eq_of_map_eq a hΦ.injective hΦf y (hψo.trans hφ'.symm))

/-- **A class on a path-connected core is determined by its charge on one normal disc.** Let `Φ` be
a tube around `f` with closed core on a real plane bundle over a path-connected space. Two classes
of `H²(Y, Y ∖ f(S); ℤ)` with the same charge on one normal disc are equal. -/
theorem singularCohomology_ext_relativeCharge_tubeNormalDisc_of_pathConnectedSpace
    [∀ x, IsTopologicalAddGroup (N x)] [∀ x, ContinuousSMul ℝ (N x)] [PathConnectedSpace S]
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f))
    {a₁ a₂ : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (x : S) (φ : ℂ ≃L[ℝ] N x)
    (ha : relativeCharge a₁ (Φ.tubeNormalDisc x φ)
        (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ) =
      relativeCharge a₂ (Φ.tubeNormalDisc x φ)
        (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ)) :
    a₁ = a₂ := by
  -- Transport the frame `φ` to every fibre.
  choose ψ hψ using fun y ↦ exists_forall_relativeCharge_tubeNormalDisc_eq_of_joined
    hΦ.injective hΦf (PathConnectedSpace.joined x y) φ
  exact singularCohomology_ext_relativeCharge_tubeNormalDisc hΦ hΦf hf ψ fun y ↦
    (hψ y a₁).symm.trans (ha.trans (hψ y a₂))

omit [VectorBundle ℝ ℂ N] in
/-- **Small normal discs.** Let `W` be an open neighbourhood of a point `f x` of the core. Every
frame of the fibre over `x` has a positive rescaling whose normal disc lies in `W`. -/
theorem exists_pos_range_tubeNormalDisc_smulOfNeZero_trans_subset
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (x : S) (φ : ℂ ≃L[ℝ] N x) {W : Set Y}
    (hW : IsOpen W) (hx : f x ∈ W) :
    ∃ (δ : ℝ) (hδ : 0 < δ), range (Φ.tubeNormalDisc x
      ((LinearEquiv.smulOfNeZero ℝ ℂ δ hδ.ne').toContinuousLinearEquiv.trans φ)) ⊆ W := by
  -- In the frame `φ`, the fibre stays in `W` on a disc of radius `δ`.
  have hO : IsOpen {v : ℂ | Φ (TotalSpace.mk' ℂ x (φ v)) ∈ W} :=
    hW.preimage (Φ.continuous.comp ((FiberBundle.continuous_totalSpaceMk ℂ N x).comp
      φ.continuous))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO 0 (by
    simpa [← hΦf, zeroSection] using hx)
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [ContinuousMap.tubeNormalDisc_apply, ContinuousLinearEquiv.trans_apply]
  refine hball (mem_ball_zero_iff.2 ?_)
  rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply, norm_smul,
    Real.norm_of_nonneg hδ.le]
  exact mul_lt_of_lt_one_right hδ z.norm_lt_one

omit [VectorBundle ℝ ℂ N] in
/-- **Small positively oriented normal discs.** Every open neighbourhood `W` of a point `f x` of the
core contains a normal disc at `x` in a frame carrying the complex orientation of `ℂ` to the
orientation of `N_x`. -/
theorem exists_map_orientation_eq_and_range_tubeNormalDisc_subset [VectorBundle ℝ ℂ N]
    (oN : VectorBundleOrientation ℂ N (Fin 2)) (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (x : S)
    {W : Set Y} (hW : IsOpen W) (hx : f x ∈ W) :
    ∃ φ : ℂ ≃L[ℝ] N x, Complex.orientation.map (Fin 2) φ.toLinearEquiv = oN x ∧
      range (Φ.tubeNormalDisc x φ) ⊆ W := by
  -- Rescale a positively oriented frame, read from a trivialization.
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ ≃L[ℝ] N x, Complex.orientation.map (Fin 2) φ.toLinearEquiv = oN x := by
    obtain ⟨t, -, hy, σ, h⟩ := oN.exists_isOpen_map_orientation x
    exact ⟨_, h x (FiberBundle.mem_baseSet_trivializationAt' x) hy⟩
  obtain ⟨δ, hδ, hδW⟩ := exists_pos_range_tubeNormalDisc_smulOfNeZero_trans_subset hΦf x φ hW hx
  refine ⟨_, ?_, hδW⟩
  rw [ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, Orientation.map_smulOfNeZero_of_pos _ hδ, hφ]

/-! ### Classes on the core of a tube -/

/-- **A class on the core of a tube is a multiple of its Thom class.** Let `Φ` be a tube around
`f` with closed core on an oriented plane bundle `N` over a path-connected space `S`. Every class
`a ∈ H²(Y, Y ∖ f(S); ℤ)` is its charge on any positively oriented normal disc times the Thom class
of `N` read in `H²(Y, Y ∖ f(S); ℤ)` through the tube. -/
theorem eq_relativeCharge_tubeNormalDisc_smul [∀ x, IsTopologicalAddGroup (N x)]
    [∀ x, ContinuousSMul ℝ (N x)] [PathConnectedSpace S] (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (hf : IsClosed (range f)) (x : S)
    (φ : ℂ ≃L[ℝ] N x) (hφ : Complex.orientation.map (Fin 2) φ.toLinearEquiv = oN x) :
    a = relativeCharge a (Φ.tubeNormalDisc x φ)
        (isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf x φ) •
      (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ N hΦ
        hΦf hf 2).inv (oN.thomClass Complex.finrank_real_complex) := by
  -- Every fibre has a positively oriented frame.
  choose φ' hφ' _ using fun y ↦
    exists_map_orientation_eq_and_range_tubeNormalDisc_subset oN hΦf y isOpen_univ (mem_univ _)
  refine singularCohomology_ext_relativeCharge_tubeNormalDisc hΦ hΦf hf φ' fun y ↦ ?_
  rw [relativeCharge_zsmul, relativeCharge_tubeNormalDisc_thomClass_eq_one oN hΦ hΦf hf y _ (hφ' y),
    mul_one, relativeCharge_tubeNormalDisc_eq_of_joined a oN hΦ hΦf hf
      (PathConnectedSpace.joined x y) hφ (hφ' y)]

end Tube

/-! ### Tubes on plane bundles with a complex structure -/

section ComplexStructure

local instance instFactFinrankComplexKroneckerChargeTube : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

namespace Bundle.ContinuousComplexStructure

variable {S : Type} [TopologicalSpace S] {N : S → Type} [∀ x, AddCommGroup (N x)]
  [∀ x, Module ℝ (N x)] [∀ x, TopologicalSpace (N x)] [∀ x, IsTopologicalAddGroup (N x)]
  [∀ x, ContinuousSMul ℝ (N x)] [TopologicalSpace (TotalSpace ℂ N)] [FiberBundle ℂ N]
  [VectorBundle ℝ ℂ N] (K : ContinuousComplexStructure ℂ N) {Y : Type} [TopologicalSpace Y]

/-- The normal discs of the tube `K.complexTube ℂ Φ` on the complex line bundle `K.Fiber` are those
of `Φ`. -/
theorem tubeNormalDisc_complexTube (Φ : C(TotalSpace ℂ N, Y)) (x : S) (φ : ℂ ≃L[ℝ] K.Fiber x) :
    (K.complexTube ℂ Φ).tubeNormalDisc x φ = Φ.tubeNormalDisc x (φ.trans (K.fiberEquiv x)) := by
  ext z
  rw [ContinuousMap.tubeNormalDisc_apply, ContinuousMap.tubeNormalDisc_apply, complexTube_apply,
    ContinuousLinearEquiv.trans_apply]

end Bundle.ContinuousComplexStructure

end ComplexStructure

/-! ### Complex-linear normal discs -/

/-- **Small complex-linear normal discs.** Let `Φ` be a tube around `f` on a complex line bundle
`N`. Every open neighbourhood `W` of a point `f x` of the core contains a normal disc at `x` in a
complex-linear frame `z ↦ z • n` of `N_x`. -/
theorem exists_forall_eq_smul_and_range_tubeNormalDisc_subset {S : Type} [TopologicalSpace S]
    {N : S → Type} [∀ x, AddCommGroup (N x)] [∀ x, Module ℂ (N x)] [∀ x, TopologicalSpace (N x)]
    [TopologicalSpace (TotalSpace ℂ N)] [FiberBundle ℂ N] [VectorBundle ℂ ℂ N] {Y : Type}
    [TopologicalSpace Y] {f : C(S, Y)} {Φ : C(TotalSpace ℂ N, Y)}
    (hΦf : ∀ b, Φ (zeroSection ℂ N b) = f b) (x : S) {W : Set Y} (hW : IsOpen W) (hx : f x ∈ W) :
    ∃ φ : ℂ ≃L[ℝ] N x, (∀ z, φ z = z • φ 1) ∧ range (Φ.tubeNormalDisc x φ) ⊆ W := by
  -- Rescale the frame read from a trivialization.
  let φ := ((trivializationAt ℂ N x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt ℂ N x)).symm
  have hφ (z : ℂ) : φ.restrictScalars' ℝ z = z • φ.restrictScalars' ℝ 1 := by
    rw [ContinuousLinearEquiv.coe_restrictScalars', ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨δ, hδ, hδW⟩ :=
    exists_pos_range_tubeNormalDisc_smulOfNeZero_trans_subset hΦf x (φ.restrictScalars' ℝ) hW hx
  refine ⟨_, fun z ↦ ?_, hδW⟩
  simp only [ContinuousLinearEquiv.trans_apply, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.smulOfNeZero_apply]
  rw [hφ (δ • z), hφ (δ • 1), smul_smul]
  simp [mul_comm]

/-! ### Finitely many tubes -/

section Family

variable {ι : Type*} {S : ι → Type} [∀ i, TopologicalSpace (S i)] {N : ∀ i, S i → Type}
  [∀ i x, AddCommGroup (N i x)] [∀ i x, Module ℝ (N i x)] [∀ i x, TopologicalSpace (N i x)]
  [∀ i, TopologicalSpace (TotalSpace ℂ (N i))] [∀ i, FiberBundle ℂ (N i)]
  {Y : Type} [TopologicalSpace Y] {f : ∀ i, C(S i, Y)} {Φ : ∀ i, C(TotalSpace ℂ (N i), Y)}

/-- A normal disc of one of a family of tubes which misses the cores of the others meets the union
of the cores exactly at its centre. The images of the tubes may overlap. -/
theorem preimage_tubeNormalDisc_iUnion_range_of_disjoint {i : ι} (hΦ : Injective (Φ i))
    (hΦf : ∀ b, Φ i (zeroSection ℂ (N i) b) = f i b) {x : S i} {φ : ℂ ≃L[ℝ] N i x}
    (hd : ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc x φ)) (range (f j))) :
    (Φ i).tubeNormalDisc x φ ⁻¹' ⋃ j, range (f j) = {0} :=
  (preimage_iUnion_eq_of_ne ((Φ i).tubeNormalDisc x φ) fun j hji _ hz ↦
    (hd j hji).ne_of_mem (mem_range_self _) hz rfl).trans
      (preimage_tubeNormalDisc_range hΦ hΦf x φ)

/-- A normal disc of one of a family of tubes, the image of each tube missing the cores of the
others, meets the union of their cores exactly at its centre. -/
theorem preimage_tubeNormalDisc_iUnion_range (hΦ : ∀ i, Injective (Φ i))
    (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j))) (i : ι) (x : S i)
    (φ : ℂ ≃L[ℝ] N i x) :
    (Φ i).tubeNormalDisc x φ ⁻¹' ⋃ j, range (f j) = {0} :=
  preimage_tubeNormalDisc_iUnion_range_of_disjoint (hΦ i) (hΦf i) fun _ hji ↦
    (hd hji.symm).mono_left (range_tubeNormalDisc_subset x φ)

/-- A normal disc of one of a family of tubes which misses the cores of the others meets the union
of the cores in a compact set. The images of the tubes may overlap. -/
theorem isCompact_preimage_tubeNormalDisc_iUnion_range_of_disjoint {i : ι} (hΦ : Injective (Φ i))
    (hΦf : ∀ b, Φ i (zeroSection ℂ (N i) b) = f i b) {x : S i} {φ : ℂ ≃L[ℝ] N i x}
    (hd : ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc x φ)) (range (f j))) :
    IsCompact ((Φ i).tubeNormalDisc x φ ⁻¹' ⋃ j, range (f j)) := by
  rw [preimage_tubeNormalDisc_iUnion_range_of_disjoint hΦ hΦf hd]
  exact isCompact_singleton

/-- **Normal discs missing the other cores.** For finitely many closed, pairwise disjoint sets
`f j (S j)`, a tube `Φ i` around `f i` on a real plane bundle has, at every point of its core, a
normal disc missing `f j (S j)` for all `j ≠ i`. -/
theorem exists_disjoint_range_tubeNormalDisc [Finite ι] {i : ι} [VectorBundle ℝ ℂ (N i)]
    (hΦf : ∀ b, Φ i (zeroSection ℂ (N i) b) = f i b) (hf : ∀ j, IsClosed (range (f j)))
    (hdf : Pairwise (Disjoint on fun j ↦ range (f j))) (x : S i) :
    ∃ φ : ℂ ≃L[ℝ] N i x, ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc x φ)) (range (f j)) := by
  obtain ⟨W, hW, hxW, hWd⟩ :=
    (locallyFinite_of_finite _).exists_isOpen_mem_forall_ne_disjoint hf hdf (mem_range_self x)
  -- Rescale the frame read from a trivialization.
  obtain ⟨δ, hδ, hδW⟩ := exists_pos_range_tubeNormalDisc_smulOfNeZero_trans_subset hΦf x
    ((trivializationAt ℂ (N i) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm hW hxW
  exact ⟨_, fun j hj ↦ (hWd j hj).mono_left hδW⟩

/-- **Positively oriented normal discs missing the other cores.** For finitely many closed, pairwise
disjoint sets `f j (S j)`, a tube `Φ i` around `f i` on an oriented plane bundle has, at every point
of its core, a positively oriented normal disc missing `f j (S j)` for all `j ≠ i`. -/
theorem exists_map_orientation_eq_and_disjoint_range_tubeNormalDisc [Finite ι] {i : ι}
    [VectorBundle ℝ ℂ (N i)] (oN : VectorBundleOrientation ℂ (N i) (Fin 2))
    (hΦf : ∀ b, Φ i (zeroSection ℂ (N i) b) = f i b) (hf : ∀ j, IsClosed (range (f j)))
    (hdf : Pairwise (Disjoint on fun j ↦ range (f j))) (x : S i) :
    ∃ φ : ℂ ≃L[ℝ] N i x, Complex.orientation.map (Fin 2) φ.toLinearEquiv = oN x ∧
      ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc x φ)) (range (f j)) := by
  obtain ⟨W, hW, hxW, hWd⟩ :=
    (locallyFinite_of_finite _).exists_isOpen_mem_forall_ne_disjoint hf hdf (mem_range_self x)
  obtain ⟨φ, hφ, hφW⟩ :=
    exists_map_orientation_eq_and_range_tubeNormalDisc_subset oN hΦf x hW hxW
  exact ⟨φ, hφ, fun j hj ↦ (hWd j hj).mono_left hφW⟩

/-- A normal disc of one of a family of tubes, the image of each tube missing the cores of the
others, meets the union of their cores in a compact set. -/
theorem isCompact_preimage_tubeNormalDisc_iUnion_range (hΦ : ∀ i, Injective (Φ i))
    (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j))) (i : ι) (x : S i)
    (φ : ℂ ≃L[ℝ] N i x) :
    IsCompact ((Φ i).tubeNormalDisc x φ ⁻¹' ⋃ j, range (f j)) := by
  rw [preimage_tubeNormalDisc_iUnion_range hΦ hΦf hd]
  exact isCompact_singleton

variable [∀ i, VectorBundle ℝ ℂ (N i)] [∀ i x, IsTopologicalAddGroup (N i x)]
  [∀ i x, ContinuousSMul ℝ (N i x)] [∀ i, PathConnectedSpace (S i)] [Fintype ι]
  (oN : ∀ i, VectorBundleOrientation ℂ (N i) (Fin 2))

/-- **A class on the cores of tubes is the sum of their Thom classes weighted by its charges.** Let
`Φ i` be finitely many tubes with closed, pairwise disjoint, path-connected cores `f i (S i)` on
oriented plane bundles `N i`; the images of the tubes may overlap. Choose a positively oriented
normal disc of each `Φ i` missing the other cores. A class `c ∈ H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)` is the
sum over `i` of its charge on the `i`-th disc times the Thom class of `N i`, read in
`H²(Y, Y ∖ f i (S i); ℤ)` through the tube and restricted to the union of the cores. -/
theorem eq_sum_relativeCharge_tubeNormalDisc_smul
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i))) (hdf : Pairwise (Disjoint on fun i ↦ range (f i)))
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
    (hd : ∀ i, ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc (x i) (φ i))) (range (f j))) :
    c = ∑ i, relativeCharge c ((Φ i).tubeNormalDisc (x i) (φ i))
          (isCompact_preimage_tubeNormalDisc_iUnion_range_of_disjoint (hΦ i).injective (hΦf i)
            (hd i)) •
        TopCat.singularCohomologyComplRestrict _ ℤ _
          (subset_iUnion (fun i ↦ (range (f i) : Set (TopCat.of Y))) i) 2
          ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
            (N i) (hΦ i) (hΦf i) (hf i) 2).inv
              ((oN i).thomClass Complex.finrank_real_complex)) := by
  -- First `c` is a sum of classes `a i` supported on the separate cores.
  obtain ⟨a, rfl⟩ := TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint hf
    hdf c
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- On the normal disc of the tube `i`, which misses the other cores, the sum only sees `a i`.
  rw [relativeCharge_sum_singularCohomologyComplRestrict a
      (fun j hji z hz ↦ (hd i j hji).ne_of_mem (mem_range_self _) hz rfl)
      (isCompact_preimage_tubeNormalDisc_range (hΦ i).injective (hΦf i) (x i) (φ i)), ← map_zsmul,
    ← eq_relativeCharge_tubeNormalDisc_smul (a i) (oN i) (hΦ i) (hΦf i) (hf i) (x i) (φ i) (hφ i)]

omit [Fintype ι] in
/-- **A class on the cores of tubes is determined by its charges on one normal disc of each tube.**
Let `Φ i` be finitely many tubes with closed, pairwise disjoint, path-connected cores on real plane
bundles `N i`; the images of the tubes may overlap. Choose a normal disc of each `Φ i` missing the
other cores. Two classes supported on the union of the cores with the same charges on these discs
are equal. -/
theorem singularCohomology_iUnion_range_ext_relativeCharge_tubeNormalDisc [Finite ι]
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i))) (hdf : Pairwise (Disjoint on fun i ↦ range (f i)))
    {c₁ c₂ : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hd : ∀ i, ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc (x i) (φ i))) (range (f j)))
    (hc : ∀ i, relativeCharge c₁ ((Φ i).tubeNormalDisc (x i) (φ i))
        (isCompact_preimage_tubeNormalDisc_iUnion_range_of_disjoint (hΦ i).injective (hΦf i)
          (hd i)) =
      relativeCharge c₂ ((Φ i).tubeNormalDisc (x i) (φ i))
        (isCompact_preimage_tubeNormalDisc_iUnion_range_of_disjoint (hΦ i).injective (hΦf i)
          (hd i))) :
    c₁ = c₂ :=
  -- Each core carries a single disc, which determines the classes on that core.
  singularCohomology_iUnion_ext_relativeCharge hf hdf (T := fun _ ↦ Unit)
    (σ := fun i _ ↦ (Φ i).tubeNormalDisc (x i) (φ i))
    (fun i _ j hji _ hz ↦ (hd i j hji).ne_of_mem (mem_range_self _) hz rfl)
    (fun i _ ↦ isCompact_preimage_tubeNormalDisc_range (hΦ i).injective (hΦf i) (x i) (φ i))
    (fun i _ _ ha ↦ singularCohomology_ext_relativeCharge_tubeNormalDisc_of_pathConnectedSpace
      (hΦ i) (hΦf i) (hf i) (x i) (φ i) (ha ()))
    fun i _ _ ↦ hc i

omit [∀ i x, IsTopologicalAddGroup (N i x)] [∀ i x, ContinuousSMul ℝ (N i x)]
  [∀ i, PathConnectedSpace (S i)] [Fintype ι] in
/-- **Classes on the cores of tubes are determined by their charges.** Let `Φ i` be finitely many
tubes with closed, pairwise disjoint cores on real plane bundles `N i`. Two classes supported on
the union of the cores with the same charge on every disc meeting the cores in a compact set are
equal. -/
theorem singularCohomology_iUnion_range_ext_relativeCharge [Finite ι]
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i))) (hdf : Pairwise (Disjoint on fun i ↦ range (f i)))
    {c₁ c₂ : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : ∀ (σ : C(𝔻, Y)) (hσ : IsCompact (σ ⁻¹' ⋃ i, range (f i))),
      relativeCharge c₁ σ hσ = relativeCharge c₂ σ hσ) : c₁ = c₂ := by
  -- Every fibre has a frame whose normal disc misses the other cores; these discs determine the
  -- classes on each core.
  choose φ hd using fun (i : ι) (y : S i) ↦
    exists_disjoint_range_tubeNormalDisc (Φ := Φ) (hΦf i) hf hdf y
  exact singularCohomology_iUnion_ext_relativeCharge hf hdf
    (σ := fun i y ↦ (Φ i).tubeNormalDisc y (φ i y))
    (fun i y j hji _ hz ↦ (hd i y j hji).ne_of_mem (mem_range_self _) hz rfl)
    (fun i y ↦ isCompact_preimage_tubeNormalDisc_range (hΦ i).injective (hΦf i) y (φ i y))
    (fun i _ _ ↦ singularCohomology_ext_relativeCharge_tubeNormalDisc (hΦ i) (hΦf i) (hf i) (φ i))
    fun _ _ ↦ hc _

/-- **The absolute class of a relative class on disjoint cores.** Let `Φ i` be finitely many tubes
with closed, pairwise disjoint, path-connected cores `f i (S i)` on oriented plane bundles `N i`;
the images of the tubes may overlap. Choose a positively oriented normal disc of each `Φ i` missing
the other cores. The image in `H²(Y; ℤ)` of a class `c ∈ H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)` is the sum
over `i` of its charge on the `i`-th disc times the tubular extension of the Thom class of `N i`. -/
theorem singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_disjoint
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i))) (hdf : Pairwise (Disjoint on fun i ↦ range (f i)))
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
    (hd : ∀ i, ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc (x i) (φ i))) (range (f j))) :
    (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 c =
      ∑ i, relativeCharge c ((Φ i).tubeNormalDisc (x i) (φ i))
          (isCompact_preimage_tubeNormalDisc_iUnion_range_of_disjoint (hΦ i).injective (hΦf i)
            (hd i)) •
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i)
          (hΦ i) (hΦf i) (hf i) 2 ((oN i).thomClass Complex.finrank_real_complex) := by
  conv_lhs => rw [eq_sum_relativeCharge_tubeNormalDisc_smul oN hΦ hΦf hf hdf c x φ hφ hd]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply,
    tubeExtension_apply]

/-- **The absolute class of a relative class on the cores of tubes.** Let `Φ i` be finitely many
tubes with closed path-connected cores `f i (S i)` on oriented plane bundles `N i`, the image of
each tube missing the cores of the others. The image in `H²(Y; ℤ)` of a class
`c ∈ H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)` is the sum over `i` of its charge on a positively oriented normal
disc of `Φ i` times the tubular extension of the Thom class of `N i`. -/
theorem singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i)))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j)))
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i)) :
    (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 c =
      ∑ i, relativeCharge c ((Φ i).tubeNormalDisc (x i) (φ i))
          (isCompact_preimage_tubeNormalDisc_iUnion_range (fun i ↦ (hΦ i).injective) hΦf hd i
            (x i) (φ i)) •
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i)
          (hΦ i) (hΦf i) (hf i) 2 ((oN i).thomClass Complex.finrank_real_complex) :=
  -- The cores are disjoint, since each lies in the image of its tube.
  singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_disjoint oN hΦ hΦf hf
    (fun i _ hij ↦ (hd hij).mono_left (range_subset_iff.2 fun b ↦ mem_range.2 ⟨_, hΦf i b⟩)) c x φ
    hφ fun i _ hji ↦ (hd hji.symm).mono_left (range_tubeNormalDisc_subset (x i) (φ i))

omit [∀ i, VectorBundle ℝ ℂ (N i)] [∀ i x, IsTopologicalAddGroup (N i x)]
  [∀ i x, ContinuousSMul ℝ (N i x)] [∀ i, PathConnectedSpace (S i)] [Fintype ι] in
/-- A normal disc of one of a family of tubes, the image of each tube missing the sets
`Φ j {ρ j ≤ 1}` of the others, meets their union where `ρ i ≤ 1` in the frame `φ`. -/
theorem preimage_tubeNormalDisc_iUnion_image_gaugeDiscBundle (hΦ : ∀ i, Injective (Φ i))
    {ρ : ∀ i, TotalSpace ℂ (N i) → ℝ}
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (Φ j '' gaugeDiscBundle (ρ j))) (i : ι)
    (x : S i) (φ : ℂ ≃L[ℝ] N i x) :
    (Φ i).tubeNormalDisc x φ ⁻¹' ⋃ j, Φ j '' gaugeDiscBundle (ρ j) =
      ((↑) : 𝔻 → ℂ) ⁻¹' {z : ℂ | ρ i (TotalSpace.mk' ℂ x (φ z)) ≤ 1} := by
  -- The normal disc of the tube `i` lies in its image, which misses the sets of the others.
  rw [preimage_iUnion_eq_of_ne ((Φ i).tubeNormalDisc x φ) fun j hji _ hz ↦
    (hd hji.symm).ne_of_mem (mem_range_self _) hz rfl]
  ext z
  simp only [mem_preimage, ContinuousMap.tubeNormalDisc_apply, (hΦ i).mem_set_image,
    mem_gaugeDiscBundle, mem_ofPred_eq]

omit [∀ i, VectorBundle ℝ ℂ (N i)] [∀ i x, IsTopologicalAddGroup (N i x)]
  [∀ i x, ContinuousSMul ℝ (N i x)] [∀ i, PathConnectedSpace (S i)] [Fintype ι] in
/-- A normal disc of one of a family of tubes meets the union of the sets `Φ j {ρ j ≤ 1}` in a
compact set, provided the frame `φ` carries the points of the fibre where `ρ i ≤ 1` into the open
unit disc and the image of each tube misses those sets of the others. Compactness comes from the
continuity of `ρ i`, which makes those points of the fibre a closed set. -/
theorem isCompact_preimage_tubeNormalDisc_iUnion_image_gaugeDiscBundle (hΦ : ∀ i, Injective (Φ i))
    {ρ : ∀ i, TotalSpace ℂ (N i) → ℝ} (hρ : ∀ i, Continuous (ρ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (Φ j '' gaugeDiscBundle (ρ j))) (i : ι)
    (x : S i) (φ : ℂ ≃L[ℝ] N i x) (hφ : ∀ z, ρ i (TotalSpace.mk' ℂ x (φ z)) ≤ 1 → ‖z‖ < 1) :
    IsCompact ((Φ i).tubeNormalDisc x φ ⁻¹' ⋃ j, Φ j '' gaugeDiscBundle (ρ j)) := by
  rw [preimage_tubeNormalDisc_iUnion_image_gaugeDiscBundle hΦ hd,
    Complex.UnitDisc.isEmbedding_coe.isInducing.isCompact_preimage_iff
      fun z hz ↦ ⟨Complex.UnitDisc.mk z (hφ z hz), Complex.UnitDisc.coe_mk _ _⟩]
  exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_setOf_apply_mk'_le_one (hρ i) x φ) fun z hz ↦ mem_closedBall_zero_iff.2 (hφ z hz).le

/-- **The absolute class of a relative class on closed disc bundles about the cores of tubes.** Let
`Φ i` be finitely many tubes with path-connected cores `f i (S i)` on oriented plane bundles `N i`,
and `ρ i` fibre gauges on the `N i` whose closed disc bundles `Φ i (D_(ρ i)(N i))` are
closed, the image of each tube missing the closed disc bundles of the others. The image in
`H²(Y; ℤ)` of a class `c ∈ H²(Y, Y ∖ ⋃ i, Φ i (D_(ρ i)(N i)); ℤ)` is the sum over `i` of its charge
on a positively oriented normal disc of `Φ i`, in a frame carrying the disc bundle into the open
unit disc, times the tubular extension of the Thom class of `N i`. -/
theorem singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_gaugeDiscBundle
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    {ρ : ∀ i, TotalSpace ℂ (N i) → ℝ} (hρ : ∀ i, IsFiberGauge (ρ i))
    (hD : ∀ i, IsClosed (Φ i '' gaugeDiscBundle (ρ i)))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (Φ j '' gaugeDiscBundle (ρ j)))
    (c : (TopPair.ofSubset ((⋃ i, Φ i '' gaugeDiscBundle (ρ i))ᶜ :
      Set (TopCat.of Y))).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
    (hφρ : ∀ i z, ρ i (TotalSpace.mk' ℂ (x i) (φ i z)) ≤ 1 → ‖z‖ < 1) :
    (TopPair.ofSubset ((⋃ i, Φ i '' gaugeDiscBundle (ρ i))ᶜ :
        Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 c =
      ∑ i, relativeCharge c ((Φ i).tubeNormalDisc (x i) (φ i))
          (isCompact_preimage_tubeNormalDisc_iUnion_image_gaugeDiscBundle
            (fun i ↦ (hΦ i).injective) (fun i ↦ (hρ i).continuous) hd i (x i) (φ i) (hφρ i)) •
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i)
          (hΦ i) (hΦf i)
          (isClosed_range_of_isClosed_image_gaugeDiscBundle (hΦ i) (hΦf i) (hρ i) (hD i)) 2
          ((oN i).thomClass Complex.finrank_real_complex) := by
  have hf (i : ι) := isClosed_range_of_isClosed_image_gaugeDiscBundle (hΦ i) (hΦf i) (hρ i) (hD i)
  -- The closed disc bundles lie in the images of their tubes, and contain the cores.
  have hdD : Pairwise (Disjoint on fun i ↦ Φ i '' gaugeDiscBundle (ρ i)) := fun _ _ hij ↦
    (hd hij).mono_left (image_subset_range _ _)
  have hdf : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j)) := fun _ j hij ↦
    (hd hij).mono_right (range_subset_image_gaugeDiscBundle (hΦf j) (hρ j))
  -- The class `c` is the restriction of a class `a` supported on the cores, with the same charges.
  obtain ⟨a, rfl⟩ := exists_singularCohomologyComplRestrict_iUnion_image_gaugeDiscBundle_eq
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) hΦ hΦf hρ hD hdD c
  rw [TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply,
    singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul oN hΦ hΦf hf hdf a x φ hφ]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • _)
    (relativeCharge_singularCohomologyMap_ofSubsetMap a
      (iUnion_mono fun i ↦ range_subset_image_gaugeDiscBundle (hΦf i) (hρ i))
      (isCompact_preimage_tubeNormalDisc_iUnion_range (fun i ↦ (hΦ i).injective) hΦf hdf i (x i)
        (φ i)) _).symm

end Family

end TauCeti

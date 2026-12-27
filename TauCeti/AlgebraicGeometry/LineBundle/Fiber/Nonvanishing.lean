/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, Kim Morrison
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Nonzero sections on residue fibres

On a reduced residue fibre, the pullback of a line bundle section is nonzero exactly when
the fibre meets its nonvanishing locus. For an open morphism, this is an open condition
on the base point. A section whose zero scheme is a relative effective Cartier divisor is nonzero
on every nonempty residue fibre. The adjoint of a twisted section cutting out such
a divisor is nonzero at each base point with nonempty residue fibre.

Over an affine base, a section nonzero on every residue fibre has the same zero ideal as any
section of which it is a base-ring multiple.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)

private theorem nonvanishingLocus_pullbackSections_fiberι_ne_bot_iff
    (s : Γ(L.obj, ⊤)) (y : S) :
    ((Scheme.Modules.pullback (f.fiberι y)).obj L.obj).nonvanishingLocus
        ((f.fiberι y).pullbackSections L.obj ⊤ s) ≠ ⊥ ↔
      y ∈ f '' (L.obj.nonvanishingLocus s : Set X) := by
  rw [Opens.ne_bot_iff_nonempty, (f.fiberι y).nonvanishingLocus_pullbackSections,
    Scheme.Hom.coe_preimage, Set.nonempty_preimage_iff, f.range_fiberι,
    ← Set.image_inter_nonempty_iff, Set.inter_singleton_nonempty]

/-- A residue fibre meets the nonvanishing locus of a section exactly when its pullback
is nonzero, provided the fibre is reduced. -/
theorem pullbackSections_fiberι_ne_zero_iff (s : Γ(L.obj, ⊤)) (y : S)
    [IsReduced (f.fiber y)] :
    (f.fiberι y).pullbackSections L.obj ⊤ s ≠ 0 ↔
      y ∈ f '' (L.obj.nonvanishingLocus s : Set X) := by
  exact (nonvanishingLocus_eq_bot_iff ((f.fiberι y).pullbackSections L.obj ⊤ s)).not.symm.trans
    (L.nonvanishingLocus_pullbackSections_fiberι_ne_bot_iff f s y)

/-- For an open map with reduced fibres, a line bundle section is nonzero on an open
set of residue fibres. -/
theorem isOpen_setOf_pullbackSections_fiberι_ne_zero (hf : IsOpenMap f)
    [∀ y, IsReduced (f.fiber y)] (s : Γ(L.obj, ⊤)) :
    IsOpen {y | (f.fiberι y).pullbackSections L.obj ⊤ s ≠ 0} := by
  -- Identify the fibre condition with the image of the section's nonvanishing locus.
  convert hf _ (L.obj.nonvanishingLocus s).isOpen using 1
  ext y
  exact L.pullbackSections_fiberι_ne_zero_iff f s y

/-- A section nonzero on a residue fibre remains nonzero on every residue fibre over some
affine neighborhood of that point. The neighborhood is a base open, so its pullback is a
neighborhood of the entire original fibre. -/
theorem exists_isAffineOpen_forall_pullbackSections_fiberι_ne_zero (hf : IsOpenMap f)
    {s : Γ(L.obj, ⊤)} {y : S} [IsReduced (f.fiber y)]
    (hy : (f.fiberι y).pullbackSections L.obj ⊤ s ≠ 0) :
    ∃ U : S.Opens, IsAffineOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, (f.fiberι z).pullbackSections L.obj ⊤ s ≠ 0 := by
  let V : S.Opens := ⟨_, hf _ (L.obj.nonvanishingLocus s).isOpen⟩
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ V from (L.pullbackSections_fiberι_ne_zero_iff f s y).mp hy)
  refine ⟨U, hU, hyU, fun z hz h₀ ↦ ?_⟩
  have hne := (L.nonvanishingLocus_pullbackSections_fiberι_ne_bot_iff f s z).mpr (hUV hz)
  exact hne (by rw [h₀, nonvanishingLocus_zero])

/-- Pulling back a section along a Cartesian square pulls back its locus of nonzero residue
fibres, since the comparison of fibres is faithfully flat. -/
theorem pullbackSections_fiberι_ne_zero_iff_of_isPullback {X' S' : Scheme.{u}}
    {i : X' ⟶ X} {f' : X' ⟶ S'} {j : S' ⟶ S} (H : IsPullback i f' f j)
    (s : Γ(L.obj, ⊤)) (y : S') :
    (f'.fiberι y).pullbackSections ((pullback i).obj L).obj ⊤
      (i.pullbackSections L.obj ⊤ s) ≠ 0 ↔ (f.fiberι (j y)).pullbackSections L.obj ⊤ s ≠ 0 := by
  let g := H.toCommSq.fiberBaseChangeMap y
  let φ := Spec.map (j.residueFieldMap y)
  have : QuasiCompact φ := inferInstanceAs (QuasiCompact (Spec.map (j.residueFieldMap y)))
  have : IsSchemeTheoreticallyDominant φ :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (RingHom.injective _)
  have : IsSchemeTheoreticallyDominant g :=
    IsSchemeTheoreticallyDominant.of_isPullback (H.isPullback_fiberBaseChangeMap y).flip
  let L' := (pullback i).obj L
  let t' : Γ(L'.obj, ⊤) := i.pullbackSections L.obj ⊤ s
  let M := (pullback (f.fiberι (j y))).obj L
  let M' := (pullback (f'.fiberι y)).obj L'
  -- Name the intermediate section on `⊤` so the zero-ideal rewrites see its type.
  change (f'.fiberι y).pullbackSections L'.obj ⊤ t' ≠ 0 ↔ _
  refine (M'.zeroIdealSheaf_eq_bot_iff _).not.symm.trans
    ((not_congr ?_).trans (M.zeroIdealSheaf_eq_bot_iff _).not)
  rw [L'.zeroIdealSheaf_pullbackSections (f'.fiberι y) t',
    L.zeroIdealSheaf_pullbackSections (f.fiberι (j y)) s]
  have ht : L'.zeroIdealSheaf t' = (L.zeroIdealSheaf s).comap i :=
    L.zeroIdealSheaf_pullbackSections i s
  rw [ht, ← Scheme.IdealSheafData.comap_comp, ← H.toCommSq.fiberBaseChangeMap_comp_fiberι y,
    Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.comap_eq_bot_iff_of_isSchemeTheoreticallyDominant g

omit f in
/-- A section of a line bundle whose zero scheme is a relative effective Cartier divisor is nonzero
on every nonempty residue fibre. -/
theorem pullbackSections_fiberι_ne_zero_of_isRelativeEffectiveCartier {f : X ⟶ S}
    (s : Γ(L.obj, ⊤)) (hs : (L.zeroIdealSheaf s).IsRelativeEffectiveCartier f) (y : S)
    [Nonempty (f.fiber y)] :
    (f.fiberι y).pullbackSections L.obj ⊤ s ≠ 0 := by
  intro h
  have hc : ((L.zeroIdealSheaf s).comap (f.fiberι y)).IsEffectiveCartier :=
    (hs.comap_of_isPullback
      (IsPullback.of_hasPullback f (S.fromSpecResidueField y))).isEffectiveCartier
  have h0 : (L.zeroIdealSheaf s).comap (f.fiberι y) = ⊥ := by
    rw [← L.zeroIdealSheaf_pullbackSections]
    exact (congrArg _ h).trans (zeroIdealSheaf_zero _)
  obtain ⟨x⟩ := (inferInstance : Nonempty (f.fiber y))
  rw [h0] at hc
  exact hc.stalkIdeal_ne_bot x (Scheme.IdealSheafData.stalkIdeal_bot x)

section

variable {T Y : Scheme.{u}}
variable (N : InvertibleSheaf T) (q : Y ⟶ T) (B : InvertibleSheaf Y)
variable (a : (Scheme.Modules.pullback q).obj N.obj ⟶ B.obj)

local notation "pulledLine" => Functor.obj (InvertibleSheaf.pullback q) N
local notation "φ" => InvertibleSheaf.twistedToUnit pulledLine B a

/-- The adjunct of a twisted section cutting out a relative effective Cartier divisor is
nonzero at every point with nonempty fibre. -/
theorem pullback_map_homEquiv_ne_zero_of_isRelativeEffectiveCartier
    (hI : (φ).imageIdealSheaf.IsRelativeEffectiveCartier q)
    (t : T) [Nonempty (q.fiber t)] :
    (Scheme.Modules.pullback (T.fromSpecResidueField t)).map
      ((pullbackPushforwardAdjunction q).homEquiv _ _ a) ≠ 0 := by
  let w := CommSq.mk (q.fiber_fac t)
  intro hz
  have h₁ := w.flip.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map a
  rw [hz, zero_comp, ← (pullbackPushforwardAdjunction (q.fiberToSpecResidueField t)).homAddEquiv
    _ _ |>.map_zero] at h₁
  have h₂ := (pullbackPushforwardAdjunction (q.fiberToSpecResidueField t)).homEquiv _ _
    |>.injective h₁
  have hzero : (Scheme.Modules.pullback (q.fiberι t)).map a = 0 :=
    (comp_eq_zero_iff_of_epi _).mp h₂
  let a' : pulledLine ⟶ B := ObjectProperty.homMk a
  have hm : ((InvertibleSheaf.pullback (q.fiberι t)).map a').hom = 0 := by
    rw [InvertibleSheaf.pullback_map]
    -- The full-subcategory morphism `homMk a` has underlying map `a`.
    have hzero' : (Scheme.Modules.pullback (q.fiberι t)).map a'.hom = 0 := hzero
    simp only [hzero', zero_comp, comp_zero]
  have hcartier : ((φ).imageIdealSheaf.comap (q.fiberι t)).IsEffectiveCartier :=
    hI.isEffectiveCartier_comap_of_field (T.fromSpecResidueField t)
  have hbot : ((φ).imageIdealSheaf.comap (q.fiberι t)) = ⊥ := by
    -- Use the underlying hom of `a'` to make the line-bundle pullback type explicit.
    change (InvertibleSheaf.twistedToUnit pulledLine B a'.hom).imageIdealSheaf.comap
      (q.fiberι t) = ⊥
    rw [InvertibleSheaf.comap_imageIdealSheaf_twistedToUnit pulledLine (q.fiberι t) B a'.hom]
    exact (Scheme.Modules.Hom.imageIdealSheaf_eq_bot_iff _).mpr
      ((InvertibleSheaf.twistedToUnit_eq_zero_iff _ _ _).mpr hm)
  rw [hbot] at hcartier
  exact hcartier.stalkIdeal_ne_bot (Classical.choice ‹Nonempty (q.fiber t)›)
    (Scheme.IdealSheafData.stalkIdeal_bot _)

end

omit L f in
/-- A section which is nonzero on every residue fibre and is a scalar multiple of another
section has the same zero ideal as that section: its scalar must be a unit. -/
theorem zeroIdealSheaf_eq_of_base_smul {A : Type u} [CommRing A] {Y : Scheme.{u}}
    [Y.Over (Spec (.of A))] (L : InvertibleSheaf Y) {s t : Γ(L.obj, ⊤)} {a : A}
    (ha : t = a • s)
    (ht : ∀ q : Spec (.of A), ((Y ↘ Spec (.of A)).fiberι q).pullbackSections L.obj ⊤ t ≠ 0) :
    L.zeroIdealSheaf t = L.zeroIdealSheaf s := by
  have hu : IsUnit a := by
    by_contra hu
    obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits hu
    let q : PrimeSpectrum A := ⟨m, hm.isPrime⟩
    let K := q.asIdeal.ResidueField
    let f := Y ↘ Spec (.of A)
    have Hq : IsPullback (pullback.fst f (Spec.algebraMap A K))
        (Limits.pullback f (Spec.algebraMap A K) ↘ Spec (.of K)) f (Spec.algebraMap A K) :=
      IsPullback.of_hasPullback _ _
    have h0 : (pullback.fst f (Spec.algebraMap A K)).pullbackSections L.obj ⊤ t = 0 := by
      have h1 : algebraMap A K a = 0 := (Ideal.algebraMap_residueField_eq_zero).mpr ham
      rw [ha, pullbackSections_base_smul_of_commSq Hq.toCommSq, h1]
      -- Pullback lands over the inverse image of the top open, which is definitionally top.
      exact zero_smul K (show Γ((Scheme.Modules.pullback _).obj L.obj, ⊤) from _)
    refine (L.pullbackSections_fiberι_ne_zero_iff_of_isPullback f Hq t
      (IsLocalRing.closedPoint K)).mpr (ht _) ?_
    exact (congrArg _ h0).trans (map_zero _)
  exact (congrArg L.zeroIdealSheaf ha).trans (L.zeroIdealSheaf_base_smul hu s)

end TauCeti.AlgebraicGeometry.InvertibleSheaf

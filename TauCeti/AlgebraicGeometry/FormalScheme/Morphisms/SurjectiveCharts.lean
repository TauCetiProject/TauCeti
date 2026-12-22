/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Codimension
public import TauCeti.AlgebraicGeometry.FormalScheme.Dimension
import TauCeti.RingTheory.CohenMacaulay.Codimension

/-!
# Codimension at closed points of formal schemes

For a closed formal subscheme, the inclusion is locally given by a quotient of adic rings.
Only charts around points of the source are needed to compare local codimensions.
`TauCeti.FormalScheme.HasSurjectiveCharts` records this hypothesis separately from closedness
of the image. In particular it allows restricting a closed formal subscheme to an open subset.

In a locally noetherian Cohen–Macaulay ambient formal scheme, local codimension cannot increase
under specialization. The relevant prime intervals are in the ordinary spectra of the chart
rings, even when the formal spectra have very few points. Thus for a nonempty quasi-compact
source the minimum occurs at a closed point
(`HasSurjectiveCharts.exists_isClosed_localCodim_eq_codim`). If closed points map to closed
points and the ambient scheme has pure dimension `d`, this gives
`HasSurjectiveCharts.codim_add_dim`, the dimension formula needed to exchange bounds on
codimension of support for bounds on dimension.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  Appendix B.1.
* H. Matsumura, *Commutative Ring Theory*, Theorem 17.4.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {Z X : FormalScheme.{u}} {f : Z ⟶ X}

/-- A morphism admits **surjective charts** if around each source point it is induced by a
continuous surjection of adic rings in affine formal open charts. The charts need not cover
the target, and no quotient topology condition is imposed. -/
structure HasSurjectiveCharts (f : Z ⟶ X) : Prop where
  /-- A commuting square with open immersions on the sides and a surjection of coordinate
  rings inducing the top arrow. -/
  exists_chart (z : Z) :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : IsAdicRing A) (B : Type u) (_ : CommRing B) (_ : TopologicalSpace B)
      (_ : IsTopologicalRing B) (_ : IsAdicRing B) (φ : A →+* B) (hφ : Continuous φ)
      (j : ofSpf B ⟶ Z) (i : ofSpf A ⟶ X),
      Function.Surjective φ ∧
      LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j) ∧
      LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map i) ∧
      ofSpfMap φ hφ ≫ i = j ≫ f ∧ z ∈ Set.range j.hom.base

namespace HasSurjectiveCharts

/-- A continuous surjection of adic rings gives such charts on the whole formal spectrum,
in particular for the projection onto any quotient of a noetherian adic ring. -/
theorem ofSpfMap_of_surjective {A B : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsAdicRing B] {φ : A →+* B} (hφ : Continuous φ)
    (hs : Function.Surjective φ) : HasSurjectiveCharts (ofSpfMap φ hφ) := by
  refine ⟨fun z ↦ ⟨A, _, _, _, _, B, _, _, _, _, φ, hφ, 𝟙 _, 𝟙 _, hs, ?_, ?_, by simp,
    z, rfl⟩⟩ <;> rw [forgetToLocallyRingedSpace.map_id] <;> infer_instance

variable [X.IsLocallyNoetherian]

/-- Local noetherianity passes to the source of a morphism with surjective charts. -/
theorem isLocallyNoetherian (hf : HasSurjectiveCharts f) : Z.IsLocallyNoetherian := by
  constructor
  intro z
  obtain ⟨A, _, _, _, _, B, _, _, _, _, φ, _, j, i, hs, hj, hi, -, hz⟩ := hf.exists_chart z
  have := isNoetherianRing_of_isOpenImmersion (X := X) (B := A)
    (forgetToLocallyRingedSpace.map i) (hf := hi)
  exact ⟨B, _, _, _, _, isNoetherianRing_of_surjective A B φ hs,
    forgetToLocallyRingedSpace.map j, hj, hz⟩

/-- The dimension of a source stalk is bounded by the dimension of the ambient stalk. -/
theorem ringKrullDim_stalk_le (hf : HasSurjectiveCharts f) (z : Z) :
    ringKrullDim (Z.presheaf.stalk z) ≤ ringKrullDim (X.presheaf.stalk (f.hom.base z)) := by
  obtain ⟨A, _, _, _, _, B, _, _, _, _, φ, hφ, j, i, hs, hj, hi, he,
    (q : Spf.carrier B), rfl⟩ := hf.exists_chart z
  have := isNoetherianRing_of_isOpenImmersion (X := X) (B := A)
    (forgetToLocallyRingedSpace.map i) (hf := hi)
  have := isNoetherianRing_of_surjective A B φ hs
  have hb : i.hom.base ((ofSpfMap φ hφ).hom.base q) = f.hom.base (j.hom.base q) := by
    -- Composition of formal morphisms projects to composition of the underlying maps.
    exact congrArg (fun g : ofSpf B ⟶ X ↦ g.hom.base q) he
  rw [← hb, ofSpfMap_base_apply]
  -- The forgetful functor projects to the underlying locally ringed space and its stalks.
  refine (ringKrullDim_eq_of_ringEquiv (LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv
        (forgetToLocallyRingedSpace.map j) q)).trans_le (le_trans ?_
    (ringKrullDim_eq_of_ringEquiv (LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv
        (forgetToLocallyRingedSpace.map i) (Spf.comap φ hφ q))).ge)
  refine (Spf.ringKrullDim_stalk_eq_height q).trans_le
    (le_trans ?_ (Spf.ringKrullDim_stalk_eq_height (Spf.comap φ hφ q)).ge)
  rw [Spf.coe_comap_apply, WithBot.coe_le_coe, PrimeSpectrum.height_eq_orderHeight,
    PrimeSpectrum.height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono _ (RingHom.strictMono_comap_of_surjective hs) _

variable [X.IsCohenMacaulay]

/-- In a Cohen–Macaulay ambient formal scheme, local codimension decreases weakly under
specialization on the source. -/
theorem localCodim_le_of_specializes (hf : HasSurjectiveCharts f) {z w : Z} (h : z ⤳ w) :
    localCodim f w ≤ localCodim f z := by
  obtain ⟨A, _, _, _, _, B, _, _, _, _, φ, hφ, j, i, hs, hj, hi, he,
    (q : Spf.carrier B), rfl⟩ := hf.exists_chart w
  have := isNoetherianRing_of_isOpenImmersion (X := X) (B := A)
    (forgetToLocallyRingedSpace.map i) (hf := hi)
  have := (isCohenMacaulay_ofSpf_iff A).mp (IsCohenMacaulay.of_isOpenImmersion i)
  have := isNoetherianRing_of_surjective A B φ hs
  -- The chart around the specialization also contains the original point.
  obtain ⟨(p : Spf.carrier B), rfl⟩ : z ∈ Set.range j.hom.base :=
    h.mem_open hj.base_open.isOpen_range ⟨q, rfl⟩
  have hpq : (p : PrimeSpectrum B) ≤ (q : PrimeSpectrum B) :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr <| (subtype_specializes_iff _ _).mp
      (hj.base_open.isInducing.specializes_iff.mp h)
  rw [← localCodim_eq_of_isOpenImmersion _ _ _ _ he q,
    ← localCodim_eq_of_isOpenImmersion _ _ _ _ he p,
    localCodim_ofSpfMap, localCodim_ofSpfMap]
  exact Ideal.height_comap_sub_height_le_of_surjective hs hpq

variable [CompactSpace Z] [Nonempty Z]

/-- A nonempty quasi-compact source has a closed point realizing the global codimension. -/
theorem exists_isClosed_localCodim_eq_codim (hf : HasSurjectiveCharts f) :
    ∃ z : Z, IsClosed ({z} : Set Z) ∧ localCodim f z = codim f := by
  obtain ⟨z, hz⟩ := ciInf_mem (localCodim f)
  obtain ⟨w, hw, hc⟩ := isClosed_closure.exists_closed_singleton
    ⟨z, subset_closure (Set.mem_singleton z)⟩
  have hle := hf.localCodim_le_of_specializes (specializes_iff_mem_closure.mpr hw)
  exact ⟨w, hc, le_antisymm (hle.trans_eq (hz.trans (codim_def f).symm))
    (codim_le_localCodim f w)⟩

/-- **Codimension formula.** For a nonempty quasi-compact source with surjective charts
mapping closed points to closed points in a Cohen–Macaulay formal scheme of pure dimension
`d`, the codimension plus the dimension of the source is `d`. -/
theorem codim_add_dim (hf : HasSurjectiveCharts f)
    (hcl : ∀ z : Z, IsClosed ({z} : Set Z) → IsClosed ({f.hom.base z} : Set X))
    {d : ℕ} (hd : X.HasPureDim d) : (codim f : WithBot ℕ∞) + Z.dim = d := by
  have := hf.isLocallyNoetherian
  have : Z.IsNoetherian := {}
  have key (z : Z) (hz : IsClosed ({z} : Set Z)) :
      (localCodim f z : WithBot ℕ∞) + ringKrullDim (Z.presheaf.stalk z) = d :=
    (coe_localCodim_add_ringKrullDim_stalk f z (hf.ringKrullDim_stalk_le z)).trans
      (hd.ringKrullDim_stalk_eq _ (hcl z hz))
  obtain ⟨w, hw, he⟩ := hf.exists_isClosed_localCodim_eq_codim
  have hw' := key w hw
  rw [he] at hw'
  -- At closed points the sum is fixed, so the minimum of codimension maximizes dimension.
  suffices Z.dim = ringKrullDim (Z.presheaf.stalk w) by rw [this, hw']
  refine le_antisymm ?_ (ringKrullDim_stalk_le_dim w)
  rw [dim_eq_iSup_isClosed]
  refine iSup₂_le fun z hz ↦ ?_
  have h : (codim f : WithBot ℕ∞) + ringKrullDim (Z.presheaf.stalk z) ≤
      (codim f : WithBot ℕ∞) + ringKrullDim (Z.presheaf.stalk w) := by
    rw [hw', ← key z hz]
    exact add_le_add_left (WithBot.coe_le_coe.mpr (codim_le_localCodim f z)) _
  have hfin := (codim_le_localCodim f w).trans_lt (localCodim_lt_top f w)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h ⊢
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  exact WithBot.coe_le_coe.mpr (ENat.addLECancellable_of_ne_top hfin.ne h)

end HasSurjectiveCharts

end TauCeti.FormalScheme

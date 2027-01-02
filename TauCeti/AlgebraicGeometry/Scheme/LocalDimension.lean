/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import TauCeti.Topology.Maps.IsInducing
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Point closures and local dimension of schemes over a field

For any scheme over a field `k`, the dimension of a point closure is at most the transcendence
degree of its residue field. A morphism over `k` cannot increase point heights when its source is
locally of finite type, even if its target is arbitrary.

Let `X` be a scheme locally of finite type over a field `k`, and let `x ∈ X`. The residue field
`κ(x)` is a `k`-algebra through the structure morphism (`Scheme.residueFieldBaseAlgebra`). This
file computes the dimension of the closure of `x` and the local Krull dimension `dim_x X` of `X`
at `x` (`TauCeti.topologicalKrullDimAt`):

* `dim {x}⁻ = trdeg_k κ(x)`;
* `dim_x X = dim O_{X,x} + trdeg_k κ(x) = dim O_{X,x} + dim {x}⁻`;
* `dim_x X` is the supremum of `dim Z` over the irreducible components `Z` of `X` through `x`,
  that is, of `trdeg_k κ(ξ)` over their generic points `ξ`;
* for `X` irreducible, `dim O_{X,x} + dim {x}⁻ = dim X`: the codimension of `x` and the dimension
  of its closure add up to the dimension of `X`.

The first two statements are local on `X`. On an affine chart `Spec A ⟶ X` through `x`, with `A` a
finitely generated `k`-algebra and `x` corresponding to a prime `p`, they are the affine statements
`dim (A ⧸ p) = trdeg_k κ(p)` (`Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField`) and
`dim_p Spec A = ht p + dim (A ⧸ p)`
(`PrimeSpectrum.topologicalKrullDimAt_eq_height_add_ringKrullDim_quotient`). The chart is an open
embedding, so it preserves local dimension; it identifies the stalk `O_{X,x}` with `A_p`, whose
dimension is `ht p`; and it identifies `κ(x)` with `κ(p)` as `k`-algebras. The closure of `x`
meets the chart in a nonempty open part of an irreducible closed set, which has the dimension of
the whole closure (`TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType`).
For the same reason every open neighbourhood of `x` has dimension at least that of each
component through `x`; conversely, in an affine chart a small neighbourhood of `x` is covered by
the components through `x` (`PrimeSpectrum.topologicalKrullDimAt_le_iSup_ringKrullDim_quotient`).

## Main results

The pointwise dimension formulas and fibre results are in `TauCeti.AlgebraicGeometry`.
The morphism lemmas in `AlgebraicGeometry.Scheme.Hom` are listed by their full names.

* `topologicalKrullDim_closure_singleton_le_toENat_trdeg_residueField`: the point-closure bound
  for arbitrary schemes over a field.
* `height_apply_le_of_locallyOfFiniteType_source`: the height of the image point is at most that
  of the source point when the source is locally of finite type.
* `topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField`: `dim {x}⁻ = trdeg_k κ(x)`.
* `topologicalKrullDimAt_eq_ringKrullDim_stalk_add_toNat_trdeg_residueField`:
  `dim_x X = dim O_{X,x} + trdeg_k κ(x)`.
* `topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure`:
  `dim_x X = dim O_{X,x} + dim {x}⁻`.
* `topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents`: `dim_x X` is the
  supremum of the dimensions of the irreducible components through `x`.
* `topologicalKrullDimAt_eq_of_isPureDimensional`: if `X` is pure of dimension `d`, then
  `dim_x X = d` at every point.
* `topologicalKrullDimAt_eq_iSup_toNat_trdeg_residueField`: `dim_x X` is the supremum of
  `trdeg_k κ(ξ)` over the generic points `ξ` of the irreducible components through `x`.
* `coheight_add_height_eq_topologicalKrullDim`: for `X` irreducible, `codim x + dim {x}⁻ = dim X`.
* `exists_coheight_height`: on an irreducible scheme of finite dimension `n`, every point has
  finite codimension `c` and finite height `d` with `c + d = n`.
* `coheight_add_height_subschemeι_vanishingIdeal_closure_singleton`: on the reduced closure `V`
  of a point `ξ`, `codim_V x' + dim {x'}⁻ = dim {ξ}⁻`.
* `coheight_add_coheight_eq_coheight_subschemeι_vanishingIdeal_closure_singleton`: for `X`
  irreducible, codimensions add up, `codim_V x' + codim ξ = codim x'`; in particular
  `coheight_eq_of_coheight_subschemeι_vanishingIdeal_closure_singleton_eq_add_one`: if `ξ` has
  codimension one and `x'` has codimension `n + 1` in `X`, it has codimension `n` in `V`.
* `AlgebraicGeometry.Scheme.Hom.height_apply_eq_of_isClosedMap_of_generalizingMap`:
  a closed generalizing morphism to an irreducible target preserves heights if the source has
  dimension at most that of the target.
* `height_eq_toNat_trdeg_residueField`: the height of `x` is `trdeg_k κ(x)`, and
  `height_ne_top`: it is finite.
* `height_add_one_eq_of_covBy` and `toNat_trdeg_residueField_add_one_eq_of_covBy`: along an
  immediate specialization, both the dimension of the point closure and the residue
  transcendence degree drop by one.
* `height_apply_eq_height_of_residueDegree_ne_zero`: a morphism over `k` preserves the height of
  a point with finite residue field extension.
* `coheight_apply_eq_coheight_of_residueDegree_ne_zero`: between irreducible schemes of the same
  dimension, it also preserves the codimension of such a point.
* `height_apply_of_surjectiveOnStalks`: a morphism to `X` that is locally of finite type and
  surjective on stalks, such as an immersion, preserves the height of points.
* `trdeg_residueField_lt_aleph0`: every residue field `κ(x)` has finite transcendence degree
  over `k`.
* `isAlgebraic_residueField_of_isClosed`: the residue field at a closed point is algebraic over
  `k`.
* `trdeg_residueField_eq_add_of_over`: for a scheme `F` over a field `K` whose structure
  morphism to `Spec k` factors through `Spec K ⟶ Spec k`,
  `trdeg_k κ(z) = trdeg_k K + trdeg_K κ(z)`.
* `AlgebraicGeometry.Scheme.Hom.trdeg_residueField_eq_of_isIso_residueFieldMap`: over any
  commutative ring `k`, a morphism over `Spec k` inducing an isomorphism `κ(f x) ≅ κ(x)` preserves
  the transcendence degree over `k` of the residue field.
* `finite_preimage_singleton_of_height_eq`: a fibre whose points all have the height of their
  image is finite.
* `exists_isFinite_morphismRestrict_of_height_add_one`: a proper dominant morphism from an
  irreducible scheme to a scheme of the same finite dimension is finite over a neighbourhood of
  every point of codimension one.

## References

* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0),
  [Tag 06RP](https://stacks.math.columbia.edu/tag/06RP) and
  [Tag 00P1](https://stacks.math.columbia.edu/tag/00P1) (dimension of finite type algebras over a
  field)
* [Stacks Project, Tag 02UP](https://stacks.math.columbia.edu/tag/02UP) (a proper morphism with
  a finite fibre is finite over a neighbourhood of its image)
* W. Fulton, *Intersection Theory*, 2nd ed., Section 1.4 (the pushforward of a principal divisor
  along a proper generically finite morphism is computed near points of codimension one)
-/
public section

open CategoryTheory AlgebraicGeometry Topology

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- **Dimension of a point closure.** On a scheme `X` locally of finite type over a field `k`, the
closure of a point `x` has dimension the transcendence degree of the residue field `κ(x)`
over `k`. -/
theorem topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField (x : X) :
    topologicalKrullDim (closure ({x} : Set X)) = (Algebra.trdeg k (X.residueField x)).toNat := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hR
  have := y.isPrime
  -- The closure of `g y` meets the chart in the closure `V(y)` of `y`, a nonempty open part of an
  -- irreducible closed set; so it has the dimension `dim (R ⧸ y) = trdeg_k κ(y)` of `V(y)`.
  calc topologicalKrullDim (closure ({g y} : Set X))
      = topologicalKrullDim ↥(closure {g y} ∩ Set.range g) :=
        (topologicalKrullDim_inter_eq_of_locallyOfFiniteType (X ↘ Spec (.of k))
          isIrreducible_singleton.closure isClosed_closure g.isOpenEmbedding.isOpen_range
          ⟨g y, subset_closure rfl, y, rfl⟩).symm
    _ = topologicalKrullDim (closure ({y} : Set (Spec R))) := by
        rw [← g.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage,
          g.isOpenEmbedding.isInducing.preimage_closure_singleton]
    _ = ringKrullDim (R ⧸ y.asIdeal) :=
      -- The underlying space of the affine scheme `Spec R` is the prime spectrum of `R`.
      PrimeSpectrum.topologicalKrullDim_closure_singleton y
    _ = _ := by
        rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k,
          (g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).trdeg_eq]

/-- **Local dimension via the stalk.** On a scheme `X` locally of finite type over a field `k`, the
local Krull dimension at a point `x` is the dimension of the local ring `O_{X,x}` plus the
transcendence degree of the residue field `κ(x)` over `k`. -/
theorem topologicalKrullDimAt_eq_ringKrullDim_stalk_add_toNat_trdeg_residueField (x : X) :
    topologicalKrullDimAt X x =
      ringKrullDim (X.presheaf.stalk x) + (Algebra.trdeg k (X.residueField x)).toNat := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hR
  -- The chart preserves local dimension, identifies `O_{X,g y}` with `R_y` (of dimension
  -- `ht y`) and `κ(g y)` with `κ(y)`; then apply the affine formula `ht y + dim (R ⧸ y)`.
  rw [← g.isOpenEmbedding.topologicalKrullDimAt_eq, ringKrullDim_stalk_eq_coheight,
    coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight,
    (g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).trdeg_eq]
  rw [← Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k]
  exact y.topologicalKrullDimAt_eq_height_add_ringKrullDim_quotient k

include k in
/-- **Local dimension via the stalk and the point closure.** On a scheme `X` locally of finite
type over a field, the local Krull dimension at a point `x` is the dimension of the local ring
`O_{X,x}` plus the dimension of the closure of `x`. -/
theorem topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure (x : X) :
    topologicalKrullDimAt X x =
      ringKrullDim (X.presheaf.stalk x) + topologicalKrullDim (closure ({x} : Set X)) := by
  rw [topologicalKrullDimAt_eq_ringKrullDim_stalk_add_toNat_trdeg_residueField k,
    topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField k]

include k in
/-- **Local dimension via irreducible components.** On a scheme `X` locally of finite type over a
field, the local Krull dimension at a point `x` is the supremum of the dimensions of the
irreducible components of `X` through `x`. -/
theorem topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents (x : X) :
    topologicalKrullDimAt X x =
      ⨆ (Z ∈ irreducibleComponents X) (_ : x ∈ Z), topologicalKrullDim Z := by
  refine le_antisymm ?_ (iSup₂_le fun Z hZ ↦ iSup_le fun hxZ ↦
    (topologicalKrullDimAt_eq_iInf x).ge.trans' (le_iInf fun U ↦ ?_))
  · -- In an affine chart `Spec R` through `x`, the local dimension is bounded by the dimensions
    -- of the components `V(q)` of `Spec R` through `x`, and each lies in a component of `X`.
    obtain ⟨R, g, _, y, φ, _, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
    let := φ.hom.toAlgebra
    have : Algebra.FiniteType k R := hR
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
    rw [← g.isOpenEmbedding.topologicalKrullDimAt_eq]
    refine (PrimeSpectrum.topologicalKrullDimAt_le_iSup_ringKrullDim_quotient y).trans
      (iSup₂_le fun q hq ↦ iSup_le fun hqy ↦ ?_)
    have := hq.1.1
    let V : Set (Spec R) := PrimeSpectrum.zeroLocus (q : Set R)
    have hV : IsIrreducible V := (PrimeSpectrum.isIrreducible_zeroLocus_iff q).2 (by
      rwa [this.radical])
    obtain ⟨Z, hZ, hVZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (hV.image g g.continuous.continuousOn)
    refine le_iSup₂_of_le Z hZ (le_iSup_of_le (hVZ ⟨y, (PrimeSpectrum.mem_zeroLocus _ _).2 hqy,
      rfl⟩) ?_)
    rw [← Ideal.topologicalKrullDim_zeroLocus]
    exact ((g.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict Z
      fun v ↦ hVZ ⟨v.val, v.property, rfl⟩).isInducing.topologicalKrullDim_le
  · -- A component `Z` through `x` meets every open neighbourhood `U` of `x` in a nonempty open
    -- part of `Z`, which has the dimension of `Z`.
    rw [← topologicalKrullDim_inter_eq_of_locallyOfFiniteType (X ↘ Spec (.of k)) hZ.1
      (isClosed_of_mem_irreducibleComponents Z hZ) U.property.1 ⟨x, hxZ, U.property.2⟩]
    exact (IsEmbedding.inclusion Set.inter_subset_right).isInducing.topologicalKrullDim_le

include k in
/-- **Dimension formula.** On an irreducible scheme `X` locally of finite type over a field, the
codimension and the dimension of the closure of any point add up to the dimension of `X`:
`coheight x + height x = dim X`, where `height x = dim {x}⁻` for the specialization order. -/
theorem coheight_add_height_eq_topologicalKrullDim [IrreducibleSpace X] (x : X) :
    (Order.coheight x : WithBot ℕ∞) + Order.height x = topologicalKrullDim X := by
  -- `X` is its only irreducible component, so the local dimension at `x` is the dimension of `X`.
  have hx := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure k x
  rw [topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents k,
    irreducibleComponents_eq_singleton, iSup_singleton, iSup_pos (Set.mem_univ x),
    (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, ringKrullDim_stalk_eq_coheight,
    ← height_eq_topologicalKrullDim_closure_singleton] at hx
  exact hx.symm

include k in
/-- On an irreducible scheme of dimension `n` locally of finite type over a field, every point
has finite codimension `c` and finite closure dimension `d` with `c + d = n`. -/
theorem exists_coheight_height [IrreducibleSpace X] {n : ℕ}
    (hn : topologicalKrullDim X = n) (x : X) :
    ∃ c d : ℕ, Order.coheight x = c ∧ Order.height x = d ∧ c + d = n := by
  have h' := coheight_add_height_eq_topologicalKrullDim k x
  rw [hn] at h'
  have h : Order.coheight x + Order.height x = n := by exact_mod_cast h'
  have hc : Order.coheight x ≠ ⊤ := fun hc ↦ by simp [hc] at h
  have hd : Order.height x ≠ ⊤ := fun hd ↦ by simp [hd] at h
  lift Order.coheight x to ℕ using hc with c hc
  lift Order.height x to ℕ using hd with d hd
  exact ⟨c, d, rfl, rfl, by exact_mod_cast h⟩

open Scheme.IdealSheafData in
include k in
/-- **Dimension formula on a point closure.** On the reduced closure `V` of a point `ξ` of a scheme
locally of finite type over a field, the codimension in `V` of a point `x'` and the dimension of
the closure of its image in `X` add up to the dimension of the closure of `ξ`. -/
theorem coheight_add_height_subschemeι_vanishingIdeal_closure_singleton (ξ : X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme) :
    (Order.coheight x' : WithBot ℕ∞) +
      Order.height ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') =
      Order.height ξ := by
  let _ : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme.Over (Spec (.of k)) :=
    ⟨(vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ X ↘ Spec (.of k)))
  rw [Scheme.Hom.height_apply_eq_height, coheight_add_height_eq_topologicalKrullDim k x',
    ← (genericPoint_spec _).height_eq_topologicalKrullDim, ← Scheme.Hom.height_apply_eq_height
      (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton]

attribute [local instance] specializationOrder in
/-- A closed generalizing morphism to an irreducible scheme locally of finite type over a field
preserves heights if the source has Krull dimension at most that of the target. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.height_apply_eq_of_isClosedMap_of_generalizingMap
    (k : Type u) [Field k] {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IrreducibleSpace Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) (hclosed : IsClosedMap f) (hgen : GeneralizingMap f)
    (hdim : topologicalKrullDim X ≤ topologicalKrullDim Y) (x : X) :
    Order.height (f x) = Order.height x := by
  refine le_antisymm (hclosed.specializingMap.height_apply_le_height x) (le_of_not_gt fun hlt ↦ ?_)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have hcoheight := hgen.coheight_apply_le_coheight f.continuous x
  have hfinite := (TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top (f x)).ne
  have hsum : (Order.coheight (f x) : WithBot ℕ∞) + Order.height (f x) <
      (Order.coheight x : WithBot ℕ∞) + Order.height x := by
    exact_mod_cast ENat.add_lt_add_of_le_of_lt hfinite hcoheight hlt
  have hXdim : (Order.coheight x : WithBot ℕ∞) + Order.height x ≤ topologicalKrullDim X := by
    rw [add_comm]
    exact (Order.height_add_coheight_le_krullDim x).trans
      (TauCeti.krullDim_le_topologicalKrullDim X)
  rw [coheight_add_height_eq_topologicalKrullDim k] at hsum
  exact (hsum.trans_le (hXdim.trans hdim)).false

/-- **Local dimension via generic points.** On a scheme `X` locally of finite type over a field
`k`, the local Krull dimension at a point `x` is the supremum of the transcendence degrees over `k`
of the residue fields at the generic points `ξ` of the irreducible components of `X` through `x`.
-/
theorem topologicalKrullDimAt_eq_iSup_toNat_trdeg_residueField (x : X) :
    topologicalKrullDimAt X x = ⨆ (ξ : X) (_ : closure {ξ} ∈ irreducibleComponents X)
      (_ : ξ ⤳ x), ((Algebra.trdeg k (X.residueField ξ)).toNat : WithBot ℕ∞) := by
  rw [topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents k]
  refine le_antisymm (iSup₂_le fun Z hZ ↦ iSup_le fun hxZ ↦ ?_)
    (iSup₂_le fun ξ hξ ↦ iSup_le fun hξx ↦ ?_)
  · -- Every component `Z` is the closure of its generic point.
    have hξ : closure {hZ.1.genericPoint} = Z :=
      hZ.1.isGenericPoint_genericPoint_closure.trans
        (isClosed_of_mem_irreducibleComponents Z hZ).closure_eq
    refine le_iSup₂_of_le hZ.1.genericPoint (by rwa [hξ])
      (le_iSup_of_le (specializes_iff_mem_closure.2 (by rwa [hξ])) ?_)
    rw [← topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField k, hξ]
  · rw [← topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField k]
    exact le_iSup₂_of_le _ hξ (le_iSup_of_le (specializes_iff_mem_closure.1 hξx) le_rfl)

/-- **Height of a point.** On a scheme `X` locally of finite type over a field `k`, the height of a
point `x` for the specialization order, that is the dimension of its closure, is the transcendence
degree of the residue field `κ(x)` over `k`. -/
theorem height_eq_toNat_trdeg_residueField (x : X) :
    Order.height x = (Algebra.trdeg k (X.residueField x)).toNat := by
  have h := (height_eq_topologicalKrullDim_closure_singleton x).trans
    (topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField k x)
  exact_mod_cast h

include k in
/-- On a scheme locally of finite type over a field, the closure of every point has finite
dimension. -/
theorem height_ne_top (x : X) : Order.height x ≠ ⊤ := by
  rw [height_eq_toNat_trdeg_residueField k]
  exact ENat.natCast_ne_top _

attribute [local instance] specializationOrder in
open Scheme.IdealSheafData in
include k in
/-- **Dimension drop along a cover.** On a scheme locally of finite type over a field,
if `x` is an immediate specialization of `ξ`, the closure of `x` has dimension one less
than the closure of `ξ`.

Adapted from the GromovWitten contributors'
[`ProperPushforwardChow.lean`](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/ProperPushforwardChow.lean#L82-L94)
and the cover argument in
[`HomogeneityLocal.lean`](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/HomogeneityLocal.lean#L250-L289)
under Apache 2.0. -/
theorem height_add_one_eq_of_covBy {x ξ : X} (h : x ⋖ ξ) :
    Order.height x + 1 = Order.height ξ := by
  let I := vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩
  obtain ⟨z, rfl⟩ : x ∈ Set.range I.subschemeι :=
    (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff ξ x).mpr h.le
  -- Every strict generalization of z in the reduced closure of ξ is its generic point.
  have hc : Order.coheight z ≤ 1 := by
    rw [← Nat.cast_one (R := ℕ∞), Order.coheight_le_coe_iff]
    intro w hw
    have hle : I.subschemeι w ≤ ξ :=
      (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff ξ _).mp ⟨w, rfl⟩
    have hle' {a b : I.subscheme} : I.subschemeι a ≤ I.subschemeι b ↔ a ≤ b :=
      I.subschemeι.isEmbedding.isInducing.specializes_iff
    have hw' : I.subschemeι z < I.subschemeι w :=
      (lt_iff_lt_of_le_iff_le' hle' hle').mpr hw
    have he := (h.eq_or_eq hw'.le hle).resolve_left hw'.ne.symm
    have hwg : w = genericPoint I.subscheme :=
      I.subschemeι.isEmbedding.injective (he.trans
        (subschemeι_genericPoint_vanishingIdeal_closure_singleton ξ).symm)
    rw [hwg, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint]
    simp
  have hd : Order.coheight z + Order.height (I.subschemeι z) = Order.height ξ :=
    by exact_mod_cast coheight_add_height_subschemeι_vanishingIdeal_closure_singleton k ξ z
  exact le_antisymm (Order.height_add_one_le h.lt) (by
    rw [← hd, add_comm]
    exact add_le_add_right hc _)

attribute [local instance] specializationOrder in
include k in
/-- On a scheme locally of finite type over a field `k`, if `x` is an immediate specialization
of `ξ`, then `trdeg_k κ(x) + 1 = trdeg_k κ(ξ)`. -/
theorem toNat_trdeg_residueField_add_one_eq_of_covBy {x ξ : X} (h : x ⋖ ξ) :
    (Algebra.trdeg k (X.residueField x)).toNat + 1 =
      (Algebra.trdeg k (X.residueField ξ)).toNat := by
  have hd := height_add_one_eq_of_covBy k h
  rw [height_eq_toNat_trdeg_residueField k, height_eq_toNat_trdeg_residueField k] at hd
  exact_mod_cast hd

open Scheme.IdealSheafData in
include k in
/-- **Additivity of codimension.** On an irreducible scheme `X` locally of finite type over a field,
the codimension of a point `x'` in the reduced closure `V` of a point `ξ` and the codimension of `ξ`
in `X` add up to the codimension of `x'` in `X`. -/
theorem coheight_add_coheight_eq_coheight_subschemeι_vanishingIdeal_closure_singleton
    [IrreducibleSpace X] (ξ : X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme) :
    Order.coheight x' + Order.coheight ξ =
      Order.coheight ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') := by
  -- Both sides plus the finite dimension of the closure of `x'` are the dimension of `X`.
  have h := coheight_add_height_subschemeι_vanishingIdeal_closure_singleton k ξ x'
  have hX := (coheight_add_height_eq_topologicalKrullDim k ξ).trans
    (coheight_add_height_eq_topologicalKrullDim k
      ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')).symm
  rw [← h, ← add_assoc, add_comm (Order.coheight ξ : WithBot ℕ∞)] at hX
  exact WithTop.add_right_cancel (height_ne_top k _) (by exact_mod_cast hX)

open Scheme.IdealSheafData in
include k in
/-- On an irreducible scheme `X` locally of finite type over a field, a point of the reduced closure
`V` of a point `ξ` of codimension one has codimension `n` in `V` if it has codimension `n + 1` in
`X`. -/
theorem coheight_eq_of_coheight_subschemeι_vanishingIdeal_closure_singleton_eq_add_one
    [IrreducibleSpace X] {ξ : X} (hξ : Order.coheight ξ = 1)
    {x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme} {n : ℕ∞}
    (h : Order.coheight ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') = n + 1) :
    Order.coheight x' = n := by
  rw [← coheight_add_coheight_eq_coheight_subschemeι_vanishingIdeal_closure_singleton k, hξ] at h
  exact WithTop.add_right_cancel ENat.one_ne_top h

/-- **Points with finite residue extension have the same dimension.** Let `f : X ⟶ Y` be a
morphism of schemes locally of finite type over a field `k`, and let `x ∈ X` be a point whose
residue field `κ(x)` is finite over `κ(f x)`, that is, `f.residueDegree x ≠ 0`. Then the closures
of `x` and of `f x` have the same dimension: both are the transcendence degree of `κ(x)` over `k`.
-/
theorem height_apply_eq_height_of_residueDegree_ne_zero {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X}
    (hx : f.residueDegree x ≠ 0) : Order.height (f x) = Order.height x := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    (f.residueDegree_ne_zero_iff x).mp hx
  -- `κ(x)` is algebraic over `κ(f x)`, so both residue fields have the same transcendence degree
  -- over `k`.
  rw [height_eq_toNat_trdeg_residueField k, height_eq_toNat_trdeg_residueField k,
    ← trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x),
    trdeg_eq_zero (R := Y.residueField (f x)), add_zero]

/-- **Points with finite residue extension have the same codimension.** Let `f : X ⟶ Y` be a
morphism over a field `k` of irreducible schemes of the same dimension, locally of finite type
over `k`, and let `x ∈ X` be a point whose residue field `κ(x)` is finite over `κ(f x)`. Then `x`
and `f x` have the same codimension, by the dimension formula `codim + dim {·}⁻ = dim` on both
sides. -/
theorem coheight_apply_eq_coheight_of_residueDegree_ne_zero {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y) {x : X}
    (hx : f.residueDegree x ≠ 0) : Order.coheight (f x) = Order.coheight x := by
  have h := coheight_add_height_eq_topologicalKrullDim k (f x)
  rw [height_apply_eq_height_of_residueDegree_ne_zero k f hx, ← hdim,
    ← coheight_add_height_eq_topologicalKrullDim k x] at h
  exact WithTop.add_right_cancel (height_ne_top k x) (by exact_mod_cast h)

include k in
/-- On a scheme locally of finite type over a field and pure of dimension `d`, the local
dimension at every point is `d`. -/
theorem topologicalKrullDimAt_eq_of_isPureDimensional {d : ℕ} (h : IsPureDimensional d X)
    (x : X) :
    topologicalKrullDimAt X x = d := by
  rw [topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents k]
  refine le_antisymm (iSup₂_le fun Z hZ ↦ iSup_le fun _ ↦ (isPureDimensional_iff.mp h Z hZ).le) ?_
  exact le_iSup₂_of_le (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
    (le_iSup_of_le mem_irreducibleComponent (isPureDimensional_iff.mp h _
      (irreducibleComponent_mem_irreducibleComponents x)).ge)

include k in
/-- Over a field, a morphism `j` locally of finite type and surjective on stalks, such as an
immersion, preserves the dimension of points: its residue degrees are one, so a point and its image
have residue fields of the same transcendence degree over `k`. No structure over `k` is needed on
the source, which is given the one induced from the target. -/
theorem height_apply_of_surjectiveOnStalks {U : Scheme.{u}} (j : U ⟶ X) [SurjectiveOnStalks j]
    [LocallyOfFiniteType j] (u : U) : Order.height (j u) = Order.height u := by
  refine j.induced_over (Spec (.of k)) ?_
  intro _ _ _
  exact height_apply_eq_height_of_residueDegree_ne_zero k j
    (by rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]; exact one_ne_zero)

/-- **Fibres of equal height are finite.** Let `f : X ⟶ Y` be a quasi-compact morphism of schemes
over a field `k`, with `X` locally of finite type over `k`, and let `y ∈ Y` be such that every
point of the fibre over `y` has the height of `y`. Then the fibre is finite. -/
theorem finite_preimage_singleton_of_height_eq {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [QuasiCompact f] (y : Y)
    (h : ∀ x, f x = y → Order.height x = Order.height y) :
    (f ⁻¹' {y}).Finite := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have : T1Space (f ⁻¹' {y}) := by
    refine t1Space_iff_specializes_imp_eq.2 fun a b hab ↦ Subtype.ext ?_
    have hab : (a : X) ⤳ b := Topology.IsInducing.subtypeVal.specializes_iff.2 hab
    by_contra hne
    -- `b` is a proper specialization of `a`, so its height is strictly smaller.
    have hlt : (b : X) < a := ⟨hab, fun hba ↦ hne (hab.antisymm hba).eq⟩
    have hb : Order.height (b : X) = Order.height y := h b b.property
    have ha : Order.height (a : X) = Order.height y := h a a.property
    exact (Order.height_strictMono hlt (height_ne_top k _).lt_top).ne (hb.trans ha.symm)
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : IsLocallyNoetherian (f.fiber y) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
  have : IsNoetherian (f.fiber y) := {}
  have : T1Space (f.fiber y) := (f.fiberHomeo y).isEmbedding.t1Space
  have : Finite (f.fiber y) := TopologicalSpace.NoetherianSpace.finite_of_t1Space
  exact f.range_fiberι y ▸ Set.finite_range _

/-- **Proper generically finite morphisms are finite in codimension one.** Let `f : X ⟶ Y` be a
proper dominant morphism of schemes over a field `k`, with `X` irreducible and locally of
finite type over `k` (so `Y` is irreducible too), both of dimension `n + 1`, and let `y ∈ Y` be
a point of codimension one, that is, of height `n`. Then `f` is finite over an open neighbourhood
of `y` (Stacks, Tag 02UP, since the fibre over `y` is finite). -/
theorem exists_isFinite_morphismRestrict_of_height_add_one {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IrreducibleSpace X] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [IsProper f] [IsDominant f] {n : ℕ}
    (hX : topologicalKrullDim X = n + 1) (hY : topologicalKrullDim Y = n + 1) {y : Y}
    (hy : Order.height y = n) :
    ∃ V : Y.Opens, y ∈ V ∧ IsFinite (f ∣_ V) := by
  have : IrreducibleSpace Y := f.irreducibleSpace_of_isDominant
  have hgen : ∀ (Z : Scheme.{u}) [IrreducibleSpace Z], topologicalKrullDim Z = n + 1 →
      Order.height (genericPoint Z) = n + 1 := fun Z _ hZ ↦ by
    rw [← (genericPoint_spec Z).height_eq_topologicalKrullDim] at hZ
    exact_mod_cast hZ
  -- Every point `x` over `y` has height `n`: at least `n` since the closed map `f` does not
  -- increase heights, and less than `n + 1` since `x` is not the generic point of `X`, which maps
  -- to that of `Y`.
  refine exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y
    (finite_preimage_singleton_of_height_eq k f y fun x hx ↦ ?_)
  subst hx
  refine le_antisymm ?_ (f.isClosedMap.specializingMap.height_apply_le_height x)
  have hne : x ≠ genericPoint X := by
    rintro rfl
    have h := hgen Y hY
    rw [← f.genericPoint_eq_of_isDominant, hy] at h
    exact absurd h (by norm_cast; omega)
  have hspec := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hlt : x < genericPoint X := ⟨hspec, fun h ↦ hne (h.antisymm hspec).eq⟩
  have := Order.height_strictMono hlt (height_ne_top k x).lt_top
  rw [hgen X hX] at this
  rw [hy]
  exact Order.le_of_lt_add_one this

end AlgebraicGeometry

end TauCeti

namespace TauCeti.AlgebraicGeometry

open CategoryTheory

universe u

section ResidueFieldTrdeg

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- On a scheme locally of finite type over a field `k`, every residue field has finite
transcendence degree over `k`. -/
theorem trdeg_residueField_lt_aleph0 [LocallyOfFiniteType (X ↘ Spec (.of k))] (x : X) :
    Algebra.trdeg k (X.residueField x) < Cardinal.aleph0 := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hR
  have := y.isPrime
  rw [(g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).trdeg_eq]
  have : Algebra.EssFiniteType k y.asIdeal.ResidueField := .comp k R _
  exact trdeg_lt_aleph0 k _

/-- On a scheme locally of finite type over a field `k`, the residue field `κ(x)` at a closed
point `x` is algebraic over `k`: its transcendence degree is the height of `x`, which is zero. -/
theorem isAlgebraic_residueField_of_isClosed [LocallyOfFiniteType (X ↘ Spec (.of k))] {x : X}
    (hx : IsClosed {x}) : Algebra.IsAlgebraic k (X.residueField x) := by
  have hmin : IsMin x := fun y (hy : x ⤳ y) ↦ (Set.mem_singleton_iff.mp (hy.mem_closed hx rfl)).ge
  have h0 := height_eq_toNat_trdeg_residueField k x
  rw [Order.height_eq_zero.mpr hmin] at h0
  refine trdeg_eq_zero_iff.mp ?_
  rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_residueField_lt_aleph0 k x)]
  exact_mod_cast h0.symm

end ResidueFieldTrdeg

/-- **Additivity of transcendence degrees of residue fields.** Let `F` be a scheme over fields
`k` and `K`, with `K` a `k`-algebra, such that the structure morphism `F ⟶ Spec k` is the one to
`Spec K` followed by `Spec K ⟶ Spec k`. Then for every point `z` of `F`,
`trdeg_k κ(z) = trdeg_k K + trdeg_K κ(z)`. -/
theorem trdeg_residueField_eq_add_of_over (k K : Type u) [Field k] [Field K] [Algebra k K]
    {F : Scheme.{u}} [F.Over (Spec (.of k))] [F.Over (Spec (.of K))]
    (h : F ↘ Spec (.of K) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = F ↘ Spec (.of k))
    (z : F) :
    Algebra.trdeg k (F.residueField z) =
      Algebra.trdeg k K + Algebra.trdeg K (F.residueField z) := by
  have : IsScalarTower k K (F.residueField z) := by
    refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
    simp only [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
      Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply, ← h,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    -- Both sides pull back `c` to global sections of `Spec K`, through `Spec k` or directly.
    exact congr(F.residue z (F.presheaf.germ ⊤ z trivial ((F ↘ Spec (.of K)).appTop
      ($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K))) c)))).symm
  exact (trdeg_add_eq k K).symm

/-- A morphism over `Spec k` inducing an isomorphism of residue fields at `x` preserves the
transcendence degree of the residue field over `k`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.trdeg_residueField_eq_of_isIso_residueFieldMap
    {k : Type u} [CommRing k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) [IsIso (f.residueFieldMap x)] :
    Algebra.trdeg k (X.residueField x) = Algebra.trdeg k (Y.residueField (f x)) :=
  (f.residueFieldAlgEquivOfIsIsoResidueFieldMap k x).trdeg_eq.symm

open CategoryTheory.Limits Set Topology TopologicalSpace Order

private theorem topologicalKrullDim_preimage_closure_singleton_le (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {R : CommRingCat.{u}} (g : Spec R ⟶ X) [IsOpenImmersion g] (x : X) :
    topologicalKrullDim (g ⁻¹' closure ({x} : Set X)) ≤
      ((Algebra.trdeg k (X.residueField x)).toENat : WithBot ℕ∞) := by
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    rw [g.isOpenEmbedding.isInducing.preimage_closure_singleton]
    -- The underlying space of the affine scheme `Spec R` is the prime spectrum of `R`.
    refine (PrimeSpectrum.topologicalKrullDim_closure_singleton y).le.trans ?_
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ X ↘ Spec (.of k))
    let := φ.hom.toAlgebra
    have := y.isPrime
    have e := g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y
    rw [e.trdeg_eq]
    refine (ringKrullDim_le_toENat_trdeg k (R ⧸ y.asIdeal)).trans
      (WithBot.coe_le_coe.mpr (Cardinal.toENat.monotone' ?_))
    exact trdeg_le_of_injective (IsScalarTower.toAlgHom k (R ⧸ y.asIdeal) y.asIdeal.ResidueField)
      (IsFractionRing.injective (R ⧸ y.asIdeal) y.asIdeal.ResidueField)
  · have hem : g ⁻¹' ({x} : Set X) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun t ht ↦ hx ⟨t, ht⟩
    rw [g.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage g.continuous, hem,
      closure_empty]
    exact (topologicalKrullDim_zero_of_discreteTopology _).trans (by simp)

/-- In any scheme over a field, the dimension of the closure of a point is bounded by
the transcendence degree of its residue field. -/
theorem topologicalKrullDim_closure_singleton_le_toENat_trdeg_residueField
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] (x : X) :
    topologicalKrullDim (closure ({x} : Set X)) ≤
      ((Algebra.trdeg k (X.residueField x)).toENat : WithBot ℕ∞) := by
  let C := closure ({x} : Set X)
  let 𝒰 := X.affineOpenCover
  rw [TauCeti.topologicalKrullDim_eq_iSup_preimage_of_isOpenEmbedding C (fun i ↦ 𝒰.f i)
    (fun i ↦ (𝒰.f i).isOpenEmbedding) fun p _ ↦ (𝒰.openCover.exists_eq p).imp fun _ ↦ id]
  exact iSup_le fun i ↦ topologicalKrullDim_preimage_closure_singleton_le k (𝒰.f i) x

/-- A scheme morphism over k cannot increase the dimension of a point closure if its
source alone is locally of finite type. -/
theorem height_apply_le_of_locallyOfFiniteType_source (k : Type u) [Field k]
    {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) :
    height (f x) ≤ height x := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  have hd := trdeg_le_of_injective
    (IsScalarTower.toAlgHom k (Y.residueField (f x)) (X.residueField x))
    (algebraMap (Y.residueField (f x)) (X.residueField x)).injective
  have hh := topologicalKrullDim_closure_singleton_le_toENat_trdeg_residueField k (f x)
  rw [← height_eq_topologicalKrullDim_closure_singleton] at hh
  have hfin := trdeg_residueField_lt_aleph0 k x
  rw [height_eq_toNat_trdeg_residueField k x]
  refine (WithBot.coe_le_coe.mp hh).trans ((Cardinal.toENat.monotone' hd).trans_eq ?_)
  generalize hcard : Algebra.trdeg k (X.residueField x) = c at hfin ⊢
  lift c to ℕ using hfin
  simp

open Scheme.IdealSheafData

/-- Local dimension on a scheme locally of finite type over a field is unchanged at every
point above the original point after a field extension. This is the field case of
[Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY). -/
theorem _root_.CategoryTheory.IsPullback.topologicalKrullDimAt_eq_of_field {K L : Type u}
    [Field K] [Field L] [Algebra K L] {X X' : Scheme.{u}} {π : X' ⟶ X}
    {q : X' ⟶ Spec (.of L)} {f : X ⟶ Spec (.of K)} [hf : LocallyOfFiniteType f]
    (h : IsPullback π q f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (x : X') :
    topologicalKrullDimAt X' x = topologicalKrullDimAt X (π x) := by
  apply le_antisymm
  · -- Every open neighbourhood downstairs pulls back to one of the same dimension.
    rw [topologicalKrullDimAt_eq_iInf (π x)]
    refine le_iInf fun U ↦ (topologicalKrullDimAt_le_of_isOpen
      (U.property.1.preimage π.continuous) (Set.mem_preimage.mpr U.property.2)).trans_eq ?_
    exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
      ((isPullback_morphismRestrict π ⟨U.val, U.property.1⟩).paste_vert h)
  -- A component through the image point can split, but its base change stays pure.
  let : X.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hf
  rw [topologicalKrullDimAt_eq_iSup_toNat_trdeg_residueField K]
  refine iSup₂_le fun ξ _ ↦ iSup_le fun hx ↦ ?_
  let I := vanishingIdeal (⟨closure {ξ}, isClosed_closure⟩ : Closeds X)
  have hdim : IsPureDimensional (Algebra.trdeg K (X.residueField ξ)).toNat I.subscheme := by
    rw [isPureDimensional_iff_topologicalKrullDim_eq,
      ← topologicalKrullDim_range_of_isPreimmersion I.subschemeι, range_subschemeι,
      coe_support_vanishingIdeal, Closeds.coe_mk,
      topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField K]
  let i := pullback.snd I.subschemeι π
  obtain ⟨z, rfl⟩ : x ∈ Set.range i := by
    rw [Scheme.Pullback.range_snd]
    exact (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff ξ _).mpr hx
  have H := (IsPullback.of_hasPullback I.subschemeι π).paste_vert h
  let : (pullback I.subschemeι π).Over (Spec (.of L)) := ⟨i ≫ q⟩
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback h inferInstance
  have : LocallyOfFiniteType (pullback I.subschemeι π ↘ Spec (.of L)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ q))
  have hpure := H.isoPullback.hom.homeomorph.isPureDimensional_iff.mpr
    ((isPureDimensional_pullback_Spec_map_iff_of_field (L := L) (I.subschemeι ≫ f)).mpr hdim)
  exact (topologicalKrullDimAt_eq_of_isPureDimensional L hpure z).ge.trans
    (i.isEmbedding.isInducing.topologicalKrullDimAt_le z)

end TauCeti.AlgebraicGeometry

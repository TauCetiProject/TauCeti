/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Ideal.GoingDown
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.Topology.KrullDimension.Basic

/-!
# The dimension formula for generalizing morphisms

Let `f : X ⟶ Y` be a morphism of schemes with `X` locally Noetherian whose underlying map is
generalizing, for instance a flat morphism, and let `x` be a point of `X`. The codimension of `x`
in `X` is the codimension of `f x` in `Y` plus the codimension of `x` in its fibre `f ⁻¹' {f x}`.
Codimensions are coheights for the specialization order, so by
`AlgebraicGeometry.ringKrullDim_stalk_eq_coheight` this is the scheme form of the dimension formula
`dim 𝒪_{X,x} = dim 𝒪_{Y,f x} + dim 𝒪_{X_{f x},x}` for local homomorphisms satisfying going down,
such as flat ones. It expresses the dimension of a fibre as a difference of dimensions, as in the
computation of the dimension of an orbit from that of its stabilizer.

The proof passes to compatible affine charts `Spec S → X` and `Spec R → Y` and applies
`Ideal.height_eq_height_add_height_map_quotientMk_of_hasGoingDown`, which has no Noetherian
hypothesis on `R`, so `Y` need not be locally Noetherian: the chart map `Spec S → Spec R` is
generalizing, which is going down for `R → S`. The codimension of a point of `Spec S` in its
fibre over `Spec R` is its height in `S ⧸ q S` by
`TauCeti.AlgebraicGeometry.coheight_fiber_eq_height_map`, and the chart identifies that fibre
with an open part of the fibre of `f`, along which coheights agree by
`Topology.IsInducing.coheight_subtype_eq`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.coheight_eq_coheight_add_coheight_preimage`: for a generalizing
  morphism, such as a flat one, the codimension of a point is that of its image plus that in its
  fibre.
* `AlgebraicGeometry.Scheme.Hom.coheight_eq_coheight_add_coheight_asFiber`: the same formula for
  the codimension in the scheme-theoretic fibre.
* `AlgebraicGeometry.Scheme.Hom.coheight_eq_coheight_apply_iff_isFiberGenericPoint`: hence `x` has
  the codimension of its image exactly when it is a generic point of its fibre.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_iSup_coheight_add_fiber`: the dimension of
  the source is the supremum over the points of the target of their codimension plus the dimension
  of the fibre.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_add_of_generalizingMap`: if all fibres have
  dimension `d`, the dimension of the source is that of the target plus `d`.

## References

* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON), the algebraic dimension
  formula for going-down extensions.
* H. Matsumura, *Commutative Ring Theory*, Theorem 15.1.
-/

public section

open CategoryTheory Order Topology TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **Dimension formula for generalizing morphisms.** For a morphism `f : X ⟶ Y` from a locally
Noetherian scheme whose underlying map is generalizing, the codimension of a point `x` is the
codimension of `f x` plus the codimension of `x` in the fibre `f ⁻¹' {f x}`, the latter for the
specialization order induced from `X`. A flat morphism is generalizing by
`AlgebraicGeometry.Flat.generalizingMap`. -/
theorem Scheme.Hom.coheight_eq_coheight_add_coheight_preimage [IsLocallyNoetherian X]
    (f : X ⟶ Y) (hf : GeneralizingMap f) (x : X) :
    coheight x = coheight (f x) + coheight (⟨x, rfl⟩ : f ⁻¹' {f x}) := by
  -- Choose an affine chart `Spec S` around `x` mapping into an affine chart `Spec R` of `Y`.
  obtain ⟨U, hU, hxU, -⟩ :=
    Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (U := ⊤) (x := f x) (by simp)
  obtain ⟨V, hV, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (U := f ⁻¹ᵁ U) (x := x) hxU
  have hU : IsAffineOpen U := hU
  have hV : IsAffineOpen V := hV
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let φ : R ⟶ S := f.appLE U V hVU
  have hcomm : Spec.map φ ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  have hcomm_apply (v : Spec S) : hU.fromSpec (Spec.map φ v) = f (hV.fromSpec v) := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  obtain ⟨x', hx'⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec ▸ hxV
  have := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let _ : Algebra R S := φ.hom.toAlgebra
  have : Algebra.HasGoingDown R S := by
    have := HasRingHomProperty.of_isZariskiLocalAtSource_of_isZariskiLocalAtTarget.{u}
      (topologically GeneralizingMap)
    have hf : topologically GeneralizingMap f := hf
    rw [HasRingHomProperty.iff_appLE (P := topologically GeneralizingMap)] at hf
    exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mpr (hf ⟨U, hU⟩ ⟨V, hV⟩ hVU)
  let Q : Ideal S := x'.asIdeal
  let q : Ideal R := (Spec.map φ x').asIdeal
  have : Q.IsPrime := x'.isPrime
  have : q.IsPrime := (Spec.map φ x').isPrime
  have : Q.LiesOver q := ⟨rfl⟩
  have hheight := Ideal.height_eq_height_add_height_map_quotientMk_of_hasGoingDown q Q
  rw [idealHeight_eq_coheight, idealHeight_eq_coheight, ← coheight_eq_of_isOpenImmersion
    hV.fromSpec, hx', ← coheight_eq_of_isOpenImmersion hU.fromSpec, hcomm_apply, hx'] at hheight
  rw [hheight]
  congr 1
  refine (TauCeti.AlgebraicGeometry.coheight_fiber_eq_height_map φ x').symm.trans ?_
  -- The chart identifies the fibre of `Spec S → Spec R` with an open part of the fibre of `f`.
  have hTF (v : Spec S) : v ∈ {v : Spec S | Spec.map φ v = Spec.map φ x'} ↔
      hV.fromSpec v ∈ f ⁻¹' {f x} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← hx', ← hcomm_apply,
      ← hcomm_apply, hU.fromSpec.isOpenEmbedding.injective.eq_iff]
  subst hx'
  exact hV.fromSpec.isOpenEmbedding.isInducing.coheight_subtype_eq
    hV.fromSpec.isOpenEmbedding.generalizingMap hTF rfl

/-- **Codimension at the generic points of the fibres.** For a morphism `f : X ⟶ Y` from a locally
Noetherian scheme whose underlying map is generalizing, for instance a flat morphism, a point `x`
has the codimension of `f x` exactly when it is the generic point of an irreducible component of its
fibre. -/
theorem Scheme.Hom.coheight_eq_coheight_apply_iff_isFiberGenericPoint [IsLocallyNoetherian X]
    (f : X ⟶ Y) (hf : GeneralizingMap f) {x : X} :
    coheight x = coheight (f x) ↔ f.IsFiberGenericPoint x := by
  have hadd := f.coheight_eq_coheight_add_coheight_preimage hf x
  have hx : coheight (f x) ≠ ⊤ :=
    ((le_self_add.trans_eq hadd.symm).trans_lt
      (TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top x)).ne
  rw [hadd, ← f.coheight_preimage_eq_zero_iff_isFiberGenericPoint]
  simp [hx]

/-- **Dimension formula for generalizing morphisms, for the scheme-theoretic fibre.** For a morphism
`f : X ⟶ Y` from a locally Noetherian scheme whose underlying map is generalizing, for instance a
flat morphism, the codimension of a point `x` is the codimension of `f x` plus the codimension of
`x` in the scheme-theoretic fibre of `f` over `f x`. -/
theorem Scheme.Hom.coheight_eq_coheight_add_coheight_asFiber [IsLocallyNoetherian X]
    (f : X ⟶ Y) (hf : GeneralizingMap f) (x : X) :
    coheight x = coheight (f x) + coheight (f.asFiber x) := by
  rw [f.coheight_eq_coheight_add_coheight_preimage hf x, f.coheight_fiber_asFiber x]

/-- **The dimension of the source of a generalizing morphism.** If `X` is locally Noetherian and
generizations lift along `f : X ⟶ Y`, for instance if `f` is flat, then the dimension of `X` is the
supremum over the points `y` of `Y` of the codimension of `y` plus the dimension of the fibre over
`y`. Empty fibres contribute bottom. -/
theorem Scheme.Hom.topologicalKrullDim_eq_iSup_coheight_add_fiber [IsLocallyNoetherian X]
    (f : X ⟶ Y) (hf : GeneralizingMap f) :
    topologicalKrullDim X =
      ⨆ y : Y, (coheight y : WithBot ℕ∞) + topologicalKrullDim (f.fiber y) := by
  simp_rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  exact f.iSup_eq_iSup_add_iSup_fiber (f.coheight_eq_coheight_add_coheight_asFiber hf)

/-- Let `X` be locally Noetherian and let generizations lift along `f : X ⟶ Y`, for instance let `f`
be flat. If all fibres of `f` have dimension `d`, then `dim X = dim Y + d`. -/
theorem Scheme.Hom.topologicalKrullDim_eq_add_of_generalizingMap [IsLocallyNoetherian X] (f : X ⟶ Y)
    (hf : GeneralizingMap f) (d : WithBot ℕ∞) (hd : ∀ y, topologicalKrullDim (f.fiber y) = d) :
    topologicalKrullDim X = topologicalKrullDim Y + d := by
  simp_rw [TauCeti.topologicalKrullDim_eq_iSup_coheight] at hd ⊢
  exact f.iSup_eq_iSup_add_of_iSup_fiber_eq (f.coheight_eq_coheight_add_coheight_asFiber hf) hd

end AlgebraicGeometry

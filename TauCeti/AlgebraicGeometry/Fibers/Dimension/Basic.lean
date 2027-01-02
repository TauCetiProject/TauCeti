/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
public import TauCeti.AlgebraicGeometry.Fibers.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Data.ENat.Lattice
import TauCeti.Topology.Sober

/-!
# Dimensions of points and fibres

For a point `x` of `Spec A`, its codimension inside the closed subset `V(I)` is the height of its
image in `A ⧸ I`. For a ring map `φ : R ⟶ S`, the generizations of a point of `Spec S` in its
fibre over `Spec R` are exactly its generizations in `V(q S)`, where `q` is the prime of `R`
below it, so the codimension in the fibre is the height of its image in `S ⧸ q S`.

Globally, for a morphism `f : X ⟶ Y` over a field `k` between schemes locally of finite type over
`k`, the closure of a point `x` satisfies `dim {x}⁻ = dim {f x}⁻ + dim {x}⁻_F`, the last closure
taken in the scheme-theoretic fibre `F` of `f` over `f x`; this comes from additivity of
transcendence degrees of residue fields. When `f` has pure relative dimension `n` and `x` is a
generic point of its fibre, the last term is `n`. This gives the dimension shift of the pullback of
algebraic cycles, `TauCeti.AlgebraicGeometry.Chow.cyclesPullback`.

## Main declarations

* `TauCeti.AlgebraicGeometry.coheight_zeroLocus_eq_height_map`: the codimension of a point of
  `Spec A` inside `V(I)` is the height of its image in `A ⧸ I`.
* `TauCeti.AlgebraicGeometry.coheight_fiber_eq_height_map`: the codimension of a point in its
  fibre over `Spec R` is the height of its image in `S ⧸ q S`.
* `AlgebraicGeometry.Scheme.Hom.iSup_eq_iSup_add_iSup_fiber`: a supremum over `X` of values
  `b (f x) + c x` as a supremum over `Y` of suprema over the fibres.
* `AlgebraicGeometry.Scheme.Hom.coheight_preimage_eq_zero_iff_isFiberGenericPoint`: a point has
  codimension zero in its fibre exactly when it is a generic point of its fibre.
* `Scheme.Hom.topologicalKrullDim_closure_singleton_asFiber_of_isFiberGenericPoint`:
  if the fibre of `f` over `f x` is pure-dimensional of dimension `n`, the closure in that fibre
  of a generic point `x` of the fibre has dimension `n`.
* `Scheme.Hom.isPureDimensional_fiber_iff_forall_isFiberGenericPoint`: the fibre of `f` over `y`
  is pure-dimensional of dimension `n` exactly when this holds for every generic point of the
  fibre over `y`.
* `TauCeti.AlgebraicGeometry.height_fiberι_eq_height_add_height` and
  `TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber`: for a morphism `f` over a
  field `k` between schemes locally of finite type over `k`, every point `x` satisfies
  `dim {x}⁻ = dim {f x}⁻ + dim {x}⁻_F`, the last closure taken in the fibre `F` of `f` over `f x`;
  the first form is stated for a point of the fibre `F` over a given point of `Y`.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_add_topologicalKrullDim_fiber_genericPoint`:
  for a dominant morphism `f : X ⟶ Y` locally of finite type of integral schemes, with `Y` locally
  of finite type over a field, `dim X = dim Y + dim X_η`, where `X_η` is the fibre over the generic
  point of `Y`.
* `TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint`: if moreover `f` has
  pure relative dimension `n`, a generic point `x` of its fibre satisfies
  `dim {x}⁻ = dim {f x}⁻ + n`.
* `TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_height_of_isFiberGenericPoint`: the local
  dimension at a generic point of a scheme locally of finite type over a field is the dimension of
  its closure.
* `TauCeti.AlgebraicGeometry.height_eq_height_of_isPullback_of_field`: for the base change
  `h : V' ⟶ V` along a field extension of a scheme `V` locally of finite type over a field, a
  generic point `w` of a fibre of `h` satisfies `dim {w}⁻ = dim {h w}⁻`.
* `TauCeti.AlgebraicGeometry.height_le_height_add_of_relativeDimensionLE`: over an arbitrary base,
  if `X` is locally Noetherian and `f` has relative dimension at most `n`, every point `x`
  satisfies `dim {x}⁻ ≤ dim {f x}⁻ + n`.
* `TauCeti.AlgebraicGeometry.height_lt_height_add_of_not_isFiberGenericPoint`: if `f` has relative
  dimension at most `n`, a point `x` that is not a generic point of its fibre satisfies
  `dim {x}⁻ < dim {f x}⁻ + n`.
* `TauCeti.AlgebraicGeometry.PureRelativeDimension.comp_of_generalizingMap`: if `f` is
  generalizing (for instance flat) of pure relative dimension `n` and `g` has pure relative
  dimension `n'`, then `f ≫ g` has pure relative dimension `n + n'`.
-/

public section

open CategoryTheory Order Topology TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- In `Spec A`, the codimension of a point `x` of the closed subset `V(I)`, written as
`{y | I ≤ y.asIdeal}`, inside `V(I)` is the height of the image of `x` in `A ⧸ I`. -/
theorem coheight_zeroLocus_eq_height_map {A : CommRingCat.{u}} (I : Ideal A) (x : Spec A)
    (hx : I ≤ x.asIdeal) :
    coheight (⟨x, hx⟩ : {y : Spec A | I ≤ y.asIdeal}) =
      (x.asIdeal.map (Ideal.Quotient.mk I)).height := by
  let e : {y : Spec A | I ≤ y.asIdeal} ≃o (PrimeSpectrum.zeroLocus (R := A) I)ᵒᵈ :=
    { toEquiv := (Equiv.refl _).trans OrderDual.toDual
      map_rel_iff' := fun {a b} ↦ PrimeSpectrum.le_iff_specializes b.val a.val }
  rw [← coheight_orderIso e, ← height_ofDual,
    ← height_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus.symm,
    ← PrimeSpectrum.height_eq_orderHeight]
  congr 1

/-- In `Spec S`, for a ring map `φ : R ⟶ S`, the codimension of a point `x` in its fibre
`{v | Spec.map φ v = Spec.map φ x}` is the height of its image in `S ⧸ q S`, where `q` is the prime
of `R` below `x`: the generizations of `x` in the fibre are exactly its generizations in
`V(q S)`. -/
theorem coheight_fiber_eq_height_map {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec S) :
    coheight (⟨x, rfl⟩ : {v : Spec S | Spec.map φ v = Spec.map φ x}) =
      (x.asIdeal.map (Ideal.Quotient.mk ((Spec.map φ x).asIdeal.map φ.hom))).height := by
  let T : Set (Spec S) := {v | Spec.map φ v = Spec.map φ x}
  let I : Ideal S := (Spec.map φ x).asIdeal.map φ.hom
  have hTI {v : Spec S} (hv : v ∈ T) : I ≤ v.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr (congrArg PrimeSpectrum.asIdeal hv).ge
  have hTup {v v' : Spec S} (hv : v ∈ T) (hvv' : v ≤ v') (hv' : I ≤ v'.asIdeal) : v' ∈ T := by
    have hle : v'.asIdeal ≤ v.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hvv'
    refine PrimeSpectrum.ext (le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hv'))
    rw [← hv]
    exact Ideal.comap_mono hle
  rw [← coheight_zeroLocus_eq_height_map I x (hTI rfl)]
  exact coheight_eq_of_strictMono
    (fun v : T ↦ (⟨v, hTI v.property⟩ : {v : Spec S | I ≤ v.asIdeal})) (fun _ _ h ↦ h)
    (fun v b h ↦ ⟨⟨b, hTup v.property h.le b.property⟩, h, rfl⟩) ⟨x, rfl⟩

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- Let `a`, `b` and `c` be functions on `X`, on `Y` and on the fibres of `f : X ⟶ Y`, with
`a x = b (f x) + c x` for all `x`. Then the supremum of `a` is the supremum over the points `y` of
`b y` plus the supremum of `c` over the fibre of `y`. Empty fibres contribute bottom. -/
theorem iSup_eq_iSup_add_iSup_fiber (f : X ⟶ Y) {a : X → ℕ∞} {b : Y → ℕ∞} {c : ∀ y, f.fiber y → ℕ∞}
    (h : ∀ x, a x = b (f x) + c (f x) (f.asFiber x)) :
    ⨆ x, (a x : WithBot ℕ∞) = ⨆ y, ((b y : WithBot ℕ∞) + ⨆ z, (c y z : WithBot ℕ∞)) := by
  simp_rw [WithBot.add_iSup_enat, ← WithBot.coe_add]
  apply le_antisymm
  · exact iSup_le fun x ↦ le_iSup_of_le (f x) (le_iSup_of_le (f.asFiber x) (by rw [h x]))
  · refine iSup_le fun y ↦ iSup_le fun z ↦ ?_
    obtain ⟨⟨x, hxy⟩, rfl⟩ := (f.fiberHomeo y).symm.surjective z
    obtain rfl : f x = y := hxy
    exact le_iSup_of_le x (by rw [h x, asFiber])

/-- In `iSup_eq_iSup_add_iSup_fiber`, if `c` has supremum `d` on every fibre, then the supremum of
`a` is that of `b` plus `d`. -/
theorem iSup_eq_iSup_add_of_iSup_fiber_eq (f : X ⟶ Y) {a : X → ℕ∞} {b : Y → ℕ∞}
    {c : ∀ y, f.fiber y → ℕ∞} (h : ∀ x, a x = b (f x) + c (f x) (f.asFiber x)) {d : WithBot ℕ∞}
    (hd : ∀ y, ⨆ z, (c y z : WithBot ℕ∞) = d) :
    ⨆ x, (a x : WithBot ℕ∞) = (⨆ y, (b y : WithBot ℕ∞)) + d := by
  rw [f.iSup_eq_iSup_add_iSup_fiber h, add_comm _ d, WithBot.add_iSup_enat]
  simp_rw [hd, add_comm d]

/-- The coheight of a point in the topological fibre equals its coheight in the
scheme-theoretic fibre. -/
theorem coheight_fiber_asFiber {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    coheight (⟨x, rfl⟩ : f ⁻¹' {f x}) = coheight (f.asFiber x) := by
  rw [← specializationPreorder_subtype]
  have he := (f.fiberHomeo (f x)).isInducing.coheight_apply_eq_coheight
    (f.fiberHomeo (f x)).isOpenEmbedding.generalizingMap (f.asFiber x)
  have hx : f.fiberHomeo (f x) (f.asFiber x) = ⟨x, rfl⟩ :=
    Subtype.ext (f.fiberι_asFiber x)
  rwa [hx] at he

/-- A point has codimension zero in its fibre exactly when it is the generic point of an irreducible
component of its fibre. -/
theorem coheight_preimage_eq_zero_iff_isFiberGenericPoint (f : X ⟶ Y) {x : X} :
    coheight (⟨x, rfl⟩ : f ⁻¹' {f x}) = 0 ↔ f.IsFiberGenericPoint x := by
  have : QuasiSober (f ⁻¹' {f x}) := (f.fiberHomeo (f x)).symm.isOpenEmbedding.quasiSober
  rw [coheight_eq_zero, f.isFiberGenericPoint_iff, ← specializationPreorder_subtype,
    isMax_iff_mem_genericPoints]

/-- If the scheme-theoretic fibre of `f` over `f x` is pure-dimensional of dimension `n`, the
closure of a generic point `x` of its fibre, taken in that fibre, has dimension `n`: it is an
irreducible component of the fibre. -/
theorem topologicalKrullDim_closure_singleton_asFiber_of_isFiberGenericPoint
    (f : X ⟶ Y) {n : ℕ} {x : X} (hn : IsPureDimensional n (f.fiber (f x)))
    (hx : f.IsFiberGenericPoint x) :
    topologicalKrullDim (closure ({f.asFiber x} : Set (f.fiber (f x)))) = n :=
  -- `irreducibleComponents` membership of a point closure is, by definition of `genericPoints`,
  -- membership of the point in `genericPoints`.
  isPureDimensional_iff.mp hn _ ((f.isFiberGenericPoint_iff_asFiber_mem_genericPoints x).mp hx)

/-- The scheme-theoretic fibre of `f` over `y` is pure-dimensional of dimension `n` exactly when,
for every generic point `x` of its fibre with `f x = y`, the closure of `x` in that fibre has
dimension `n`. -/
theorem isPureDimensional_fiber_iff_forall_isFiberGenericPoint (f : X ⟶ Y) (y : Y) {n : ℕ} :
    IsPureDimensional n (f.fiber y) ↔ ∀ x, f x = y → f.IsFiberGenericPoint x →
      topologicalKrullDim (closure ({f.asFiber x} : Set (f.fiber (f x)))) = n := by
  refine ⟨fun hn x hxy hx ↦ ?_, fun h ↦ isPureDimensional_iff.mpr fun C hC ↦ ?_⟩
  · subst hxy
    exact f.topologicalKrullDim_closure_singleton_asFiber_of_isFiberGenericPoint hn hx
  -- `C` is the closure of its generic point, which is `f.asFiber x` for a point `x` of `X` with
  -- `f x = y`.
  obtain ⟨ξ, hξ⟩ : ∃ ξ, closure ({ξ} : Set (f.fiber y)) = C :=
    ⟨_, hC.1.isGenericPoint_genericPoint_closure.def.trans
      (isClosed_of_mem_irreducibleComponents C hC).closure_eq⟩
  obtain ⟨⟨x, hxy⟩, rfl⟩ : ∃ p, (f.fiberHomeo y).symm p = ξ :=
    ⟨f.fiberHomeo y ξ, Homeomorph.symm_apply_apply _ _⟩
  obtain rfl : f x = y := hxy
  have hξx : (f.fiberHomeo (f x)).symm ⟨x, rfl⟩ = f.asFiber x :=
    (Homeomorph.symm_apply_eq _).mpr (Subtype.ext (f.fiberι_asFiber x).symm)
  rw [hξx] at hξ
  subst hξ
  refine h x rfl ((f.isFiberGenericPoint_iff_asFiber_mem_genericPoints x).mpr ?_)
  rwa [genericPoints, Set.mem_ofPred_eq]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open CategoryTheory.Limits

/-- **Dimension bound for a point.** For a morphism `f` of relative dimension at most `n` from a
locally Noetherian scheme, the closure of a point `x` has dimension at most that of the closure of
`f x` plus `n`. -/
theorem height_le_height_add_of_relativeDimensionLE {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : X ⟶ Y) (n : ℕ) [RelativeDimensionLE n f] (x : X) : height x ≤ height (f x) + n := by
  -- Base change `f` to the closure of `f x`; the point `x` lies in this closed subscheme of `X`.
  let i := (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure {f x}, isClosed_closure⟩).subschemeι
  obtain ⟨y, hy⟩ := (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_closure_singleton_iff
    (f x) (f x)).mpr specializes_rfl
  obtain ⟨z, hz, -⟩ :=
    Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f i) x y hy.symm
  have : IsLocallyNoetherian (pullback f i) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f i)
  have : RelativeDimensionLE n (pullback.snd f i) := by
    rw [← relativeDimensionLE_comp_iff_of_injective _ i i.isEmbedding.injective,
      ← pullback.condition]
    infer_instance
  have h := (height_le_topologicalKrullDim z).trans
    (topologicalKrullDim_le_add_of_relativeDimensionLE (d := n) (pullback.snd f i))
  rw [Scheme.IdealSheafData.topologicalKrullDim_subscheme,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
    ← height_eq_topologicalKrullDim_closure_singleton] at h
  rw [(congrArg height hz).symm.trans ((pullback.fst f i).height_apply_eq_height z)]
  exact_mod_cast h

/-- On a scheme locally of finite type over a field, the local dimension at a generic point is the
dimension of its closure. The generic points of the scheme are those of the fibre of its structure
morphism. -/
theorem topologicalKrullDimAt_eq_height_of_isFiberGenericPoint {K : Type u} [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] {x : X}
    (hx : p.IsFiberGenericPoint x) : topologicalKrullDimAt X x = height x := by
  let _ : X.Over (Spec (.of K)) := ⟨p⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := ‹LocallyOfFiniteType p›
  have h0 : coheight x = 0 := coheight_eq_zero.mpr fun z hz ↦
    ((p.isFiberGenericPoint_iff_forall_specializes x).mp hx z (Subsingleton.elim _ _)
      (Scheme.le_iff_specializes.mp hz)).le
  rw [topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K,
    ringKrullDim_stalk_eq_coheight, h0, ← height_eq_topologicalKrullDim_closure_singleton]
  exact zero_add _

/-- **Dimension of a point under a field extension.** Let `h : V' ⟶ V` be the base change along an
extension of fields of a scheme `V` locally of finite type over a field. If `w` is the generic
point of an irreducible component of its fibre under `h`, then the closures of `w` and of `h w` have
the same dimension. -/
theorem height_eq_height_of_isPullback_of_field {K L : Type u} [Field K] [Field L]
    {V V' : Scheme.{u}} {h : V' ⟶ V} {p' : V' ⟶ Spec (.of L)} {p : V ⟶ Spec (.of K)}
    [LocallyOfFiniteType p] {φ : CommRingCat.of K ⟶ .of L} (H : IsPullback h p' p (Spec.map φ))
    {w : V'} (hw : h.IsFiberGenericPoint w) : height w = height (h w) := by
  let _ := φ.hom.toAlgebra
  -- Replace `V` by the closure of `h w`, so that both points become generic points.
  let i := (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure {h w}, isClosed_closure⟩).subschemeι
  let z := genericPoint (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure {h w}, isClosed_closure⟩).subscheme
  have hz : i z = h w :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton (h w)
  obtain ⟨t, ht, htz⟩ :=
    Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback h i) w z hz.symm
  have H' : IsPullback (pullback.snd h i) (pullback.fst h i ≫ p') (i ≫ p) (Spec.map φ) :=
    (IsPullback.of_hasPullback h i).flip.paste_vert H
  have : LocallyOfFiniteType (pullback.fst h i ≫ p') :=
    MorphismProperty.of_isPullback H' inferInstance
  have hgen : (i ≫ p).IsFiberGenericPoint z :=
    (Scheme.Hom.isFiberGenericPoint_iff_forall_specializes _ z).mpr fun z' _ hz' ↦
      (hz'.antisymm (genericPoint_specializes z')).eq
  have hsnd : (pullback.snd h i).IsFiberGenericPoint t :=
    (Scheme.Hom.isFiberGenericPoint_iff_of_isPullback (IsPullback.of_hasPullback h i) t).mpr
      (ht.symm ▸ hw)
  have hgen' : (pullback.fst h i ≫ p').IsFiberGenericPoint t := by
    have := Scheme.Hom.IsFiberGenericPoint.comp (htz.symm ▸ hgen) hsnd
    rw [H'.w] at this
    exact this.of_comp
  have hd := IsPullback.topologicalKrullDimAt_eq_of_field (K := K) (L := L) H' t
  rw [topologicalKrullDimAt_eq_height_of_isFiberGenericPoint _ hgen', htz,
    topologicalKrullDimAt_eq_height_of_isFiberGenericPoint _ hgen,
    ← (pullback.fst h i).height_apply_eq_height, ht, ← i.height_apply_eq_height, hz] at hd
  exact_mod_cast hd

section GenericPointDimension

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))]

variable [LocallyOfFiniteType (X ↘ Spec (.of k))]

variable [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- **Dimension of a point and of its fibre.** Let `f : X ⟶ Y` be a morphism over a field `k`
between schemes locally of finite type over `k`, and `x` a point of the scheme-theoretic fibre `F`
of `f` over `y`. Then the closure in `X` of the image of `x` has dimension that of the closure of
`y` plus that of the closure of `x` in `F`. -/
theorem height_fiberι_eq_height_add_height (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {y : Y}
    (x : f.fiber y) : height (f.fiberι y x) = height y + height x := by
  let K : Type u := Y.residueField y
  let F := f.fiber y
  let p : F ⟶ Spec (.of K) := f.fiberToSpecResidueField y
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  -- The fibre lies over `k` through `X`, and over `κ(y)`.
  let _ : F.Over (Spec (.of k)) := ⟨f.fiberι y ≫ X ↘ Spec (.of k)⟩
  let _ : F.Over (Spec (.of K)) := ⟨p⟩
  have : (f.fiberι y).IsOver (Spec (.of k)) := ⟨rfl⟩
  have hF : F ↘ Spec (.of K) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      F ↘ Spec (.of k) := by
    -- The structure morphisms chosen above are `p` and `fiberι y ≫ X ↘ Spec k`; `change`
    -- unfolds `↘` to them.
    change p ≫ _ = f.fiberι y ≫ X ↘ Spec (.of k)
    rw [← Y.fromSpecResidueField_comp_over k y, ← comp_over f (Spec (.of k)), ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ Y ↘ Spec (.of k)) (f.fiber_fac y).symm
  have : LocallyOfFiniteType (F ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField y)))
  rw [height_eq_toNat_trdeg_residueField k, height_eq_toNat_trdeg_residueField k y,
    height_eq_toNat_trdeg_residueField K x,
    ← (f.fiberι y).trdeg_residueField_eq_of_isIso_residueFieldMap x,
    trdeg_residueField_eq_add_of_over k K hF x,
    Cardinal.toNat_add (trdeg_residueField_lt_aleph0 k y) (trdeg_residueField_lt_aleph0 K x)]
  norm_cast

/-- **Dimension of a point and of its fibre.** Let `f : X ⟶ Y` be a morphism over a field `k`
between schemes locally of finite type over `k`. Then the closure of a point `x` has dimension
that of the closure of `f x` plus that of the closure of `x` in the scheme-theoretic fibre of `f`
over `f x`. -/
theorem height_eq_height_add_height_asFiber (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) :
    height x = height (f x) + height (f.asFiber x) := by
  conv_lhs => rw [← f.fiberι_asFiber x]
  exact height_fiberι_eq_height_add_height k f (f.asFiber x)

/-- **Dimension of a generic point of a fibre.** Let `f : X ⟶ Y` be a morphism over a field `k`,
of pure relative dimension `n`, between schemes locally of finite type over `k`. If `x` is the
generic point of an irreducible component of its fibre, then the closure of `x` has dimension
that of the closure of `f x` plus `n`. -/
theorem height_eq_height_add_of_isFiberGenericPoint (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (n : ℕ) [PureRelativeDimension n f] {x : X} (hx : f.IsFiberGenericPoint x) :
    height x = height (f x) + n := by
  have hdim := f.topologicalKrullDim_closure_singleton_asFiber_of_isFiberGenericPoint
    (PureRelativeDimension.isPureDimensional_fiber (d := n) f (f x)) hx
  have h : height (f.asFiber x) = n := by
    have := (height_eq_topologicalKrullDim_closure_singleton (f.asFiber x)).trans hdim
    exact_mod_cast this
  rw [height_eq_height_add_height_asFiber k f x, h]

/-- **Dimension of a point that is not generic in its fibre.** Let `f : X ⟶ Y` be a morphism over
a field `k`, of relative dimension at most `n`, between schemes locally of finite type over `k`. If
`x` is not the generic point of an irreducible component of its fibre, then the closure of `x` has
dimension less than that of the closure of `f x` plus `n`. -/
theorem height_lt_height_add_of_not_isFiberGenericPoint (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (n : ℕ) [RelativeDimensionLE n f] {x : X} (hx : ¬ f.IsFiberGenericPoint x) :
    height x < height (f x) + n := by
  rw [f.isFiberGenericPoint_iff_forall_specializes] at hx
  push Not at hx
  -- `x` has a proper generization `z` in its fibre, whose closure in the fibre has dimension at
  -- most `n`.
  obtain ⟨z, hfz, hzx, hne⟩ := hx
  have hlt : x < z := lt_of_le_not_ge hzx fun hxz ↦ hne (hzx.antisymm hxz).eq
  have hfib : height (f.asFiber z) ≤ n := by
    have h := (height_le_topologicalKrullDim (f.asFiber z)).trans
      (RelativeDimensionLE.topologicalKrullDim_fiber_le (d := n) (f := f) (f z))
    exact_mod_cast h
  calc height x < height z := height_strictMono hlt (height_ne_top k x).lt_top
    _ = height (f x) + height (f.asFiber z) := by
      rw [height_eq_height_add_height_asFiber k f z, ← hfz]
    _ ≤ height (f x) + n := by gcongr

/-- **Pure relative dimension of a composite.** Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms over
a field `k` between schemes locally of finite type over `k`, of pure relative dimensions `n` and
`n'`. If `f` is generalizing (for instance flat, `AlgebraicGeometry.Flat.generalizingMap`), then
`f ≫ g` has pure relative dimension `n + n'`. -/
theorem PureRelativeDimension.comp_of_generalizingMap {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] (f : X ⟶ Y) (g : Y ⟶ Z) (hf : GeneralizingMap f)
    [f.IsOver (Spec (.of k))] [g.IsOver (Spec (.of k))] (n n' : ℕ) [PureRelativeDimension n f]
    [PureRelativeDimension n' g] : PureRelativeDimension (n + n') (f ≫ g) := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have := g.locallyOfFiniteType_of_isOver (Spec (.of k))
  rw [pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber]
  refine ⟨inferInstance, fun z ↦
    ((f ≫ g).isPureDimensional_fiber_iff_forall_isFiberGenericPoint z).mpr ?_⟩
  rintro x rfl hx
  -- A generic point `x` of its fibre under `f ≫ g` is one under `f`, and `f x` is one under `g`
  -- because `f` is generalizing, so `dim {x}⁻ = dim {g (f x)}⁻ + n' + n`. Comparing with
  -- `dim {x}⁻ = dim {g (f x)}⁻ + dim {x}⁻_F` for `f ≫ g`, where all heights are finite over `k`,
  -- gives `dim {x}⁻_F = n + n'`.
  obtain ⟨hgx, hfx⟩ := (Scheme.Hom.isFiberGenericPoint_comp_iff_of_generalizingMap g hf x).mp hx
  have h1 := height_eq_height_add_height_asFiber k (f ≫ g) x
  rw [height_eq_height_add_of_isFiberGenericPoint k f n hfx,
    height_eq_height_add_of_isFiberGenericPoint k g n' hgx, ← Scheme.Hom.comp_apply,
    add_assoc] at h1
  have h2 : height ((f ≫ g).asFiber x) = ((n + n' : ℕ) : ℕ∞) := by
    rw [add_comm n n', Nat.cast_add]
    exact ((WithTop.add_left_inj (height_ne_top k _)).mp h1).symm
  rw [← height_eq_topologicalKrullDim_closure_singleton, h2]
  norm_cast

end GenericPointDimension

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} (k : Type u) [Field k]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

variable [IsIntegral X] [IsIntegral Y]

include k in
/-- **Dimension of the generic fibre.** For a dominant morphism `f : X ⟶ Y` locally of finite type
of integral schemes, with `Y` locally of finite type over a field, the dimension of `X` is that of
`Y` plus that of the fibre of `f` over the generic point of `Y`. -/
theorem topologicalKrullDim_eq_add_topologicalKrullDim_fiber_genericPoint (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsDominant f] :
    topologicalKrullDim X =
      topologicalKrullDim Y + topologicalKrullDim (f.fiber (genericPoint Y)) := by
  refine induced_over (Spec (.of k)) f fun {_ _ _} ↦ ?_
  -- The generic point of the fibre lies over the generic point of `X`.
  have h := height_fiberι_eq_height_add_height k f (genericPoint (f.fiber (genericPoint Y)))
  rw [genericPoint_eq_of_isDominant] at h
  rw [← (genericPoint_spec X).height_eq_topologicalKrullDim,
    ← (genericPoint_spec Y).height_eq_topologicalKrullDim,
    ← (genericPoint_spec (f.fiber (genericPoint Y))).height_eq_topologicalKrullDim, h,
    WithBot.coe_add]

end AlgebraicGeometry.Scheme.Hom

end

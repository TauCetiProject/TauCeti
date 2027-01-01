/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Radical
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Points over the Jacobson radical of an affine base

Let `J` be an ideal of `R` contained in its Jacobson radical. For a closed map
`f : X → Spec R`, every point `x` of `X` specializes to a point whose image lies in `V(J)`
(`IsClosedMap.exists_specializes_le_asIdeal`, in `TauCeti.RingTheory.Spectrum.Prime.Topology`).

Consequently, for a morphism of schemes `f : X ⟶ Spec R` that is a closed map, for instance a
universally closed one, an open subset of `X` containing the inverse image of `V(J)`, the image
of the base change `X ×_R (R ⧸ J) ⟶ X`, is all of `X`
(`TauCeti.AlgebraicGeometry.eq_top_of_forall_pullback_fst_mem`). For a local ring `R` and `J`
its maximal ideal, this inverse image is the closed fibre. In the same way, for an arbitrary ring
`R`, an open subset containing the fibres over all maximal ideals is all of `X`
(`TauCeti.AlgebraicGeometry.eq_top_of_forall_isMaximal_pullback_fst_mem`).

If `R` is local and `X ⟶ Spec R` is closed, an open and closed subset of `X` is determined by its
intersection with the closed fibre
(`TauCeti.AlgebraicGeometry.injOn_isClopen_preimage_closedFiber`).

For the ring of global functions on `X` over a local ring `R`, this means that a function invertible
at no point of the closed fibre lies in the Jacobson radical
(`TauCeti.AlgebraicGeometry.mem_ringJacobson_of_forall_notMem_basicOpen`), and that these functions
form the Jacobson radical when `Γ(X, 𝒪_X)` is integral over `R`
(`TauCeti.AlgebraicGeometry.mem_ringJacobson_iff_forall_notMem_basicOpen`). If `R` is henselian and
`X ⟶ Spec R` is universally closed, then `Γ(X, 𝒪_X)` is henselian along its Jacobson radical, so a
function with values `0` and `1` on the closed fibre has the same values there as an idempotent
(`TauCeti.AlgebraicGeometry.exists_isIdempotentElem_forall_mem_basicOpen_iff`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open Scheme.IdealSheafData in
/-- Under a closed map to an affine base, every point specializes into the inverse image of
the vanishing locus of an ideal contained in the Jacobson radical. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_specializes_mem_support_comap_ofIdealSpec
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (hf : IsClosedMap f) (J : Ideal R) (hJ : J ≤ Ring.jacobson R) (x : X) :
    ∃ y ∈ ((ofIdealSpec J).comap f).support, x ⤳ y := by
  obtain ⟨y, hxy, hy⟩ := hf.exists_specializes_le_asIdeal hJ x
  refine ⟨y, ?_, hxy⟩
  rw [support_comap]
  exact (mem_support_ofIdealSpec_iff (R := .of R) J (f y)).mpr hy

/-- **An open set containing the inverse image of `V(J)` is everything.** Let `f : X ⟶ Spec R` be
a closed map, for instance a universally closed morphism, and `J` an ideal of `R` contained in the
Jacobson radical. An open subset of `X` containing the image of the base change
`X ×_R (R ⧸ J) ⟶ X`, that is the inverse image of `V(J)`, is all of `X`. -/
theorem eq_top_of_forall_pullback_fst_mem {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (hf : IsClosedMap f) {J : Ideal R} (hJ : J ≤ Ring.jacobson R)
    (W : X.Opens)
    (hW : ∀ y, pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J)))) y ∈ W) :
    W = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, hxy, hy⟩ := hf.exists_specializes_le_asIdeal hJ x
  -- The point `y` lies over `V(J)`, the image of `Spec (R ⧸ J)`, so it comes from the base change.
  have hrange : f y ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R ⧸ J))) := by
    rw [Ideal.Quotient.algebraMap_eq,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 hy
  obtain ⟨z, rfl⟩ : y ∈ Set.range (pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))))) := by
    rw [Scheme.Pullback.range_fst]
    exact hrange
  exact hxy.mem_open W.isOpen (hW z)

/-- **An open set containing the closed fibres is everything.** Let `f : X ⟶ Spec R` be a closed
map, for instance a universally closed morphism. An open subset of `X` containing the fibres of
`f` over all maximal ideals of `R` is all of `X`. -/
theorem eq_top_of_forall_isMaximal_pullback_fst_mem {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (hf : IsClosedMap f) (W : X.Opens)
    (hW : ∀ (m : Ideal R) [m.IsMaximal] (y),
      Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))) y ∈ W) :
    W = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨m, hm, hle⟩ := (f x).asIdeal.exists_le_maximal (f x).isPrime.ne_top
  obtain ⟨y, hxy, hy⟩ := hf.specializingMap
    ((PrimeSpectrum.le_iff_specializes (f x) ⟨m, hm.isPrime⟩).1 hle)
  obtain ⟨z, rfl⟩ : y ∈ Set.range (Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField)))) := by
    rw [Scheme.Pullback.range_fst]
    exact (PrimeSpectrum.residueField_comap ⟨m, hm.isPrime⟩).ge hy
  exact hxy.mem_open W.isOpen (hW m z)

section IsLocalRing

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- **Open and closed subsets are determined by the closed fibre.** Let `f : X ⟶ Spec R` be a closed
map to the spectrum of a local ring, for instance a proper morphism. Two open and closed subsets of
`X` with the same intersection with the closed fibre are equal. -/
theorem injOn_isClopen_preimage_closedFiber (hf : IsClosedMap f) :
    Set.InjOn (fun U : Set X ↦ (Subtype.val ⁻¹' U : Set (f ⁻¹' {closedPoint R})))
      {U | IsClopen U} := by
  suffices H : ∀ {U V : Set X}, IsClopen U → IsClopen V →
      (Subtype.val ⁻¹' U : Set (f ⁻¹' {closedPoint R})) = Subtype.val ⁻¹' V → U ⊆ V from
    fun _ hU _ hV h ↦ (H hU hV h).antisymm (H hV hU h.symm)
  intro U V hU hV h x hx
  by_contra hxV
  obtain ⟨y, hxy, hy⟩ := hf.specializingMap (specializes_closedPoint (f x))
  have hyU : y ∈ U := hxy.mem_closed hU.isClosed hx
  have hyV : y ∈ Vᶜ := hxy.mem_closed hV.compl.isClosed hxV
  exact hyV ((Set.ext_iff.mp h ⟨y, hy⟩).mp hyU)

/-- **Functions vanishing on the closed fibre.** Let `f : X ⟶ Spec R` be a closed map to the
spectrum of a local ring, for instance a universally closed morphism. A global function on `X` which
is invertible at no point of the closed fibre lies in the Jacobson radical of `Γ(X, 𝒪_X)`. -/
theorem mem_ringJacobson_of_forall_notMem_basicOpen (hf : IsClosedMap f) {a : Γ(X, ⊤)}
    (ha : ∀ x, f x = closedPoint R → x ∉ X.basicOpen a) : a ∈ Ring.jacobson Γ(X, ⊤) := by
  refine Ring.mem_jacobson_iff.mpr fun b ↦ ?_
  suffices htop : ⊤ ≤ X.basicOpen (a * b + 1) by
    simpa using (X.isUnit_res_iff_le_basicOpen le_rfl _).mpr htop
  intro x _
  obtain ⟨y, hxy, hy⟩ := hf.specializingMap (specializes_closedPoint (f x))
  refine hxy.mem_open (X.basicOpen (a * b + 1)).isOpen ?_
  -- The functions `a * b + 1` and `1` differ by `a * b`, which is not invertible at `y`.
  refine (Scheme.mem_basicOpen_iff_of_notMem_basicOpen_sub (s := 1) ?_).mpr ?_
  · rw [add_sub_cancel_right, X.basicOpen_mul]
    exact fun h ↦ ha y hy h.1
  · rw [X.basicOpen_one]
    trivial

/-- **The Jacobson radical of the ring of functions.** Let `f : X ⟶ Spec R` be a closed map to the
spectrum of a local ring such that `Γ(X, 𝒪_X)` is integral over `R`, for instance a
universally closed morphism. The Jacobson radical of `Γ(X, 𝒪_X)` consists of the functions which
are invertible at no point of the closed fibre. -/
theorem mem_ringJacobson_iff_forall_notMem_basicOpen (hf : IsClosedMap f)
    (hΓ : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.IsIntegral) (a : Γ(X, ⊤)) :
    a ∈ Ring.jacobson Γ(X, ⊤) ↔ ∀ x, f x = closedPoint R → x ∉ X.basicOpen a := by
  refine ⟨fun ha x hx ↦ ?_, mem_ringJacobson_of_forall_notMem_basicOpen f hf⟩
  let := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.toAlgebra
  have : Algebra.IsIntegral R Γ(X, ⊤) := ⟨hΓ⟩
  rw [← TauCeti.Ring.radical_map_maximalIdeal_eq_jacobson R] at ha
  -- The functions which are not invertible at `x` form a prime ideal `P`, containing `m`.
  let P : Ideal Γ(X, ⊤) := RingHom.ker (X.evaluation ⊤ x trivial).hom
  have hP (b : Γ(X, ⊤)) : b ∈ P ↔ x ∉ X.basicOpen b :=
    RingHom.mem_ker.trans (X.evaluation_eq_zero_iff_notMem_basicOpen x trivial b)
  refine (hP a).mp (((RingHom.ker_isPrime _ : P.IsPrime).radical_le_iff.mpr ?_) ha)
  refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ (hP _).mpr ?_
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply,
    ← Scheme.Hom.preimage_basicOpen_top, Scheme.Hom.mem_preimage, hx, basicOpen_eq_of_affine]
  -- The prime ideal of the closed point is the maximal ideal, by definition.
  exact fun h ↦ (PrimeSpectrum.mem_basicOpen r (closedPoint R)).mp h hr

end IsLocalRing

open IsLocalRing in
/-- **Lifting functions with values `0` and `1` on the closed fibre to idempotents.** Let `X` be
universally closed over a henselian local ring `R`, and `s` a global function on `X` such that at
every point of the closed fibre one of `s` and `1 - s` is not invertible, that is, `s` has the value
`0` or `1`. Then there is an idempotent global function on `X` which is invertible at the same
points of the closed fibre as `s`. -/
theorem exists_isIdempotentElem_forall_mem_basicOpen_iff {R : Type u} [CommRing R]
    [HenselianLocalRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [UniversallyClosed f]
    {s : Γ(X, ⊤)}
    (hs : ∀ x, f x = closedPoint R → x ∈ X.basicOpen s → x ∉ X.basicOpen (1 - s)) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧
      ∀ x, f x = closedPoint R → (x ∈ X.basicOpen e ↔ x ∈ X.basicOpen s) := by
  -- `s * s - s` is invertible at no point of the closed fibre, that is, it lies in the Jacobson
  -- radical of the ring `A` of global functions on `X`, which is integral over `R`.
  let A := Γ(X, ⊤)
  have hA : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.IsIntegral := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.isIntegral_respectsIso.cancel_left_isIso _ _).mpr
      (isIntegral_appTop_of_universallyClosed f)
  have hjac := mem_ringJacobson_iff_forall_notMem_basicOpen f f.isClosedMap hA
  have hs' : s * s - s ∈ Ring.jacobson A := by
    refine (hjac _).mpr fun x hx ↦ ?_
    rw [show s * s - s = -1 * (s * (1 - s)) by ring, X.basicOpen_mul, X.basicOpen_mul]
    exact fun h ↦ hs x hx h.2.1 h.2.2
  -- `A` is henselian along its Jacobson radical, so `s` is congruent to an idempotent `e`.
  have : HenselianRing A (Ring.jacobson A) := by
    let := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.toAlgebra
    have : Algebra.IsIntegral R A := ⟨hA⟩
    rw [← Ring.radical_map_maximalIdeal_eq_jacobson R A]
    infer_instance
  obtain ⟨e, he, hes⟩ := HenselianRing.exists_isIdempotentElem_sub_mem _ hs'
  exact ⟨e, he, fun x hx ↦
    Scheme.mem_basicOpen_iff_of_notMem_basicOpen_sub ((hjac _).mp hes x hx)⟩

end TauCeti.AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.ExtendScalars
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.ExtendScalars
public import TauCeti.Algebra.Ring.EqLocus
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants

/-!
# Galois descent of difference cohomology

Let `M` be an invertible difference module over `(L, τ)` with Galois descent data
`D : GaloisDescentData G K (MulEquiv.refl G) M` relative to a ring extension `K → L`
and a compatible automorphism `σ` of `K`. The group acts on the kernel and cokernel of
`M.frobeniusSubOne` linearly over the
fixed subring `K^{σ = 1}` (`kerRep`, `cokerRep`).

* The kernel of `(D.descend h).frobeniusSubOne` identifies with `(D.kerRep h).invariants`
  (`kerDescendEquiv`).
* When `G` is finite and `#G` is invertible in `K^{σ = 1}`, Reynolds averaging identifies the
  cokernel of `(D.descend h).frobeniusSubOne` with `(D.cokerRep h).invariants`
  (`cokerDescendEquiv`).
* Injectivity of `frobeniusSubOne` descends along any Galois descent data and along scalar
  extension to any field extension with compatible automorphisms;
  when `G` is finite and `#G` is invertible in
  `K^{σ = 1}`, surjectivity and bijectivity descend as well, and `kerExtendScalarsEquiv` and
  `cokerExtendScalarsEquiv` identify the kernel and cokernel of `M.frobeniusSubOne` with the
  `G`-invariants upstairs.

-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat


namespace GaloisDescentData

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  {M : FrobeniusModuleCat (τ : L →+* L)} (D : GaloisDescentData G K (MulEquiv.refl G) M)
  {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- The group action on the descent data commutes with `frobeniusSubOne`. -/
theorem representation_frobeniusSubOne (g : G) (v : M.carrier) :
    D.representation g (M.frobeniusSubOne v) = M.frobeniusSubOne (D.representation g v) := by
  have h1 : M.frobeniusSubOne v = M.frobenius v - v := frobeniusSubOne_apply M v
  rw [h1, frobeniusSubOne_apply M (D.representation g v)]
  -- Restricting scalars preserves the carrier, so subtraction can be taken in M.carrier.
  exact ((D.representation g).map_sub _ _).trans
    (congrArg (fun x : M.carrier ↦ x - (show M.carrier from D.representation g v))
      (D.representation_frobenius g v))

/-- The difference operator as an intertwiner over the fixed ring. -/
def frobeniusSubOneIntertwiner :
    Representation.IntertwiningMap
      (D.representation.restrictScalars ((σ : K →+* K).eqLocus (RingHom.id K)))
      (D.representation.restrictScalars ((σ : K →+* K).eqLocus (RingHom.id K))) where
  toLinearMap :=
    { toFun := M.frobeniusSubOne
      map_add' := map_add _
      map_smul' := fun c ↦ M.frobeniusSubOne.map_smul
        (RingHom.restrictEqLocusOfComm (algebraMap K L) h c) }
  isIntertwining' := fun g ↦ LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, Representation.restrictScalars_apply]
    exact (D.representation_frobeniusSubOne g m).symm

/-- The induced `K^{σ = 1}`-linear action of `G` on `ker M.frobeniusSubOne`. -/
def kerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (RingHom.restrictEqLocusOfComm (algebraMap K L) h)).obj
        (ModuleCat.of _ (LinearMap.ker M.frobeniusSubOne))) := by
  exact (D.frobeniusSubOneIntertwiner h).ker.toRepresentation

/-- On elements, `kerRep` applies `D.representation`. -/
@[simp]
theorem kerRep_apply_val (g : G) (v : LinearMap.ker M.frobeniusSubOne) :
    (D.kerRep h g v).val = D.representation g v.val :=
      Representation.restrictScalars_apply ((σ : K →+* K).eqLocus (RingHom.id K))
        D.representation g v.val

/-- The induced `K^{σ = 1}`-linear action of `G` on `M.carrier ⧸ range M.frobeniusSubOne`. -/
def cokerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (RingHom.restrictEqLocusOfComm (algebraMap K L) h)).obj
        (ModuleCat.of _ (M.carrier ⧸ LinearMap.range M.frobeniusSubOne))) := by
  exact (D.frobeniusSubOneIntertwiner h).range.quotient

/-- On quotient classes, `cokerRep` applies `D.representation` to a representative. -/
@[simp]
theorem cokerRep_apply_mk (g : G) (v : M.carrier) :
    D.cokerRep h g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D.representation g v) :=
  ((D.frobeniusSubOneIntertwiner h).range.quotient_apply_mk g v).trans
    (congrArg Submodule.Quotient.mk (Representation.restrictScalars_apply _ _ _ _))

/-- The descended difference operator is the restriction of the original one. -/
@[simp↓] theorem descend_frobeniusSubOne_val (w : (D.descend h).carrier) :
    ((D.descend h).frobeniusSubOne w).val = M.frobeniusSubOne w.val := by
  let mw : M.carrier := w.val
  let fw : M.carrier := ((D.descend h).frobenius w).val
  have hF : fw = M.frobenius mw := D.descend_frobenius_val h w
  have h1 : (((D.descend h).frobeniusSubOne w).val : M.carrier) = fw - mw :=
    congrArg Subtype.val (frobeniusSubOne_apply (D.descend h) w)
  exact h1.trans ((congrArg (· - mw) hF).trans (frobeniusSubOne_apply M mw).symm)

/-- The kernel of `frobeniusSubOne` on the descended module identifies with the `G`-invariants of
the upstairs kernel. -/
def kerDescendEquiv :
    LinearMap.ker (D.descend h).frobeniusSubOne ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)]
      (D.kerRep h).invariants where
  toFun v :=
    let v' : (D.descend h).carrier := v.val
    ⟨⟨v'.val, LinearMap.mem_ker.mpr <| by
      have hv0 : (D.descend h).frobeniusSubOne v' = 0 := LinearMap.mem_ker.mp v.property
      exact (D.descend_frobeniusSubOne_val h v').symm.trans (congrArg Subtype.val hv0)⟩,
      fun g ↦ Subtype.ext ((D.kerRep_apply_val h g _).trans (v'.property g))⟩
  invFun w :=
    let w' : LinearMap.ker M.frobeniusSubOne := w.val
    let wd : (D.descend h).carrier :=
      ⟨w'.val, fun g ↦ (D.kerRep_apply_val h g w').symm.trans (congrArg Subtype.val (w.property g))⟩
    ⟨wd, LinearMap.mem_ker.mpr <| Subtype.ext <| by
      have h0 : M.frobeniusSubOne w'.val = 0 := LinearMap.mem_ker.mp w'.property
      exact (D.descend_frobeniusSubOne_val h wd).trans h0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `kerDescendEquiv` preserves the underlying vector in `M.carrier`. -/
@[simp]
theorem kerDescendEquiv_apply_val_val (v : LinearMap.ker (D.descend h).frobeniusSubOne) :
    (D.kerDescendEquiv h v).val.val = v.val.val := (rfl)

/-- The inverse kernel equivalence preserves the underlying vector. -/
@[simp] theorem kerDescendEquiv_symm_apply_val_val (v : (D.kerRep h).invariants) :
    ((D.kerDescendEquiv h).symm v).val.val = v.val.val := (rfl)

/-- Injectivity of `frobeniusSubOne` descends along any Galois descent data. -/
theorem descend_frobeniusSubOne_injective (hi : Function.Injective M.frobeniusSubOne) :
    Function.Injective (D.descend h).frobeniusSubOne := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv0 : M.frobeniusSubOne v.val = 0 :=
    LinearMap.mem_ker.mp (D.kerDescendEquiv h ⟨v, hv⟩).val.property
  exact Subtype.ext (hi (hv0.trans (map_zero M.frobeniusSubOne).symm))

section Average

private def descendInvariants :
    (D.descend h).carrier ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)]
      (D.representation.restrictScalars ((σ : K →+* K).eqLocus (RingHom.id K))).invariants where
  toFun x := ⟨x.val, fun g ↦ (Representation.restrictScalars_apply _ _ g _).trans (x.property g)⟩
  invFun x := ⟨x.val, fun g ↦
    (Representation.restrictScalars_apply _ _ g _).symm.trans (x.property g)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cokerDescendMap :
    (D.descend h).carrier →ₗ[(σ : K →+* K).eqLocus (RingHom.id K)] (D.cokerRep h).invariants :=
  (D.frobeniusSubOneIntertwiner h).range.mkQ.invariantsMap.comp (D.descendInvariants h).toLinearMap

private theorem cokerDescendMap_val (v : (D.descend h).carrier) :
    (D.cokerDescendMap h v).val = Submodule.Quotient.mk v.val := by
  let Q := (D.frobeniusSubOneIntertwiner h).range.mkQ
  refine (Q.coe_invariantsMap_apply (D.descendInvariants h v)).trans ?_
  simp only [Q, Subrepresentation.coe_mkQ]
  rfl

variable [Fintype G] [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]

private theorem range_eq_ker_cokerDescendMap :
    LinearMap.range (D.descend h).frobeniusSubOne = LinearMap.ker (D.cokerDescendMap h) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    apply Subtype.ext
    rw [cokerDescendMap_val]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨w.val, (D.descend_frobeniusSubOne_val h w).symm⟩
  · intro hv
    have hz := congrArg Subtype.val hv
    rw [cokerDescendMap_val] at hz
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    let F := D.frobeniusSubOneIntertwiner h
    let T := F.codRestrict F.range (fun x ↦ ⟨x, rfl⟩)
    have hs : Function.Surjective T := by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, Subtype.ext (F.codRestrict_apply_coe _ _ x)⟩
    obtain ⟨w, hw⟩ := Rep.invariantsFunctor_map_surjective (Rep.ofHom T) hs
      ⟨⟨v.val, x, hx⟩, fun g ↦ Subtype.ext ((D.descendInvariants h v).property g)⟩
    refine ⟨(D.descendInvariants h).symm w, Subtype.ext ?_⟩
    rw [descend_frobeniusSubOne_val]
    have he := congrArg Subtype.val hw
    rw [Rep.invariantsFunctor_map_hom_apply_coe] at he
    exact (F.codRestrict_apply_coe F.range (fun x ↦ ⟨x, rfl⟩) w.val).symm.trans
      (congrArg Subtype.val he)

private theorem surjective_cokerDescendMap : Function.Surjective (D.cokerDescendMap h) := by
  let F := D.frobeniusSubOneIntertwiner h
  intro y
  obtain ⟨x, hx⟩ := Rep.invariantsFunctor_map_surjective (Rep.ofHom F.range.mkQ)
    F.range.mkQ_surjective y
  refine ⟨(D.descendInvariants h).symm x, Subtype.ext ?_⟩
  have he := congrArg Subtype.val hx
  rw [Rep.invariantsFunctor_map_hom_apply_coe] at he
  exact (F.range.mkQ.coe_invariantsMap_apply x).trans he

/-- When `#G` is invertible in `K^{σ = 1}`, the cokernel of `frobeniusSubOne` on the descended
module identifies with the `G`-invariants of the upstairs cokernel. -/
def cokerDescendEquiv :
    ((D.descend h).carrier ⧸ LinearMap.range (D.descend h).frobeniusSubOne)
      ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)] (D.cokerRep h).invariants :=
  (Submodule.quotEquivOfEq _ _ (D.range_eq_ker_cokerDescendMap h)).trans
    ((D.cokerDescendMap h).quotKerEquivOfSurjective (D.surjective_cokerDescendMap h))

/-- On quotient classes, `cokerDescendEquiv` takes the class of the underlying vector. -/
@[simp]
theorem cokerDescendEquiv_mk_val (v : (D.descend h).carrier) :
    (D.cokerDescendEquiv h (Submodule.Quotient.mk v)).val = Submodule.Quotient.mk v.val := by
  rw [cokerDescendEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact D.cokerDescendMap_val h v

/-- The inverse cokernel equivalence recovers the class of an invariant representative. -/
@[simp] theorem cokerDescendEquiv_symm_mk (v : (D.descend h).carrier)
    (hv : Submodule.Quotient.mk v.val ∈ (D.cokerRep h).invariants) :
    (D.cokerDescendEquiv h).symm ⟨Submodule.Quotient.mk v.val, hv⟩ =
      Submodule.Quotient.mk v :=
  (D.cokerDescendEquiv h).symm_apply_eq.mpr (Subtype.ext (D.cokerDescendEquiv_mk_val h v).symm)

/-- When `#G` is invertible in `K^{σ = 1}`, surjectivity of `frobeniusSubOne` descends along
Galois descent data. -/
theorem descend_frobeniusSubOne_surjective (hs : Function.Surjective M.frobeniusSubOne) :
    Function.Surjective (D.descend h).frobeniusSubOne := by
  have hsub : Subsingleton (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hs)
  have : Subsingleton (D.cokerRep h).invariants :=
    ⟨fun a b ↦ Subtype.ext (hsub.elim a.val b.val)⟩
  exact LinearMap.range_eq_top.mp
    (Submodule.Quotient.subsingleton_iff.mp (D.cokerDescendEquiv h).toEquiv.subsingleton)

/-- When `#G` is invertible in `K^{σ = 1}`, bijectivity of `frobeniusSubOne` descends along Galois
descent data. -/
theorem descend_frobeniusSubOne_bijective (hb : Function.Bijective M.frobeniusSubOne) :
    Function.Bijective (D.descend h).frobeniusSubOne :=
  ⟨D.descend_frobeniusSubOne_injective h hb.1, D.descend_frobeniusSubOne_surjective h hb.2⟩

end Average

end CommRing

end GaloisDescentData

open GaloisDescentData

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L]
  [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))
  (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a))

/-- Over a Galois field extension `L / K`, the kernel of `M.frobeniusSubOne` identifies with the
`G`-invariants of the kernel on the scalar extension of `M`. -/
def kerExtendScalarsEquiv :
    LinearMap.ker M.frobeniusSubOne ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)]
      ((ofExtendScalars G h M hτ).kerRep h).invariants :=
  (kerEquivOfIso (descendOfExtendScalarsIso G h M hτ)).trans
    ((ofExtendScalars G h M hτ).kerDescendEquiv h)

/-- Evaluating `kerExtendScalarsEquiv` maps `v` to `1 ⊗ₜ v`. -/
@[simp]
theorem kerExtendScalarsEquiv_apply_val_val (v : LinearMap.ker M.frobeniusSubOne) :
    (kerExtendScalarsEquiv G h M hτ v).val.val = (1 : L) ⊗ₜ[K,algebraMap K L] v.val := by
  rw [kerExtendScalarsEquiv, LinearEquiv.trans_apply, kerDescendEquiv_apply_val_val,
    kerEquivOfIso_apply_val, descendOfExtendScalarsIso_hom_val]

/-- On invariant vectors of the form `1 ⊗ₜ m`, the inverse recovers the original vector. -/
@[simp] theorem kerExtendScalarsEquiv_symm_apply
    (m : LinearMap.ker M.frobeniusSubOne) (hk) (hi) :
    (kerExtendScalarsEquiv G h M hτ).symm
      ⟨⟨(1 : L) ⊗ₜ[K,algebraMap K L] m.val, hk⟩, hi⟩ = m :=
  (LinearEquiv.symm_apply_eq _).mpr
    (Subtype.ext (Subtype.ext (kerExtendScalarsEquiv_apply_val_val G h M hτ m).symm))

/-- Over a finite Galois field extension `L / K` with `#G` invertible in `K^{σ = 1}`, the cokernel
of `M.frobeniusSubOne` identifies with the `G`-invariants of the cokernel on the scalar extension
of `M`. -/
def cokerExtendScalarsEquiv [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))] :
    (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)]
      ((ofExtendScalars G h M hτ).cokerRep h).invariants :=
  (cokerEquivOfIso (descendOfExtendScalarsIso G h M hτ)).trans
    ((ofExtendScalars G h M hτ).cokerDescendEquiv h)

/-- On quotient classes, `cokerExtendScalarsEquiv` takes the class of `1 ⊗ₜ m`. -/
@[simp]
theorem cokerExtendScalarsEquiv_mk_val [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))] (m : M.carrier) :
    (cokerExtendScalarsEquiv G h M hτ (Submodule.Quotient.mk m)).val =
      Submodule.Quotient.mk (p := LinearMap.range
        ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne)
        ((1 : L) ⊗ₜ[K,algebraMap K L] m) := by
  rw [cokerExtendScalarsEquiv, LinearEquiv.trans_apply, cokerEquivOfIso_mk,
    cokerDescendEquiv_mk_val, descendOfExtendScalarsIso_hom_val]
  -- The invariant subtype projects to the same quotient class of the pure tensor.
  rfl

/-- The inverse sends the class of a base-changed vector back to its original class. -/
@[simp] theorem cokerExtendScalarsEquiv_symm_mk [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]
    (m : M.carrier) (hi) :
    (cokerExtendScalarsEquiv G h M hτ).symm
      ⟨Submodule.Quotient.mk (p := LinearMap.range
        ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne)
        ((1 : L) ⊗ₜ[K,algebraMap K L] m), hi⟩ = Submodule.Quotient.mk m :=
  (LinearEquiv.symm_apply_eq _).mpr
    (Subtype.ext (cokerExtendScalarsEquiv_mk_val G h M hτ m).symm)

include hτ in
/-- Surjectivity of `frobeniusSubOne` descends from scalar extension along a finite Galois field
extension of order invertible in the fixed ring. -/
theorem frobeniusSubOne_surjective_of_extendScalars [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]
    (hs : Function.Surjective ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne) :
    Function.Surjective M.frobeniusSubOne :=
  (frobeniusSubOne_surjective_iff_of_iso (descendOfExtendScalarsIso G h M hτ)).mpr
    ((ofExtendScalars G h M hτ).descend_frobeniusSubOne_surjective h hs)

include hτ in
/-- Bijectivity of `frobeniusSubOne` descends from scalar extension along a finite Galois field
extension of order invertible in the fixed ring. -/
theorem frobeniusSubOne_bijective_of_extendScalars [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]
    (hb : Function.Bijective ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne) :
    Function.Bijective M.frobeniusSubOne :=
  ⟨frobeniusSubOne_injective_of_extendScalars h M hb.1,
    frobeniusSubOne_surjective_of_extendScalars G h M hτ hb.2⟩

end Field

end TauCeti.FrobeniusModuleCat

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.ExtendScalars
public import TauCeti.Algebra.Ring.Subring.EqLocus
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.NormInvariants

/-!
# Galois descent of difference cohomology

Let `M` be an invertible difference module over `(L, τ)` with Galois descent data
`D : GaloisDescentData G K (MulEquiv.refl G) M` relative to a ring extension `K → L`
and a compatible automorphism `σ` of `K`. The group acts on the kernel and cokernel of
`M.frobeniusSubOne` linearly over the
fixed subring `K^{σ = 1}` (`kerRep`, `cokerRep`).

* For actions commuting with Frobenius, the kernel of `(D.descend h).frobeniusSubOne`
  identifies with `(D.kerRep h).invariants`
  (`kerDescendEquiv`).
* For such commuting actions with finite `G` and `#G` invertible in `K^{σ = 1}`, averaging
  identifies the cokernel of `(D.descend h).frobeniusSubOne` with `(D.cokerRep h).invariants`
  (`cokerDescendEquiv`).
* Injectivity of `frobeniusSubOne` descends along any Galois descent data.
  When `G` is finite and `#G` is invertible in
  `K^{σ = 1}`, surjectivity descends as well.
* For a field extension `L/K` whose `G`-fixed field is `K` (`Algebra.IsInvariant K L G`)
  and whose coefficient action commutes with Frobenius, `kerExtendScalarsEquiv` and
  `cokerExtendScalarsEquiv` identify the kernel and cokernel of `M.frobeniusSubOne` with the
  `G`-invariants upstairs. Only the cokernel requires finite invertible group order.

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

section Operators

variable {σ : K →+* K}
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
  toLinearMap := ((ModuleCat.restrictScalars
    (RingHom.restrictEqLocusOfComm (algebraMap K L) h)).map
      (ModuleCat.ofHom (R := (τ : L →+* L).eqLocus (RingHom.id L)) M.frobeniusSubOne)).hom
  isIntertwining' := fun g ↦ LinearMap.ext fun m ↦ by
    -- The two restricted representations act on the original underlying carrier.
    erw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.restrictScalars_apply,
      Representation.restrictScalars_apply]
    exact (D.representation_frobeniusSubOne g m).symm

@[simp] theorem frobeniusSubOneIntertwiner_apply (v : M.carrier) :
    D.frobeniusSubOneIntertwiner h v = M.frobeniusSubOne v := (rfl)

/-- The induced `K^{σ = 1}`-linear action of `G` on `ker M.frobeniusSubOne`. -/
def kerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (RingHom.restrictEqLocusOfComm (algebraMap K L) h)).obj
        (ModuleCat.of _ (LinearMap.ker M.frobeniusSubOne))) :=
  -- The restricted intertwiner kills the same vectors as `M.frobeniusSubOne`. Its kernel
  -- subtype and inherited scalar action reduce to the kernel with scalars restricted.
  (D.frobeniusSubOneIntertwiner h).ker.toRepresentation

/-- On elements, `kerRep` applies `D.representation`. -/
@[simp]
theorem kerRep_apply_val (g : G) (v : LinearMap.ker M.frobeniusSubOne) :
    (D.kerRep h g v).val = D.representation g v.val :=
  ((D.frobeniusSubOneIntertwiner h).ker.coe_toRepresentation_apply g v).trans
    (Representation.restrictScalars_apply _ D.representation g v.val)

/-- The induced `K^{σ = 1}`-linear action of `G` on `M.carrier ⧸ range M.frobeniusSubOne`. -/
def cokerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (RingHom.restrictEqLocusOfComm (algebraMap K L) h)).obj
        (ModuleCat.of _ (M.carrier ⧸ LinearMap.range M.frobeniusSubOne))) :=
  -- Restricting the intertwiner's scalars leaves its image and the additive quotient
  -- unchanged. The inherited quotient action reduces to the original action restricted
  -- along the map of fixed rings.
  (D.frobeniusSubOneIntertwiner h).range.quotient

/-- On quotient classes, `cokerRep` applies `D.representation` to a representative. -/
@[simp]
theorem cokerRep_apply_mk (g : G) (v : M.carrier) :
    D.cokerRep h g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D.representation g v) :=
  ((D.frobeniusSubOneIntertwiner h).range.quotient_apply_mk g v).trans
    (congrArg Submodule.Quotient.mk (Representation.restrictScalars_apply _ _ _ _))

end Operators

variable {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- The descended difference operator is the restriction of the original one. -/
@[simp↓] theorem descend_frobeniusSubOne_val {γ : G ≃* G} (D : GaloisDescentData G K γ M)
    (w : (D.descend h).carrier) :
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
theorem descend_frobeniusSubOne_injective {γ : G ≃* G} (D : GaloisDescentData G K γ M)
    (hi : Function.Injective M.frobeniusSubOne) :
    Function.Injective (D.descend h).frobeniusSubOne := by
  intro x y he
  apply Subtype.ext
  exact hi (((D.descend_frobeniusSubOne_val h x).symm.trans
    (congrArg Subtype.val he)).trans (D.descend_frobeniusSubOne_val h y))

section Average

private def descendInvariants :
    (D.descend h).carrier ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)]
      (D.representation.restrictScalars ((σ : K →+* K).eqLocus (RingHom.id K))).invariants :=
  let C := (σ : K →+* K).eqLocus (RingHom.id K)
  LinearEquiv.ofEq (D.representation.invariants.restrictScalars C)
    (D.representation.restrictScalars C).invariants
    (Representation.invariants_restrictScalars C D.representation).symm

private def cokerDescendMap :
    (D.descend h).carrier →ₗ[(σ : K →+* K).eqLocus (RingHom.id K)] (D.cokerRep h).invariants :=
  (D.frobeniusSubOneIntertwiner h).range.mkQ.invariantsMap.comp (D.descendInvariants h).toLinearMap

private theorem cokerDescendMap_apply (v : (D.descend h).carrier) :
    D.cokerDescendMap h v =
      (D.frobeniusSubOneIntertwiner h).range.mkQ.invariantsMap (D.descendInvariants h v) :=
  rfl

private theorem cokerDescendMap_val (v : (D.descend h).carrier) :
    (D.cokerDescendMap h v).val = Submodule.Quotient.mk v.val := by
  rw [cokerDescendMap_apply]
  let Q := (D.frobeniusSubOneIntertwiner h).range.mkQ
  refine (Q.coe_invariantsMap_apply (D.descendInvariants h v)).trans ?_
  simp only [Q, Subrepresentation.coe_mkQ]
  -- Restricting scalars leaves the quotient representative unchanged.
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
    -- The inverse descent equivalence retains the underlying invariant vector.
    erw [← D.frobeniusSubOneIntertwiner_apply h w.val]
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
  rw [cokerDescendMap_apply, LinearEquiv.apply_symm_apply]
  exact (F.range.mkQ.coe_invariantsMap_apply x).trans he

/-- When `#G` is invertible in `K^{σ = 1}`, the cokernel of `frobeniusSubOne` on the descended
module identifies with the `G`-invariants of the upstairs cokernel. -/
def cokerDescendEquiv :
    ((D.descend h).carrier ⧸ LinearMap.range (D.descend h).frobeniusSubOne)
      ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)] (D.cokerRep h).invariants :=
  (LinearMap.exact_iff.mpr (D.range_eq_ker_cokerDescendMap h).symm).linearEquivOfSurjective
    (D.surjective_cokerDescendMap h)

/-- On quotient classes, `cokerDescendEquiv` takes the class of the underlying vector. -/
@[simp]
theorem cokerDescendEquiv_mk_val (v : (D.descend h).carrier) :
    (D.cokerDescendEquiv h (Submodule.Quotient.mk v)).val = Submodule.Quotient.mk v.val := by
  -- The quotient class is represented on the descended invariant subtype.
  erw [cokerDescendEquiv, Function.Exact.linearEquivOfSurjective_apply, Submodule.liftQ_apply]
  exact D.cokerDescendMap_val h v

/-- The inverse cokernel equivalence recovers the class of an invariant representative. -/
@[simp] theorem cokerDescendEquiv_symm_mk (v : (D.descend h).carrier)
    (hv : Submodule.Quotient.mk v.val ∈ (D.cokerRep h).invariants) :
    (D.cokerDescendEquiv h).symm ⟨Submodule.Quotient.mk v.val, hv⟩ =
      Submodule.Quotient.mk v :=
  (D.cokerDescendEquiv h).symm_apply_eq.mpr (Subtype.ext (D.cokerDescendEquiv_mk_val h v).symm)

/-- When `#G` is invertible in `K^{σ = 1}`, surjectivity of `frobeniusSubOne` descends along
Galois descent data. -/
theorem descend_frobeniusSubOne_surjective {γ : G ≃* G} (D : GaloisDescentData G K γ M)
    (hs : Function.Surjective M.frobeniusSubOne) :
    Function.Surjective (D.descend h).frobeniusSubOne := by
  intro v
  obtain ⟨x, hx⟩ := hs v.val
  let C := (σ : K →+* K).eqLocus (RingHom.id K)
  let xK : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier := x
  let y : (D.descend h).carrier := D.representation.normInvariants xK
  have hy : (D.representation.normInvariants xK).val = ∑ g : G, D.representation g xK := by
    simp only [Representation.coe_normInvariants_apply, Representation.norm, LinearMap.sum_apply]
  have he : (D.descend h).frobeniusSubOne y = (Fintype.card G : C) • v := by
    apply Subtype.ext
    rw [descend_frobeniusSubOne_val, Nat.cast_smul_eq_nsmul]
    -- The norm lands in the invariant subtype of the restricted carrier. Its underlying
    -- vector lies in the original carrier, where the difference operator is evaluated.
    change M.frobeniusSubOne (D.representation.normInvariants xK).val =
      Fintype.card G • (v.val : M.carrier)
    erw [hy, frobeniusSubOne_apply]
    -- The representation uses the restricted carrier, with the same underlying addition.
    erw [map_sum]
    have hsum : ∑ g : G, M.frobenius (D.representation g x) =
        ∑ g : G, (D.representation g (M.frobenius x) : M.carrier) :=
      Fintype.sum_equiv γ.toEquiv _ _ fun g ↦ (D.representation_frobenius g x).symm
    erw [hsum, ← Finset.sum_sub_distrib]
    have hterm (g : G) : (D.representation g (M.frobenius x) : M.carrier) -
        D.representation g x = v.val := by
      rw [frobeniusSubOne_apply] at hx
      exact ((D.representation g).map_sub _ _).symm.trans
        ((congrArg (D.representation g) hx).trans (v.property g))
    exact (Finset.sum_congr rfl (fun g _ ↦ hterm g)).trans (by
      rw [Finset.sum_const, Finset.card_univ])
  refine ⟨⅟(Fintype.card G : C) • y, ?_⟩
  rw [LinearMap.map_smul, he, invOf_smul_smul]

end Average

end CommRing

end GaloisDescentData

open GaloisDescentData

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L]
  [SMulCommClass G K L] [Algebra.IsInvariant K L G]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))
  (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a))

/-- When `K` is the `G`-fixed field of `L`, the kernel of `M.frobeniusSubOne` identifies with the
`G`-invariants of the kernel on the scalar extension of `M`. -/
def kerExtendScalarsEquiv :
    LinearMap.ker M.frobeniusSubOne ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)]
      ((ofExtendScalars G (MulEquiv.refl G) h M hτ).kerRep h).invariants :=
  (kerEquivOfIso (descendOfExtendScalarsIso G (MulEquiv.refl G) h M hτ)).trans
    ((ofExtendScalars G (MulEquiv.refl G) h M hτ).kerDescendEquiv h)

/-- Evaluating `kerExtendScalarsEquiv` maps `v` to `1 ⊗ₜ v`. -/
@[simp]
theorem kerExtendScalarsEquiv_apply_val_val (v : LinearMap.ker M.frobeniusSubOne) :
    (kerExtendScalarsEquiv G h M hτ v).val.val = (1 : L) ⊗ₜ[K,algebraMap K L] v.val := by
  rw [kerExtendScalarsEquiv, LinearEquiv.trans_apply, kerDescendEquiv_apply_val_val,
    kerEquivOfIso_apply_val,
    descendOfExtendScalarsIso_hom_val G (MulEquiv.refl G) h M hτ]

/-- On invariant vectors of the form `1 ⊗ₜ m`, the inverse recovers the original vector. -/
@[simp] theorem kerExtendScalarsEquiv_symm_one_tmul
    (m : LinearMap.ker M.frobeniusSubOne) (hk) (hi) :
    (kerExtendScalarsEquiv G h M hτ).symm
      ⟨⟨(1 : L) ⊗ₜ[K,algebraMap K L] m.val, hk⟩, hi⟩ = m :=
  (LinearEquiv.symm_apply_eq _).mpr
    (Subtype.ext (Subtype.ext (kerExtendScalarsEquiv_apply_val_val G h M hτ m).symm))

/-- When `K` is the `G`-fixed field of `L` and `G` is finite with order invertible in
`K^{σ = 1}`, the cokernel of `M.frobeniusSubOne` identifies with the `G`-invariants of the
cokernel on the scalar extension of `M`. -/
def cokerExtendScalarsEquiv [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))] :
    (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)]
      ((ofExtendScalars G (MulEquiv.refl G) h M hτ).cokerRep h).invariants :=
  (cokerEquivOfIso (descendOfExtendScalarsIso G (MulEquiv.refl G) h M hτ)).trans
    ((ofExtendScalars G (MulEquiv.refl G) h M hτ).cokerDescendEquiv h)

/-- On quotient classes, `cokerExtendScalarsEquiv` takes the class of `1 ⊗ₜ m`. -/
@[simp]
theorem cokerExtendScalarsEquiv_mk_val [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))] (m : M.carrier) :
    (cokerExtendScalarsEquiv G h M hτ (Submodule.Quotient.mk m)).val =
      Submodule.Quotient.mk (p := LinearMap.range
        ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne)
        ((1 : L) ⊗ₜ[K,algebraMap K L] m) := by
  rw [cokerExtendScalarsEquiv, LinearEquiv.trans_apply, cokerEquivOfIso_mk,
    cokerDescendEquiv_mk_val,
    descendOfExtendScalarsIso_hom_val G (MulEquiv.refl G) h M hτ]
  -- The invariant subtype projects to the same quotient class of the pure tensor.
  rfl

/-- The inverse sends the class of a base-changed vector back to its original class. -/
@[simp] theorem cokerExtendScalarsEquiv_symm_mk_one_tmul [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]
    (m : M.carrier) (hi) :
    (cokerExtendScalarsEquiv G h M hτ).symm
      ⟨Submodule.Quotient.mk (p := LinearMap.range
        ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne)
        ((1 : L) ⊗ₜ[K,algebraMap K L] m), hi⟩ = Submodule.Quotient.mk m :=
  (LinearEquiv.symm_apply_eq _).mpr
    (Subtype.ext (cokerExtendScalarsEquiv_mk_val G h M hτ m).symm)

/-- Surjectivity of `frobeniusSubOne` descends from scalar extension to `L` when `K` is the fixed
field of a finite group `G`, Frobenius intertwines the action on `L` through the group automorphism
`γ`, and `#G` is invertible in `K^{σ = 1}`. -/
theorem frobeniusSubOne_surjective_of_extendScalars [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]
    (γ : G ≃* G) (hτγ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a))
    (hs : Function.Surjective ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne) :
    Function.Surjective M.frobeniusSubOne :=
  (frobeniusSubOne_surjective_iff_of_iso (descendOfExtendScalarsIso G γ h M hτγ)).mpr
    ((ofExtendScalars G γ h M hτγ).descend_frobeniusSubOne_surjective h hs)

end Field

end TauCeti.FrobeniusModuleCat

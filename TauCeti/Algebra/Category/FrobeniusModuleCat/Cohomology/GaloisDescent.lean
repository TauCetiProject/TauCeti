/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.ExtendScalars
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.ExtendScalars
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.Ring.EqLocus
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RepresentationTheory.Invariants

/-!
# Galois descent of difference cohomology

Let `M` be an invertible difference module over `(L, τ)` with Galois descent data
`D : GaloisDescentData G K M` relative to a ring extension `K → L` and a compatible automorphism
`σ` of `K`. The group `G` acts on the kernel and cokernel of `M.frobeniusSubOne` linearly over the
fixed subring `K^{σ = 1}` (`kerRep`, `cokerRep`).

* The kernel of `(D.descend h).frobeniusSubOne` identifies with `(D.kerRep h).invariants`
  (`kerDescendEquiv`).
* When `G` is finite and `#G` is invertible in `K^{σ = 1}`, Reynolds averaging identifies the
  cokernel of `(D.descend h).frobeniusSubOne` with `(D.cokerRep h).invariants`
  (`cokerDescendEquiv`).
* Injectivity of `frobeniusSubOne` descends along any Galois descent data and along scalar
  extension to any field extension with compatible automorphisms; when `G` is finite and `#G` is invertible in
  `K^{σ = 1}`, surjectivity and bijectivity descend as well, and `kerExtendScalarsEquiv` and
  `cokerExtendScalarsEquiv` identify the kernel and cokernel of `M.frobeniusSubOne` with the
  `G`-invariants upstairs.

-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (e : R ≃+* S) (h : (e : R →+* S).comp σ = τ.comp (e : R →+* S)) (M : FrobeniusModuleCat σ)

/-- `extendScalarsRingEquivCarrier` intertwines `frobeniusSubOne`. -/
theorem extendScalarsRingEquivCarrier_frobeniusSubOne (m : M.carrier) :
    ModuleCat.extendScalarsRingEquivCarrier e M.carrier (M.frobeniusSubOne m) =
      ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne
        (ModuleCat.extendScalarsRingEquivCarrier e M.carrier m) := by
  let _ := (e : R →+* S).toAlgebra
  let tm : ((extendScalars (e : R →+* S) h).obj M).carrier := (1 : S) ⊗ₜ[R,(e : R →+* S)] m
  have h1 : M.frobeniusSubOne m = M.frobenius m - m := frobeniusSubOne_apply M m
  have h2 : ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne tm =
      ((extendScalars (e : R →+* S) h).obj M).frobenius tm - tm :=
    frobeniusSubOne_apply ((extendScalars (e : R →+* S) h).obj M) tm
  rw [ModuleCat.extendScalarsRingEquivCarrier_apply,
    ModuleCat.extendScalarsRingEquivCarrier_apply, h1]
  -- Scalar extension has the tensor product as its underlying module.
  change (1 : S) ⊗ₜ[R,(e : R →+* S)] (M.frobenius m - m) =
    ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne tm
  rw [h2, TensorProduct.tmul_sub]
  exact congrArg (· - tm)
    ((extendScalars_frobenius_tmul (e : R →+* S) h M 1 m).trans (by rw [map_one])).symm

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects injectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_injective_extendScalars_iff_of_ringEquiv :
    Function.Injective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Injective M.frobeniusSubOne := by
  let φ := ModuleCat.extendScalarsRingEquivCarrier e M.carrier
  refine ⟨fun hi x₁ x₂ hx ↦ φ.injective (hi ?_), fun hi x₁ x₂ hx ↦ ?_⟩
  · rw [← extendScalarsRingEquivCarrier_frobeniusSubOne e h M,
      ← extendScalarsRingEquivCarrier_frobeniusSubOne e h M]
    exact congrArg φ hx
  · obtain ⟨y₁, rfl⟩ := φ.surjective x₁; obtain ⟨y₂, rfl⟩ := φ.surjective x₂
    exact congrArg φ (hi (φ.injective (by
      rwa [extendScalarsRingEquivCarrier_frobeniusSubOne e h M,
        extendScalarsRingEquivCarrier_frobeniusSubOne e h M])))

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects surjectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_surjective_extendScalars_iff_of_ringEquiv :
    Function.Surjective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Surjective M.frobeniusSubOne := by
  let φ := ModuleCat.extendScalarsRingEquivCarrier e M.carrier
  refine ⟨fun hs y ↦ ?_, fun hs y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hs (φ y)
    exact ⟨φ.symm x, φ.injective (by
      rw [extendScalarsRingEquivCarrier_frobeniusSubOne e h M]
      exact (congrArg ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne
        (φ.apply_symm_apply x)).trans hx)⟩
  · obtain ⟨x, hx⟩ := hs (φ.symm y)
    exact ⟨φ x, by
      rw [← extendScalarsRingEquivCarrier_frobeniusSubOne e h M, hx]
      exact φ.apply_symm_apply y⟩

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects bijectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_bijective_extendScalars_iff_of_ringEquiv :
    Function.Bijective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Bijective M.frobeniusSubOne :=
  and_congr (frobeniusSubOne_injective_extendScalars_iff_of_ringEquiv e h M)
    (frobeniusSubOne_surjective_extendScalars_iff_of_ringEquiv e h M)

end RingEquiv

namespace GaloisDescentData

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  {M : FrobeniusModuleCat (τ : L →+* L)} (D : GaloisDescentData G K M)
  {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- The restriction of `D.representation` to scalars in the fixed subring `K^{σ = 1}`. -/
def fixedRingRep (σ : K ≃+* K) :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G ((ModuleCat.restrictScalars
      ((algebraMap K L).comp ((σ : K →+* K).eqLocus (RingHom.id K)).subtype)).obj M.carrier) where
  toFun g := (D.representation g).restrictScalars ((σ : K →+* K).eqLocus (RingHom.id K))
  map_one' := LinearMap.ext fun v ↦ DFunLike.congr_fun (map_one D.representation) v
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ DFunLike.congr_fun (map_mul D.representation g₁ g₂) v

/-- Restricting scalars does not change the action on vectors. -/
@[simp] theorem fixedRingRep_apply (σ : K ≃+* K) (g : G) (v : M.carrier) :
    D.fixedRingRep σ g v = D.representation g v := (rfl)

/-- The group action on the descent data commutes with `frobeniusSubOne`. -/
theorem representation_frobeniusSubOne (g : G) (v : M.carrier) :
    D.representation g (M.frobeniusSubOne v) = M.frobeniusSubOne (D.representation g v) := by
  have h1 : M.frobeniusSubOne v = M.frobenius v - v := frobeniusSubOne_apply M v
  rw [h1, frobeniusSubOne_apply M (D.representation g v)]
  exact ((D.representation g).map_sub _ _).trans
    (congrArg (fun x : M.carrier ↦ x - (show M.carrier from D.representation g v))
      (D.commute_frobenius g v))

/-- The induced `K^{σ = 1}`-linear action of `G` on `ker M.frobeniusSubOne`. -/
def kerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (RingHom.restrictEqLocusOfComm (algebraMap K L) h)).obj
        (ModuleCat.of _ (LinearMap.ker M.frobeniusSubOne))) := by
  let _ := (RingHom.restrictEqLocusOfComm (algebraMap K L) h).toAlgebra
  exact
  (D.fixedRingRep σ).subrepresentation
    ((LinearMap.ker M.frobeniusSubOne).restrictScalars _) fun g v hv ↦ by
      exact LinearMap.mem_ker.mpr ((D.representation_frobeniusSubOne g v).symm.trans
        ((congrArg (D.representation g) (LinearMap.mem_ker.mp hv)).trans (map_zero _)))

/-- On elements, `kerRep` applies `D.representation`. -/
@[simp]
theorem kerRep_apply_val (g : G) (v : LinearMap.ker M.frobeniusSubOne) :
    (D.kerRep h g v).val = D.representation g v.val := (rfl)

/-- The induced `K^{σ = 1}`-linear action of `G` on `M.carrier ⧸ range M.frobeniusSubOne`. -/
def cokerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (RingHom.restrictEqLocusOfComm (algebraMap K L) h)).obj
        (ModuleCat.of _ (M.carrier ⧸ LinearMap.range M.frobeniusSubOne))) := by
  let _ := (RingHom.restrictEqLocusOfComm (algebraMap K L) h).toAlgebra
  exact
  (D.fixedRingRep σ).quotient
    ((LinearMap.range M.frobeniusSubOne).restrictScalars _) fun g _ ⟨x, hx⟩ ↦
      ⟨D.representation g x, (D.representation_frobeniusSubOne g x).symm.trans
        (congrArg (D.representation g) hx)⟩

/-- On quotient classes, `cokerRep` applies `D.representation` to a representative. -/
@[simp]
theorem cokerRep_apply_mk (g : G) (v : M.carrier) :
    D.cokerRep h g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D.representation g v) :=
  (rfl)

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
      fun g ↦ Subtype.ext (v'.property g)⟩
  invFun w :=
    let w' : LinearMap.ker M.frobeniusSubOne := w.val
    let wd : (D.descend h).carrier := ⟨w'.val, fun g ↦ congrArg Subtype.val (w.property g)⟩
    ⟨wd, LinearMap.mem_ker.mpr <| Subtype.ext <| by
      have h0 : M.frobeniusSubOne w'.val = 0 := LinearMap.mem_ker.mp w'.property
      exact (D.descend_frobeniusSubOne_val h wd).trans h0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `kerDescendEquiv` preserves the underlying vector in `M.carrier`. -/
@[simp]
theorem kerDescendEquiv_apply_val (v : LinearMap.ker (D.descend h).frobeniusSubOne) :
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

variable [Fintype G] [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]

private def cokerDescendMap :
    (D.descend h).carrier →ₗ[(σ : K →+* K).eqLocus (RingHom.id K)] (D.cokerRep h).invariants where
  toFun v := ⟨Submodule.Quotient.mk v.val, fun g ↦
    (D.cokerRep_apply_mk h g v.val).trans (congrArg Submodule.Quotient.mk (v.property g))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem range_eq_ker_cokerDescendMap :
    LinearMap.range (D.descend h).frobeniusSubOne = LinearMap.ker (D.cokerDescendMap h) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr
      ⟨w.val, (D.descend_frobeniusSubOne_val h w).symm⟩)
  · intro hv
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hv)
    let avg : M.carrier := (D.fixedRingRep σ).averageMap x
    let w : (D.descend h).carrier := ⟨avg, (D.fixedRingRep σ).averageMap_invariant x⟩
    refine ⟨w, Subtype.ext ?_⟩
    rw [D.descend_frobeniusSubOne_val h w]
    change M.frobeniusSubOne avg = v.val
    let F : Representation.IntertwiningMap (D.fixedRingRep σ) (D.fixedRingRep σ) :=
      { toLinearMap :=
          { toFun := M.frobeniusSubOne
            map_add' := map_add _
            map_smul' := fun c ↦ M.frobeniusSubOne.map_smul
              (RingHom.restrictEqLocusOfComm (algebraMap K L) h c) }
        isIntertwining' := fun g ↦ LinearMap.ext fun m ↦
          (D.representation_frobeniusSubOne g m).symm }
    have hFx : F x = v.val := hx
    exact (F.map_averageMap x).trans <| by
      rw [hFx]
      exact (D.fixedRingRep σ).averageMap_id _ v.property

private theorem surjective_cokerDescendMap : Function.Surjective (D.cokerDescendMap h) := by
  rintro ⟨q, hq⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range M.frobeniusSubOne) q
  let Q : Representation.IntertwiningMap (D.fixedRingRep σ) (D.cokerRep h) :=
    { toLinearMap :=
        { toFun := Submodule.Quotient.mk
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ (D.cokerRep_apply_mk h g v).symm }
  exact ⟨⟨_, (D.fixedRingRep σ).averageMap_invariant y⟩,
    Subtype.ext ((Q.map_averageMap y).trans ((D.cokerRep h).averageMap_id _ hq))⟩

/-- When `#G` is invertible in `K^{σ = 1}`, the cokernel of `frobeniusSubOne` on the descended
module identifies with the `G`-invariants of the upstairs cokernel. -/
def cokerDescendEquiv :
    ((D.descend h).carrier ⧸ LinearMap.range (D.descend h).frobeniusSubOne)
      ≃ₗ[(σ : K →+* K).eqLocus (RingHom.id K)] (D.cokerRep h).invariants :=
  (Submodule.quotEquivOfEq _ _ (D.range_eq_ker_cokerDescendMap h)).trans
    ((D.cokerDescendMap h).quotKerEquivOfSurjective (D.surjective_cokerDescendMap h))

/-- On quotient classes, `cokerDescendEquiv` takes the class of the underlying vector. -/
@[simp]
theorem cokerDescendEquiv_mk (v : (D.descend h).carrier) :
    (D.cokerDescendEquiv h (Submodule.Quotient.mk v)).val = Submodule.Quotient.mk v.val := (rfl)

/-- The inverse cokernel equivalence recovers the class of an invariant representative. -/
@[simp] theorem cokerDescendEquiv_symm_mk (v : (D.descend h).carrier)
    (hv : Submodule.Quotient.mk v.val ∈ (D.cokerRep h).invariants) :
    (D.cokerDescendEquiv h).symm ⟨Submodule.Quotient.mk v.val, hv⟩ =
      Submodule.Quotient.mk v :=
  (D.cokerDescendEquiv h).symm_apply_eq.mpr (Subtype.ext (D.cokerDescendEquiv_mk h v).symm)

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

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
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
theorem kerExtendScalarsEquiv_apply_val (v : LinearMap.ker M.frobeniusSubOne) :
    (kerExtendScalarsEquiv G h M hτ v).val.val = (1 : L) ⊗ₜ[K,algebraMap K L] v.val := by
  rw [kerExtendScalarsEquiv, LinearEquiv.trans_apply, kerDescendEquiv_apply_val,
    kerEquivOfIso_apply_val, descendOfExtendScalarsIso_hom_val]

/-- On invariant vectors of the form `1 ⊗ₜ m`, the inverse recovers the original vector. -/
@[simp] theorem kerExtendScalarsEquiv_symm_apply
    (m : LinearMap.ker M.frobeniusSubOne) (hk) (hi) :
    (kerExtendScalarsEquiv G h M hτ).symm
      ⟨⟨(1 : L) ⊗ₜ[K,algebraMap K L] m.val, hk⟩, hi⟩ = m :=
  (LinearEquiv.symm_apply_eq _).mpr
    (Subtype.ext (Subtype.ext (kerExtendScalarsEquiv_apply_val G h M hτ m).symm))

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
theorem cokerExtendScalarsEquiv_mk [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))] (m : M.carrier) :
    (cokerExtendScalarsEquiv G h M hτ (Submodule.Quotient.mk m)).val =
      Submodule.Quotient.mk (p := LinearMap.range
        ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne)
        ((1 : L) ⊗ₜ[K,algebraMap K L] m) := by
  rw [cokerExtendScalarsEquiv, LinearEquiv.trans_apply, cokerEquivOfIso_mk,
    cokerDescendEquiv_mk, descendOfExtendScalarsIso_hom_val]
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
    (Subtype.ext (cokerExtendScalarsEquiv_mk G h M hτ m).symm)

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

end GaloisDescentData

end TauCeti.FrobeniusModuleCat

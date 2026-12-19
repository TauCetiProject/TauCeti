/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.ExtendScalars
public import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Invariants

/-!
# Galois descent and isomorphism transport of difference cohomology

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
  extension to any Galois field extension; when `G` is finite and `#G` is invertible in
  `K^{σ = 1}`, surjectivity and bijectivity descend as well, and `kerExtendScalarsEquiv` and
  `cokerExtendScalarsEquiv` identify the kernel and cokernel of `M.frobeniusSubOne` with the
  `G`-invariants upstairs.

The file also records the transport of `ker`, `coker`, and bijectivity of `frobeniusSubOne`
under horizontal isomorphisms and under scalar extension along an intertwining `RingEquiv`.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section FixedRing

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- Restrict an intertwining ring homomorphism `f : R →+* S` to the fixed subrings
`R^{σ = 1} →+* S^{τ = 1}`. -/
def fixedRingMap (f : R →+* S) (h : f.comp σ = τ.comp f) :
    σ.eqLocus (RingHom.id R) →+* τ.eqLocus (RingHom.id S) where
  toFun a := ⟨f a.val, (RingHom.congr_fun h a.val).symm.trans (congrArg f a.property)⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a.val b.val)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.val b.val)

/-- Coercion of `fixedRingMap f h a` is `f a.val`. -/
@[simp]
theorem coe_fixedRingMap (f : R →+* S) (h : f.comp σ = τ.comp f)
    (a : σ.eqLocus (RingHom.id R)) :
    (fixedRingMap f h a : S) = f a.val := (rfl)

/-- A horizontal isomorphism induces a linear equivalence between the kernels of
`frobeniusSubOne`. -/
def kerEquivOfIso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    LinearMap.ker M.frobeniusSubOne ≃ₗ[σ.eqLocus (RingHom.id R)]
      LinearMap.ker N.frobeniusSubOne where
  toFun x := ⟨e.hom.hom.f x.val, by
    rw [LinearMap.mem_ker, frobeniusSubOne_apply, ← map_frobenius e.hom, ← map_sub,
      ← frobeniusSubOne_apply, LinearMap.mem_ker.mp x.property, map_zero]⟩
  invFun y := ⟨e.inv.hom.f y.val, by
    rw [LinearMap.mem_ker, frobeniusSubOne_apply, ← map_frobenius e.inv, ← map_sub,
      ← frobeniusSubOne_apply, LinearMap.mem_ker.mp y.property, map_zero]⟩
  left_inv x := Subtype.ext (congrArg (fun f : M ⟶ M ↦ f.hom.f x.val) e.hom_inv_id)
  right_inv y := Subtype.ext (congrArg (fun f : N ⟶ N ↦ f.hom.f y.val) e.inv_hom_id)
  map_add' x y := Subtype.ext (e.hom.hom.f.hom.map_add x.val y.val)
  map_smul' c x := Subtype.ext (e.hom.hom.f.hom.map_smul (c : R) x.val)

/-- Evaluating `kerEquivOfIso e` applies `e.hom.hom.f` to the underlying vector. -/
@[simp]
theorem kerEquivOfIso_apply_val {M N : FrobeniusModuleCat σ} (e : M ≅ N)
    (x : LinearMap.ker M.frobeniusSubOne) :
    (kerEquivOfIso e x).val = e.hom.hom.f x.val := (rfl)

/-- A horizontal isomorphism induces a linear equivalence between the cokernels of
`frobeniusSubOne`. -/
def cokerEquivOfIso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) ≃ₗ[σ.eqLocus (RingHom.id R)]
      (N.carrier ⧸ LinearMap.range N.frobeniusSubOne) :=
  Submodule.Quotient.equiv _ _
    (((forget σ).mapIso e).toLinearEquiv.restrictScalars (σ.eqLocus (RingHom.id R))) <| by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e.hom.hom.f x, by
        rw [frobeniusSubOne_apply, ← map_frobenius e.hom, ← map_sub, ← frobeniusSubOne_apply]
        rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨M.frobeniusSubOne (e.inv.hom.f z), ⟨_, rfl⟩, by
        have hinv : e.hom.hom.f (e.inv.hom.f z) = z :=
          congrArg (fun f : N ⟶ N ↦ f.hom.f z) e.inv_hom_id
        change e.hom.hom.f (M.frobeniusSubOne (e.inv.hom.f z)) = N.frobeniusSubOne z
        rw [frobeniusSubOne_apply, frobeniusSubOne_apply, map_sub, map_frobenius e.hom, hinv]⟩

/-- On quotient classes, `cokerEquivOfIso e` applies `e.hom.hom.f` to a representative. -/
@[simp]
theorem cokerEquivOfIso_mk {M N : FrobeniusModuleCat σ} (e : M ≅ N) (x : M.carrier) :
    cokerEquivOfIso e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e.hom.hom.f x) := (rfl)

/-- Injectivity of `frobeniusSubOne` is preserved by horizontal isomorphisms. -/
theorem frobeniusSubOne_injective_iff_of_iso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    Function.Injective M.frobeniusSubOne ↔ Function.Injective N.frobeniusSubOne := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (kerEquivOfIso e).toEquiv.subsingleton_congr

/-- Surjectivity of `frobeniusSubOne` is preserved by horizontal isomorphisms. -/
theorem frobeniusSubOne_surjective_iff_of_iso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    Function.Surjective M.frobeniusSubOne ↔ Function.Surjective N.frobeniusSubOne := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  exact (cokerEquivOfIso e).toEquiv.subsingleton_congr

/-- Bijectivity of `frobeniusSubOne` is preserved by horizontal isomorphisms. -/
theorem frobeniusSubOne_bijective_iff_of_iso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    Function.Bijective M.frobeniusSubOne ↔ Function.Bijective N.frobeniusSubOne :=
  and_congr (frobeniusSubOne_injective_iff_of_iso e) (frobeniusSubOne_surjective_iff_of_iso e)

end FixedRing

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (e : R ≃+* S) (h : (e : R →+* S).comp σ = τ.comp (e : R →+* S)) (M : FrobeniusModuleCat σ)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- For an intertwining ring isomorphism `e : R ≃+* S`, the carrier of
`(extendScalars e h).obj M` identifies `e`-semilinearly with `M.carrier`. -/
def extendScalarsRingEquivCarrier :
    M.carrier ≃ₛₗ[(e : R →+* S)] ((extendScalars (e : R →+* S) h).obj M).carrier :=
  let _ := (e : R →+* S).toAlgebra
  let invMap : (S ⊗[R] M.carrier) →ₗ[R] M.carrier :=
    TensorProduct.lift
      { toFun := fun s ↦ e.symm s • LinearMap.id
        map_add' := fun s₁ s₂ ↦ LinearMap.ext fun m ↦ by
          change (e.symm (s₁ + s₂)) • m = e.symm s₁ • m + e.symm s₂ • m
          rw [map_add, add_smul]
        map_smul' := fun r s ↦ LinearMap.ext fun m ↦ by
          rw [RingHom.id_apply]
          change e.symm (e r * s) • m = r • (e.symm s • m)
          rw [map_mul, e.symm_apply_apply, mul_smul] }
  { toFun := fun m ↦ (1 : S) ⊗ₜ[R,(e : R →+* S)] m
    invFun := invMap
    left_inv := fun m ↦ by change e.symm 1 • m = m; rw [map_one, one_smul]
    right_inv := fun (x : S ⊗[R] M.carrier) ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul s m =>
        change (1 : S) ⊗ₜ[R,(e : R →+* S)] (e.symm s • m) = s ⊗ₜ[R,(e : R →+* S)] m
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
          RingHom.algebraMap_toAlgebra, mul_one]
        exact congrArg (· ⊗ₜ[R,(e : R →+* S)] m) (e.apply_symm_apply s)
      | add x y hx hy =>
        change (1 : S) ⊗ₜ[R,(e : R →+* S)] (invMap (x + y)) = x + y
        rw [map_add, TensorProduct.tmul_add]; exact congrArg₂ (· + ·) hx hy
    map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add (1 : S) m₁ m₂
    map_smul' := fun r m ↦ by
      change (1 : S) ⊗ₜ[R,(e : R →+* S)] (r • m) = e r • ((1 : S) ⊗ₜ[R,(e : R →+* S)] m)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        RingHom.algebraMap_toAlgebra, mul_one]
      exact ((TensorProduct.smul_tmul' (e r) (1 : S) m).trans
        (by rw [smul_eq_mul, mul_one]; rfl)).symm }

/-- `extendScalarsRingEquivCarrier` sends `m` to `1 ⊗ₜ m`. -/
@[simp]
theorem extendScalarsRingEquivCarrier_apply (m : M.carrier) :
    extendScalarsRingEquivCarrier e h M m = (1 : S) ⊗ₜ[R,(e : R →+* S)] m := (rfl)

/-- `extendScalarsRingEquivCarrier` intertwines `frobeniusSubOne`. -/
theorem extendScalarsRingEquivCarrier_frobeniusSubOne (m : M.carrier) :
    extendScalarsRingEquivCarrier e h M (M.frobeniusSubOne m) =
      ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne
        (extendScalarsRingEquivCarrier e h M m) := by
  let _ := (e : R →+* S).toAlgebra
  let tm : ((extendScalars (e : R →+* S) h).obj M).carrier := (1 : S) ⊗ₜ[R,(e : R →+* S)] m
  have h1 : M.frobeniusSubOne m = M.frobenius m - m := frobeniusSubOne_apply M m
  have h2 : ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne tm =
      ((extendScalars (e : R →+* S) h).obj M).frobenius tm - tm :=
    frobeniusSubOne_apply ((extendScalars (e : R →+* S) h).obj M) tm
  rw [extendScalarsRingEquivCarrier_apply, extendScalarsRingEquivCarrier_apply, h1]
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
  let φ := extendScalarsRingEquivCarrier e h M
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
  let φ := extendScalarsRingEquivCarrier e h M
  refine ⟨fun hs y ↦ ?_, fun hs y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hs (φ y)
    exact ⟨φ.symm x, φ.injective (by
      rw [extendScalarsRingEquivCarrier_frobeniusSubOne e h M, φ.apply_symm_apply, hx])⟩
  · obtain ⟨x, hx⟩ := hs (φ.symm y)
    exact ⟨φ x, by
      rw [← extendScalarsRingEquivCarrier_frobeniusSubOne e h M, hx, φ.apply_symm_apply]⟩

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

private abbrev repApp (g : G) (v : M.carrier) : M.carrier := D.representation g v

private theorem representation_frobeniusSubOne (g : G) (v : M.carrier) :
    D.repApp g (M.frobeniusSubOne v) = M.frobeniusSubOne (D.repApp g v) := by
  have h1 : M.frobeniusSubOne v = M.frobenius v - v := frobeniusSubOne_apply M v
  have h2 : M.frobeniusSubOne (D.repApp g v) = M.frobenius (D.repApp g v) - D.repApp g v :=
    frobeniusSubOne_apply M (D.repApp g v)
  have hsub : D.repApp g (M.frobenius v - v) = D.repApp g (M.frobenius v) - D.repApp g v :=
    (D.representation g).map_sub (M.frobenius v) v
  have hF : D.repApp g (M.frobenius v) = M.frobenius (D.repApp g v) :=
    D.commute_frobenius g v
  rw [h1, hsub, hF, ← h2]

/-- The induced `K^{σ = 1}`-linear action of `G` on `ker M.frobeniusSubOne`. -/
def kerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (fixedRingMap (algebraMap K L) h)).obj
        (ModuleCat.of _ (LinearMap.ker M.frobeniusSubOne))) where
  toFun g :=
    { toFun := fun v ↦
        let v' : LinearMap.ker M.frobeniusSubOne := v
        let w : M.carrier := v'.val
        ⟨D.representation g w, LinearMap.mem_ker.mpr <| by
          have hcomm := D.representation_frobeniusSubOne g w
          exact hcomm.symm.trans (by
            rw [LinearMap.mem_ker.mp v'.property]
            exact (D.representation g).map_zero)⟩
      map_add' := fun x y ↦ by
        let x' : LinearMap.ker M.frobeniusSubOne := x
        let y' : LinearMap.ker M.frobeniusSubOne := y
        exact Subtype.ext ((D.representation g).map_add x'.val y'.val)
      map_smul' := fun c x ↦ by
        let x' : LinearMap.ker M.frobeniusSubOne := x
        rw [RingHom.id_apply]
        exact Subtype.ext ((D.fixedRingRep σ g).map_smul c x'.val) }
  map_one' := LinearMap.ext fun v ↦ by
    let v' : LinearMap.ker M.frobeniusSubOne := v
    exact Subtype.ext (DFunLike.congr_fun (map_one D.representation) v'.val)
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
    let v' : LinearMap.ker M.frobeniusSubOne := v
    exact Subtype.ext (DFunLike.congr_fun (map_mul D.representation g₁ g₂) v'.val)

/-- On elements, `kerRep` applies `D.representation`. -/
@[simp]
theorem kerRep_apply_val (g : G) (v : LinearMap.ker M.frobeniusSubOne) :
    (D.kerRep h g v).val = D.representation g v.val := (rfl)

/-- The induced `K^{σ = 1}`-linear action of `G` on `M.carrier ⧸ range M.frobeniusSubOne`. -/
def cokerRep :
    Representation ((σ : K →+* K).eqLocus (RingHom.id K)) G
      ((ModuleCat.restrictScalars (fixedRingMap (algebraMap K L) h)).obj
        (ModuleCat.of _ (M.carrier ⧸ LinearMap.range M.frobeniusSubOne))) where
  toFun g :=
    let qadd : (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) →+
        (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) :=
      QuotientAddGroup.lift (LinearMap.range M.frobeniusSubOne).toAddSubgroup
        ((Submodule.mkQ (LinearMap.range M.frobeniusSubOne)).toAddMonoidHom.comp
          (D.representation g).toAddMonoidHom)
        fun _ ⟨x, hx⟩ ↦ (Submodule.Quotient.mk_eq_zero _).mpr
          ⟨D.representation g x, (D.representation_frobeniusSubOne g x).symm.trans
            (congrArg (D.representation g) hx)⟩
    { toFun := qadd
      map_add' := qadd.map_add
      map_smul' := fun c q ↦ by
        rw [RingHom.id_apply]
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range M.frobeniusSubOne) q
        exact congrArg Submodule.Quotient.mk ((D.fixedRingRep σ g).map_smul c v) }
  map_one' := LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range M.frobeniusSubOne) q
    exact congrArg Submodule.Quotient.mk (DFunLike.congr_fun (map_one D.representation) v)
  map_mul' g₁ g₂ := LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range M.frobeniusSubOne) q
    exact congrArg Submodule.Quotient.mk (DFunLike.congr_fun (map_mul D.representation g₁ g₂) v)

/-- On quotient classes, `cokerRep` applies `D.representation` to a representative. -/
@[simp]
theorem cokerRep_apply_mk (g : G) (v : M.carrier) :
    D.cokerRep h g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D.representation g v) :=
  (rfl)

private theorem descend_frobeniusSubOne_val (w : (D.descend h).carrier) :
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

/-- Injectivity of `frobeniusSubOne` descends along any Galois descent data. -/
theorem frobeniusSubOne_injective_descend (hi : Function.Injective M.frobeniusSubOne) :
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
    let invC : (σ : K →+* K).eqLocus (RingHom.id K) :=
      ⅟(Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))
    let gx (g : G) : M.carrier := D.representation g x
    have havg : avg = algebraMap K L invC.val • ∑ g : G, gx g :=
      Representation.averageMap_apply (D.fixedRingRep σ) x
    have hsm : M.frobeniusSubOne (algebraMap K L invC.val • ∑ g : G, gx g) =
        fixedRingMap (algebraMap K L) h invC • M.frobeniusSubOne (∑ g : G, gx g) :=
      M.frobeniusSubOne.map_smul (fixedRingMap (algebraMap K L) h invC) (∑ g : G, gx g)
    rw [havg, hsm, map_sum]
    have hsum1 : ∑ g : G, M.frobeniusSubOne (gx g) =
        ∑ g : G, D.repApp g (M.frobeniusSubOne x) :=
      Finset.sum_congr rfl fun g _ ↦ (D.representation_frobeniusSubOne g x).symm
    let mv : M.carrier := v.val
    have hsum2 : ∑ g : G, D.repApp g (M.frobeniusSubOne x) = ∑ _g : G, mv :=
      Finset.sum_congr rfl fun g _ ↦ by rw [hx]; exact v.property g
    rw [hsum1, hsum2, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul L, Subring.smul_def, coe_fixedRingMap, smul_smul,
      ← map_natCast (algebraMap K L), ← map_mul (algebraMap K L)]
    have h1 : invC.val * (Fintype.card G : K) = 1 :=
      congrArg Subtype.val (invOf_mul_self (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K)))
    rw [h1, map_one, one_smul]

private theorem surjective_cokerDescendMap : Function.Surjective (D.cokerDescendMap h) := by
  rintro ⟨q, hq⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range M.frobeniusSubOne) q
  let avg : M.carrier := (D.fixedRingRep σ).averageMap y
  refine ⟨⟨avg, (D.fixedRingRep σ).averageMap_invariant y⟩, Subtype.ext ?_⟩
  let gy (g : G) : M.carrier := D.representation g y
  let invC : (σ : K →+* K).eqLocus (RingHom.id K) :=
    ⅟(Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))
  have hdiff : y - avg = algebraMap K L invC.val • ∑ g : G, (y - gy g) := by
    have havg : avg = algebraMap K L invC.val • ∑ g : G, gy g :=
      Representation.averageMap_apply (D.fixedRingRep σ) y
    have hcard : algebraMap K L invC.val • (∑ _g : G, y) = y := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul L,
        smul_smul, ← map_natCast (algebraMap K L), ← map_mul (algebraMap K L)]
      have h1 : invC.val * (Fintype.card G : K) = 1 :=
        congrArg Subtype.val
          (invOf_mul_self (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K)))
      rw [h1, map_one, one_smul]
    rw [havg, Finset.sum_sub_distrib, smul_sub, hcard]
  have hzero : Submodule.Quotient.mk (p := LinearMap.range M.frobeniusSubOne) (y - avg) = 0 := by
    rw [hdiff]
    let dq (g : G) : M.carrier ⧸ LinearMap.range M.frobeniusSubOne :=
      D.cokerRep h g (Submodule.Quotient.mk y)
    have hsum : Submodule.Quotient.mk (p := LinearMap.range M.frobeniusSubOne)
        (∑ g : G, (y - gy g)) =
        ∑ g : G, (Submodule.Quotient.mk (p := LinearMap.range M.frobeniusSubOne) y - dq g) := by
      simp only [← Submodule.mkQ_apply, map_sum, map_sub]
      rfl
    have hsm : Submodule.Quotient.mk (p := LinearMap.range M.frobeniusSubOne)
        (algebraMap K L invC.val • ∑ g : G, (y - gy g)) =
        fixedRingMap (algebraMap K L) h invC •
          Submodule.Quotient.mk (p := LinearMap.range M.frobeniusSubOne)
            (∑ g : G, (y - gy g)) := rfl
    rw [hsm, hsum]
    have hdq (g : G) : dq g = Submodule.Quotient.mk y := hq g
    simp [hdq]
  exact (sub_eq_zero.mp
    ((Submodule.Quotient.mk_sub (p := LinearMap.range M.frobeniusSubOne)).symm.trans hzero)).symm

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

/-- When `#G` is invertible in `K^{σ = 1}`, surjectivity of `frobeniusSubOne` descends along
Galois descent data. -/
theorem frobeniusSubOne_surjective_descend (hs : Function.Surjective M.frobeniusSubOne) :
    Function.Surjective (D.descend h).frobeniusSubOne := by
  have hsub : Subsingleton (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hs)
  have : Subsingleton (D.cokerRep h).invariants :=
    ⟨fun a b ↦ Subtype.ext (hsub.elim a.val b.val)⟩
  exact LinearMap.range_eq_top.mp
    (Submodule.Quotient.subsingleton_iff.mp (D.cokerDescendEquiv h).toEquiv.subsingleton)

/-- When `#G` is invertible in `K^{σ = 1}`, bijectivity of `frobeniusSubOne` descends along Galois
descent data. -/
theorem frobeniusSubOne_bijective_descend (hb : Function.Bijective M.frobeniusSubOne) :
    Function.Bijective (D.descend h).frobeniusSubOne :=
  ⟨D.frobeniusSubOne_injective_descend h hb.1, D.frobeniusSubOne_surjective_descend h hb.2⟩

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

include G hτ in
/-- Injectivity of `frobeniusSubOne` descends from scalar extension along a Galois field
extension. -/
theorem frobeniusSubOne_injective_of_extendScalars
    (hi : Function.Injective ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne) :
    Function.Injective M.frobeniusSubOne :=
  (frobeniusSubOne_injective_iff_of_iso (descendOfExtendScalarsIso G h M hτ)).mpr
    ((ofExtendScalars G h M hτ).frobeniusSubOne_injective_descend h hi)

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

include hτ in
/-- Surjectivity of `frobeniusSubOne` descends from scalar extension along a finite Galois field
extension of order invertible in the fixed ring. -/
theorem frobeniusSubOne_surjective_of_extendScalars [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]
    (hs : Function.Surjective ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne) :
    Function.Surjective M.frobeniusSubOne :=
  (frobeniusSubOne_surjective_iff_of_iso (descendOfExtendScalarsIso G h M hτ)).mpr
    ((ofExtendScalars G h M hτ).frobeniusSubOne_surjective_descend h hs)

include hτ in
/-- Bijectivity of `frobeniusSubOne` descends from scalar extension along a finite Galois field
extension of order invertible in the fixed ring. -/
theorem frobeniusSubOne_bijective_of_extendScalars [Fintype G]
    [Invertible (Fintype.card G : (σ : K →+* K).eqLocus (RingHom.id K))]
    (hb : Function.Bijective ((extendScalars (algebraMap K L) h).obj M).frobeniusSubOne) :
    Function.Bijective M.frobeniusSubOne :=
  ⟨frobeniusSubOne_injective_of_extendScalars G h M hτ hb.1,
    frobeniusSubOne_surjective_of_extendScalars G h M hτ hb.2⟩

end Field

end GaloisDescentData

end TauCeti.FrobeniusModuleCat

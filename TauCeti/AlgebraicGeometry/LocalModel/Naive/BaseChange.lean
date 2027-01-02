/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.Basic

import TauCeti.Algebra.Algebra.Tower
import TauCeti.AlgebraicGeometry.Scheme.LiftEquiv
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Base change of naive local models

The conditions defining a naive local model are equations with coefficients in the base ring `R`, so
their formation commutes with every change of base `R → K`. Extending the scalars of a datum `D`
over `R` gives a datum `D.baseChange K` over `K`, and the naive local model of `D.baseChange K` is
the fibre product of the naive local model of `D` with `Spec K` over `Spec R`.

For `K` the fraction field of a discrete valuation ring `R`, or an extension of it, this describes
the generic fibre of the naive local model and its base changes by linear algebra over `K`.

## Main definitions

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.baseChange`: the base change of a datum.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.pointsBaseChangeEquiv`: the bijection between the
  points of the base change of a datum and those of the datum.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.baseChangeHom`: the projection from the naive local
  model of the base change.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.baseChangeBaseChangeIso`: for `R → K → L`, the naive
  local model of `(D.baseChange K).baseChange L` is that of `D.baseChange L`.

## Main results

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.homEquiv_comp_baseChangeBaseChangeIso_inv`: the
  effect of `baseChangeBaseChangeIso` on points.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isPoint_baseChange_iff`: a family over a `K`-algebra is
  a point for `D.baseChange K` exactly when it is one for `D`.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isPullback_baseChangeHom`: the naive local model of the
  base change is the base change of the naive local model.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isPullback_fst_comp_baseChangeHom`: for `R → K → L`,
  the base change to `L` of the naive local model of `D.baseChange K` is the base change to `L` of
  the naive local model of `D`.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian MvPolynomial
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry.NaiveModelDatum

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} {κ τ β : Type*}
  [Fintype κ]

/-- **The base change of a naive local model datum** to an `R`-algebra `K`: the scalars of the
module, of the transitions, of the action, of the forms and of the determinant polynomial are
extended to `K`.

This is reducible because `rank` occurs in the types of the points and of the projections `schemeπ`,
and the rank of the base change has to be recognized as `D.rank`. -/
noncomputable abbrev baseChange (D : NaiveModelDatum R M n κ τ β) (K : Type u) [CommRing K]
    [Algebra R K] : NaiveModelDatum K (K ⊗[R] M) n κ τ β where
  rank := D.rank
  src := D.src
  tgt := D.tgt
  trans a := (D.trans a).baseChange K
  act i k := (D.act i k).baseChange K
  left := D.left
  right := D.right
  form b := (D.form b).baseChange K
  detPoly := MvPolynomial.map (algebraMap R K) D.detPoly

variable (D : NaiveModelDatum R M n κ τ β) (K : Type u) [CommRing K] [Algebra R K]

/-- **The naive local model conditions are compatible with base change of the datum**: under
`A ⊗[K] (K ⊗[R] M) ≃ A ⊗[R] M`, the points of `D.baseChange K` over a `K`-algebra `A` are those of
`D`. -/
theorem isPoint_baseChange_iff {A : Type u} [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] (N : Fin n → G(D.rank, A ⊗[K] (K ⊗[R] M); A)) :
    (D.baseChange K).IsPoint N ↔ D.IsPoint fun i ↦ baseChangeEquiv K (N i) := by
  have hdet (i : Fin n)
      (h : ∀ k, (baseChangeEquiv K (N i)).toSubmodule ∈
        Module.End.invtSubmodule ((D.act i k).baseChange A)) :
      quotientDetPoly (baseChangeEquiv K (N i)) (D.act i) h =
          MvPolynomial.map (algebraMap R A) D.detPoly ↔
        quotientDetPoly (N i) ((D.baseChange K).act i)
          (fun k ↦ (mem_invtSubmodule_baseChangeEquiv_iff (N i) _).1 (h k)) =
            MvPolynomial.map (algebraMap K A) (D.baseChange K).detPoly := by
    rw [quotientDetPoly_baseChangeEquiv, MvPolynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  constructor
  · intro h
    have hstab (i : Fin n) (k : κ) := (mem_invtSubmodule_baseChangeEquiv_iff (N i) (D.act i k)).2
      (h.mem_invtSubmodule i k)
    refine ⟨fun a ↦ (map_toSubmodule_baseChangeEquiv_le_iff _ _ _).2 (h.map_trans_le a), hstab,
      fun b ↦ ?_, fun i ↦ (hdet i (hstab i)).2 (h.quotientDetPoly_eq i)⟩
    simp only [toSubmodule_baseChangeEquiv, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← LinearMap.BilinForm.baseChange_baseChange_apply]
    exact h.form_eq_zero b x hx y hy
  · intro h
    refine ⟨fun a ↦ (map_toSubmodule_baseChangeEquiv_le_iff _ _ _).1 (h.map_trans_le a),
      fun i k ↦ (mem_invtSubmodule_baseChangeEquiv_iff _ _).1 (h.mem_invtSubmodule i k),
      fun b x hx y hy ↦ ?_,
      fun i ↦ (hdet i (h.mem_invtSubmodule i)).1 (h.quotientDetPoly_eq i)⟩
    rw [LinearMap.BilinForm.baseChange_baseChange_apply]
    refine h.form_eq_zero b _ ?_ _ ?_ <;> rw [toSubmodule_baseChangeEquiv]
    exacts [Submodule.mem_map_of_mem hx, Submodule.mem_map_of_mem hy]

/-- The bijection of `isPoint_baseChange_iff` between the points of `D.baseChange K` and those of
`D` over a `K`-algebra `A`. -/
noncomputable def pointsBaseChangeEquiv (A : Type u) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A] :
    {N : Fin n → G(D.rank, A ⊗[K] (K ⊗[R] M); A) // (D.baseChange K).IsPoint N} ≃
      {N : Fin n → G(D.rank, A ⊗[R] M; A) // D.IsPoint N} :=
  (Equiv.piCongrRight fun _ ↦ baseChangeEquiv K).subtypeEquiv (D.isPoint_baseChange_iff K)

/-- `TauCeti.AlgebraicGeometry.NaiveModelDatum.pointsBaseChangeEquiv` takes the image under
`A ⊗[K] (K ⊗[R] M) ≃ A ⊗[R] M` of each member of a family. -/
@[simp]
theorem pointsBaseChangeEquiv_apply_val {A : Type u} [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (N : {N : Fin n → G(D.rank, A ⊗[K] (K ⊗[R] M); A) // (D.baseChange K).IsPoint N}) (i : Fin n) :
    (D.pointsBaseChangeEquiv K A N).val i = baseChangeEquiv K (N.val i) :=
  (rfl)

/-- The affine points of the naive local model of `D.baseChange K` classify the affine points of the
naive local model of `D` over `Spec K`: for a `K`-algebra `B`, both are families of submodules, of
`B ⊗[K] (K ⊗[R] M)` and of `B ⊗[R] M`. -/
private noncomputable def affineLiftEquiv :
    AffineLiftEquiv (D.baseChange K).scheme D.scheme.hom (Spec.algebraMap R K) where
  equiv B _ _ :=
    letI : Algebra R B := Algebra.restrictScalars R K B
    haveI : IsScalarTower R K B := IsScalarTower.restrictScalars R K B
    homEquiv.trans <| (D.pointsBaseChangeEquiv K B).trans <| homEquiv.symm.trans
      { toFun b := ⟨b.left, (Over.w b).trans (Spec.algebraMap_comp_algebraMap R K B).symm⟩
        invFun b := Over.homMk b.val (b.property.trans (Spec.algebraMap_comp_algebraMap R K B))
        left_inv b := by simp only [Over.homMk_eta]
        right_inv b := by simp only [Over.homMk_left] }
  naturality B C _ _ _ _ φ b c hc := by
    let _ : Algebra R B := Algebra.restrictScalars R K B
    let _ : Algebra R C := Algebra.restrictScalars R K C
    have : IsScalarTower R K B := IsScalarTower.restrictScalars R K B
    have : IsScalarTower R K C := IsScalarTower.restrictScalars R K C
    refine hom_ext ?_ fun i ↦ ?_
    · simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Category.assoc, Over.w, Over.mk_hom]
      exact (Spec.map_algHom_comp_map_algebraMap (φ.restrictScalars R)).symm
    · simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Category.assoc, homEquiv_symm_apply_schemeπ,
        pointsBaseChangeEquiv_apply_val, homEquiv_apply_of_comp φ b c hc, baseChangeEquiv_map,
        toSchemeHom_map, AlgHom.coe_restrictScalars]

/-- **The projection from the naive local model of a base change** to the naive local model. It
sends a family of submodules of `A ⊗[K] (K ⊗[R] M)` to its image in `A ⊗[R] M`
(`baseChangeHom_schemeπ`). -/
noncomputable def baseChangeHom : (D.baseChange K).scheme.left ⟶ D.scheme.left :=
  (D.affineLiftEquiv K).lift

/-- The projection lies over `Spec K ⟶ Spec R`. -/
@[reassoc (attr := simp)]
theorem baseChangeHom_scheme_hom :
    D.baseChangeHom K ≫ D.scheme.hom = (D.baseChange K).scheme.hom ≫ Spec.algebraMap R K :=
  (D.affineLiftEquiv K).lift_comp

/-- On each step of the chain, the projection is the one of the Grassmannians. -/
@[reassoc (attr := simp)]
theorem baseChangeHom_schemeπ (i : Fin n) :
    D.baseChangeHom K ≫ D.schemeπ i =
      (D.baseChange K).schemeπ i ≫ Module.Grassmannian.baseChangeHom R K M D.rank := by
  refine Scheme.hom_ext_of_forall_spec_over (D.baseChange K).scheme.hom fun B _ _ b hb ↦ ?_
  let _ : Algebra R B := Algebra.restrictScalars R K B
  have : IsScalarTower R K B := IsScalarTower.restrictScalars R K B
  rw [baseChangeHom, (D.affineLiftEquiv K).comp_lift_of_comp_hom_eq_assoc b hb]
  simp only [affineLiftEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, homEquiv_symm_apply_schemeπ,
    pointsBaseChangeEquiv_apply_val, ← toSchemeHom_comp_baseChangeHom, toSchemeHom_homEquiv_apply,
    Over.homMk_left, Category.assoc]

/-- **Base change of the naive local model.** The naive local model of `D.baseChange K` is the fibre
product of the naive local model of `D` with `Spec K` over `Spec R`. -/
theorem isPullback_baseChangeHom :
    IsPullback (D.baseChangeHom K) (D.baseChange K).scheme.hom D.scheme.hom
      (Spec.algebraMap R K) :=
  (D.affineLiftEquiv K).isPullback_lift

/-- **Transitivity of base change.** For `R → K → L`, the fibre product of the naive local model of
`D.baseChange K` with `Spec L` over `Spec K` is the fibre product of the naive local model of `D`
with `Spec L` over `Spec R`. -/
theorem isPullback_fst_comp_baseChangeHom (L : Type u) [CommRing L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] :
    IsPullback
      (pullback.fst (D.baseChange K).scheme.hom (Spec.algebraMap K L) ≫ D.baseChangeHom K)
      (pullback.snd (D.baseChange K).scheme.hom (Spec.algebraMap K L)) D.scheme.hom
      (Spec.algebraMap R L) := by
  rw [← Spec.algebraMap_comp_algebraMap R K L]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (D.isPullback_baseChangeHom K)

/-- **Transitivity of base change, as an isomorphism over `Spec L`.** For `R → K → L`, the naive
local model of `(D.baseChange K).baseChange L` is that of `D.baseChange L`. -/
noncomputable def baseChangeBaseChangeIso (L : Type u) [CommRing L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] : ((D.baseChange K).baseChange L).scheme ≅ (D.baseChange L).scheme :=
  have h : IsPullback ((D.baseChange K).baseChangeHom L ≫ D.baseChangeHom K)
      ((D.baseChange K).baseChange L).scheme.hom D.scheme.hom (Spec.algebraMap R L) := by
    rw [← Spec.algebraMap_comp_algebraMap R K L]
    exact ((D.baseChange K).isPullback_baseChangeHom L).paste_horiz (D.isPullback_baseChangeHom K)
  Over.isoMk (h.isoIsPullback _ _ (D.isPullback_baseChangeHom L)) (by simp)

/-- The isomorphism `baseChangeBaseChangeIso` is compatible with the projections to the naive local
model of `D`. -/
@[reassoc (attr := simp)]
theorem baseChangeBaseChangeIso_hom_left_baseChangeHom (L : Type u) [CommRing L] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] :
    (D.baseChangeBaseChangeIso K L).hom.left ≫ D.baseChangeHom L =
      (D.baseChange K).baseChangeHom L ≫ D.baseChangeHom K := by
  simp [baseChangeBaseChangeIso]

/-- The inverse of `baseChangeBaseChangeIso` is compatible with the projections to the naive local
model of `D`. -/
@[reassoc (attr := simp)]
theorem baseChangeBaseChangeIso_inv_left_baseChangeHom (L : Type u) [CommRing L] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] :
    (D.baseChangeBaseChangeIso K L).inv.left ≫ (D.baseChange K).baseChangeHom L ≫
      D.baseChangeHom K = D.baseChangeHom L := by
  rw [← D.baseChangeBaseChangeIso_hom_left_baseChangeHom K L, ← Category.assoc, ← Over.comp_left,
    Iso.inv_hom_id, Over.id_left, Category.id_comp]

/-- **The isomorphism `baseChangeBaseChangeIso` on points.** For a morphism from `Spec A` to the
naive local model of `D.baseChange L`, the submodules of `A ⊗[L] (L ⊗[K] (K ⊗[R] M))` which its
composite with the inverse gives have the same images in `A ⊗[R] M` as those of
`A ⊗[L] (L ⊗[R] M)` which it gives itself. -/
theorem homEquiv_comp_baseChangeBaseChangeIso_inv {L A : Type u} [CommRing L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L] [CommRing A] [Algebra L A] [Algebra K A]
    [Algebra R A] [IsScalarTower R K A] [IsScalarTower K L A] [IsScalarTower R L A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L A))) ⟶ (D.baseChange L).scheme)
    (i : Fin n) :
    baseChangeEquiv K
        (baseChangeEquiv L ((homEquiv (g ≫ (D.baseChangeBaseChangeIso K L).inv)).val i)) =
      baseChangeEquiv L ((homEquiv g).val i) := by
  refine toSchemeHom_injective ?_
  simp only [← toSchemeHom_comp_baseChangeHom, toSchemeHom_homEquiv_apply, Over.comp_left,
    Category.assoc, ← baseChangeHom_schemeπ]
  rw [← D.baseChangeBaseChangeIso_inv_left_baseChangeHom K L]
  simp only [Category.assoc]

end TauCeti.AlgebraicGeometry.NaiveModelDatum

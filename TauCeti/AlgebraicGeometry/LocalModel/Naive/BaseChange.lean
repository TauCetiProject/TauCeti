/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.Basic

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
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.baseChangeHom`: the projection from the naive local
  model of the base change.

## Main results

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isPoint_baseChange_iff`: a family over a `K`-algebra is
  a point for `D.baseChange K` exactly when it is one for `D`.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isPullback_baseChangeHom`: the naive local model of the
  base change is the base change of the naive local model.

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

/-- An affine point of the naive local model of the base change defines one of the naive local model
of `D`. -/
private theorem exists_baseChangePoint {A : CommRingCat.{u}}
    (a : Spec A ⟶ (D.baseChange K).scheme.left) :
    ∃ b : Spec A ⟶ D.scheme.left,
      b ≫ D.scheme.hom = a ≫ (D.baseChange K).scheme.hom ≫ Spec.algebraMap R K ∧
      ∀ i, b ≫ D.schemeπ i =
        a ≫ (D.baseChange K).schemeπ i ≫ Module.Grassmannian.baseChangeHom R K M D.rank := by
  induction a using Scheme.affinePointOver_induction (D.baseChange K).scheme.hom with
  | over A a ha =>
    let _ : Algebra R A := ((algebraMap K A).comp (algebraMap R K)).toAlgebra
    have : IsScalarTower R K A := .of_algebraMap_eq' rfl
    let a' : Over.mk (Spec.algebraMap K A) ⟶ (D.baseChange K).scheme := Over.homMk a ha
    refine ⟨(homEquiv.symm ⟨_, (D.isPoint_baseChange_iff K _).1 (homEquiv a').property⟩).left,
      ?_, fun i ↦ ?_⟩
    · rw [Over.w, ← Category.assoc, ha]
      exact (Spec.algebraMap_comp_algebraMap R K A).symm
    · rw [homEquiv_symm_apply_schemeπ, ← toSchemeHom_comp_baseChangeHom,
        toSchemeHom_homEquiv_apply, Category.assoc]
      simp only [a', Over.homMk_left]

private theorem baseChangePoint_naturality {A B : CommRingCat.{u}} (g : Spec B ⟶ Spec A)
    (a : Spec A ⟶ (D.baseChange K).scheme.left) :
    (D.exists_baseChangePoint K (g ≫ a)).choose =
      g ≫ (D.exists_baseChangePoint K a).choose := by
  apply hom_ext
  · rw [(D.exists_baseChangePoint K _).choose_spec.1, Category.assoc, Category.assoc,
      (D.exists_baseChangePoint K _).choose_spec.1]
  · intro i
    rw [(D.exists_baseChangePoint K _).choose_spec.2, Category.assoc, Category.assoc,
      (D.exists_baseChangePoint K _).choose_spec.2]

/-- **The projection from the naive local model of a base change** to the naive local model. It
sends a family of submodules of `A ⊗[K] (K ⊗[R] M)` to its image in `A ⊗[R] M`
(`baseChangeHom_schemeπ`). -/
noncomputable def baseChangeHom : (D.baseChange K).scheme.left ⟶ D.scheme.left :=
  Scheme.homOfAffinePoints (fun a ↦ (D.exists_baseChangePoint K a).choose)
    (D.baseChangePoint_naturality K)

/-- The projection lies over `Spec K ⟶ Spec R`. -/
@[reassoc (attr := simp)]
theorem baseChangeHom_scheme_hom :
    D.baseChangeHom K ≫ D.scheme.hom = (D.baseChange K).scheme.hom ≫ Spec.algebraMap R K := by
  apply Scheme.hom_ext_of_forall_spec
  intro A a
  rw [← Category.assoc, baseChangeHom,
    Scheme.comp_homOfAffinePoints _ (D.baseChangePoint_naturality K)]
  exact (D.exists_baseChangePoint K a).choose_spec.1

/-- On each step of the chain, the projection is the one of the Grassmannians. -/
@[reassoc (attr := simp)]
theorem baseChangeHom_schemeπ (i : Fin n) :
    D.baseChangeHom K ≫ D.schemeπ i =
      (D.baseChange K).schemeπ i ≫ Module.Grassmannian.baseChangeHom R K M D.rank := by
  apply Scheme.hom_ext_of_forall_spec
  intro A a
  rw [← Category.assoc, baseChangeHom,
    Scheme.comp_homOfAffinePoints _ (D.baseChangePoint_naturality K)]
  exact (D.exists_baseChangePoint K a).choose_spec.2 i

/-- **Base change of the naive local model.** The naive local model of `D.baseChange K` is the fibre
product of the naive local model of `D` with `Spec K` over `Spec R`. -/
theorem isPullback_baseChangeHom :
    IsPullback (D.baseChangeHom K) (D.baseChange K).scheme.hom D.scheme.hom
      (Spec.algebraMap R K) := by
  refine Scheme.isPullback_of_forall_spec (D.baseChangeHom_scheme_hom K) fun B a b hab ↦ ?_
  induction b using Scheme.affinePointOver_induction (𝟙 (Spec (.of K))) with
  | over B b hb =>
    rw [Category.comp_id] at hb
    subst b
    let _ : Algebra R B := ((algebraMap K B).comp (algebraMap R K)).toAlgebra
    have : IsScalarTower R K B := .of_algebraMap_eq' rfl
    let a' : Over.mk (Spec.algebraMap R B) ⟶ D.scheme :=
      Over.homMk a (hab.trans (Spec.algebraMap_comp_algebraMap R K B))
    -- lift the whole family, and check the equations on the base and on all projections
    let N (i : Fin n) : G(D.rank, B ⊗[K] (K ⊗[R] M); B) :=
      (baseChangeEquiv K).symm ((homEquiv a').val i)
    have hN : (D.baseChange K).IsPoint N :=
      (D.isPoint_baseChange_iff K N).2 (by simpa [N] using (homEquiv a').property)
    let c := ((homEquiv (D := D.baseChange K)).symm ⟨N, hN⟩).left
    have hc₂ : c ≫ (D.baseChange K).scheme.hom = Spec.algebraMap K B := Over.w _
    have hc₁ : c ≫ D.baseChangeHom K = a := by
      refine hom_ext ?_ fun i ↦ ?_
      · rw [Category.assoc, baseChangeHom_scheme_hom, ← Category.assoc, hc₂, hab]
      · rw [Category.assoc, baseChangeHom_schemeπ, ← Category.assoc, homEquiv_symm_apply_schemeπ]
        exact (toSchemeHom_comp_baseChangeHom (N i)).trans (by simp [N, a'])
    refine ⟨c, ⟨hc₁, hc₂⟩, ?_⟩
    rintro d ⟨hd₁, hd₂⟩
    refine hom_ext (hd₂.trans hc₂.symm) fun i ↦ ?_
    apply (Module.Grassmannian.isPullback_baseChangeHom R K M D.rank).hom_ext
    · have h := congrArg (· ≫ D.schemeπ i) (hd₁.trans hc₁.symm)
      simpa only [Category.assoc, baseChangeHom_schemeπ] using h
    · have h := hd₂.trans hc₂.symm
      simpa only [Category.assoc, ← schemeπ_toSpec _ i] using h

end TauCeti.AlgebraicGeometry.NaiveModelDatum

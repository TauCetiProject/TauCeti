/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
public import Mathlib.LinearAlgebra.Prod
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Binary products of weak modules

Two weak modules act coordinatewise on the canonical product of their underlying modules.
The product has the full module Jacobi identity, canonical projections and the universal
pairing of morphisms. Its lower truncation uses the maximum of the two coordinate cutoffs.

The construction and projection proof of Jacobi follow Leonardo Rastelli and Fedor K. Popov's
`VOA/Modules/WeakModuleProduct.lean`, in Lean_VOA at
faedf8eb9e3fe275d3ac09e645aac694e496e965. Native Hahn-series fields, normalized coefficients,
integer binomial coefficients and natural-index tails replace the source formal distributions.
No grading, conformal structure, finite-dimensionality or scalar-field hypothesis is required.
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

open scoped VertexOperator

variable {R V M N P : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {A : FormalVertexAxioms R V}

private def operatorProd (F : VertexOperator R M) (G : VertexOperator R N) :
    VertexOperator R (M × N) :=
  VertexOperator.of_coeff (fun k ↦ (F[[-k - 1]]).prodMap (G[[-k - 1]])) fun x ↦ by
    obtain ⟨K, hK⟩ := F.exists_forall_ncoeff_apply_eq_zero x.1
    obtain ⟨L, hL⟩ := G.exists_forall_ncoeff_apply_eq_zero x.2
    refine ⟨-((max K L : ℕ) : ℤ) - 1, fun k hk ↦ not_lt.1 fun h ↦ hk ?_⟩
    change ((F[[-k - 1]]).prodMap (G[[-k - 1]])) x = 0
    rw [LinearMap.prodMap_apply, hK _ (by omega), hL _ (by omega)]
    rfl

@[simp]
private theorem ncoeff_operatorProd_apply (F : VertexOperator R M) (G : VertexOperator R N)
    (n : ℤ) (x : M × N) :
    ((operatorProd F G)[[n]]) x = ((F[[n]]) x.1, (G[[n]]) x.2) := by
  simp [operatorProd, LinearMap.prodMap_apply]

private def productField (B : A.WeakModule M) (C : A.WeakModule N) :
    V →ₗ[R] VertexOperator R (M × N) where
  toFun a := operatorProd (B.field a) (C.field a)
  map_add' a b := by
    refine VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun x ↦ ?_
    simp [ncoeff_operatorProd_apply, map_add]
  map_smul' c a := by
    refine VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun x ↦ ?_
    simp [ncoeff_operatorProd_apply, map_smul]

@[simp]
private theorem ncoeff_productField_apply (B : A.WeakModule M) (C : A.WeakModule N)
    (a : V) (n : ℤ) (x : M × N) :
    ((productField B C a)[[n]]) x = (((B.field a)[[n]]) x.1, ((C.field a)[[n]]) x.2) :=
  ncoeff_operatorProd_apply _ _ _ _

private theorem productField_vacuum (B : A.WeakModule M) (C : A.WeakModule N) :
    productField B C A.vacuum = VertexOperator.idField := by
  refine VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun x ↦ ?_
  rw [ncoeff_productField_apply, B.ncoeff_field_vacuum, C.ncoeff_field_vacuum,
    VertexOperator.ncoeff_idField]
  by_cases hn : n = -1 <;> simp [hn]

private theorem productField_jacobi (B : A.WeakModule M) (C : A.WeakModule N)
    (a b : V) (x : M × N) (m n r : ℤ) :
    (∑ᶠ i : ℕ, Ring.choose m i •
      ((productField B C (((A.field a)[[n + i]]) b))[[m + r - i]]) x) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((productField B C a)[[m + n - i]]) (((productField B C b)[[r + i]]) x) -
          (n.negOnePow : ℤ) •
            ((productField B C b)[[n + r - i]]) (((productField B C a)[[m + i]]) x)) := by
  obtain ⟨K, hK⟩ := (A.field a).exists_forall_ncoeff_add_apply_eq_zero b n
  obtain ⟨L₁, hL₁⟩ := (productField B C b).exists_forall_ncoeff_add_apply_eq_zero x r
  obtain ⟨L₂, hL₂⟩ := (productField B C a).exists_forall_ncoeff_add_apply_eq_zero x m
  have hleft : Function.HasFiniteSupport (fun i : ℕ ↦ Ring.choose m i •
      ((productField B C (((A.field a)[[n + i]]) b))[[m + r - i]]) x) :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero K fun i hi ↦ by simp [hK i hi]
  have hright : Function.HasFiniteSupport (fun i : ℕ ↦
      ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((productField B C a)[[m + n - i]]) (((productField B C b)[[r + i]]) x) -
          (n.negOnePow : ℤ) •
            ((productField B C b)[[n + r - i]]) (((productField B C a)[[m + i]]) x))) := by
    apply TauCeti.hasFiniteSupport_of_forall_eq_zero (max L₁ L₂)
    intro i hi
    simp [hL₁ i (le_trans (le_max_left _ _) hi),
      hL₂ i (le_trans (le_max_right _ _) hi)]
  apply Prod.ext
  · change (LinearMap.fst R M N).toAddMonoidHom _ =
      (LinearMap.fst R M N).toAddMonoidHom _
    rw [(LinearMap.fst R M N).toAddMonoidHom.map_finsum hleft,
      (LinearMap.fst R M N).toAddMonoidHom.map_finsum hright]
    simpa only [map_zsmul, map_sub, LinearMap.toAddMonoidHom_coe,
      ncoeff_productField_apply, LinearMap.fst_apply] using
      B.jacobi a b x.1 m n r
  · change (LinearMap.snd R M N).toAddMonoidHom _ =
      (LinearMap.snd R M N).toAddMonoidHom _
    rw [(LinearMap.snd R M N).toAddMonoidHom.map_finsum hleft,
      (LinearMap.snd R M N).toAddMonoidHom.map_finsum hright]
    simpa only [map_zsmul, map_sub, LinearMap.toAddMonoidHom_coe,
      ncoeff_productField_apply, LinearMap.snd_apply] using
      C.jacobi a b x.2 m n r

/-- The coordinatewise binary product of two weak modules. -/
def prod (B : A.WeakModule M) (C : A.WeakModule N) : A.WeakModule (M × N) where
  field := productField B C
  field_vacuum := productField_vacuum B C
  jacobi := productField_jacobi B C

/-- Each mode of the product acts by the modes of its two factors. -/
@[simp]
theorem ncoeff_prod_field_apply (B : A.WeakModule M) (C : A.WeakModule N)
    (a : V) (n : ℤ) (x : M × N) :
    (((B.prod C).field a)[[n]]) x = (((B.field a)[[n]]) x.1, ((C.field a)[[n]]) x.2) :=
  ncoeff_productField_apply _ _ _ _ _

/-- The first coordinate projection is a weak-module morphism. -/
def fst (B : A.WeakModule M) (C : A.WeakModule N) : Hom (B.prod C) B where
  toLinearMap := LinearMap.fst R M N
  map_ncoeff_field_apply' a n x := by simp

/-- The second coordinate projection is a weak-module morphism. -/
def snd (B : A.WeakModule M) (C : A.WeakModule N) : Hom (B.prod C) C where
  toLinearMap := LinearMap.snd R M N
  map_ncoeff_field_apply' a n x := by simp

/-- The first projection has the canonical linear underlying map. -/
@[simp]
theorem toLinearMap_fst (B : A.WeakModule M) (C : A.WeakModule N) :
    (B.fst C).toLinearMap = LinearMap.fst R M N := (rfl)

/-- The second projection has the canonical linear underlying map. -/
@[simp]
theorem toLinearMap_snd (B : A.WeakModule M) (C : A.WeakModule N) :
    (B.snd C).toLinearMap = LinearMap.snd R M N := (rfl)

/-- The first projection is the first-coordinate function. -/
@[simp]
theorem coe_fst (B : A.WeakModule M) (C : A.WeakModule N) : ⇑(B.fst C) = Prod.fst := (rfl)

/-- The second projection is the second-coordinate function. -/
@[simp]
theorem coe_snd (B : A.WeakModule M) (C : A.WeakModule N) : ⇑(B.snd C) = Prod.snd := (rfl)

/-- The first projection evaluates to the first coordinate. -/
theorem fst_apply (B : A.WeakModule M) (C : A.WeakModule N) (x : M × N) :
    B.fst C x = x.1 := by rfl

/-- The second projection evaluates to the second coordinate. -/
theorem snd_apply (B : A.WeakModule M) (C : A.WeakModule N) (x : M × N) :
    B.snd C x = x.2 := by rfl

namespace Hom

variable {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- Two morphisms with the same domain pair to a morphism into the binary product. -/
def pair (f : Hom D B) (g : Hom D C) : Hom D (B.prod C) where
  toLinearMap := f.toLinearMap.prod g.toLinearMap
  map_ncoeff_field_apply' a n x := by
    simp only [LinearMap.toFun_eq_coe, LinearMap.prod_apply, coe_toLinearMap,
      Function.prod_apply, map_ncoeff_field_apply, ncoeff_prod_field_apply]

/-- Pairing has the canonical paired underlying linear map. -/
@[simp]
theorem toLinearMap_pair (f : Hom D B) (g : Hom D C) :
    (f.pair g).toLinearMap = f.toLinearMap.prod g.toLinearMap := (rfl)

/-- The paired morphism sends a vector to the pair of its two images. -/
@[simp]
theorem coe_pair (f : Hom D B) (g : Hom D C) : ⇑(f.pair g) = fun x ↦ (f x, g x) := (rfl)

/-- Evaluation of a paired morphism. -/
theorem pair_apply (f : Hom D B) (g : Hom D C) (x : P) : f.pair g x = (f x, g x) := by rfl

/-- Projecting a pairing to the first factor recovers the first morphism. -/
@[simp]
theorem fst_comp_pair (f : Hom D B) (g : Hom D C) : (B.fst C).comp (f.pair g) = f := by
  ext x
  simp

/-- Projecting a pairing to the second factor recovers the second morphism. -/
@[simp]
theorem snd_comp_pair (f : Hom D B) (g : Hom D C) : (B.snd C).comp (f.pair g) = g := by
  ext x
  simp

/-- A morphism into a product is determined by its two coordinate projections. -/
theorem eq_pair (h : Hom D (B.prod C)) :
    h = ((B.fst C).comp h).pair ((B.snd C).comp h) := by
  apply Hom.ext
  intro x
  simp only [pair_apply, comp_apply, fst_apply, snd_apply, Prod.mk.eta]

/-- The binary-product universal property: morphisms are equal when both projections agree. -/
theorem prod_ext {f g : Hom D (B.prod C)}
    (hfst : (B.fst C).comp f = (B.fst C).comp g)
    (hsnd : (B.snd C).comp f = (B.snd C).comp g) : f = g := by
  rw [f.eq_pair, g.eq_pair, hfst, hsnd]

end Hom

end TauCeti.FormalVertexAxioms.WeakModule

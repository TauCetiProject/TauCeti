/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Basic

/-!
# Morphisms of Cartan realizations

A morphism of realizations of the same matrix is a linear map preserving the simple coroots
and pulling back each simple root to the corresponding root. Such maps induce homomorphisms
of the presented Kac–Moody algebras, including changes of realization and central quotients.
Their kernels lie in the Cartan center.

Unlike an isomorphism, a morphism can remove or add central directions. No finite-dimensionality
or nonsingularity assumption is imposed.

Reference: V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§1.1–1.3.
-/

public section

namespace TauCeti.CartanRealization

variable {I K H H' H'' : Type*} [Field K]
  [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H']
  [AddCommGroup H''] [Module K H''] {A : Matrix I I K}

/-- A linear map of realizations preserving coroots and the evaluation of simple roots. -/
@[ext]
structure Hom (R : CartanRealization A H) (S : CartanRealization A H') where
  /-- The map on Cartan spaces. -/
  toLinearMap : H →ₗ[K] H'
  /-- Simple coroots are preserved. -/
  map_coroot (i : I) : toLinearMap (R.coroot i) = S.coroot i
  /-- Simple roots pull back along the map. -/
  root_map (i : I) (h : H) : S.root i (toLinearMap h) = R.root i h

namespace Hom

variable {R : CartanRealization A H} {S : CartanRealization A H'}
  {T : CartanRealization A H''}

attribute [simp] map_coroot root_map

/-- The identity morphism of a realization. -/
def id (R : CartanRealization A H) : Hom R R where
  toLinearMap := .id
  map_coroot _ := rfl
  root_map _ _ := rfl

/-- Composition of realization morphisms. -/
def comp (g : Hom S T) (f : Hom R S) : Hom R T where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_coroot i := by simp
  root_map i h := by simp

@[simp]
theorem id_toLinearMap : (id R).toLinearMap = LinearMap.id := (rfl)

@[simp]
theorem comp_toLinearMap (g : Hom S T) (f : Hom R S) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

@[simp]
theorem comp_id (f : Hom R S) : f.comp (id R) = f := by ext; simp

@[simp]
theorem id_comp (f : Hom R S) : (id S).comp f = f := by ext; simp

theorem comp_assoc {H''' : Type*} [AddCommGroup H'''] [Module K H''']
    {V : CartanRealization A H'''} (h : Hom T V) (g : Hom S T) (f : Hom R S) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- Only central Cartan directions can be killed by a realization morphism. -/
theorem ker_le_cartanCenter (f : Hom R S) : f.toLinearMap.ker ≤ R.cartanCenter := by
  intro x hx
  rw [mem_cartanCenter_iff]
  intro i
  rw [← f.root_map, LinearMap.mem_ker.mp hx, map_zero]

/-- A realization morphism carries the Cartan center into the Cartan center. -/
theorem map_cartanCenter_le (f : Hom R S) :
    R.cartanCenter.map f.toLinearMap ≤ S.cartanCenter := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [mem_cartanCenter_iff] at hx ⊢
  simpa using hx

/-- A realization morphism maps the coroot span onto the target coroot span. -/
@[simp]
theorem map_corootSpan (f : Hom R S) : R.corootSpan.map f.toLinearMap = S.corootSpan := by
  simp only [corootSpan_def, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact f.map_coroot i

/-- A bijective realization morphism has a realization-compatible inverse. -/
noncomputable def inverse (f : Hom R S) (hf : Function.Bijective f.toLinearMap) : Hom S R where
  toLinearMap := (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap
  map_coroot i := by
    apply hf.injective
    simp
  root_map i h := by
    rw [← f.root_map]
    simp

@[simp]
theorem inverse_toLinearMap (f : Hom R S) (hf : Function.Bijective f.toLinearMap) :
    (f.inverse hf).toLinearMap = (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap :=
  (rfl)

@[simp]
theorem inverse_comp (f : Hom R S) (hf : Function.Bijective f.toLinearMap) :
    (f.inverse hf).comp f = id R := by
  ext x
  simp

@[simp]
theorem comp_inverse (f : Hom R S) (hf : Function.Bijective f.toLinearMap) :
    f.comp (f.inverse hf) = id S := by
  ext x
  simp

/-- Transport of a realization along a linear equivalence gives a realization morphism. -/
noncomputable def ofMap (R : CartanRealization A H) (e : H ≃ₗ[K] H') : Hom R (R.map e) where
  toLinearMap := e.toLinearMap
  map_coroot i := (R.map_coroot e i).symm
  root_map i h := by simp

@[simp]
theorem ofMap_toLinearMap (R : CartanRealization A H) (e : H ≃ₗ[K] H') :
    (ofMap R e).toLinearMap = e.toLinearMap := (rfl)

end Hom

end TauCeti.CartanRealization

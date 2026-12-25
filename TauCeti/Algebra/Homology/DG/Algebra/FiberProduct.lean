/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Prod
public import TauCeti.Algebra.Homology.DG.Algebra.Subalgebra

import Mathlib.RingTheory.LocalRing.Pullback

/-!
# Fibre products of differential graded algebras

For morphisms `f : B → D` and `g : C → D` of differential graded algebras, the pairs `(b, c)`
with `f b = g c` form a differential graded subalgebra `B ×_D C` of the product `B × C`. It is
the pullback of `f` and `g`: a morphism into it is a pair of morphisms into `B` and `C` which
agree in `D`.

Surjective quasi-isomorphisms are stable under this pullback: if `g` is one, then so is the
projection `B ×_D C → B`. No condition on `f` is needed. These are the acyclic fibrations of the
homotopy theory of commutative differential graded algebras, and the statement is the base change
used to glue polynomial homotopies end to end.

## Main definitions

* `TauCeti.DGAlgHom.fiberProduct`: the subalgebra `B ×_D C` of `B × C`.
* `TauCeti.DGAlgHom.isDGAlgebra_fiberProduct`: its differential graded algebra structure.
* `TauCeti.DGAlgHom.fiberProductFst`, `TauCeti.DGAlgHom.fiberProductSnd`: the two projections.
* `TauCeti.DGAlgHom.fiberProductLift`: the morphism into `B ×_D C` given by two morphisms which
  agree in `D`.

## Main results

* `TauCeti.DGAlgHom.fiberProductFst_cohomologyMap_bijective`: the projection `B ×_D C → B` is a
  quasi-isomorphism when `g` is a surjective quasi-isomorphism.
* `TauCeti.DGAlgHom.fiberProductLift_cohomologyMap_bijective`: in that case a morphism into
  `B ×_D C` is a quasi-isomorphism as soon as its component in `B` is one.
-/

public section

namespace TauCeti.DGAlgHom

variable {R A B C D : Type*} [CommRing R] [Ring A] [Ring B] [Ring C] [Ring D]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  {𝒟 : ℤ → Submodule R D}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞] [GradedAlgebra 𝒟]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {dD : D →ₗ[R] D}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
  {hD : IsDGAlgebra 𝒟 dD}

/-- The fibre product `B ×_D C` of two morphisms `f : B → D` and `g : C → D` of differential
graded algebras: the subalgebra of `B × C` of the pairs `(b, c)` with `f b = g c`. It is the
pullback `AlgHom.pullback` of the underlying algebra homomorphisms. -/
noncomputable def fiberProduct (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) : Subalgebra R (B × C) :=
  f.toAlgHom.pullback g.toAlgHom

/-- A pair lies in the fibre product when its two components have the same image. -/
@[simp]
theorem mem_fiberProduct {f : DGAlgHom hB hD} {g : DGAlgHom hC hD} {x : B × C} :
    x ∈ f.fiberProduct g ↔ f x.1 = g x.2 := by
  simp [fiberProduct, AlgHom.mem_equalizer]

/-- The fibre product is a homogeneous subalgebra of the product. -/
theorem isHomogeneous_fiberProduct (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    DirectSum.SetLike.IsHomogeneous (fun p ↦ (ℬ p).prod (𝒞 p)) (f.fiberProduct g) := by
  have h : f.fiberProduct g = AlgHom.equalizer (f.comp (fst hB hC)).toAlgHom
      (g.comp (snd hB hC)).toAlgHom := by
    ext x
    simp [AlgHom.mem_equalizer]
  rw [h]
  exact GradedAlgHom.isHomogeneous_equalizer _ _

/-- The fibre product is graded by the pairs of homogeneous elements of the same degree. -/
noncomputable instance (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    GradedAlgebra ((f.fiberProduct g).grading fun p ↦ (ℬ p).prod (𝒞 p)) :=
  Subalgebra.gradedAlgebra (f.isHomogeneous_fiberProduct g)

/-- The coordinatewise differential preserves the fibre product. -/
theorem prodMap_mem_fiberProduct (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) {x : B × C}
    (hx : x ∈ f.fiberProduct g) : dB.prodMap dC x ∈ f.fiberProduct g := by
  rw [mem_fiberProduct] at hx ⊢
  simp only [LinearMap.prodMap_apply, ← map_d, hx]

/-- The fibre product of two morphisms of differential graded algebras is a differential graded
algebra under the coordinatewise differential. -/
theorem isDGAlgebra_fiberProduct (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    IsDGAlgebra ((f.fiberProduct g).grading fun p ↦ (ℬ p).prod (𝒞 p))
      ((dB.prodMap dC).restrict (p := (f.fiberProduct g).toSubmodule)
        (q := (f.fiberProduct g).toSubmodule) fun _ ↦ f.prodMap_mem_fiberProduct g) :=
  (hB.prod hC).restrict _

/-- The first projection `B ×_D C → B`. -/
noncomputable def fiberProductFst (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    DGAlgHom (f.isDGAlgebra_fiberProduct g) hB :=
  (fst hB hC).comp (subalgebraVal (hB.prod hC) _)

/-- The second projection `B ×_D C → C`. -/
noncomputable def fiberProductSnd (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    DGAlgHom (f.isDGAlgebra_fiberProduct g) hC :=
  (snd hB hC).comp (subalgebraVal (hB.prod hC) _)

@[simp]
theorem fiberProductFst_apply (f : DGAlgHom hB hD) (g : DGAlgHom hC hD)
    (x : f.fiberProduct g) : f.fiberProductFst g x = (x : B × C).1 := by
  simp [fiberProductFst]

@[simp]
theorem fiberProductSnd_apply (f : DGAlgHom hB hD) (g : DGAlgHom hC hD)
    (x : f.fiberProduct g) : f.fiberProductSnd g x = (x : B × C).2 := by
  simp [fiberProductSnd]

/-- The fibre product square commutes. -/
theorem comp_fiberProductFst (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    f.comp (f.fiberProductFst g) = g.comp (f.fiberProductSnd g) :=
  DGAlgHom.ext fun x ↦ by
    rw [comp_apply, comp_apply, fiberProductFst_apply, fiberProductSnd_apply]
    exact DFunLike.congr_fun (AlgHom.pullback_comm_sq f.toAlgHom g.toAlgHom) x

section Lift

variable {f : DGAlgHom hB hD} {g : DGAlgHom hC hD}

/-- Two morphisms `u : A → B` and `v : A → C` which agree in `D` give a morphism
`A → B ×_D C`. -/
noncomputable def fiberProductLift (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : DGAlgHom hA (f.isDGAlgebra_fiberProduct g) :=
  (u.prod v).codRestrict (f.fiberProduct g) (fun _ ↦ f.prodMap_mem_fiberProduct g) fun a ↦ by
    simpa using DFunLike.congr_fun h a

@[simp]
theorem coe_fiberProductLift_apply (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) (a : A) :
    (fiberProductLift u v h a : B × C) = (u a, v a) := by
  simp [fiberProductLift]

@[simp]
theorem fiberProductFst_comp_fiberProductLift (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : (f.fiberProductFst g).comp (fiberProductLift u v h) = u :=
  DGAlgHom.ext fun _ ↦ by simp

@[simp]
theorem fiberProductSnd_comp_fiberProductLift (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : (f.fiberProductSnd g).comp (fiberProductLift u v h) = v :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Two morphisms into a fibre product are equal when both of their components are. -/
@[ext]
theorem fiberProduct_hom_ext {u v : DGAlgHom hA (f.isDGAlgebra_fiberProduct g)}
    (h₁ : (f.fiberProductFst g).comp u = (f.fiberProductFst g).comp v)
    (h₂ : (f.fiberProductSnd g).comp u = (f.fiberProductSnd g).comp v) : u = v :=
  DGAlgHom.ext fun a ↦ Subtype.ext <| Prod.ext
    (by simpa using DFunLike.congr_fun h₁ a) (by simpa using DFunLike.congr_fun h₂ a)

end Lift

/-- Surjections are stable under pullback: if `g` is surjective, so is `B ×_D C → B`. -/
theorem fiberProductFst_surjective (f : DGAlgHom hB hD) {g : DGAlgHom hC hD}
    (hg : Function.Surjective g) : Function.Surjective (f.fiberProductFst g) := fun b ↦ by
  obtain ⟨⟨x, hx⟩, hb⟩ :=
    AlgHom.surjective_pullbackFst_of_surjective f.toAlgHom g.toAlgHom hg b
  exact ⟨⟨x, by simpa [AlgHom.mem_equalizer] using hx⟩, by simpa using hb⟩

/-- **Surjective quasi-isomorphisms are stable under pullback**: if `g : C → D` is a surjective
quasi-isomorphism, then `B ×_D C → B` is a quasi-isomorphism. It is surjective by
`TauCeti.DGAlgHom.fiberProductFst_surjective`. -/
theorem fiberProductFst_cohomologyMap_bijective (f : DGAlgHom hB hD) {g : DGAlgHom hC hD}
    (hg : Function.Surjective g) (hgc : Function.Bijective g.cohomologyMap) :
    Function.Bijective (f.fiberProductFst g).cohomologyMap := by
  refine (bijective_cohomologyMap_iff_forall_cycles _).2 ⟨fun b hb ↦ ?_, ?_⟩
  · -- `f b` is a cycle of `D`, so it lifts to a cycle `c` of `C`.
    obtain ⟨c, hc, hgc'⟩ := g.exists_d_eq_and_apply_eq hg hgc (map_zero dC) (c := f b)
      (by rw [f.map_d, hB.mem_cycles.1 hb, map_zero, map_zero])
    refine ⟨⟨(b, c), mem_fiberProduct.2 hgc'.symm⟩, ?_, by simp⟩
    rw [(hB.prod hC).mem_cycles_restrict_iff, LinearMap.prodMap_apply, hB.mem_cycles.1 hb, hc,
      Prod.mk_zero_zero]
  · -- If `b = dB b'`, then `c` is the boundary of some `c'` over `f b'`.
    rintro ⟨⟨b, c⟩, hbc⟩ hz ⟨b', hb'⟩
    rw [(hB.prod hC).mem_cycles_restrict_iff, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hz
    rw [fiberProductFst_apply] at hb'
    obtain ⟨c', hc', hgc'⟩ := g.exists_d_eq_and_apply_eq hg hgc (z := c) hz.2
      (c := f b') (by rw [f.map_d, hb']; exact mem_fiberProduct.1 hbc)
    exact ⟨⟨(b', c'), mem_fiberProduct.2 hgc'.symm⟩, Subtype.ext (by
      rw [Subalgebra.coe_linearMapRestrict_apply, LinearMap.prodMap_apply, hb', hc'])⟩

/-- If `g : C → D` is a surjective quasi-isomorphism, a morphism `A → B ×_D C` is a
quasi-isomorphism as soon as its component `A → B` is one. -/
theorem fiberProductLift_cohomologyMap_bijective {f : DGAlgHom hB hD} {g : DGAlgHom hC hD}
    (hg : Function.Surjective g) (hgc : Function.Bijective g.cohomologyMap)
    {u : DGAlgHom hA hB} (hu : Function.Bijective u.cohomologyMap) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : Function.Bijective (fiberProductLift u v h).cohomologyMap := by
  refine ((f.fiberProductFst_cohomologyMap_bijective hg hgc).of_comp_iff' _).1 ?_
  convert hu
  ext x
  rw [Function.comp_apply, ← GradedAlgHom.comp_apply, ← cohomologyMap_comp,
    fiberProductFst_comp_fiberProductLift]

end TauCeti.DGAlgHom

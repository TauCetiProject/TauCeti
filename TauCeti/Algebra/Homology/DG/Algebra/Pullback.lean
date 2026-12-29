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

* `TauCeti.DGAlgHom.pullback`: the subalgebra `B ×_D C` of `B × C`.
* `TauCeti.DGAlgHom.isDGAlgebra_pullback`: its differential graded algebra structure.
* `TauCeti.DGAlgHom.pullbackFst`, `TauCeti.DGAlgHom.pullbackSnd`: the two projections.
* `TauCeti.DGAlgHom.pullbackLift`: the morphism into `B ×_D C` given by two morphisms which
  agree in `D`.

## Main results

* `TauCeti.DGAlgHom.pullbackFst_cohomologyMap_bijective`: the projection `B ×_D C → B` is a
  quasi-isomorphism when `g` is a surjective quasi-isomorphism.
* `TauCeti.DGAlgHom.pullbackLift_cohomologyMap_bijective`: in that case a morphism into
  `B ×_D C` is a quasi-isomorphism as soon as its component in `B` is one.
* `TauCeti.DGAlgHom.mul_eq_negOnePow_smul_mul_of_mem_pullback`: the fibre product of
  graded-commutative differential graded algebras is graded-commutative.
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
noncomputable def pullback (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) : Subalgebra R (B × C) :=
  f.toAlgHom.pullback g.toAlgHom

/-- A pair lies in the fibre product when its two components have the same image. -/
@[simp]
theorem mem_pullback {f : DGAlgHom hB hD} {g : DGAlgHom hC hD} {x : B × C} :
    x ∈ f.pullback g ↔ f x.1 = g x.2 := by
  simp [pullback, AlgHom.mem_equalizer]

/-- The fibre product is a homogeneous subalgebra of the product. -/
theorem isHomogeneous_pullback (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    DirectSum.SetLike.IsHomogeneous (fun p ↦ (ℬ p).prod (𝒞 p)) (f.pullback g) := by
  have h : f.pullback g = AlgHom.equalizer (f.comp (fst hB hC)).toAlgHom
      (g.comp (snd hB hC)).toAlgHom := by
    ext x
    simp [AlgHom.mem_equalizer]
  rw [h]
  exact GradedAlgHom.isHomogeneous_equalizer _ _

/-- The fibre product is graded by the pairs of homogeneous elements of the same degree. -/
noncomputable instance (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    GradedAlgebra ((f.pullback g).grading fun p ↦ (ℬ p).prod (𝒞 p)) :=
  Subalgebra.gradedAlgebra (f.isHomogeneous_pullback g)

/-- The coordinatewise differential preserves the fibre product. -/
theorem prodMap_mem_pullback (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) {x : B × C}
    (hx : x ∈ f.pullback g) : dB.prodMap dC x ∈ f.pullback g := by
  rw [mem_pullback] at hx ⊢
  simp only [LinearMap.prodMap_apply, ← map_d, hx]

/-- The fibre product of two morphisms of differential graded algebras is a differential graded
algebra under the coordinatewise differential. -/
theorem isDGAlgebra_pullback (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    IsDGAlgebra ((f.pullback g).grading fun p ↦ (ℬ p).prod (𝒞 p))
      ((dB.prodMap dC).restrict (p := (f.pullback g).toSubmodule)
        (q := (f.pullback g).toSubmodule) fun _ ↦ f.prodMap_mem_pullback g) :=
  (hB.prod hC).restrict _

/-- The fibre product of two graded-commutative differential graded algebras is
graded-commutative: homogeneous elements `x` and `y` of degrees `p` and `q` satisfy
`x * y = (-1) ^ (p * q) • (y * x)`, since they do so coordinatewise. -/
theorem mul_eq_negOnePow_smul_mul_of_mem_pullback (f : DGAlgHom hB hD) (g : DGAlgHom hC hD)
    (hBc : ∀ {p q : ℤ} {a b : B}, a ∈ ℬ p → b ∈ ℬ q → a * b = (p * q).negOnePow • (b * a))
    (hCc : ∀ {p q : ℤ} {a b : C}, a ∈ 𝒞 p → b ∈ 𝒞 q → a * b = (p * q).negOnePow • (b * a))
    {p q : ℤ} {x y : f.pullback g}
    (hx : x ∈ (f.pullback g).grading (fun p ↦ (ℬ p).prod (𝒞 p)) p)
    (hy : y ∈ (f.pullback g).grading (fun p ↦ (ℬ p).prod (𝒞 p)) q) :
    x * y = (p * q).negOnePow • (y * x) := by
  rw [Subalgebra.mem_grading_iff, Submodule.mem_prod] at hx hy
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simpa [Units.smul_def] using hBc hx.1 hy.1
  · simpa [Units.smul_def] using hCc hx.2 hy.2

/-- The first projection `B ×_D C → B`. -/
noncomputable def pullbackFst (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    DGAlgHom (f.isDGAlgebra_pullback g) hB :=
  (fst hB hC).comp (subalgebraVal (hB.prod hC) _)

/-- The second projection `B ×_D C → C`. -/
noncomputable def pullbackSnd (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    DGAlgHom (f.isDGAlgebra_pullback g) hC :=
  (snd hB hC).comp (subalgebraVal (hB.prod hC) _)

@[simp]
theorem pullbackFst_apply (f : DGAlgHom hB hD) (g : DGAlgHom hC hD)
    (x : f.pullback g) : f.pullbackFst g x = (x : B × C).1 := by
  simp [pullbackFst]

@[simp]
theorem pullbackSnd_apply (f : DGAlgHom hB hD) (g : DGAlgHom hC hD)
    (x : f.pullback g) : f.pullbackSnd g x = (x : B × C).2 := by
  simp [pullbackSnd]

/-- The fibre product square commutes. -/
theorem pullback_comm_sq (f : DGAlgHom hB hD) (g : DGAlgHom hC hD) :
    f.comp (f.pullbackFst g) = g.comp (f.pullbackSnd g) :=
  DGAlgHom.ext fun x ↦ by
    rw [comp_apply, comp_apply, pullbackFst_apply, pullbackSnd_apply]
    exact mem_pullback.1 x.property

section Lift

variable {f : DGAlgHom hB hD} {g : DGAlgHom hC hD}

/-- Two morphisms `u : A → B` and `v : A → C` which agree in `D` give a morphism
`A → B ×_D C`. -/
noncomputable def pullbackLift (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : DGAlgHom hA (f.isDGAlgebra_pullback g) :=
  (u.prod v).codRestrict (f.pullback g) (fun _ ↦ f.prodMap_mem_pullback g) fun a ↦ by
    simpa using DFunLike.congr_fun h a

@[simp]
theorem coe_pullbackLift_apply (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) (a : A) :
    (pullbackLift u v h a : B × C) = (u a, v a) := by
  simp [pullbackLift]

@[simp]
theorem pullbackFst_comp_pullbackLift (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : (f.pullbackFst g).comp (pullbackLift u v h) = u :=
  DGAlgHom.ext fun _ ↦ by simp

@[simp]
theorem pullbackSnd_comp_pullbackLift (u : DGAlgHom hA hB) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : (f.pullbackSnd g).comp (pullbackLift u v h) = v :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Two morphisms into a fibre product are equal when both of their components are. -/
@[ext]
theorem pullback_hom_ext {u v : DGAlgHom hA (f.isDGAlgebra_pullback g)}
    (h₁ : (f.pullbackFst g).comp u = (f.pullbackFst g).comp v)
    (h₂ : (f.pullbackSnd g).comp u = (f.pullbackSnd g).comp v) : u = v :=
  DGAlgHom.ext fun a ↦ Subtype.ext <| Prod.ext
    (by simpa using DFunLike.congr_fun h₁ a) (by simpa using DFunLike.congr_fun h₂ a)

end Lift

/-- Surjections are stable under pullback: if `g` is surjective, so is `B ×_D C → B`. -/
theorem pullbackFst_surjective (f : DGAlgHom hB hD) {g : DGAlgHom hC hD}
    (hg : Function.Surjective g) : Function.Surjective (f.pullbackFst g) := fun b ↦ by
  obtain ⟨⟨x, hx⟩, hb⟩ :=
    AlgHom.surjective_pullbackFst_of_surjective f.toAlgHom g.toAlgHom (by simpa using hg) b
  exact ⟨⟨x, by simpa [AlgHom.mem_equalizer] using hx⟩, by simpa using hb⟩

/-- **Surjective quasi-isomorphisms are stable under pullback**: if `g : C → D` is a surjective
quasi-isomorphism, then `B ×_D C → B` is a quasi-isomorphism. It is surjective by
`TauCeti.DGAlgHom.pullbackFst_surjective`. -/
theorem pullbackFst_cohomologyMap_bijective (f : DGAlgHom hB hD) {g : DGAlgHom hC hD}
    (hg : Function.Surjective g) (hgc : Function.Bijective g.cohomologyMap) :
    Function.Bijective (f.pullbackFst g).cohomologyMap := by
  refine (bijective_cohomologyMap_iff_forall_cycles _).2 ⟨fun b hb ↦ ?_, ?_⟩
  · -- `f b` is a cycle of `D`, so it lifts to a cycle `c` of `C`.
    obtain ⟨c, hc, hgc'⟩ := g.exists_d_eq_and_apply_eq hg hgc (map_zero dC) (c := f b)
      (by rw [f.map_d, hB.mem_cycles.1 hb, map_zero, map_zero])
    refine ⟨⟨(b, c), mem_pullback.2 hgc'.symm⟩, ?_, by simp⟩
    rw [(hB.prod hC).mem_cycles_restrict_iff, LinearMap.prodMap_apply, hB.mem_cycles.1 hb, hc,
      Prod.mk_zero_zero]
  · -- If `b = dB b'`, then `c` is the boundary of some `c'` over `f b'`.
    rintro ⟨⟨b, c⟩, hbc⟩ hz ⟨b', hb'⟩
    rw [(hB.prod hC).mem_cycles_restrict_iff, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hz
    rw [pullbackFst_apply] at hb'
    obtain ⟨c', hc', hgc'⟩ := g.exists_d_eq_and_apply_eq hg hgc (z := c) hz.2
      (c := f b') (by rw [f.map_d, hb']; exact mem_pullback.1 hbc)
    exact ⟨⟨(b', c'), mem_pullback.2 hgc'.symm⟩, Subtype.ext (by
      rw [Subalgebra.coe_linearMapRestrict_apply, LinearMap.prodMap_apply, hb', hc'])⟩

/-- If `g : C → D` is a surjective quasi-isomorphism, a morphism `A → B ×_D C` is a
quasi-isomorphism as soon as its component `A → B` is one. -/
theorem pullbackLift_cohomologyMap_bijective {f : DGAlgHom hB hD} {g : DGAlgHom hC hD}
    (hg : Function.Surjective g) (hgc : Function.Bijective g.cohomologyMap)
    {u : DGAlgHom hA hB} (hu : Function.Bijective u.cohomologyMap) (v : DGAlgHom hA hC)
    (h : f.comp u = g.comp v) : Function.Bijective (pullbackLift u v h).cohomologyMap := by
  refine ((f.pullbackFst_cohomologyMap_bijective hg hgc).of_comp_iff' _).1 ?_
  convert hu
  ext x
  rw [Function.comp_apply, ← GradedAlgHom.comp_apply, ← cohomologyMap_comp,
    pullbackFst_comp_pullbackLift]

end TauCeti.DGAlgHom

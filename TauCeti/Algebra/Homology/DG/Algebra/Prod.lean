/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Prod
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import Mathlib.LinearAlgebra.Prod

/-!
# Coordinatewise products of differential graded algebras

The product pieces and coordinatewise differential give a DG algebra on `A × B`.
Its projections and the pairing of two DG algebra maps are DG algebra maps, with the
usual projection formulas. The product `f × g` of two DG algebra maps is a quasi-isomorphism when
`f` and `g` are, since cycles and boundaries of a product are computed coordinatewise.
-/

public section

namespace TauCeti

variable {R A B C : Type*} [CommRing R] [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}

/-- The coordinatewise differential gives the product a DG algebra structure. -/
theorem IsDGAlgebra.prod (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    IsDGAlgebra (fun p ↦ (𝒜 p).prod (ℬ p)) (dA.prodMap dB) where
  map_mem ha := ⟨hA.map_mem ha.1, hB.map_mem ha.2⟩
  sq_zero a := Prod.ext (hA.sq_zero a.1) (hB.sq_zero a.2)
  leibniz ha b := Prod.ext (hA.leibniz ha.1 b.1) (hB.leibniz ha.2 b.2)

namespace DGAlgHom

/-- The first projection of a product of DG algebras. -/
def fst (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) : DGAlgHom (hA.prod hB) hA where
  toAlgHom := AlgHom.fst R A B
  map_mem ha := ha.1
  map_d' _ := rfl

/-- The second projection of a product of DG algebras. -/
def snd (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) : DGAlgHom (hA.prod hB) hB where
  toAlgHom := AlgHom.snd R A B
  map_mem ha := ha.2
  map_d' _ := rfl

@[simp]
theorem fst_apply (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (a : A × B) :
    fst hA hB a = a.1 := (rfl)

@[simp]
theorem snd_apply (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (a : A × B) :
    snd hA hB a = a.2 := (rfl)

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}

/-- Pair two DG algebra maps with a common source. -/
def prod (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) : DGAlgHom hA (hB.prod hC) where
  toAlgHom := f.toGradedAlgHom.toAlgHom.prod g.toGradedAlgHom.toAlgHom
  map_mem ha := ⟨f.map_mem ha, g.map_mem ha⟩
  map_d' a := Prod.ext (f.map_d a) (g.map_d a)

@[simp]
theorem prod_apply (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) (a : A) :
    f.prod g a = (f a, g a) := (rfl)

@[simp]
theorem fst_comp_prod (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) :
    (fst hB hC).comp (f.prod g) = f := by
  apply DGAlgHom.ext
  intro a
  simp

@[simp]
theorem snd_comp_prod (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) :
    (snd hB hC).comp (f.prod g) = g := by
  apply DGAlgHom.ext
  intro a
  simp

/-- A map into a product is recovered from its two projection composites. -/
@[simp]
theorem prod_unique (f : DGAlgHom hA (hB.prod hC)) :
    ((fst hB hC).comp f).prod ((snd hB hC).comp f) = f := by
  apply DGAlgHom.ext
  intro a
  simp

/-- Two maps into a product are equal when both projection composites are equal. -/
@[ext]
theorem prod_ext {f g : DGAlgHom hA (hB.prod hC)}
    (hfst : (fst hB hC).comp f = (fst hB hC).comp g)
    (hsnd : (snd hB hC).comp f = (snd hB hC).comp g) : f = g := by
  rw [← prod_unique f, ← prod_unique g, hfst, hsnd]

section ProdMap

variable {D : Type*} [Ring D] [Algebra R D] {𝒟 : ℤ → Submodule R D} [GradedAlgebra 𝒟]
  {dD : D →ₗ[R] D} {hD : IsDGAlgebra 𝒟 dD}

/-- The product `f × g : A × B → C × D` of two DG algebra maps, acting coordinatewise. -/
noncomputable def prodMap (f : DGAlgHom hA hC) (g : DGAlgHom hB hD) :
    DGAlgHom (hA.prod hB) (hC.prod hD) :=
  (f.comp (fst hA hB)).prod (g.comp (snd hA hB))

@[simp]
theorem prodMap_apply (f : DGAlgHom hA hC) (g : DGAlgHom hB hD) (x : A × B) :
    f.prodMap g x = (f x.1, g x.2) := by
  simp [prodMap]

@[simp]
theorem fst_comp_prodMap (f : DGAlgHom hA hC) (g : DGAlgHom hB hD) :
    (fst hC hD).comp (f.prodMap g) = f.comp (fst hA hB) :=
  fst_comp_prod _ _

@[simp]
theorem snd_comp_prodMap (f : DGAlgHom hA hC) (g : DGAlgHom hB hD) :
    (snd hC hD).comp (f.prodMap g) = g.comp (snd hA hB) :=
  snd_comp_prod _ _

/-- The product of two identity morphisms is the identity. -/
@[simp]
theorem prodMap_id : (DGAlgHom.id hA).prodMap (DGAlgHom.id hB) = DGAlgHom.id (hA.prod hB) :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Products of DG algebra maps compose coordinatewise. -/
theorem prodMap_comp {E F : Type*} [Ring E] [Ring F] [Algebra R E] [Algebra R F]
    {ℰ : ℤ → Submodule R E} {ℱ : ℤ → Submodule R F} [GradedAlgebra ℰ] [GradedAlgebra ℱ]
    {dE : E →ₗ[R] E} {dF : F →ₗ[R] F} {hE : IsDGAlgebra ℰ dE} {hF : IsDGAlgebra ℱ dF}
    (f' : DGAlgHom hC hE) (f : DGAlgHom hA hC) (g' : DGAlgHom hD hF) (g : DGAlgHom hB hD) :
    (f'.comp f).prodMap (g'.comp g) = (f'.prodMap g').comp (f.prodMap g) :=
  DGAlgHom.ext fun _ ↦ by simp

/-- The product of two surjective DG algebra maps is surjective. -/
theorem prodMap_surjective {f : DGAlgHom hA hC} {g : DGAlgHom hB hD}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (f.prodMap g) :=
  fun y ↦ (hf.prodMap hg y).imp fun x hx ↦ (prodMap_apply f g x).trans hx

/-- The product of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem prodMap_cohomologyMap_bijective {f : DGAlgHom hA hC} {g : DGAlgHom hB hD}
    (hf : Function.Bijective f.cohomologyMap) (hg : Function.Bijective g.cohomologyMap) :
    Function.Bijective (f.prodMap g).cohomologyMap := by
  obtain ⟨hfs, hfi⟩ := f.bijective_cohomologyMap_iff_forall_cycles.1 hf
  obtain ⟨hgs, hgi⟩ := g.bijective_cohomologyMap_iff_forall_cycles.1 hg
  refine (f.prodMap g).bijective_cohomologyMap_iff_forall_cycles.2
    ⟨fun ⟨y₁, y₂⟩ hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [(hC.prod hD).mem_cycles, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hy
    obtain ⟨a, ha, c, hc⟩ := hfs y₁ (hC.mem_cycles.2 hy.1)
    obtain ⟨b, hb, d, hd⟩ := hgs y₂ (hD.mem_cycles.2 hy.2)
    refine ⟨(a, b), ?_, (c, d), ?_⟩
    · rw [(hA.prod hB).mem_cycles, LinearMap.prodMap_apply, hA.mem_cycles.1 ha,
        hB.mem_cycles.1 hb, Prod.mk_zero_zero]
    · rw [LinearMap.prodMap_apply, hc, hd, prodMap_apply, Prod.mk_sub_mk]
  · rintro ⟨⟨c, d⟩, hcd⟩
    rw [(hA.prod hB).mem_cycles, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hx
    rw [LinearMap.prodMap_apply, prodMap_apply, Prod.mk.injEq] at hcd
    obtain ⟨a, ha⟩ := hfi x.1 (hA.mem_cycles.2 hx.1) ⟨c, hcd.1⟩
    obtain ⟨b, hb⟩ := hgi x.2 (hB.mem_cycles.2 hx.2) ⟨d, hcd.2⟩
    exact ⟨(a, b), by simp [ha, hb]⟩

end ProdMap

end DGAlgHom
end TauCeti

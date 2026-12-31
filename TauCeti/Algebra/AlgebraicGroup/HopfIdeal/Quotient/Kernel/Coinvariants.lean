/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Functions on a faithfully flat quotient

For a faithfully flat morphism `f : H ⟶ K` of commutative Hopf algebras, the functions on
`Spec K` invariant under its scheme-theoretic kernel are exactly the functions pulled back
from `Spec H`. In coordinates, `(kernelHopfIdeal f).coinvariants = f.hom.toAlgHom.range`.
This is the coordinate exactness statement for a faithfully flat quotient of affine groups.
No finite presentation or smoothness hypothesis is needed.

More generally, the equality holds whenever the coordinate map satisfies
`Algebra.IsEffective`, for instance when it has a retraction
(`CommHopfAlgCat.Hom.coinvariants_kernelHopfIdeal_eq_range_of_leftInverse`). In that case the
image of the section is a complement of the kernel: restriction along the section is bijective
on the invariant functions
(`CommHopfAlgCat.Hom.bijective_mkₐ_comp_val_coinvariants_kernelHopfIdeal_of_leftInverse`). The
kernel-invariance characterization identifies invariant functions with functions constant on
fibers over every value algebra, connecting the functor-of-points and coordinate-algebra
descriptions of affine-group quotients. As a consequence, a faithfully flat morphism `f : H ⟶ K`
satisfies the quotient universal property
`existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat`: a morphism `g : M ⟶ K` factors
uniquely through `f` iff `kernelHopfIdeal g ≤ kernelHopfIdeal f`. So such a quotient is determined
by its kernel, up to a unique isomorphism
(`existsUnique_iso_of_kernelHopfIdeal_eq_of_faithfullyFlat`).

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.3.
* J. S. Milne, *Algebraic Groups* (2017), §5.c.
* Mathlib's `Algebra.IsEffective.eqLocus_includeLeft_includeRight`,
  `Algebra.IsEffective.of_faithfullyFlat` and `Algebra.IsEffective.of_section`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- A function invariant under the kernel takes the same value on points with the same image,
over a value algebra in any universe. -/
theorem ofConv_apply_eq_of_mem_coinvariants_kernelHopfIdeal (f : H ⟶ K) {x : K}
    (hx : x ∈ (kernelHopfIdeal f).coinvariants) {A : CommAlgCat.{w} R}
    (g g' : HopfAlgebra.points (R := R) (H := K) A)
    (hgg' : (CommHopfAlgCat.Hom.mapPointsFunctor f).app A g =
      (CommHopfAlgCat.Hom.mapPointsFunctor f).app A g') :
    g.ofConv x = g'.ofConv x := by
  have hn : g⁻¹ * g' ∈ quotientPointsSubgroup K (kernelHopfIdeal f) A := by
    apply (mapPointsFunctor_app_eq_one_iff f A _).mp
    rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
    exact ((CommHopfAlgCat.Hom.mapPointsFunctor f).app A).hom.eq_iff.mp hgg'.symm
  simpa only [mul_inv_cancel_left] using
    (HopfIdeal.ofConv_mul_apply_of_mem_coinvariants hx g hn).symm

/-- A function is invariant under the kernel exactly when it takes the same value on any two
points with the same image, over every value algebra in the coordinate algebras' universe. -/
theorem mem_coinvariants_kernelHopfIdeal_iff (f : H ⟶ K) (x : K) :
    x ∈ (kernelHopfIdeal f).coinvariants ↔
      ∀ (A : CommAlgCat.{v} R) (g g' : HopfAlgebra.points (R := R) (H := K) A),
        (CommHopfAlgCat.Hom.mapPointsFunctor f).app A g = (CommHopfAlgCat.Hom.mapPointsFunctor
          f).app A g' →
          g.ofConv x = g'.ofConv x := by
  constructor
  · intro hx A g g' hgg'
    exact ofConv_apply_eq_of_mem_coinvariants_kernelHopfIdeal f hx g g' hgg'
  · intro hx
    apply HopfIdeal.mem_coinvariants_iff_forall_mul.mpr
    intro A g n hn
    apply hx A (g * n) g
    simp only [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply]
    apply (BialgHom.mapDomain (A := A) f.hom).eq_iff.mpr
    simpa only [inv_mul_cancel_left, MonoidHom.mem_ker, BialgHom.mapDomain_apply] using
      (mapPointsFunctor_app_eq_one_iff f A n).mpr hn

/-- If the coordinate map is effective, the functions invariant under its kernel are precisely
the pullbacks of functions on its target. -/
theorem coinvariants_kernelHopfIdeal_eq_range_of_isEffective (f : H ⟶ K)
    (hf : letI := f.hom.toAlgHom.toAlgebra; Algebra.IsEffective H K) :
    (kernelHopfIdeal f).coinvariants = f.hom.toAlgHom.range := by
  let : Algebra H K := f.hom.toAlgHom.toAlgebra
  ext x
  constructor
  · intro hx
    let A : CommAlgCat.{v} R := CommAlgCat.of R (K ⊗[H] K)
    let g : HopfAlgebra.points (R := R) (H := K) A :=
      toConv Algebra.TensorProduct.includeLeft
    let g' : HopfAlgebra.points (R := R) (H := K) A :=
      toConv (Algebra.TensorProduct.includeRight.restrictScalars R)
    have hgg' : (CommHopfAlgCat.Hom.mapPointsFunctor f).app A g =
      (CommHopfAlgCat.Hom.mapPointsFunctor f).app A g' := by
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
        CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
      apply ofConv_injective
      ext a
      exact RingHom.congr_fun
        (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
          (R := H) (A := K) (B := K)) a
    have heq := (mem_coinvariants_kernelHopfIdeal_iff f x).mp hx A g g' hgg'
    dsimp only [g, g', A, ofConv_toConv, AlgHom.restrictScalars_apply] at heq
    have hx' : x ∈ Set.range (algebraMap H K) := by
      rw [← Algebra.IsEffective.eqLocus_includeLeft_includeRight hf]
      apply RingHom.mem_eqLocus.mpr
      simpa only [Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using heq
    simpa only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Set.mem_range, AlgHom.mem_range] using hx'
  · rintro ⟨a, rfl⟩
    apply (mem_coinvariants_kernelHopfIdeal_iff f _).mpr
    intro A g g' hgg'
    simpa only [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, BialgHom.coe_toAlgHom] using
      congrArg (fun p : HopfAlgebra.points (R := R) (H := H) A ↦ p.ofConv a) hgg'

/-- The functions invariant under the kernel of a faithfully flat affine-group morphism are
precisely the pullbacks of functions on its target. -/
@[simp]
theorem coinvariants_kernelHopfIdeal_eq_range (f : H ⟶ K)
    (hf : (f.hom.toAlgHom : H →+* K).FaithfullyFlat) :
    (kernelHopfIdeal f).coinvariants = f.hom.toAlgHom.range := by
  let : Algebra H K := f.hom.toAlgHom.toAlgebra
  let : Module.FaithfullyFlat H K := hf
  exact coinvariants_kernelHopfIdeal_eq_range_of_isEffective f
    (Algebra.IsEffective.of_faithfullyFlat H K)

/-- A faithfully flat affine-group morphism identifies its target with the represented
quotient by its kernel. More generally, the canonical factorization through the coinvariants
of any normal ideal equal to the kernel is bijective on coordinate algebras. -/
theorem bijective_liftCoinvariants_of_faithfullyFlat
    {I : HopfIdeal R K} [Module.Flat R K] [Module.Flat R I.coinvariants]
    [Module.Flat R (K ⧸ Subalgebra.toSubmodule I.coinvariants)]
    (hI : I.IsNormal) (f : H ⟶ K)
    (hf : (f.hom.toAlgHom : H →+* K).FaithfullyFlat)
    (hker : kernelHopfIdeal f = I) :
    Function.Bijective (liftCoinvariants hI f hker.le).hom := by
  constructor
  · intro x y hxy
    apply hf.injective
    exact (coe_liftCoinvariants_apply hI f hker.le x).symm.trans
      ((congrArg Subtype.val hxy).trans (coe_liftCoinvariants_apply hI f hker.le y))
  · intro x
    have hx : (x : K) ∈ f.hom.toAlgHom.range := by
      rw [← coinvariants_kernelHopfIdeal_eq_range f hf, hker]
      exact x.property
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, Subtype.ext ?_⟩
    exact (coe_liftCoinvariants_apply hI f hker.le y).trans hy

/-- A faithfully flat affine-group morphism satisfies the quotient universal property with respect
to its scheme-theoretic kernel: a morphism `g : M ⟶ K` factors uniquely through `f : H ⟶ K` iff
`kernelHopfIdeal g ≤ kernelHopfIdeal f`. -/
theorem existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat
    {M : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) (g : M ⟶ K)
    (hf : (f.hom.toAlgHom : H →+* K).FaithfullyFlat) :
    (∃! ψ : M ⟶ H, ψ ≫ f = g) ↔ kernelHopfIdeal g ≤ kernelHopfIdeal f := by
  refine ⟨fun ⟨ψ, hψ, _⟩ ↦ hψ ▸ kernelHopfIdeal_comp_le ψ f, fun hg ↦ ?_⟩
  -- The values of `g` are invariant under the kernel of `f`, so they lie in the range of `f`.
  have hrange (x : M) : g.hom.toAlgHom x ∈ f.hom.toAlgHom.range := by
    rw [← coinvariants_kernelHopfIdeal_eq_range f hf]
    exact (HopfIdeal.forall_hom_mem_coinvariants_iff g).mpr hg x
  have hinj : Function.Injective f.hom.toAlgHom := hf.injective
  let e := AlgEquiv.ofInjective f.hom.toAlgHom hinj
  let g' := g.hom.toAlgHom.codRestrict f.hom.toAlgHom.range hrange
  let ψ : M →ₐ[R] H := e.symm.toAlgHom.comp g'
  have hψ : f.hom.toAlgHom.comp ψ = g.hom.toAlgHom := AlgHom.ext fun x ↦ by
    have hx : ψ x = e.symm (g' x) := by rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [AlgHom.comp_apply, hx, ← AlgEquiv.ofInjective_apply _ hinj, AlgEquiv.apply_symm_apply,
      AlgHom.coe_codRestrict]
  -- `f ⊗ f` is injective, so `ψ` is compatible with the comultiplications because `f` and `g` are.
  have hff : Function.Injective (Algebra.TensorProduct.map f.hom.toAlgHom f.hom.toAlgHom) :=
    (hf.tensorProductMap hf).injective
  let ψ₀ : M ⟶ H := _root_.CommHopfAlgCat.ofHom (BialgHom.ofAlgHom ψ
    (by rw [← BialgHom.counitAlgHom_comp f.hom, AlgHom.comp_assoc, hψ, BialgHom.counitAlgHom_comp])
    (AlgHom.cancel_left hff |>.mp <| by
      rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hψ, BialgHom.map_comp_comulAlgHom,
        ← AlgHom.comp_assoc, BialgHom.map_comp_comulAlgHom, AlgHom.comp_assoc, hψ]))
  -- By definition, the map underlying `ψ₀ ≫ f` is the composite of `ψ` and `f`.
  have hψ₀ : ψ₀ ≫ f = g := _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦
    DFunLike.congr_fun hψ x
  exact ⟨ψ₀, hψ₀, fun ψ hψ ↦ _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦
    hf.injective
      (DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom (hψ.trans hψ₀.symm)) x))⟩

/-- **A faithfully flat quotient is determined by its kernel.** If two faithfully flat
affine-group morphisms from the same group have the same scheme-theoretic kernel, then their targets
are isomorphic by a unique isomorphism that is compatible with the two morphisms. -/
theorem existsUnique_iso_of_kernelHopfIdeal_eq_of_faithfullyFlat
    {H' : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) (f' : H' ⟶ K)
    (hf : (f.hom.toAlgHom : H →+* K).FaithfullyFlat)
    (hf' : (f'.hom.toAlgHom : H' →+* K).FaithfullyFlat)
    (h : kernelHopfIdeal f = kernelHopfIdeal f') : ∃! e : H ≅ H', e.hom ≫ f' = f := by
  have : Mono f := ConcreteCategory.mono_of_injective f hf.injective
  have : Mono f' := ConcreteCategory.mono_of_injective f' hf'.injective
  obtain ⟨ψ, hψ, -⟩ :=
    (existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat f' f hf').mpr h.le
  obtain ⟨ψ', hψ', -⟩ :=
    (existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat f f' hf).mpr h.ge
  exact ⟨⟨ψ, ψ', by rw [← cancel_mono f, Category.assoc, hψ', hψ, Category.id_comp],
    by rw [← cancel_mono f', Category.assoc, hψ, hψ', Category.id_comp]⟩, hψ,
    fun e he ↦ Iso.ext ((cancel_mono f').mp (he.trans hψ.symm))⟩

end TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.CommHopfAlgCat

universe u v

/-- The functions invariant under the kernel of an affine-group morphism with a section are
precisely the pullbacks of functions on its target: if the coordinate map `f` has a retraction,
the coinvariants of its kernel Hopf ideal are the range of `f`. This holds over every commutative
base ring, with no flatness hypothesis. -/
theorem coinvariants_kernelHopfIdeal_eq_range_of_leftInverse
    {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{v} R} (f : H ⟶ K) (s : K →+* H)
    (hs : Function.LeftInverse s f.hom) :
    (kernelHopfIdeal f).coinvariants = f.hom.toAlgHom.range := by
  let := f.hom.toAlgHom.toAlgebra
  exact coinvariants_kernelHopfIdeal_eq_range_of_isEffective f
    (Algebra.IsEffective.of_section { s with commutes' := hs })

/-- **The image of a section is a complement of the kernel.** If the coordinate map `f` of an
affine-group morphism has a retraction `s`, the coordinate map of a section, then restriction
along the section maps the functions invariant under the kernel bijectively onto the functions on
the image of the section: the composite `K^N → K → K ⧸ ker s` is bijective, where `N` is the
kernel of the morphism. This holds over every commutative base ring. -/
theorem bijective_mkₐ_comp_val_coinvariants_kernelHopfIdeal_of_leftInverse
    {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{v} R} (f : H ⟶ K) (s : K →+* H)
    (hs : Function.LeftInverse s f.hom) :
    Function.Bijective
      ((Ideal.Quotient.mkₐ R (RingHom.ker s)).comp (kernelHopfIdeal f).coinvariants.val) := by
  have hrange (x : K) : x ∈ (kernelHopfIdeal f).coinvariants ↔ ∃ z, f.hom z = x := by
    rw [coinvariants_kernelHopfIdeal_eq_range_of_leftInverse f s hs, AlgHom.mem_range,
      BialgHom.coe_toAlgHom]
  -- Two functions have the same class modulo `ker s` exactly when `s` agrees on them.
  have hmk (x y : K) : Ideal.Quotient.mkₐ R (RingHom.ker s) x =
      Ideal.Quotient.mkₐ R (RingHom.ker s) y ↔ s x = s y := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, RingHom.sub_mem_ker_iff]
  -- An invariant function is the pullback of its restriction along the section.
  have hfs (x : (kernelHopfIdeal f).coinvariants) : f.hom (s x) = x := by
    obtain ⟨a, ha⟩ := (hrange x).mp x.property
    rw [← ha, hs a]
  constructor
  · intro x y hxy
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hmk] at hxy
    exact Subtype.ext ((hfs x).symm.trans ((congrArg f.hom hxy).trans (hfs y)))
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ y
    refine ⟨⟨f.hom (s p), (hrange _).mpr ⟨s p, rfl⟩⟩, ?_⟩
    rw [AlgHom.comp_apply, hmk, Subalgebra.coe_val, hs]

/-- An idempotent invariant under the kernel of a faithfully flat affine-group morphism
is the pullback of an idempotent on the target. No finite-type hypothesis is needed. -/
theorem exists_map_eq_of_isIdempotentElem_mem_coinvariants
    {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{v} R} (f : H ⟶ K)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) {e : K}
    (he : IsIdempotentElem e) (hcoinv : e ∈ (kernelHopfIdeal f).coinvariants) :
    ∃ a : H, IsIdempotentElem a ∧ f.hom a = e := by
  rw [coinvariants_kernelHopfIdeal_eq_range f hf] at hcoinv
  obtain ⟨a, ha⟩ := hcoinv
  -- The range witness evaluates the underlying AlgHom; refold the bialgebra morphism.
  change f.hom a = e at ha
  refine ⟨a, ?_, ha⟩
  have hinj : Function.Injective f.hom := hf.injective
  apply hinj
  rw [map_mul, ha]
  exact he

end CommHopfAlgCat.Hom

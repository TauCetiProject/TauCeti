/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Stable.Core
import TauCeti.RingTheory.Ideal.MinimalPrime.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# The image of an orbit map on prime spectra

Let `H` be a commutative Hopf algebra over a commutative ring `R`, and let `A` be a commutative
right `H`-comodule algebra. So the affine group `G = Spec H` acts on `X = Spec A`. The orbit map
`A → H` of a point `q : A → R` gives a map `Spec H → Spec A`. Its image is the orbit of `q`. We show
that this image is stable under translation. We also show that it contains every point `p` for
which the stable core of `p` and the kernel of the orbit map have the same zero locus. The zero
locus of the kernel is the orbit closure of `q`. If going down holds for the projection
`A → A ⊗[R] H`, for example if `H` is flat over `R`, the zero locus of the stable core is the orbit
closure of `p`, see `TauCeti.ComoduleAlgebra.zeroLocus_stableCore_asIdeal`. The result itself does
not need this.

## Main results

* `AlgHom.comap_pointAct_mem_range_comap_orbitAlgHom_iff`: the image of an orbit map is stable under
  translation by points of `G` with values in any commutative `R`-algebra.
* `TauCeti.ComoduleAlgebra.mem_range_comap_orbitAlgHom_of_zeroLocus_stableCore_eq`: a prime ideal
  lies in the image of the orbit map if its stable core and the kernel of the orbit map have the
  same zero locus.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R H A]

/-- **The orbit of `q` is stable under translation**: for a point `u` of `Spec A` and a point `g` of
the group `Spec H`, both with values in a commutative `R`-algebra `T`, and a prime ideal `t` of `T`,
the image of `t` under `u · g` lies in the image of the orbit map of `q` if and only if its image
under `u` does. -/
theorem _root_.AlgHom.comap_pointAct_mem_range_comap_orbitAlgHom_iff {T : Type*} [CommRing T]
    [Algebra R T] (u : A →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) (q : A →ₐ[R] R)
    {t : PrimeSpectrum T} :
    PrimeSpectrum.comap (u.pointAct g : A →+* T) t ∈
        Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H)) ↔
      PrimeSpectrum.comap (u : A →+* T) t ∈
        Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H)) := by
  suffices key : ∀ (u : A →ₐ[R] T) (g : WithConv (H →ₐ[R] T)),
      PrimeSpectrum.comap (u : A →+* T) t ∈
        Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H)) →
      PrimeSpectrum.comap (u.pointAct g : A →+* T) t ∈
        Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H)) by
    refine ⟨fun h ↦ ?_, key u g⟩
    simpa only [← AlgHom.pointAct_mul, mul_inv_cancel, AlgHom.pointAct_one] using
      key (u.pointAct g) g⁻¹ h
  intro u g h
  -- Choose a point of the fibre product of `Spec T` and `Spec H` over `Spec A` that lies over `t`.
  -- From here on `algebraMap A T` is `u` and `algebraMap A H` is the orbit map, by definition.
  algebraize [(u : A →+* T), (orbitAlgHom H q : A →+* H)]
  have : IsScalarTower R A T := .of_algHom u
  have : IsScalarTower R A H := .of_algHom (orbitAlgHom H q)
  rw [← Set.mem_preimage] at h
  obtain ⟨s, rfl⟩ := (PrimeSpectrum.range_comap_algebraMap_tensorProduct (A := A) (B := H)
    (C := T)).ge h
  let i : T →ₐ[R] T ⊗[A] H := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[R] T ⊗[A] H := Algebra.TensorProduct.includeRight.restrictScalars R
  have hij : i.comp u = ((Algebra.ofId R _).comp q).pointAct (toConv j) := by
    rw [← comp_orbitAlgHom]
    exact AlgHom.ext fun a ↦ (Algebra.TensorProduct.tmul_one_eq_one_tmul a)
  have hcomp : i.comp (u.pointAct g) =
      (toConv j * AlgHom.mapValue i g).ofConv.comp (orbitAlgHom H q) := by
    rw [AlgHom.comp_pointAct, hij, ← AlgHom.pointAct_mul, comp_orbitAlgHom, toConv_ofConv]
  refine ⟨PrimeSpectrum.comap ((toConv j * AlgHom.mapValue i g).ofConv : H →+* T ⊗[A] H) s, ?_⟩
  simpa [AlgHom.comp_toRingHom, PrimeSpectrum.comap_comp_apply, i,
    Algebra.TensorProduct.algebraMap_eq_includeLeftRingHom,
    Algebra.TensorProduct.toRingHom_includeLeft] using
    (congrArg (fun f : A →ₐ[R] T ⊗[A] H ↦ PrimeSpectrum.comap (f : A →+* T ⊗[A] H) s) hcomp).symm

/-- **A point whose stable core cuts out the orbit closure of `q` lies in the orbit of `q`**: if the
stable core of a prime ideal `p` of `A` and the kernel of the orbit map `A → H` of `q : A → R` have
the same zero locus, then `p` lies in the image of the orbit map on prime spectra. These zero loci
are the orbit closures of `p` and `q` if `H` is flat over `R`, but the theorem does not need
flatness. -/
theorem mem_range_comap_orbitAlgHom_of_zeroLocus_stableCore_eq {q : A →ₐ[R] R}
    {p : PrimeSpectrum A} (h : PrimeSpectrum.zeroLocus (stableCore R H p.asIdeal : Set A) =
      PrimeSpectrum.zeroLocus (RingHom.ker (orbitAlgHom H q : A →+* H) : Set A)) :
    p ∈ Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H)) := by
  -- Both orbits contain the generic point `P` of a component of the orbit closure through `p`.
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_minimalPrimes_le (stableCore_le (R := R) (H := H) p.asIdeal)
  obtain ⟨Q, hQ, -, hQP⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes
    (I := ⊥) (orbitAlgHom H q : A →+* H) P (by
      rwa [← RingHom.ker_eq_comap_bot, ← Ideal.radical_minimalPrimes,
        ← PrimeSpectrum.zeroLocus_eq_iff.mp h, Ideal.radical_minimalPrimes])
  rw [stableCore_def] at hP
  obtain ⟨T, hT, hTP⟩ := Ideal.exists_minimalPrimes_comap_eq _ P hP
  have hι : ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) : A →+* A ⊗[R] H) =
      algebraMap A (A ⊗[R] H) := by
    rw [Algebra.TensorProduct.toRingHom_includeLeft,
      Algebra.TensorProduct.algebraMap_eq_includeLeftRingHom]
  rw [hι] at hT
  -- The action is a map over `R`, so `T` and `P ≤ p` have the same contraction to `R`.
  have hTR : T.under R ≤ p.asIdeal.under R := fun r hr ↦ by
    rw [Ideal.mem_under] at hr ⊢
    refine hPp ?_
    rw [← hTP, Ideal.mem_comap]
    simpa using hr
  -- So `T` lies over `p` under the projection, and over `P` under the action.
  have hTp : T.under A = p.asIdeal := Ideal.under_eq_of_mem_minimalPrimes_map_of_under_le hT hTR
  let t : PrimeSpectrum (A ⊗[R] H) := ⟨T, hT.isPrime⟩
  -- The points of `Spec A` below are compared by their ideals, see `PrimeSpectrum.comap_asIdeal`.
  have ht := ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)
    |>.comap_pointAct_mem_range_comap_orbitAlgHom_iff
      (toConv Algebra.TensorProduct.includeRight) q (t := t)).mp
    ⟨⟨Q, hQ⟩, PrimeSpectrum.ext (by
      rw [pointAct_includeLeft_includeRight]; exact hQP.trans hTP.symm)⟩
  have htp : PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) t = p :=
    PrimeSpectrum.ext (by rw [PrimeSpectrum.comap_asIdeal, hι, ← Ideal.under_def, hTp])
  rwa [htp] at ht

end TauCeti.ComoduleAlgebra

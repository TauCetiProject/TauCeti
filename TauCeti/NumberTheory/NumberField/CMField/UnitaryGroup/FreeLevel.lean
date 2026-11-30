/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.CongruenceLevel
import TauCeti.NumberTheory.NumberField.UnitaryCongruence
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Free principal levels on framed Hermitian spaces

For a definite Hermitian space over a CM field `E`, all class stabilizers at a level contained
in the principal level of `I` are trivial if `Norm(I) > (2n)^[E:ℚ]`, where `n` is the rank.
The infinite frame conjugates each complex image of a rational isometry to a unitary matrix.
The finite frame transfers the principal-level congruence to the rational isometry. Thus the
trace congruence criterion applies even when the rational Gram matrix is not the identity.
Alternatively, if the finite rational points are discrete, a congruence at one place above an
odd rational prime suffices at the ramification-index depth, with no rank bound. This uses
Minkowski's torsion-free congruence kernel and the fact that projection to one completion detects
rational matrices in any frame. Trivial stabilizers remove the stabilizer denominators in
class-sum pairings.

The class-stabilizer calculation follows `New.Variety.classAut_eq_bot` in
`grh/src/Lib/Shimura/HeckeTower/HeckeData.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`). The congruence bound extends the trace argument of
`NumberField.IsCMField.comap_map_conj_eq_bot` from the standard form to definite framed forms.
The one-place criterion follows the application in
`New.Data.classAut_eq_bot_of_le_levelOf_chosenPlace` in
`grh/src/New/UpperBound/Objects/LiftChains.lean` of the same revision.
-/

public section

open IsDedekindDomain Matrix NumberField Module
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

universe u

variable {E : Type u} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_conj_map_mem_unitaryGroup (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (γ : unitaryGroupOf V.gram) (φ : E →+* ℂ) :
    ∃ u : GL ι ℂ, ((↑u⁻¹ : Matrix ι ι ℂ) * ((γ : GL ι E) : Matrix ι ι E).map φ *
      (u : Matrix ι ι ℂ)) ∈ unitaryGroup ι ℂ := by
  let w := InfinitePlace.mk φ
  let f : InfiniteAdeleRing E →+* ℂ :=
    (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hf (x : InfiniteAdeleRing E) : f (star x) = star (f x) :=
    InfiniteAdeleRing.extensionEmbedding_star_apply x w
  have hf' : f.comp (algebraMap E (InfiniteAdeleRing E)) = w.embedding := by
    ext x
    -- Expose the coordinate of the product ring behind `InfiniteAdeleRing` for the rewrite.
    change InfinitePlace.Completion.extensionEmbedding w
      ((algebraMap E (InfiniteAdeleRing E) x) w) = w.embedding x
    rw [InfiniteAdeleRing.algebraMap_apply, InfinitePlace.Completion.extensionEmbedding_coe]
    rfl
  have h (g : InfiniteAdeleRing E →+* ℂ) (hg : ∀ x, g (star x) = star (g x)) :
      ∃ u : GL ι ℂ, ((↑u⁻¹ : Matrix ι ι ℂ) *
        ((γ : GL ι E) : Matrix ι ι E).map (g.comp (algebraMap E (InfiniteAdeleRing E))) *
        (u : Matrix ι ι ℂ)) ∈ unitaryGroup ι ℂ := by
    refine ⟨GeneralLinearGroup.map g V.frame.1, ?_⟩
    have hγ := (V.infiniteRationalEmbedding γ).property
    simp only [infiniteAdelicUnitaryGroup, Pi.one_apply, Units.val_one, Int.cast_one,
      diagonal_one, unitaryGroupOf_one] at hγ
    have hu := map_mem_unitary g hg (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hγ)
    have hmap : GeneralLinearGroup.map g (V.infiniteRationalEmbedding γ : GL ι _) =
        (GeneralLinearGroup.map g V.frame.1)⁻¹ *
          GeneralLinearGroup.map (g.comp (algebraMap E (InfiniteAdeleRing E))) (γ : GL ι E) *
          GeneralLinearGroup.map g V.frame.1 := by
      simp only [coe_infiniteRationalEmbedding, map_mul, map_inv,
        GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
    have hval {R : Type u} [CommRing R] (e : R →+* ℂ) (a : GL ι R) :
        (↑(GeneralLinearGroup.map e a) : Matrix ι ι ℂ) = a.val.map e :=
      Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply _ i j _
    rw [← hval, hmap] at hu
    simpa only [Units.val_mul, hval] using hu
  rcases InfinitePlace.embedding_mk_eq φ with he | he
  · have he' : w.embedding = φ := he
    simpa only [hf', he'] using h f hf
  · have hc : star w.embedding = φ := (congrArg ComplexEmbedding.conjugate he).trans
      (ComplexEmbedding.involutive_conjugate E φ)
    have hg' : (star f).comp (algebraMap E (InfiniteAdeleRing E)) = φ := by
      ext x
      simpa only [RingHom.comp_apply, RingHom.star_apply] using
        congrArg (fun a : E →+* ℂ ↦ a x) ((congrArg star hf').trans hc)
    simpa only [hg'] using h (star f) (fun x ↦ by simp only [RingHom.star_apply, hf])

/-- Every class stabilizer at a subgroup of a sufficiently deep principal level of a definite
framed space is trivial. The modulus can be any ideal with absolute norm exceeding
`(2 * card ι) ^ finrank ℚ E`. -/
theorem mackeySubgroup_eq_bot_of_le_principalUnitaryLevel
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) {I : Ideal (𝓞 E)}
    (hI : (2 * Fintype.card ι) ^ finrank ℚ E < Ideal.absNorm I)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hJ : J ≤ principalUnitaryLevel E ι I)
    (g : finiteAdelicUnitaryGroup E ι) : mackeySubgroup g J V.finiteRationalPoints = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz ↦ ?_
  obtain ⟨hz, hg⟩ := mem_mackeySubgroup_iff.mp hz
  obtain ⟨γ, hγ⟩ := V.mem_finiteRationalPoints_iff.mp hz
  obtain ⟨k, hk, hcong⟩ := mem_principalUnitaryLevel_iff.mp (hJ hg)
  let x := V.frame.2 * (g : GL ι 𝔸ᶠ[E])
  have hconj : x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ * x =
      FiniteAdeleRing.integralGL E ι k := by
    calc
      _ = (g : GL ι 𝔸ᶠ[E])⁻¹ * (z : GL ι 𝔸ᶠ[E]) * (g : GL ι 𝔸ᶠ[E]) := by
        rw [← hγ]
        simp [x, mul_assoc]
      _ = _ := hk.symm
  have hone : ((γ : GL ι E) : Matrix ι ι E) = 1 :=
    eq_one_of_conj_sub_one_mem_completedIdeal_of_archimedean_unitary
      (γ := (γ : GL ι E).val) (V.exists_conj_map_mem_unitaryGroup γ) hI x fun i j ↦ by
        refine ⟨_, hcong i j, ?_⟩
        have hmap : (↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E)) :
            Matrix ι ι 𝔸ᶠ[E]) = (γ : GL ι E).val.map (algebraMap E 𝔸ᶠ[E]) :=
          Matrix.ext fun a b ↦ GeneralLinearGroup.map_apply _ a b _
        have hentry := congrArg (fun u : GL ι 𝔸ᶠ[E] ↦ (u : Matrix ι ι 𝔸ᶠ[E]) i j) hconj
        simp only [Units.val_mul, hmap, FiniteAdeleRing.integralGL_apply] at hentry
        rw [Matrix.sub_apply, Subalgebra.coe_sub, hentry]
        congr 1
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hγ1 : γ = 1 := Subtype.ext (Units.ext hone)
  exact Subtype.ext (by simpa [hγ1] using hγ.symm)

private theorem eq_one_of_proj_eq_one {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (w : HeightOneSpectrum (𝓞 E)) {x : finiteAdelicUnitaryGroup E ι}
    (hx : x ∈ V.finiteRationalPoints)
    (h : GeneralLinearGroup.map (FiniteAdeleRing.proj E w).toRingHom (x : GL ι 𝔸ᶠ[E]) = 1) :
    x = 1 := by
  obtain ⟨γ, hγ⟩ := V.mem_finiteRationalPoints_iff.mp hx
  let π := GeneralLinearGroup.map (n := ι) (FiniteAdeleRing.proj E w).toRingHom
  let ρ := GeneralLinearGroup.map (n := ι) (algebraMap E (w.adicCompletion E))
  have hcomp (a : GL ι E) : π (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a) = ρ a := by
    simpa only [π, ρ, AlgHom.toRingHom_eq_coe, GeneralLinearGroup.map_comp,
      MonoidHom.comp_apply] using congrArg (fun e ↦ GeneralLinearGroup.map e a)
        (FiniteAdeleRing.proj E w).toAlgHom.comp_algebraMap
  have hrat : ρ (γ : GL ι E) = 1 := by
    have h' : π (x : GL ι 𝔸ᶠ[E]) = 1 := h
    apply (conj_eq_one_iff (a := (π V.frame.2)⁻¹)).mp
    simpa only [← hγ, map_mul, map_inv, hcomp, inv_inv] using h'
  have hγ1 : γ = 1 := by
    apply Subtype.ext
    apply GeneralLinearGroup.map_injective (algebraMap E (w.adicCompletion E)).injective
    simpa only [OneMemClass.coe_one, map_one] using hrat
  have hxr : x = V.finiteRationalEmbedding γ := Subtype.ext
    (hγ.symm.trans (V.coe_finiteRationalEmbedding γ).symm)
  rw [hxr, hγ1, map_one]

private theorem isOfFinOrder_of_mem_integral_stabilizer {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) [DiscreteTopology V.finiteRationalPoints]
    {g x : finiteAdelicUnitaryGroup E ι}
    (hxr : x ∈ V.finiteRationalPoints)
    (hxk : g⁻¹ * x * g ∈ integralAdelicUnitaryGroup E ι) :
    IsOfFinOrder (g⁻¹ * x * g) := by
  let H := mackeySubgroup g (integralAdelicUnitaryGroup E ι) V.finiteRationalPoints
  have : Finite H := V.finiteRationalPoints.finite_mackeySubgroup_of_isCompact _
    (isCompact_integralAdelicUnitaryGroup E ι) g
  have hxh : x ∈ H := mem_mackeySubgroup_iff.mpr ⟨hxr, hxk⟩
  let y : H := ⟨x, hxh⟩
  have hy : IsOfFinOrder y := isOfFinOrder_of_finite y
  have ht : IsOfFinOrder x := (Subgroup.subtype H).isOfFinOrder (x := y) hy
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
    (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ht

/-- If the finite rational points are discrete, every class stabilizer is trivial at a subgroup
of the principal level of a place above an odd rational prime raised to its ramification index.
In particular, archimedean compactness suffices for discreteness. No rank bound or residue-degree
condition is needed. -/
theorem mackeySubgroup_eq_bot_of_odd_prime {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    [DiscreteTopology V.finiteRationalPoints] (w : HeightOneSpectrum (𝓞 E))
    (hp : Odd (TauCeti.rationalPrimeBelow w)) {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : K ≤ principalUnitaryLevel E ι (w.asIdeal ^ w.asIdeal.ramificationIdx ℤ))
    (g : finiteAdelicUnitaryGroup E ι) : mackeySubgroup g K V.finiteRationalPoints = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  obtain ⟨hxr, hxk⟩ := mem_mackeySubgroup_iff.mp hx
  let y : finiteAdelicUnitaryGroup E ι := g⁻¹ * x * g
  have hy : y ∈ principalUnitaryLevel E ι (w.asIdeal ^ w.asIdeal.ramificationIdx ℤ) := hK hxk
  have ht : IsOfFinOrder y := V.isOfFinOrder_of_mem_integral_stabilizer (g := g) (x := x) hxr
    (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hy)
  have hk : (y : GL ι 𝔸ᶠ[E]) ∈
      FiniteAdeleRing.principalLevel E ι (w.asIdeal ^ w.asIdeal.ramificationIdx ℤ) := by
    simpa only [principalUnitaryLevel_def, Subgroup.mem_subgroupOf,
      FiniteAdeleRing.principalLevel_eq_map_ker] using hy
  have htGL : IsOfFinOrder (y : GL ι 𝔸ᶠ[E]) :=
    (Subgroup.subtype (finiteAdelicUnitaryGroup E ι)).isOfFinOrder (x := y) ht
  let π := GeneralLinearGroup.map (n := ι) (FiniteAdeleRing.proj E w).toRingHom
  have hlocal : π (y : GL ι 𝔸ᶠ[E]) = 1 :=
    FiniteAdeleRing.proj_eq_one_of_mem_principalLevel_of_isOfFinOrder w hp hk htGL
  have hx1 : π (x : GL ι 𝔸ᶠ[E]) = 1 := by
    apply (conj_eq_one_iff (a := (π (g : GL ι 𝔸ᶠ[E]))⁻¹)).mp
    simpa only [y, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inv_inv] using hlocal
  exact V.eq_one_of_proj_eq_one w hxr hx1

/-- If the finite rational points are discrete, identity congruence at a single unramified place
above an odd rational prime suffices for trivial class stabilizers. -/
theorem mackeySubgroup_eq_bot_of_unramified {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    [DiscreteTopology V.finiteRationalPoints] (w : HeightOneSpectrum (𝓞 E))
    (hp : Odd (TauCeti.rationalPrimeBelow w)) (he : w.asIdeal.ramificationIdx ℤ = 1)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : K ≤ principalUnitaryLevel E ι w.asIdeal)
    (g : finiteAdelicUnitaryGroup E ι) : mackeySubgroup g K V.finiteRationalPoints = ⊥ :=
  V.mackeySubgroup_eq_bot_of_odd_prime w hp (by simpa only [he, pow_one] using hK) g

end TauCeti.FramedHermitianSpace

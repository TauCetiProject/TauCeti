/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Oper.Miura.DifferentialPolynomial
public import TauCeti.Algebra.Lie.Oper.Miura.GaugeAction
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.RingTheory.DifferentialPolynomial.Screening
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Oper.Miura.Regular
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.PowerSeries.DifferentialEquation.Basic
import TauCeti.RingTheory.PowerSeries.Map

/-!
# The image of the Miura pullback is the intersection of the screening kernels

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero such that `1` is not an eigenvalue of `ad h`. The Miura pullback
(`IsSl2Triple.miuraPullback`) is an injective homomorphism from the differential polynomials in the
coordinates `q j` of the normal form to the differential polynomials in the coordinates `y i` of the
centralizer of `h`. This file computes its image.

**The image consists of the invariants of the infinitesimal gauge action** of the elements of weight
at least `2` (`IsSl2Triple.range_miuraPullback_eq_iInf_kerSubalgebra_gaugeDerivation`). The normal
form is invariant under gauge transformations. Over the dual numbers this says that the
infinitesimal gauge action kills the image. Conversely, let `P` be invariant. The regular Miura
transformation is surjective over the differential polynomials in the `q j`, so the generic normal
form lifts to a family `y` of power series. The constant coefficient of `P(y)` is a differential
polynomial in the `q j`. Its image is `P`, since `P` is constant along the fibres of the Miura
transformation.

**The infinitesimal gauge transformations along suitably normalized simple root vectors are the
screening derivations** (`IsSl2Triple.gaugeDerivation_eq_screening`). Here the triple is principal
and the `y i` are the coordinates with respect to the negatives of the fundamental coweights, that
is `y i = -α_i(u)`, where the `α_i` are the simple roots and `u` is the generic element of the
Cartan subalgebra. The root vector `z` of `α_i` is normalized by the condition that `⁅z, f⁆` is the
coroot of `α_i`, and `c z` acts by `c` times the screening derivation. The element of weight at
least `2` for `z` is `s ⊗ z` with `s' = y_i s` and `s(0) = 1`. The minus sign in `y i = -α_i(u)`
comes from the convention for the screening derivations, which describe the infinitesimal changes
`y j ↦ y j + A j i • s` for the solutions `s` of `s' = y i s` with `s ^ 2 = 0`.

Since the simple root vectors generate the positive nilradical, **the image of the Miura pullback is
the intersection of the kernels of the screening derivations**
(`IsSl2Triple.range_miuraPullback_eq_iInf_kerSubalgebra_screening`), in every split semisimple
type.

## Main results

* `IsSl2Triple.gaugeDerivation_miuraPullback`: the infinitesimal gauge action kills the image of the
  Miura pullback.
* `IsSl2Triple.range_miuraPullback_eq_iInf_kerSubalgebra_gaugeDerivation`: the image of the
  Miura pullback is the algebra of invariants.
* `IsSl2Triple.gaugeDerivation_eq_screening`: the screening derivations are infinitesimal gauge
  transformations.
* `IsSl2Triple.range_miuraPullback_eq_iInf_kerSubalgebra_screening`: the image of the Miura
  pullback is the intersection of the kernels of the screening derivations. In particular the
  screening derivations kill the Miura pullbacks (`IsSl2Triple.screening_miuraPullback`).

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1–8.2.3, Proposition 8.2.3.
-/

public section

open LieAlgebra TauCeti TauCeti.DifferentialPolynomial
open scoped TensorProduct PowerSeries

namespace IsSl2Triple

section General

variable {K 𝔤 μ ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f) [Fintype μ] [Fintype ν]
  (p : Module.Basis ν K (ad K 𝔤 e).ker) (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥)
  (a : Module.Basis μ K ((ad K 𝔤 h).eigenspace 0))

omit [CharZero K] [FiniteDimensional K 𝔤] [Fintype μ] in
private theorem coe_mem_ofEigenspaceAd_layer_zero (j : μ) :
    (a j : 𝔤) ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 :=
  LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero h (a j).property

/-- The value of the Miura pullback at a point, in terms of the connection there. -/
private theorem apply_miuraPullback_eq {B : Type*} [CommRing B] [Algebra K B]
    (ψ : DifferentialPolynomial K μ →ₐ[K] B) (P : DifferentialPolynomial K ν) :
    ψ (t.miuraPullback p (fun j ↦ (a j : 𝔤)) P) = PowerSeries.constantCoeff
      (lift (PowerSeries.derivative.restrictScalars K)
        (t.normalFormCoordinates (PowerSeries.derivative.restrictScalars K) p
          (ExtendScalars.map (PowerSeries.mapAlgHom ψ) LieHom.id
            (genericMiuraConnection f fun j ↦ (a j : 𝔤)))) P) := by
  rw [genericMiuraConnection_def, map_sliceConnection,
    ← t.lift_miuraPullback p _ (coe_mem_ofEigenspaceAd_layer_zero a),
    ← map_lift _ (PowerSeries.mapAlgHom ψ) fun F ↦
      (PowerSeries.derivative_restrictScalars_mapAlgHom ψ F).symm,
    lift_formalTaylor]
  simp [PowerSeries.mapAlgHom_apply]

/-- The Miura pullback takes values in the invariants of the infinitesimal gauge action. -/
@[simp]
theorem gaugeDerivation_miuraPullback
    (z : (LieFiltration.ofEigenspaceAd K h).layerLieSubalgebra 2 zero_le_two)
    (P : DifferentialPolynomial K ν) :
    t.gaugeDerivation h1 a z (t.miuraPullback p (fun j ↦ (a j : 𝔤)) P) = 0 := by
  obtain ⟨x, hx, -, hxD⟩ := (t.gaugeDerivation_eq_iff h1 a (z := z)).1 rfl
  -- Compare the points `ι : Q ↦ Q` and `φ : Q ↦ Q + ε D Q` over the dual numbers.
  let ι := TrivSqZeroExt.inlAlgHom K (DifferentialPolynomial K μ) (DifferentialPolynomial K μ)
  let φ : DifferentialPolynomial K μ →ₐ[K] DualNumber (DifferentialPolynomial K μ) :=
    (derivationToTrivSqZeroExtEquivLift K _ (DifferentialPolynomial K μ)
      (t.gaugeDerivation h1 a z)).val
  have hφ (Q : DifferentialPolynomial K μ) :
      φ Q = ι Q + DualNumber.eps * ι (t.gaugeDerivation h1 a z Q) := by
    ext <;> simp [φ, ι]
  suffices h : φ (t.miuraPullback p (fun j ↦ (a j : 𝔤)) P) =
      ι (t.miuraPullback p (fun j ↦ (a j : 𝔤)) P) by
    simpa [φ, ι] using congrArg TrivSqZeroExt.snd h
  -- The connections at the two points differ by a gauge transformation.
  have hιx : ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id x ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange
        (DualNumber (DifferentialPolynomial K μ))⟦X⟧ :=
    ExtendScalars.map_mem_baseChange _ le_rfl hx
  rw [t.apply_miuraPullback_eq p a φ, Derivation.map_eq_expGauge
      (PowerSeries.derivative_restrictScalars_mapAlgHom ι) (by simp)
      (by rw [← map_pow, sq, DualNumber.eps_mul_eps, map_zero])
      (Derivation.mapAlgHom_eq_add_C_mul hφ) hxD,
    t.normalFormCoordinates_expGauge _ p (Submodule.smul_mem _ _ (neg_mem hιx)),
    ← t.apply_miuraPullback_eq p a ι]

/-- **The image of the Miura pullback consists of the invariants of the infinitesimal gauge
action.** Let `1` not be an eigenvalue of `ad h` and let `a` be a basis of the centralizer of `h`. A
differential polynomial in the coordinates of the centralizer is a differential polynomial in the
coordinates of the normal form if and only if it is killed by the derivations attached to the
elements of weight at least `2`. -/
theorem range_miuraPullback_eq_iInf_kerSubalgebra_gaugeDerivation :
    (t.miuraPullback p fun j ↦ (a j : 𝔤)).range =
      ⨅ z, (t.gaugeDerivation h1 a z).kerSubalgebra := by
  refine le_antisymm ?_ fun P hP ↦ ?_
  · rintro _ ⟨P, rfl⟩
    exact Algebra.mem_iInf.2 fun z ↦ Derivation.mem_kerSubalgebra.2 <|
      t.gaugeDerivation_miuraPullback p h1 a z P
  -- Lift the universal family `q` of normal forms to a family `y`, and take the value of `P` there.
  obtain ⟨y, hy⟩ := t.exists_normalFormCoordinates_sliceConnection_eq p h1 a.span_range_coe.ge
    fun j ↦ (deriv K ν).formalTaylor (MvPolynomial.X (j, 0))
  refine ⟨PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y P), ?_⟩
  let g := t.miuraPullback p fun j ↦ (a j : 𝔤)
  have hg := PowerSeries.derivative_restrictScalars_mapAlgHom g
  refine (PowerSeries.constantCoeff_mapAlgHom g _).symm.trans ?_
  rw [map_lift _ (PowerSeries.mapAlgHom g) fun F ↦ (hg F).symm,
    t.constantCoeff_lift_eq_of_miura_eq h1 a
      (fun z ↦ Derivation.mem_kerSubalgebra.1 (Algebra.mem_iInf.1 hP z))
      (y' := fun j ↦ (deriv K μ).formalTaylor (MvPolynomial.X (j, 0))) ?_, lift_formalTaylor,
    Derivation.constantCoeff_formalTaylor]
  -- Both families have the Miura transform `g(q)`.
  rw [t.miura_eq_sum_normalFormCoordinates _ p (coe_mem_ofEigenspaceAd_layer_zero a),
    t.miura_eq_sum_normalFormCoordinates _ p (coe_mem_ofEigenspaceAd_layer_zero a)]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ⊗ₜ _) ?_
  have h₁ := t.normalFormCoordinates_map p (PowerSeries.mapAlgHom g) hg
    (sliceConnection_sub_mem_baseChange f (coe_mem_ofEigenspaceAd_layer_zero a) y)
  have h₂ := t.normalFormCoordinates_map p (deriv K μ).formalTaylor
    (δ := deriv K μ) (δ' := PowerSeries.derivative.restrictScalars K)
    (fun Q ↦ Derivation.derivative_formalTaylor _ Q)
    (sliceConnection_sub_mem_baseChange f (coe_mem_ofEigenspaceAd_layer_zero a)
      fun i ↦ MvPolynomial.X (i, 0))
  rw [map_sliceConnection] at h₁ h₂
  rw [h₁, h₂, hy]
  beta_reduce
  rw [PowerSeries.mapAlgHom_apply]
  have h₃ := Derivation.map_formalTaylor (deriv K ν) (deriv K μ)
    (g : DifferentialPolynomial K ν →+* DifferentialPolynomial K μ)
    (fun Q ↦ (t.miuraPullback_deriv p _ Q).symm) (MvPolynomial.X (j, 0))
  refine h₃.trans (congrArg _ ?_)
  simp [g]

end General

section Principal

open LieAlgebra.IsKilling _root_.LieModule

-- A Lie algebra with nondegenerate Killing form is finite-dimensional.
attribute [local instance] TauCeti.finite_of_isKilling

variable {K 𝔤 ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  (a : Module.Basis b.support K
    ((ad K 𝔤 ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).eigenspace 0))
  (ha : ∀ j, (a j : 𝔤) = -(b.fundamentalCoweightBasis j : 𝔤))

/-- A differential polynomial that is killed by the infinitesimal gauge transformations along
nonzero simple root vectors is killed by all of them, since these root vectors generate `𝔫`. -/
private theorem gaugeDerivation_apply_eq_zero_of_mem_rootSpace
    {x : b.support → (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layerLieSubalgebra 2 zero_le_two}
    (hx : ∀ i : b.support, (x i : 𝔤) ∈ rootSpace H ((i : H.root) : Weight K H 𝔤))
    (hx0 : ∀ i : b.support, (x i : 𝔤) ≠ 0) {P : DifferentialPolynomial K b.support}
    (hP : ∀ i, t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a (x i) P = 0)
    (z : (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layerLieSubalgebra 2 zero_le_two) :
    t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a z P = 0 := by
  -- The elements that kill `P` form a Lie subalgebra.
  let N : LieSubalgebra K 𝔤 := ((lieAnnihilator K _ P).comap
    (t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a)).map (LieSubalgebra.incl _)
  have hN : positiveNilradical H b ≤ N := by
    rw [b.positiveNilradical_eq_lieSpan_of_mem_rootSpace hx hx0, LieSubalgebra.lieSpan_le,
      Set.range_subset_iff]
    exact fun i ↦ (LieSubalgebra.mem_map _ _ _).2 ⟨x i, by simpa using hP i, by simp⟩
  have hz : (z : 𝔤) ∈ positiveNilradical H b := by
    rw [← LieSubalgebra.mem_toSubmodule,
      ← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
    exact (LieFiltration.mem_layerLieSubalgebra_iff _ _ _).1 z.property
  obtain ⟨w, hw, hwz⟩ := (LieSubalgebra.mem_map _ _ _).1 (hN hz)
  obtain rfl : w = z := Subtype.ext hwz
  simpa using hw

include ha in
/-- **The screening derivations are infinitesimal gauge transformations.** Let the triple be
principal and let `a` consist of the negatives of the fundamental coweights. If `z` is the element
of weight at least `2` for which `⁅z, f⁆` is the coroot of the simple root `α_i`, then the
derivation attached to `z` is the `i`-th screening derivation of the Cartan matrix. -/
theorem gaugeDerivation_eq_screening (i : b.support)
    (z : (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layerLieSubalgebra 2 zero_le_two)
    (hzf : ⁅(z : 𝔤), f⁆ = (((rootSystem H).coroot i : H) : 𝔤)) :
    t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a z =
      screening (b.cartanMatrix.map ((↑) : ℤ → K)) i := by
  classical
  have hz2 := (LieFiltration.mem_layerLieSubalgebra_iff _ _ _).1 z.property
  have hz : (z : 𝔤) ∈ rootSpace H ((i : H.root) : Weight K H 𝔤) := by
    obtain ⟨x, hx, hxf⟩ := t.exists_mem_rootSpace_lie_eq_coroot i
    have h12 := (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).antitone one_le_two
    rwa [t.eq_of_lie_f_eq (h12 hz2)
      (h12 (b.mem_ofEigenspaceAd_twoWeylVector_flip_layer_two_of_mem_rootSpace
        (support_subset_posRoots _ b i.property) hx)) (hzf.trans hxf.symm)]
  -- The solution of `s' = yᵢ s` with `s(0) = 1`.
  obtain ⟨s, hs, hs0⟩ : ∃ s : (DifferentialPolynomial K b.support)⟦X⟧,
      PowerSeries.derivative s =
        (deriv K b.support).formalTaylor (MvPolynomial.X (i, 0)) * s ∧
      PowerSeries.constantCoeff s = 1 := ⟨_, PowerSeries.derivative_eq_mul_iff.2 rfl⟩
  refine (t.gaugeDerivation_eq_iff _ a).2 ⟨s ⊗ₜ (z : 𝔤),
    Submodule.tmul_mem_baseChange_of_mem _ hz2, by simp [hs0], ?_⟩
  have hroot (j : b.support) : ⁅(a j : 𝔤), (z : 𝔤)⁆ = if i = j then -(z : 𝔤) else 0 := by
    have h₁ : ⁅(b.fundamentalCoweightBasis j : 𝔤), (z : 𝔤)⁆ =
        (rootSystem H).root i (b.fundamentalCoweightBasis j) • (z : 𝔤) := by
      simpa using lie_eq_smul_of_mem_rootSpace hz (b.fundamentalCoweightBasis j)
    have h₂ : (rootSystem H).root i (b.fundamentalCoweightBasis j) = if i = j then 1 else 0 := by
      simpa only [RootPairing.root', rootSystem_toLinearMap_apply] using
        b.root'_fundamentalCoweightBasis i j
    rw [ha, neg_lie, h₁, h₂]
    split_ifs <;> simp
  have hcoroot : ⁅f, (z : 𝔤)⁆ = ∑ j, (b.cartanMatrix j i : K) • (a j : 𝔤) := by
    rw [← lie_skew, hzf, b.coroot_eq_sum_cartanMatrix_smul_fundamentalCoweightBasis i]
    simp [ha]
  rw [Lie.Derivation.ofDerivation_genericMiuraConnection, genericMiuraConnection_def,
    sliceConnection_def]
  have hL (j : b.support) : (screening (b.cartanMatrix.map ((↑) : ℤ → K)) i).mapCoeffsPowerSeries
      ((deriv K b.support).formalTaylor (MvPolynomial.X (j, 0))) ⊗ₜ[K] (a j : 𝔤) =
        s ⊗ₜ ((b.cartanMatrix j i : K) • (a j : 𝔤)) := by
    rw [mapCoeffsPowerSeries_screening_formalTaylor _ hs hs0, screening_X_zero, Matrix.map_apply,
      MvPolynomial.algHom_C, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
  have hf : ⁅(1 : (DifferentialPolynomial K b.support)⟦X⟧) ⊗ₜ[K] f, s ⊗ₜ[K] (z : 𝔤)⁆ =
      ∑ j, s ⊗ₜ[K] ((b.cartanMatrix j i : K) • (a j : 𝔤)) := by
    rw [ExtendScalars.bracket_tmul, one_mul, hcoroot, TensorProduct.tmul_sum]
  have hu : ⁅∑ j, (deriv K b.support).formalTaylor (MvPolynomial.X (j, 0)) ⊗ₜ[K] (a j : 𝔤),
      s ⊗ₜ[K] (z : 𝔤)⁆ = -(PowerSeries.derivative s ⊗ₜ[K] (z : 𝔤)) := by
    rw [sum_lie (L := (DifferentialPolynomial K b.support)⟦X⟧ ⊗[K] 𝔤)
      (M := (DifferentialPolynomial K b.support)⟦X⟧ ⊗[K] 𝔤)]
    simp [ExtendScalars.bracket_tmul, hroot, hs, TensorProduct.tmul_neg, apply_ite]
  rw [Finset.sum_congr rfl fun j _ ↦ hL j, ← hf,
    add_lie (L := (DifferentialPolynomial K b.support)⟦X⟧ ⊗[K] 𝔤)
      (M := (DifferentialPolynomial K b.support)⟦X⟧ ⊗[K] 𝔤), hu]
  simp [Lie.Derivation.ofDerivation_apply]

variable [Fintype ν] (p : Module.Basis ν K (ad K 𝔤 e).ker)

/-- **The image of the Miura pullback is the intersection of the kernels of the screening
derivations** of the Cartan matrix, in every split semisimple type. The coordinates on the Cartan
subalgebra are those with respect to the negatives of the fundamental coweights. Together with
`IsSl2Triple.miuraPullback_coe_injective` this identifies the algebra of differential polynomials in
the coordinates of the normal form with this intersection (Frenkel, Proposition 8.2.3). -/
theorem range_miuraPullback_eq_iInf_kerSubalgebra_screening :
    (t.miuraPullback p fun j ↦ -(b.fundamentalCoweightBasis j : 𝔤)).range =
      ⨅ i, (screening (b.cartanMatrix.map ((↑) : ℤ → K)) i).kerSubalgebra := by
  let a : Module.Basis b.support K
      ((ad K 𝔤 ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).eigenspace 0) :=
    (b.fundamentalCoweightBasis.map (LinearEquiv.neg K)).map
      (LinearEquiv.ofEq H.toSubmodule _ b.eigenspace_ad_twoWeylVector_flip_zero.symm)
  have ha (j : b.support) : (a j : 𝔤) = -(b.fundamentalCoweightBasis j : 𝔤) := by
    simp only [a, Module.Basis.map_apply, LinearEquiv.neg_apply, ← NegMemClass.coe_neg]
    exact LinearEquiv.coe_ofEq_apply _ _
  -- The screening derivations are the infinitesimal gauge transformations along root vectors `x i`.
  choose x hx hxf using t.exists_mem_rootSpace_lie_eq_coroot
  let z (i : b.support) : (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layerLieSubalgebra 2 zero_le_two :=
    ⟨x i, (LieFiltration.mem_layerLieSubalgebra_iff _ _ _).2 <|
      b.mem_ofEigenspaceAd_twoWeylVector_flip_layer_two_of_mem_rootSpace
        (support_subset_posRoots _ b i.property) (hx i)⟩
  have hz (i : b.support) := t.gaugeDerivation_eq_screening a ha i (z i) (hxf i)
  have hx0 (i : b.support) : x i ≠ 0 := fun h0 ↦ by
    have h := hxf i
    rw [h0, zero_lie, eq_comm, ZeroMemClass.coe_eq_zero] at h
    exact (rootSystem H).flip.ne_zero i h
  rw [← funext ha, t.range_miuraPullback_eq_iInf_kerSubalgebra_gaugeDerivation p
    b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a]
  ext P
  simp only [Algebra.mem_iInf, Derivation.mem_kerSubalgebra, ← hz]
  exact ⟨fun hP i ↦ hP (z i), t.gaugeDerivation_apply_eq_zero_of_mem_rootSpace a hx hx0⟩

/-- The screening derivation of the Cartan matrix attached to a simple root kills the Miura pullback
of every differential polynomial, for a principal triple and the coordinates `y j = -α_j(u)` of the
generic element `u` of the Cartan subalgebra. -/
@[simp]
theorem screening_miuraPullback (i : b.support) (P : DifferentialPolynomial K ν) :
    screening (b.cartanMatrix.map ((↑) : ℤ → K)) i
      (t.miuraPullback p (fun j ↦ -(b.fundamentalCoweightBasis j : 𝔤)) P) = 0 :=
  Derivation.mem_kerSubalgebra.1 <| Algebra.mem_iInf.1
    ((t.range_miuraPullback_eq_iInf_kerSubalgebra_screening p).le ⟨P, rfl⟩) i

end Principal

end IsSl2Triple

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Oper.Miura.DifferentialPolynomial
public import TauCeti.Algebra.Lie.Oper.Miura.GaugeAction
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Basis.Borel
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.DifferentialEquation

/-!
# The image of the Miura pullback is the intersection of the screening kernels

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero such that `1` is not an eigenvalue of `ad h`. The Miura pullback
(`IsSl2Triple.miuraPullback`) is an injective homomorphism from the differential polynomials in the
coordinates `q j` of the normal form to the differential polynomials in the coordinates `y i` of the
centralizer of `h`. This file computes its image.

**The image consists of the invariants of the infinitesimal gauge action** of the elements of weight
at least `2` (`IsSl2Triple.range_miuraPullback_eq_iInf_gaugeDerivation`). The normal form is
invariant under gauge transformations. Over the dual numbers this says that the infinitesimal gauge
action kills the image. Conversely, let `P` be invariant. The regular Miura transformation is
surjective over the differential polynomials in the `q j`, so the generic normal form lifts to a
family `y` of power series. The constant coefficient of `P(y)` is a differential polynomial in the
`q j`. Its image is `P`, since `P` is constant along the fibres of the Miura transformation.

**The infinitesimal gauge transformations along the simple root vectors are the screening
derivations** (`IsSl2Triple.gaugeDerivation_eq_screening`). Here the triple is principal and the
`y i` are the coordinates with respect to the negatives of the fundamental coweights, that is
`y i = -α_i(u)`. The element of weight at least `2` for the root vector `z` of `α_i` is `s ⊗ z`
with `s' = y_i s` and `s(0) = 1`. Since the simple root vectors generate the positive nilradical,
**the image of the Miura pullback is the intersection of the kernels of the screening derivations**
(`IsSl2Triple.range_miuraPullback`), in every split semisimple type.

## Main results

* `IsSl2Triple.gaugeDerivation_miuraPullback`: the infinitesimal gauge action kills the image of the
  Miura pullback.
* `IsSl2Triple.range_miuraPullback_eq_iInf_gaugeDerivation`: the image of the Miura pullback is the
  algebra of invariants.
* `IsSl2Triple.gaugeDerivation_eq_screening`: the screening derivations are infinitesimal gauge
  transformations.
* `IsSl2Triple.range_miuraPullback`: the image of the Miura pullback is the intersection of the
  kernels of the screening derivations.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1–8.2.3, Proposition 8.2.3.
-/

public section

open LieAlgebra TauCeti TauCeti.DifferentialPolynomial
open scoped TensorProduct PowerSeries

universe u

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

omit [CharZero K] in
/-- A derivation `D` of `A` gives the points `Q ↦ Q` and `Q ↦ Q + ε D Q` of `A` over the dual
numbers, and `D Q = 0` if they agree at `Q`. -/
private theorem exists_firstOrder_point {A : Type u} [CommRing A] [Algebra K A]
    (D : Derivation K A A) : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (ι φ : A →ₐ[K] B)
      (ε : B), ε ^ 2 = 0 ∧ (∀ Q, φ Q = ι Q + ε * ι (D Q)) ∧ ∀ Q, φ Q = ι Q → D Q = 0 := by
  refine ⟨TrivSqZeroExt A A, inferInstance, inferInstance, TrivSqZeroExt.inlAlgHom K A A,
    derivationToTrivSqZeroExtEquivLift K A A D, .inr 1, by rw [sq, TrivSqZeroExt.inr_mul_inr],
    fun Q ↦ ?_, fun Q hQ ↦ ?_⟩
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  · simpa using congrArg TrivSqZeroExt.snd hQ

omit [CharZero K] [FiniteDimensional K 𝔤] in
/-- The point `Q ↦ Q + ε D Q` over the dual numbers changes an element with coefficients in power
series by the coefficientwise action of `D`. -/
private theorem map_add_smul_ofDerivation {A B : Type*} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (D : Derivation K A A) (ι φ : A →ₐ[K] B) (ε : B)
    (hφ : ∀ Q, φ Q = ι Q + ε * ι (D Q)) (w : A⟦X⟧ ⊗[K] 𝔤) :
    ExtendScalars.map (PowerSeries.mapAlgHom φ) LieHom.id w =
      ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id w +
        PowerSeries.C ε • ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id
          (Lie.Derivation.ofDerivation 𝔤 D.mapCoeffsPowerSeries w) := by
  have hF (F : A⟦X⟧) : PowerSeries.mapAlgHom φ F = PowerSeries.mapAlgHom ι F +
      PowerSeries.C ε * PowerSeries.mapAlgHom ι (D.mapCoeffsPowerSeries F) := by
    ext n
    simp [PowerSeries.mapAlgHom_apply, hφ]
  induction w with
  | tmul F v =>
    simp [hF, TensorProduct.add_tmul, TensorProduct.smul_tmul', Lie.Derivation.ofDerivation_apply]
  | add w w' hw hw' =>
    rw [map_add, hw, hw', map_add, map_add, map_add, smul_add, add_add_add_comm]

omit [FiniteDimensional K 𝔤] in
/-- If `D` changes `Ω` by the infinitesimal gauge transformation along `x`, then the values of `Ω`
at the points `Q ↦ Q` and `Q ↦ Q + ε D Q` differ by the gauge transformation by `exp (-ε x)`. -/
private theorem map_eq_expGauge {A B : Type*} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (D : Derivation K A A) (ι φ : A →ₐ[K] B) {ε : B} (hε : ε ^ 2 = 0)
    (hφ : ∀ Q, φ Q = ι Q + ε * ι (D Q)) {Ω x : A⟦X⟧ ⊗[K] 𝔤}
    (hx : Lie.Derivation.ofDerivation 𝔤 D.mapCoeffsPowerSeries Ω =
      Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K) x + ⁅Ω, x⁆) :
    ExtendScalars.map (PowerSeries.mapAlgHom φ) LieHom.id Ω =
      (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge
        ((PowerSeries.C ε : B⟦X⟧) • -ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id x)
        (ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id Ω) := by
  have hC : (PowerSeries.C ε : B⟦X⟧) ^ 2 = 0 := by rw [← map_pow, hε, map_zero]
  rw [Derivation.expGauge_smul_of_sq_eq_zero (by simp) hC, map_add_smul_ofDerivation D ι φ ε hφ, hx,
    map_add, LieHom.map_lie, ← Lie.Derivation.ofDerivation_map _
      (PowerSeries.derivative_restrictScalars_mapAlgHom ι), map_neg, neg_lie, lie_skew,
    sub_neg_eq_add, add_comm ⁅_, _⁆]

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
theorem gaugeDerivation_miuraPullback (z : (LieFiltration.ofEigenspaceAd K h).layer 2)
    (P : DifferentialPolynomial K ν) :
    t.gaugeDerivation h1 a z (t.miuraPullback p (fun j ↦ (a j : 𝔤)) P) = 0 := by
  obtain ⟨x, hx, -, hxD⟩ := (t.gaugeDerivation_eq_iff h1 a (z := z)).1 rfl
  -- Compare the points `Q ↦ Q` and `Q ↦ Q + ε D Q` over the dual numbers.
  obtain ⟨B, _, _, ι, φ, ε, hε, hφ, hD⟩ := exists_firstOrder_point (t.gaugeDerivation h1 a z)
  -- The connections at the two points differ by a gauge transformation.
  have hιx : ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id x ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B⟦X⟧ :=
    ExtendScalars.map_mem_baseChange _ le_rfl hx
  refine hD _ ?_
  rw [t.apply_miuraPullback_eq p a φ, map_eq_expGauge _ ι φ hε hφ hxD,
    t.normalFormCoordinates_expGauge _ p (Submodule.smul_mem _ _ (neg_mem hιx)),
    ← t.apply_miuraPullback_eq p a ι]

/-- The Miura transform in the coordinates of a basis of `ker (ad e)`. -/
private theorem miura_eq_sum_normalFormCoordinates {B : Type*} [CommRing B] [Algebra K B]
    (δ : Derivation K B B) (y : μ → B) :
    t.miura δ (∑ j, y j ⊗ₜ (a j : 𝔤)) =
      ∑ j, t.normalFormCoordinates δ p (sliceConnection f (fun j ↦ (a j : 𝔤)) y) j ⊗ₜ
        (p j : 𝔤) := by
  have h := t.sliceConnection_normalFormCoordinates δ p
    (sliceConnection_sub_mem_baseChange f (coe_mem_ofEigenspaceAd_layer_zero a) y)
  rwa [sliceConnection_def _ _ (t.normalFormCoordinates _ _ _), sliceConnection_def f _ y,
    ← t.one_tmul_f_add_miura, add_right_inj, eq_comm, ← sliceConnection_def] at h

/-- **The image of the Miura pullback consists of the invariants of the infinitesimal gauge
action.** Let `1` not be an eigenvalue of `ad h` and let `a` be a basis of the centralizer of `h`. A
differential polynomial in the coordinates of the centralizer is a differential polynomial in the
coordinates of the normal form if and only if it is killed by the derivations attached to the
elements of weight at least `2`. -/
theorem range_miuraPullback_eq_iInf_gaugeDerivation :
    (t.miuraPullback p fun j ↦ (a j : 𝔤)).range =
      ⨅ z, (t.gaugeDerivation h1 a z).kerSubalgebra := by
  refine le_antisymm ?_ fun P hP ↦ ?_
  · rintro _ ⟨P, rfl⟩
    exact Algebra.mem_iInf.2 fun z ↦ Derivation.mem_kerSubalgebra.2 <|
      t.gaugeDerivation_miuraPullback p h1 a z P
  -- Lift the universal family `q` of normal forms to a family `y`, and take the value of `P` there.
  have ha : (ad K 𝔤 h).eigenspace 0 ≤ Submodule.span K (Set.range fun j ↦ (a j : 𝔤)) := by
    have h := congrArg (Submodule.map ((ad K 𝔤 h).eigenspace 0).subtype) a.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    exact h.ge
  obtain ⟨y, hy⟩ := t.exists_normalFormCoordinates_sliceConnection_eq p h1 ha
    fun j ↦ (deriv K ν).formalTaylor (MvPolynomial.X (j, 0))
  refine ⟨PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y P), ?_⟩
  let g := t.miuraPullback p fun j ↦ (a j : 𝔤)
  have hcc (F : (DifferentialPolynomial K ν)⟦X⟧) : g (PowerSeries.constantCoeff F) =
      PowerSeries.constantCoeff (PowerSeries.mapAlgHom g F) := by
    simp [PowerSeries.mapAlgHom_apply]
  have hg := PowerSeries.derivative_restrictScalars_mapAlgHom g
  change g _ = P
  rw [hcc, map_lift _ (PowerSeries.mapAlgHom g) fun F ↦ (hg F).symm,
    t.constantCoeff_lift_eq_of_miura_eq h1 a
      (fun z ↦ Derivation.mem_kerSubalgebra.1 (Algebra.mem_iInf.1 hP z))
      (y' := fun j ↦ (deriv K μ).formalTaylor (MvPolynomial.X (j, 0))) ?_, lift_formalTaylor,
    Derivation.constantCoeff_formalTaylor]
  -- Both families have the Miura transform `g(q)`.
  rw [t.miura_eq_sum_normalFormCoordinates p, t.miura_eq_sum_normalFormCoordinates p]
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

/-- The root vectors of the simple roots have weight at least `2`. -/
private theorem mem_layer_two_of_mem_rootSpace {i : b.support} {x : 𝔤}
    (hx : x ∈ rootSpace H ((i : H.root) : Weight K H 𝔤)) :
    x ∈ (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 2 := by
  have h : ⁅((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤), x⁆ =
      (rootSystem H).root i (twoWeylVector (rootSystem H).flip b.flip) • x := by
    simpa using lie_eq_smul_of_mem_rootSpace hx (twoWeylVector (rootSystem H).flip b.flip)
  exact LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer _ le_rfl
    (by simp [h, root_apply_twoWeylVector_flip b i.property])

omit [IsKilling K 𝔤] in
/-- Bracketing with `f` is injective on the elements of weight at least `2`. -/
private theorem eq_of_lie_f_eq [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f) {x z : 𝔤}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 2)
    (hz : z ∈ (LieFiltration.ofEigenspaceAd K h).layer 2) (hxz : ⁅x, f⁆ = ⁅z, f⁆) : x = z := by
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 (t.isCompl_ofEigenspaceAd_layer_layer_neg (K := K) 0).disjoint _
    ((LieFiltration.ofEigenspaceAd K h).antitone (by norm_num) (sub_mem hx hz)) ?_
  simpa using t.symm.ker_ad_e_le_layer_zero (K := K)
    (LinearMap.mem_ker.2 (by rw [ad_apply, lie_sub, ← lie_skew f x, ← lie_skew f z, hxz, sub_self]))

variable (a : Module.Basis b.support K
    ((ad K 𝔤 ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).eigenspace 0))
  (ha : ∀ j, (a j : 𝔤) = ((-b.fundamentalCoweightBasis j : H) : 𝔤))

/-- A differential polynomial that is killed by the infinitesimal gauge transformations along the
simple root vectors is killed by all of them, since the simple root vectors generate `𝔫`. -/
private theorem gaugeDerivation_apply_eq_zero_of_mem_rootSpace {x : b.support → 𝔤}
    (hx : ∀ i : b.support, x i ∈ rootSpace H ((i : H.root) : Weight K H 𝔤))
    (hx0 : ∀ i : b.support, x i ≠ 0)
    {P : DifferentialPolynomial K b.support}
    (hP : ∀ i, t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a
      ⟨x i, mem_layer_two_of_mem_rootSpace (hx i)⟩ P = 0)
    (z : (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 2) :
    t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a z P = 0 := by
  obtain ⟨z, hz⟩ := z
  suffices h : ∃ hz, t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a ⟨z, hz⟩ P = 0
    from h.2
  have hz' : z ∈ positiveNilradical H b := by
    rwa [← LieSubalgebra.mem_toSubmodule,
      ← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
  rw [positiveNilradical_eq_lieSpan_of_mem_rootSpace b hx hx0] at hz'
  clear hz
  induction hz' using LieSubalgebra.lieSpan_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨_, hP i⟩
  | zero =>
    exact ⟨zero_mem _, DFunLike.congr_fun (map_zero (t.gaugeDerivation _ a)) P⟩
  | add z w _ _ hz hw =>
    obtain ⟨hz, hzP⟩ := hz
    obtain ⟨hw, hwP⟩ := hw
    refine ⟨add_mem hz hw, (DFunLike.congr_fun (map_add (t.gaugeDerivation _ a) ⟨z, hz⟩
      ⟨w, hw⟩) P).trans ?_⟩
    rw [add_apply, hzP, hwP, add_zero]
  | smul c z _ hz =>
    obtain ⟨hz, hzP⟩ := hz
    refine ⟨Submodule.smul_mem _ c hz, (DFunLike.congr_fun (map_smul (t.gaugeDerivation _ a) c
      ⟨z, hz⟩) P).trans ?_⟩
    rw [smul_apply, hzP, smul_zero]
  | lie z w _ _ hz hw =>
    obtain ⟨hz, hzP⟩ := hz
    obtain ⟨hw, hwP⟩ := hw
    have hzw := (LieFiltration.ofEigenspaceAd K ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)
      ).antitone (by norm_num : (2 : ℤ) ≤ 2 + 2) (LieFiltration.lie_mem _ hz hw)
    refine ⟨hzw, ?_⟩
    rw [t.gaugeDerivation_lie _ a ⟨z, hz⟩ ⟨w, hw⟩ hzw, Derivation.commutator_apply, hzP, hwP,
      map_zero, map_zero, sub_zero]

include ha in
/-- **The screening derivations are infinitesimal gauge transformations.** Let the triple be
principal and let `a` consist of the negatives of the fundamental coweights. If `z` is the element
of weight at least `2` for which `⁅z, f⁆` is the coroot of the simple root `α_i`, then `z` lies in
the root space of `α_i`, and the derivation attached to `z` is the `i`-th screening derivation of
the Cartan matrix. -/
theorem gaugeDerivation_eq_screening (i : b.support)
    (z : (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 2)
    (hzf : ⁅(z : 𝔤), f⁆ = (((rootSystem H).coroot i : H) : 𝔤)) :
    t.gaugeDerivation b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a z =
      screening (b.cartanMatrix.map ((↑) : ℤ → K)) i := by
  classical
  have hz : (z : 𝔤) ∈ rootSpace H ((i : H.root) : Weight K H 𝔤) := by
    obtain ⟨x, hx, hxf⟩ := t.exists_mem_rootSpace_lie_eq_coroot i
    rwa [t.eq_of_lie_f_eq z.property (mem_layer_two_of_mem_rootSpace hx) (hzf.trans hxf.symm)]
  -- The solution of `s' = yᵢ s` with `s(0) = 1`.
  obtain ⟨s, hs, hs0⟩ : ∃ s : (DifferentialPolynomial K b.support)⟦X⟧,
      PowerSeries.derivative s =
        (deriv K b.support).formalTaylor (MvPolynomial.X (i, 0)) * s ∧
      PowerSeries.constantCoeff s = 1 := ⟨_, PowerSeries.derivative_eq_mul_iff.2 rfl⟩
  refine (t.gaugeDerivation_eq_iff _ a).2 ⟨s ⊗ₜ (z : 𝔤),
    Submodule.tmul_mem_baseChange_of_mem _ z.property, by simp [hs0], ?_⟩
  have hroot (j : b.support) : ⁅(a j : 𝔤), (z : 𝔤)⁆ = if i = j then -(z : 𝔤) else 0 := by
    have h₁ : ⁅((-b.fundamentalCoweightBasis j : H) : 𝔤), (z : 𝔤)⁆ =
        (rootSystem H).root i (-b.fundamentalCoweightBasis j) • (z : 𝔤) := by
      simpa using lie_eq_smul_of_mem_rootSpace hz (-b.fundamentalCoweightBasis j)
    have h₂ : (rootSystem H).root i (b.fundamentalCoweightBasis j) = if i = j then 1 else 0 := by
      simpa only [RootPairing.root', rootSystem_toLinearMap_apply] using
        b.root'_fundamentalCoweightBasis i j
    rw [ha, h₁, map_neg, h₂]
    split_ifs <;> simp
  have hcoroot : ⁅f, (z : 𝔤)⁆ = ∑ j, (b.cartanMatrix j i : K) • (a j : 𝔤) := by
    rw [← lie_skew, hzf, b.coroot_eq_sum_cartanMatrix_smul_fundamentalCoweightBasis i]
    simp [ha]
  rw [genericMiuraConnection_def, ofDerivation_sliceConnection, sliceConnection_def]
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
theorem range_miuraPullback :
    (t.miuraPullback p fun j ↦ ((-b.fundamentalCoweightBasis j : H) : 𝔤)).range =
      ⨅ i, (screening (b.cartanMatrix.map ((↑) : ℤ → K)) i).kerSubalgebra := by
  refine le_antisymm (t.range_miuraPullback_le p) fun P hP ↦ ?_
  let a : Module.Basis b.support K
      ((ad K 𝔤 ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).eigenspace 0) :=
    (b.fundamentalCoweightBasis.map (LinearEquiv.neg K)).map
      (LinearEquiv.ofEq H.toSubmodule _ b.eigenspace_ad_twoWeylVector_flip_zero.symm)
  have ha (j : b.support) : (a j : 𝔤) = ((-b.fundamentalCoweightBasis j : H) : 𝔤) := by
    simp only [a, Module.Basis.map_apply, LinearEquiv.neg_apply]
    -- The two submodules are equal, so the equivalence does not change the underlying vector.
    rfl
  choose x hx hxf using t.exists_mem_rootSpace_lie_eq_coroot
  have hx0 (i : b.support) : x i ≠ 0 := fun h0 ↦ by
    have h := hxf i
    rw [h0, zero_lie, eq_comm, ZeroMemClass.coe_eq_zero] at h
    exact (rootSystem H).flip.ne_zero i h
  rw [← funext ha, t.range_miuraPullback_eq_iInf_gaugeDerivation p
    b.eigenspace_ad_twoWeylVector_flip_one_eq_bot a]
  refine Algebra.mem_iInf.2 fun z ↦ Derivation.mem_kerSubalgebra.2 ?_
  refine t.gaugeDerivation_apply_eq_zero_of_mem_rootSpace a hx hx0 (fun i ↦ ?_) z
  rw [t.gaugeDerivation_eq_screening a ha i _ (hxf i)]
  exact Derivation.mem_kerSubalgebra.1 (Algebra.mem_iInf.1 hP i)

end Principal

end IsSl2Triple

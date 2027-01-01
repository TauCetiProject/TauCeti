/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Density
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange

/-!
# The twisted real points of an involution are Zariski dense

Let `θ` be an involution of an affine group `G = Spec H` over `ℝ`. Its twisted real points, the
complex points `p` with `p = θ(conj p)`, form a subgroup of `G(ℂ)`: the group of real points of the
real form of `G` twisted by `θ`. If `G` is connected and of finite type, this group is Zariski dense
in the complexification of `G`.

For the proof, let `Z` be the Zariski closure. It is smooth, so it is enough that its Lie algebra
contains that of `G`, and for this it is enough to consider a real tangent vector `d` with
`θ(d) = ε d` and `ε = ±1`. Let `b = 1` if `ε = 1` and `b = i` if `ε = -1`. Then the points
`exp(t b d)` for real `t` are twisted-real, because `θ(exp(t b d)) = exp(ε t b d)` is the complex
conjugate of `exp(t b d)`. So the velocity `b d` of this curve is tangent to `Z`.

## Main results

* `TauCeti.Bialgebra.normedExp_mem_twistedRealPoints`: exponentials which are twisted-real.
* `TauCeti.vanishingIdeal_map_twistedRealPointsSubgroup_eq_bot`: the twisted real points of an
  involution are Zariski dense in the complexification.
* `TauCeti.eq_zero_of_forall_mem_twistedRealPoints`: a regular function on `G` that vanishes at all
  twisted real points is zero.

## References

* J. S. Milne, *Introduction to Shimura varieties*, notes, version of 16 September 2017, §1,
  definition (9), p. 15.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

universe v

variable {H : CommHopfAlgCat.{v} ℝ}

open TauCeti.Bialgebra

/-- **Twisted-real exponentials.** If `θ(d) = ε d` for a real tangent vector `d`, and the complex
conjugate of `b` is `ε b`, then `exp(b d)` is a twisted real point of `θ`. -/
theorem Bialgebra.normedExp_mem_twistedRealPoints {θ : H ≅ H}
    {d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)} {ε : ℝ} (hd : derivationComp θ.hom.hom d = ε • d)
    {b : ℂ} (hb : star b = ε • b) : (normedExp d b).ofConv ∈ twistedRealPoints θ := by
  rw [← mem_twistedRealPointsSubgroup_iff, mem_twistedRealPointsSubgroup_iff_mapDomain_eq,
    BialgHom.mapDomain_normedExp, hd, normedExp_smul, ← hb,
    mapValue_normedExp _ _ Complex.continuous_conj, AlgEquiv.coe_toAlgHom, Complex.conjAe_coe,
    starRingEnd_apply]

/-- The derivative of a function along the curve `t ↦ exp(t b d)` is its derivative in the direction
of the complex tangent vector that extends `d`, times `b`. -/
private theorem hasDerivAt_liftEquiv_normedExp (d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)) (b : ℂ)
    (x : ℂ ⊗[ℝ] H) :
    HasDerivAt (fun t : ℝ ↦ AlgHom.liftEquiv ℝ ℂ H ℂ (normedExp d (t • b)).ofConv x)
      (CounitAlgebra.algEquivSelf ℂ (ℂ ⊗[ℝ] H) ℂ
        (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId ℝ ℂ) d) x) * b) 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, add_mul]
    exact hx.add hy
  | tmul z h =>
    rw [tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply, Derivation.mapValue_apply,
      CounitAlgebra.algEquivSelf_map, Algebra.ofId_apply, mul_assoc, ← Algebra.smul_def]
    simpa only [AlgHom.liftEquiv_tmul, smul_eq_mul] using
      (hasDerivAt_normedExp_smul_apply d b h).const_mul z

/-- A function that vanishes at the twisted real points has derivative zero in the direction of an
eigenvector of `θ`. -/
private theorem tangentBaseChangeLieEquiv_apply_eq_zero_of_derivationComp_eq {θ : H ≅ H}
    {d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)} {ε : ℝ} (hd : derivationComp θ.hom.hom d = ε • d)
    {b : ℂ} (hb : star b = ε • b) (hb0 : b ≠ 0) {x : ℂ ⊗[ℝ] H}
    (hx : ∀ p ∈ twistedRealPoints θ, AlgHom.liftEquiv ℝ ℂ H ℂ p x = 0) :
    tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId ℝ ℂ) d) x = 0 := by
  have h := hasDerivAt_liftEquiv_normedExp d b x
  have h0 (t : ℝ) : AlgHom.liftEquiv ℝ ℂ H ℂ (normedExp d (t • b)).ofConv x = 0 :=
    hx _ (normedExp_mem_twistedRealPoints hd (by rw [star_smul, star_trivial t, hb, smul_comm]))
  simp only [h0] at h
  exact (map_eq_zero_iff _ (AlgEquiv.injective _)).1
    ((mul_eq_zero.1 (h.unique (hasDerivAt_const _ _))).resolve_right hb0)

/-- A function that vanishes at the twisted real points of an involution has derivative zero in
every real direction, because twice a real tangent vector is a sum of two eigenvectors. -/
private theorem tangentBaseChangeLieEquiv_mapValue_apply_eq_zero {θ : H ≅ H}
    (hθ : θ.hom ≫ θ.hom = 𝟙 H) (d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)) {x : ℂ ⊗[ℝ] H}
    (hx : ∀ p ∈ twistedRealPoints θ, AlgHom.liftEquiv ℝ ℂ H ℂ p x = 0) :
    tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId ℝ ℂ) d) x = 0 := by
  set T := derivationComp (B := ℝ) θ.hom.hom with hT
  have hTT : T (T d) = d := by
    have h : θ.hom.hom.comp θ.hom.hom = BialgHom.id ℝ H := congrArg CommHopfAlgCat.Hom.hom hθ
    rw [hT, ← LinearMap.comp_apply, ← derivationComp_comp, h, derivationComp_id,
      LinearMap.id_apply]
  have h₁ := tangentBaseChangeLieEquiv_apply_eq_zero_of_derivationComp_eq
    (d := d + T d) (ε := 1) (b := 1) (by rw [← hT, map_add, hTT, one_smul, add_comm])
    (by simp) one_ne_zero hx
  have h₂ := tangentBaseChangeLieEquiv_apply_eq_zero_of_derivationComp_eq
    (d := d - T d) (ε := -1) (b := Complex.I) (by rw [← hT, map_sub, hTT]; module)
    (by simp) Complex.I_ne_zero hx
  have h₃ := congrArg₂ (· + ·) h₁ h₂
  simp only [← add_apply, ← map_add, add_add_sub_cancel, add_zero] at h₃
  refine (map_eq_zero_iff _ (CounitAlgebra.algEquivSelf ℂ (ℂ ⊗[ℝ] H) ℂ).injective).1 ?_
  simpa only [map_add, add_apply, map_zero, add_self_eq_zero] using
    congrArg (CounitAlgebra.algEquivSelf ℂ (ℂ ⊗[ℝ] H) ℂ) h₃

/-- A complex tangent vector at the identity of the complexification is `d₁ + i d₂` for real tangent
vectors `d₁` and `d₂`. -/
private theorem exists_eq_tangentBaseChangeLieEquiv_add_I_smul
    (D : Derivation ℂ (ℂ ⊗[ℝ] H) (CounitAlgebra ℂ (ℂ ⊗[ℝ] H) ℂ)) :
    ∃ d₁ d₂ : Derivation ℝ H (CounitAlgebra ℝ H ℝ),
      D = tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId ℝ ℂ) d₁) +
        Complex.I • tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId ℝ ℂ) d₂) := by
  refine ⟨Derivation.mapValueLinear Complex.reLm (tangentBaseChangeLieEquiv.symm D),
    Derivation.mapValueLinear Complex.imLm (tangentBaseChangeLieEquiv.symm D), ?_⟩
  rw [← map_smul, ← map_add, ← LieEquiv.symm_apply_eq]
  refine Derivation.ext fun h ↦ (CounitAlgebra.algEquivSelf ℝ H ℂ).injective ?_
  rw [add_apply, map_add, algEquivSelf_derivation_smul_apply, Derivation.mapValue_apply,
    Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map, CounitAlgebra.algEquivSelf_map,
    Derivation.algEquivSelf_mapValueLinear_apply, Derivation.algEquivSelf_mapValueLinear_apply,
    Algebra.ofId_apply, Algebra.ofId_apply, Complex.reLm_coe, Complex.imLm_coe,
    Complex.coe_algebraMap, mul_comm Complex.I, Complex.re_add_im]

/-- **The twisted real points of an involution are Zariski dense.** If `θ` is an involution of a
connected affine group `G` of finite type over `ℝ`, then no nonzero regular function on the
complexification of `G` vanishes at all twisted real points of `θ`. -/
theorem vanishingIdeal_map_twistedRealPointsSubgroup_eq_bot [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] {θ : H ≅ H} (hθ : θ.hom ≫ θ.hom = 𝟙 H) :
    HopfIdeal.vanishingIdeal ((twistedRealPointsSubgroup θ).map
      (AlgHom.baseChangePointsMulEquiv (k := ℝ) (K := ℂ) (A := H) (R := ℂ)).toMonoidHom) = ⊥ := by
  refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top
    (.baseChange ℝ ℂ H (.of_connectedSpace ℝ H)) _ (eq_top_iff.2 fun D _ ↦ ?_)
  rw [HopfIdeal.mem_lieSubalgebra_iff]
  intro y hy
  have hy' : ∀ p ∈ twistedRealPoints θ, AlgHom.liftEquiv ℝ ℂ H ℂ p y = 0 := fun p hp ↦
    (HopfIdeal.mem_vanishingIdeal _ y).1 hy
      ⟨_, toConv p, mem_twistedRealPointsSubgroup_iff.2 hp, rfl⟩
  obtain ⟨d₁, d₂, rfl⟩ := exists_eq_tangentBaseChangeLieEquiv_add_I_smul D
  rw [add_apply, smul_apply, tangentBaseChangeLieEquiv_mapValue_apply_eq_zero hθ d₁ hy',
    tangentBaseChangeLieEquiv_mapValue_apply_eq_zero hθ d₂ hy', smul_zero, add_zero]

/-- A regular function on a connected affine group of finite type over `ℝ` is zero if it vanishes at
all twisted real points of an involution. -/
theorem eq_zero_of_forall_mem_twistedRealPoints [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] {θ : H ≅ H} (hθ : θ.hom ≫ θ.hom = 𝟙 H) {x : H}
    (hx : ∀ p ∈ twistedRealPoints θ, p x = 0) : x = 0 := by
  apply Algebra.TensorProduct.includeRight_injective (R := ℝ) (A := ℂ) (B := H)
    (FaithfulSMul.algebraMap_injective ℝ ℂ)
  rw [map_zero]
  refine HopfIdeal.vanishingIdeal_eq_bot_iff.1
    (vanishingIdeal_map_twistedRealPointsSubgroup_eq_bot hθ) _ ?_
  rintro _ ⟨p, hp, rfl⟩
  refine (AlgHom.baseChangePointsMulEquiv_apply_tmul p 1 x).trans ?_
  rw [one_smul, hx _ (mem_twistedRealPointsSubgroup_iff.1 hp)]

end TauCeti

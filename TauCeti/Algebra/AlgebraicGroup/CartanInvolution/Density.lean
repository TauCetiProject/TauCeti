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

## Main definitions

* `TauCeti.twistedRealPointsSubgroup`: the twisted real points as a subgroup of the complex points.

## Main results

* `TauCeti.IsCartanInvolution.compactSpace_twistedRealPointsSubgroup`: the twisted real points of a
  Cartan involution form a compact group.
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

/-- **The group of twisted real points** of an automorphism `θ` of a real affine group: the complex
points `p` whose image under `θ` is the complex conjugate of `p`. Its elements are the points of
`TauCeti.twistedRealPoints`. -/
noncomputable def twistedRealPointsSubgroup (θ : H ≅ H) : Subgroup (WithConv (H →ₐ[ℝ] ℂ)) :=
  (BialgHom.mapDomain θ.hom.hom).eqLocus (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ))

/-- The twisted real points are the complex points whose image under `θ` is their complex
conjugate. -/
theorem mem_twistedRealPointsSubgroup_iff_mapDomain_eq {θ : H ≅ H} {p : WithConv (H →ₐ[ℝ] ℂ)} :
    p ∈ twistedRealPointsSubgroup θ ↔
      BialgHom.mapDomain θ.hom.hom p = AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) p :=
  Iff.rfl

/-- The elements of the group of twisted real points are the twisted real points. -/
@[simp]
theorem mem_twistedRealPointsSubgroup_iff {θ : H ≅ H} {p : WithConv (H →ₐ[ℝ] ℂ)} :
    p ∈ twistedRealPointsSubgroup θ ↔ p.ofConv ∈ twistedRealPoints θ := by
  rw [mem_twistedRealPoints_iff_comp_eq, ← toConv_injective.eq_iff, ← BialgHom.mapDomain_apply,
    ← AlgHom.mapValue_apply, mem_twistedRealPointsSubgroup_iff_mapDomain_eq]

/-- The twisted real points are stable under complex conjugation. -/
theorem mapValue_conj_mem_twistedRealPointsSubgroup {θ : H ≅ H} {p : WithConv (H →ₐ[ℝ] ℂ)}
    (hp : p ∈ twistedRealPointsSubgroup θ) :
    AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) p ∈ twistedRealPointsSubgroup θ := by
  rw [mem_twistedRealPointsSubgroup_iff_mapDomain_eq] at hp ⊢
  rw [BialgHom.mapDomain_mapValue_apply, hp]

open scoped TauCeti.PointTopology in
/-- The twisted real points of a Cartan involution form a compact group. -/
theorem IsCartanInvolution.compactSpace_twistedRealPointsSubgroup {θ : H ≅ H}
    (hθ : IsCartanInvolution θ) : CompactSpace (twistedRealPointsSubgroup θ) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hofConv := PointTopology.isHomeomorph_ofConv (k := ℝ) (A := H) (R := ℂ)
  convert hofConv.homeomorph.isCompact_preimage.2 (isCartanInvolution_iff_isCompact.1 hθ).2 using 1
  exact Set.ext fun _ ↦ mem_twistedRealPointsSubgroup_iff

open TauCeti.Bialgebra

/-- **Twisted-real exponentials.** If `θ(d) = ε d` for a real tangent vector `d`, and the complex
conjugate of `b` is `ε b`, then `exp(b d)` is a twisted real point of `θ`. -/
theorem Bialgebra.normedExp_mem_twistedRealPoints {θ : H ≅ H}
    {d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)} {ε : ℝ} (hd : derivationComp θ.hom.hom d = ε • d)
    {b : ℂ} (hb : star b = ε • b) : (normedExp d b).ofConv ∈ twistedRealPoints θ := by
  rw [← mem_twistedRealPointsSubgroup_iff]
  refine (BialgHom.mapDomain_normedExp d θ.hom.hom b).trans ?_
  rw [hd, normedExp_smul, ← hb, mapValue_normedExp _ _ Complex.continuous_conj]
  rfl

/-- The `ℂ`-linear extension of a real tangent vector at the identity to the complexification. -/
private noncomputable def complexTangent (d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)) :
    ℂ ⊗[ℝ] H →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ (Algebra.linearMap ℝ ℂ ∘ₗ
    (CounitAlgebra.algEquivSelf ℝ H ℝ).toLinearMap ∘ₗ d.toLinearMap)

private theorem complexTangent_tmul (d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)) (z : ℂ) (h : H) :
    complexTangent d (z ⊗ₜ[ℝ] h) = z * (CounitAlgebra.algEquivSelf ℝ H ℝ (d h) : ℝ) := by
  rw [complexTangent, LinearMap.liftBaseChange_tmul, smul_eq_mul]
  rfl

/-- The derivative of a function along the curve `t ↦ exp(t b d)`. -/
private theorem hasDerivAt_liftEquiv_normedExp (d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)) (b : ℂ)
    (x : ℂ ⊗[ℝ] H) :
    HasDerivAt (fun t : ℝ ↦ AlgHom.liftEquiv ℝ ℂ H ℂ (normedExp d (t • b)).ofConv x)
      (complexTangent d x * b) 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, add_mul]
    exact hx.add hy
  | tmul z h =>
    simpa only [AlgHom.liftEquiv_tmul, complexTangent_tmul, Complex.real_smul, mul_assoc,
      smul_eq_mul] using (hasDerivAt_normedExp_smul_apply d b h).const_mul z

/-- A function that vanishes at the twisted real points has derivative zero in the direction of an
eigenvector of `θ`. -/
private theorem complexTangent_eq_zero {θ : H ≅ H} {d : Derivation ℝ H (CounitAlgebra ℝ H ℝ)}
    {ε : ℝ} (hd : derivationComp θ.hom.hom d = ε • d) {b : ℂ} (hb : star b = ε • b) (hb0 : b ≠ 0)
    {x : ℂ ⊗[ℝ] H} (hx : ∀ p ∈ twistedRealPoints θ, AlgHom.liftEquiv ℝ ℂ H ℂ p x = 0) :
    complexTangent d x = 0 := by
  have h := hasDerivAt_liftEquiv_normedExp d b x
  have h0 (t : ℝ) : AlgHom.liftEquiv ℝ ℂ H ℂ (normedExp d (t • b)).ofConv x = 0 :=
    hx _ (normedExp_mem_twistedRealPoints hd (by rw [star_smul, star_trivial t, hb, smul_comm]))
  simp only [h0] at h
  exact (mul_eq_zero.1 (h.unique (hasDerivAt_const _ _))).resolve_right hb0

/-- A function that vanishes at the twisted real points of an involution has derivative zero in
every real direction, because every real tangent vector is a sum of two eigenvectors. -/
private theorem complexTangent_eq_zero_of_involution {θ : H ≅ H} (hθ : θ.hom ≫ θ.hom = 𝟙 H)
    (d : Derivation ℝ H (CounitAlgebra ℝ H ℝ))
    {x : ℂ ⊗[ℝ] H} (hx : ∀ p ∈ twistedRealPoints θ, AlgHom.liftEquiv ℝ ℂ H ℂ p x = 0) :
    complexTangent d x = 0 := by
  set T := derivationComp (B := ℝ) θ.hom.hom with hT
  have hTT : T (T d) = d := by
    have h : θ.hom.hom.comp θ.hom.hom = BialgHom.id ℝ H := congrArg CommHopfAlgCat.Hom.hom hθ
    rw [hT, ← LinearMap.comp_apply, ← derivationComp_comp, h, derivationComp_id,
      LinearMap.id_apply]
  have h₁ : complexTangent (d + T d) x = 0 :=
    complexTangent_eq_zero (ε := 1) (b := 1) (by rw [← hT, map_add, hTT, one_smul, add_comm])
      (by simp) one_ne_zero hx
  have h₂ : complexTangent (d - T d) x = 0 :=
    complexTangent_eq_zero (ε := -1) (b := Complex.I)
      (by rw [← hT, map_sub, hTT]; module) (by simp) Complex.I_ne_zero hx
  have h₃ : complexTangent (d + T d) + complexTangent (d - T d) = (2 : ℂ) • complexTangent d := by
    refine TensorProduct.AlgebraTensorModule.ext fun z h ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, complexTangent_tmul, add_apply,
      sub_apply, map_add, map_sub, Complex.ofReal_add, Complex.ofReal_sub, smul_eq_mul]
    ring
  have h₄ := LinearMap.congr_fun h₃ x
  rw [LinearMap.add_apply, h₁, h₂, add_zero, LinearMap.smul_apply] at h₄
  exact (smul_eq_zero.1 h₄.symm).resolve_left two_ne_zero

/-- A complex tangent vector at the identity of the complexification is `d₁ + i d₂` for real tangent
vectors `d₁` and `d₂`. -/
private theorem exists_eq_complexTangent_add
    (D : Derivation ℂ (ℂ ⊗[ℝ] H) (CounitAlgebra ℂ (ℂ ⊗[ℝ] H) ℂ)) :
    ∃ d₁ d₂ : Derivation ℝ H (CounitAlgebra ℝ H ℝ), ∀ y,
      CounitAlgebra.algEquivSelf ℂ (ℂ ⊗[ℝ] H) ℂ (D y) =
        complexTangent d₁ y + Complex.I * complexTangent d₂ y := by
  let d := tangentBaseChangeLieEquiv.symm D
  refine ⟨Derivation.mapValueLinear Complex.reLm d, Derivation.mapValueLinear Complex.imLm d,
    fun y ↦ ?_⟩
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]; ring
  | tmul z h =>
    have hd : D = tangentBaseChangeLieEquiv d := (LieEquiv.apply_symm_apply _ _).symm
    rw [hd, tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply, complexTangent_tmul,
      complexTangent_tmul, Derivation.algEquivSelf_mapValueLinear_apply,
      Derivation.algEquivSelf_mapValueLinear_apply]
    nth_rw 1 [← Complex.re_add_im (CounitAlgebra.algEquivSelf ℝ H ℂ (d h))]
    simp only [Complex.reLm_coe, Complex.imLm_coe]
    ring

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
  obtain ⟨d₁, d₂, hD⟩ := exists_eq_complexTangent_add D
  apply (CounitAlgebra.algEquivSelf ℂ (ℂ ⊗[ℝ] H) ℂ).injective
  rw [hD, complexTangent_eq_zero_of_involution hθ d₁ hy',
    complexTangent_eq_zero_of_involution hθ d₂ hy', mul_zero, add_zero, map_zero]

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

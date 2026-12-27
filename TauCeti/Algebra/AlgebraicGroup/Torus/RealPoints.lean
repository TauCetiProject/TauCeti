/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Topology.Algebra.PointTopology.Group
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.AutomorphismDescent
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Connected.TypeTags

/-!
# The components of the real points of a torus

Let `T = Spec H` be a torus over `ℝ` and let `X` be its group of characters over `ℂ`. The real
points `T(ℝ)` need not be connected: `𝔾ₘ(ℝ) = ℝˣ` has two components. This file shows that the
components are represented by *signs*. For a real cocharacter `a : 𝔾ₘ → T`, that is, one defined
over `ℝ`, the sign of `a` is the point `a(-1)`. Every real point of `T` is the product of a sign and
a point on a continuous one-parameter subgroup `ℝ → T(ℝ)`. The image of a real cocharacter lies in
the maximal split subtorus of `T`, so the components of `T(ℝ)` are represented by elements of order
at most two of that subtorus.

Consequently a homomorphism from `T(ℝ)` to a monoid is determined by its restriction to the identity
component and its values at the signs, and a continuous character `T(ℝ) → ℂˣ` is determined by its
differential and its values at the signs. If `T` is anisotropic, `T(ℝ)` is connected.

The proof takes logarithms. A real point `g` is a homomorphism `g : X → ℂˣ` with
`g (σ χ) = conj (g χ)`, where `σ` is the complex conjugation. As `X` is free, `g χ = exp (2πi z(χ))`
for a homomorphism `z : X → ℂ`. The reality of `g` says that `w(χ) = z(σ χ) + conj (z χ)` is an
integer. Then `w` is invariant under `σ`, so it is a real cocharacter, and
`y = 2πi z - πi w` satisfies `y(σ χ) = conj (y χ)`, so `t ↦ exp (t y)` is a one-parameter subgroup
of `T(ℝ)`. Finally `g = exp y · w(-1)`.

The hypotheses on `H` are that `T` splits over `ℂ` and that `X` is a free abelian group. Every torus
over `ℝ` satisfies them, by `TauCeti.multiplicativeTypeCommHopfAlgProperty.splitsOver` and
`TauCeti.torusCommHopfAlgProperty.free_additive_characterGroup`. Finite generation of `X` plays no
role. Freeness cannot be omitted: the group `μ₂` has two real points, which form a discrete group,
but no nontrivial cocharacters.

## Main results

* `TauCeti.MultiplicativeType.exists_continuousMonoidHom_of_forall_smul_eq_conj`: the
  one-parameter subgroup of `T(ℝ)` attached to a homomorphism `y : X → ℂ` with
  `y(σ χ) = conj (y χ)`.
* `TauCeti.MultiplicativeType.exists_eq_mul_pointsHom_neg_one`,
  `TauCeti.MultiplicativeType.exists_mem_connectedComponentOfOne_eq_mul_pointsHom_neg_one`: the
  components of `T(ℝ)` are represented by signs.
* `TauCeti.MultiplicativeType.monoidHom_eq_of_eqOn_connectedComponentOfOne`,
  `TauCeti.MultiplicativeType.continuousMonoidHom_eq_of_deriv_eq`: homomorphisms and continuous
  characters of `T(ℝ)` are determined by what they do on the identity component and at the signs.
* `TauCeti.MultiplicativeType.sq_mem_connectedComponentOfOne`: the group of components of `T(ℝ)` is
  killed by `2`.
* `TauCeti.MultiplicativeType.connectedSpace_of_forall_eq_trivialCocharacter`: the real points of an
  anisotropic torus are connected.

## References

* A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), Section 14.
* J. Adams and D. A. Vogan, Jr., *Contragredient representations and characterizing the local
  Langlands correspondence*, [arXiv:1201.0496](https://arxiv.org/abs/1201.0496), Section 4.
-/

public section

open Complex LaurentPolynomial Real WithConv
open TauCeti.Cocharacter TauCeti.MultiplicativeType TauCeti.PointTopology
open scoped ComplexConjugate TensorProduct

namespace TauCeti.MultiplicativeType

variable {H : Type*} [CommRing H] [HopfAlgebra ℝ H] (hsplit : SplitsOver ℝ ℂ H)

/-- The real numbers are the complex numbers fixed by the conjugation. -/
private theorem setOf_conjAe_eq : {z | conjAe z = z} = Set.range (algebraMap ℝ ℂ) := by
  ext z
  exact conj_eq_iff_real.trans (exists_congr fun r ↦ eq_comm)

/-- **One-parameter subgroups of the real points.** Let `X` be the group of characters over `ℂ` of
an affine group `T = Spec H` over `ℝ` which splits over `ℂ`. A homomorphism `y : X → ℂ` which
commutes with the complex conjugation is the logarithm of a continuous one-parameter subgroup `γ` of
`T(ℝ)`: the character `χ` takes the value `exp (t * y χ)` at `γ t`. -/
theorem exists_continuousMonoidHom_of_forall_smul_eq_conj
    (y : Additive (CharacterGroup ℝ ℂ H) →+ ℂ)
    (hy : ∀ χ, y (.ofMul (conjAe • χ)) = conj (y (.ofMul χ))) :
    ∃ γ : Multiplicative ℝ →ₜ* WithConv (H →ₐ[ℝ] ℝ), ∀ (t : ℝ) (χ : CharacterGroup ℝ ℂ H),
      (splitPointsMulEquiv ℂ hsplit (AlgHom.mapValue (Algebra.ofId ℝ ℂ) (γ (.ofAdd t))) χ : ℂ) =
        cexp (t * y (.ofMul χ)) := by
  let f : Multiplicative ℝ →* CharacterGroup ℝ ℂ H →* ℂˣ :=
    { toFun t :=
        { toFun χ := Units.mk0 (cexp (t.toAdd * y (.ofMul χ))) (exp_ne_zero _)
          map_one' := Units.ext (by simp)
          map_mul' χ ψ := Units.ext (by simp [mul_add, Complex.exp_add]) }
      map_one' := MonoidHom.ext fun χ ↦ Units.ext (by simp)
      map_mul' s t := MonoidHom.ext fun χ ↦ Units.ext (by simp [add_mul, Complex.exp_add]) }
  have hf (t : Multiplicative ℝ) : ∃ g : WithConv (H →ₐ[ℝ] ℝ),
      splitPointsMulEquiv ℂ hsplit (AlgHom.mapValue (Algebra.ofId ℝ ℂ) g) = f t :=
    (exists_splitPointsMulEquiv_mapValue_ofId_eq_iff hsplit (algebraMap ℝ ℂ).injective
      setOf_conjAe_eq).2 fun χ ↦ Units.ext (by simp [f, hy, ← exp_conj])
  choose γ hγ using hf
  have hinj : Function.Injective fun g : WithConv (H →ₐ[ℝ] ℝ) ↦
      splitPointsMulEquiv ℂ hsplit (AlgHom.mapValue (Algebra.ofId ℝ ℂ) g) :=
    (splitPointsMulEquiv ℂ hsplit).injective.comp
      (AlgHom.mapValue_injective (algebraMap ℝ ℂ).injective)
  refine ⟨⟨⟨⟨γ, hinj ?_⟩, fun s t ↦ hinj ?_⟩, ?_⟩, fun t χ ↦ ?_⟩
  · simp only [hγ, map_one]
  · simp only [hγ, map_mul]
  · -- The point topology is detected on the characters, since they span `ℂ ⊗[ℝ] H`.
    refine (AlgHom.isEmbedding_mapValue (ψ := Algebra.ofId ℝ ℂ)
      isometry_ofReal.isEmbedding).continuous_iff.2 (continuous_withConv_iff.2 fun h ↦ ?_)
    have key (x : ℂ ⊗[ℝ] H) : Continuous fun t ↦
        AlgHom.liftEquiv ℝ ℂ H ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) (γ t)).ofConv x := by
      induction (hsplit ▸ Submodule.mem_top : x ∈ Submodule.span ℂ _) using
        Submodule.span_induction with
      | mem x hx =>
        obtain ⟨χ, rfl⟩ := hx
        simp_rw [← val_splitPointsMulEquiv_apply ℂ hsplit, hγ]
        exact Complex.continuous_exp.comp
          ((continuous_ofReal.comp continuous_toAdd).mul continuous_const)
      | zero => simpa using continuous_const
      | add x x' _ _ hx hx' => simpa only [map_add] using hx.fun_add hx'
      | smul a x _ hx => simpa only [map_smul] using hx.fun_const_smul a
    simpa using key (1 ⊗ₜ h)
  · exact congrArg Units.val (DFunLike.congr_fun (hγ (.ofAdd t)) χ)

variable [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))]

/-- **The logarithm of a real point.** Let `f : X → ℂˣ` be a homomorphism which commutes with the
complex conjugation. Then `f χ = exp (y χ) * (-1) ^ w χ` for a homomorphism `y : X → ℂ` which
commutes with the complex conjugation and a homomorphism `w : X → ℤ` which is invariant under it. -/
private theorem exists_eq_cexp_mul_neg_one_zpow (f : CharacterGroup ℝ ℂ H →* ℂˣ)
    (hf : ∀ χ, f (conjAe • χ) = Units.map (conjAe : ℂ →* ℂ) (f χ)) :
    ∃ (y : Additive (CharacterGroup ℝ ℂ H) →+ ℂ) (w : CocharacterGroup ℝ ℂ H),
      (∀ χ, y (.ofMul (conjAe • χ)) = conj (y (.ofMul χ))) ∧ cocharacterAut H conjAe w = w ∧
      ∀ χ, (f χ : ℂ) = cexp (y (.ofMul χ)) * (-1) ^ w (.ofMul χ) := by
  -- Take logarithms: `f χ = exp (2 π i (z χ))`, since the group of characters is free.
  obtain ⟨z, hz⟩ := Module.projective_lifting_property expTwoPiIMulHom.toIntLinearMap
    (MonoidHom.toAdditive f).toIntLinearMap surjective_expTwoPiIMulHom
  have hz' (χ : CharacterGroup ℝ ℂ H) : (f χ : ℂ) = cexp (2 * π * I * z (.ofMul χ)) := by
    simpa using (congrArg (fun u ↦ (u.toMul : ℂ)) (LinearMap.congr_fun hz (.ofMul χ))).symm
  have hσ (χ : CharacterGroup ℝ ℂ H) : conjAe • conjAe • χ = χ := by
    rw [smul_smul, Algebra.IsQuadraticExtension.algEquiv_mul_self, one_smul]
  -- By the reality of `f`, the sum of `z (σ χ)` and the conjugate of `z χ` is an integer `w χ`.
  have hw (x : Additive (CharacterGroup ℝ ℂ H)) :
      ∃ m : ℤ, z (.ofMul (conjAe • x.toMul)) + conj (z x) = m := by
    have h := congrArg Units.val (hf x.toMul)
    rw [Units.coe_map, MonoidHom.coe_ofClass, conjAe_coe, hz', hz', ← exp_conj,
      ofMul_toMul] at h
    refine exp_two_pi_mul_I_mul_eq_one_iff.1 ?_
    rw [mul_add, Complex.exp_add, h, ← Complex.exp_add]
    simp [map_ofNat]
  choose w hw using hw
  let W : CocharacterGroup ℝ ℂ H := AddMonoidHom.toIntLinearMap
    { toFun := w
      map_zero' := by simpa using (hw 0).symm
      map_add' x x' := Int.cast_injective (α := ℂ) (by
        rw [Int.cast_add, ← hw, ← hw, ← hw]
        simp only [toMul_add, smul_mul', ofMul_mul, map_add]
        ring) }
  have hW (χ : CharacterGroup ℝ ℂ H) :
      z (.ofMul (conjAe • χ)) + conj (z (.ofMul χ)) = W (.ofMul χ) := hw (.ofMul χ)
  have hWσ (χ : CharacterGroup ℝ ℂ H) : W (.ofMul (conjAe • χ)) = W (.ofMul χ) := by
    refine Int.cast_injective (α := ℂ) ?_
    rw [← hW, hσ, ← map_intCast (starRingEnd ℂ) (W (.ofMul χ)), ← hW, map_add, conj_conj, add_comm]
  -- Subtracting `π i w` from the logarithm makes it real.
  refine ⟨(AddMonoidHom.mulLeft (2 * π * I)).comp (z.toAddMonoidHom -
    (AddMonoidHom.mulLeft (1 / 2)).comp ((Int.castAddHom ℂ).comp W.toAddMonoidHom)), W,
    fun χ ↦ ?_, LinearMap.ext fun x ↦ ?_, fun χ ↦ ?_⟩
  · have h := hW χ
    simp [hWσ, map_ofNat]
    linear_combination (2 * π * I) * h
  · obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
    rw [cocharacterAut_apply_ofMul, ← hWσ, smul_inv_smul]
  · rw [hz', neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← Complex.exp_add]
    congr 1
    simp
    ring

include hsplit

/-- **Real points are one-parameter subgroups times signs.** Let `T = Spec H` be a torus over `ℝ`:
it splits over `ℂ` and its characters over `ℂ` form a free abelian group. Every real point of `T`
has the form `γ(1) * a(-1)`, for a continuous one-parameter subgroup `γ : ℝ → T(ℝ)` and a
cocharacter `a : 𝔾ₘ → T` defined over `ℝ`. -/
theorem exists_eq_mul_pointsHom_neg_one (g : WithConv (H →ₐ[ℝ] ℝ)) :
    ∃ (γ : Multiplicative ℝ →ₜ* WithConv (H →ₐ[ℝ] ℝ)) (a : H →ₐc[ℝ] ℝ[T;T⁻¹]),
      g = γ (.ofAdd 1) * pointsHom ℝ a (-1) := by
  obtain ⟨y, w, hy, hw, hg⟩ := exists_eq_cexp_mul_neg_one_zpow _
    ((exists_splitPointsMulEquiv_mapValue_ofId_eq_iff hsplit (algebraMap ℝ ℂ).injective
      setOf_conjAe_eq).1 ⟨g, rfl⟩)
  obtain ⟨γ, hγ⟩ := exists_continuousMonoidHom_of_forall_smul_eq_conj hsplit y hy
  obtain ⟨a, rfl⟩ := (cocharacterAut_eq_self_iff_exists_baseChangeCocharacter hsplit
    (algebraMap ℝ ℂ).injective setOf_conjAe_eq).1 hw
  refine ⟨γ, a, AlgHom.mapValue_injective (φ := Algebra.ofId ℝ ℂ) (algebraMap ℝ ℂ).injective <|
    (splitPointsMulEquiv ℂ hsplit).injective <| MonoidHom.ext fun χ ↦ Units.ext ?_⟩
  have h1 : Units.map (Algebra.ofId ℝ ℂ).toMonoidHom (-1) = -1 := Units.ext (by simp)
  rw [hg, map_mul, map_mul, mul_apply, Units.val_mul, hγ, mapValue_pointsHom, h1,
    splitPointsMulEquiv_pointsHom_apply]
  simp

/-- **The components of the real points of a torus are represented by signs.** Every real point of a
torus `T = Spec H` is the product of a point of the identity component and the value `a(-1)` of a
cocharacter `a : 𝔾ₘ → T` defined over `ℝ`. -/
theorem exists_mem_connectedComponentOfOne_eq_mul_pointsHom_neg_one (g : WithConv (H →ₐ[ℝ] ℝ)) :
    ∃ h ∈ Subgroup.connectedComponentOfOne (WithConv (H →ₐ[ℝ] ℝ)), ∃ a : H →ₐc[ℝ] ℝ[T;T⁻¹],
      g = h * pointsHom ℝ a (-1) := by
  obtain ⟨γ, a, h⟩ := exists_eq_mul_pointsHom_neg_one hsplit g
  exact ⟨_, γ.mem_connectedComponentOfOne _, a, h⟩

/-- Two homomorphisms from the real points of a torus to a monoid are equal if they agree on the
identity component and at the signs `a(-1)` of the cocharacters `a` defined over `ℝ`. -/
theorem monoidHom_eq_of_eqOn_connectedComponentOfOne {M : Type*} [Monoid M]
    {φ ψ : WithConv (H →ₐ[ℝ] ℝ) →* M}
    (h₀ : Set.EqOn φ ψ (Subgroup.connectedComponentOfOne (WithConv (H →ₐ[ℝ] ℝ))))
    (hsign : ∀ a : H →ₐc[ℝ] ℝ[T;T⁻¹], φ (pointsHom ℝ a (-1)) = ψ (pointsHom ℝ a (-1))) :
    φ = ψ := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨h, hh, a, rfl⟩ := exists_mem_connectedComponentOfOne_eq_mul_pointsHom_neg_one hsplit g
  rw [map_mul, map_mul, h₀ hh, hsign]

/-- **Characters of the real points of a torus.** Two continuous characters of `T(ℝ)` with values in
`ℂˣ`, where `T` is a torus, are equal if they have the same differential, that is, the same
derivative at `0` along every continuous one-parameter subgroup, and if they agree at the signs
`a(-1)` of the cocharacters `a` defined over `ℝ`. -/
theorem continuousMonoidHom_eq_of_deriv_eq {φ ψ : WithConv (H →ₐ[ℝ] ℝ) →ₜ* ℂˣ}
    (hderiv : ∀ γ : Multiplicative ℝ →ₜ* WithConv (H →ₐ[ℝ] ℝ),
      deriv (fun t : ℝ ↦ (φ (γ (.ofAdd t)) : ℂ)) 0 = deriv (fun t : ℝ ↦ (ψ (γ (.ofAdd t)) : ℂ)) 0)
    (hsign : ∀ a : H →ₐc[ℝ] ℝ[T;T⁻¹], φ (pointsHom ℝ a (-1)) = ψ (pointsHom ℝ a (-1))) :
    φ = ψ := by
  refine ContinuousMonoidHom.ext fun g ↦ ?_
  obtain ⟨γ, a, rfl⟩ := exists_eq_mul_pointsHom_neg_one hsplit g
  obtain ⟨s, hs, -⟩ := existsUnique_eq_expUnitHom_complex (φ.comp γ)
  obtain ⟨s', hs', -⟩ := existsUnique_eq_expUnitHom_complex (ψ.comp γ)
  have h := hderiv γ
  simp_rw [← ContinuousMonoidHom.comp_toFun, hs, hs'] at h
  rw [(hasDerivAt_expUnitHom_val_zero s).deriv, (hasDerivAt_expUnitHom_val_zero s').deriv] at h
  rw [map_mul, map_mul, hsign, ← ContinuousMonoidHom.comp_toFun, hs, h, ← hs',
    ContinuousMonoidHom.comp_toFun]

/-- The square of a real point of a torus lies in the identity component. -/
theorem sq_mem_connectedComponentOfOne (g : WithConv (H →ₐ[ℝ] ℝ)) :
    g ^ 2 ∈ Subgroup.connectedComponentOfOne (WithConv (H →ₐ[ℝ] ℝ)) := by
  obtain ⟨h, hh, a, rfl⟩ := exists_mem_connectedComponentOfOne_eq_mul_pointsHom_neg_one hsplit g
  rw [← QuotientGroup.eq_one_iff] at hh ⊢
  rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, hh, one_mul, ← QuotientGroup.mk_pow, ← map_pow,
    neg_one_sq, map_one, QuotientGroup.mk_one]

/-- **The real points of an anisotropic torus are connected.** Here a torus is anisotropic if its
only cocharacter defined over `ℝ` is the trivial one. -/
theorem connectedSpace_of_forall_eq_trivialCocharacter
    (h : ∀ a : H →ₐc[ℝ] ℝ[T;T⁻¹], a = trivialCocharacter ℝ H) :
    ConnectedSpace (WithConv (H →ₐ[ℝ] ℝ)) := by
  rw [← Subgroup.connectedComponentOfOne_eq_top_iff, eq_top_iff]
  intro g _
  obtain ⟨h', hh', a, rfl⟩ := exists_mem_connectedComponentOfOne_eq_mul_pointsHom_neg_one hsplit g
  rwa [h a, pointsHom_trivialCocharacter, one_apply, mul_one]

end TauCeti.MultiplicativeType

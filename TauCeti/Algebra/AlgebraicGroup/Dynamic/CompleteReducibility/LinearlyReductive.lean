/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Filtration
import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# The image of a linearly reductive group is completely reducible

Let `G` be an affine group of finite type over an algebraically closed field `k`, and let `R → G` be
a homomorphism from a reduced linearly reductive affine group of finite type. This file proves that
the image of `R(k)` in `G(k)` is `G`-completely reducible. The group `G` need not be smooth,
connected or reductive, and the characteristic of `k` is arbitrary.

The same argument applies to each homomorphism `ρ : M → G(k)` from an abstract group whose
coordinates lie in an algebra of functions on `M` with an invariant mean. For a finite group `M`
whose order is invertible in `k`, this is the average over `M`.

## Proof

Let `ρ` take values in `P(λ)`, let `μ` be the limit of `ρ`, and let `Uₙ` be the terms of the
congruence filtration of `U(λ)` (`TauCeti.Cocharacter.unipotentFiltration`). For `0 < n`, the
quotient `Uₙ / Uₙ₊₁` embeds in the tangent space of `G` at the identity, and its image is a
finite-dimensional subspace.

If `ρ μ⁻¹` takes values in `Uₙ`, then its class is a cocycle with values in this subspace. The mean
of the cocycle is the class of some `u` in `Uₙ`, and replacing `ρ` by `u⁻¹ ρ u` moves `ρ μ⁻¹` into
`Uₙ₊₁`. For large `n` the group `Uₙ` is trivial.

## Main results

* `Subgroup.isGCompletelyReducible_range_of_invariant_mean`: the theorem for an algebra of
  functions with an invariant mean.
* `Subgroup.isGCompletelyReducible_range_of_natCast_card_ne_zero`: the case of a finite group whose
  order is invertible in `k`.
* `Subgroup.isGCompletelyReducible_range_mapDomain_of_isLinearlyReductive`: the case of a
  linearly reductive group.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), Lemma 2.6.
-/

public section

open WithConv BialgHom TauCeti TauCeti.Bialgebra TauCeti.Cocharacter

namespace TauCeti.Cocharacter

section Mean

variable {k H M C : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  {l : H →ₐc[k] LaurentPolynomial k} [CommRing C] [Algebra k C] (e : C →ₐ[k] (M → k))

/-- The coordinates of `ρ : M → G(k)` lie in the algebra of functions `C`. -/
private def HasCoordinatesIn (ρ : M → WithConv (H →ₐ[k] k)) : Prop :=
  ∃ γ : H →ₗ[k] C, ∀ m h, e (γ h) m = (ρ m).ofConv h

variable {e}

private theorem HasCoordinatesIn.const (g : WithConv (H →ₐ[k] k)) : HasCoordinatesIn e fun _ ↦ g :=
  ⟨(Algebra.linearMap k C).comp g.ofConv.toLinearMap, fun m h ↦ by simp⟩

private theorem HasCoordinatesIn.mul {ρ σ : M → WithConv (H →ₐ[k] k)} (hρ : HasCoordinatesIn e ρ)
    (hσ : HasCoordinatesIn e σ) : HasCoordinatesIn e fun m ↦ ρ m * σ m := by
  obtain ⟨γ, hγ⟩ := hρ
  obtain ⟨δ, hδ⟩ := hσ
  refine ⟨(toConv γ * toConv δ).ofConv, fun m h ↦ ?_⟩
  let φ : C →ₐ[k] k := (Pi.evalAlgHom k (fun _ : M ↦ k) m).comp e
  have hγ' : φ.toLinearMap.comp γ = (ρ m).ofConv.toLinearMap := LinearMap.ext (hγ m)
  have hδ' : φ.toLinearMap.comp δ = (σ m).ofConv.toLinearMap := LinearMap.ext (hδ m)
  have hmul := LinearMap.algHom_comp_convMul_distrib φ (toConv γ) (toConv δ)
  rw [ofConv_toConv, ofConv_toConv, hγ', hδ', ← AlgHom.toLinearMap_convMul] at hmul
  exact LinearMap.congr_fun hmul h

private theorem HasCoordinatesIn.inv {ρ : M → WithConv (H →ₐ[k] k)} (hρ : HasCoordinatesIn e ρ) :
    HasCoordinatesIn e fun m ↦ (ρ m)⁻¹ := by
  obtain ⟨γ, hγ⟩ := hρ
  refine ⟨γ.comp (HopfAlgebra.antipode k), fun m h ↦ ?_⟩
  simp only [LinearMap.comp_apply, hγ, WithConv.algHom_inv_def, ofConv_toConv,
    AlgHom.antipodeComp_apply]

private theorem HasCoordinatesIn.limit {ρ : M → WithConv (H →ₐ[k] k)} (hρ : HasCoordinatesIn e ρ)
    (hP : ∀ m, ρ m ∈ parabolic k l) : HasCoordinatesIn e fun m ↦ limit k l ⟨ρ m, hP m⟩ := by
  obtain ⟨γ, hγ⟩ := hρ
  refine ⟨γ.comp (conjugationCoeff l 0), fun m h ↦ ?_⟩
  rw [LinearMap.comp_apply, hγ, limit_apply_eq_coeff_conjugate, coeff_conjugate,
    conjugationCoeff_apply]

variable [Group M] {I : C →ₗ[k] k}
  (hI : ∀ (a b : C) (r : M) (z : k), (∀ s, e a (r * s) = z + e b s) → I a = z + I b)

include hI in
/-- The mean of the graded pieces of a family in the `n`-th term of the filtration is the graded
piece of a point of this term. -/
private theorem exists_unipotentFiltrationCotangentHom_eq_mean [IsAlgClosed k]
    [Algebra.FiniteType k H] {n : ℕ} (hn : 0 < n) {σ : M → unipotentFiltration k l n}
    {γ : H →ₗ[k] C} (hγ : ∀ m h, e (γ h) m = (σ m).val.ofConv h) :
    ∃ u : unipotentFiltration k l n, ∀ h,
      (unipotentFiltrationCotangentHom l hn u).toAdd (cotangentMap k H h) =
        I (γ (conjugationCoeff l n h)) := by
  let W := (unipotentFiltrationTangentSubmodule l hn).map (cotangentMap k H).dualMap
  have hW : I ∘ₗ γ ∘ₗ conjugationCoeff l n ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator]
    intro h hh
    have h0 (s : M) : e (γ (conjugationCoeff l n h)) (1 * s) = 0 + e 0 s := by
      rw [hγ, map_zero, Pi.zero_apply, add_zero,
        ← toAdd_unipotentFiltrationCotangentHom_cotangentMap l hn]
      exact (Submodule.mem_dualCoannihilator h).mp hh _ (Submodule.mem_map_of_mem
        (mem_unipotentFiltrationTangentSubmodule_iff.mpr ⟨σ (1 * s), rfl⟩))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hI _ _ _ _ h0, map_zero, add_zero]
  obtain ⟨φ, hφ, hu⟩ := Submodule.mem_map.mp hW
  obtain ⟨u, rfl⟩ := mem_unipotentFiltrationTangentSubmodule_iff.mp hφ
  exact ⟨u, fun h ↦ LinearMap.congr_fun hu h⟩

include hI in
/-- If the products `ρ m * (μ m)⁻¹` lie in the `n`-th term of the filtration, then after conjugation
of `ρ` by a point of this term they lie in the next term. -/
private theorem exists_conj_mem_unipotentFiltration_succ [IsAlgClosed k] [Algebra.FiniteType k H]
    {n : ℕ} (hn : 0 < n) {ρ μ : M →* WithConv (H →ₐ[k] k)} (hμ : ∀ m, μ m ∈ levi k l)
    (hreg : HasCoordinatesIn e fun m ↦ ρ m * (μ m)⁻¹)
    (hρ : ∀ m, ρ m * (μ m)⁻¹ ∈ unipotentFiltration k l n) :
    ∃ u ∈ unipotentFiltration k l n, ∀ m,
      u⁻¹ * ρ m * u * (μ m)⁻¹ ∈ unipotentFiltration k l (n + 1) := by
  obtain ⟨γ, hγ⟩ := hreg
  let σ (m : M) : unipotentFiltration k l n := ⟨ρ m * (μ m)⁻¹, hρ m⟩
  let conj (m : M) (u : unipotentFiltration k l n) : unipotentFiltration k l n :=
    ⟨μ m * u.val * (μ m)⁻¹, conj_mem_unipotentFiltration (levi_le_parabolic (hμ m)) u.property⟩
  obtain ⟨u, hu⟩ := exists_unipotentFiltrationCotangentHom_eq_mean hI hn (σ := σ) hγ
  refine ⟨u, u.property, fun m ↦ ?_⟩
  have hker : u⁻¹ * σ m * conj m u ∈ (unipotentFiltrationCotangentHom l hn).ker := by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun c ↦ ?_)
    obtain ⟨h, rfl⟩ := cotangentMap_surjective k H c
    -- The cocycle relation, averaged over the second variable.
    have hcoc : I (γ (conjugationCoeff l n h)) =
        (unipotentFiltrationCotangentHom l hn (σ m)).toAdd (cotangentMap k H h) +
          I (γ (conjugationCoeff l n (HopfAlgebra.pointConjugationAlgHom (μ m) h))) := by
      refine hI _ _ m _ fun s ↦ ?_
      have hms : σ (m * s) = σ m * conj m (σ s) := Subtype.ext <| by
        simp only [σ, conj, map_mul, Subgroup.coe_mul]
        group
      rw [hγ, hγ, ← toAdd_unipotentFiltrationCotangentHom_cotangentMap l hn (σ (m * s)),
        ← toAdd_unipotentFiltrationCotangentHom_cotangentMap l hn (σ s), hms, map_mul, toAdd_mul,
        LinearMap.add_apply, toAdd_unipotentFiltrationCotangentHom_conj_cotangentMap hn (hμ m)]
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.zero_apply]
    rw [toAdd_unipotentFiltrationCotangentHom_conj_cotangentMap hn (hμ m), hu, hu, hcoc]
    ring
  rw [ker_unipotentFiltrationCotangentHom, Subgroup.mem_subgroupOf] at hker
  convert hker using 1
  simp only [σ, conj, Subgroup.coe_mul, Subgroup.coe_inv]
  group

end Mean

end TauCeti.Cocharacter

namespace Subgroup

variable {k H : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **Complete reducibility from an invariant mean.** Let `ρ : M → G(k)` be a homomorphism whose
coordinates `m ↦ ρ(m)(h)` are the functions `e (γ h)` of an algebra `e : C → (M → k)` of functions
on `M`. Suppose that `C` has a linear functional `I` such that `I a = z + I b` whenever the left
translate of `e a` by some `r` is `z + e b` with `z` constant. Then the image of `ρ` is
`G`-completely reducible. -/
theorem isGCompletelyReducible_range_of_invariant_mean {M C : Type*} [Group M] [CommRing C]
    [Algebra k C] (e : C →ₐ[k] (M → k)) (I : C →ₗ[k] k)
    (hI : ∀ (a b : C) (r : M) (z : k), (∀ s, e a (r * s) = z + e b s) → I a = z + I b)
    (ρ : M →* WithConv (H →ₐ[k] k)) (γ : H →ₗ[k] C) (hγ : ∀ m h, e (γ h) m = (ρ m).ofConv h) :
    IsGCompletelyReducible ρ.range := by
  refine isGCompletelyReducible_iff_exists_limit_eq_conj.mpr fun l hΓ ↦ ?_
  have hP (m : M) : ρ m ∈ parabolic k l := hΓ ⟨m, rfl⟩
  let μ : M →* WithConv (H →ₐ[k] k) := (limit k l).comp (ρ.codRestrict _ hP)
  have hμ (m : M) : μ m ∈ levi k l := limit_mem_levi ⟨ρ m, hP m⟩
  have hμ_apply (m : M) : μ m = limit k l ⟨ρ m, hP m⟩ := rfl
  have hreg : HasCoordinatesIn e ρ := ⟨γ, hγ⟩
  have hregμ : HasCoordinatesIn e μ := HasCoordinatesIn.limit hreg hP
  have step (n : ℕ) : ∃ q ∈ unipotentFiltration k l 1, ∀ m,
      q⁻¹ * ρ m * q * (μ m)⁻¹ ∈ unipotentFiltration k l (n + 1) := by
    induction n with
    | zero =>
      refine ⟨1, one_mem _, fun m ↦ ?_⟩
      rw [zero_add, unipotentFiltration_one, inv_one, one_mul, mul_one, hμ_apply]
      exact mul_limit_inv_mem_unipotent (hP m)
    | succ n ih =>
      obtain ⟨q, hq, hqn⟩ := ih
      let σ : M →* WithConv (H →ₐ[k] k) := (MulAut.conj q⁻¹).toMonoidHom.comp ρ
      have hσ (m : M) : σ m = q⁻¹ * ρ m * q := by simp [σ]
      have hregσ : HasCoordinatesIn e fun m ↦ σ m * (μ m)⁻¹ := by
        simp only [hσ]
        exact (((HasCoordinatesIn.const q⁻¹).mul hreg).mul (HasCoordinatesIn.const q)).mul hregμ.inv
      obtain ⟨u, hu, hun⟩ := exists_conj_mem_unipotentFiltration_succ hI (ρ := σ)
        n.succ_pos hμ hregσ fun m ↦ by rw [hσ]; exact hqn m
      refine ⟨q * u, mul_mem hq (unipotentFiltration_antitone k l (Nat.le_add_left 1 n) hu),
        fun m ↦ ?_⟩
      have := hun m
      rw [hσ] at this
      simpa only [mul_inv_rev, mul_assoc] using this
  obtain ⟨N, hN⟩ := exists_unipotentFiltration_eq_bot (A := k) l
  obtain ⟨q, hq, hqN⟩ := step N
  refine ⟨q⁻¹, inv_mem (unipotentFiltration_le_parabolic hq), ?_⟩
  rintro _ ⟨m, rfl⟩
  have h1 : q⁻¹ * ρ m * q * (μ m)⁻¹ ∈ unipotentFiltration k l N :=
    unipotentFiltration_antitone k l N.le_succ (hqN m)
  rw [hN, Subgroup.mem_bot, mul_inv_eq_one] at h1
  rw [inv_inv]
  exact h1.symm

/-- The image in `G(k)` of a finite group whose order is invertible in `k` is `G`-completely
reducible. The hypothesis `hM` implies that `M` is finite, since `Nat.card M = 0` for an infinite
`M`. -/
theorem isGCompletelyReducible_range_of_natCast_card_ne_zero {M : Type*} [Group M]
    (hM : (Nat.card M : k) ≠ 0) (ρ : M →* WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible ρ.range := by
  have := Nat.finite_of_card_ne_zero fun h ↦ hM (by rw [h, Nat.cast_zero])
  have := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card] at hM
  refine isGCompletelyReducible_range_of_invariant_mean (C := M → k) (AlgHom.id k _)
    ((Fintype.card M : k)⁻¹ • ∑ m, LinearMap.proj (R := k) (φ := fun _ : M ↦ k) m)
    (fun a b r z h ↦ ?_) ρ
    (LinearMap.pi fun m ↦ (ρ m).ofConv.toLinearMap) fun _ _ ↦ by simp
  have h' (s : M) : a (r * s) = z + b s := by simpa using h s
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft r) a]
  simp only [Equiv.coe_mulLeft, h', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [mul_add, inv_mul_cancel_left₀ hM]

end Subgroup

namespace Subgroup

universe u v

variable {k : Type u} {H : Type*} {C : Type v} [Field k] [IsAlgClosed k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing C] [HopfAlgebra k C]
  [Algebra.FiniteType k C] [IsReduced C]

/-- If the left translate of `a` by `r` is `z + b` on points, with `z` constant, then a normalized
left invariant integral `I` satisfies `I a = z + I b`. -/
private theorem apply_eq_add_of_forall_mul_apply_eq {I : C →ₗ[k] k}
    (hI : I.IsLeftInvariantIntegral) (hone : I 1 = 1) {a b : C} {r : WithConv (C →ₐ[k] k)} {z : k}
    (h : ∀ s : C →ₐ[k] k, (r * toConv s).ofConv a = z + s b) : I a = z + I b := by
  -- Points separate the elements of the reduced algebra `C`.
  have hab : HopfAlgebra.leftTranslationAlgEquiv r a = algebraMap k C z + b := by
    refine eq_of_forall_algHom_apply_eq (k := k) (K := k) fun s ↦ ?_
    have hr : AlgHom.mapValue (Algebra.ofId k k) r = r := by
      ext x
      simp
    have hs := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv r (toConv s)
    rw [hr] at hs
    have hsa := congr(($hs).ofConv a)
    rw [h] at hsa
    simpa using hsa
  rw [← hI.apply_leftTranslationAlgEquiv r a, hab, map_add, Algebra.algebraMap_eq_smul_one,
    map_smul, hone, smul_eq_mul, mul_one]

/-- **The image of a linearly reductive group is completely reducible.** Let `f` be the
comorphism of a homomorphism `R → G` of affine groups of finite type over an algebraically closed
field `k`, with `R` reduced and linearly reductive. Then the image of `R(k)` in `G(k)` is
`G`-completely reducible. -/
theorem isGCompletelyReducible_range_mapDomain_of_isLinearlyReductive
    (hC : Coalgebra.IsLinearlyReductive.{u, v, u} k C) (f : H →ₐc[k] C) :
    IsGCompletelyReducible (BialgHom.mapDomain (A := k) f).range := by
  let e : C →ₐ[k] (WithConv (C →ₐ[k] k) → k) := AlgHom.pi fun s ↦ s.ofConv
  let I := sweedlerIntegral hC.sSup_simpleCoefficientSubmodules_eq_top
  have hI : I.IsLeftInvariantIntegral := isLeftInvariantIntegral_sweedlerIntegral _
  have hone : I 1 = 1 := sweedlerIntegral_one _
  refine isGCompletelyReducible_range_of_invariant_mean e I
    (fun a b r z h ↦ apply_eq_add_of_forall_mul_apply_eq hI hone fun s ↦ by
      simpa [e] using h (toConv s)) _ (f : H →ₐ[k] C).toLinearMap fun s x ↦ ?_
  simp [e, BialgHom.mapDomain_apply]

end Subgroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.MonoidAlgebra.Supported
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

Let `ρ` take values in `P(λ)`, let `μ` be the limit of `ρ`, and let `U` be the kernel of the limit
map. Filter `U` by the subgroups `Uₙ` of the points `u` for which `λ(t) u λ(t)⁻¹` is congruent to
`1` modulo `tⁿ`. The coefficient of `tⁿ` embeds `Uₙ / Uₙ₊₁` in the dual of the coordinate ring,
and its image is a subspace, because `λ(s)` acts on it by `sⁿ` and `k` is algebraically closed. This
subspace is finite-dimensional, because it consists of derivations at the identity, which are
determined by their values on finitely many generators of the coordinate ring.

If `ρ μ⁻¹` takes values in `Uₙ`, then its class is a cocycle with values in this subspace. The mean
of the cocycle is the class of some `u` in `Uₙ`, and conjugation of `ρ` by `u` moves `ρ μ⁻¹` into
`Uₙ₊₁`.
For large `n` the group `Uₙ` is trivial.

## Main results

* `Subgroup.isGCompletelyReducible_range_of_invariant_mean`: the theorem for an algebra of
  functions with an invariant mean.
* `Subgroup.isGCompletelyReducible_range_of_finite`: the case of a finite group whose order is
  invertible in `k`.
* `Subgroup.isGCompletelyReducible_range_mapDomain_of_isLinearlyReductive`: the case of a
  linearly reductive group.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), Lemma 2.6.
-/

public section

open AddMonoidAlgebra (supported mem_supported' supported_mono mul_mem_supported_of_add_subset)
open WithConv BialgHom TauCeti TauCeti.Cocharacter LaurentPolynomial

namespace TauCeti.Cocharacter

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The family `t ↦ λ(t) u λ(t)⁻¹ - 1`, as a linear map on the coordinate ring. -/
private noncomputable def deviation (l : H →ₐc[k] LaurentPolynomial k)
    (u : WithConv (H →ₐ[k] k)) : WithConv (H →ₗ[k] LaurentPolynomial k) :=
  toConv (conjugate k l u).ofConv.toLinearMap - 1

variable (l : H →ₐc[k] LaurentPolynomial k)

private theorem deviation_apply (u : WithConv (H →ₐ[k] k)) (h : H) :
    (deviation l u).ofConv h =
      (conjugate k l u).ofConv h - algebraMap k (LaurentPolynomial k) (Coalgebra.counit h) := by
  simp [-conjugate_apply, deviation, LinearMap.convOne_def]

private theorem coeff_deviation (u : WithConv (H →ₐ[k] k)) (h : H) {n : ℤ} (hn : n ≠ 0) :
    ((deviation l u).ofConv h).coeff n = u.ofConv (conjugationCoeff l n h) := by
  rw [deviation_apply, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_conjugate,
    ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply, conjugationCoeff_apply]
  simp [hn]

private theorem deviation_one : deviation l (1 : WithConv (H →ₐ[k] k)) = 0 := by
  rw [deviation, map_one, AlgHom.toLinearMap_convOne, sub_self]

private theorem deviation_mul (u v : WithConv (H →ₐ[k] k)) :
    deviation l (u * v) = deviation l u + deviation l v + deviation l u * deviation l v := by
  simp only [deviation, map_mul, AlgHom.toLinearMap_convMul, sub_mul, mul_sub, mul_one, one_mul]
  abel

private theorem mul_apply_mem_supported {f g : WithConv (H →ₗ[k] LaurentPolynomial k)} {m n : ℤ}
    (hf : ∀ h, f.ofConv h ∈ supported k k (Set.Ici m))
    (hg : ∀ h, g.ofConv h ∈ supported k k (Set.Ici n)) (h : H) :
    (f * g).ofConv h ∈ supported k k (Set.Ici (m + n)) :=
  Submodule.mul_le.mpr
    (fun _ hp _ hq ↦ mul_mem_supported_of_add_subset (Set.Ici_add_Ici_subset ..) hp hq)
    (LinearMap.convMul_apply_mem_mul hf hg h)

/-- The points `u` for which `λ(t) u λ(t)⁻¹` is congruent to `1` modulo `tⁿ`. -/
private noncomputable def congruence (n : ℕ) : Subgroup (WithConv (H →ₐ[k] k)) where
  carrier := {u | ∀ h, (deviation l u).ofConv h ∈ supported k k (Set.Ici (n : ℤ))}
  one_mem' h := by simp [deviation_one]
  mul_mem' {u v} hu hv h := by
    rw [deviation_mul]
    exact add_mem (add_mem (hu h) (hv h))
      (supported_mono (Set.Ici_subset_Ici.mpr (by omega)) (mul_apply_mem_supported hu hv h))
  inv_mem' {u} hu h := by
    have h' := hu (HopfAlgebra.antipode k h)
    rw [deviation_apply, HopfAlgebra.counit_antipode] at h'
    rwa [deviation_apply, map_inv, WithConv.algHom_inv_def, ofConv_toConv,
      AlgHom.antipodeComp_apply]

variable {l}

private theorem mem_congruence {n : ℕ} {u : WithConv (H →ₐ[k] k)} :
    u ∈ congruence l n ↔ ∀ h, (deviation l u).ofConv h ∈ supported k k (Set.Ici (n : ℤ)) :=
  Iff.rfl

private theorem mem_congruence_iff_coeff {n : ℕ} {u : WithConv (H →ₐ[k] k)} :
    u ∈ congruence l n ↔ ∀ h, ∀ i < (n : ℤ), ((deviation l u).ofConv h).coeff i = 0 := by
  simp only [mem_congruence, mem_supported', Set.mem_Ici, not_le]

private theorem mem_congruence_succ {n : ℕ} {u : WithConv (H →ₐ[k] k)} (hu : u ∈ congruence l n)
    (h : ∀ x, ((deviation l u).ofConv x).coeff n = 0) : u ∈ congruence l (n + 1) := by
  rw [mem_congruence_iff_coeff] at hu ⊢
  intro x i hi
  obtain hi | rfl : i < (n : ℤ) ∨ i = n := by omega
  exacts [hu x i hi, h x]

/-- On `Uₙ`, the coefficient of degree `n` is additive. -/
private theorem coeff_deviation_mul {n : ℕ} (hn : 0 < n) {u v : WithConv (H →ₐ[k] k)}
    (hu : u ∈ congruence l n) (hv : v ∈ congruence l n) (h : H) :
    ((deviation l (u * v)).ofConv h).coeff n =
      ((deviation l u).ofConv h).coeff n + ((deviation l v).ofConv h).coeff n := by
  have h0 := mem_supported'.mp (mul_apply_mem_supported hu hv h) n (by rw [Set.mem_Ici]; omega)
  rw [deviation_mul]
  simpa using h0

private theorem coeff_deviation_inv {n : ℕ} (hn : 0 < n) {u : WithConv (H →ₐ[k] k)}
    (hu : u ∈ congruence l n) (h : H) :
    ((deviation l u⁻¹).ofConv h).coeff n = -((deviation l u).ofConv h).coeff n := by
  have := coeff_deviation_mul hn (inv_mem hu) hu h
  rw [inv_mul_cancel, deviation_one] at this
  exact eq_neg_of_add_eq_zero_left (by simpa using this.symm)

private theorem mem_congruence_one_iff {u : WithConv (H →ₐ[k] k)} :
    u ∈ congruence l 1 ↔ u ∈ unipotent k l := by
  have hc (x : H) (i : ℤ) : (algebraMap k (LaurentPolynomial k) (Coalgebra.counit x)).coeff i =
      if i = 0 then Coalgebra.counit x else 0 := by
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
  rw [mem_unipotent_iff]
  constructor
  · intro hu
    have h (x : H) (i : ℤ) (hi : i < 1) :=
      mem_congruence_iff_coeff.mp hu x i (by exact_mod_cast hi)
    simp only [deviation_apply, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero, hc] at h
    refine ⟨mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mpr fun x i hi ↦ ?_,
      limit_eq_one_iff_coeff_conjugate.mpr fun x ↦ ?_⟩
    · rw [h x i (by omega), ite_eq_right hi.ne]
    · simpa using h x 0 one_pos
  · rintro ⟨hP, hlim⟩
    refine mem_congruence_iff_coeff.mpr fun x i hi ↦ ?_
    rw [deviation_apply, AddMonoidAlgebra.coeff_sub, sub_apply, hc, sub_eq_zero]
    obtain hi | rfl : i < 0 ∨ i = 0 := by omega
    · rw [mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mp hP x i hi, ite_eq_right hi.ne]
    · simpa using limit_eq_one_iff_coeff_conjugate.mp hlim x

/-- Conjugation by a point of `Z(λ)` acts on the deviation through the coordinate ring. -/
private theorem deviation_conj {g : WithConv (H →ₐ[k] k)} (hg : g ∈ levi k l)
    (u : WithConv (H →ₐ[k] k)) (h : H) :
    (deviation l (g * u * g⁻¹)).ofConv h =
      (deviation l u).ofConv (HopfAlgebra.pointConjugationAlgHom g h) := by
  have hc (x : WithConv (H →ₐ[k] LaurentPolynomial k)) :
      x.ofConv (HopfAlgebra.pointConjugationAlgHom g h) =
        (constPoint k g * x * (constPoint k g)⁻¹).ofConv h := by
    have := HopfAlgebra.comp_pointConjugationAlgHom g x
    rw [← constPoint_mapValue_ofId] at this
    simpa using congr(($this).ofConv h)
  have h1 := hc 1
  rw [mul_one, mul_inv_cancel] at h1
  rw [deviation_apply, deviation_apply, map_mul, map_mul, map_inv, mem_levi_iff.mp hg, hc]
  exact congrArg _ h1.symm

private theorem conj_mem_congruence {n : ℕ} {g u : WithConv (H →ₐ[k] k)} (hg : g ∈ levi k l)
    (hu : u ∈ congruence l n) : g * u * g⁻¹ ∈ congruence l n :=
  mem_congruence.mpr fun h ↦ by
    rw [deviation_conj hg]
    exact mem_congruence.mp hu _

private theorem laurentEval_C_mul_T (s : kˣ) (a : k) (n : ℤ) :
    laurentEval (R := k) s (C a * T n) = ((s ^ n : kˣ) : k) * a := by
  rw [map_mul, laurentEval_T, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, mul_comm]
  simp

/-- Conjugation by `λ(s)` multiplies the coefficient of degree `n` by `sⁿ`. -/
private theorem coeff_deviation_pointsHom_conj (s : kˣ) (u : WithConv (H →ₐ[k] k)) (h : H) {n : ℤ}
    (hn : n ≠ 0) :
    ((deviation l (pointsHom k l s * u * (pointsHom k l s)⁻¹)).ofConv h).coeff n =
      ((s ^ n : kˣ) : k) * ((deviation l u).ofConv h).coeff n := by
  rw [coeff_deviation l _ h hn, coeff_deviation l _ h hn, ← mapValue_laurentEval_conjugate,
    conjugationCoeff_apply]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    conjugate_ofConv_coeff_conjugationAlgHom, laurentEval_C_mul_T]

private theorem congruence_antitone : Antitone (congruence l) :=
  fun _ _ hmn _ hu ↦ mem_congruence.mpr fun h ↦
    supported_mono (Set.Ici_subset_Ici.mpr (by exact_mod_cast hmn)) (mem_congruence.mp hu h)

/-- The coefficients of degree `n` of the points of `Uₙ` form a subspace of the dual of the
coordinate ring. -/
private noncomputable def leadingSubmodule [IsAlgClosed k] (l : H →ₐc[k] LaurentPolynomial k)
    {n : ℕ} (hn : 0 < n) : Submodule k (Module.Dual k H) where
  carrier := {φ | ∃ u ∈ congruence l n, ∀ h, φ h = ((deviation l u).ofConv h).coeff n}
  zero_mem' := ⟨1, one_mem _, by simp [deviation_one]⟩
  add_mem' := by
    rintro φ ψ ⟨u, hu, hφ⟩ ⟨v, hv, hψ⟩
    exact ⟨u * v, mul_mem hu hv, fun h ↦ by
      rw [coeff_deviation_mul hn hu hv, LinearMap.add_apply, hφ, hψ]⟩
  smul_mem' := by
    rintro c φ ⟨u, hu, hφ⟩
    obtain rfl | hc := eq_or_ne c 0
    · exact ⟨1, one_mem _, by simp [deviation_one]⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c hn
    have hs0 : s ≠ 0 := by rintro rfl; exact hc (by rw [← hs, zero_pow hn.ne'])
    refine ⟨_, conj_mem_congruence (pointsHom_mem_levi (Units.mk0 s hs0)) hu, fun h ↦ ?_⟩
    rw [coeff_deviation_pointsHom_conj _ _ _ (by exact_mod_cast hn.ne'), ← hφ]
    simp [hs]

/-- The coefficient of degree `n` of a point of `Uₙ` is a derivation at the identity. -/
private theorem coeff_deviation_algebra_mul {n : ℕ} (hn : 0 < n) {u : WithConv (H →ₐ[k] k)}
    (hu : u ∈ congruence l n) (x y : H) :
    ((deviation l u).ofConv (x * y)).coeff n =
      Coalgebra.counit (R := k) x * ((deviation l u).ofConv y).coeff n +
        Coalgebra.counit (R := k) y * ((deviation l u).ofConv x).coeff n := by
  have h0 := mem_supported'.mp (mul_mem_supported_of_add_subset (Set.Ici_add_Ici_subset ..)
    (mem_congruence.mp hu x) (mem_congruence.mp hu y)) n (by rw [Set.mem_Ici]; omega)
  have key : (deviation l u).ofConv (x * y) =
      Coalgebra.counit (R := k) x • (deviation l u).ofConv y +
        Coalgebra.counit (R := k) y • (deviation l u).ofConv x +
          (deviation l u).ofConv x * (deviation l u).ofConv y := by
    simp only [deviation_apply, map_mul, Bialgebra.counit_mul, Algebra.smul_def]
    ring
  rw [key]
  simp [h0]

private theorem finite_leadingSubmodule [IsAlgClosed k] [Algebra.FiniteType k H] {n : ℕ}
    (hn : 0 < n) : Module.Finite k (leadingSubmodule l hn) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let r : leadingSubmodule l hn →ₗ[k] (S → k) :=
    LinearMap.pi fun s ↦ (LinearMap.applyₗ (s : H)).comp (leadingSubmodule l hn).subtype
  refine Module.Finite.of_injective r ?_
  rintro ⟨φ, u, hu, hφ⟩ ⟨ψ, v, hv, hψ⟩ hr
  refine Subtype.ext (LinearMap.ext fun h ↦ ?_)
  dsimp only
  induction (hS ▸ Algebra.mem_top : h ∈ Algebra.adjoin k (S : Set H)) using
    Algebra.adjoin_induction with
  | mem x hx => simpa [r] using congrFun hr ⟨x, Finset.mem_coe.mp hx⟩
  | algebraMap c =>
    rw [hφ, hψ, deviation_apply, deviation_apply, AlgHom.commutes, AlgHom.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [hφ, hψ, coeff_deviation_algebra_mul hn hu, coeff_deviation_algebra_mul hn hv,
      ← hφ, ← hφ, ← hψ, ← hψ, hx, hy]

/-- The filtration `Uₙ` ends at the trivial group. -/
private theorem exists_congruence_eq_bot [Algebra.FiniteType k H]
    (l : H →ₐc[k] LaurentPolynomial k) : ∃ N : ℕ, congruence l N = ⊥ := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := H)
  obtain ⟨b, hb⟩ := (S.biUnion fun h ↦ (conjugationAlgHom l h).coeff.support).exists_le
  refine ⟨b.toNat + 1, (Subgroup.eq_bot_iff_forall _).mpr fun u hu ↦ ?_⟩
  have hdev (h : H) (hh : h ∈ S) : (deviation l u).ofConv h = 0 := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun i ↦ ?_)
    obtain hi | hi := lt_or_ge i (b.toNat + 1 : ℕ)
    · exact mem_congruence_iff_coeff.mp hu h i hi
    · have h0 : (conjugationAlgHom l h).coeff i = 0 := by
        by_contra hne
        have := hb i (Finset.mem_biUnion.mpr ⟨h, hh, Finsupp.mem_support_iff.mpr hne⟩)
        omega
      rw [coeff_deviation l u h (by omega), conjugationCoeff_apply, h0, map_zero]
      simp
  have hconj : conjugate k l u = 1 := by
    refine WithConv.ext (AlgHom.ext_of_adjoin_eq_top hS fun h hh ↦ ?_)
    have h1 := hdev h hh
    rw [deviation_apply, sub_eq_zero] at h1
    refine h1.trans ?_
    simp [AlgHom.convOne_def, Algebra.ofId_apply]
  rw [← mapValue_laurentEval_one_conjugate (l := l) u, hconj, map_one]

section Mean

variable {M C : Type*} [CommRing C] [Algebra k C] (e : C →ₐ[k] (M → k))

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
  let r := Coalgebra.Repr.arbitrary k h
  have h1 := r.convMul_apply (toConv γ) (toConv δ)
  have h2 := r.convMul_apply (toConv (ρ m).ofConv.toLinearMap) (toConv (σ m).ofConv.toLinearMap)
  rw [← AlgHom.toLinearMap_convMul] at h2
  refine (congrFun (congrArg e h1) m).trans (Eq.trans ?_ h2.symm)
  simp [map_sum, Finset.sum_apply, hγ, hδ]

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
/-- The mean of the leading coefficients of a family in `Uₙ` is the leading coefficient of a point
of `Uₙ`. -/
private theorem mean_mem_leadingSubmodule [IsAlgClosed k] [Algebra.FiniteType k H] {n : ℕ}
    (hn : 0 < n) {σ : M → WithConv (H →ₐ[k] k)} (hσ : ∀ m, σ m ∈ congruence l n) {γ : H →ₗ[k] C}
    (hγ : ∀ m h, e (γ (conjugationCoeff l n h)) m = ((deviation l (σ m)).ofConv h).coeff n) :
    I ∘ₗ γ ∘ₗ conjugationCoeff l n ∈ leadingSubmodule l hn := by
  have := finite_leadingSubmodule (l := l) hn
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := leadingSubmodule l hn),
    Submodule.mem_dualAnnihilator]
  intro h hh
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 (s : M) : e (γ (conjugationCoeff l n h)) (1 * s) = 0 + e 0 s := by
    rw [hγ, map_zero, Pi.zero_apply, add_zero, coeff_deviation l _ h hn']
    exact (Submodule.mem_dualCoannihilator h).mp hh
      ((σ (1 * s)).ofConv.toLinearMap ∘ₗ conjugationCoeff l n)
      ⟨σ (1 * s), hσ _, fun x ↦ (coeff_deviation l _ x hn').symm⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hI _ _ _ _ h0, map_zero, add_zero]

include hI in
/-- If the deviation of `ρ` from its limit `μ` lies in `Uₙ`, then a conjugate of `ρ` by a point of
`Uₙ` has its deviation in `Uₙ₊₁`. -/
private theorem exists_conj_mem_congruence_succ [IsAlgClosed k] [Algebra.FiniteType k H] {n : ℕ}
    (hn : 0 < n) {ρ μ : M →* WithConv (H →ₐ[k] k)} (hμ : ∀ m, μ m ∈ levi k l)
    (hreg : HasCoordinatesIn e fun m ↦ ρ m * (μ m)⁻¹) (hρ : ∀ m, ρ m * (μ m)⁻¹ ∈ congruence l n) :
    ∃ u ∈ congruence l n, ∀ m, u⁻¹ * ρ m * u * (μ m)⁻¹ ∈ congruence l (n + 1) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨γ, hγ⟩ := hreg
  have hγn (m : M) (h : H) : e (γ (conjugationCoeff l n h)) m =
      ((deviation l (ρ m * (μ m)⁻¹)).ofConv h).coeff n := by
    rw [hγ, coeff_deviation l _ h hn']
  let φ : Module.Dual k H := I ∘ₗ γ ∘ₗ conjugationCoeff l n
  obtain ⟨u, hu, hφu⟩ : φ ∈ leadingSubmodule l hn := mean_mem_leadingSubmodule hI hn hρ hγn
  refine ⟨u, hu, fun m ↦ ?_⟩
  have hfac : u⁻¹ * ρ m * u * (μ m)⁻¹ = u⁻¹ * (ρ m * (μ m)⁻¹) * (μ m * u * (μ m)⁻¹) := by group
  have hconj := conj_mem_congruence (hμ m) hu
  rw [hfac]
  refine mem_congruence_succ (mul_mem (mul_mem (inv_mem hu) (hρ m)) hconj) fun h ↦ ?_
  rw [coeff_deviation_mul hn (mul_mem (inv_mem hu) (hρ m)) hconj,
    coeff_deviation_mul hn (inv_mem hu) (hρ m), coeff_deviation_inv hn hu, deviation_conj (hμ m),
    ← hφu, ← hφu]
  -- The cocycle relation, averaged over the second variable.
  have hcoc : φ h = ((deviation l (ρ m * (μ m)⁻¹)).ofConv h).coeff n +
      φ (HopfAlgebra.pointConjugationAlgHom (μ m) h) := by
    refine hI (γ (conjugationCoeff l n h))
      (γ (conjugationCoeff l n (HopfAlgebra.pointConjugationAlgHom (μ m) h))) m _ fun s ↦ ?_
    have hms : ρ (m * s) * (μ (m * s))⁻¹ =
        ρ m * (μ m)⁻¹ * (μ m * (ρ s * (μ s)⁻¹) * (μ m)⁻¹) := by
      rw [map_mul, map_mul]
      group
    rw [hγn, hγn, hms, coeff_deviation_mul hn (hρ m) (conj_mem_congruence (hμ m) (hρ s)),
      deviation_conj (hμ m)]
  rw [hcoc]
  ring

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
  have step (n : ℕ) : ∃ q ∈ congruence l 1, ∀ m,
      q⁻¹ * ρ m * q * (μ m)⁻¹ ∈ congruence l (n + 1) := by
    induction n with
    | zero =>
      refine ⟨1, one_mem _, fun m ↦ mem_congruence_one_iff.mpr ?_⟩
      rw [inv_one, one_mul, mul_one, hμ_apply]
      exact mul_limit_inv_mem_unipotent (hP m)
    | succ n ih =>
      obtain ⟨q, hq, hqn⟩ := ih
      let σ : M →* WithConv (H →ₐ[k] k) := (MulAut.conj q⁻¹).toMonoidHom.comp ρ
      have hσ (m : M) : σ m = q⁻¹ * ρ m * q := by simp [σ]
      have hregσ : HasCoordinatesIn e fun m ↦ σ m * (μ m)⁻¹ := by
        simp only [hσ]
        exact (((HasCoordinatesIn.const q⁻¹).mul hreg).mul (HasCoordinatesIn.const q)).mul hregμ.inv
      obtain ⟨u, hu, hun⟩ := exists_conj_mem_congruence_succ hI (ρ := σ) n.succ_pos hμ hregσ
        fun m ↦ by rw [hσ]; exact hqn m
      refine ⟨q * u, mul_mem hq (congruence_antitone (Nat.le_add_left 1 n) hu), fun m ↦ ?_⟩
      have := hun m
      rw [hσ] at this
      simpa only [mul_inv_rev, mul_assoc] using this
  obtain ⟨N, hN⟩ := exists_congruence_eq_bot l
  obtain ⟨q, hq, hqN⟩ := step N
  refine ⟨q⁻¹, inv_mem (unipotent_le_parabolic (mem_congruence_one_iff.mp hq)), ?_⟩
  rintro _ ⟨m, rfl⟩
  have h1 : q⁻¹ * ρ m * q * (μ m)⁻¹ ∈ congruence l N :=
    congruence_antitone N.le_succ (hqN m)
  rw [hN, Subgroup.mem_bot, mul_inv_eq_one] at h1
  rw [inv_inv]
  exact h1.symm

/-- The image in `G(k)` of a finite group whose order is invertible in `k` is `G`-completely
reducible. -/
theorem isGCompletelyReducible_range_of_finite {M : Type*} [Group M] [Finite M]
    (hM : (Nat.card M : k) ≠ 0) (ρ : M →* WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible ρ.range := by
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

omit [IsAlgClosed k] [Algebra.FiniteType k C] [IsReduced C] in
/-- A left invariant integral is invariant under left translation by a point. -/
private theorem apply_leftTranslationAlgEquiv {I : C →ₗ[k] k} (hI : I.IsLeftInvariantIntegral)
    (r : WithConv (C →ₐ[k] k)) (a : C) : I (HopfAlgebra.leftTranslationAlgEquiv r a) = I a := by
  have hinv := congrArg r.ofConv (LinearMap.isLeftInvariantIntegral_iff.mp hI a)
  rw [map_smul, map_one, smul_eq_mul, mul_one] at hinv
  rw [← hinv, HopfAlgebra.leftTranslationAlgEquiv_apply]
  induction Coalgebra.comul (R := k) a using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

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
  rw [← apply_leftTranslationAlgEquiv hI r a, hab, map_add, Algebra.algebraMap_eq_smul_one,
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

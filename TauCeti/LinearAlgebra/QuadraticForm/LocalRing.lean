/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.LocalRing
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Quadratic forms over local rings

Over a local ring `A`, a nondegenerate quadratic form `q` on a free module of rank `2 * n` is an
orthogonal sum of `n` binary forms `[a, c] = a x² + x y + c y²` whose discriminants `1 - 4 a c` are
units. Nothing is assumed about `2`.

Nondegeneracy (`QuadraticForm.IsDiscrNondegenerate`) makes the polar form a perfect pairing, so it
splits off a plane on which it is perfect
(`LinearMap.BilinForm.IsSymm.exists_binary_isPerfPair_isCompl_orthogonal`). Let `e₀, e₁` be a basis
of that plane and `β = polar q e₀ e₁`. If `β` is not a unit then `2 q(e₀)` is one, because
`(2 q(e₀)) (2 q(e₁)) = (4 q(e₀) q(e₁) - β²) + β²` and the discriminant `4 q(e₀) q(e₁) - β²` of the
plane is a unit; so `u = β + 2 t q(e₀)` is a unit for `t = 0` or `t = 1`. The vectors `e = e₀` and
`f = u⁻¹ (e₁ + t e₀)` have `polar q e f = 1`, and `1 - 4 q(e) q(f) = -u⁻² (4 q(e₀) q(e₁) - β²)` is a
unit. The span of `e, f` is complementary to its orthogonal, on which `q` is again nondegenerate
(`LinearMap.BilinForm.IsSymm.exists_basis_orthogonal`), and `q` restricted to it is `[q e, q f]`
(`QuadraticForm.basisRepr_eq_binaryQuadraticForm`). Induction on `n` concludes.

This is the local step of the étale-local normal form of a nondegenerate quadratic form of even
rank (TauCetiRoadmap, LefschetzPencilsAndVanishingCycles, Section 2.1, Theorem (normal form)).

## Main results

* `QuadraticForm.exists_equivalent_pi_binaryQuadraticForm_of_isLocalRing`: over a local ring, a
  nondegenerate quadratic form of rank `2 * n` is isometric to an orthogonal sum of `n` binary
  forms `[a i, c i]` with every `1 - 4 a i c i` a unit.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Lemma C.2.1 (p. 309): a quadratic space of even
  rank is étale-locally isomorphic to the split form; the statement here is its local step.
-/

public section

open Module QuadraticMap TauCeti

namespace QuadraticForm

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- In a plane with unit discriminant over a local ring there are vectors `e, f` with
`polar q e f = 1` and `1 - 4 q(e) q(f)` a unit. -/
private theorem exists_polar_eq_one_of_basis {W : Type*} [AddCommGroup W] [Module A W]
    (q : QuadraticForm A W) (c : Basis (Fin 2) A W) (hq : IsUnit (polarDiscr q c)) :
    ∃ e f : W, polar q e f = 1 ∧ IsUnit (1 - 4 * q e * q f) := by
  set β := polar q (c 0) (c 1)
  have hD : polarDiscr q c = 4 * q (c 0) * q (c 1) - β ^ 2 := by
    rw [polarDiscr_def, Matrix.det_fin_two]
    simp only [LinearMap.BilinForm.toMatrix_apply, polarBilin_apply_apply, polar_self, β,
      polar_comm q (c 1) (c 0)]
    ring
  -- In a local ring, a unit plus a nonunit is a unit.
  have hadd {x y : A} (hx : IsUnit x) (hy : ¬IsUnit y) : IsUnit (x + y) :=
    (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := x + y) (b := -y)
      (by simpa using hx)).resolve_right (by simpa using hy)
  -- Choose `t ∈ {0, 1}` with `β + 2 t q(c 0)` a unit.
  obtain ⟨t, U, htU⟩ : ∃ (t : A) (U : Aˣ), (U : A) = β + 2 * t * q (c 0) := by
    by_cases hβ : IsUnit β
    · exact ⟨0, hβ.unit, by simp⟩
    · have h4 : IsUnit (2 * q (c 0) * (2 * q (c 1))) := by
        rw [show 2 * q (c 0) * (2 * q (c 1)) = polarDiscr q c + β * β by rw [hD]; ring]
        exact hadd hq fun h ↦ hβ (isUnit_of_mul_isUnit_left h)
      have hu : IsUnit (β + 2 * 1 * q (c 0)) := by
        rw [add_comm, mul_one]
        exact hadd (isUnit_of_mul_isUnit_left h4) hβ
      exact ⟨1, hu.unit, rfl⟩
  refine ⟨c 0, ((U⁻¹ : Aˣ) : A) • (c 1 + t • c 0), ?_, ?_⟩
  · simp only [polar_smul_right, polar_add_right, polar_self, smul_eq_mul]
    rw [show polar q (c 0) (c 1) = β from rfl, ← Units.inv_mul U, htU]
    ring
  · have hU : ((U⁻¹ : Aˣ) : A) * (β + 2 * t * q (c 0)) = 1 := by rw [← htU, Units.inv_mul]
    have h : 1 - 4 * q (c 0) * q (((U⁻¹ : Aˣ) : A) • (c 1 + t • c 0)) =
        -(((U⁻¹ : Aˣ) : A) ^ 2 * polarDiscr q c) := by
      rw [hD, QuadraticMap.map_smul, QuadraticMap.map_add q, QuadraticMap.map_smul,
        polar_smul_right, polar_comm q (c 1) (c 0)]
      simp only [smul_eq_mul]
      linear_combination (-(1 + ((U⁻¹ : Aˣ) : A) * (β + 2 * t * q (c 0)))) * hU
    rw [h, IsUnit.neg_iff]
    exact ((U⁻¹).isUnit.pow 2).mul hq

/-- Over a local ring, a quadratic form whose polar form is a perfect pairing on a finite free
module of rank at least two has vectors `e, f` with `polar q e f = 1` and `1 - 4 q(e) q(f)` a
unit. -/
private theorem exists_polar_eq_one_of_isPerfPair {W : Type*} [AddCommGroup W] [Module A W]
    [Module.Free A W] [Module.Finite A W] (q : QuadraticForm A W) [q.polarBilin.IsPerfPair]
    (hrank : 2 ≤ finrank A W) :
    ∃ e f : W, polar q e f = 1 ∧ IsUnit (1 - 4 * q e * q f) := by
  obtain ⟨S, hS2, hSperf, hSc⟩ :=
    (isSymm_polarBilin q).exists_binary_isPerfPair_isCompl_orthogonal _ hrank
  obtain ⟨_, _⟩ := S.finite_free_of_isCompl hSc
  let c : Basis (Fin 2) A S := Module.finBasisOfFinrankEq A S hS2
  have hc : IsUnit (polarDiscr (q.restrict S) c) := by
    rw [polarDiscr_def, polarBilin_restrict]
    exact c.isUnit_det_of_isPerfPair c _ hSperf
  obtain ⟨e, f, hef, hu⟩ := exists_polar_eq_one_of_basis (q.restrict S) c hc
  exact ⟨e, f, hef, hu⟩

section Plane

variable {W : Type*} [AddCommGroup W] [Module A W] (q : QuadraticForm A W) {e f : W}

omit [IsLocalRing A] in
/-- If `polar q e f = 1` and `1 - 4 q(e) q(f)` is a unit, the Gram matrix of the polar form on
`e, f` has unit determinant. -/
private theorem isUnit_det_polarBilin_pair (hef : polar q e f = 1)
    (hu : IsUnit (1 - 4 * q e * q f)) :
    IsUnit (Matrix.of fun i j : Fin 2 ↦ q.polarBilin (![e, f] i) (![e, f] j)).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, polarBilin_apply_apply,
    polar_self, hef, polar_comm q f e]
  convert hu.neg using 1
  ring

omit [IsLocalRing A] in
/-- If `polar q e f = 1` and `1 - 4 q(e) q(f)` is a unit, then on the span of `e, f` the form `q`
is the binary form `[q e, q f]`. -/
private theorem restrict_span_pair_equivalent (hef : polar q e f = 1)
    (hu : IsUnit (1 - 4 * q e * q f)) :
    (q.restrict (Submodule.span A (Set.range ![e, f]))).Equivalent
      (binaryQuadraticForm A (q e) (q f)) := by
  have hli : LinearIndependent A ![e, f] :=
    LinearMap.BilinForm.linearIndependent_of_isUnit_det (B := q.polarBilin)
      (nonZeroDivisors A).one_mem (fun i j ↦ (one_mul _).symm) (isUnit_det_polarBilin_pair q hef hu)
  let s : Basis (Fin 2) A (Submodule.span A (Set.range ![e, f])) := Basis.span hli
  have hs (i : Fin 2) : (s i : W) = ![e, f] i := congrArg Subtype.val (Basis.span_apply hli i)
  have h01 : polar (q.restrict _) (s 0) (s 1) = 1 := by
    change polar q (s 0 : W) (s 1) = 1
    rw [hs, hs]
    exact hef
  have hsq : (q.restrict _).basisRepr s = binaryQuadraticForm A (q e) (q f) := by
    rw [basisRepr_eq_binaryQuadraticForm _ s h01]
    change binaryQuadraticForm A (q (s 0 : W)) (q (s 1 : W)) = _
    rw [hs, hs]
    rfl
  exact hsq ▸ ⟨(q.restrict _).isometryEquivBasisRepr s⟩

/-- If `q` has unit discriminant in a basis of size `2 n + 2`, and `polar q e f = 1` with
`1 - 4 q(e) q(f)` a unit, then the span of `e, f` is complementary to its orthogonal, and the
orthogonal has a basis of size `2 n` in which `q` has unit discriminant. -/
private theorem exists_basis_orthogonal_span_pair {n : ℕ} (b : Basis (Fin (2 * (n + 1))) A W)
    (hq : IsUnit (polarDiscr q b)) (hef : polar q e f = 1) (hu : IsUnit (1 - 4 * q e * q f)) :
    IsCompl (Submodule.span A (Set.range ![e, f]))
        (LinearMap.BilinForm.orthogonal q.polarBilin (Submodule.span A (Set.range ![e, f]))) ∧
      ∃ t : Basis (Fin (2 * n)) A
          (LinearMap.BilinForm.orthogonal q.polarBilin (Submodule.span A (Set.range ![e, f]))),
        IsUnit (polarDiscr (q.restrict _) t) := by
  let b' : Basis (Fin (2 * n + 2)) A W := b.reindex (finCongr (by ring))
  obtain ⟨hc, t, w, -, hdet⟩ := (isSymm_polarBilin q).exists_basis_orthogonal b'
    (fun i j ↦ rfl) (isUnit_det_polarBilin_pair q hef hu)
  refine ⟨hc, t, ?_⟩
  have hb' : IsUnit (LinearMap.BilinForm.toMatrix b' q.polarBilin).det := by
    rw [← polarDiscr_def, polarDiscr_reindex]
    exact hq
  rw [hdet] at hb'
  rw [polarDiscr_def, polarBilin_restrict]
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hb')

end Plane

/-- The binary decomposition of a quadratic form over a local ring with a basis of size `2 * n` in
which the discriminant is a unit, by induction on `n`. -/
private theorem exists_equivalent_pi_binaryQuadraticForm_of_basis {W : Type*} [AddCommGroup W]
    [Module A W] (n : ℕ) (q : QuadraticForm A W) (b : Basis (Fin (2 * n)) A W)
    (hq : IsUnit (polarDiscr q b)) :
    ∃ a c : Fin n → A, (∀ i, IsUnit (1 - 4 * a i * c i)) ∧
      q.Equivalent (QuadraticMap.pi fun i ↦ binaryQuadraticForm A (a i) (c i)) := by
  induction n generalizing W with
  | zero =>
    have : IsEmpty (Fin (2 * 0)) := by simp
    have : Subsingleton W := b.repr.toEquiv.subsingleton
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ⟨?_⟩⟩
    exact
      { toLinearEquiv := LinearEquiv.ofSubsingleton _ _
        map_app' := fun x ↦ by simp [Subsingleton.elim x 0] }
  | succ n ih =>
    have : Module.Free A W := .of_basis b
    have : Module.Finite A W := .of_basis b
    have : q.polarBilin.IsPerfPair := b.isPerfPair_of_isUnit_det b _ (polarDiscr_def q b ▸ hq)
    have hrank : 2 ≤ finrank A W := by
      rw [finrank_eq_card_basis b, Fintype.card_fin]
      omega
    obtain ⟨e, f, hef, hu⟩ := exists_polar_eq_one_of_isPerfPair q hrank
    -- Split off the plane spanned by `e` and `f`; the induction hypothesis applies to its
    -- orthogonal, and on the plane `q` is `[q e, q f]`.
    obtain ⟨hc, t, hT⟩ := exists_basis_orthogonal_span_pair q b hq hef hu
    obtain ⟨a', c', hu', ⟨φ⟩⟩ := ih (q.restrict _) t hT
    obtain ⟨ψ⟩ := restrict_span_pair_equivalent q hef hu
    -- Reassemble the plane and the complement.
    let a : Fin (n + 1) → A := Fin.cons (q e) a'
    let c : Fin (n + 1) → A := Fin.cons (q f) c'
    let Q (i : Fin (n + 1)) := binaryQuadraticForm A (a i) (c i)
    have hcons : ((Q 0).prod (QuadraticMap.pi fun i : Fin n ↦ Q i.succ)).Equivalent
        (QuadraticMap.pi Q) := ⟨IsometryEquiv.consPi Q⟩
    simp only [Q, a, c, Fin.cons_zero, Fin.cons_succ] at hcons
    refine ⟨a, c, fun i ↦ ?_,
      .trans ⟨(IsometryEquiv.prodRestrictOrthogonal q _ hc).symm⟩ (.trans ⟨ψ.prod φ⟩ hcons)⟩
    cases i using Fin.cases with
    | zero => simpa [a, c] using hu
    | succ i => simpa [a, c] using hu' i

/-- **Quadratic forms over a local ring are orthogonal sums of binary forms.** Over a local ring
`A`, a nondegenerate quadratic form on a finite free module of rank `2 * n` is isometric to an
orthogonal sum of `n` binary forms `[a i, c i] = a i x² + x y + c i y²`, each with unit
discriminant `1 - 4 a i c i`. No condition on `2` is needed. -/
theorem exists_equivalent_pi_binaryQuadraticForm_of_isLocalRing {W : Type*} [AddCommGroup W]
    [Module A W] [Module.Free A W] [Module.Finite A W] {q : QuadraticForm A W}
    (hq : q.IsDiscrNondegenerate) {n : ℕ} (hn : finrank A W = 2 * n) :
    ∃ a c : Fin n → A, (∀ i, IsUnit (1 - 4 * a i * c i)) ∧
      q.Equivalent (QuadraticMap.pi fun i ↦ binaryQuadraticForm A (a i) (c i)) := by
  let b := Module.finBasisOfFinrankEq A W hn
  exact exists_equivalent_pi_binaryQuadraticForm_of_basis n q b
    ((isDiscrNondegenerate_iff_of_even b (by simp)).mp hq)

end QuadraticForm

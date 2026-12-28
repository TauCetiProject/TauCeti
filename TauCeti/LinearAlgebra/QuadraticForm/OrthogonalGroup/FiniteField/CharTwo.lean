/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Trace
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.Arf.ZeroCount
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.FiniteField.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.LowRank
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Orders of finite orthogonal groups in characteristic two

Over a finite field `K` with `q` elements and characteristic two, let `Q` be a quadratic form on a
space `V` of even dimension `2m + 2` whose polar form is nondegenerate. We prove the classical
order formula
$$\#O(Q) = 2 q^{m(m+1)} (q^{m+1} - ε) \prod_{i=1}^{m} (q^{2i} - 1),$$
where `ε = (-1) ^ Arf(Q)` is `1` for the split form (maximal Witt index) and `-1` otherwise.

The proof is the usual induction on `m` through orbit–stabilizer, removing one hyperbolic plane at
a time. A hyperbolic pair
`e, f` (isotropic vectors with `polar Q e f = 1`) splits `V` as the hyperbolic plane on `e, f`
plus its polar orthogonal complement `W`, which has the same Arf invariant as `V`, and
`#O(Q) = (Z - 1) q ^ (dim V - 2) #O(Q|W)`, where `Z` counts the zeros of `Q`
(`TauCeti.QuadraticMap.natCard_orthogonalGroup_eq_mul`, in
`TauCeti/LinearAlgebra/QuadraticForm/OrthogonalGroup/FiniteField/Basic.lean`).

The induction ends at a plane, whose orthogonal group has order `2 (q - ε)`. If the plane is
hyperbolic (`ε = 1`), the hyperbolic-pair count with zero complement gives `2 (q - 1)`. If it is
anisotropic (`ε = -1`), the orthogonal group acts transitively on the `q + 1` vectors of each
nonzero norm (by reflections), and the stabilizer of such a vector is the identity and the
reflection in it, which gives `2 (q + 1)`.

In odd dimension `2m + 1`, a form with trivial quadratic radical has a polar kernel
of dimension one. Every scalar occurs equally often, so the same recurrence starts
with the trivial orthogonal group of a line and has no Arf invariant.

## Main results

* `TauCeti.QuadraticMap.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_two`: the order of
  `O(Q)` in even dimension and characteristic two.
* `TauCeti.QuadraticMap.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_one`: the order
  in odd dimension for forms with trivial radical.

## References

* L. C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society, 2002.
* D. E. Taylor, *The Geometry of the Classical Groups*, Sigma Series in Pure Mathematics 9,
  Heldermann, 1992.
-/

public section

open Module QuadraticMap Submodule

namespace TauCeti.QuadraticMap

section AnisotropicPlane

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

variable [CharP K 2]

/-- On a plane with nondegenerate polar form in characteristic two, a vector `v` with
`Q v ≠ 0` completes to a basis `v, w` with `polar Q v w = 1`. -/
private theorem exists_polar_eq_one_and_span_eq_top (hQ : Q.polarBilin.Nondegenerate)
    (hdim : finrank K V = 2) {v : V} (hv : Q v ≠ 0) :
    ∃ w, polar Q v w = 1 ∧ span K {v, w} = ⊤ := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨y, hy⟩ : ∃ y, polar Q v y ≠ 0 := by
    by_contra! h
    exact hv0 (hQ.1 v fun y ↦ h y)
  have hvw : polar Q v ((polar Q v y)⁻¹ • y) = 1 := by simp [polar_smul_right, hy]
  refine ⟨_, hvw, ?_⟩
  have hli : LinearIndependent K ![v, (polar Q v y)⁻¹ • y] :=
    LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_mem_nonZeroDivisors Q.isAlt_polarBilin
      (by rw [polarBilin_apply_apply, hvw]; exact one_mem _)
  rw [← Matrix.range_cons_cons_empty v _ ![]]
  exact hli.span_eq_top_of_card_eq_finrank (by simp [hdim])

/-- On a plane with nondegenerate polar form in characteristic two, the stabilizer of a vector
`v` with `Q v ≠ 0` has two elements: the identity and the reflection in `v`, which is the
transvection `x ↦ x + (polar Q v x / Q v) • v`. -/
private theorem natCard_stabilizer_of_finrank_eq_two (hQ : Q.polarBilin.Nondegenerate)
    (hdim : finrank K V = 2) {v : V} (hv : Q v ≠ 0) :
    Nat.card (MulAction.stabilizer (orthogonalGroup Q) v) = 2 := by
  have hvv : polar Q v v = 0 := polar_self_eq_zero_of_charTwo Q v
  obtain ⟨w, hvw, hspan⟩ := exists_polar_eq_one_and_span_eq_top hQ hdim hv
  have hext {g h : orthogonalGroup Q} (hv' : (g : V ≃ₗ[K] V) v = (h : V ≃ₗ[K] V) v)
      (hw' : (g : V ≃ₗ[K] V) w = (h : V ≃ₗ[K] V) w) : g = h :=
    Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.ext_on hspan (by
      rintro x (rfl | rfl)
      · exact hv'
      · exact hw')))
  set τ := reflectionOrthogonalOfNeZero Q v hv
  have hτv : (τ : V ≃ₗ[K] V) v = v :=
    reflectionOrthogonalOfNeZero_apply_of_polar_eq_zero Q v hv hvv
  have hτw : (τ : V ≃ₗ[K] V) w = w + (Q v)⁻¹ • v := by
    rw [reflectionOrthogonalOfNeZero_apply, hvw, mul_one, sub_eq_add_neg, ← neg_smul,
      CharTwo.neg_eq]
  have hτ : τ ≠ 1 := fun h ↦ by
    have h' : (τ : V ≃ₗ[K] V) w = w := by simp [h]
    rw [hτw, add_eq_left, smul_eq_zero] at h'
    rcases h' with h' | h'
    · exact inv_ne_zero hv h'
    · exact hv (by rw [h', map_zero])
  -- An element of the stabilizer sends `w` to `w + c • v` with `c * (c * Q v + 1) = 0`.
  have hstab : (MulAction.stabilizer (orthogonalGroup Q) v : Set (orthogonalGroup Q)) = {1, τ} := by
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
      LinearEquiv.smul_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hg ↦ ?_, ?_⟩
    · obtain ⟨a, b, hab⟩ := mem_span_pair.mp (hspan ▸ mem_top (x := (g : V ≃ₗ[K] V) w))
      have hb : b = 1 := by
        have h := polar_apply_of_mem_orthogonalGroup g.property v w
        rw [hg, ← hab] at h
        simpa [polar_add_right, polar_smul_right, hvv, hvw] using h
      subst hb
      have ha : a * (a * Q v + 1) = 0 := by
        have h := map_app_of_mem_orthogonalGroup g.property w
        rw [← hab, one_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_left,
          hvw, smul_eq_mul, smul_eq_mul] at h
        linear_combination h
      rcases mul_eq_zero.mp ha with rfl | ha
      · exact .inl (hext (by simp [hg]) (by simp [← hab]))
      · have ha' : a = (Q v)⁻¹ := eq_inv_of_mul_eq_one_left (CharTwo.add_eq_zero.mp ha)
        refine .inr (hext (by rw [hg, hτv]) ?_)
        rw [← hab, hτw, ha', one_smul, add_comm]
    · rintro (rfl | rfl)
      · simp
      · exact hτv
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hstab, Set.ncard_pair hτ.symm]

variable [Finite K]

/-- In characteristic two, an anisotropic plane has `q + 1` vectors of each nonzero norm. -/
private theorem natCard_apply_eq_of_anisotropic (hQ : Q.Anisotropic) (hdim : finrank K V = 2)
    {c : K} (hc : c ≠ 0) : Nat.card {v : V // Q v = c} = Nat.card K + 1 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hdim
  have : Finite V := Module.finite_of_finite K
  have hq : 1 < Nat.card K := Finite.one_lt_card
  -- Scaling gives a bijection `Kˣ × {Q = c} ≃ V \ {0}`.
  have hbij : Function.Bijective fun p : Kˣ × {v : V // Q v = c} ↦
      (⟨(p.1 : K) • (p.2 : V), smul_ne_zero p.1.ne_zero
        (fun h ↦ hc (by rw [← p.2.property, h, map_zero]))⟩ : {u : V // u ≠ 0}) := by
    refine ⟨fun ⟨d, v, hv⟩ ⟨d', v', hv'⟩ h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · simp only [Subtype.mk.injEq] at h
      have hdd : (d : K) = d' := by
        have h' := congrArg Q h
        rw [QuadraticMap.map_smul, QuadraticMap.map_smul, hv, hv', smul_eq_mul, smul_eq_mul]
          at h'
        exact CharTwo.mul_self_inj.mp (mul_right_cancel₀ hc h')
      obtain rfl : d = d' := Units.ext hdd
      simp only [Prod.mk.injEq, true_and]
      exact Subtype.ext (smul_right_injective V d.ne_zero h)
    · obtain ⟨r, hr⟩ := isSquare_of_charTwo' (Q u / c)
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hu (hQ u (by simpa [div_eq_zero_iff, hc] using hr))
      refine ⟨(Units.mk0 r hr0, ⟨r⁻¹ • u, ?_⟩), ?_⟩
      · have hQu : Q u = r * r * c := by rw [← hr, div_mul_cancel₀ _ hc]
        rw [QuadraticMap.map_smul, smul_eq_mul, hQu]
        field_simp
      · simp [smul_smul, hr0]
  classical
  have := Fintype.ofFinite V
  have h := Nat.card_eq_of_bijective _ hbij
  have h0 : Nat.card {u : V // u ≠ 0} = (Nat.card K - 1) * (Nat.card K + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K), hdim, mul_comm,
      ← Nat.sq_sub_sq, one_pow]
  rw [Nat.card_prod, Nat.card_units, h0] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

/-- **The orthogonal group of an anisotropic plane** in characteristic two has `2 (q + 1)`
elements: it permutes the `q + 1` vectors of each nonzero norm transitively, with stabilizers of
order two. -/
private theorem natCard_orthogonalGroup_of_anisotropic (hQ : Q.polarBilin.Nondegenerate)
    (hQa : Q.Anisotropic) (hdim : finrank K V = 2) :
    Nat.card (orthogonalGroup Q) = 2 * (Nat.card K + 1) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hQv : Q v ≠ 0 := fun h ↦ hv (hQa v h)
  have horbit : MulAction.orbit (orthogonalGroup Q) v = {u | Q u = Q v} := by
    ext u
    refine ⟨?_, fun h ↦ exists_orthogonalGroup_smul_eq_of_anisotropic hQa (Eq.symm h)⟩
    rintro ⟨g, rfl⟩
    simp only [Set.mem_ofPred_eq, Subgroup.smul_def, LinearEquiv.smul_def]
    exact map_app_of_mem_orthogonalGroup g.property v
  rw [← Subgroup.card_mul_index (MulAction.stabilizer (orthogonalGroup Q) v),
    MulAction.index_stabilizer, natCard_stabilizer_of_finrank_eq_two hQ hdim hQv, horbit,
    ← Nat.card_coe_set_eq, Set.coe_ofPred, natCard_apply_eq_of_anisotropic hQa hdim hQv]

end AnisotropicPlane

section Order

variable {K V : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- The number `Z` of zeros of `Q` in dimension `2m + 2`, with `ε = (-1)^{Arf(Q)}`:
`Z = q^{2m+1} + ε (q - 1) q^m`. -/
private theorem natCard_zero_of_finrank_eq_two_mul_add_two (hQ : Q.polarBilin.Nondegenerate)
    {m : ℕ} (hdim : finrank K V = 2 * m + 2) :
    (Nat.card {v : V // Q v = 0} : ℤ) = (Nat.card K : ℤ) ^ (2 * m + 1) +
      (-1) ^ Q.traceArf.val * (Nat.card K - 1) * (Nat.card K : ℤ) ^ m := by
  have hZ := natCast_natCard_subtype_apply_eq_zero_of_pos_of_finrank_eq hQ (m := m + 1) (by omega)
    (by omega)
  rwa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega] at hZ

/-- The orthogonal group of a plane with nondegenerate polar form: `2 (q - ε)` elements. -/
private theorem natCard_orthogonalGroup_of_finrank_eq_two (hQ : Q.polarBilin.Nondegenerate)
    (hdim : finrank K V = 2) :
    (Nat.card (orthogonalGroup Q) : ℤ) = 2 * ((Nat.card K : ℤ) - (-1) ^ Q.traceArf.val) := by
  have := TauCeti.charP_two_of_algebra_zmod_two K
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hZ := natCard_zero_of_finrank_eq_two_mul_add_two hQ (m := 0) hdim
  simp only [mul_zero, zero_add, pow_one, pow_zero, mul_one] at hZ
  by_cases hQa : Q.Anisotropic
  swap
  · -- A hyperbolic pair: the complement is zero, and the second zero forces `ε = 1`.
    have hrad := (nondegenerate_of_nondegenerate_polarBilin hQ).radical_eq_bot
    obtain ⟨e, f, he0, he, hf, hef⟩ := exists_isotropic_pair_of_radical_eq_bot hrad hQa
    have hW := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he hf hef
    have : Subsingleton (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :=
      Module.finrank_zero_iff (R := K).mp (by omega)
    have hO : Nat.card (orthogonalGroup (Q.restrict
        (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext (LinearEquiv.ext fun _ ↦
        Subsingleton.elim _ _)⟩, ⟨1⟩⟩
    have hZ2 : 1 < Nat.card {v : V // Q v = 0} :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨0, map_zero Q⟩, ⟨e, he⟩, by simp [he0.symm]⟩
    have h := natCard_orthogonalGroup_eq_mul hrad he hf hef
    rw [hdim, hO] at h
    zify [hZ2.le] at h hZ2
    rw [h, hZ]
    rcases neg_one_pow_eq_or ℤ Q.traceArf.val with hε | hε <;> rw [hε] at hZ ⊢
    · ring
    · linarith
  · -- An anisotropic plane: `Z = 1` forces `ε = -1`.
    have hZ1 : Nat.card {v : V // Q v = 0} = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext ((hQa _ a.property).trans
        (hQa _ b.property).symm)⟩, ⟨⟨0, map_zero Q⟩⟩⟩
    rw [natCard_orthogonalGroup_of_anisotropic hQ hQa hdim]
    rw [hZ1] at hZ
    rcases neg_one_pow_eq_or ℤ Q.traceArf.val with hε | hε <;> rw [hε] at hZ ⊢
    · push_cast at hZ
      linarith
    · push_cast
      ring

/-- **The order of an orthogonal group over a finite field of characteristic two.** Over a finite
field of characteristic two with `q` elements, a quadratic form `Q` with nondegenerate polar form
on a space of dimension `2m + 2` has
`#O(Q) = 2 q^{m(m+1)} (q^{m+1} - ε) ∏_{i=1}^{m} (q^{2i} - 1)`, where `ε = (-1)^{Arf(Q)}` is `1`
for an orthogonal sum of hyperbolic planes and `-1` otherwise. -/
theorem natCard_orthogonalGroup_of_finrank_eq_two_mul_add_two (hQ : Q.polarBilin.Nondegenerate)
    {m : ℕ} (hdim : finrank K V = 2 * m + 2) :
    (Nat.card (orthogonalGroup Q) : ℤ) =
      2 * (Nat.card K : ℤ) ^ (m * (m + 1)) *
        ((Nat.card K : ℤ) ^ (m + 1) - (-1) ^ Q.traceArf.val) *
        ∏ i ∈ Finset.range m, ((Nat.card K : ℤ) ^ (2 * (i + 1)) - 1) := by
  induction m generalizing V with
  | zero =>
    rw [natCard_orthogonalGroup_of_finrank_eq_two hQ hdim]
    simp
  | succ m ih =>
    have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
    have : Finite V := Module.finite_of_finite K
    have hZ := natCard_zero_of_finrank_eq_two_mul_add_two hQ hdim
    -- In dimension at least three, `Q` is isotropic, so it has a hyperbolic pair.
    have hrad := (nondegenerate_of_nondegenerate_polarBilin hQ).radical_eq_bot
    obtain ⟨e, f, -, he, hf, hef⟩ :=
      exists_isotropic_pair_of_radical_eq_bot hrad (QuadraticForm.not_anisotropic_of_finite Q
        (by omega))
    have : Nonempty {v : V // Q v = 0} := ⟨⟨0, map_zero Q⟩⟩
    have hZ1 : 1 ≤ Nat.card {v : V // Q v = 0} := Nat.card_pos
    have hW := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he hf hef
    have h := natCard_orthogonalGroup_eq_mul hrad he hf hef
    rw [hdim, show 2 * (m + 1) + 2 - 2 = 2 * m + 2 by omega] at h
    zify [hZ1] at h
    rw [h, hZ,
      ih (QuadraticForm.nondegenerate_polarBilin_restrict_orthogonal_span_pair he hf hef hQ)
        (by omega),
      QuadraticForm.traceArf_restrict_orthogonal_span_pair he hf hef, Finset.prod_range_succ]
    rcases neg_one_pow_eq_or ℤ Q.traceArf.val with hε | hε <;> rw [hε] <;> ring

end Order

/-- Over a finite field of characteristic two, the orthogonal group of a quadratic form
with trivial radical in dimension `2m + 1` has order `q^(m²) ∏_{i=1}^m (q^(2i) - 1)`. -/
theorem natCard_orthogonalGroup_of_finrank_eq_two_mul_add_one
    {K V : Type*} [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.radical = ⊥)
    {m : ℕ} (hdim : finrank K V = 2 * m + 1) :
    Nat.card (orthogonalGroup Q) =
      Nat.card K ^ (m ^ 2) * ∏ i ∈ Finset.range m, (Nat.card K ^ (2 * (i + 1)) - 1) := by
  induction m generalizing V with
  | zero =>
    have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hdim
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
    have hnd := (QuadraticForm.nondegenerate_iff_radical_eq_bot_of_perfectField Q).mpr hQ
    have hneg : Q.negOrthogonal = 1 :=
      Subtype.ext (LinearEquiv.ext fun v ↦ by simp [TauCeti.neg_eq_self_of_charTwo K])
    simp only [pow_two, mul_zero, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one]
    refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun g ↦ ?_⟩
    exact (eq_one_or_eq_negOrthogonal_of_finrank_eq_one hnd.ne_zero hdim g).elim id
      (fun h ↦ h.trans hneg)
  | succ m ih =>
    have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hdim
    have hnd := (QuadraticForm.nondegenerate_iff_radical_eq_bot_of_perfectField Q).mpr hQ
    obtain ⟨e, f, -, he, hf, hef⟩ := exists_isotropic_pair_of_radical_eq_bot hQ
      (QuadraticForm.not_anisotropic_of_finite Q (by omega))
    have hW := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he hf hef
    have hreg := hnd.nondegenerate_restrict_orthogonal_span_pair he hf hef
    rw [natCard_orthogonalGroup_eq_mul hQ he hf hef,
      QuadraticForm.natCard_subtype_apply_eq_of_odd_finrank_of_charTwo hQ hdim,
      ih hreg.radical_eq_bot (by omega), Finset.prod_range_succ,
      show finrank K V - 2 = 2 * m + 1 by omega,
      show (m + 1) ^ 2 = (2 * m + 1) + m ^ 2 by ring, pow_add _ (2 * m + 1) (m ^ 2)]
    ac_rfl

end TauCeti.QuadraticMap

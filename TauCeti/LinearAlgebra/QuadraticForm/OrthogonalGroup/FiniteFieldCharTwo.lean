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
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Arf.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.Arf.ZeroCount
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Representation

/-!
# Orders of finite orthogonal groups in characteristic two

Over a finite field `K` with `q` elements and characteristic two, let `Q` be a quadratic form on a
space `V` of even dimension `2m + 2` whose polar form is nondegenerate. We prove the classical
order formula
$$\#O(Q) = 2 q^{m(m+1)} (q^{m+1} - ε) \prod_{i=1}^{m} (q^{2i} - 1),$$
where `ε = (-1) ^ Arf(Q)` is `1` for the split form (maximal Witt index) and `-1` otherwise.

The proof is the usual induction on the Witt index through orbit–stabilizer. A hyperbolic pair
`e, f` (isotropic vectors with `polar Q e f = 1`) splits `V` as the hyperbolic plane on `e, f`
plus its polar orthogonal complement `W`, and

* the stabilizer of `(e, f)` in `O(Q)` is `O(Q|W)`, over any field;
* there are `(Z - 1) q ^ (dim V - 2)` hyperbolic pairs, where `Z` counts the zeros of `Q`;
* `O(Q)` acts transitively on hyperbolic pairs: any two complements `W` have the same dimension and
  Arf invariant, so are isometric by the classification of quadratic forms over finite fields of
  characteristic two (`TauCeti.QuadraticMap.equivalent_iff_finrank_eq_and_traceArf_eq`), and an
  isometry of complements extends to `V`.

The induction ends at the anisotropic plane, whose orthogonal group has order `2 (q + 1)`: it acts
transitively on the `q + 1` vectors of each nonzero norm (by reflections), and the stabilizer of
such a vector is the identity and the reflection in it.

## Main results

* `TauCeti.QuadraticMap.natCard_stabilizer_hyperbolicPair`: the stabilizer of a hyperbolic pair is
  the orthogonal group of its polar orthogonal complement.
* `TauCeti.QuadraticMap.natCard_hyperbolicPair`: the number of hyperbolic pairs.
* `TauCeti.QuadraticMap.natCard_orthogonalGroup_eq_mul`: in characteristic two,
  `#O(Q) = (Z - 1) q ^ (dim V - 2) #O(Q|W)`.
* `TauCeti.QuadraticMap.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_two`: the order of
  `O(Q)` in even dimension and characteristic two.

## References

* L. C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society, 2002.
* D. E. Taylor, *The Geometry of the Classical Groups*, Sigma Series in Pure Mathematics 9,
  Heldermann, 1992.
-/

public section

open Module QuadraticMap Submodule

namespace TauCeti.QuadraticMap

section HyperbolicPair

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {e f : V}

/-- The linear map `(x, w) ↦ x 0 • e + x 1 • f + w` from `K² × W` to `V`. -/
private noncomputable def splitMap (e f : V) (W : Submodule K V) : (Fin 2 → K) × W →ₗ[K] V :=
  LinearMap.coprod ((LinearMap.proj 0).smulRight e + (LinearMap.proj 1).smulRight f) W.subtype

private theorem splitMap_apply (W : Submodule K V) (x : Fin 2 → K) (w : W) :
    splitMap e f W (x, w) = x 0 • e + x 1 • f + w := by
  simp [splitMap]

private theorem polar_left_of_mem_orthogonal {w : V}
    (hw : w ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :
    polar Q e w = 0 ∧ polar Q f w = 0 := by
  simpa using LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp hw

variable (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
include he hf hef

private theorem apply_splitMap (x : Fin 2 → K)
    (w : LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :
    Q (splitMap e f _ (x, w)) = x 0 * x 1 + Q w := by
  obtain ⟨hew, hfw⟩ := polar_left_of_mem_orthogonal w.property
  rw [splitMap_apply, QuadraticMap.map_add Q,
    QuadraticForm.apply_smul_add_smul_of_polar_eq_one he hf hef]
  simp [polar_add_left, polar_smul_left, hew, hfw]

/-- A hyperbolic pair `e, f` splits `Q` as the `xy`-plane plus the polar orthogonal complement `W`
of `span {e, f}`, through `(x, w) ↦ x 0 • e + x 1 • f + w`. -/
private noncomputable def splitIsometry :
    ((binaryQuadraticForm K 0 0).prod
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))).IsometryEquiv
        Q where
  toLinearEquiv := LinearEquiv.ofBijective (splitMap e f _) <| by
    have hfe : polar Q f e = 1 := by rw [polar_comm, hef]
    refine ⟨(injective_iff_map_eq_zero _).mpr fun ⟨x, w⟩ h ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨hew, hfw⟩ := polar_left_of_mem_orthogonal w.property
      rw [splitMap_apply] at h
      have h₁ := congrArg (polar Q e) h
      have h₂ := congrArg (polar Q f) h
      simp only [polar_add_right, polar_smul_right, polar_self, polar_zero_right, he, hf, hef,
        hfe, hew, hfw, smul_zero, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at h₁ h₂
      have hx : x = 0 := funext fun i ↦ by fin_cases i <;> simp [h₁, h₂]
      subst hx
      simp only [Pi.zero_apply, zero_smul, zero_add, ZeroMemClass.coe_eq_zero] at h
      simp [h]
    · refine ⟨(![polar Q u f, polar Q u e], ⟨u - (polar Q u f • e + polar Q u e • f), ?_⟩), ?_⟩
      · refine LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mpr ⟨?_, ?_⟩ <;>
          simp [polar_sub_right, polar_add_right, polar_smul_right, polar_self, he, hf, hef, hfe,
            polar_comm Q u]
      · rw [splitMap_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        abel
  map_app' p := (apply_splitMap he hf hef p.1 p.2).trans (by simp [binaryQuadraticForm_apply])

private theorem splitIsometry_apply (x : Fin 2 → K)
    (w : LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :
    splitIsometry he hf hef (x, w) = x 0 • e + x 1 • f + w :=
  splitMap_apply _ x w

private theorem polar_splitIsometry (x : Fin 2 → K)
    (w : LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :
    polar Q e (splitIsometry he hf hef (x, w)) = x 1 := by
  obtain ⟨hew, -⟩ := polar_left_of_mem_orthogonal w.property
  simp [splitIsometry_apply, polar_add_right, polar_smul_right, polar_self, he, hef, hew]

private theorem splitIsometry_apply_e :
    splitIsometry he hf hef (![1, 0], 0) = e := by
  simp [splitIsometry_apply]

private theorem splitIsometry_apply_f :
    splitIsometry he hf hef (![0, 1], 0) = f := by
  simp [splitIsometry_apply]

private theorem splitIsometry_apply_zero (w : LinearMap.BilinForm.orthogonal Q.polarBilin
    (span K {e, f})) : splitIsometry he hf hef (0, w) = w := by
  simp [splitIsometry_apply]

/-- The polar orthogonal complement of a hyperbolic pair is a nondegenerate quadratic space when
`V` is. -/
private theorem nondegenerate_polarBilin_restrict_orthogonal (hQ : Q.polarBilin.Nondegenerate) :
    (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f}))).polarBilin.Nondegenerate :=
  (nondegenerate_polarBilin_prod_iff.mp
    ((splitIsometry he hf hef).nondegenerate_polarBilin_iff.mpr hQ)).2

/-- The vectors `f'` completing `e` to a hyperbolic pair are in bijection with the polar orthogonal
complement `W` of a fixed hyperbolic pair `e, f`, through `w ↦ -Q w • e + f + w`. -/
private noncomputable def partnerEquiv :
    LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f}) ≃
      {f' : V // Q f' = 0 ∧ polar Q e f' = 1} where
  toFun w := ⟨splitIsometry he hf hef (![-Q w, 1], w), by
    rw [(splitIsometry he hf hef).map_app, polar_splitIsometry]
    simp [binaryQuadraticForm_apply]⟩
  invFun f' := ((splitIsometry he hf hef).symm f').2
  left_inv w := by simp
  right_inv := fun ⟨f', hf'Q, hef'⟩ ↦ by
    obtain ⟨⟨x, w⟩, rfl⟩ : ∃ p, splitIsometry he hf hef p = f' :=
      ⟨_, (splitIsometry he hf hef).apply_symm_apply f'⟩
    rw [polar_splitIsometry] at hef'
    rw [(splitIsometry he hf hef).map_app] at hf'Q
    simp only [QuadraticMap.prod_apply, binaryQuadraticForm_apply, restrict_apply, hef'] at hf'Q
    have hx : x = ![-Q w, 1] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        linear_combination hf'Q
      · simp [hef']
    simp [hx]

variable {e' f' : V} (he' : Q e' = 0) (hf' : Q f' = 0) (hef' : polar Q e' f' = 1)
include he' hf' hef'

/-- The isometry of `Q` carrying the hyperbolic pair `e, f` to `e', f'` and acting by `ψ` on the
polar orthogonal complement of `e, f`. -/
private noncomputable def extendIsometry
    (ψ : (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f}))).IsometryEquiv
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e', f'})))) :
    Q.IsometryEquiv Q :=
  (splitIsometry he hf hef).symm.trans
    (((IsometryEquiv.refl _).prod ψ).trans (splitIsometry he' hf' hef'))

private theorem extendIsometry_apply_splitIsometry
    (ψ : (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f}))).IsometryEquiv
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e', f'}))))
    (x : Fin 2 → K) (w : LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :
    extendIsometry he hf hef he' hf' hef' ψ (splitIsometry he hf hef (x, w)) =
      splitIsometry he' hf' hef' (x, ψ w) := by
  simp [extendIsometry]

private theorem extendIsometry_apply_e
    (ψ : (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f}))).IsometryEquiv
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e', f'})))) :
    extendIsometry he hf hef he' hf' hef' ψ e = e' := by
  refine (congrArg _ (splitIsometry_apply_e he hf hef).symm).trans ?_
  rw [extendIsometry_apply_splitIsometry, map_zero, splitIsometry_apply_e]

private theorem extendIsometry_apply_f
    (ψ : (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f}))).IsometryEquiv
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e', f'})))) :
    extendIsometry he hf hef he' hf' hef' ψ f = f' := by
  refine (congrArg _ (splitIsometry_apply_f he hf hef).symm).trans ?_
  rw [extendIsometry_apply_splitIsometry, map_zero, splitIsometry_apply_f]

end HyperbolicPair

section Stabilizer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {e f : V}

private theorem smul_prod_apply (g : orthogonalGroup Q) (p : V × V) :
    g • p = ((g : V ≃ₗ[K] V) p.1, (g : V ≃ₗ[K] V) p.2) := rfl

variable (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
include he hf hef

/-- The stabilizer of a hyperbolic pair `e, f` in `O(Q)` is the orthogonal group of the polar
orthogonal complement of `span {e, f}`. -/
private noncomputable def stabilizerEquiv :
    MulAction.stabilizer (orthogonalGroup Q) (e, f) ≃
      orthogonalGroup (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))
    where
  toFun s := orthogonalGroup.restrict s.val <| by
    have hs := MulAction.mem_stabilizer_iff.mp s.property
    simp only [smul_prod_apply, Prod.mk.injEq] at hs
    refine map_orthogonal_polarBilin_of_mem_orthogonalGroup s.val.property ?_
    rw [Submodule.map_span, Set.image_pair, LinearEquiv.coe_toLinearMap, hs.1, hs.2]
  invFun ψ := ⟨(orthogonalGroupEquivIsometryEquiv Q).symm
      (extendIsometry he hf hef he hf hef (orthogonalGroupEquivIsometryEquiv _ ψ)), by
    rw [MulAction.mem_stabilizer_iff, smul_prod_apply, coe_orthogonalGroupEquivIsometryEquiv_symm,
      extendIsometry_apply_e, extendIsometry_apply_f]⟩
  left_inv s := by
    have hs := MulAction.mem_stabilizer_iff.mp s.property
    simp only [smul_prod_apply, Prod.mk.injEq] at hs
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun u ↦ ?_))
    obtain ⟨⟨x, w⟩, rfl⟩ : ∃ p, splitIsometry he hf hef p = u :=
      ⟨_, (splitIsometry he hf hef).apply_symm_apply u⟩
    rw [coe_orthogonalGroupEquivIsometryEquiv_symm, extendIsometry_apply_splitIsometry]
    simp [splitIsometry_apply, hs.1, hs.2]
  right_inv ψ := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ Subtype.ext ?_)
    rw [orthogonalGroup.coe_restrict_apply, coe_orthogonalGroupEquivIsometryEquiv_symm,
      ← splitIsometry_apply_zero he hf hef w, extendIsometry_apply_splitIsometry,
      splitIsometry_apply_zero, coe_orthogonalGroupEquivIsometryEquiv]

/-- **The stabilizer of a hyperbolic pair.** Over any field, the elements of `O(Q)` fixing a
hyperbolic pair `e, f` are as many as the orthogonal transformations of the polar orthogonal
complement of `span {e, f}`: each extends uniquely by the identity on `span {e, f}`. -/
theorem natCard_stabilizer_hyperbolicPair :
    Nat.card (MulAction.stabilizer (orthogonalGroup Q) (e, f)) =
      Nat.card (orthogonalGroup (Q.restrict
        (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))) :=
  Nat.card_congr (stabilizerEquiv he hf hef)

end Stabilizer

section Count

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V}

omit [Finite K] [FiniteDimensional K V] in
/-- A nonzero isotropic vector of a space with nondegenerate polar form has a hyperbolic partner. -/
private theorem exists_partner (hQ : Q.polarBilin.Nondegenerate) {e : V} (he0 : e ≠ 0)
    (he : Q e = 0) : ∃ f, Q f = 0 ∧ polar Q e f = 1 :=
  exists_isotropic_polar_eq_one_of_radical_eq_bot
    (eq_bot_iff.mpr fun x hx ↦ hQ.1 x fun y ↦ by simp [(mem_radical_iff.mp hx).2]) he0 he

omit [Finite K] in
/-- A nonzero isotropic vector of a space with nondegenerate polar form has exactly
`q ^ (dim V - 2)` partners `f` making `e, f` a hyperbolic pair. -/
theorem natCard_isotropic_polar_eq_one (hQ : Q.polarBilin.Nondegenerate) {e : V} (he0 : e ≠ 0)
    (he : Q e = 0) :
    Nat.card {f : V // Q f = 0 ∧ polar Q e f = 1} = Nat.card K ^ (finrank K V - 2) := by
  obtain ⟨f, hf, hef⟩ := exists_partner hQ he0 he
  rw [← Nat.card_congr (partnerEquiv he hf hef), Module.natCard_eq_pow_finrank (K := K)]
  have := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he hf hef
  congr 1
  omega

/-- **The number of hyperbolic pairs.** In a space of dimension `n` over a field with `q`
elements whose polar form is nondegenerate, the pairs `e, f` of isotropic vectors with
`polar Q e f = 1` number `(Z - 1) q ^ (n - 2)`, where `Z` is the number of zeros of `Q`. -/
theorem natCard_hyperbolicPair (hQ : Q.polarBilin.Nondegenerate) :
    Nat.card {p : V × V // Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 1} =
      (Nat.card {v : V // Q v = 0} - 1) * Nat.card K ^ (finrank K V - 2) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have := Fintype.ofFinite V
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    fun e f ↦ Q e = 0 ∧ Q f = 0 ∧ polar Q e f = 1), Nat.card_sigma]
  have hterm (e : V) : Nat.card {f // Q e = 0 ∧ Q f = 0 ∧ polar Q e f = 1} =
      if Q e = 0 ∧ e ≠ 0 then Nat.card K ^ (finrank K V - 2) else 0 := by
    split_ifs with h
    · rw [← natCard_isotropic_polar_eq_one hQ h.2 h.1]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by simp [h.1])
    · have : IsEmpty {f // Q e = 0 ∧ Q f = 0 ∧ polar Q e f = 1} :=
        ⟨fun ⟨f, hQe, _, hef⟩ ↦ h ⟨hQe, by rintro rfl; simp at hef⟩⟩
      exact Nat.card_of_isEmpty
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card (α := {v // Q v = 0}), Fintype.card_subtype]
  congr 1
  rw [← Finset.card_erase_of_mem (s := Finset.univ.filter fun v ↦ Q v = 0) (a := 0) (by simp)]
  congr 1
  ext v
  simp [and_comm]

end Count

section CharTwo

variable {K V : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
  {e f : V} (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
include hQ he hf hef

/-- In characteristic two, the polar orthogonal complement of a hyperbolic pair has the Arf
invariant of the whole space. -/
private theorem traceArf_restrict_orthogonal :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f}))).traceArf =
      Q.traceArf := by
  rw [← (splitIsometry he hf hef).traceArf_eq,
    traceArf_prod nondegenerate_polarBilin_binaryQuadraticForm_zero
      (nondegenerate_polarBilin_restrict_orthogonal he hf hef hQ),
    traceArf_binaryQuadraticForm]
  simp

/-- **Witt's transitivity for hyperbolic pairs**, over a finite field of characteristic two: the
orthogonal group acts transitively on the hyperbolic pairs of a space with nondegenerate polar
form. -/
private theorem exists_smul_eq {e' f' : V} (he' : Q e' = 0) (hf' : Q f' = 0)
    (hef' : polar Q e' f' = 1) : ∃ g : orthogonalGroup Q, g • (e, f) = (e', f') := by
  obtain ⟨ψ⟩ := (equivalent_iff_finrank_eq_and_traceArf_eq
    (nondegenerate_polarBilin_restrict_orthogonal he hf hef hQ)
    (nondegenerate_polarBilin_restrict_orthogonal he' hf' hef' hQ)).mpr
      ⟨by have := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he hf hef
          have := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he' hf' hef'
          omega,
        by rw [traceArf_restrict_orthogonal hQ he hf hef,
          traceArf_restrict_orthogonal hQ he' hf' hef']⟩
  refine ⟨(orthogonalGroupEquivIsometryEquiv Q).symm (extendIsometry he hf hef he' hf' hef' ψ), ?_⟩
  rw [smul_prod_apply, coe_orthogonalGroupEquivIsometryEquiv_symm, extendIsometry_apply_e,
    extendIsometry_apply_f]

/-- **The orthogonal group in terms of a hyperbolic pair.** Over a finite field with `q` elements
and characteristic two, let `Q` be a quadratic form with nondegenerate polar form on a space of
dimension `n`, with `Z` zeros, and let `e, f` be a hyperbolic pair with polar orthogonal complement
`W`. Then `#O(Q) = (Z - 1) q ^ (n - 2) #O(Q|W)`. -/
theorem natCard_orthogonalGroup_eq_mul :
    Nat.card (orthogonalGroup Q) =
      (Nat.card {v : V // Q v = 0} - 1) * Nat.card K ^ (finrank K V - 2) *
        Nat.card (orthogonalGroup (Q.restrict
          (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))) := by
  have horbit : MulAction.orbit (orthogonalGroup Q) (e, f) =
      {p : V × V | Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 1} := by
    ext ⟨e', f'⟩
    refine ⟨?_, fun ⟨he', hf', hef'⟩ ↦ exists_smul_eq hQ he hf hef he' hf' hef'⟩
    rintro ⟨g, hg⟩
    simp only [smul_prod_apply, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨by rw [map_app_of_mem_orthogonalGroup g.property, he],
      by rw [map_app_of_mem_orthogonalGroup g.property, hf],
      by rw [polar_apply_of_mem_orthogonalGroup g.property, hef]⟩
  rw [← Subgroup.card_mul_index (MulAction.stabilizer (orthogonalGroup Q) (e, f)),
    MulAction.index_stabilizer, natCard_stabilizer_hyperbolicPair he hf hef, horbit,
    ← Nat.card_coe_set_eq, Set.coe_ofPred, natCard_hyperbolicPair hQ, mul_comm]

end CharTwo

section AnisotropicPlane

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

private theorem smul_apply (g : orthogonalGroup Q) (v : V) : g • v = (g : V ≃ₗ[K] V) v := rfl

/-- On an anisotropic space, the reflection in `v - v'` carries `v` to `v'` whenever
`Q v = Q v'`, so the orthogonal group acts transitively on each level set of `Q`. -/
private theorem exists_apply_eq_of_anisotropic (hQ : Q.Anisotropic) {v v' : V}
    (h : Q v = Q v') : ∃ g : orthogonalGroup Q, g • v = v' := by
  by_cases hvv : v = v'
  · exact ⟨1, by rw [one_smul, hvv]⟩
  have hne : Q (v - v') ≠ 0 := fun h0 ↦ hvv (sub_eq_zero.mp (hQ _ h0))
  let _ := invertibleOfNonzero hne
  exact ⟨reflectionOrthogonal Q (v - v'), by
    rw [smul_apply, coe_reflectionOrthogonal, reflection_sub_apply_eq_of_map_eq Q v v' h]⟩

variable [CharP K 2]

/-- On a plane with nondegenerate polar form in characteristic two, a vector `v` with
`Q v ≠ 0` completes to a basis `v, w` with `polar Q v w = 1`. -/
private theorem exists_polar_eq_one_and_span_eq_top (hQ : Q.polarBilin.Nondegenerate)
    (hdim : finrank K V = 2) {v : V} (hv : Q v ≠ 0) :
    ∃ w, polar Q v w = 1 ∧ span K {v, w} = ⊤ := by
  have hvv : polar Q v v = 0 := by rw [polar_self, two_nsmul, CharTwo.add_self_eq_zero]
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨y, hy⟩ : ∃ y, polar Q v y ≠ 0 := by
    by_contra! h
    exact hv0 (hQ.1 v fun y ↦ h y)
  have hvw : polar Q v ((polar Q v y)⁻¹ • y) = 1 := by simp [polar_smul_right, hy]
  refine ⟨_, hvw, ?_⟩
  have hli : LinearIndependent K ![v, (polar Q v y)⁻¹ • y] :=
    LinearIndependent.pair_iff.mpr fun a b hab ↦ by
      have h := congrArg (polar Q v) hab
      simp only [polar_add_right, polar_smul_right, hvv, hvw, smul_eq_mul, mul_zero, mul_one,
        zero_add, polar_zero_right] at h
      subst h
      simpa [hv0] using hab
  rw [← Matrix.range_cons_cons_empty v _ ![]]
  exact hli.span_eq_top_of_card_eq_finrank (by simp [hdim])

/-- On a plane with nondegenerate polar form in characteristic two, the stabilizer of a vector
`v` with `Q v ≠ 0` has two elements: the identity and the reflection in `v`, which is the
transvection `x ↦ x + (polar Q v x / Q v) • v`. -/
private theorem natCard_stabilizer_of_finrank_eq_two (hQ : Q.polarBilin.Nondegenerate)
    (hdim : finrank K V = 2) {v : V} (hv : Q v ≠ 0) :
    Nat.card (MulAction.stabilizer (orthogonalGroup Q) v) = 2 := by
  have hvv : polar Q v v = 0 := by rw [polar_self, two_nsmul, CharTwo.add_self_eq_zero]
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
    have h' : (τ : V ≃ₗ[K] V) w = w := by rw [h]; rfl
    rw [hτw, add_eq_left, smul_eq_zero] at h'
    rcases h' with h' | h'
    · exact inv_ne_zero hv h'
    · exact hv (by rw [h', map_zero])
  -- An element of the stabilizer sends `w` to `w + c • v` with `c * (c * Q v + 1) = 0`.
  have hstab : (MulAction.stabilizer (orthogonalGroup Q) v : Set (orthogonalGroup Q)) = {1, τ} := by
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, smul_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff]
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
  rw [show Nat.card (MulAction.stabilizer (orthogonalGroup Q) v) =
      (MulAction.stabilizer (orthogonalGroup Q) v : Set (orthogonalGroup Q)).ncard from
    Nat.card_coe_set_eq _, hstab, Set.ncard_pair hτ.symm]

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
    refine ⟨?_, fun h ↦ exists_apply_eq_of_anisotropic hQa (Eq.symm h)⟩
    rintro ⟨g, rfl⟩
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
  have hZ := natCard_subtype_apply_eq_zero_of_pos_of_finrank_eq_int hQ (m := m + 1) (by omega)
    (by omega)
  rwa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega] at hZ

omit [Finite K] in
private theorem neg_one_pow_traceArf_eq (Q : QuadraticForm K V) :
    (-1 : ℤ) ^ Q.traceArf.val = 1 ∨ (-1 : ℤ) ^ Q.traceArf.val = -1 := by
  rcases ZMod.eq_zero_or_eq_one Q.traceArf with h | h <;> simp [h, ZMod.val_one]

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
  by_cases hiso : ∃ e : V, e ≠ 0 ∧ Q e = 0
  · -- A hyperbolic pair: the complement is zero, and the second zero forces `ε = 1`.
    obtain ⟨e, he0, he⟩ := hiso
    obtain ⟨f, hf, hef⟩ := exists_partner hQ he0 he
    have hW := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he hf hef
    have : Subsingleton (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :=
      Module.finrank_zero_iff (R := K).mp (by omega)
    have hO : Nat.card (orthogonalGroup (Q.restrict
        (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext (LinearEquiv.ext fun _ ↦
        Subsingleton.elim _ _)⟩, ⟨1⟩⟩
    have hZ2 : 1 < Nat.card {v : V // Q v = 0} :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨0, map_zero Q⟩, ⟨e, he⟩, by simp [he0.symm]⟩
    have h := natCard_orthogonalGroup_eq_mul hQ he hf hef
    rw [hdim, hO] at h
    zify [hZ2.le] at h hZ2
    rw [h, hZ]
    rcases neg_one_pow_traceArf_eq Q with hε | hε <;> rw [hε] at hZ ⊢
    · ring
    · linarith
  · -- An anisotropic plane: `Z = 1` forces `ε = -1`.
    have hQa : Q.Anisotropic := fun v hv ↦ by
      by_contra h
      exact hiso ⟨v, h, hv⟩
    have hZ1 : Nat.card {v : V // Q v = 0} = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext ((hQa _ a.property).trans
        (hQa _ b.property).symm)⟩, ⟨⟨0, map_zero Q⟩⟩⟩
    rw [natCard_orthogonalGroup_of_anisotropic hQ hQa hdim]
    rw [hZ1] at hZ
    rcases neg_one_pow_traceArf_eq Q with hε | hε <;> rw [hε] at hZ ⊢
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
    have hq : 1 < Nat.card K := Finite.one_lt_card
    have hZ := natCard_zero_of_finrank_eq_two_mul_add_two hQ hdim
    -- In dimension at least four, `Z > 1`, so `Q` has a hyperbolic pair.
    have hZ2 : 1 < Nat.card {v : V // Q v = 0} := by
      zify
      rw [hZ]
      have hx : (Nat.card K : ℤ) ≤ (Nat.card K : ℤ) ^ (m + 1) :=
        le_self_pow₀ (by exact_mod_cast hq.le) (by omega)
      have hpow : (Nat.card K : ℤ) ^ (2 * (m + 1) + 1) =
          (Nat.card K : ℤ) ^ (m + 1) * (Nat.card K : ℤ) ^ (m + 1) * Nat.card K := by ring
      have hq' : (2 : ℤ) ≤ Nat.card K := by exact_mod_cast hq
      rw [hpow]
      rcases neg_one_pow_traceArf_eq Q with hε | hε <;> rw [hε] <;> nlinarith [hq', hx]
    have := Finite.one_lt_card_iff_nontrivial.mp hZ2
    obtain ⟨⟨e, he⟩, he0⟩ := exists_ne (⟨0, map_zero Q⟩ : {v : V // Q v = 0})
    have he0 : e ≠ 0 := fun h ↦ he0 (Subtype.ext h)
    obtain ⟨f, hf, hef⟩ := exists_partner hQ he0 he
    have hW := QuadraticForm.finrank_orthogonal_span_pair_add_two Q he hf hef
    have h := natCard_orthogonalGroup_eq_mul hQ he hf hef
    rw [hdim, show 2 * (m + 1) + 2 - 2 = 2 * m + 2 by omega] at h
    zify [hZ2.le] at h
    rw [h, hZ, ih (nondegenerate_polarBilin_restrict_orthogonal he hf hef hQ) (by omega),
      traceArf_restrict_orthogonal hQ he hf hef, Finset.prod_range_succ]
    rcases neg_one_pow_traceArf_eq Q with hε | hε <;> rw [hε] <;> ring

end Order

end TauCeti.QuadraticMap

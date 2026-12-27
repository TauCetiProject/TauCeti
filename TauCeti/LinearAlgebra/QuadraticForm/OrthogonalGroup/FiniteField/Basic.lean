/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Nonsingular

/-!
# Orthogonal groups and hyperbolic pairs over finite fields

A hyperbolic pair of a quadratic form `Q` is a pair `e, f` of isotropic vectors with
`polar Q e f = 1`. It splits `V` as the hyperbolic plane on `e, f` plus its polar orthogonal
complement `W`. This file proves the orbit–stabilizer data of the action of `O(Q)` on hyperbolic
pairs, which reduces the order of `O(Q)` over a finite field to that of `O(Q|W)`:

* the stabilizer of `(e, f)` in `O(Q)` is `O(Q|W)`, over any field;
* `O(Q)` acts transitively on hyperbolic pairs, over any field: any two complements `W` are
  isometric (`QuadraticForm.equivalent_restrict_orthogonal_span_pair`), and an isometry of
  complements extends to `V`;
* over a finite field with `q` elements, if the polar form of `Q` is nondegenerate, there are
  `(Z - 1) q ^ (dim V - 2)` hyperbolic pairs, where `Z` counts the zeros of `Q`.

These hold in every characteristic. The resulting closed formula in characteristic two is
`TauCeti.QuadraticMap.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_two`, in
`TauCeti/LinearAlgebra/QuadraticForm/OrthogonalGroup/FiniteField/CharTwo.lean`.

## Main results

* `QuadraticForm.nondegenerate_polarBilin_restrict_orthogonal_span_pair`: the polar orthogonal
  complement of a hyperbolic pair is nondegenerate when `V` is.
* `TauCeti.QuadraticMap.natCard_stabilizer_hyperbolicPair`: the stabilizer of a hyperbolic pair is
  the orthogonal group of its polar orthogonal complement.
* `TauCeti.QuadraticMap.exists_orthogonalGroup_smul_eq_of_hyperbolicPair`: `O(Q)` acts
  transitively on hyperbolic pairs.
* `TauCeti.QuadraticMap.exists_orthogonalGroup_smul_eq_of_anisotropic`: on an anisotropic space,
  `O(Q)` acts transitively on each level set of `Q`.
* `TauCeti.QuadraticMap.natCard_hyperbolicPair`: the number of hyperbolic pairs.
* `TauCeti.QuadraticMap.natCard_orthogonalGroup_eq_mul`: over any finite field,
  `#O(Q) = (Z - 1) q ^ (dim V - 2) #O(Q|W)`.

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
  (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
include he hf hef

/-- The coordinates `x ↦ x 0 • e + x 1 • f` of the span of a hyperbolic pair `e, f`. -/
private noncomputable def planeLinearEquiv : (Fin 2 → K) ≃ₗ[K] span K {e, f} :=
  LinearEquiv.ofBijective
    (((LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0).smulRight e +
      (LinearMap.proj 1).smulRight f).codRestrict (span K {e, f})
        fun x ↦ mem_span_pair.mpr ⟨x 0, x 1, rfl⟩) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · obtain ⟨h₀, h₁⟩ := LinearIndependent.pair_iff.mp
        (QuadraticForm.linearIndependent_pair_of_polar_eq_one he hf hef) (x 0) (x 1)
          (congrArg Subtype.val hx)
      exact funext fun i ↦ by fin_cases i <;> simp [h₀, h₁]
    · obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hu
      exact ⟨![a, b], Subtype.ext (by simp)⟩

private theorem coe_planeLinearEquiv_apply (x : Fin 2 → K) :
    (planeLinearEquiv he hf hef x : V) = x 0 • e + x 1 • f := rfl

/-- The span of a hyperbolic pair `e, f` is the `xy`-plane, through `x ↦ x 0 • e + x 1 • f`. -/
private noncomputable def planeIsometry :
    (binaryQuadraticForm K 0 0).IsometryEquiv (Q.restrict (span K {e, f})) where
  toLinearEquiv := planeLinearEquiv he hf hef
  map_app' x := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
      restrict_apply, coe_planeLinearEquiv_apply]
    rw [QuadraticForm.apply_smul_add_smul_of_polar_eq_one he hf hef]
    simp [binaryQuadraticForm_apply]

private theorem coe_planeIsometry_apply (x : Fin 2 → K) :
    (planeIsometry he hf hef x : V) = x 0 • e + x 1 • f := rfl

/-- A hyperbolic pair `e, f` splits `Q` as the `xy`-plane plus the polar orthogonal complement `W`
of `span {e, f}`, through `(x, w) ↦ x 0 • e + x 1 • f + w`. -/
private noncomputable def splitIsometry :
    ((binaryQuadraticForm K 0 0).prod
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))).IsometryEquiv
        Q :=
  ((planeIsometry he hf hef).prod (IsometryEquiv.refl _)).trans
    (IsometryEquiv.prodRestrictOrthogonal Q _
      (QuadraticForm.isCompl_span_pair_orthogonal_of_polar_eq_one he hf hef))

private theorem splitIsometry_apply (x : Fin 2 → K)
    (w : LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :
    splitIsometry he hf hef (x, w) = x 0 • e + x 1 • f + w := by
  simp [splitIsometry, coe_planeIsometry_apply]

private theorem polar_splitIsometry (x : Fin 2 → K)
    (w : LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})) :
    polar Q e (splitIsometry he hf hef (x, w)) = x 1 := by
  have hew : polar Q e w = 0 := (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp w.property).1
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

/-- Over any field, the polar orthogonal complement of a hyperbolic pair `e, f` is a quadratic space
with nondegenerate polar form when `V` is. Unlike
`QuadraticMap.Nondegenerate.nondegenerate_restrict_orthogonal_span_pair`, this is about the polar
form, which is the relevant nondegeneracy in characteristic two. -/
theorem _root_.QuadraticForm.nondegenerate_polarBilin_restrict_orthogonal_span_pair
    (hQ : Q.polarBilin.Nondegenerate) :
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

/-- **Witt's transitivity for hyperbolic pairs**: over any field, the orthogonal group acts
transitively on the hyperbolic pairs of a quadratic space. -/
theorem exists_orthogonalGroup_smul_eq_of_hyperbolicPair {e' f' : V} (he' : Q e' = 0)
    (hf' : Q f' = 0) (hef' : polar Q e' f' = 1) :
    ∃ g : orthogonalGroup Q, g • (e, f) = (e', f') := by
  obtain ⟨ψ⟩ :=
    QuadraticForm.equivalent_restrict_orthogonal_span_pair he hf hef he' hf' hef'
  refine ⟨(orthogonalGroupEquivIsometryEquiv Q).symm (extendIsometry he hf hef he' hf' hef' ψ), ?_⟩
  rw [smul_prod_apply, coe_orthogonalGroupEquivIsometryEquiv_symm, extendIsometry_apply_e,
    extendIsometry_apply_f]

end Stabilizer

section Count

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V}

omit [Finite K] in
/-- A nonzero isotropic vector of a space with nondegenerate polar form has exactly
`q ^ (dim V - 2)` partners `f` making `e, f` a hyperbolic pair. -/
theorem natCard_isotropic_polar_eq_one (hQ : Q.polarBilin.Nondegenerate) {e : V} (he0 : e ≠ 0)
    (he : Q e = 0) :
    Nat.card {f : V // Q f = 0 ∧ polar Q e f = 1} = Nat.card K ^ (finrank K V - 2) := by
  obtain ⟨f, hf, hef⟩ := exists_isotropic_polar_eq_one_of_radical_eq_bot
    (nondegenerate_of_nondegenerate_polarBilin hQ).radical_eq_bot he0 he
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

/-- **The orthogonal group in terms of a hyperbolic pair.** Over a finite field with `q`
elements, let `Q` be a quadratic form with nondegenerate polar form on a space of dimension `n`,
with `Z` zeros, and let `e, f` be a hyperbolic pair with polar orthogonal complement `W`. Then
`#O(Q) = (Z - 1) q ^ (n - 2) #O(Q|W)`. -/
theorem natCard_orthogonalGroup_eq_mul (hQ : Q.polarBilin.Nondegenerate) {e f : V}
    (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1) :
    Nat.card (orthogonalGroup Q) =
      (Nat.card {v : V // Q v = 0} - 1) * Nat.card K ^ (finrank K V - 2) *
        Nat.card (orthogonalGroup (Q.restrict
          (LinearMap.BilinForm.orthogonal Q.polarBilin (span K {e, f})))) := by
  have horbit : MulAction.orbit (orthogonalGroup Q) (e, f) =
      {p : V × V | Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 1} := by
    ext ⟨e', f'⟩
    refine ⟨?_, fun ⟨he', hf', hef'⟩ ↦
      exists_orthogonalGroup_smul_eq_of_hyperbolicPair he hf hef he' hf' hef'⟩
    rintro ⟨g, hg⟩
    simp only [smul_prod_apply, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨by rw [map_app_of_mem_orthogonalGroup g.property, he],
      by rw [map_app_of_mem_orthogonalGroup g.property, hf],
      by rw [polar_apply_of_mem_orthogonalGroup g.property, hef]⟩
  rw [← Subgroup.card_mul_index (MulAction.stabilizer (orthogonalGroup Q) (e, f)),
    MulAction.index_stabilizer, natCard_stabilizer_hyperbolicPair he hf hef, horbit,
    ← Nat.card_coe_set_eq, Set.coe_ofPred, natCard_hyperbolicPair hQ, mul_comm]

end Count

section Anisotropic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- **Transitivity on level sets of an anisotropic form**: over any field, the reflection in
`v - v'` carries `v` to `v'` whenever `Q v = Q v'`, so the orthogonal group of an anisotropic form
acts transitively on each level set of `Q`. -/
theorem exists_orthogonalGroup_smul_eq_of_anisotropic (hQ : Q.Anisotropic) {v v' : V}
    (h : Q v = Q v') : ∃ g : orthogonalGroup Q, g • v = v' := by
  by_cases hvv : v = v'
  · exact ⟨1, by rw [one_smul, hvv]⟩
  have hne : Q (v - v') ≠ 0 := fun h0 ↦ hvv (sub_eq_zero.mp (hQ _ h0))
  let _ := invertibleOfNonzero hne
  exact ⟨reflectionOrthogonal Q (v - v'), by
    rw [Subgroup.smul_def, LinearEquiv.smul_def, coe_reflectionOrthogonal,
      reflection_sub_apply_eq_of_map_eq Q v v' h]⟩

end Anisotropic

end TauCeti.QuadraticMap

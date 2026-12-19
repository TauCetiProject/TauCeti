/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Prod.Shear

/-!
# The matching map of a splitting and its determinant

Let `i : U → V` and `j : S → V` be linear maps whose sum `U × S → V`, `(u, s) ↦ i u + j s`, is
bijective, so that `V` splits as `i(U) ⊕ j(S)`. The **matching map** of the splitting is

`U × V × S → V × V`, `(u, v, s) ↦ (i u - v, v - j s)`

(`LinearMap.matchingMap`). It is bijective exactly when the splitting is
(`LinearMap.bijective_matchingMap_iff`), and this file computes the sign by which it acts on
determinant lines. Orient `V` by the splitting, `x = (i + j)_*(a ∧ c)` for `a ∈ det U` and
`c ∈ det S`, the orientation of `U` followed by that of `S`. Orient the source by `a ∧ x ∧ c`, in
the order `U`, `V`, `S`, and the target by `x ∧ x`. Then the matching map sends `a ∧ x ∧ c` to
`(-1) ^ (dim U * dim S)` times `x ∧ x`
(`LinearMap.detLineMap_matchingMap_detLineProdEquiv_tmul`). When `V` has even dimension, as the
tangent space of a symplectic manifold does, `dim S ≡ dim U` modulo two and the sign is
`(-1) ^ dim U` (`LinearMap.detLineMap_matchingMap_detLineProdEquiv_tmul_of_even`).

The proof writes `(u, v, s)` as `(u, (u', s'), s)` through the splitting. Reordering to
`((u, s'), (u', s))` exchanges the blocks `u'` and `s'`, which costs `(-1) ^ (dim U * dim S)`
(`TauCeti.detLineCongr_prodComm_detLineProdEquiv`); the matching map is then
`((u, s'), (u', s)) ↦ ((u - u', -s'), (u', s' - s))` read through the splitting on both factors,
and this endomorphism of `(U × S) × (U × S)` has determinant one: on the coordinates in `U` it is
the shear `(u, u') ↦ (u - u', u')`, and on those in `S` the block triangular map
`(s', s) ↦ (-s', s' - s)` with diagonal blocks `-1` and `-1`.

**The zero face of the Morse inverse family.** In the comparison of the Morse complex of a closed
symplectic manifold `X` of dimension `2n` with its Floer complex through the PSS maps, the family
of configurations joining the identity of the Morse complex to the composite of the two PSS maps
has, at zero length, a face of constant cores. At a critical point `p = q` of index `k` its
matching condition compares an unstable tangent vector `u ∈ U_p`, of dimension `k`, and a stable
one `s ∈ S_q`, of dimension `2n - k`, with a tangent vector `v ∈ T_pX` through the two pole
targets of the core, where `U_p ⊕ S_q = T_pX`. Its linearization is the matching map of this
splitting, so in the domain order `U_p ⊕ T_pX ⊕ S_q` and the target order `T_pX ⊕ T_pX` it is
bijective with sign `(-1) ^ k`. A degree-zero count functional with this coefficient on the
generator of degree `k - n` of the Morse complex is read as an operator with the further
coefficient `(-1) ^ (k - n)`, and with the fixed factor `(-1) ^ n` of the family the face is the
identity: `(-1) ^ k * (-1) ^ (k - n) * (-1) ^ n = 1` for every `k`.

## Main definitions

* `LinearMap.matchingMap i j`: the matching map `(u, v, s) ↦ (i u - v, v - j s)`.

## Main results

* `LinearMap.bijective_matchingMap_iff`: the matching map is bijective exactly when
  `(u, s) ↦ i u + j s` is.
* `LinearMap.detLineMap_matchingMap_detLineProdEquiv_tmul`: it sends `a ∧ x ∧ c` to
  `(-1) ^ (dim U * dim S)` times `x ∧ x`, for `x` the orientation of `V` given by the splitting.
* `LinearMap.detLineMap_matchingMap_detLineProdEquiv_tmul_of_even`: the sign is `(-1) ^ dim U`
  when `V` has even dimension.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS maps and their composites.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix A.2, on determinant lines.
-/

public section

noncomputable section

open Module TensorProduct TauCeti

namespace LinearMap

section Ring

variable {R U S V : Type*} [Ring R] [AddCommGroup U] [Module R U] [AddCommGroup S] [Module R S]
  [AddCommGroup V] [Module R V]

/-- The **matching map** `U × V × S → V × V`, `(u, v, s) ↦ (i u - v, v - j s)`, of two maps
`i : U → V` and `j : S → V`: the linearization of the conditions that a point of `V` matches a
point coming from `U` and a point coming from `S`. -/
def matchingMap (i : U →ₗ[R] V) (j : S →ₗ[R] V) : (U × V × S) →ₗ[R] (V × V) :=
  (i ∘ₗ fst R U (V × S) - fst R V S ∘ₗ snd R U (V × S)).prod
    (fst R V S ∘ₗ snd R U (V × S) - j ∘ₗ snd R V S ∘ₗ snd R U (V × S))

@[simp]
theorem matchingMap_apply (i : U →ₗ[R] V) (j : S →ₗ[R] V) (p : U × V × S) :
    matchingMap i j p = (i p.1 - p.2.1, p.2.1 - j p.2.2) :=
  (rfl)

/-- **The matching map is bijective exactly when the splitting is**:
`(u, v, s) ↦ (i u - v, v - j s)` is bijective if and only if `(u, s) ↦ i u + j s` is. -/
theorem bijective_matchingMap_iff {i : U →ₗ[R] V} {j : S →ₗ[R] V} :
    Function.Bijective (matchingMap i j) ↔ Function.Bijective (i.coprod j) := by
  refine ⟨fun h ↦ ⟨(injective_iff_map_eq_zero _).2 fun p hp ↦ ?_, fun w ↦ ?_⟩,
    fun h ↦ ⟨(injective_iff_map_eq_zero _).2 fun p hp ↦ ?_, fun w ↦ ?_⟩⟩
  · -- `(u, s)` with `i u + j s = 0` gives `(u, i u, -s)` in the kernel of the matching map.
    have hp' : i p.1 + j p.2 = 0 := by simpa using hp
    have h0 := h.1 (a₁ := (p.1, i p.1, -p.2)) (a₂ := 0) (by
      simp only [matchingMap_apply, map_neg, sub_neg_eq_add, hp', sub_self, map_zero,
        Prod.mk_zero_zero])
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h0
    exact Prod.ext h0.1 h0.2.2
  · -- A preimage of `(w, 0)` under the matching map gives `w = i u + j (-s)`.
    obtain ⟨p, hp⟩ := h.2 (w, 0)
    simp only [matchingMap_apply, Prod.mk.injEq, sub_eq_zero] at hp
    refine ⟨(p.1, -p.2.2), ?_⟩
    simp [← hp.1, hp.2, sub_eq_add_neg]
  · -- In the kernel of the matching map, `v = i u = j s`, so `(u, -s)` is in that of `i + j`.
    obtain ⟨u, v, s⟩ := p
    simp only [matchingMap_apply, Prod.mk_eq_zero, sub_eq_zero] at hp
    have h0 := h.1 (a₁ := (u, -s)) (a₂ := 0) (by simp [hp.1, hp.2])
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h0
    simp only [Prod.mk_eq_zero, h0.1, h0.2, ← hp.1, map_zero, and_self]
  · -- If `i u + j s' = w.1 + w.2`, then `(u, i u - w.1, -s')` maps to `w`.
    obtain ⟨⟨u, s'⟩, hus⟩ := h.2 (w.1 + w.2)
    simp only [coprod_apply] at hus
    refine ⟨(u, i u - w.1, -s'), Prod.ext ?_ ?_⟩
    · simp
    · simp only [matchingMap_apply, map_neg, sub_neg_eq_add]
      rw [sub_add_eq_add_sub, hus]
      abel

end Ring

section Field

variable {K U S V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  [AddCommGroup V] [Module K V]

variable (K U S) in
/-- The endomorphism `((u, s'), (u', s)) ↦ ((u - u', -s'), (u', s' - s))` of `(U × S) × (U × S)`:
the matching map read through a splitting on both sides. -/
private def matchingCore : Module.End K ((U × S) × (U × S)) :=
  (LinearEquiv.prodProdProdComm K U S U S).symm.toLinearMap ∘ₗ
    ((Module.End.blockTriangular LinearMap.id LinearMap.id (-LinearMap.id)).prodMap
      ((-fst K S S).prod (fst K S S - snd K S S))) ∘ₗ
    (LinearEquiv.prodProdProdComm K U S U S).toLinearMap

private theorem matchingCore_apply (p : (U × S) × (U × S)) :
    matchingCore K U S p = ((p.1.1 - p.2.1, -p.1.2), (p.2.1, p.1.2 - p.2.2)) := by
  simp [matchingCore, sub_eq_add_neg]

variable (K U S) in
/-- The reordering `(u, ((u', s'), s)) ↦ ((u, s'), (u', s))`, which exchanges `u'` and `s'`. -/
private def matchingReorder : (U × (U × S) × S) ≃ₗ[K] ((U × S) × (U × S)) :=
  ((LinearEquiv.refl K U).prodCongr
      ((LinearEquiv.prodComm K U S).prodCongr (LinearEquiv.refl K S))).trans
    (((LinearEquiv.refl K U).prodCongr (LinearEquiv.prodAssoc K S U S)).trans
      (LinearEquiv.prodAssoc K U S (U × S)).symm)

private theorem matchingReorder_apply (p : U × (U × S) × S) :
    matchingReorder K U S p = ((p.1, p.2.1.2), (p.2.1.1, p.2.2)) :=
  (rfl)

variable [FiniteDimensional K U] [FiniteDimensional K S]

/-- The core of the matching map has determinant one: on the coordinates in `U` it is a shear,
and on those in `S` it is block triangular with diagonal blocks `-1` and `-1`. -/
private theorem det_matchingCore : LinearMap.det (matchingCore K U S) = 1 := by
  have hconj := LinearMap.det_conj ((Module.End.blockTriangular LinearMap.id LinearMap.id
      (-LinearMap.id)).prodMap ((-fst K S S).prod (fst K S S - snd K S S)))
    (LinearEquiv.prodProdProdComm K U S U S).symm
  rw [LinearEquiv.symm_symm] at hconj
  rw [matchingCore, hconj, LinearMap.det_prodMap, Module.End.det_blockTriangular, LinearMap.det_id,
    one_mul, one_mul, LinearMap.det_eq_det_mul_det_of_fst_apply_inr (by simp)]
  have h₁ : fst K S S ∘ₗ (-fst K S S).prod (fst K S S - snd K S S) ∘ₗ inl K S S =
      (-1 : K) • LinearMap.id := LinearMap.ext fun s ↦ by simp
  have h₂ : snd K S S ∘ₗ (-fst K S S).prod (fst K S S - snd K S S) ∘ₗ inr K S S =
      (-1 : K) • LinearMap.id := LinearMap.ext fun s ↦ by simp
  rw [h₁, h₂, LinearMap.det_smul, LinearMap.det_id, mul_one, ← mul_pow, neg_one_mul, neg_neg,
    one_pow]

/-- **The sign of the reordering.** Exchanging the blocks `u'` and `s'` in
`(u, ((u', s'), s)) ↦ ((u, s'), (u', s))` multiplies the orientation `a ∧ (a' ∧ c') ∧ c` by
`(-1) ^ (dim U * dim S)`. -/
private theorem detLineCongr_matchingReorder (a a' : TauCeti.detLine K U)
    (c c' : TauCeti.detLine K S) :
    (matchingReorder K U S).detLineCongr (detLineProdEquiv K U ((U × S) × S)
        (a ⊗ₜ detLineProdEquiv K (U × S) S (detLineProdEquiv K U S (a' ⊗ₜ c') ⊗ₜ c))) =
      (-1 : K) ^ (finrank K U * finrank K S) • detLineProdEquiv K (U × S) (U × S)
        (detLineProdEquiv K U S (a ⊗ₜ c') ⊗ₜ detLineProdEquiv K U S (a' ⊗ₜ c)) := by
  -- Exchange `u'` and `s'`.
  have h₁ : ((LinearEquiv.refl K U).prodCongr
      ((LinearEquiv.prodComm K U S).prodCongr (LinearEquiv.refl K S))).detLineCongr
        (detLineProdEquiv K U ((U × S) × S)
          (a ⊗ₜ detLineProdEquiv K (U × S) S (detLineProdEquiv K U S (a' ⊗ₜ c') ⊗ₜ c))) =
      (-1 : K) ^ (finrank K U * finrank K S) • detLineProdEquiv K U ((S × U) × S)
        (a ⊗ₜ detLineProdEquiv K (S × U) S (detLineProdEquiv K S U (c' ⊗ₜ a') ⊗ₜ c)) := by
    rw [detLineCongr_prodCongr_detLineProdEquiv, congr_tmul, LinearEquiv.detLineCongr_refl,
      LinearEquiv.refl_apply, detLineCongr_prodCongr_detLineProdEquiv, congr_tmul,
      LinearEquiv.detLineCongr_refl, LinearEquiv.refl_apply,
      detLineCongr_prodComm_detLineProdEquiv, comm_tmul, ← smul_tmul', map_smul, tmul_smul,
      map_smul]
  -- Reassociate `((s', u'), s)` to `(s', (u', s))`.
  have h₂ := detLineCongr_prodAssoc_detLineProdEquiv (K := K) (U := S) (V := U) (W := S)
    ((c' ⊗ₜ a') ⊗ₜ c)
  simp only [rTensor_tmul, lTensor_tmul, assoc_tmul, LinearEquiv.coe_toLinearMap] at h₂
  -- Reassociate `(u, (s', y))` to `((u, s'), y)`.
  have h₃ := detLineCongr_prodAssoc_detLineProdEquiv (K := K) (U := U) (V := S) (W := U × S)
    ((a ⊗ₜ c') ⊗ₜ detLineProdEquiv K U S (a' ⊗ₜ c))
  simp only [rTensor_tmul, lTensor_tmul, assoc_tmul, LinearEquiv.coe_toLinearMap] at h₃
  rw [matchingReorder, LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply, h₁,
    LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply, map_smul, map_smul,
    detLineCongr_prodCongr_detLineProdEquiv, congr_tmul, LinearEquiv.detLineCongr_refl,
    LinearEquiv.refl_apply, h₂, ← h₃, ← LinearEquiv.detLineCongr_symm,
    LinearEquiv.symm_apply_apply]

variable [FiniteDimensional K V]

/-- **The determinant of the matching map.** Let `(u, s) ↦ i u + j s` be bijective, and let `x` be
the orientation of `V` given by the splitting, the image of `a ∧ c` for `a ∈ det U` and
`c ∈ det S`. Then the matching map `(u, v, s) ↦ (i u - v, v - j s)` sends `a ∧ x ∧ c`, in the order
`U`, `V`, `S`, to `(-1) ^ (dim U * dim S)` times `x ∧ x`. -/
theorem detLineMap_matchingMap_detLineProdEquiv_tmul {i : U →ₗ[K] V} {j : S →ₗ[K] V}
    (hij : Function.Bijective (i.coprod j)) (h : finrank K (U × V × S) = finrank K (V × V))
    (a : TauCeti.detLine K U) (c : TauCeti.detLine K S) :
    (matchingMap i j).detLineMap h (detLineProdEquiv K U (V × S) (a ⊗ₜ detLineProdEquiv K V S
        ((LinearEquiv.ofBijective _ hij).detLineCongr (detLineProdEquiv K U S (a ⊗ₜ c)) ⊗ₜ
          c))) =
      (-1 : K) ^ (finrank K U * finrank K S) • detLineProdEquiv K V V
        ((LinearEquiv.ofBijective _ hij).detLineCongr (detLineProdEquiv K U S (a ⊗ₜ c)) ⊗ₜ
          (LinearEquiv.ofBijective _ hij).detLineCongr (detLineProdEquiv K U S (a ⊗ₜ c))) := by
  set e := LinearEquiv.ofBijective _ hij
  set w := detLineProdEquiv K U S (a ⊗ₜ c)
  -- Read the middle factor `v` through the splitting.
  let Φ : (U × V × S) ≃ₗ[K] (U × (U × S) × S) :=
    (LinearEquiv.refl K U).prodCongr (e.symm.prodCongr (LinearEquiv.refl K S))
  have he : ∀ p : U × S, e p = i p.1 + j p.2 := fun p ↦ by simp [e]
  have hL : matchingMap i j = (e.prodCongr e).toLinearMap ∘ₗ matchingCore K U S ∘ₗ
      (matchingReorder K U S).toLinearMap ∘ₗ Φ.toLinearMap := by
    refine LinearMap.ext fun ⟨u, v, s⟩ ↦ ?_
    -- Write `v` through the splitting.
    obtain ⟨q, rfl⟩ := e.surjective v
    simp only [matchingMap_apply, coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Φ, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
      matchingReorder_apply, matchingCore_apply]
    simp only [he, map_sub, map_neg]
    ext <;> simp only <;> abel
  have hΦ : Φ.detLineCongr (detLineProdEquiv K U (V × S)
      (a ⊗ₜ detLineProdEquiv K V S (e.detLineCongr w ⊗ₜ c))) =
      detLineProdEquiv K U ((U × S) × S) (a ⊗ₜ detLineProdEquiv K (U × S) S (w ⊗ₜ c)) := by
    rw [detLineCongr_prodCongr_detLineProdEquiv, congr_tmul, LinearEquiv.detLineCongr_refl,
      LinearEquiv.refl_apply, detLineCongr_prodCongr_detLineProdEquiv, congr_tmul,
      LinearEquiv.detLineCongr_refl, LinearEquiv.refl_apply, ← LinearEquiv.detLineCongr_symm,
      LinearEquiv.symm_apply_apply]
  have hΦr := Φ.finrank_eq
  have hQ := (matchingReorder K U S).finrank_eq
  have hE := (e.prodCongr e).finrank_eq
  rw [hL, detLineMap_comp _ _ hE (hΦr.trans hQ), detLineMap_comp _ _ rfl (hΦr.trans hQ),
    detLineMap_comp _ _ hQ hΦr]
  simp only [coe_comp, Function.comp_apply, LinearEquiv.detLineMap_toLinearMap,
    LinearEquiv.coe_toLinearMap, detLineMap_apply_eq_det_smul, det_matchingCore, one_smul]
  rw [hΦ, detLineCongr_matchingReorder, map_smul, detLineCongr_prodCongr_detLineProdEquiv,
    congr_tmul]

/-- **The determinant of the matching map in even dimension.** When `V` has even dimension, the
matching map of a splitting `U ⊕ S = V` sends `a ∧ x ∧ c` to `(-1) ^ dim U` times `x ∧ x`. -/
theorem detLineMap_matchingMap_detLineProdEquiv_tmul_of_even {i : U →ₗ[K] V} {j : S →ₗ[K] V}
    (hij : Function.Bijective (i.coprod j)) (hV : Even (finrank K V))
    (h : finrank K (U × V × S) = finrank K (V × V)) (a : TauCeti.detLine K U)
    (c : TauCeti.detLine K S) :
    (matchingMap i j).detLineMap h (detLineProdEquiv K U (V × S) (a ⊗ₜ detLineProdEquiv K V S
        ((LinearEquiv.ofBijective _ hij).detLineCongr (detLineProdEquiv K U S (a ⊗ₜ c)) ⊗ₜ
          c))) =
      (-1 : K) ^ finrank K U • detLineProdEquiv K V V
        ((LinearEquiv.ofBijective _ hij).detLineCongr (detLineProdEquiv K U S (a ⊗ₜ c)) ⊗ₜ
          (LinearEquiv.ofBijective _ hij).detLineCongr (detLineProdEquiv K U S (a ⊗ₜ c))) := by
  rw [detLineMap_matchingMap_detLineProdEquiv_tmul hij h]
  congr 1
  -- `dim U + dim S = dim V` is even, so `dim U * dim S` and `dim U` have the same parity.
  have hdim : finrank K U + finrank K S = finrank K V := by
    rw [← finrank_prod, (LinearEquiv.ofBijective _ hij).finrank_eq]
  rw [← hdim, Nat.even_add] at hV
  rcases Nat.even_or_odd (finrank K U) with hU | hU
  · rw [(hU.mul_right _).neg_one_pow, hU.neg_one_pow]
  · rw [(hU.mul (Nat.not_even_iff_odd.1 fun hS ↦ Nat.not_even_iff_odd.2 hU (hV.2 hS))).neg_one_pow,
      hU.neg_one_pow]

end Field

end LinearMap

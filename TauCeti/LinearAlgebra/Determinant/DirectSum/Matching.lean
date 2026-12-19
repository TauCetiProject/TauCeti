/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum
public import TauCeti.LinearAlgebra.Orientation.Matching
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Prod.Shear

/-!
# The matching map of a splitting and its determinant

Let `i : U → V` and `j : S → V` be linear maps. The **matching map** of `i` and `j` is

`U × V × S → V × V`, `(u, v, s) ↦ (i u - v, v - j s)`

(`LinearMap.matchingMap`, from `TauCeti.LinearAlgebra.Orientation.Matching`). It is bijective
exactly when `(u, s) ↦ i u + j s` is (`LinearMap.bijective_matchingMap_iff`), that is, when `V`
splits as `i(U) ⊕ j(S)`, and this file computes the map it induces on determinant lines. For
`a ∈ det U`, `x ∈ det V` and `c ∈ det S`, let `y = (i + j)_*(a ∧ c)`. Then the matching map sends
`a ∧ x ∧ c`, in the order `U`, `V`, `S`, to `(-1) ^ (dim U * dim S)` times `y ∧ x`
(`LinearMap.detLineMap_matchingMap_detLineProdEquiv_tmul`). Both sides vanish when the matching
map is not bijective. When `V` has even dimension, as the tangent space of a symplectic manifold
does, `dim S ≡ dim U` modulo two and the sign is `(-1) ^ dim U`
(`LinearMap.detLineMap_matchingMap_detLineProdEquiv_tmul_of_even`). In particular, when `V` is
oriented by the splitting, `x = y`, the matching map sends `a ∧ x ∧ c` to `(-1) ^ dim U` times
`x ∧ x`. This refines the orientation sign of `Orientation.linearMapSign_matchingMap`, stated
over linearly ordered fields, to an identity of determinant lines over any field.

In the bijective case both sides are linear in `a`, `x` and `c`, and the determinant lines have
dimension one, so it suffices to take `x = y`. The proof then writes `(u, v, s)` as
`(u, (u', s'), s)` through the splitting. Reordering to `((u, s'), (u', s))` exchanges the
blocks `u'` and `s'`, which costs `(-1) ^ (dim U * dim S)`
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

## Main results

* `LinearMap.detLineMap_matchingMap_detLineProdEquiv_tmul`: the matching map sends `a ∧ x ∧ c` to
  `(-1) ^ (dim U * dim S)` times `(i + j)_*(a ∧ c) ∧ x`.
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
    matchingReorder K U S p = ((p.1, p.2.1.2), (p.2.1.1, p.2.2)) := by
  simp [matchingReorder]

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
  -- Reassociate `((s', u'), s)` to `(s', (u', s))`.
  have h₁ := detLineCongr_prodAssoc_detLineProdEquiv (K := K) (U := S) (V := U) (W := S)
    ((c' ⊗ₜ a') ⊗ₜ c)
  -- Reassociate `(u, (s', y))` back to `((u, s'), y)`.
  have h₂ : (LinearEquiv.prodAssoc K U S (U × S)).symm.detLineCongr
      (detLineProdEquiv K U (S × U × S)
        (a ⊗ₜ detLineProdEquiv K S (U × S) (c' ⊗ₜ detLineProdEquiv K U S (a' ⊗ₜ c)))) =
      detLineProdEquiv K (U × S) (U × S)
        (detLineProdEquiv K U S (a ⊗ₜ c') ⊗ₜ detLineProdEquiv K U S (a' ⊗ₜ c)) := by
    rw [← LinearEquiv.detLineCongr_symm, LinearEquiv.symm_apply_eq]
    simpa only [rTensor_tmul, lTensor_tmul, assoc_tmul, LinearEquiv.coe_toLinearMap] using
      (detLineCongr_prodAssoc_detLineProdEquiv (K := K) (U := U) (V := S) (W := U × S)
        ((a ⊗ₜ c') ⊗ₜ detLineProdEquiv K U S (a' ⊗ₜ c))).symm
  simp only [rTensor_tmul, lTensor_tmul, assoc_tmul, LinearEquiv.coe_toLinearMap] at h₁
  -- Exchange `u'` and `s'`, which costs the sign, then apply the two reassociations.
  simp only [matchingReorder, LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply,
    detLineCongr_prodCongr_detLineProdEquiv, congr_tmul, LinearEquiv.detLineCongr_refl,
    LinearEquiv.refl_apply, detLineCongr_prodComm_detLineProdEquiv, comm_tmul, ← smul_tmul',
    tmul_smul, map_smul, h₁, h₂]

/-- A map of determinant lines induced by a map that is not bijective is zero: between lines, a
nonzero map is bijective, and then so is the map it is induced by
(`LinearMap.detLineMap_bijective_iff`). -/
private theorem detLineMap_eq_zero_of_not_bijective {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
    {f : X →ₗ[K] Y} (h : finrank K X = finrank K Y) (hf : ¬ Function.Bijective f) :
    f.detLineMap h = 0 := by
  by_contra hne
  have hX := TauCeti.finrank_detLine K X
  have hY := TauCeti.finrank_detLine K Y
  have : FiniteDimensional K (TauCeti.detLine K X) := Module.finite_of_finrank_eq_succ hX
  have : FiniteDimensional K (TauCeti.detLine K Y) := Module.finite_of_finrank_eq_succ hY
  have hs := surjective_of_ne_zero_of_finrank_eq_one hY hne
  exact hf ((detLineMap_bijective_iff f h).1
    ⟨(injective_iff_surjective_of_finrank_eq_finrank (hX.trans hY.symm)).2 hs, hs⟩)

variable [FiniteDimensional K V]

/-- The matching map of a splitting, with `V` oriented by the splitting: it sends `a ∧ x ∧ c` to
`(-1) ^ (dim U * dim S)` times `x ∧ x`, for `x` the image of `a ∧ c`. -/
private theorem detLineMap_matchingMap_splitting {i : U →ₗ[K] V} {j : S →ₗ[K] V}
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
    simp only [Φ, detLineCongr_prodCongr_detLineProdEquiv, congr_tmul,
      LinearEquiv.detLineCongr_refl, LinearEquiv.refl_apply, ← LinearEquiv.detLineCongr_symm,
      LinearEquiv.symm_apply_apply]
  have hΦr := Φ.finrank_eq
  have hQ := (matchingReorder K U S).finrank_eq
  have hE := (e.prodCongr e).finrank_eq
  rw [hL, detLineMap_comp _ _ hE (hΦr.trans hQ), detLineMap_comp _ _ rfl (hΦr.trans hQ),
    detLineMap_comp _ _ hQ hΦr]
  simp only [coe_comp, Function.comp_apply, LinearEquiv.detLineMap_toLinearMap,
    LinearEquiv.coe_toLinearMap, detLineMap_apply_eq_det_smul, det_matchingCore, one_smul, hΦ,
    w, detLineCongr_matchingReorder, map_smul, detLineCongr_prodCongr_detLineProdEquiv,
    congr_tmul]

/-- **The determinant of the matching map.** For linear maps `i : U → V` and `j : S → V` and
`a ∈ det U`, `x ∈ det V` and `c ∈ det S`, the matching map `(u, v, s) ↦ (i u - v, v - j s)` sends
`a ∧ x ∧ c`, in the order `U`, `V`, `S`, to `(-1) ^ (dim U * dim S)` times `y ∧ x`, where `y` is
the image of `a ∧ c` under `(u, s) ↦ i u + j s`. Both sides vanish when this map is not bijective
(`LinearMap.bijective_matchingMap_iff`). When `x` is the orientation `y` of `V` given by a
splitting, the right side is `(-1) ^ (dim U * dim S)` times `x ∧ x`. -/
theorem detLineMap_matchingMap_detLineProdEquiv_tmul (i : U →ₗ[K] V) (j : S →ₗ[K] V)
    (hUS : finrank K (U × S) = finrank K V) (h : finrank K (U × V × S) = finrank K (V × V))
    (a : TauCeti.detLine K U) (x : TauCeti.detLine K V) (c : TauCeti.detLine K S) :
    (matchingMap i j).detLineMap h
        (detLineProdEquiv K U (V × S) (a ⊗ₜ detLineProdEquiv K V S (x ⊗ₜ c))) =
      (-1 : K) ^ (finrank K U * finrank K S) • detLineProdEquiv K V V
        ((i.coprod j).detLineMap hUS (detLineProdEquiv K U S (a ⊗ₜ c)) ⊗ₜ x) := by
  by_cases hij : Function.Bijective (i.coprod j)
  · have hy : (i.coprod j).detLineMap hUS =
        (LinearEquiv.ofBijective _ hij).detLineCongr.toLinearMap := by
      rw [← LinearEquiv.detLineMap_toLinearMap _ hUS]
      congr 1
    -- Write `a`, `c` and `x` as multiples of `a₀`, `c₀` and the image of `a₀ ∧ c₀`.
    obtain ⟨α, rfl⟩ := (Module.finBasis K U).exists_smul_ιMulti_eq a
    obtain ⟨γ, rfl⟩ := (Module.finBasis K S).exists_smul_ιMulti_eq c
    obtain ⟨y, rfl⟩ := (LinearEquiv.ofBijective _ hij).detLineCongr.surjective x
    obtain ⟨r, rfl⟩ := exists_eq_smul_detLineShortExactEquiv LinearMap.inl_injective
      Function.Exact.inl_snd LinearMap.snd_surjective y
    simp only [← detLineProdEquiv_def, hy, LinearEquiv.coe_toLinearMap, ← smul_tmul', tmul_smul,
      map_smul, detLineMap_matchingMap_splitting hij h, smul_smul]
    congr 1
    ring
  · simp [detLineMap_eq_zero_of_not_bijective h (mt (bijective_matchingMap_iff i j).1 hij),
      detLineMap_eq_zero_of_not_bijective hUS hij]

/-- **The determinant of the matching map in even dimension.** When `V` has even dimension
`dim U + dim S`, the matching map sends `a ∧ x ∧ c` to `(-1) ^ dim U` times `y ∧ x`, where `y` is
the image of `a ∧ c` under `(u, s) ↦ i u + j s`. -/
theorem detLineMap_matchingMap_detLineProdEquiv_tmul_of_even (i : U →ₗ[K] V) (j : S →ₗ[K] V)
    (hUS : finrank K (U × S) = finrank K V) (h : finrank K (U × V × S) = finrank K (V × V))
    (hV : Even (finrank K V)) (a : TauCeti.detLine K U) (x : TauCeti.detLine K V)
    (c : TauCeti.detLine K S) :
    (matchingMap i j).detLineMap h
        (detLineProdEquiv K U (V × S) (a ⊗ₜ detLineProdEquiv K V S (x ⊗ₜ c))) =
      (-1 : K) ^ finrank K U • detLineProdEquiv K V V
        ((i.coprod j).detLineMap hUS (detLineProdEquiv K U S (a ⊗ₜ c)) ⊗ₜ x) := by
  rw [detLineMap_matchingMap_detLineProdEquiv_tmul i j hUS h]
  congr 1
  -- `dim U + dim S = dim V` is even, so `dim U * dim S` and `dim U` have the same parity.
  rw [← hUS, finrank_prod, Nat.even_add] at hV
  rcases Nat.even_or_odd (finrank K U) with hU | hU
  · rw [(hU.mul_right _).neg_one_pow, hU.neg_one_pow]
  · rw [(hU.mul (Nat.not_even_iff_odd.1 fun hS ↦ Nat.not_even_iff_odd.2 hU (hV.2 hS))).neg_one_pow,
      hU.neg_one_pow]

end Field

end LinearMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.FiberProduct
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Prod

/-!
# Orientations of the unstable flowout of a chain at a trajectory face

This file proves the linear algebra identifying the sign of a Morse–Bott trajectory correspondence
with an outward-first boundary orientation.

Let `C` and `D` be critical submanifolds of a Morse–Bott function, with negative normal bundles of
ranks `λ_C` and `λ_D`. At a point of the unstable manifold of `C` its tangent space is
`V × T`, the negative normal fibre `V` of `C` followed by the tangent space `T` of `C` (fibre
first). At a point of a trajectory from `C` to `D`, a *comparison map* `A : V × T → L × N` onto
the flow line `L` and the negative normal fibre `N` of `D` has the tangent space `M = ker A` of the
space `𝓜(C, D)` of trajectories as kernel, and `M` is oriented by `[V][T] = [M][L][N]`, subspace
first. The source map of `𝓜(C, D)` is the projection `M → T`. A chain `σ` on `C`, with tangent
space `S` and differential `δ : S → T`, transverse to the source map, gives the trajectory-first
fibre product `Q = M ×_T S` (`Orientation.fiberProduct`), oriented by `[M][S] = ± [Q][T]`.

The *unstable flowout* of `σ` is the union of the unstable fibres over `σ`, with tangent space
`Z = V × S`, oriented fibre first by `[V][S]`. Its comparison map is `A ∘ (id × δ)`, and its
kernel is identified with `Q` (`LinearMap.fiberProductEquivKerCompProdMap`): a vector `(v, w)` of
`Z` lies in it exactly when `(v, δ w)` is tangent to `𝓜(C, D)`, and it then corresponds to the
pair of `(v, δ w)` and `w`. The comparison map is onto by transversality
(`LinearMap.surjective_comp_prodMap_of_surjective_coprod`). So `Z` is oriented a second way, as
`0 → Q → Z → L × N → 0`. The two orientations differ by `(-1) ^ ((dim L + dim N) (dim S + dim T))`
(`Orientation.shortExact_map_fiberProduct`).

Near the end of the flowout at `D`, the flow line is the outward direction and the face is the
fibre product `Q` with the negative normal fibre of `D` attached, so the outward-first orientation
of the face, read fibre first, is `[L][N][Q]`, with the quotient `L × N` placed before `Q`. In
this order the sign is `(-1) ^ ((dim L + dim N) · dim M)`
(`Orientation.neg_one_pow_smul_shortExact_map_fiberProduct`). For a one-dimensional flow line and
`dim N = λ_D` this is `(-1) ^ ((λ_D + 1) m_CD)`, with `m_CD = dim 𝓜(C, D)`: the sign `(-1) ^ g_CD`
of the trajectory correspondence of the Morse–Bott complex, which depends neither on the dimension
of `σ` nor on that of `C`.

## Main definitions

* `LinearMap.fiberProductEquivKerCompProdMap`: the fibre product `ker A ×_T S` of the source map
  and `δ` is the kernel of `A ∘ (id × δ)`.

## Main results

* `LinearMap.surjective_comp_prodMap_of_surjective_coprod`: transversality makes the comparison
  map of the flowout onto.
* `Orientation.shortExact_map_fiberProduct`: the orientation of the flowout through its comparison
  map, subspace first, is `(-1) ^ ((dim L + dim N) (dim S + dim T))` times the fibre-first product
  orientation.
* `Orientation.neg_one_pow_smul_shortExact_map_fiberProduct`: with the quotient placed first, the
  sign is `(-1) ^ ((dim L + dim N) · dim M)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (the Morse–Bott complex, its trajectory
  correspondences and fibre products over critical submanifolds).
-/

public section
noncomputable section

open Module LinearMap

variable {K V T S L N : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T] [AddCommGroup S] [Module K S]
  [AddCommGroup L] [Module K L] [AddCommGroup N] [Module K N]

namespace LinearMap

variable (A : V × T →ₗ[K] L × N) (δ : S →ₗ[K] T)

/-- A point `(ξ, w)` of the fibre product of the source map `ker A → T` and `δ` has
`ξ.2 = δ w`. -/
private theorem snd_coe_fst_eq (x : ker ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ))) :
    (x.val.1 : V × T).2 = δ x.val.2 := by
  simpa [-map_coe_ker, add_neg_eq_zero] using mem_ker.1 x.property

/-- The fibre product `ker A ×_T S` of the source map `ker A → T`, the projection to the second
factor, and of `δ : S → T` is the kernel of `A ∘ (id × δ) : V × S → L × N`. A pair of `ξ ∈ ker A`
and `w ∈ S` with `ξ.2 = δ w` corresponds to `(ξ.1, w)`, and `(v, w)` to the pair of `(v, δ w)` and
`w`. -/
def fiberProductEquivKerCompProdMap :
    ker ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ)) ≃ₗ[K]
      ker (A ∘ₗ (LinearMap.id : V →ₗ[K] V).prodMap δ) where
  toFun x := ⟨(x.val.1.val.1, x.val.2), by
    rw [mem_ker, comp_apply, prodMap_apply, id_apply, ← snd_coe_fst_eq A δ x]
    exact mem_ker.1 x.val.1.property⟩
  invFun z := ⟨(⟨(z.val.1, δ z.val.2), mem_ker.2 (mem_ker.1 z.property)⟩, z.val.2), by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (snd_coe_fst_eq A δ x).symm)) rfl)
  right_inv _ := rfl

/-- The point of `V × S` corresponding to `(ξ, w)` is `(ξ.1, w)`. -/
@[simp]
theorem fiberProductEquivKerCompProdMap_apply
    (x : ker ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ))) :
    (fiberProductEquivKerCompProdMap A δ x : V × S) = ((x.val.1 : V × T).1, x.val.2) :=
  (rfl)

/-- The `ker A`-component of the pair corresponding to `(v, w)` is `(v, δ w)`. -/
@[simp]
theorem fiberProductEquivKerCompProdMap_symm_apply_fst
    (z : ker (A ∘ₗ (LinearMap.id : V →ₗ[K] V).prodMap δ)) :
    (((fiberProductEquivKerCompProdMap A δ).symm z : ker A × S).1 : V × T) =
      ((z : V × S).1, δ (z : V × S).2) :=
  (rfl)

/-- The `S`-component of the pair corresponding to `(v, w)` is `w`. -/
@[simp]
theorem fiberProductEquivKerCompProdMap_symm_apply_snd
    (z : ker (A ∘ₗ (LinearMap.id : V →ₗ[K] V).prodMap δ)) :
    ((fiberProductEquivKerCompProdMap A δ).symm z : ker A × S).2 = (z : V × S).2 :=
  (rfl)

variable {A δ}

/-- If `A : V × T → L × N` is onto and the source map `ker A → T` is transverse to `δ : S → T`,
then `A ∘ (id × δ) : V × S → L × N` is onto. -/
theorem surjective_comp_prodMap_of_surjective_coprod (hA : Function.Surjective A)
    (h : Function.Surjective ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ))) :
    Function.Surjective (A ∘ₗ (LinearMap.id : V →ₗ[K] V).prodMap δ) := by
  intro y
  obtain ⟨⟨v, t⟩, rfl⟩ := hA y
  -- Correct `(v, t)` by a vector `ξ` of `ker A` whose second component differs from `t` by a
  -- vector `-δ w` of the image of `δ`.
  obtain ⟨⟨ξ, w⟩, hξ⟩ := h t
  refine ⟨(v - (ξ : V × T).1, -w), ?_⟩
  have h₂ : δ (-w) = t - (ξ : V × T).2 := by
    rw [← hξ]
    simp
  have hpair : ((v - (ξ : V × T).1, δ (-w)) : V × T) = (v, t) - ξ := by
    rw [h₂]
    rfl
  rw [comp_apply, prodMap_apply, id_apply, hpair, map_sub, mem_ker.1 ξ.property, sub_zero]

end LinearMap

namespace Orientation

/-! ### The graph of `δ` in `(V × T) × S` -/

section Graph

variable (δ : S →ₗ[K] T)

/-- The embedding `(v, w) ↦ ((v, δ w), w)` of `V × S` into `(V × T) × S`. -/
private abbrev graphIncl : V × S →ₗ[K] (V × T) × S :=
  ((LinearMap.id : V →ₗ[K] V).prodMap δ).prod (snd K V S)

/-- The map `((v, t), w) ↦ t - δ w`, whose kernel is the image of `graphIncl`. -/
private abbrev graphQuot : (V × T) × S →ₗ[K] T :=
  snd K V T ∘ₗ fst K (V × T) S - δ ∘ₗ snd K (V × T) S

private theorem injective_graphIncl : Function.Injective (graphIncl (V := V) δ) := by
  intro x y h
  have h₁ := congrArg (fun p ↦ p.1.1) h
  have h₂ := congrArg Prod.snd h
  simp only [LinearMap.prod_apply, Function.prod, prodMap_apply, id_apply, snd_apply] at h₁ h₂
  exact Prod.ext h₁ h₂

private theorem exact_graphIncl_graphQuot :
    Function.Exact (graphIncl (V := V) δ) (graphQuot δ) := by
  rintro ⟨⟨v, t⟩, w⟩
  constructor
  · intro h0
    have ht : t = δ w := by simpa [sub_eq_zero] using h0
    exact ⟨(v, w), by simp [ht]⟩
  · rintro ⟨⟨v', w'⟩, hy⟩
    rw [← hy]
    simp

private theorem surjective_graphQuot : Function.Surjective (graphQuot (V := V) δ) :=
  fun t ↦ ⟨((0, t), 0), by simp⟩

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] [FiniteDimensional K T]
  [FiniteDimensional K S]

/-- The shear `((v, t), w) ↦ ((v, t + δ w), w)` of `(V × T) × S`, conjugate to a lower triangular
shear of `S × (V × T)` by the exchange of the factors. -/
private abbrev graphShear : ((V × T) × S) ≃ₗ[K] ((V × T) × S) :=
  (LinearEquiv.prodComm K (V × T) S).trans
    (((LinearEquiv.refl K S).skewProd (LinearEquiv.refl K (V × T)) (inr K V T ∘ₗ δ)).trans
      (LinearEquiv.prodComm K S (V × T)))

/-- The shear preserves every orientation. -/
private theorem map_graphShear {ι : Type*} [Fintype ι] (o : Orientation K ((V × T) × S) ι)
    (h : Fintype.card ι = finrank K ((V × T) × S)) : map ι (graphShear δ) o = o := by
  have hcomm : (LinearEquiv.prodComm K (V × T) S).trans (LinearEquiv.prodComm K S (V × T)) =
      LinearEquiv.refl K _ :=
    LinearEquiv.ext fun _ ↦ rfl
  rw [map_trans, map_trans, map_skewProd_refl _ _ (by
    rw [h, finrank_prod, finrank_prod, finrank_prod, finrank_prod]
    omega), ← map_trans, hcomm, map_refl, Equiv.refl_apply]

variable {v c s : ℕ}

/-- **The fibre product with a projection.** The orientation of `(V × T) × S` induced, subspace
first, by `[V][S]` on the image of `(v, w) ↦ ((v, δ w), w)` and `[T]` on the quotient
`((v, t), w) ↦ t - δ w` is `(-1) ^ (dim S · dim T)` times the product orientation `[V][T][S]`. -/
private theorem shortExact_graphIncl (oV : Orientation K V (Fin v))
    (oS : Orientation K S (Fin s)) (oT : Orientation K T (Fin c)) (hv : finrank K V = v)
    (hs : finrank K S = s) (hc : finrank K T = c) :
    shortExact (injective_graphIncl δ) (exact_graphIncl_graphQuot δ) (surjective_graphQuot δ)
        (prod oV oS hv hs) oT (by rw [finrank_prod, hv, hs]) hc =
      (-1 : Kˣ) ^ (s * c) • reindex K ((V × T) × S) (finCongr (add_right_comm v c s))
        (prod (prod oV oT hv hc) oS (by rw [finrank_prod, hv, hc]) hs) := by
  -- The shear carries the split sequence `V × S → (V × T) × S → T`, with maps
  -- `(v, w) ↦ ((v, 0), w)` and `((v, t), w) ↦ t`, to the graph sequence.
  have E := map_shortExact (injective_prodMap inl_injective Function.injective_id)
    (Function.Exact.inl_snd.prodMap_id_comp_fst (Z := S))
    (surjective_comp snd_surjective fst_surjective) (by rw [finrank_prod, hv, hs]) hc
    (injective_graphIncl δ) (exact_graphIncl_graphQuot δ) (surjective_graphQuot δ)
    (LinearEquiv.refl K (V × S)) (graphShear δ) (LinearEquiv.refl K T)
    (by ext <;> simp) (by ext <;> simp) (prod oV oS hv hs) oT
  rw [map_graphShear δ _ (by rw [Fintype.card_fin, finrank_prod, finrank_prod, hv, hc, hs]; omega)]
    at E
  simp only [map_refl, Equiv.refl_apply] at E
  rw [← E, shortExact_prodMap_id inl_injective Function.Exact.inl_snd snd_surjective oV oS oT hv
    hs hc, shortExact_inl_snd]

end Graph

/-! ### The orientation of the flowout -/

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] [FiniteDimensional K T]
  [FiniteDimensional K S] [FiniteDimensional K L] [FiniteDimensional K N]

variable {A : V × T →ₗ[K] L × N} {δ : S →ₗ[K] T} {v c s l n m q : ℕ}

/-- **The flowout of a chain at a trajectory face.** Let `A : V × T → L × N` be onto, with kernel
oriented by `[V][T] = [ker A][L][N]`, subspace first, and let `δ : S → T` be transverse to the
source map `ker A → T`, the projection to the second factor. Orient the fibre product
`Q = ker A ×_T S` by `Orientation.fiberProduct` and carry it to the kernel of
`A ∘ (id × δ) : V × S → L × N` (`LinearMap.fiberProductEquivKerCompProdMap`). Then the orientation
of `V × S` induced by `[Q]` and `[L][N]`, subspace first, is `(-1) ^ ((dim L + dim N) (dim S +
dim T))` times the fibre-first product orientation `[V][S]`. -/
theorem shortExact_map_fiberProduct (hA : Function.Surjective A)
    (h : Function.Surjective ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ)))
    (oV : Orientation K V (Fin v)) (oT : Orientation K T (Fin c)) (oS : Orientation K S (Fin s))
    (oL : Orientation K L (Fin l)) (oN : Orientation K N (Fin n))
    (oM : Orientation K (ker A) (Fin m)) (hv : finrank K V = v) (hc : finrank K T = c)
    (hs : finrank K S = s) (hl : finrank K L = l) (hn : finrank K N = n)
    (hm : finrank K (ker A) = m) (hvc : v + c = m + (l + n)) (hq : q + c = m + s)
    (hM : shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA oM
        (prod oL oN hl hn) hm (by rw [finrank_prod, hl, hn]) =
      reindex K (V × T) (finCongr hvc) (prod oV oT hv hc)) :
    shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp_prodMap_of_surjective_coprod hA h)
        (map (Fin q) (fiberProductEquivKerCompProdMap A δ) (fiberProduct h oM oS oT hm hs hc hq))
        (prod oL oN hl hn)
        ((fiberProductEquivKerCompProdMap A δ).finrank_eq.symm.trans (by
          have := finrank_ker_coprod_neg_add h
          omega))
        (by rw [finrank_prod, hl, hn]) =
      (-1 : Kˣ) ^ ((l + n) * (s + c)) •
        reindex K (V × S) (finCongr (by omega)) (prod oV oS hv hs) := by
  have hQ : finrank K (ker ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ))) = q := by
    have := finrank_ker_coprod_neg_add h
    omega
  have hln : finrank K (L × N) = l + n := by rw [finrank_prod, hl, hn]
  have hvs : finrank K (V × S) = q + (l + n) := by rw [finrank_prod, hv, hs]; omega
  -- The fibre product `Q` is cut out of `(V × T) × S` in two orders: first by `A` on `V × T`,
  -- giving `ker A × S`, then by the condition `t = δ w`; or first by `t = δ w`, giving `V × S`,
  -- then by `A`. The exchange of the two quotients `L × N` and `T` costs `(-1) ^ ((l + n) c)`.
  have E := map_shortExact_shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _) h
    (injective_prodMap (Submodule.injective_subtype _) Function.injective_id)
    ((exact_subtype_ker_map A).prodMap_id_comp_fst (Z := S))
    (surjective_comp hA fst_surjective) (h₁ := graphQuot δ) (by ext <;> simp)
    (Submodule.injective_subtype _) (exact_subtype_ker_map _)
    (surjective_comp_prodMap_of_surjective_coprod hA h) (injective_graphIncl δ)
    (exact_graphIncl_graphQuot δ) (surjective_graphQuot δ) (h₂ := A ∘ₗ fst K (V × T) S)
    (by ext <;> simp) (fiberProductEquivKerCompProdMap A δ) (LinearEquiv.refl K _)
    (fun x ↦ Prod.ext (Prod.ext rfl (snd_coe_fst_eq A δ x).symm) rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fiberProduct h oM oS oT hm hs hc hq) (prod oL oN hl hn) oT hQ
    hln hc (by rw [finrank_prod, hm, hs]; omega) hvs
  -- In the first order, `[ker A × S] = ± [Q][T]` is the fibre product convention, and
  -- `[(V × T) × S] = ± [ker A × S][L][N]` adjoins `S` to the orientation of `ker A`.
  rw [map_refl, Equiv.refl_apply, shortExact_fiberProduct h oM oS oT hm hs hc hq hQ,
    shortExact_reindex_finCongr_left, shortExact_units_smul_left,
    shortExact_prodMap_id (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA oM oS
      (prod oL oN hl hn) hm hs hln, hM, prod_reindex_finCongr_left] at E
  -- In the second order, compare with the product orientation through the graph sequence.
  rw [← shortExact_inj_left (injective_graphIncl δ) (exact_graphIncl_graphQuot δ)
    (surjective_graphQuot δ) hvs hc oT, shortExact_units_smul_left,
    shortExact_reindex_finCongr_left, shortExact_graphIncl]
  refine (reindex K _ (finCongr (add_right_comm q (l + n) c))).injective
    (MulAction.injective ((-1 : Kˣ) ^ ((l + n) * c)) ?_)
  beta_reduce
  rw [← E]
  simp only [reindex_units_smul, reindex_finCongr_reindex_finCongr, smul_smul, ← pow_add]
  congr 1
  rw [show (l + n) * c + ((l + n) * (s + c) + s * c) = s * c + s * (l + n) + 2 * ((l + n) * c) by
    ring, pow_add (-1 : Kˣ) (s * c + s * (l + n)), pow_mul (-1 : Kˣ) 2, neg_one_sq, one_pow,
    mul_one]

/-- **The sign of the outward-first face of the flowout.** In the setting of
`Orientation.shortExact_map_fiberProduct`, place the quotient `L × N` before the kernel `Q`: the
orientation `[L][N][Q]` of `V × S`, which is `(-1) ^ ((dim L + dim N) dim Q)` times the
subspace-first one, is `(-1) ^ ((dim L + dim N) dim (ker A))` times the fibre-first product
orientation `[V][S]`. The sign depends neither on the dimension of `S` nor on that of `T`. -/
theorem neg_one_pow_smul_shortExact_map_fiberProduct (hA : Function.Surjective A)
    (h : Function.Surjective ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ)))
    (oV : Orientation K V (Fin v)) (oT : Orientation K T (Fin c)) (oS : Orientation K S (Fin s))
    (oL : Orientation K L (Fin l)) (oN : Orientation K N (Fin n))
    (oM : Orientation K (ker A) (Fin m)) (hv : finrank K V = v) (hc : finrank K T = c)
    (hs : finrank K S = s) (hl : finrank K L = l) (hn : finrank K N = n)
    (hm : finrank K (ker A) = m) (hvc : v + c = m + (l + n)) (hq : q + c = m + s)
    (hM : shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA oM
        (prod oL oN hl hn) hm (by rw [finrank_prod, hl, hn]) =
      reindex K (V × T) (finCongr hvc) (prod oV oT hv hc)) :
    (-1 : Kˣ) ^ ((l + n) * q) •
        shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
          (surjective_comp_prodMap_of_surjective_coprod hA h)
          (map (Fin q) (fiberProductEquivKerCompProdMap A δ)
            (fiberProduct h oM oS oT hm hs hc hq))
          (prod oL oN hl hn)
          ((fiberProductEquivKerCompProdMap A δ).finrank_eq.symm.trans (by
            have := finrank_ker_coprod_neg_add h
            omega))
          (by rw [finrank_prod, hl, hn]) =
      (-1 : Kˣ) ^ ((l + n) * m) •
        reindex K (V × S) (finCongr (by omega)) (prod oV oS hv hs) := by
  rw [shortExact_map_fiberProduct hA h oV oT oS oL oN oM hv hc hs hl hn hm hvc hq hM, smul_smul,
    ← pow_add]
  congr 1
  rw [show (l + n) * q + (l + n) * (s + c) = (l + n) * m + 2 * ((l + n) * s) by
    rw [← mul_add, show q + (s + c) = m + 2 * s by omega]
    ring, pow_add (-1 : Kˣ) ((l + n) * m), pow_mul (-1 : Kˣ) 2, neg_one_sq, one_pow, mul_one]

end Orientation

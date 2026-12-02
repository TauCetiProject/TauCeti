/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.FiberProduct
public import TauCeti.LinearAlgebra.Prod.FiberProduct
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Prod

/-!
# Orientations of the unstable flowout of a chain at a trajectory face

This file proves the linear algebra identifying the sign of a Morse–Bott trajectory correspondence
with an outward-first boundary orientation.

Let `C` and `D` be critical submanifolds of a Morse–Bott function, with negative normal bundles of
ranks `λ_C` and `λ_D`. At a point of the unstable manifold of `C` its tangent space is
`V × T`, the negative normal fibre `V` of `C` followed by the tangent space `T` of `C` (fibre
first). At a point of a trajectory from `C` to `D`, a *comparison map* `A : V × T → W` onto
`W = L × N`, the flow line `L` followed by the negative normal fibre `N` of `D`, has the tangent
space `M = ker A` of the space `𝓜(C, D)` of trajectories as kernel, and `M` is oriented by
`[V][T] = [M][W]`, subspace first. The source map of `𝓜(C, D)` is the projection `M → T`. A chain
`σ` on `C`, with tangent space `S` and differential `δ : S → T`, transverse to the source map,
gives the trajectory-first fibre product `Q = M ×_T S` (`Orientation.fiberProduct`), oriented by
`[M][S] = ± [Q][T]`. The results below only use `W` through its orientation and dimension, so they
are stated for an arbitrary oriented quotient `W`.

The *unstable flowout* of `σ` is the union of the unstable fibres over `σ`, with tangent space
`Z = V × S`, oriented fibre first by `[V][S]`. Its comparison map is `A ∘ (id × δ)`, whose kernel
is identified with `Q` (`LinearMap.fiberProductEquivKerCompProdMap`) and which is onto by
transversality (`LinearMap.surjective_comp_prodMap_of_surjective_coprod`).
So `Z` is oriented a second way, as `0 → Q → Z → W → 0`. The two orientations differ by
`(-1) ^ (dim W (dim S + dim T))` (`Orientation.shortExact_map_fiberProduct`).

Near the end of the flowout at `D`, the flow line is the outward direction and the face is the
fibre product `Q` with the negative normal fibre of `D` attached, so the outward-first orientation
of the face, read fibre first, is `[L][N][Q]`, with the quotient `W = L × N` placed before `Q`. In
this order the sign is `(-1) ^ (dim W · dim M)`
(`Orientation.neg_one_pow_smul_shortExact_map_fiberProduct`). For a one-dimensional flow line `L`,
`dim N = λ_D` and the product orientation of `W` this is `(-1) ^ ((λ_D + 1) m_CD)`, with
`m_CD = dim 𝓜(C, D)`: the sign `(-1) ^ g_CD` of the trajectory correspondence of the Morse–Bott
complex, which depends neither on the dimension of `σ` nor on that of `C`.

## Main results

* `Orientation.shortExact_map_fiberProduct`: the orientation of the flowout through its comparison
  map, subspace first, is `(-1) ^ (dim W (dim S + dim T))` times the fibre-first product
  orientation.
* `Orientation.neg_one_pow_smul_shortExact_map_fiberProduct`: with the quotient placed first, the
  sign is `(-1) ^ (dim W · dim M)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (the Morse–Bott complex, its trajectory
  correspondences and fibre products over critical submanifolds).
-/

public section

open Module LinearMap

variable {K V T S W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T] [AddCommGroup S] [Module K S]
  [AddCommGroup W] [Module K W]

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

/-- A shear preserves every orientation. -/
private theorem map_shear {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] (f : Y →ₗ[K] X) {ι : Type*}
    [Fintype ι] (o : Orientation K (X × Y) ι) (h : Fintype.card ι = finrank K (X × Y)) :
    map ι f.shear o = o :=
  (map_eq_iff_det_pos _ _ h).2 (by rw [det_coe_shear]; exact one_pos)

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
    (LinearEquiv.refl K (V × S)) (inr K V T ∘ₗ δ).shear (LinearEquiv.refl K T)
    (by ext <;> simp) (by ext <;> simp) (prod oV oS hv hs) oT
  rw [map_shear _ _ (by rw [Fintype.card_fin, finrank_prod, finrank_prod, hv, hc, hs]; omega)] at E
  simp only [map_refl, Equiv.refl_apply] at E
  rw [← E, shortExact_prodMap_id inl_injective Function.Exact.inl_snd snd_surjective oV oS oT hv
    hs hc, shortExact_inl_snd]

end Graph

/-! ### The orientation of the flowout -/

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] [FiniteDimensional K T]
  [FiniteDimensional K S] [FiniteDimensional K W]

variable {A : V × T →ₗ[K] W} {δ : S →ₗ[K] T} {v c s r m q : ℕ}

/-- **The flowout of a chain at a trajectory face.** Let `A : V × T → W` be onto, with kernel
oriented by `[V][T] = [ker A][W]`, subspace first, and let `δ : S → T` be transverse to the
source map `ker A → T`, the projection to the second factor. Orient the fibre product
`Q = ker A ×_T S` by `Orientation.fiberProduct` and carry it to the kernel of
`A ∘ (id × δ) : V × S → W` (`LinearMap.fiberProductEquivKerCompProdMap`). Then the orientation
of `V × S` induced by `[Q]` and `[W]`, subspace first, is `(-1) ^ (dim W (dim S + dim T))` times
the fibre-first product orientation `[V][S]`. -/
theorem shortExact_map_fiberProduct (hA : Function.Surjective A)
    (h : Function.Surjective ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ)))
    (oV : Orientation K V (Fin v)) (oT : Orientation K T (Fin c)) (oS : Orientation K S (Fin s))
    (oW : Orientation K W (Fin r)) (oM : Orientation K (ker A) (Fin m)) (hv : finrank K V = v)
    (hc : finrank K T = c) (hs : finrank K S = s) (hr : finrank K W = r)
    (hm : finrank K (ker A) = m) (hvc : v + c = m + r) (hq : q + c = m + s)
    (hM : shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA oM oW hm hr =
      reindex K (V × T) (finCongr hvc) (prod oV oT hv hc)) :
    shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp_prodMap_of_surjective_coprod hA h)
        (map (Fin q) (fiberProductEquivKerCompProdMap A δ) (fiberProduct h oM oS oT hm hs hc hq))
        oW (finrank_ker_comp_prodMap h (by omega)) hr =
      (-1 : Kˣ) ^ (r * (s + c)) • reindex K (V × S) (finCongr (by omega)) (prod oV oS hv hs) := by
  have hQ : finrank K (ker ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ))) = q :=
    (fiberProductEquivKerCompProdMap A δ).finrank_eq.trans (finrank_ker_comp_prodMap h (by omega))
  have hvs : finrank K (V × S) = q + r := by rw [finrank_prod, hv, hs]; omega
  -- The fibre product `Q` is cut out of `(V × T) × S` in two orders: first by `A` on `V × T`,
  -- giving `ker A × S`, then by the condition `t = δ w`; or first by `t = δ w`, giving `V × S`,
  -- then by `A`. The exchange of the two quotients `W` and `T` costs `(-1) ^ (r c)`.
  have E := map_shortExact_shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _) h
    (injective_prodMap (Submodule.injective_subtype _) Function.injective_id)
    ((exact_subtype_ker_map A).prodMap_id_comp_fst (Z := S))
    (surjective_comp hA fst_surjective) (h₁ := graphQuot δ) (by ext <;> simp)
    (Submodule.injective_subtype _) (exact_subtype_ker_map _)
    (surjective_comp_prodMap_of_surjective_coprod hA h) (injective_graphIncl δ)
    (exact_graphIncl_graphQuot δ) (surjective_graphQuot δ) (h₂ := A ∘ₗ fst K (V × T) S)
    (by ext <;> simp) (fiberProductEquivKerCompProdMap A δ) (LinearEquiv.refl K _)
    (fun x ↦ by ext <;> simp [snd_coe_fst_eq_apply_snd]) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fiberProduct h oM oS oT hm hs hc hq) oW oT hQ
    hr hc (by rw [finrank_prod, hm, hs]; omega) hvs
  -- In the first order, `[ker A × S] = ± [Q][T]` is the fibre product convention, and
  -- `[(V × T) × S] = ± [ker A × S][W]` adjoins `S` to the orientation of `ker A`.
  rw [map_refl, Equiv.refl_apply, shortExact_fiberProduct h oM oS oT hm hs hc hq hQ,
    shortExact_reindex_finCongr_left, shortExact_units_smul_left,
    shortExact_prodMap_id (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA oM oS
      oW hm hs hr, hM, prod_reindex_finCongr_left] at E
  -- In the second order, compare with the product orientation through the graph sequence.
  rw [← shortExact_inj_left (injective_graphIncl δ) (exact_graphIncl_graphQuot δ)
    (surjective_graphQuot δ) hvs hc oT, shortExact_units_smul_left,
    shortExact_reindex_finCongr_left, shortExact_graphIncl]
  refine (reindex K _ (finCongr (add_right_comm q r c))).injective
    (MulAction.injective ((-1 : Kˣ) ^ (r * c)) ?_)
  beta_reduce
  rw [← E]
  simp only [reindex_units_smul, reindex_finCongr_reindex_finCongr, smul_smul, ← pow_add]
  congr 1
  rw [show r * c + (r * (s + c) + s * c) = s * c + s * r + 2 * (r * c) by ring,
    TauCeti.neg_one_pow_add_two_mul]

/-- **The sign of the outward-first face of the flowout.** In the setting of
`Orientation.shortExact_map_fiberProduct`, place the quotient `W` before the kernel `Q`: the
orientation `[W][Q]` of `V × S`, which is `(-1) ^ (dim W dim Q)` times the subspace-first one, is
`(-1) ^ (dim W dim (ker A))` times the fibre-first product orientation `[V][S]`. The sign depends
neither on the dimension of `S` nor on that of `T`. -/
theorem neg_one_pow_smul_shortExact_map_fiberProduct (hA : Function.Surjective A)
    (h : Function.Surjective ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ)))
    (oV : Orientation K V (Fin v)) (oT : Orientation K T (Fin c)) (oS : Orientation K S (Fin s))
    (oW : Orientation K W (Fin r)) (oM : Orientation K (ker A) (Fin m)) (hv : finrank K V = v)
    (hc : finrank K T = c) (hs : finrank K S = s) (hr : finrank K W = r)
    (hm : finrank K (ker A) = m) (hvc : v + c = m + r) (hq : q + c = m + s)
    (hM : shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA oM oW hm hr =
      reindex K (V × T) (finCongr hvc) (prod oV oT hv hc)) :
    (-1 : Kˣ) ^ (r * q) •
        shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
          (surjective_comp_prodMap_of_surjective_coprod hA h)
          (map (Fin q) (fiberProductEquivKerCompProdMap A δ)
            (fiberProduct h oM oS oT hm hs hc hq))
          oW (finrank_ker_comp_prodMap h (by omega)) hr =
      (-1 : Kˣ) ^ (r * m) • reindex K (V × S) (finCongr (by omega)) (prod oV oS hv hs) := by
  rw [shortExact_map_fiberProduct hA h oV oT oS oW oM hv hc hs hr hm hvc hq hM, smul_smul,
    ← pow_add]
  congr 1
  rw [show r * q + r * (s + c) = r * m + 2 * (r * s) by
    rw [← mul_add, show q + (s + c) = m + 2 * s by omega]
    ring, TauCeti.neg_one_pow_add_two_mul]

end Orientation
